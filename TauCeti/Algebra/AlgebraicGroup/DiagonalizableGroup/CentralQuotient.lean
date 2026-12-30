/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteFlat
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight.Torus
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Exact
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Kernel
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# Quotients by finite diagonalizable subgroups of a torus

Let `G = Spec H` be a flat affine group scheme over a commutative ring `R`, and let `D(X) ⊆ G` be a
closed diagonalizable subgroup, given by a surjection `π : H → R[X]`. A homomorphism `p : Y →* X` of
commutative groups gives `D(X) → D(Y)`, whose kernel is the diagonalizable group `D(X ⧸ p(Y))`. We
study this kernel as a subgroup `Z` of `G`, and the quotient `G ⧸ Z`, when `p` is injective with
finite cokernel. For a split reductive group with maximal torus `D(X)`, and `Y ⊆ X` a sublattice of
finite index containing the roots, `G → G ⧸ Z` is the central isogeny onto the group with character
lattice `Y`. The quotient group `G ⧸ Z` is formed when `Z` is normal in `G`, for instance central.
In that case we show, over an arbitrary base ring, that:

* `1 → D(X ⧸ p(Y)) → G → G ⧸ Z → 1` is exact;
* `G ⧸ Z` contains `D(Y)` as a closed subgroup, and `D(X) → G → G ⧸ Z` is the composite of
  `D(X) → D(Y)` with this inclusion, so that `G → G ⧸ Z` induces `p` on characters;
* a closed immersion `x : 𝔾ₐ → G` stays a closed immersion into `G ⧸ Z`, with the same parameter;
  if `D(X)` normalizes `x` through a character `p β`, then `D(Y)` normalizes the composite
  `𝔾ₐ → G ⧸ Z` through `β`.

We also determine when `Z` is central. Let `D(X)` normalize homomorphisms `x i : 𝔾ₐ → G` through
characters `α i`.

* If `D(X)` and the `x i` generate `G`, and `p(Y)` contains every `α i`, then `Z` is central.
* Conversely, if `Z` is central and the base ring is nonzero, then `p(Y)` contains `α i` whenever
  `x i` is a closed immersion.

The base ring may have positive characteristic or be `ℤ`, so `Z` need not be étale.

## Main declarations

* `TauCeti.DiagonalizableGroup.latticeKernel`: the closed subgroup `D(X ⧸ p(Y))` of `G`.
* `TauCeti.DiagonalizableGroup.isShortExact_coinvariantsι_latticeKernelMap`: the exact sequence.
* `TauCeti.DiagonalizableGroup.quotientTorusMap`: the closed subgroup `D(Y) ⊆ G ⧸ Z`
  (`TauCeti.DiagonalizableGroup.quotientTorusMap_surjective`).
* `TauCeti.DiagonalizableGroup.surjective_coinvariantsι_latticeKernel_comp`,
  `TauCeti.DiagonalizableGroup.hasConjugationWeight_quotientTorusMap`: the root groups of `G ⧸ Z`.
* `TauCeti.DiagonalizableGroup.isCentral_latticeKernel`,
  `TauCeti.DiagonalizableGroup.mem_range_of_isCentral_latticeKernel`: when `Z` is central.

## References

* B. Conrad, *Reductive group schemes*, §3.3 and Theorem 6.1.16(1).
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §4.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.9.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

universe u

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R}
  {X Y : Type u} [CommGroup X] [CommGroup Y]
  (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π) (p : Y →* X)

/-- The coordinate map `H → R[X] → R[X ⧸ p(Y)]` of the homomorphism `D(X ⧸ p(Y)) → D(X) → G`. -/
noncomputable def latticeKernelMap : H →ₐc[R] MonoidAlgebra R (X ⧸ p.range) :=
  (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range)).comp π

theorem latticeKernelMap_def :
    latticeKernelMap π p =
      (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range)).comp π :=
  (rfl)

include hπ in
/-- `D(X ⧸ p(Y)) → G` is a closed immersion when `D(X) → G` is. -/
theorem latticeKernelMap_surjective : Function.Surjective (latticeKernelMap π p) :=
  (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective R
    (QuotientGroup.mk'_surjective p.range)).comp hπ

/-- The closed subgroup `D(X ⧸ p(Y))` of `G`, the kernel of `D(X) → D(Y)`, as a Hopf ideal in the
functions on `G`. -/
noncomputable def latticeKernel : HopfIdeal R H :=
  HopfIdeal.kerOfSurjective (latticeKernelMap π p) (latticeKernelMap_surjective π hπ p)

@[simp]
theorem mem_latticeKernel {h : H} : h ∈ latticeKernel π hπ p ↔ latticeKernelMap π p h = 0 :=
  HopfIdeal.mem_kerOfSurjective _ _

/-- The subgroup `D(X ⧸ p(Y))` is contained in `D(X)`. -/
theorem kerOfSurjective_le_latticeKernel :
    HopfIdeal.kerOfSurjective π hπ ≤ latticeKernel π hπ p := fun h hh ↦ by
  rw [HopfIdeal.mem_kerOfSurjective] at hh
  rw [mem_latticeKernel, latticeKernelMap_def, BialgHom.comp_apply, hh, map_zero]

/-- The coordinate algebra of the closed subgroup `latticeKernel π hπ p` is `R[X ⧸ p(Y)]`. -/
noncomputable def quotientLatticeKernelIso :
    CommHopfAlgCat.quotient H (latticeKernel π hπ p) ≅
      _root_.CommHopfAlgCat.of R (MonoidAlgebra R (X ⧸ p.range)) :=
  _root_.CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso
    (_root_.CommHopfAlgCat.ofHom (latticeKernelMap π p)) (latticeKernelMap_surjective π hπ p)

/-- The functions on `D(X ⧸ p(Y))` are spanned by its characters. -/
theorem groupLikeSetSpan_quotient_latticeKernel_eq_top :
    Subcoalgebra.groupLikeSetSpan (R := R) (C := H ⧸ (latticeKernel π hπ p).toIdeal)
      Set.univ = ⊤ :=
  (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv (_root_.CommHopfAlgCat.ofIso
    (quotientLatticeKernelIso π hπ p)).toCoalgEquiv).mpr (MonoidAlgebra.groupLikeSetSpan_eq_top R _)

/-- `D(X ⧸ p(Y))` is finite over the base when `p` has finite cokernel. -/
instance moduleFinite_quotient_latticeKernel [Finite (X ⧸ p.range)] :
    Module.Finite R (H ⧸ (latticeKernel π hπ p).toIdeal) :=
  .equiv (_root_.CommHopfAlgCat.ofIso
    (quotientLatticeKernelIso π hπ p)).toAlgEquiv.toLinearEquiv.symm

/-- The coordinate algebra of `D(X ⧸ p(Y))` is a free module over the base. -/
instance moduleFree_quotient_latticeKernel :
    Module.Free R (H ⧸ (latticeKernel π hπ p).toIdeal) :=
  .of_equiv (_root_.CommHopfAlgCat.ofIso
    (quotientLatticeKernelIso π hπ p)).toAlgEquiv.toLinearEquiv.symm

/-- A function on `G` is invariant under right translation by `D(X ⧸ p(Y))` exactly when it has
weight `1` for the action of `D(X ⧸ p(Y))` by right translation. -/
theorem mem_coinvariants_latticeKernel_iff {h : H} :
    h ∈ (latticeKernel π hπ p).coinvariants ↔
      h ∈ weightSpace H (latticeKernelMap π p).toCoalgHom 1 := by
  rw [latticeKernel, HopfIdeal.mem_coinvariants_kerOfSurjective_iff, mem_weightSpace,
    Comodule.instSelf_coact, LinearMap.lTensor, MonoidAlgebra.one_def]
  simp

/-- Every character `p y` of `D(X)` extends to a function on `G` invariant under `D(X ⧸ p(Y))`. -/
theorem exists_mem_coinvariants_latticeKernel_map_eq_single (y : Y) :
    ∃ h ∈ (latticeKernel π hπ p).coinvariants, π h = MonoidAlgebra.single (p y) 1 := by
  obtain ⟨h, hh⟩ := hπ (MonoidAlgebra.single (p y) 1)
  -- Project `h` to the functions of weight `1` under right translation by `D(X ⧸ p(Y))`.
  let φ : MonoidAlgebra R (X ⧸ p.range) →ₗ[R] R := Comodule.monoidCoeff R _ 1
  refine ⟨Comodule.convolutionAction (R := R) (C := H) (M := H)
      ((latticeKernelMap π p).toCoalgHom.convPrecomp (toConv φ)) h,
    (mem_coinvariants_latticeKernel_iff π hπ p).mpr
      (convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace _ 1 h), ?_⟩
  let ψ : MonoidAlgebra R X →ₗ[R] R :=
    φ ∘ₗ (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range)).toLinearMap
  have key : (π : H →ₗ[R] MonoidAlgebra R X) ∘ₗ LinearMap.tensorComponent
        (ψ ∘ₗ (π : H →ₗ[R] MonoidAlgebra R X)) ∘ₗ Coalgebra.comul =
      LinearMap.tensorComponent ψ ∘ₗ Coalgebra.comul ∘ₗ (π : H →ₗ[R] MonoidAlgebra R X) := by
    rw [← CoalgHomClass.map_comp_comul π, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
    congr 1
    ext a b
    simp
  have hy : (p y : X ⧸ p.range) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩
  rw [Comodule.convolutionAction_apply]
  refine (LinearMap.congr_fun key h).trans ?_
  simp [ψ, φ, hh, hy]

section Central

/-! ### Centrality -/

variable {ι : Sort*} {x : ι → H →ₐc[R] SymmetricAlgebra R R} {α : ι → X}

/-- **Centrality of `D(X ⧸ p(Y))`.** Suppose that `D(X)` normalizes homomorphisms `x i : 𝔾ₐ → G`
through characters `α i`, and that `G` is generated by `D(X)` and the `x i`: a closed subgroup
scheme containing them all is `G`. If every `α i` lies in `p(Y)`, then `D(X ⧸ p(Y))` is central
in `G`. -/
theorem isCentral_latticeKernel (hx : ∀ i, (x i).HasConjugationWeight π (α i))
    (hgen : ∀ J ≤ HopfIdeal.kerOfSurjective π hπ,
      (∀ i, J.toIdeal ≤ RingHom.ker ((x i).toAlgHom : H →+* SymmetricAlgebra R R)) → J = ⊥)
    (hα : ∀ i, α i ∈ p.range) : (latticeKernel π hπ p).IsCentral :=
  (BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral _ _).mp <|
    hgen _ (BialgHom.centralizerHopfIdeal_comp_le_kerOfSurjective _ hπ _) fun i ↦
      (hx i).centralizerHopfIdeal_comp_le_ker ((QuotientGroup.eq_one_iff _).mpr (hα i))

/-- If `D(X ⧸ p(Y))` is central in `G` and the base ring is nonzero, then `p(Y)` contains the
character of every closed immersion `x : 𝔾ₐ → G` normalized by `D(X)`. -/
theorem mem_range_of_isCentral_latticeKernel [Nontrivial R] {x : H →ₐc[R] SymmetricAlgebra R R}
    {α : X} (hx : x.HasConjugationWeight π α) (hs : Function.Surjective x)
    (h : (latticeKernel π hπ p).IsCentral) : α ∈ p.range := by
  refine (QuotientGroup.eq_one_iff _).mp
    ((hx.centralizerHopfIdeal_comp_le_ker_iff hs (QuotientGroup.mk' p.range)).mp ?_)
  have h0 := (BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral _
    (latticeKernelMap_surjective π hπ p)).mpr h
  rw [latticeKernelMap_def] at h0
  simp [h0]

end Central

variable (hp : Function.Injective p) [Module.Flat R H] [Finite (X ⧸ p.range)]

/-- **The sequence `1 → D(X ⧸ p(Y)) → G → G ⧸ D(X ⧸ p(Y)) → 1` is exact** when `D(X ⧸ p(Y))` is
normal in `G`. -/
theorem isShortExact_coinvariantsι_latticeKernelMap (hI : (latticeKernel π hπ p).IsNormal) :
    CommHopfAlgCat.IsShortExact (CommHopfAlgCat.coinvariantsι hI)
      (_root_.CommHopfAlgCat.ofHom (latticeKernelMap π p)) where
  faithfullyFlat := CommHopfAlgCat.faithfullyFlat_coinvariantsι_of_finite hI
  surjective := latticeKernelMap_surjective π hπ p
  ker_eq := by
    rw [CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_of_finite]
    ext h
    exact (mem_latticeKernel π hπ p).symm

include hp in
/-- The homomorphism `D(X) → G → G ⧸ D(X ⧸ p(Y))` factors uniquely through `D(X) → D(Y)`. -/
private theorem existsUnique_comp_mapDomainBialgHom_eq (hI : (latticeKernel π hπ p).IsNormal) :
    ∃! ρ : CommHopfAlgCat.coinvariants hI ⟶ _root_.CommHopfAlgCat.of R (MonoidAlgebra R Y),
      ρ ≫ _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p) =
        CommHopfAlgCat.coinvariantsι hI ≫ _root_.CommHopfAlgCat.ofHom π := by
  let i := _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p)
  -- The kernel `D(X ⧸ p(Y))` of `D(X) → D(Y)` is finite and free over `R`.
  let e := (_root_.CommHopfAlgCat.ofIso (kernelCoordinateIso R p)).toAlgEquiv.toLinearEquiv
  have : Module.Finite R (MonoidAlgebra R X ⧸ (CommHopfAlgCat.kernelHopfIdeal i).toIdeal) :=
    .equiv e.symm
  have : Module.Projective R (MonoidAlgebra R X ⧸ (CommHopfAlgCat.kernelHopfIdeal i).toIdeal) :=
    .of_equiv e.symm
  refine (CommHopfAlgCat.existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat i _
    (isShortExact_mapDomainBialgHom R p (QuotientGroup.mk' p.range) hp
      (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _).symm).faithfullyFlat).mpr ?_
  rw [CommHopfAlgCat.kernelHopfIdeal_comp, CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_of_finite,
    kernelHopfIdeal_mapDomainBialgHom_of_range_eq_ker R p (QuotientGroup.mk' p.range)
      (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _).symm, HopfIdeal.map_le_iff]
  intro h hh
  exact (HopfIdeal.mem_kerOfSurjective _ _).mpr ((mem_latticeKernel π hπ p).mp hh)

/-- The coordinate map of the homomorphism `D(Y) → G ⧸ D(X ⧸ p(Y))` whose composite with
`D(X) → D(Y)` is `D(X) → G → G ⧸ D(X ⧸ p(Y))`. -/
noncomputable def quotientTorusMap (hI : (latticeKernel π hπ p).IsNormal) :
    CommHopfAlgCat.coinvariants hI ⟶ _root_.CommHopfAlgCat.of R (MonoidAlgebra R Y) :=
  (existsUnique_comp_mapDomainBialgHom_eq π hπ p hp hI).choose

/-- The homomorphism `G → G ⧸ D(X ⧸ p(Y))` restricts to `D(X) → D(Y)`. -/
@[reassoc (attr := simp)]
theorem quotientTorusMap_comp_mapDomainBialgHom (hI : (latticeKernel π hπ p).IsNormal) :
    quotientTorusMap π hπ p hp hI ≫
        _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p) =
      CommHopfAlgCat.coinvariantsι hI ≫ _root_.CommHopfAlgCat.ofHom π :=
  (existsUnique_comp_mapDomainBialgHom_eq π hπ p hp hI).choose_spec.1

/-- `quotientTorusMap` is the only homomorphism `D(Y) → G ⧸ D(X ⧸ p(Y))` through which
`D(X) → G → G ⧸ D(X ⧸ p(Y))` factors. -/
theorem eq_quotientTorusMap (hI : (latticeKernel π hπ p).IsNormal)
    {ρ : CommHopfAlgCat.coinvariants hI ⟶ _root_.CommHopfAlgCat.of R (MonoidAlgebra R Y)}
    (hρ : ρ ≫ _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p) =
      CommHopfAlgCat.coinvariantsι hI ≫ _root_.CommHopfAlgCat.ofHom π) :
    ρ = quotientTorusMap π hπ p hp hI :=
  (existsUnique_comp_mapDomainBialgHom_eq π hπ p hp hI).choose_spec.2 ρ hρ

/-- The restriction of a function on the quotient to `D(Y)`, pulled back to `D(X)`, is the
restriction to `D(X)` of its pullback to `G`. -/
theorem mapDomain_quotientTorusMap_apply (hI : (latticeKernel π hπ p).IsNormal)
    (h : CommHopfAlgCat.coinvariants hI) :
    MonoidAlgebra.mapDomainBialgHom R p ((quotientTorusMap π hπ p hp hI).hom h) =
      π ((CommHopfAlgCat.coinvariantsι hI).hom h) :=
  congrArg (fun f ↦ f.hom h) (quotientTorusMap_comp_mapDomainBialgHom π hπ p hp hI)

/-- **`D(Y) → G ⧸ D(X ⧸ p(Y))` is a closed immersion.** -/
theorem quotientTorusMap_surjective (hI : (latticeKernel π hπ p).IsNormal) :
    Function.Surjective (quotientTorusMap π hπ p hp hI).hom := by
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of y =>
    obtain ⟨h, hmem, hh⟩ := exists_mem_coinvariants_latticeKernel_map_eq_single π hπ p y
    refine ⟨⟨h, hmem⟩, MonoidAlgebra.mapDomainBialgHom_injective_of_injective R hp ?_⟩
    rw [mapDomain_quotientTorusMap_apply, CommHopfAlgCat.hopfSubalgebraι_apply]
    exact hh.trans (by simp)
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩
  | smul r x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r • a, map_smul _ r a⟩

section RootGroups

/-! ### Root groups of the quotient -/

variable {x : H ⟶ _root_.CommHopfAlgCat.of R (SymmetricAlgebra R R)} {α : X} {β : Y}

/-- **Root groups embed in the quotient.** If `x : 𝔾ₐ → G` is a closed immersion, then so is the
composite `𝔾ₐ → G → G ⧸ D(X ⧸ p(Y))`. -/
theorem surjective_coinvariantsι_latticeKernel_comp
    (hI : (latticeKernel π hπ p).IsNormal) (hx : Function.Surjective x.hom) :
    Function.Surjective (CommHopfAlgCat.coinvariantsι hI ≫ x).hom :=
  (CommHopfAlgCat.surjective_coinvariantsι_comp_iff_of_finite hI x hx).mpr <|
    HopfIdeal.map_eq_augmentation_of_groupLikeSetSpan_quotient_eq_top hx
      (groupLikeSetSpan_quotient_latticeKernel_eq_top π hπ p)

/-- **The roots of the quotient.** If `D(X)` normalizes `x : 𝔾ₐ → G` through `p β`, then `D(Y)`
normalizes the composite `𝔾ₐ → G → G ⧸ D(X ⧸ p(Y))` through `β`. -/
theorem hasConjugationWeight_quotientTorusMap (hI : (latticeKernel π hπ p).IsNormal)
    (h : x.hom.HasConjugationWeight π (p β)) :
    -- The Hopf structure on the coinvariants depends on `hI`, so it is not an instance.
    letI := (CommHopfAlgCat.coinvariants hI).hopfAlgebra
    (CommHopfAlgCat.coinvariantsι hI ≫ x).hom.HasConjugationWeight
      (quotientTorusMap π hπ p hp hI).hom β := by
  let := (CommHopfAlgCat.coinvariants hI).hopfAlgebra
  have hτ : (MonoidAlgebra.mapDomainBialgHom R p).comp (quotientTorusMap π hπ p hp hI).hom =
      π.comp (CommHopfAlgCat.coinvariantsι hI).hom :=
    congrArg (·.hom) (quotientTorusMap_comp_mapDomainBialgHom π hπ p hp hI)
  refine (BialgHom.hasConjugationWeight_mapDomainBialgHom_comp_iff hp).mp ?_
  rw [hτ]
  exact h.comp (CommHopfAlgCat.coinvariantsι hI).hom

end RootGroups

end TauCeti.DiagonalizableGroup
