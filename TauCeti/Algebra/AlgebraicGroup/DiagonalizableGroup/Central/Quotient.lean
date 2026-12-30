/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteFlat
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight.Torus
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Exact
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Kernel
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Diagonalizable

/-!
# Quotients by finite diagonalizable subgroups of a torus

Let `G = Spec H` be a flat affine group scheme over a commutative ring `R`, and let `D(X) ⊆ G` be a
closed diagonalizable subgroup, given by a surjection `π : H → R[X]`. A homomorphism `p : Y →* X` of
commutative groups gives `D(X) → D(Y)`, whose kernel is the diagonalizable group `D(X ⧸ p(Y))`. We
study this kernel as a subgroup `Z` of `G` (`BialgHom.latticeKernel`), and the quotient `G ⧸ Z`,
when `p` is injective with finite cokernel. For a split reductive group with maximal torus `D(X)`,
and `Y ⊆ X` a sublattice of finite index containing the roots, `G → G ⧸ Z` is the central isogeny
onto the group with character lattice `Y`. The quotient group `G ⧸ Z` is formed when `Z` is normal
in `G`, for instance central. In that case we show, over an arbitrary base ring, that:

* `1 → D(X ⧸ p(Y)) → G → G ⧸ Z → 1` is exact;
* `G ⧸ Z` contains `D(Y)` as a closed subgroup, and `D(X) → G → G ⧸ Z` is the composite of
  `D(X) → D(Y)` with this inclusion, so that `G → G ⧸ Z` induces `p` on characters;
* a closed immersion `x : 𝔾ₐ → G` stays a closed immersion into `G ⧸ Z`, with the same parameter;
  if `D(X)` normalizes `x` through a character `p β`, then `D(Y)` normalizes the composite
  `𝔾ₐ → G ⧸ Z` through `β`.

We also determine when `Z` is central. Let `D(X)` normalize homomorphisms `x i : 𝔾ₐ → G` through
characters `α i`.

* If `D(X)` and the `x i` generate `G`, and `p(Y)` contains every `α i`, then `Z` is central.
* Conversely, if `Z` is normal, for instance central, and the base ring is nonzero, then `p(Y)`
  contains `α i` whenever `x i` is a closed immersion.

The base ring may have positive characteristic or be `ℤ`, so `Z` need not be étale.

## Main declarations

* `BialgHom.isShortExact_coinvariantsι_latticeKernelMap`: the exact sequence.
* `BialgHom.quotientTorusMap`: the closed subgroup `D(Y) ⊆ G ⧸ Z`
  (`BialgHom.quotientTorusMap_surjective`).
* `BialgHom.surjective_coinvariantsι_latticeKernel_comp`,
  `BialgHom.hasConjugationWeight_quotientTorusMap`: the root groups of `G ⧸ Z`.
* `BialgHom.isCentral_latticeKernel`,
  `BialgHom.mem_range_of_isNormal_latticeKernel`: when `Z` is central.

## References

* B. Conrad, *Reductive group schemes*, §3.3 and Theorem 6.1.16(1).
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §4.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.9.
-/

public section

open CategoryTheory TauCeti TauCeti.DiagonalizableGroup

namespace BialgHom

universe u

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R}
  {X Y : Type u} [CommGroup X] [CommGroup Y]
  (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π) (p : Y →* X)

/-- A function on `G` is invariant under right translation by `D(X ⧸ p(Y))` exactly when it has
weight `1` for the action of `D(X ⧸ p(Y))` by right translation. -/
theorem mem_coinvariants_latticeKernel_iff {h : H} :
    h ∈ (π.latticeKernel hπ p).coinvariants ↔
      h ∈ weightSpace H (π.latticeKernelMap p).toCoalgHom 1 := by
  rw [latticeKernel_def, HopfIdeal.mem_coinvariants_kerOfSurjective_iff, mem_weightSpace,
    Comodule.instSelf_coact, LinearMap.lTensor, MonoidAlgebra.one_def]
  simp

/-- Every character `p y` of `D(X)` extends to a function on `G` invariant under `D(X ⧸ p(Y))`. -/
theorem exists_mem_coinvariants_latticeKernel_map_eq_single (y : Y) :
    ∃ h ∈ (π.latticeKernel hπ p).coinvariants, π h = MonoidAlgebra.single (p y) 1 := by
  let := Comodule.Corestrict (M := H) π.toCoalgHom
  -- Restriction to `D(X)` maps the functions on `G` of weight `p y` onto those on `D(X)`.
  have hmem : MonoidAlgebra.single (p y) (1 : R) ∈
      Comodule.weightSpace R X (MonoidAlgebra R X) (p y) := by
    simp [Comodule.mem_weightSpace]
  rw [π.toCoalgHom.toComoduleHom.weightSpace_eq_map_of_surjective fun z ↦
    (hπ z).imp fun h hh ↦ (π.toCoalgHom.toComoduleHom_apply h).trans hh] at hmem
  obtain ⟨h, hh, hπh⟩ := hmem
  refine ⟨h, (π.mem_coinvariants_latticeKernel_iff hπ p).mpr ?_,
    (π.toCoalgHom.toComoduleHom_apply h).symm.trans hπh⟩
  -- The character `p y` is trivial on `D(X ⧸ p(Y))`.
  have hy : QuotientGroup.mk' p.range (p y) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩
  rw [SetLike.mem_coe, ← weightSpace_eq_comoduleWeightSpace] at hh
  rw [latticeKernelMap_def, ← hy]
  exact weightSpace_le_weightSpace_mapDomainBialgHom_comp H π.toCoalgHom _ (p y) hh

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
    (hα : ∀ i, α i ∈ p.range) : (π.latticeKernel hπ p).IsCentral := by
  rw [latticeKernel_def, ← centralizerHopfIdeal_eq_bot_iff_isCentral, latticeKernelMap_def]
  exact hgen _ (centralizerHopfIdeal_comp_le_kerOfSurjective _ hπ _) fun i ↦
    (hx i).centralizerHopfIdeal_comp_le_ker ((QuotientGroup.eq_one_iff _).mpr (hα i))

/-- If `D(X ⧸ p(Y))` is normal in `G`, for instance central, and the base ring is nonzero, then
`p(Y)` contains the character of every closed immersion `x : 𝔾ₐ → G` normalized by `D(X)`. -/
theorem mem_range_of_isNormal_latticeKernel [Nontrivial R] {x : H →ₐc[R] SymmetricAlgebra R R}
    {α : X} (hx : x.HasConjugationWeight π α) (hs : Function.Surjective x)
    (h : (π.latticeKernel hπ p).IsNormal) : α ∈ p.range := by
  let A := CommAlgCat.of R (MonoidAlgebra R (X ⧸ p.range))
  let N := CommHopfAlgCat.quotientPointsSubgroup H (π.latticeKernel hπ p) A
  have hN : N.Normal := CommHopfAlgCat.quotientPointsSubgroup_normal H _ h A
  -- Let `z` be the universal point of `D(X ⧸ p(Y))`, and `a` the value of `α` at `z`.
  let z : HopfAlgebra.points (R := R) (H := H) A :=
    π.mapDomain (.toConv (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range)).toAlgHom)
  let a : MonoidAlgebra R (X ⧸ p.range) := MonoidAlgebra.single (α : X ⧸ p.range) 1
  let y : Multiplicative A →* HopfAlgebra.points (R := R) (H := H) A :=
    x.mapDomain.comp AdditiveGroup.gaPointsMulEquiv.symm.toMonoidHom
  have hz : z ∈ N := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H _ A z).mpr fun g hg ↦ by
    rw [mem_latticeKernel, latticeKernelMap_def] at hg
    simpa [z, mapDomain_apply] using hg
  have hzy : z * y (.ofAdd 1) = y (.ofAdd a) * z := by
    have := hx.mapDomain_mul_mapDomain
      (.toConv (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range)).toAlgHom) (1 : A)
    rwa [mul_one, WithConv.ofConv_toConv, show
      (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range)).toAlgHom
        (MonoidAlgebra.single α 1) = a by simp [a]] at this
  -- The commutator `z x(1) z⁻¹ x(1)⁻¹ = x(a - 1)` lies in the normal subgroup `D(X ⧸ p(Y))`.
  have hy : y (.ofAdd (a - 1)) ∈ N := by
    rw [ofAdd_sub, map_div, div_eq_mul_inv, eq_mul_inv_of_mul_eq hzy.symm, mul_assoc, mul_assoc,
      ← mul_assoc (y _)]
    exact N.mul_mem hz (hN.conj_mem _ (N.inv_mem hz) _)
  -- As `x` meets this subgroup trivially, the parameter `a - 1` vanishes.
  have hι : SymmetricAlgebra.ι R R 1 ∈ ((π.latticeKernel hπ p).map x).toIdeal := by
    rw [HopfIdeal.map_eq_augmentation_of_groupLikeSetSpan_quotient_eq_top hs
      (π.groupLikeSetSpan_quotient_latticeKernel_eq_top hπ p), HopfIdeal.mem_toIdeal,
      HopfIdeal.mem_augmentation]
    simp
  have hker : ((π.latticeKernel hπ p).map x).toIdeal ≤ RingHom.ker
      ((AdditiveGroup.gaPointsMulEquiv (R := R)).symm (.ofAdd (a - 1))).ofConv.toRingHom := by
    rw [HopfIdeal.map_toIdeal, Ideal.map_le_iff_le_comap]
    intro g hg
    have := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H _ A _).mp hy g hg
    rwa [MonoidHom.comp_apply, mapDomain_apply] at this
  have ha : a - 1 = 0 :=
    (AdditiveGroup.gaPointsMulEquiv_symm_apply_ι _).symm.trans (RingHom.mem_ker.mp (hker hι))
  exact (QuotientGroup.eq_one_iff _).mp (MonoidAlgebra.of_injective (R := R)
    (by simpa [a, MonoidAlgebra.one_def] using sub_eq_zero.mp ha))

end Central

variable (hp : Function.Injective p) [Module.Flat R H] [Finite (X ⧸ p.range)]

/-- **The sequence `1 → D(X ⧸ p(Y)) → G → G ⧸ D(X ⧸ p(Y)) → 1` is exact** when `D(X ⧸ p(Y))` is
normal in `G`. -/
theorem isShortExact_coinvariantsι_latticeKernelMap (hI : (π.latticeKernel hπ p).IsNormal) :
    CommHopfAlgCat.IsShortExact (CommHopfAlgCat.coinvariantsι hI)
      (_root_.CommHopfAlgCat.ofHom (π.latticeKernelMap p)) where
  faithfullyFlat := CommHopfAlgCat.faithfullyFlat_coinvariantsι_of_finite hI
  surjective := π.latticeKernelMap_surjective hπ p
  ker_eq := by
    rw [CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_of_finite]
    ext h
    exact (π.mem_latticeKernel hπ p).symm

include hp in
/-- The homomorphism `D(X) → G → G ⧸ D(X ⧸ p(Y))` factors uniquely through `D(X) → D(Y)`. -/
private theorem existsUnique_comp_mapDomainBialgHom_eq (hI : (π.latticeKernel hπ p).IsNormal) :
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
  rw [mem_latticeKernel, latticeKernelMap_def] at hh
  exact (HopfIdeal.mem_kerOfSurjective _ _).mpr hh

/-- The coordinate map of the homomorphism `D(Y) → G ⧸ D(X ⧸ p(Y))` whose composite with
`D(X) → D(Y)` is `D(X) → G → G ⧸ D(X ⧸ p(Y))`. -/
noncomputable def quotientTorusMap (hI : (π.latticeKernel hπ p).IsNormal) :
    CommHopfAlgCat.coinvariants hI ⟶ _root_.CommHopfAlgCat.of R (MonoidAlgebra R Y) :=
  (π.existsUnique_comp_mapDomainBialgHom_eq hπ p hp hI).choose

/-- The homomorphism `G → G ⧸ D(X ⧸ p(Y))` restricts to `D(X) → D(Y)`. -/
@[reassoc (attr := simp)]
theorem quotientTorusMap_comp_mapDomainBialgHom (hI : (π.latticeKernel hπ p).IsNormal) :
    π.quotientTorusMap hπ p hp hI ≫
        _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p) =
      CommHopfAlgCat.coinvariantsι hI ≫ _root_.CommHopfAlgCat.ofHom π :=
  (π.existsUnique_comp_mapDomainBialgHom_eq hπ p hp hI).choose_spec.1

/-- `quotientTorusMap` is the only homomorphism `D(Y) → G ⧸ D(X ⧸ p(Y))` through which
`D(X) → G → G ⧸ D(X ⧸ p(Y))` factors. -/
theorem eq_quotientTorusMap (hI : (π.latticeKernel hπ p).IsNormal)
    {ρ : CommHopfAlgCat.coinvariants hI ⟶ _root_.CommHopfAlgCat.of R (MonoidAlgebra R Y)}
    (hρ : ρ ≫ _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p) =
      CommHopfAlgCat.coinvariantsι hI ≫ _root_.CommHopfAlgCat.ofHom π) :
    ρ = π.quotientTorusMap hπ p hp hI :=
  (π.existsUnique_comp_mapDomainBialgHom_eq hπ p hp hI).choose_spec.2 ρ hρ

/-- The restriction of a function on the quotient to `D(Y)`, pulled back to `D(X)`, is the
restriction to `D(X)` of its pullback to `G`. -/
@[simp]
theorem mapDomain_quotientTorusMap_apply (hI : (π.latticeKernel hπ p).IsNormal)
    (h : CommHopfAlgCat.coinvariants hI) :
    MonoidAlgebra.mapDomainBialgHom R p ((π.quotientTorusMap hπ p hp hI).hom h) =
      π ((CommHopfAlgCat.coinvariantsι hI).hom h) :=
  congrArg (fun f ↦ f.hom h) (π.quotientTorusMap_comp_mapDomainBialgHom hπ p hp hI)

/-- **`D(Y) → G ⧸ D(X ⧸ p(Y))` is a closed immersion.** -/
theorem quotientTorusMap_surjective (hI : (π.latticeKernel hπ p).IsNormal) :
    Function.Surjective (π.quotientTorusMap hπ p hp hI).hom := by
  refine (LinearMap.range_eq_top (f := (π.quotientTorusMap hπ p hp hI).hom.toLinearMap)).mp
    ((Submodule.eq_top_iff_forall_basis_mem (MonoidAlgebra.basis Y R)).mpr fun y ↦ ?_)
  obtain ⟨h, hmem, hh⟩ := π.exists_mem_coinvariants_latticeKernel_map_eq_single hπ p y
  refine ⟨⟨h, hmem⟩, MonoidAlgebra.mapDomainBialgHom_injective_of_injective R hp ?_⟩
  refine (π.mapDomain_quotientTorusMap_apply hπ p hp hI ⟨h, hmem⟩).trans ?_
  rw [CommHopfAlgCat.hopfSubalgebraι_apply, hh]
  simp

section RootGroups

/-! ### Root groups of the quotient -/

variable {x : H ⟶ _root_.CommHopfAlgCat.of R (SymmetricAlgebra R R)} {α : X} {β : Y}

/-- **Root groups embed in the quotient.** If `x : 𝔾ₐ → G` is a closed immersion, then so is the
composite `𝔾ₐ → G → G ⧸ D(X ⧸ p(Y))`. -/
theorem surjective_coinvariantsι_latticeKernel_comp
    (hI : (π.latticeKernel hπ p).IsNormal) (hx : Function.Surjective x.hom) :
    Function.Surjective (CommHopfAlgCat.coinvariantsι hI ≫ x).hom :=
  (CommHopfAlgCat.surjective_coinvariantsι_comp_iff_of_finite hI x
    (RingHom.Finite.of_surjective x.hom.toAlgHom.toRingHom hx)).mpr <|
    HopfIdeal.map_eq_augmentation_of_groupLikeSetSpan_quotient_eq_top hx
      (π.groupLikeSetSpan_quotient_latticeKernel_eq_top hπ p)

/-- **The roots of the quotient.** If `D(X)` normalizes `x : 𝔾ₐ → G` through `p β`, then `D(Y)`
normalizes the composite `𝔾ₐ → G → G ⧸ D(X ⧸ p(Y))` through `β`. -/
theorem hasConjugationWeight_quotientTorusMap (hI : (π.latticeKernel hπ p).IsNormal)
    (h : x.hom.HasConjugationWeight π (p β)) :
    -- The Hopf structure on the coinvariants depends on `hI`, so it is not an instance.
    letI := (CommHopfAlgCat.coinvariants hI).hopfAlgebra
    (CommHopfAlgCat.coinvariantsι hI ≫ x).hom.HasConjugationWeight
      (π.quotientTorusMap hπ p hp hI).hom β := by
  let := (CommHopfAlgCat.coinvariants hI).hopfAlgebra
  have hτ : (MonoidAlgebra.mapDomainBialgHom R p).comp (π.quotientTorusMap hπ p hp hI).hom =
      π.comp (CommHopfAlgCat.coinvariantsι hI).hom :=
    congrArg (·.hom) (π.quotientTorusMap_comp_mapDomainBialgHom hπ p hp hI)
  refine (hasConjugationWeight_mapDomainBialgHom_comp_iff hp).mp ?_
  rw [hτ]
  exact h.comp (CommHopfAlgCat.coinvariantsι hI).hom

end RootGroups

end BialgHom
