/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteFlat
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight.Torus
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Exact
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Kernel
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Map
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Regular
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.GroupTheory.Commutator.Basic

/-!
# Quotients by diagonalizable subgroups of a torus

Let `G = Spec H` be a flat affine group scheme over a commutative ring `R`, and let `D(X) ⊆ G` be a
closed diagonalizable subgroup, given by a surjection `π : H → R[X]`. A homomorphism `p : Y →* X` of
commutative groups gives `D(X) → D(Y)`, whose kernel is the diagonalizable group `D(X ⧸ p(Y))`. We
study this kernel as a subgroup `Z` of `G` (`BialgHom.diagonalizableKernel`), and the quotient
`G ⧸ Z`. For a split reductive group with maximal torus `D(X)`, and `Y ⊆ X` a sublattice of finite
index containing the roots, `G → G ⧸ Z` is the central isogeny onto the group with character lattice
`Y`. The quotient group `G ⧸ Z`, whose functions are those on `G` invariant under `Z`, is formed
when `Z` is normal in `G`, for instance central. In that case we show, over an arbitrary base ring,
that:

* if `p` is injective, then `G ⧸ Z` contains `D(Y)` as a closed subgroup, and `D(X) → G → G ⧸ Z` is
  the composite of `D(X) → D(Y)` with this inclusion, so that `G → G ⧸ Z` induces `p` on characters;
  if `D(X)` normalizes `x : 𝔾ₐ → G` through a character `p β`, then `D(Y)` normalizes the composite
  `𝔾ₐ → G ⧸ Z` through `β`;
* if `p` has finite cokernel, so that `Z` is finite, then `1 → D(X ⧸ p(Y)) → G → G ⧸ Z → 1` is
  exact, and a closed immersion `x : 𝔾ₐ → G` stays a closed immersion into `G ⧸ Z`, with the same
  parameter.

We also determine when `Z` is central. Let `D(X)` normalize homomorphisms `x i : 𝔾ₐ → G` through
characters `α i`.

* If `D(X)` and the `x i` generate `G`, and `p(Y)` contains every `α i`, then `Z` is central.
* Conversely, if `Z` is normal, for instance central, and the base ring is nonzero, then `p(Y)`
  contains `α i` whenever `x i` is a closed immersion.

The base ring may have positive characteristic or be `ℤ`, so `Z` need not be étale.

The subgroup `Z` commutes with base change (`BialgHom.baseChangeHopfIdeal_diagonalizableKernel`), so
the results apply to its base change to any commutative `R`-algebra.

## Main declarations

* `BialgHom.isShortExact_coinvariantsι_diagonalizableKernelMap`: the exact sequence.
* `BialgHom.quotientDiagonalizableMap`: the closed subgroup `D(Y) ⊆ G ⧸ Z`
  (`BialgHom.quotientDiagonalizableMap_surjective`).
* `BialgHom.coinvariantsι_diagonalizableKernel_comp_surjective`,
  `BialgHom.hasConjugationWeight_quotientDiagonalizableMap`: the root groups of `G ⧸ Z`.
* `BialgHom.isCentral_diagonalizableKernel`,
  `BialgHom.mem_range_of_isNormal_diagonalizableKernel`,
  `BialgHom.isNormal_diagonalizableKernel_iff`, `BialgHom.isCentral_diagonalizableKernel_iff`: when
  `Z` is normal, and when it is central.

## References

* B. Conrad, *Reductive group schemes*, §3.3 and Theorem 6.1.16(1).
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §4.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.9.
-/

public section

open CategoryTheory TauCeti TauCeti.DiagonalizableGroup

namespace BialgHom

universe u v w

section Subgroup

/-! ### Functions invariant under the subgroup -/

variable {R H X Y : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] [CommGroup Y]
  (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π) (p : Y →* X)

/-- For `y : Y`, the character `p y` of `D(X)` extends to a function on `G` invariant under
`D(X ⧸ p(Y))`. -/
theorem exists_mem_coinvariants_diagonalizableKernel_map_eq_single (y : Y) :
    ∃ h ∈ (π.diagonalizableKernel hπ p).coinvariants, π h = MonoidAlgebra.single (p y) 1 := by
  obtain ⟨h, hh, hπh⟩ := π.toCoalgHom.exists_mem_weightSpace_regular_map_eq_single hπ (p y)
  rw [diagonalizableKernel_def]
  refine ⟨h, (mem_coinvariants_kerOfSurjective_iff_mem_weightSpace_one _ _).mpr ?_, hπh⟩
  -- The character `p y` is trivial on `D(X ⧸ p(Y))`.
  have hy : QuotientGroup.mk' p.range (p y) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩
  rw [diagonalizableKernelMap_def, ← hy]
  exact weightSpace_le_weightSpace_mapDomainBialgHom_comp H π.toCoalgHom _ (p y) hh

/-- The functions on `G` modulo those invariant under `D(X ⧸ p(Y))` are flat over the base. So the
invariant functions are flat too (`TauCeti.HopfIdeal.flat_coinvariants`). -/
instance flat_quotient_coinvariants_diagonalizableKernel [Module.Flat R H] :
    Module.Flat R (H ⧸ Subalgebra.toSubmodule (π.diagonalizableKernel hπ p).coinvariants) := by
  rw [diagonalizableKernel_def]
  exact (Submodule.isPure_subtype_iff_flat _).mp (isPure_subtype_coinvariants_kerOfSurjective _ _)

/-! ### Centrality -/

variable {ι : Sort*} {x : ι → H →ₐc[R] SymmetricAlgebra R R} {α : ι → X}

/-- **Centrality of `D(X ⧸ p(Y))`.** Suppose that `D(X)` normalizes homomorphisms `x i : 𝔾ₐ → G`
through characters `α i`, and that `G` is generated by `D(X)` and the `x i`: a closed subgroup
scheme containing them all is `G`. If every `α i` lies in `p(Y)`, then `D(X ⧸ p(Y))` is central
in `G`. -/
theorem isCentral_diagonalizableKernel (hx : ∀ i, (x i).HasConjugationWeight π (α i))
    (hgen : ∀ J ≤ HopfIdeal.kerOfSurjective π hπ,
      (∀ i, J.toIdeal ≤ RingHom.ker ((x i).toAlgHom : H →+* SymmetricAlgebra R R)) → J = ⊥)
    (hα : ∀ i, α i ∈ p.range) : (π.diagonalizableKernel hπ p).IsCentral := by
  rw [diagonalizableKernel_def, ← centralizerHopfIdeal_eq_bot_iff_isCentral,
    diagonalizableKernelMap_def]
  exact hgen _ (centralizerHopfIdeal_comp_le_kerOfSurjective _ hπ _) fun i ↦
    (hx i).centralizerHopfIdeal_comp_le_ker ((QuotientGroup.eq_one_iff _).mpr (hα i))

/-- Let `D(X)` normalize a closed immersion `x : 𝔾ₐ → G` through the character given by `α : X`. If
`D(X ⧸ p(Y))` is normal in `G`, for instance central, and the base ring is nonzero, then `p(Y)`
contains `α`. -/
theorem mem_range_of_isNormal_diagonalizableKernel [Nontrivial R]
    {x : H →ₐc[R] SymmetricAlgebra R R} {α : X} (hx : x.HasConjugationWeight π α)
    (hs : Function.Surjective x) (h : (π.diagonalizableKernel hπ p).IsNormal) : α ∈ p.range := by
  -- It suffices that `x` centralizes `D(X ⧸ p(Y))`, which we check on points over `B`.
  refine (QuotientGroup.eq_one_iff α).mp <| (hx.centralizerHopfIdeal_comp_le_ker_iff hs
    (QuotientGroup.mk' p.range)).mp <|
      (centralizerHopfIdeal_le_ker_iff _ (.toConv x.toAlgHom)).mpr fun B _ _ φ t ↦ ?_
  let A := CommAlgCat.of R B
  let G := _root_.CommHopfAlgCat.of R H
  let Z := CommHopfAlgCat.quotientPointsSubgroup G (π.diagonalizableKernel hπ p) A
  let U := (x.mapDomain (A := A)).range
  have hZ : Z = ((π.diagonalizableKernelMap p).mapDomain (A := A)).range :=
    (congrArg (CommHopfAlgCat.quotientPointsSubgroup G · A) (π.diagonalizableKernel_def hπ p)).trans
      (HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range _ _ A)
  have : Z.Normal := CommHopfAlgCat.quotientPointsSubgroup_normal G _ h A
  -- `Z` normalizes `U`, because `D(X)` acts on `x` through `α`.
  have hZU : Z ≤ Subgroup.normalizer (U : Set (HopfAlgebra.points (R := R) (H := H) A)) := by
    rw [hZ, Subgroup.le_normalizer_iff]
    rintro _ ⟨z, rfl⟩ _ ⟨a, rfl⟩
    obtain ⟨a, rfl⟩ := AdditiveGroup.gaPointsMulEquiv.symm.surjective a
    rw [diagonalizableKernelMap_def, mapDomain_comp, MonoidHom.comp_apply, ← ofAdd_toAdd a,
      hx.mapDomain_mul_mapDomain, mul_inv_cancel_right]
    exact ⟨_, rfl⟩
  -- `U` meets `Z` trivially, because the functions on `D(X ⧸ p(Y))` are spanned by characters.
  have hinf : Z ⊓ U = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨hz, a, rfl⟩
    have ha : a ∈ CommHopfAlgCat.quotientPointsSubgroup
        (_root_.CommHopfAlgCat.of R (SymmetricAlgebra R R))
        ((π.diagonalizableKernel hπ p).map x) A := by
      -- `CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff` is the same statement for a morphism
      -- of `CommHopfAlgCat`, so it needs `R` and `H` in one universe.
      rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker, HopfIdeal.map_toIdeal,
        Ideal.map_le_iff_le_comap]
      intro y hy
      simpa using (CommHopfAlgCat.mem_quotientPointsSubgroup_iff G _ A _).mp hz y hy
    rw [diagonalizableKernel_def,
      HopfIdeal.map_eq_augmentation_of_groupLikeSetSpan_quotient_eq_top hs
        (groupLikeSetSpan_quotient_kerOfSurjective_eq_top _ _)] at ha
    rw [CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation _ A ha, map_one]
    exact one_mem _
  have ht : ((MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range)).comp π).mapDomain t ∈
      Z := by
    rw [hZ, diagonalizableKernelMap_def]
    exact ⟨t, rfl⟩
  rw [mapValue_toConv_toAlgHom]
  exact Subgroup.mem_centralizer_iff.mp (le_centralizer_of_le_normalizer_of_inf_eq_bot hZU
    Subgroup.le_normalizer_of_normal hinf ht) _ ⟨_, rfl⟩

section Iff

variable [Nontrivial R] (hx : ∀ i, (x i).HasConjugationWeight π (α i))
  (hs : ∀ i, Function.Surjective (x i))
  (hgen : ∀ J ≤ HopfIdeal.kerOfSurjective π hπ,
    (∀ i, J.toIdeal ≤ RingHom.ker ((x i).toAlgHom : H →+* SymmetricAlgebra R R)) → J = ⊥)

include hx hs hgen

/-- **When `D(X ⧸ p(Y))` is normal.** Let `D(X)` normalize closed immersions `x i : 𝔾ₐ → G` through
characters `α i`, let `G` be generated by `D(X)` and the `x i`, and let the base ring be nonzero.
Then `D(X ⧸ p(Y))` is normal in `G` exactly when `p(Y)` contains every `α i`. So it is central as
soon as it is normal (`isCentral_diagonalizableKernel_iff`). -/
theorem isNormal_diagonalizableKernel_iff :
    (π.diagonalizableKernel hπ p).IsNormal ↔ ∀ i, α i ∈ p.range :=
  ⟨fun h i ↦ π.mem_range_of_isNormal_diagonalizableKernel hπ p (hx i) (hs i) h,
    fun h ↦ HopfIdeal.IsCentral.isNormal (H := _root_.CommHopfAlgCat.of R H)
      (π.isCentral_diagonalizableKernel hπ p hx hgen h)⟩

/-- **When `D(X ⧸ p(Y))` is central.** Let `D(X)` normalize closed immersions `x i : 𝔾ₐ → G` through
characters `α i`, let `G` be generated by `D(X)` and the `x i`, and let the base ring be nonzero.
Then `D(X ⧸ p(Y))` is central in `G` exactly when `p(Y)` contains every `α i`. -/
theorem isCentral_diagonalizableKernel_iff :
    (π.diagonalizableKernel hπ p).IsCentral ↔ ∀ i, α i ∈ p.range :=
  ⟨fun h ↦ (π.isNormal_diagonalizableKernel_iff hπ p hx hs hgen).mp
      (HopfIdeal.IsCentral.isNormal (H := _root_.CommHopfAlgCat.of R H) h),
    π.isCentral_diagonalizableKernel hπ p hx hgen⟩

end Iff

end Subgroup

/-! ### The quotient and its torus -/

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{max u v} R} [Module.Flat R H]
  {X Y : Type v} [CommGroup X] [CommGroup Y]
  (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π) (p : Y →* X)

/-- **The sequence `1 → D(X ⧸ p(Y)) → G → G ⧸ D(X ⧸ p(Y)) → 1` is exact** when `D(X ⧸ p(Y))` is
finite and normal in `G`. -/
theorem isShortExact_coinvariantsι_diagonalizableKernelMap {Y : Type*} [CommGroup Y] (p : Y →* X)
    [Finite (X ⧸ p.range)] (hI : (π.diagonalizableKernel hπ p).IsNormal) :
    CommHopfAlgCat.IsShortExact (CommHopfAlgCat.coinvariantsι hI)
      (_root_.CommHopfAlgCat.ofHom (π.diagonalizableKernelMap p)) where
  faithfullyFlat := CommHopfAlgCat.faithfullyFlat_coinvariantsι_of_finite hI
  surjective := π.diagonalizableKernelMap_surjective hπ p
  ker_eq := by
    ext h
    rw [mem_ker_toAlgHom_toRingHom, _root_.CommHopfAlgCat.hom_ofHom,
      CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_of_finite, HopfIdeal.mem_toIdeal,
      mem_diagonalizableKernel]

variable (hp : Function.Injective p)

include hp in
/-- The homomorphism `D(X) → G → G ⧸ D(X ⧸ p(Y))` factors uniquely through `D(X) → D(Y)`. -/
private theorem existsUnique_comp_mapDomainBialgHom_eq
    (hI : (π.diagonalizableKernel hπ p).IsNormal) :
    ∃! ρ : CommHopfAlgCat.coinvariants hI ⟶ _root_.CommHopfAlgCat.of R (MonoidAlgebra R Y),
      ρ ≫ _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p) =
        CommHopfAlgCat.coinvariantsι hI ≫ _root_.CommHopfAlgCat.ofHom π := by
  have hker := kernelHopfIdeal_mapDomainBialgHom_of_range_eq_ker R p (QuotientGroup.mk' p.range)
    (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _).symm
  refine (CommHopfAlgCat.existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat
    (_root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p)) _
    (isShortExact_mapDomainBialgHom R p (QuotientGroup.mk' p.range) hp
      (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _).symm).faithfullyFlat).mpr ?_
  rw [CommHopfAlgCat.kernelHopfIdeal_comp, hker]
  refine (HopfIdeal.map_mono _ (CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_le hI)).trans ?_
  rw [HopfIdeal.map_le_iff]
  intro h hh
  rw [mem_diagonalizableKernel, diagonalizableKernelMap_apply] at hh
  exact (HopfIdeal.mem_kerOfSurjective _ _).mpr hh

/-- The coordinate map of the homomorphism `D(Y) → G ⧸ D(X ⧸ p(Y))` whose composite with
`D(X) → D(Y)` is `D(X) → G → G ⧸ D(X ⧸ p(Y))`. -/
noncomputable def quotientDiagonalizableMap (hI : (π.diagonalizableKernel hπ p).IsNormal) :
    CommHopfAlgCat.coinvariants hI ⟶ _root_.CommHopfAlgCat.of R (MonoidAlgebra R Y) :=
  (π.existsUnique_comp_mapDomainBialgHom_eq hπ p hp hI).choose

/-- The homomorphism `G → G ⧸ D(X ⧸ p(Y))` restricts to `D(X) → D(Y)`. -/
@[reassoc (attr := simp)]
theorem quotientDiagonalizableMap_comp_mapDomainBialgHom
    (hI : (π.diagonalizableKernel hπ p).IsNormal) :
    π.quotientDiagonalizableMap hπ p hp hI ≫
        _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p) =
      CommHopfAlgCat.coinvariantsι hI ≫ _root_.CommHopfAlgCat.ofHom π :=
  (π.existsUnique_comp_mapDomainBialgHom_eq hπ p hp hI).choose_spec.1

/-- `quotientDiagonalizableMap` is the only homomorphism `D(Y) → G ⧸ D(X ⧸ p(Y))` whose composite
with the homomorphism `D(X) → D(Y)` induced by `p` is `D(X) → G → G ⧸ D(X ⧸ p(Y))`. -/
theorem eq_quotientDiagonalizableMap (hI : (π.diagonalizableKernel hπ p).IsNormal)
    {ρ : CommHopfAlgCat.coinvariants hI ⟶ _root_.CommHopfAlgCat.of R (MonoidAlgebra R Y)}
    (hρ : ρ ≫ _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p) =
      CommHopfAlgCat.coinvariantsι hI ≫ _root_.CommHopfAlgCat.ofHom π) :
    ρ = π.quotientDiagonalizableMap hπ p hp hI :=
  (π.existsUnique_comp_mapDomainBialgHom_eq hπ p hp hI).choose_spec.2 ρ hρ

/-- The restriction of a function on the quotient to `D(Y)`, pulled back to `D(X)`, is the
restriction to `D(X)` of its pullback to `G`. -/
@[simp]
theorem mapDomainBialgHom_quotientDiagonalizableMap_apply
    (hI : (π.diagonalizableKernel hπ p).IsNormal)
    (h : CommHopfAlgCat.coinvariants hI) :
    MonoidAlgebra.mapDomainBialgHom R p ((π.quotientDiagonalizableMap hπ p hp hI).hom h) =
      π ((CommHopfAlgCat.coinvariantsι hI).hom h) := by
  simpa only [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom, comp_apply] using
    congrArg (fun f ↦ f.hom h) (π.quotientDiagonalizableMap_comp_mapDomainBialgHom hπ p hp hI)

/-- **`D(Y) → G ⧸ D(X ⧸ p(Y))` is a closed immersion.** -/
theorem quotientDiagonalizableMap_surjective (hI : (π.diagonalizableKernel hπ p).IsNormal) :
    Function.Surjective (π.quotientDiagonalizableMap hπ p hp hI).hom := by
  refine (LinearMap.range_eq_top (f := (π.quotientDiagonalizableMap hπ p hp hI).hom.toLinearMap)).mp
    ((Submodule.eq_top_iff_forall_basis_mem (MonoidAlgebra.basis Y R)).mpr fun y ↦ ?_)
  obtain ⟨h, hmem, hh⟩ := π.exists_mem_coinvariants_diagonalizableKernel_map_eq_single hπ p y
  refine ⟨⟨h, hmem⟩, MonoidAlgebra.mapDomainBialgHom_injective_of_injective R hp ?_⟩
  refine (π.mapDomainBialgHom_quotientDiagonalizableMap_apply hπ p hp hI ⟨h, hmem⟩).trans ?_
  rw [CommHopfAlgCat.hopfSubalgebraι_apply, hh]
  simp

section RootGroups

/-! ### Root groups of the quotient -/

/-- **Root groups embed in the quotient.** Let `M` be an `R`-module, and let `x : V → G` be a closed
immersion of the group scheme `V` with functions `SymmetricAlgebra R M`, for instance of `𝔾ₐ`. Then
the composite `V → G → G ⧸ D(X ⧸ p(Y))` is a closed immersion too, when `D(X ⧸ p(Y))` is finite. -/
theorem coinvariantsι_diagonalizableKernel_comp_surjective {M : Type w} [AddCommMonoid M]
    [Module R M] {H : _root_.CommHopfAlgCat.{max u w} R} [Module.Flat R H] {X Y : Type*}
    [CommGroup X] [CommGroup Y] (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)
    (p : Y →* X) [Finite (X ⧸ p.range)] {x : H ⟶ _root_.CommHopfAlgCat.of R (SymmetricAlgebra R M)}
    (hI : (π.diagonalizableKernel hπ p).IsNormal) (hx : Function.Surjective x.hom) :
    Function.Surjective (CommHopfAlgCat.coinvariantsι hI ≫ x).hom :=
  CommHopfAlgCat.coinvariantsι_comp_surjective_of_groupLikeSetSpan_quotient_eq_top hI hx <| by
    rw [diagonalizableKernel_def]
    exact groupLikeSetSpan_quotient_kerOfSurjective_eq_top _ _

/-- **The roots of the quotient.** If `D(X)` normalizes `x : 𝔾ₐ → G` through `p β`, then `D(Y)`
normalizes the composite `𝔾ₐ → G → G ⧸ D(X ⧸ p(Y))` through `β`. -/
theorem hasConjugationWeight_quotientDiagonalizableMap
    {x : H →ₐc[R] SymmetricAlgebra R R} {β : Y}
    (hI : (π.diagonalizableKernel hπ p).IsNormal) (h : x.HasConjugationWeight π (p β)) :
    -- The Hopf structure on the coinvariants depends on `hI`, so it is not an instance.
    letI := (CommHopfAlgCat.coinvariants hI).hopfAlgebra
    (x.comp (CommHopfAlgCat.coinvariantsι hI).hom).HasConjugationWeight
      (π.quotientDiagonalizableMap hπ p hp hI).hom β := by
  let := (CommHopfAlgCat.coinvariants hI).hopfAlgebra
  have hτ : (MonoidAlgebra.mapDomainBialgHom R p).comp
      (π.quotientDiagonalizableMap hπ p hp hI).hom =
      π.comp (CommHopfAlgCat.coinvariantsι hI).hom := by
    simpa only [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom] using
      congrArg (·.hom) (π.quotientDiagonalizableMap_comp_mapDomainBialgHom hπ p hp hI)
  refine (hasConjugationWeight_mapDomainBialgHom_comp_iff hp).mp ?_
  rw [hτ]
  exact h.comp (CommHopfAlgCat.coinvariantsι hI).hom

end RootGroups

end BialgHom
