/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Recollement
public import TauCeti.Examples.AlgebraicGeometry.Sites.Etale.OpenClosed
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Examples of derived étale localization with supports

This file records two concrete illustrations of derived étale localization with supports:

1. For the origin `i : Spec k ⟶ 𝔸¹` and its open complement `j : 𝔾_m ⟶ 𝔸¹`, we obtain both
   distinguished localization triangles in `D(𝔸¹, Λ)` and verify that for any étale `Λ`-module
   sheaf `F` on `𝔾_m` placed in degree `0`, derived `j_!(F[0])` has `H⁰ ≅ j_! F`, vanishing
   cohomology in all nonzero degrees, and vanishing derived stalk at any geometric point over the
   origin.
2. For any commutative ring `R` and any element `p : R` (for instance `p` in `ℤ_p`), the closed
   immersions `Spec (R / (p)) ⟶ Spec R` and `Spec (R / (p²)) ⟶ Spec R` have the same underlying
   closed subset `V(p) = V(p²)`, yielding a canonical natural isomorphism between their derived
   support localization triangles in `D(Spec R, Λ)` without requiring a scheme morphism from
   `Spec (R / (p²))` to `Spec (R / (p))`.
-/

public noncomputable section

universe u w₁ w₂ w₃ w₄

open CategoryTheory DerivedCategory Limits Pretriangulated AlgebraicGeometry Scheme Polynomial
  TauCeti.AlgebraicGeometry.Scheme

namespace TauCeti.Examples.SupportLocalization

section AffineLine

open TauCeti.Examples.ExtensionByZeroAffineLine

variable (k : Type u) [Field k] (Λ : Type u) [Ring Λ]
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology
    (Spec (.of (Localization.Away (X : k[X]))))) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology (Spec (.of k[X]))) (ModuleCat.{u} Λ))]

/-- The derived open–closed localization triangle `j_! j^* K ⟶ K ⟶ i_* i^* K ⟶ (j_! j^* K)⟦1⟧`
on `𝔸¹` for `𝔾_m` and the origin. -/
theorem affineLine_openClosedTriangle_distinguished
    [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology (Spec (.of k))) (ModuleCat.{u} Λ))]
    (K : DerivedCategory (Sheaf (smallEtaleTopology (Spec (.of k[X]))) (ModuleCat.{u} Λ))) :
    ((j k).smallEtaleOpenClosedTriangle Λ (i k) (isCompl_range_i_range_j k)).obj K ∈
      distTriang _ :=
  (j k).smallEtaleOpenClosedTriangle_distinguished Λ (i k) (isCompl_range_i_range_j k) K

/-- The derived support localization triangle `i_* Ri^! K ⟶ K ⟶ Rj_* j^* K ⟶ (i_* Ri^! K)⟦1⟧`
on `𝔸¹` for `𝔾_m` and the origin. -/
theorem affineLine_supportTriangle_distinguished
    [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology (Spec (.of k))) (ModuleCat.{u} Λ))]
    (K : DerivedCategory (Sheaf (smallEtaleTopology (Spec (.of k[X]))) (ModuleCat.{u} Λ))) :
    ((j k).smallEtaleSupportTriangle Λ (i k) (isCompl_range_i_range_j k)).obj K ∈
      distTriang _ :=
  (j k).smallEtaleSupportTriangle_distinguished Λ (i k) (isCompl_range_i_range_j k) K

/-- For a sheaf `F` on `𝔾_m` placed in degree `0`, `H⁰(j_!(F[0])) ≅ j_! F`. -/
def affineLineDerivedExtensionByZeroSingleHomologyZeroIso
    (F : Sheaf (smallEtaleTopology (Spec (.of (Localization.Away (X : k[X])))))
      (ModuleCat.{u} Λ)) :
    (homologyFunctor _ 0).obj
        (((j k).smallEtaleDerivedExtensionByZero Λ).obj ((singleFunctor _ 0).obj F)) ≅
      ((j k).smallEtaleExtensionByZero (ModuleCat.{u} Λ)).obj F :=
  (j k).smallEtaleDerivedExtensionByZeroSingleHomologyZeroIso Λ F

/-- For a sheaf `F` on `𝔾_m` placed in degree `0`, `Hⁿ(j_!(F[0])) = 0` for all `n ≠ 0`. -/
theorem affineLine_isZero_homologyFunctor_derivedExtensionByZero_single_of_ne
    (F : Sheaf (smallEtaleTopology (Spec (.of (Localization.Away (X : k[X])))))
      (ModuleCat.{u} Λ)) {n : ℤ} (hn : n ≠ 0) :
    IsZero ((homologyFunctor _ n).obj
      (((j k).smallEtaleDerivedExtensionByZero Λ).obj ((singleFunctor _ 0).obj F))) :=
  (j k).isZero_homologyFunctor_smallEtaleDerivedExtensionByZero_single_of_ne Λ F hn

/-- For a sheaf `F` on `𝔾_m` placed in degree `0`, the derived stalk of `j_!(F[0])` at any
geometric point over the origin of `𝔸¹` vanishes. -/
theorem affineLine_isZero_derivedEtaleStalk_derivedExtensionByZero_single_of_origin
    [HasDerivedCategory.{w₄} (ModuleCat.{u} Λ)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of k[X])) (hs : ∀ z, s z = origin k)
    (F : Sheaf (smallEtaleTopology (Spec (.of (Localization.Away (X : k[X])))))
      (ModuleCat.{u} Λ)) :
    IsZero ((etaleStalk Λ s).mapDerivedCategory.obj
      (((j k).smallEtaleDerivedExtensionByZero Λ).obj ((singleFunctor _ 0).obj F))) :=
  (j k).isZero_derivedEtaleStalk_smallEtaleDerivedExtensionByZero_obj_of_notMem_range Λ
    ((hs default).symm ▸ origin_notMem_range_j k) _

end AffineLine

section PrincipalThickening

variable (R : Type u) [CommRing R] (p : R) (Λ : Type u) [Ring Λ]

/-- The closed immersion `Spec (R / (p)) ⟶ Spec R`. -/
abbrev closedPrincipal : Spec (.of (R ⧸ Ideal.span {p})) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {p})))

/-- The closed immersion `Spec (R / (p²)) ⟶ Spec R`. -/
abbrev closedPrincipalSq : Spec (.of (R ⧸ Ideal.span {p ^ 2})) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {p ^ 2})))

/-- The open complement `Spec R[1/p] ⟶ Spec R`. -/
abbrev openAway : Spec (.of (Localization.Away p)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away p)))

instance : IsClosedImmersion (closedPrincipal R p) :=
  .spec_of_surjective _ Ideal.Quotient.mk_surjective

instance : IsClosedImmersion (closedPrincipalSq R p) :=
  .spec_of_surjective _ Ideal.Quotient.mk_surjective

private lemma range_specQuotient (I : Ideal R) :
    Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) =
      PrimeSpectrum.zeroLocus (I : Set R) :=
  (range_comap_of_surjective _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).trans
    (by rw [Ideal.mk_ker])

lemma range_closedPrincipal_eq_range_closedPrincipalSq :
    Set.range (closedPrincipal R p) = Set.range (closedPrincipalSq R p) := by
  rw [closedPrincipal, closedPrincipalSq, range_specQuotient, range_specQuotient]
  ext q
  simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
    Ideal.span_singleton_le_iff_mem]
  exact (q.isPrime.pow_mem_iff_mem 2 (by decide)).symm

lemma isCompl_range_closedPrincipal_openAway :
    IsCompl (Set.range (closedPrincipal R p)) (Set.range (openAway R p)) := by
  have h1 : Set.range (closedPrincipal R p) =
      (PrimeSpectrum.basicOpen p : Set (PrimeSpectrum R))ᶜ := by
    rw [closedPrincipal, range_specQuotient]
    ext q
    simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
      Ideal.span_singleton_le_iff_mem, Set.mem_compl_iff, SetLike.mem_coe,
      PrimeSpectrum.mem_basicOpen, not_not]
  have h2 : Set.range (openAway R p) = (PrimeSpectrum.basicOpen p : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range _ _
  rw [h1, h2]
  exact isCompl_compl.symm

/-- Replacing `(p)` by `(p²)` on `Spec R` leaves the derived support localization triangle
canonically unchanged, without requiring any scheme morphism `Spec (R / (p²)) ⟶ Spec (R / (p))`. -/
def principalSqSupportTriangleIso
    [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology (Spec (.of (Localization.Away p))))
      (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology (Spec (.of R))) (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology (Spec (.of (R ⧸ Ideal.span {p}))))
      (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology (Spec (.of (R ⧸ Ideal.span {p ^ 2}))))
      (ModuleCat.{u} Λ))] :
    (openAway R p).smallEtaleSupportTriangle Λ (closedPrincipal R p)
        (isCompl_range_closedPrincipal_openAway R p) ≅
      (openAway R p).smallEtaleSupportTriangle Λ (closedPrincipalSq R p)
        ((range_closedPrincipal_eq_range_closedPrincipalSq R p) ▸
          isCompl_range_closedPrincipal_openAway R p) :=
  (openAway R p).smallEtaleSupportTriangleIsoOfRangeEq Λ
    (closedPrincipal R p) (closedPrincipalSq R p)
    (isCompl_range_closedPrincipal_openAway R p)
    (range_closedPrincipal_eq_range_closedPrincipalSq R p)

end PrincipalThickening

end TauCeti.Examples.SupportLocalization
