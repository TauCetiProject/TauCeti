/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Support
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift

/-!
# Poincaré duals are carried by the neighbourhoods of their supports

Let `M` be a closed manifold of dimension `n` with a homological orientation, and `p + q = n`. If
the Poincaré dual `[M] ⌢ α` of a class `α` is carried by an open set `V`, then `α` vanishes on the
complement of a compact subset of `V`
(`TauCeti.HomologicalOrientation.exists_singularCohomologyπ_eq_of_singularCapAddHom_mem_range`).
This file proves the converse. If `α` restricts to zero on `M ∖ K` for a compact `K ⊆ V`, then by
the exact sequence of the pair `(M, M ∖ K)` it comes from a relative class of `Hᵖ(M, M ∖ K)`, whose
cap product with the fundamental class is formed inside `V`
(`TauCeti.HomologicalOrientation.singularCapAddHom_singularCohomologyπ_mem_range`). So

`[M] ⌢ α` is carried by `V` exactly when `α` vanishes on `M ∖ K` for some compact `K ⊆ V`.

The result is stated for cohomology with values in any module
(`TauCeti.HomologicalOrientation.singularCapAddHom_mem_range_iff`), and for integral cohomology in
the convention of the cup pairing
(`TauCeti.HomologicalOrientation.singularCapLinearMap_mem_range_iff`).

The transition classes of circle bundles (`TauCeti.circleBundleTransitionClass`), which act on
`Spinᶜ` structures and on classes of vector fields, are in a third presentation of integral
cohomology: chain coefficients and cochain values `ℤ`, with the `ℤ`-linear structure found by
instance search. Poincaré duality in this presentation is
`TauCeti.HomologicalOrientation.intCohomologyPoincareDualEquiv`.

## Main definitions

* `TauCeti.HomologicalOrientation.intCohomologyPoincareDualEquiv`: the Poincaré duality isomorphism
  `Hᵖ(M; ℤ) ≃ H_q(M; ℤ)` on the cohomology with coefficients `ModuleCat.of ℤ ℤ`.

## Main results

* `TauCeti.HomologicalOrientation.singularCapAddHom_mem_range_iff`,
  `TauCeti.HomologicalOrientation.singularCapLinearMap_mem_range_iff` and
  `TauCeti.HomologicalOrientation.intCohomologyPoincareDualEquiv_mem_range_iff`: a Poincaré dual is
  carried by an open set exactly when the class vanishes away from a compact subset of it.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3: Poincaré duality (Theorem 3.35) and the naturality of the duality maps along
  inclusions of open sets used in its proof (Lemma 3.36).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Module TopologicalSpace Topology Set AlgebraicTopology

namespace TauCeti.HomologicalOrientation

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)

/-- **The Poincaré dual of a class supported in a compact set is carried by its open
neighbourhoods.** On a closed oriented manifold `M`, let `K` be a compact subset of an open `V`. If
`α ∈ Hᵖ(M; L)` is the image of a relative class of `Hᵖ(M, M ∖ K; L)`, then `[M] ⌢ α` lies in the
image of `H_q(V; L)`. -/
theorem singularCapAddHom_singularCohomologyπ_mem_range (L : ModuleCat.{0} ℤ) {p q : ℕ}
    (h : p + q = n) {K : Set M} (hK : IsCompact K) (V : Opens M) (hKV : K ⊆ V)
    (γ : (TopPair.ofSubset (Kᶜ : Set (TopCat.of M))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    (TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom h (o.fundamentalClass hn)
        ((TopPair.ofSubset (Kᶜ : Set (TopCat.of M))).singularCohomologyπ _ ℤ L p γ) ∈
      Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of V ⟶ TopCat.of M)).hom := by
  have hj : IsOpenEmbedding (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M)) :=
    V.isOpenEmbedding'
  let μ := o.relativeClassFamily hn
  -- `K` is the image of a compact subset `K'` of `V`.
  obtain ⟨K', rfl⟩ : ∃ K' : Compacts (TopCat.of V),
      (K'.map _ (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))).hom.continuous :
        Set M) = K :=
    ⟨⟨Subtype.val ⁻¹' K, V.isOpenEmbedding'.isInducing.isCompact_preimage' hK
      (by simpa using hKV)⟩, image_preimage_eq_of_subset (by simpa using hKV)⟩
  let β := (TopCat.singularCohomologyComplCompactsMapIso _ ℤ L hj K' p).hom γ
  refine ⟨(μ.comap hj).capOn L K' p q h β, ?_⟩
  have hext := ConcreteCategory.congr_hom
    (μ.capOn_comap_comp_singularHomologyMap L hj h K') β
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, μ.capOn_apply L,
    relativeClassFamily_apply, ← o.singularHomologyπ_fundamentalClass hn, Iso.hom_inv_id_apply]
    at hext
  refine hext.trans ?_
  exact ((TopCat.singularCapAddHom_apply ..).trans (ConcreteCategory.congr_hom
    (TopPair.singularCap_singularCohomologyπ _ ℤ (ρ_ _).inv (ρ_ L).hom p q n h γ)
      (o.fundamentalClass hn))).symm

/-- **When a Poincaré dual is carried by an open set.** On a closed oriented manifold `M`, the
Poincaré dual `[M] ⌢ α` of `α ∈ Hᵖ(M; L)` lies in the image of `H_q(V; L)`, for an open `V`, exactly
when `α` restricts to zero on the complement of some compact subset of `V`. -/
theorem singularCapAddHom_mem_range_iff (L : ModuleCat.{0} ℤ) {p q : ℕ} (h : p + q = n)
    (V : Opens M)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    (TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom h (o.fundamentalClass hn) α ∈
        Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of V ⟶ TopCat.of M)).hom ↔
      ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧ TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of (Kᶜ : Set M) ⟶ TopCat.of M) p α = 0 := by
  constructor
  · intro hα
    obtain ⟨K, hK, hKV, γ, rfl⟩ :=
      o.exists_singularCohomologyπ_eq_of_singularCapAddHom_mem_range hn L h V α hα
    exact ⟨K, hK, hKV, TopPair.singularCohomologyπ_comp_singularCohomologyMap_apply _ _ _ _ _ γ⟩
  · rintro ⟨K, hK, hKV, hα⟩
    obtain ⟨γ, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
      ((TopPair.ofSubset (Kᶜ : Set (TopCat.of M))).singularCohomology_exact_space
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) α hα
    exact o.singularCapAddHom_singularCohomologyπ_mem_range hn L h hK V hKV γ

/- The cap product is stated with the `ℤ`-linear structure `ModuleCat.instLinear` of `ModuleCat ℤ`
as a category of modules; instance search would otherwise find the `ℤ`-linear structure
`Linear.preadditiveIntLinear` of a preadditive category instead. -/
attribute [local instance 1100] ModuleCat.instLinear in
/-- **When an integral Poincaré dual is carried by an open set.** On a closed oriented manifold `M`,
the Poincaré dual `[M]_ℤ ⌢ α` of `α ∈ Hᵖ(M; ℤ)` lies in the image of `H_q(V; ℤ)`, for an open `V`,
exactly when `α` restricts to zero on the complement of some compact subset of `V`. -/
theorem singularCapLinearMap_mem_range_iff {p q : ℕ} (h : p + q = n) (V : Opens M)
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p) :
    (TopCat.of M).singularCapLinearMap ℤ h (o.intFundamentalClass hn) α ∈ Set.range
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of V ⟶ TopCat.of M)).hom ↔
      ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧ TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of (Kᶜ : Set M) ⟶ TopCat.of M) p α = 0 := by
  obtain ⟨α', rfl⟩ := ((TopCat.of M).integralCohomologyEquiv p).surjective α
  rw [o.singularCapLinearMap_intFundamentalClass_integralCohomologyEquiv hn h α']
  refine (o.singularCapAddHom_mem_range_iff hn _ h V α').trans ?_
  simp only [← TopCat.integralCohomologyEquiv_naturality, map_eq_zero_iff _
    (LinearEquiv.injective _)]

/-- **Poincaré duality for cohomology with coefficients `ModuleCat.of ℤ ℤ`**: the isomorphism
`Hᵖ(M; ℤ) ≃ H_q(M; ℤ)`, `p + q = n`, of a closed oriented manifold, on the presentation of integral
cohomology in which transition classes of circle bundles are formed. It reads a class with
coefficients `ULift ℤ` (`TopCat.uliftIntCohomologyIso`), as Chern classes are formed, then in unit
coefficients (`TopCat.uliftIntegralCohomologyEquiv`), and applies
`TauCeti.HomologicalOrientation.poincareDualEquiv`. -/
def intCohomologyPoincareDualEquiv {p q : ℕ} (h : p + q = n) :
    (TopCat.of M).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) p ≃ₗ[ℤ]
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
        (TopCat.of M) :=
  ((TopCat.of M).uliftIntCohomologyIso p).symm.toLinearEquiv ≪≫ₗ
    (TopCat.of M).uliftIntegralCohomologyEquiv p ≪≫ₗ o.poincareDualEquiv hn h

/-- The Poincaré dual of a class is that of its reading in unit coefficients. -/
theorem intCohomologyPoincareDualEquiv_apply {p q : ℕ} (h : p + q = n)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) p) :
    o.intCohomologyPoincareDualEquiv hn h α =
      o.poincareDualEquiv hn h ((TopCat.of M).uliftIntegralCohomologyEquiv p
        (((TopCat.of M).uliftIntCohomologyIso p).inv α)) :=
  (rfl)

/-- **When a Poincaré dual is carried by an open set**, for cohomology with coefficients
`ModuleCat.of ℤ ℤ`: the Poincaré dual of `α ∈ Hᵖ(M; ℤ)` lies in the image of `H_q(V; ℤ)`, for an
open `V`, exactly when `α` restricts to zero on the complement of some compact subset of `V`. -/
theorem intCohomologyPoincareDualEquiv_mem_range_iff {p q : ℕ} (h : p + q = n) (V : Opens M)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) p) :
    o.intCohomologyPoincareDualEquiv hn h α ∈ Set.range
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of V ⟶ TopCat.of M)).hom ↔
      ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧ TopCat.singularCohomologyMap
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of (Kᶜ : Set M) ⟶ TopCat.of M) p α = 0 := by
  rw [intCohomologyPoincareDualEquiv_apply, poincareDualEquiv_apply,
    singularCapLinearMap_mem_range_iff]
  refine exists_congr fun K ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← TopCat.uliftIntegralCohomologyEquiv_naturality, map_eq_zero_iff _
    (LinearEquiv.injective _), ← ConcreteCategory.comp_apply,
    ← TopCat.uliftIntCohomologyIso_inv_naturality, ConcreteCategory.comp_apply]
  exact map_eq_zero_iff _
    ((TopCat.of (Kᶜ : Set M)).uliftIntCohomologyIso p).symm.toLinearEquiv.injective

end TauCeti.HomologicalOrientation
