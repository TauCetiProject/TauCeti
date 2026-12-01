/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.InfiniteHaar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.Haar

/-!
# The normalized Haar measure on the ideles

For a number field `K`, the normalized Haar measure `d^×x` on the idele group `𝔸_K^×` is the
product of the archimedean factor `d^×x_∞` on the infinite ideles `K_∞ˣ`
(`TauCeti.GlobalNumberFields.infiniteIdeleHaar`: `dx / |x|` at the real places and
`2 dx dy / (x² + y²)` at the complex places) and the Haar measure `d^×x_f` on the finite ideles
`𝔸_{K,f}ˣ` giving the everywhere-integral finite ideles `Ôˣ = ∏_v 𝒪_vˣ` mass one, carried to
`𝔸_K^×` by the isomorphism of topological groups `𝔸_K^× ≃ K_∞ˣ × 𝔸_{K,f}ˣ`
(`ContinuousMulEquiv.prodUnits`). By
`IsDedekindDomain.FiniteAdeleRing.haarMeasure_integralUnits_eq_map_restrictedHaar`, `d^×x_f` is
the restricted product of the local Haar measures `d^×x_v` on `K_vˣ` with `d^×x_v(𝒪_vˣ) = 1`, so
`d^×x` is the measure of AdelicAlgebraicGroups §0.4, "Normalized Haar measure on the ideles".

## Main definitions

* `TauCeti.GlobalNumberFields.ideleHaar K`: the Haar measure `d^×x` on `𝔸_K^×`.

## Main results

* `TauCeti.GlobalNumberFields.isHaarMeasure_ideleHaar`: `d^×x` is a Haar measure.
* `TauCeti.GlobalNumberFields.ideleHaar_eq_map_prod_restrictedHaar`: its finite factor is the
  restricted product of local Haar measures `d^×x_v` with `d^×x_v(𝒪_vˣ) = 1`.
* `TauCeti.GlobalNumberFields.ideleHaar_preimage_prod`: the ideles with infinite part in `s` and
  finite part in `t` have mass `d^×x_∞(s) · d^×x_f(t)`.
* `TauCeti.GlobalNumberFields.ideleHaar_preimage_prod_integralUnits`: `d^×x` of `Ôˣ` times a set
  `s` of infinite ideles is `d^×x_∞(s)`; in the mixed space, it is the `TauCeti.mixedMultHaar`
  mass of the box (`ideleHaar_preimage_mixedSpace_prod_integralUnits`).
* `TauCeti.GlobalNumberFields.ideleHaar_box_one_exp_one`: `Ôˣ` times the box with `[1, e]` at the
  real places and `1 ≤ |z| ≤ e` at the complex places has mass `(4π) ^ r₂`; over `ℚ`,
  `d^×x(∏_p ℤ_pˣ × [1, e]) = 1` (`ideleHaar_rat_box_one_exp_one`).
-/

public section

noncomputable section

open MeasureTheory Measure NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  IsDedekindDomain

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- The idele group is the product of the infinite and the finite ideles:
`𝔸_K^× ≃ₜ* K_∞ˣ × 𝔸_{K,f}ˣ`. -/
def ideleContinuousMulEquivProd :
    IdeleGroup (𝓞 K) K ≃ₜ* (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ :=
  ContinuousMulEquiv.prodUnits _ _

/-- **The normalized Haar measure `d^×x` on the ideles**: the product of the archimedean factor
`d^×x_∞` and the Haar measure on the finite ideles giving `Ôˣ = ∏_v 𝒪_vˣ` mass one, through
`𝔸_K^× ≃ K_∞ˣ × 𝔸_{K,f}ˣ`. -/
def ideleHaar : Measure (IdeleGroup (𝓞 K) K) :=
  ((infiniteIdeleHaar K).prod
    (haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K))).map
    (ideleContinuousMulEquivProd K).symm

theorem ideleHaar_def : ideleHaar K =
    ((infiniteIdeleHaar K).prod
      (haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K))).map
      (ideleContinuousMulEquivProd K).symm :=
  (rfl)

instance isHaarMeasure_ideleHaar : (ideleHaar K).IsHaarMeasure := by
  rw [ideleHaar_def]
  exact ContinuousMulEquiv.isHaarMeasure_map _ _

open RestrictedProduct in
/-- **The finite factor of `d^×x` is a restricted product.** For local Haar measures `μ v` on
`K_vˣ` with `μ v (𝒪_vˣ) = 1` at every finite place, `d^×x` is the product of `d^×x_∞` and the
restricted product of the `μ v`, carried to `𝔸_K^×` by `𝔸_K^× ≃ K_∞ˣ × Πʳ_v [K_vˣ, 𝒪_vˣ]`. -/
theorem ideleHaar_eq_map_prod_restrictedHaar
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)]
    (μ : ∀ v : HeightOneSpectrum (𝓞 K), Measure (v.adicCompletion K)ˣ) [∀ v, (μ v).IsHaarMeasure]
    (hμ : ∀ v, μ v (Submonoid.ofClass (v.adicCompletionIntegers K)).units = 1) :
    ideleHaar K = ((infiniteIdeleHaar K).prod
      ((restrictedHaar (fun v : HeightOneSpectrum (𝓞 K) ↦
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units) μ (.of_forall hμ)).map
          (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K).symm)).map
      (ideleContinuousMulEquivProd K).symm := by
  rw [ideleHaar_def, FiniteAdeleRing.haarMeasure_integralUnits_eq_map_restrictedHaar _ K μ hμ]

variable {K}

/-- **`d^×x` of a product set.** The ideles whose infinite part lies in a measurable set `s` and
whose finite part lies in a measurable set `t` have mass `d^×x_∞(s) · d^×x_f(t)`. -/
theorem ideleHaar_preimage_prod {s : Set (InfiniteAdeleRing K)ˣ}
    {t : Set (FiniteAdeleRing (𝓞 K) K)ˣ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ideleHaar K (ideleContinuousMulEquivProd K ⁻¹' s ×ˢ t) =
      infiniteIdeleHaar K s *
        haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K) t := by
  rw [ideleHaar_def, map_apply (map_continuous _).measurable
    (measurableSet_preimage (map_continuous _).measurable (hs.prod ht)), ← Set.preimage_comp]
  simp [prod_prod]

/-- **`d^×x` of `Ôˣ` times a set of infinite ideles.** The ideles with infinite part in a
measurable set `s` and every finite component in `𝒪_vˣ` have mass `d^×x_∞(s)`. -/
theorem ideleHaar_preimage_prod_integralUnits {s : Set (InfiniteAdeleRing K)ˣ}
    (hs : MeasurableSet s) :
    ideleHaar K
        (ideleContinuousMulEquivProd K ⁻¹' s ×ˢ (FiniteAdeleRing.integralUnits (𝓞 K) K)) =
      infiniteIdeleHaar K s := by
  rw [ideleHaar_preimage_prod hs (isOpen_integralUnits _ K).measurableSet,
    ← FiniteAdeleRing.coe_integralUnitsPositiveCompacts, haarMeasure_self, mul_one]

open scoped Classical in
/-- **`d^×x` of `Ôˣ` times a box at infinity.** For a measurable set `s` of the mixed space
`ℝ^{r₁} × ℂ^{r₂}`, the ideles whose infinite part lies in `s` and whose finite components are
all units `𝒪_vˣ` have mass `TauCeti.mixedMultHaar K s`, the archimedean volume of `s`. -/
theorem ideleHaar_preimage_mixedSpace_prod_integralUnits {s : Set (mixedSpace K)}
    (hs : MeasurableSet s) :
    ideleHaar K (ideleContinuousMulEquivProd K ⁻¹'
        ((fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) ⁻¹' s) ×ˢ
          (FiniteAdeleRing.integralUnits (𝓞 K) K)) =
      mixedMultHaar K s := by
  rw [ideleHaar_preimage_prod_integralUnits (measurable_ringEquiv_mixedSpace_units K hs),
    infiniteIdeleHaar_preimage K hs]

open scoped Classical in
/-- **The unit box of the ideles.** The ideles with every finite component in `𝒪_vˣ`, `x_w ∈ [1, e]`
at every real place and `1 ≤ |x_w| ≤ e` at every complex place have `d^×x` mass `(4π) ^ r₂`. -/
theorem ideleHaar_box_one_exp_one :
    ideleHaar K (ideleContinuousMulEquivProd K ⁻¹'
        ((fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) ⁻¹'
          (Set.univ.pi (fun _ ↦ Set.Icc 1 (Real.exp 1)) ×ˢ
            Set.univ.pi fun _ ↦ {z : ℂ | ‖z‖ ∈ Set.Icc 1 (Real.exp 1)})) ×ˢ
          (FiniteAdeleRing.integralUnits (𝓞 K) K)) =
      ENNReal.ofReal (4 * Real.pi) ^ nrComplexPlaces K := by
  have hs : MeasurableSet (Set.univ.pi (fun _ ↦ Set.Icc 1 (Real.exp 1)) ×ˢ
      Set.univ.pi fun _ ↦ {z : ℂ | ‖z‖ ∈ Set.Icc 1 (Real.exp 1)} : Set (mixedSpace K)) :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).prod
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.preimage continuous_norm.measurable)
  rw [ideleHaar_preimage_prod_integralUnits (measurable_ringEquiv_mixedSpace_units K hs),
    infiniteIdeleHaar_box_one_exp_one]

open scoped Classical in
/-- **The first idele Check over `ℚ`.** `d^×x(∏_p ℤ_pˣ × [1, e]) = 1`: `ℚ` has one real place and
no complex place. -/
theorem ideleHaar_rat_box_one_exp_one :
    ideleHaar ℚ (ideleContinuousMulEquivProd ℚ ⁻¹'
        ((fun x : (InfiniteAdeleRing ℚ)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace ℚ x) ⁻¹'
          (Set.univ.pi (fun _ ↦ Set.Icc 1 (Real.exp 1)) ×ˢ
            Set.univ.pi fun _ ↦ {z : ℂ | ‖z‖ ∈ Set.Icc 1 (Real.exp 1)})) ×ˢ
          (FiniteAdeleRing.integralUnits (𝓞 ℚ) ℚ)) = 1 := by
  rw [ideleHaar_box_one_exp_one, nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ),
    pow_zero]

end TauCeti.GlobalNumberFields
