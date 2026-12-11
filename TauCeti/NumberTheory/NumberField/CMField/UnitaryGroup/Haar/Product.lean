/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact

/-!
# The product Haar measure on the adelic unitary group

For a measure `ν` on `G_∞(s)`, `TauCeti.adelicUnitaryGroup.prodHaar E s ν` is the measure
`ν × vol` on `G(s) = G_∞(s) × G_f`, where `vol` is the Haar measure of `G_f` with `vol(K₀) = 1`.
It is a Haar measure when `ν` is one, and its integrals are integrals over `G_∞(s) × G_f`.
For the signs `(1, …, 1)` the group `G` is locally compact, as `G_∞` is compact, and for a finite
`ν` the integral over `G_∞ × u K` of a continuous `F` is `[K₀ : K]⁻¹ f(u)` when the level `K`
fixes `f g = ∫_{G_∞} F (z, g) dν(z)` (`TauCeti.adelicUnitaryGroup.integral_prodHaar_indicator`).

## Attribution

This follows the product `MeasureSpace` structure on `New.G` in `src/Lib/Adelic/Unitary/Defs.lean`
and `New.Space.integral_indicator_univ_prod_coset` in
`src/Lib/Adelic/Reduction/DefiniteClassSums.lean` of grh-lean (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC),
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Unitary/Defs.lean
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/DefiniteClassSums.lean
-/

public section
noncomputable section

open MeasureTheory Measure NumberField

namespace TauCeti.adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (E) in
/-- The measure `ν × vol` on `G(s) = G_∞(s) × G_f`, for a measure `ν` on `G_∞(s)` and the Haar
measure `vol` of `G_f` with `vol(K₀) = 1`, transported along `prodEquiv`. -/
def prodHaar (s : ι → ℤˣ) (ν : Measure (infiniteAdelicUnitaryGroup E s)) :
    Measure (adelicUnitaryGroup E s) :=
  (ν.prod (finiteAdelicUnitaryGroup.haar E ι)).map (prodEquiv E s).symm

variable {s : ι → ℤˣ} (ν : Measure (infiniteAdelicUnitaryGroup E s))

/-- For a Haar measure `ν` on `G_∞(s)`, the measure `ν × vol` is a Haar measure on `G(s)`. -/
instance [ν.IsHaarMeasure] : (prodHaar E s ν).IsHaarMeasure :=
  have := Measure.prod.instIsHaarMeasure ν (finiteAdelicUnitaryGroup.haar E ι)
  (prodEquiv E s).symm.isHaarMeasure_map _

/-- Integrals against `ν × vol` are integrals over `G_∞(s) × G_f`. -/
theorem integral_prodHaar {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : adelicUnitaryGroup E s → W) :
    ∫ g, F g ∂prodHaar E s ν =
      ∫ p, F ((prodEquiv E s).symm p) ∂ν.prod (finiteAdelicUnitaryGroup.haar E ι) :=
  integral_map_equiv (prodEquiv E s).symm.toHomeomorph.toMeasurableEquiv F

/-- A function is integrable for `ν × vol` if and only if it is integrable on
`G_∞(s) × G_f`. -/
theorem integrable_prodHaar_iff {W : Type*} [NormedAddCommGroup W]
    {F : adelicUnitaryGroup E s → W} :
    Integrable F (prodHaar E s ν) ↔
      Integrable (F ∘ (prodEquiv E s).symm) (ν.prod (finiteAdelicUnitaryGroup.haar E ι)) :=
  integrable_map_equiv (prodEquiv E s).symm.toHomeomorph.toMeasurableEquiv F

/-- `G = G_∞ × G_f` is locally compact for the signs `(1, …, 1)`, as `G_∞` is compact. -/
instance : LocallyCompactSpace (adelicUnitaryGroup E (1 : ι → ℤˣ)) :=
  (prodEquiv E 1).toHomeomorph.locallyCompactSpace_iff.2 inferInstance

variable {W : Type*} [NormedAddCommGroup W]

/-- **The restriction to `G_∞ × u K` is integrable.** For `F` continuous on `G`, a finite
measure `ν` on `G_∞` and a level `K`, the restriction of `F` to the `g` with `g_f ∈ u K` is
integrable for `ν × vol`. -/
theorem integrable_prodHaar_indicator
    (ν : Measure (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ))) [IsFiniteMeasure ν]
    {F : adelicUnitaryGroup E (1 : ι → ℤˣ) → W} (hF : Continuous F)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : IsUnitaryLevel K)
    (u : finiteAdelicUnitaryGroup E ι) :
    Integrable ({x | u⁻¹ * finitePart E 1 x ∈ K}.indicator F) (prodHaar E 1 ν) := by
  classical
  set T : Set (finiteAdelicUnitaryGroup E ι) := (u⁻¹ * ·) ⁻¹' K
  have hT : IsCompact T := (Homeomorph.mulLeft u⁻¹).isCompact_preimage.2 hK.isCompact
  have hC : IsCompact (Prod.snd ⁻¹' T : Set (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ) ×
      finiteAdelicUnitaryGroup E ι)) := by
    simpa only [Set.univ_prod] using isCompact_univ.prod hT
  have h_eq : {x | u⁻¹ * finitePart E 1 x ∈ K}.indicator F ∘ (prodEquiv E 1).symm =
      (Prod.snd ⁻¹' T).indicator (F ∘ (prodEquiv E 1).symm) := by
    ext p
    simp only [Function.comp_apply, Set.indicator_apply, Set.mem_ofPred_eq,
      finitePart_prodEquiv_symm, Set.mem_preimage, SetLike.mem_coe, T]
  rw [integrable_prodHaar_iff, h_eq]
  exact ((hF.comp (prodEquiv E 1).symm.continuous).continuousOn.integrableOn_compact
    hC).integrable_indicator hC.measurableSet

/-- **The integral over `G_∞ × u K`.** Let `F` be continuous on `G`, `ν` a finite measure on
`G_∞`, `f g = ∫_{G_∞} F (z, g) dν(z)`, and let the level `K` fix `f` under right translation.
Then the integral of the restriction of `F` to the `g` with `g_f ∈ u K` is `[K₀ : K]⁻¹ f(u)`. -/
theorem integral_prodHaar_indicator [NormedSpace ℝ W] [CompleteSpace W]
    (ν : Measure (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ))) [IsFiniteMeasure ν]
    {F : adelicUnitaryGroup E (1 : ι → ℤˣ) → W} (hF : Continuous F)
    {f : finiteAdelicUnitaryGroup E ι → W}
    (hf : ∀ g, ∫ z, F ((prodEquiv E 1).symm (z, g)) ∂ν = f g)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : IsUnitaryLevel K)
    (hfK : K ≤ rightTranslationStabilizer f) (u : finiteAdelicUnitaryGroup E ι) :
    ∫ g, {x | u⁻¹ * finitePart E 1 x ∈ K}.indicator F g ∂prodHaar E 1 ν =
      (K.relIndex (integralAdelicUnitaryGroup E ι) : ℝ)⁻¹ • f u := by
  classical
  set Φ := {x | u⁻¹ * finitePart E 1 x ∈ K}.indicator F
  have h_int := (integrable_prodHaar_iff ν).1 (integrable_prodHaar_indicator ν hF hK u)
  -- On `G_∞ × u K` the average of `F` is `f u`, as `K` fixes `f`.
  have h_slice (m : finiteAdelicUnitaryGroup E ι) :
      ∫ z, Φ ((prodEquiv E 1).symm (z, u * m)) ∂ν =
        (K : Set (finiteAdelicUnitaryGroup E ι)).indicator (fun _ ↦ f u) m := by
    by_cases hm : m ∈ K
    · simp only [Φ, Set.indicator_apply, Set.mem_ofPred_eq, finitePart_prodEquiv_symm,
        inv_mul_cancel_left, SetLike.mem_coe, hm, ite_true, hf,
        mem_rightTranslationStabilizer.1 (hfK hm) u]
    · simp only [Φ, Set.indicator_apply, Set.mem_ofPred_eq, finitePart_prodEquiv_symm,
        inv_mul_cancel_left, SetLike.mem_coe, hm, ite_false, integral_zero]
  rw [integral_prodHaar, integral_prod_symm (fun p ↦ Φ ((prodEquiv E 1).symm p)) h_int,
    ← integral_mul_left_eq_self (fun k ↦ ∫ z, Φ ((prodEquiv E 1).symm (z, k)) ∂ν) u]
  simp only [h_slice]
  rw [integral_indicator_const _ hK.isOpen.measurableSet, hK.haar_real_eq_inv_relIndex]

end TauCeti.adelicUnitaryGroup
