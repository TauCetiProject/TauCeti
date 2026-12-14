/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Slices are continuous and integrable

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p` and let
`T_ξ : 𝒮(V) → 𝒮(V₀)`, `ξ ∈ 𝔸^p`, be a family of bounded maps with the mixed law of `D`, for
instance the slices `f ↦ f[ξ]`. Then `ξ ↦ T_ξ f` is continuous, since `T_ξ f = T_0(ϱ(x⁻¹ l ξ) f)`.
When `E` contains primitive fourth and seventh roots of unity it is integrable for every Haar
measure `ν` on `𝔸^p`: the integral of `‖T_ξ f‖` over `𝔸^p` is at most the integral over a
compact set of representatives of `𝔸^p / E^p` of the sums of `‖T_ξ f‖` over the translates by
`E^p`, which Wiener's bound controls. The form `∫ ⟨T_ξ f, T_ξ f'⟩ dν(ξ)` is then invariant under
the Heisenberg operators of `V`, so it is a multiple of `⟨f, f'⟩`.

## Main results

* `TauCeti.IsotropicSplitting.IsMixedLaw.apply_add`: `T_{ξ+a} f = T_ξ(ϱ(x⁻¹ l a) f)`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.continuous_apply`: `ξ ↦ T_ξ f` is continuous.
* `TauCeti.IsotropicSplitting.IsMixedLaw.integrable_apply`: `ξ ↦ T_ξ f` is integrable for every
  Haar measure on `𝔸^p`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.integrable_innerSL_apply`: `ξ ↦ ⟨T_ξ f, T_ξ f'⟩` is
  integrable.
* `TauCeti.IsotropicSplitting.IsMixedLaw.exists_integral_innerSL_apply_eq_mul`: there is `C` with
  `∫ ⟨T_ξ f, T_ξ f'⟩ dν(ξ) = C ⟨f, f'⟩` for all `f, f'`.

## References

Ported from `New.Space.Splitting.continuous_slice`, `New.Space.Splitting.integrable_slice`,
`New.Space.Splitting.integrable_dataInner_slice` and
`New.Space.Splitting.integral_dataInner_slice` in `src/Lib/Weil/MixedModel/ThetaInvariance.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source states these for the slices and
the Haar measure of `𝔸^p`; here they hold for every family with the mixed law and every Haar
measure.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
  (ν : Measure ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])))

variable {W} in
/-- A family with the mixed law moves along `l`: `T_{ξ+a} f = T_ξ(ϱ(x⁻¹ l a) f)`. -/
theorem IsMixedLaw.apply_add (hT : D.IsMixedLaw W T) (ξ a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (f : W.spaceOfData s) : T (ξ + a) f = T ξ (W.dataHeisenbergRep s (D.lVec a) f) := by
  simpa using ((isMixedLaw_iff D W).1 hT ξ a 0 0 f).symm

variable {W} in
/-- For a family with the mixed law, `ξ ↦ T_ξ f` is continuous. -/
theorem IsMixedLaw.continuous_apply (hT : D.IsMixedLaw W T) (f : W.spaceOfData s) :
    Continuous fun ξ ↦ T ξ f := by
  simp only [← hT.apply_zero_dataHeisenbergRep_lVec _ f]
  exact (T 0).continuous.comp ((W.dataHeisenbergRep s).continuous_apply_apply
    (map_continuous D.lVec) continuous_const)

variable {W} in
/-- For a family with the mixed law, `‖T_ξ f‖ ≤ ‖T_0‖ ‖f‖`. -/
theorem IsMixedLaw.norm_apply_le (hT : D.IsMixedLaw W T)
    (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    ‖T ξ f‖ ≤ ‖T 0‖ * ‖f‖ := by
  rw [← hT.apply_zero_dataHeisenbergRep_lVec]
  exact ((T 0).le_opNorm _).trans_eq (by rw [HeisenbergDatum.Representation.norm_apply])

variable [ν.IsAddHaarMeasure]

include h₄ h₇ in
/-- **Slices are integrable.** Let `E` contain primitive fourth and seventh roots of unity and let
`T` have the mixed law of `D`. For every Haar measure `ν` on `𝔸^p`, `∫ ‖T_ξ f‖ dν(ξ) < ∞`. -/
theorem IsMixedLaw.lintegral_enorm_lt_top (hT : D.IsMixedLaw W T) (f : W.spaceOfData s) :
    ∫⁻ ξ, ‖T ξ f‖ₑ ∂ν < ∞ := by
  set Γ := (FramedHermitianSpace.standard E p).rationalVectors
  obtain ⟨M, hM⟩ := hT.exists_tsum_enorm_rationalVectors_le W h₄ h₇
  -- A compact set `K` of representatives of `𝔸^p / E^p`.
  obtain ⟨K, hK, hKΓ⟩ :=
    (QuotientAddGroup.compactSpace_iff_exists_isCompact_add_eq_univ (Γ := Γ.range)).1
      inferInstance
  have h_cont := hT.continuous_apply f
  have h_meas (γ : p → E) :
      Measurable fun ξ ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξ - Γ γ) * ‖T ξ f‖ₑ :=
    ((measurable_const.indicator hK.measurableSet).comp (measurable_id.sub_const _)).mul
      h_cont.eNorm.measurable
  -- The translates of `K` by `E^p` cover `𝔸^p`.
  have h_cover (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
      1 ≤ ∑' γ : p → E, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξ - Γ γ) := by
    obtain ⟨k, hk, y, hy, rfl⟩ := hKΓ.ge (Set.mem_univ ξ)
    obtain ⟨γ, rfl⟩ := AddMonoidHom.mem_range.1 hy
    refine le_trans (le_of_eq ?_)
      (le_tsum (fun γ' ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (k + Γ γ - Γ γ')) γ)
    rw [add_sub_cancel_right, Set.indicator_of_mem hk]
  calc ∫⁻ ξ, ‖T ξ f‖ₑ ∂ν
    _ ≤ ∫⁻ ξ, ∑' γ : p → E, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ξ - Γ γ) * ‖T ξ f‖ₑ ∂ν := by
      refine lintegral_mono fun ξ ↦ ?_
      rw [ENNReal.tsum_mul_right]
      exact le_mul_of_one_le_left (by positivity) (h_cover ξ)
    _ = ∫⁻ ξ, ∑' γ : p → E, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ * ‖T (ξ + Γ γ) f‖ₑ ∂ν := by
      rw [lintegral_tsum fun γ ↦ (h_meas γ).aemeasurable,
        lintegral_tsum (f := fun γ ξ ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ξ * ‖T (ξ + Γ γ) f‖ₑ)
          fun γ ↦ ((measurable_const.indicator hK.measurableSet).mul
            (h_cont.comp (continuous_id.add continuous_const)).eNorm.measurable).aemeasurable]
      refine tsum_congr fun γ ↦ ?_
      rw [← lintegral_add_right_eq_self _ (Γ γ)]
      simp only [add_sub_cancel_right]
    _ = ∫⁻ ξ in K, ∑' γ : p → E, ‖T (Γ γ) (W.dataHeisenbergRep s (D.lVec ξ) f)‖ₑ ∂ν := by
      rw [← lintegral_indicator hK.measurableSet]
      refine lintegral_congr fun ξ ↦ ?_
      by_cases hξ : ξ ∈ K <;> simp [hξ, add_comm ξ, hT.apply_add]
    _ ≤ ∫⁻ _ in K, M * ‖f‖ₑ ∂ν := by
      refine lintegral_mono fun ξ ↦ (hM _).trans_eq ?_
      rw [← ofReal_norm, ← ofReal_norm, HeisenbergDatum.Representation.norm_apply]
    _ < ∞ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (by finiteness) hK.measure_lt_top

include h₄ h₇ in
/-- **Slices are integrable.** Let `E` contain primitive fourth and seventh roots of unity and let
`T` have the mixed law of `D`, for instance the slices. For every `f` and every Haar measure `ν`
on `𝔸^p`, `ξ ↦ T_ξ f` is integrable. -/
theorem IsMixedLaw.integrable_apply (hT : D.IsMixedLaw W T) (f : W.spaceOfData s) :
    Integrable (fun ξ ↦ T ξ f) ν :=
  ⟨(hT.continuous_apply f).aestronglyMeasurable, hT.lintegral_enorm_lt_top W h₄ h₇ ν f⟩

include h₄ h₇ in
/-- Let `E` contain primitive fourth and seventh roots of unity and let `T` have the mixed law of
`D`. For every Haar measure `ν` on `𝔸^p`, `ξ ↦ ⟨T_ξ f, T_ξ f'⟩` is integrable. -/
theorem IsMixedLaw.integrable_innerSL_apply (hT : D.IsMixedLaw W T) (f f' : W.spaceOfData s) :
    Integrable (fun ξ ↦ innerSL (T ξ f) (T ξ f')) ν := by
  refine ((hT.integrable_apply W h₄ h₇ ν f').norm.const_mul
    (‖(innerSL : W.spaceOfData s₀ →L⋆[ℂ] _ →L[ℂ] ℂ)‖ * (‖T 0‖ * ‖f‖))).mono'
    (Continuous.aestronglyMeasurable (by
      have := hT.continuous_apply f
      have := hT.continuous_apply f'
      fun_prop))
    (.of_forall fun ξ ↦ ?_)
  calc ‖innerSL (T ξ f) (T ξ f')‖
    _ ≤ ‖(innerSL : W.spaceOfData s₀ →L⋆[ℂ] _ →L[ℂ] ℂ)‖ * ‖T ξ f‖ * ‖T ξ f'‖ :=
      ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ _ := by
      gcongr
      exact hT.norm_apply_le ξ f

include h₄ h₇ in
/-- **The form of the slices is a multiple of the scalar product.** Let `E` contain primitive
fourth and seventh roots of unity and let `T` have the mixed law of `D`, for instance the slices.
For every Haar measure `ν` on `𝔸^p` there is `C` with `∫ ⟨T_ξ f, T_ξ f'⟩ dν(ξ) = C ⟨f, f'⟩` for
all `f, f' ∈ 𝒮(V)`. -/
theorem IsMixedLaw.exists_integral_innerSL_apply_eq_mul (hT : D.IsMixedLaw W T) :
    ∃ C : ℂ, ∀ f f' : W.spaceOfData s,
      ∫ ξ, innerSL (T ξ f) (T ξ f') ∂ν = C * innerSL f f' := by
  refine ⟨_, integral_form_eq_mul_innerSL (fun ξ ↦ innerSL.bilinearComp (T ξ) (T ξ))
    (hT.integrable_innerSL_apply W h₄ h₇ ν) fun y f f' ↦ ?_⟩
  -- Write `y = x⁻¹(l a + ι x₀ w + k b)`: `ϱ(y)` moves `ξ` to `ξ + a`, up to a phase of modulus one
  -- and the unitary `ϱ(w)`.
  obtain ⟨a, w, b, rfl⟩ : ∃ a w b, D.lVec a + D.coreVec w + D.kVec b = y :=
    ⟨_, _, _, D.lVec_lCoordVec_add_coreVec_ιCoordVec_add_kVec_kCoordVec y⟩
  have h_pt (ξ) : innerSL (T ξ (heisenbergRep (D.lVec a + D.coreVec w + D.kVec b) f))
      (T ξ (heisenbergRep (D.lVec a + D.coreVec w + D.kVec b) f')) =
        innerSL (T (ξ + a) f) (T (ξ + a) f') := by
    rw [← W.dataHeisenbergRep_eq s]
    simp only [(isMixedLaw_iff D W).1 hT, map_smul, map_smulₛₗ, _root_.smul_apply, smul_eq_mul]
    -- the phase has modulus one, and `ϱ(w)` is unitary
    simp only [← mul_assoc, Complex.mul_conj', HeisenbergDatum.norm_apply, Complex.ofReal_one,
      one_pow, one_mul]
    rw [dataHeisenbergRep_eq, innerSL_heisenbergRep]
  simp only [ContinuousLinearMap.bilinearComp_apply]
  exact (integral_congr_ae (.of_forall h_pt)).trans
    (integral_add_right_eq_self (fun ξ ↦ innerSL (T ξ f) (T ξ f')) a)

end IsotropicSplitting

end TauCeti
