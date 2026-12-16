/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.WeilData
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Slices are integrable

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p` and let
`T_ξ : 𝒮(V) → 𝒮(V₀)`, `ξ ∈ 𝔸^p`, be a family of bounded maps with the mixed law of `D`, for
instance the slices `f ↦ f[ξ]`. Then `ξ ↦ T_ξ f` is continuous
(`TauCeti.IsotropicSplitting.IsMixedLaw.continuous_apply`), and when `E` contains primitive
fourth and seventh roots of unity it is integrable for every Haar measure `ν` on `𝔸^p`: the
integral of `‖T_ξ f‖` over `𝔸^p` is at most the integral over a compact set of representatives
of `𝔸^p / E^p` of the sums of `‖T_ξ f‖` over the translates by `E^p`, which Wiener's bound
controls. The form `∫ ⟨T_ξ f, T_ξ f'⟩ dν(ξ)` is then invariant under
the Heisenberg operators of `V`, so it is a multiple of `⟨f, f'⟩`.

## Main results

* `TauCeti.IsotropicSplitting.IsMixedLaw.integrable_apply`: `ξ ↦ T_ξ f` is integrable for every
  Haar measure on `𝔸^p`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.integrable_innerSL_apply`: `ξ ↦ ⟨T_ξ f, T_ξ f'⟩` is
  integrable.
* `TauCeti.IsotropicSplitting.IsMixedLaw.exists_integral_innerSL_apply_eq_mul`: there is `C` with
  `∫ ⟨T_ξ f, T_ξ f'⟩ dν(ξ) = C ⟨f, f'⟩` for all `f, f'`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.exists_pos_integral_innerSL_apply_eq_mul`: if `T_0 ≠ 0`,
  then `C > 0`.

## References

Ported from `New.Space.Splitting.continuous_slice`, `New.Space.Splitting.integrable_slice`,
`New.Space.Splitting.integrable_dataInner_slice` and
`New.Space.Splitting.integral_dataInner_slice` in `src/Lib/Weil/MixedModel/ThetaInvariance.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), and the positivity of `C` from the private
`New.Space.Splitting.exists_norm_sq_and_phase_of_zeroTerm_omega_levi` there. The source states
these for the slices and the Haar measure of `𝔸^p`; here they hold for every family with the
mixed law and every Haar measure.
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
  have h_cover (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) : ∃ γ, ξ - Γ γ ∈ K := by
    obtain ⟨k, hk, _, ⟨γ, rfl⟩, rfl⟩ := hKΓ.ge (Set.mem_univ ξ)
    exact ⟨γ, by rwa [add_sub_cancel_right]⟩
  calc ∫⁻ ξ, ‖T ξ f‖ₑ ∂ν
    _ ≤ ∫⁻ ξ in K, ∑' γ : p → E, ‖T (ξ + Γ γ) f‖ₑ ∂ν :=
      lintegral_le_setLIntegral_tsum_add ν h_cover
        (hT.continuous_apply f).eNorm.measurable
    _ ≤ ∫⁻ _ in K, M * ‖f‖ₑ ∂ν := by
      refine lintegral_mono fun ξ ↦ ?_
      simp only [add_comm ξ, hT.apply_add]
      refine (hM _).trans_eq ?_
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

include h₄ h₇ in
/-- **The form of a nonzero mixed law is a positive multiple of the scalar product.** Let `E`
contain primitive fourth and seventh roots of unity and let `T` have the mixed law of `D` with
`T_0 ≠ 0`, for instance the slices of a nonzero zero term. For every Haar measure `ν` on `𝔸^p`
there is `C > 0` with `∫ ⟨T_ξ f, T_ξ f'⟩ dν(ξ) = C ⟨f, f'⟩` for all `f, f' ∈ 𝒮(V)`. -/
theorem IsMixedLaw.exists_pos_integral_innerSL_apply_eq_mul (hT : D.IsMixedLaw W T)
    (hT0 : T 0 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ f f' : W.spaceOfData s,
      ∫ ξ, innerSL (T ξ f) (T ξ f') ∂ν = C * innerSL f f' := by
  obtain ⟨C, hC⟩ := hT.exists_integral_innerSL_apply_eq_mul W h₄ h₇ ν
  -- `C` is the form of `u = ω(γ) vac` for `γ` adapted to `1`, whose values are `w φ(ξ) vac₀`
  -- with `w ≠ 0` and `φ(ξ) = |vac(ξ)|²`, so `C = |w|² ∫ φ²`.
  obtain ⟨-, -, -, -, -, -, γ, hγ, -⟩ := D.exists_isAdapted_of_isPrimitiveRoot W h₄ h₇ 1
  set u := W.dataWeilRep s h₄ h₇ γ (W.dataVacuum s)
  set φ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) → ℝ := fun ξ ↦ ‖W.adelicVacuum p ξ‖ ^ 2
  obtain ⟨w, hw, hu⟩ : ∃ w ≠ (0 : ℂ), ∀ ξ, T ξ u = (w * φ ξ) • W.dataVacuum s₀ := by
    obtain ⟨w, hu⟩ := hγ.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hT
    exact ⟨w, hT.ne_zero_of_apply_dataWeilRep_dataVacuum W h₄ h₇ hT0 hu,
      fun ξ ↦ by simpa [φ] using hu ξ⟩
  have hvac₀ : innerSL (W.dataVacuum s₀) (W.dataVacuum s₀) = 1 := by
    simp [(W.isVacuum_adelicVacuum s₀).apply_zero]
  have h_uu (ξ) : innerSL (T ξ u) (T ξ u) = ((‖w‖ ^ 2 * (φ ξ * φ ξ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
    simp [hu, hvac₀]
    ring
  have hφφ : Integrable (fun ξ ↦ φ ξ * φ ξ) ν := by
    refine ((hT.integrable_innerSL_apply W h₄ h₇ ν u u).norm.const_mul (‖w‖ ^ 2)⁻¹).congr
      (.of_forall fun ξ ↦ ?_)
    simp only [h_uu, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), inv_mul_cancel_left₀ (by simpa using hw)]
  have hφc : Continuous φ := ((W.isVacuum_adelicVacuum (1 : p → ℤˣ)).continuous).norm.pow 2
  have hI : 0 < ∫ ξ, φ ξ * φ ξ ∂ν := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) (hφc.mul hφc) hφφ
      (fun ξ ↦ by positivity) ?_
    simp [φ, (W.isVacuum_adelicVacuum (1 : p → ℤˣ)).apply_zero]
  have hCu : C = ((‖w‖ ^ 2 * ∫ ξ, φ ξ * φ ξ ∂ν : ℝ) : ℂ) := by
    have h := hC u u
    rw [integral_congr_ae (.of_forall h_uu), integral_complex_ofReal, integral_const_mul] at h
    simpa [u, innerSL_dataWeilRep, (W.isVacuum_adelicVacuum s).apply_zero] using h.symm
  exact ⟨‖w‖ ^ 2 * ∫ ξ, φ ξ * φ ξ ∂ν, by positivity, fun f f' ↦ by rw [hC, hCu]⟩

end IsotropicSplitting

end TauCeti
