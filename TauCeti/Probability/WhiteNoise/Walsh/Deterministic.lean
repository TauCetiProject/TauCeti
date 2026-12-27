/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.WhiteNoise.Walsh.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.WhiteNoise.Walsh.Existence

/-!
# The Walsh integral of a deterministic integrand

Let `W` be a white noise on `ℝ × E`, time first. The noise is given on square-integrable functions,
so for a deterministic function `f` on `(0, T] × E` there are two candidates for `∫ f dW`: the
Walsh integral of `f`, a limit of integrals of elementary integrands, and the variable `W φ`, where
`φ ∈ L²(dt ⊗ ν)` is `f` placed in the times `(t₀, t₀ + T]`. This file shows that they agree, and
that a factor `F` known at the time `a` may be taken out when `f` vanishes up to `a`: the Walsh
integral of `F f` is `F W(φ)`.

## Main results

* `TauCeti.IsIsonormal.isWalshIntegral_deterministic`: the Walsh integral of a deterministic
  function is the noise tested against it.
* `TauCeti.IsSpaceTimeWhiteNoise.isWalshIntegral_mul_deterministic`: the Walsh integral of a past
  functional times a deterministic function of the future.

## References

* J. B. Walsh, *An introduction to stochastic partial differential equations*, École d'Été de
  Probabilités de Saint-Flour XIV, Lecture Notes in Mathematics 1180, Springer, 1986, Chapter 2.
* R. C. Dalang, L. Quer-Sardanyons, *Stochastic integrals for spde's: a comparison*,
  Expositiones Mathematicae 29 (2011), 67–109, §2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

open WhiteNoise

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ν : Measure E} {ℱ : Filtration ℝ≥0 mΩ} {t₀ : ℝ}
  {W : Lp ℝ 2 ((volume : Measure ℝ).prod ν) → Ω → ℝ} {T : ℝ≥0}
  {φ : Lp ℝ 2 ((volume : Measure ℝ).prod ν)} {f : ℝ≥0 → E → ℝ}

/-- An elementary integrand for the trivial filtration has constant heights, so it is a
deterministic function, and its integral is the noise tested against that function. -/
private theorem exists_mem_timeSlab_of_mem_elementaryWalsh_bot (hW : IsIsonormal W P)
    {p : (ℝ≥0 → E → Ω → ℝ) × (ℝ≥0 → Ω → ℝ)}
    (hp : p ∈ elementaryWalsh (⊥ : Filtration ℝ≥0 mΩ) t₀ W) (T : ℝ≥0) :
    ∃ φ ∈ timeSlab ν (Ioc t₀ (t₀ + T)), p.2 T =ᵐ[P] W φ ∧ ∀ ω,
      ∀ᵐ z ∂(Probability.timeMeasure T).prod ν, p.1 z.1 z.2 ω = φ (t₀ + z.1, z.2) := by
  have hq := quasiMeasurePreserving_add_timeMeasure_prod ν t₀ T
  induction hp using elementaryWalsh.induction_on with
  | step r r' hr a _ ha A hA hνA =>
    obtain ⟨c, rfl⟩ := eq_const_of_measurable_bot ha
    set ψ := timeTensor ν (t₀ + (min r T : ℝ≥0)) (t₀ + (min r' T : ℝ≥0))
      (indicatorConstLp 2 hA hνA 1)
    refine ⟨c • ψ, Submodule.smul_mem _ c (timeSlab_mono (Ioc_subset_Ioc (by simp) ?_)
      (timeTensor_mem_timeSlab _ _ _)), ?_, fun ω ↦ ?_⟩
    · gcongr
      exact min_le_right _ _
    · filter_upwards [hW.isLinearRandomField.apply_smul c ψ,
        hW.cylindricalWiener_sub_ae_eq t₀ (min_le_min_right T hr) (indicatorConstLp 2 hA hνA 1)]
        with ω h₁ h₂
      simp only [martingaleMeasure_eq_cylindricalWiener]
      rw [h₁, Pi.smul_apply, ← h₂, Pi.sub_apply, smul_eq_mul]
    · filter_upwards [timeTensor_min_ae_eq t₀ r r' T (indicatorConstLp 2 hA hνA 1),
        Measure.quasiMeasurePreserving_snd.ae (indicatorConstLp_coeFn (p := 2) (hs := hA)
          (hμs := hνA) (c := (1 : ℝ))), hq.ae (Lp.coeFn_smul c ψ)] with z h₁ hA₁ h₂
      rw [h₂, Pi.smul_apply, h₁, hA₁, smul_eq_mul]
      simp only [Pi.one_def]
      ring
  | zero =>
    refine ⟨0, zero_mem _, hW.isLinearRandomField.apply_zero.symm, fun ω ↦ ?_⟩
    filter_upwards [hq.ae (Lp.coeFn_zero ℝ 2 ((volume : Measure ℝ).prod ν))] with z hz
    rw [hz]
    simp only [Prod.fst_zero, Pi.zero_apply]
  | add p q _ _ hp hq' =>
    obtain ⟨φ, hφ, hφ₁, hφ₂⟩ := hp
    obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := hq'
    refine ⟨φ + ψ, add_mem hφ hψ,
      (hφ₁.add hψ₁).trans (hW.isLinearRandomField.apply_add φ ψ).symm, fun ω ↦ ?_⟩
    filter_upwards [hφ₂ ω, hψ₂ ω, hq.ae (Lp.coeFn_add φ ψ)] with z h₁ h₂ h₃
    rw [h₃]
    simp only [Prod.fst_add, Pi.add_apply, h₁, h₂]
  | smul c p _ hp =>
    obtain ⟨φ, hφ, hφ₁, hφ₂⟩ := hp
    refine ⟨c • φ, Submodule.smul_mem _ c hφ,
      (hφ₁.const_smul c).trans (hW.isLinearRandomField.apply_smul c φ).symm, fun ω ↦ ?_⟩
    filter_upwards [hφ₂ ω, hq.ae (Lp.coeFn_smul c φ)] with z h₁ h₂
    rw [h₂]
    simp only [Prod.smul_fst, Pi.smul_apply, h₁]

/-- **The Walsh integral of a deterministic function is the noise tested against it.** If
`φ ∈ L²(dt ⊗ ν)` vanishes outside the times `(t₀, t₀ + T]`, and `f` is a measurable function that
agrees with `φ` when times are counted from `t₀`, then the Walsh integral of `f` up to `T` is `W φ`.
No relation between the noise and the filtration is needed. -/
theorem IsIsonormal.isWalshIntegral_deterministic [SigmaFinite ν] (hW : IsIsonormal W P)
    (hφ : φ ∈ timeSlab ν (Ioc t₀ (t₀ + T))) (hf : Measurable fun z : ℝ≥0 × E ↦ f z.1 z.2)
    (hfφ : ∀ᵐ z ∂(Probability.timeMeasure T).prod ν, f z.1 z.2 = φ (t₀ + z.1, z.2)) :
    IsWalshIntegral ℱ t₀ W P T (fun s y _ ↦ f s y) (W φ) := by
  have := hW.isProbabilityMeasure
  have hg : IsPredictableField (⊥ : Filtration ℝ≥0 mΩ) fun s y (_ : Ω) ↦ f s y := .of_measurable hf
  -- the energy of a field that agrees with a function in the slab is the square of its norm
  have hen {h : ℝ≥0 → E → Ω → ℝ} {ψ : Lp ℝ 2 ((volume : Measure ℝ).prod ν)}
      (hψ : ψ ∈ timeSlab ν (Ioc t₀ (t₀ + T))) {ω : Ω}
      (hh : ∀ᵐ z ∂(Probability.timeMeasure T).prod ν, h z.1 z.2 ω = ψ (t₀ + z.1, z.2)) :
      ν.fieldEnergy h T ω = ‖ψ‖ₑ ^ 2 := by
    rw [← eLpNorm_add_timeMeasure_prod hψ,
      eLpNorm_two_sq_eq_lintegral (memLp_add_timeMeasure_prod ψ t₀ T).aestronglyMeasurable,
      Measure.fieldEnergy_def]
    exact lintegral_congr_ae (hh.mono fun z hz ↦ by simp only [hz])
  obtain ⟨p, hp, hpg⟩ := elementaryWalsh.exists_seq_tendsto_lintegral_fieldEnergy_sub W t₀ hg
    (T := T) (P := P) (ν := ν) (by simp [hen (h := fun s y _ ↦ f s y) hφ hfφ])
  choose ψ hψ hψ₁ hψ₂ using fun n ↦ exists_mem_timeSlab_of_mem_elementaryWalsh_bot hW (hp n) T
  have hd (n : ℕ) (ω : Ω) :
      ν.fieldEnergy ((p n).1 - fun s y _ ↦ f s y) T ω = ‖ψ n - φ‖ₑ ^ 2 := by
    refine hen (sub_mem (hψ n) hφ) ?_
    filter_upwards [hψ₂ n ω, hfφ, (quasiMeasurePreserving_add_timeMeasure_prod ν t₀ T).ae
      (Lp.coeFn_sub (ψ n) φ)] with z h₁ h₂ h₃
    simp only [h₃, Pi.sub_apply, h₁, h₂]
  have hlim : Tendsto ψ atTop (𝓝 φ) := by
    have h := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0).comp hpg
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at h
    refine tendsto_iff_eNorm_sub_tendsto_zero.2 (h.congr fun n ↦ ?_)
    simp only [Function.comp_apply, hd, lintegral_const, measure_univ, mul_one,
      ENNReal.pow_rpow_inv_natCast two_ne_zero]
  refine IsWalshIntegral.mono_filtration (isWalshIntegral_iff.2 ⟨hg, p, hp,
    tendstoInFieldEnergy_of_tendsto_lintegral (.of_forall fun n ↦ ?_) hpg,
    (hW.tendstoInMeasure hlim).congr_left fun n ↦ (hψ₁ n).symm⟩) bot_le
  simp only [funext (hd n), aemeasurable_const]

/-- **The Walsh integral of a past functional times a deterministic function of the future.** Let
`F` be known at the time `a`, and let `f` be a measurable function that vanishes up to the time `a`
and agrees with `φ ∈ L²(dt ⊗ ν)`, supported in the times `(t₀, t₀ + T]`, when times are counted from
`t₀`. Then the Walsh integral of `F f` up to `T` is `F W(φ)`. No integrability of `F` is needed. -/
theorem IsSpaceTimeWhiteNoise.isWalshIntegral_mul_deterministic [SigmaFinite ν]
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {a : ℝ≥0} {F : Ω → ℝ} (hF : Measurable[ℱ a] F)
    (hφ : φ ∈ timeSlab ν (Ioc t₀ (t₀ + T))) (hf : Measurable fun z : ℝ≥0 × E ↦ f z.1 z.2)
    (hfa : ∀ s y, s ≤ a → f s y = 0)
    (hfφ : ∀ᵐ z ∂(Probability.timeMeasure T).prod ν, f z.1 z.2 = φ (t₀ + z.1, z.2)) :
    IsWalshIntegral ℱ t₀ W P T (fun s y ω ↦ F ω * f s y) (fun ω ↦ F ω * W φ ω) :=
  (hW.toIsIsonormal.isWalshIntegral_deterministic hφ hf hfφ).mul_of_forall_eq_zero hW hF
    fun s y _ hs ↦ hfa s y hs

end TauCeti
