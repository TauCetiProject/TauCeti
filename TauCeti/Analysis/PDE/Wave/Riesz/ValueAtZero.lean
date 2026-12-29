/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Riesz.Continuation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Hadamard.CompactSupport
import TauCeti.Analysis.Calculus.WeylFractionalIntegral.ComplexOrder
import TauCeti.Analysis.MellinTransform.NormalizedContinuation
import TauCeti.Analysis.PDE.Wave.Riesz.Laplace
import TauCeti.Topology.Algebra.Support.Prod

/-!
# The Riesz distribution at zero is the Dirac measure

On Minkowski space `ℝ × E`, `n = dim E ≥ 1`, the analytically continued Riesz distributions
`R(α)` of `TauCeti.Minkowski.rieszPairing` satisfy `R(0) = δ₀`: for every smooth compactly
supported `φ`, `R(0)[φ] = φ(0)`. With the recursion `□R(α + 2) = R(α)` this gives
`R(-2k) = □ᵏδ₀`, and `R(2)` is a fundamental solution of the d'Alembertian, `□R(2) = δ₀`.

Here space carries its Lebesgue measure `volume`, the Haar measure of the inner product, for which
`TauCeti.Minkowski.rieszConst` is normalised; for another Haar measure `R(0)` is a different
multiple of `δ₀`.

## Main results

All declarations are in the namespace `TauCeti.Minkowski`.

* `rieszPairing_zero_eq_zero_of_apply_zero`: `R(0)[φ] = 0` whenever `φ(0) = 0`, for any Haar
  measure on space; so `R(0)` is a multiple of `δ₀`.
* `rieszPairing_zero`: `R(0)[φ] = φ(0)`, that is, `R(0) = δ₀`.
* `exists_entire_rieszPairing`: the same, stated as an entire continuation of `α ↦ ∫ R(α) φ`
  whose value at `0` is `φ(0)`.
* `rieszPairing_neg_two_mul`: `R(-2k)[φ] = (□ᵏφ)(0)`, that is, `R(-2k) = □ᵏδ₀`.
* `rieszPairing_two_dAlembertian`: `R(2)[□φ] = φ(0)`, that is, `□R(2) = δ₀`.
* `exists_entire_rieszPairing_dAlembertian`: the same, stated as an entire continuation of
  `α ↦ ∫ R(α) □φ` whose value at `2` is `φ(0)`.
* `integral_rieszFunction_two_mul_dAlembertian`: for `n ≤ 2`, where `R(2)` is locally
  integrable, `∫ R(2) □φ = φ(0)`.

## Implementation notes

The identity `2α ∂R(α + 2) = R(α) ∂γ` (`TauCeti.Minkowski.mul_rieszPairing_add_two_fderiv`) at
`α = 0` says that `R(0)` annihilates `η(·, v) φ` for every `v`, `η` the Lorentz form. By
Hadamard's lemma (`HasCompactSupport.exists_contDiff_eq_apply_sub`) a test function vanishing at
the origin is a sum of such products, so `R(0)[φ] = φ(0) R(0)[ψ]` for any test function `ψ` with
`ψ(0) = 1`.

The constant is computed with `ψ(t, x) = f(t) χ(x)`, where `χ = 1` on the part of the future cone
above the support of `f`. Integrating out space first, the slice integral
`∫ R(α)(t, x) dx = t^{α-1}/Γ(α)` (`TauCeti.Minkowski.integral_rieszFunction_prodMk`) turns
`∫ R(α) ψ` into the Weyl integral `I^α_- f(0) = Γ(α)⁻¹ ∫₀^∞ t^{α-1} f(t) dt = M(f, α) / Γ(α)`
(`TauCeti.weylIntegral`). This quotient has the entire continuation
`TauCeti.normalizedMellinContinuation f`, whose value at `0` is `f(0)`, so by uniqueness of the
continuation `R(0)[ψ] = f(0)`.

## References

* C. Bär, N. Ginoux and F. Pfäffle, *Wave Equations on Lorentzian Manifolds and Quantization*,
  EMS, 2007, Lemma 1.2.2 and Proposition 1.2.4.
* M. Riesz, *L'intégrale de Riemann–Liouville et le problème de Cauchy*, Acta Math. **81** (1949).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set
open scoped Topology ContDiff

namespace TauCeti.Minkowski

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {φ : ℝ × E → ℂ}

/-! ### `R(0)` is a multiple of `δ₀` -/

section Haar

variable {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **`R(0)` is a multiple of `δ₀`**: it annihilates every smooth compactly supported `φ` with
`φ(0) = 0`, for any Haar measure on space. -/
theorem rieszPairing_zero_eq_zero_of_apply_zero (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (h0 : φ 0 = 0) : rieszPairing μ 0 φ = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- For `n = 0` the defining integral is `∫ R(0) φ`, and `R(0) = 0` since `C(0, 0) = 0`.
    simp [rieszPairing_def, rieszFunction_def, finrank_zero_of_subsingleton, rieszConst_zero]
  -- Hadamard's lemma: `φ(p) = G(p)(p)` with `G` smooth and compactly supported.
  obtain ⟨G, hG, hGc, hφG⟩ := hc.exists_contDiff_eq_apply_sub (k := ⊤) (by simpa using hφ) h0
  have hG' : ContDiff ℝ ∞ G := by simpa using hG
  have hg : ∀ v, ContDiff ℝ ∞ fun p ↦ G p v := fun v ↦ hG'.clm_apply contDiff_const
  have hgc : ∀ v, HasCompactSupport fun p ↦ G p v := fun v ↦
    hGc.mono fun p hp h ↦ hp (by simp [h])
  -- Expanding `p` in an orthonormal frame writes `φ` as a sum of products `η(·, w) g` of test
  -- functions `g` with linear functions, which `R(0)` annihilates by `2α ∂R(α + 2) = R(α) ∂γ`.
  let b := stdOrthonormalBasis ℝ E
  set F : ℝ × E → ℝ × E → ℝ × E → ℂ := fun w v p ↦ (lorentzForm p w : ℂ) * G p v
  have hF : ∀ w v, ContDiff ℝ ∞ (F w v) := fun w v ↦ by
    have hη : ContDiff ℝ ∞ fun p : ℝ × E ↦ (lorentzForm p w : ℂ) :=
      ofRealCLM.contDiff.comp (lorentzForm.flip w).contDiff
    exact hη.mul (hg v)
  have hFc : ∀ w v, HasCompactSupport (F w v) := fun w v ↦ (hgc v).mul_left
  have hann : ∀ w v, rieszPairing μ 0 (F w v) = 0 := fun w v ↦ by
    simpa [F, lorentzForm_apply] using
      (mul_rieszPairing_add_two_fderiv (μ := μ) (hg v) (hgc v) w 0).symm
  have hexp : φ = (∑ i, F (0, b i) (0, b i)) + F (-(1, 0)) (1, 0) := by
    funext p
    have h := lorentzForm_smul_sub_sum_eq_neg p b (G p).toLinearMap
    simp only [ContinuousLinearMap.coe_coe, real_smul] at h
    simp only [Finset.sum_apply, Pi.add_apply, F, map_neg, ofReal_neg]
    rw [hφG p, sub_zero]
    linear_combination h
  have hs : ContDiff ℝ ∞ (∑ i, F (0, b i) (0, b i)) := by
    rw [Finset.sum_fn]
    exact ContDiff.sum fun i _ ↦ hF _ _
  rw [hexp, rieszPairing_add hs (HasCompactSupport.finset_sum fun i _ ↦ hFc _ _) (hF _ _)
      (hFc _ _), rieszPairing_sum _ (fun i _ ↦ hF _ _) (fun i _ ↦ hFc _ _)]
  simp [hann]

end Haar

variable [Nontrivial E]

/-! ### The value at zero -/

/-- Integrating out space first: for `Re α > n - 1`, pairing `R(α)` with a continuous compactly
supported `ψ` that agrees on the open future cone with a function `f` of time alone gives the
Weyl integral `I^α_- f(0) = Γ(α)⁻¹ ∫₀^∞ t^{α-1} f(t) dt`. -/
private theorem integral_rieszFunction_mul_of_eq_on_cone {α : ℂ}
    (hα : (finrank ℝ E : ℝ) - 1 < α.re) {ψ : ℝ × E → ℂ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) {f : ℝ → ℂ} (hf : ∀ p : ℝ × E, ‖p.2‖ < p.1 → ψ p = f p.1) :
    ∫ p, rieszFunction α p * ψ p ∂(volume.prod volume) = weylIntegral α f 0 := by
  have hint : Integrable (fun p ↦ rieszFunction α p * ψ p)
      ((volume : Measure ℝ).prod (volume : Measure E)) :=
    (locallyIntegrable_rieszFunction (μ := volume) hα).integrable_smul_right_of_hasCompactSupport
      hψ hc
  rw [weylIntegral_def, smul_eq_mul, ← integral_const_mul, integral_prod _ hint,
    ← integral_indicator measurableSet_Ioi]
  congr 1
  funext t
  rcases le_or_gt t 0 with ht | ht
  · rw [indicator_of_notMem (by simpa using ht)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    simp [rieszFunction_of_le (p := (t, x)) (ht.trans (norm_nonneg x))]
  · rw [indicator_of_mem ht]
    have h : ∀ x : E, rieszFunction α (t, x) * ψ (t, x) = rieszFunction α (t, x) * f t := by
      intro x
      rcases lt_or_ge ‖x‖ t with hx | hx
      · rw [hf (t, x) hx]
      · simp [rieszFunction_of_le (p := (t, x)) hx]
    simp_rw [h]
    rw [integral_mul_const, integral_rieszFunction_prodMk hα ht, zero_add, smul_eq_mul]
    ring

/-- `R(0)[f ⊗ χ] = f(0)` for smooth compactly supported `f` and `χ` with `χ = 1` on the part of
the open future cone above the support of `f`. -/
private theorem rieszPairing_zero_mul {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {χ : E → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ t ∈ tsupport f, ∀ x : E, ‖x‖ < t → χ x = 1) :
    rieszPairing volume 0 (fun p ↦ f p.1 * χ p.2) = f 0 := by
  have hφ : ContDiff ℝ ∞ fun p : ℝ × E ↦ f p.1 * χ p.2 :=
    (hf.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have hφc : HasCompactSupport fun p : ℝ × E ↦ f p.1 * χ p.2 :=
    hasCompactSupport_fst_mul_snd hfc hχc
  have hcone : ∀ p : ℝ × E, ‖p.2‖ < p.1 → f p.1 * χ p.2 = f p.1 := fun p hp ↦ by
    by_cases h : p.1 ∈ tsupport f
    · simp [hχ1 _ h _ hp]
    · simp [image_eq_zero_of_notMem_tsupport h]
  -- The derivatives of `f` vanish near `+∞`, so `M(f, α) / Γ(α)` has the entire continuation
  -- `L_f = TauCeti.normalizedMellinContinuation f`, with `L_f(0) = f(0)`.
  have hdecay : IsSmoothExpDecay f := by
    refine ⟨hf.contDiffOn, fun n ↦
      ⟨1, one_pos, (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl⟩⟩
    have h := hfc.iteratedFDeriv (𝕜 := ℝ) n
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at h
    filter_upwards [h.filter_mono atTop_le_cocompact, eventually_ge_atTop 0] with t ht ht0
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (hf.contDiffAt.of_le (mod_cast le_top)) ht0, iteratedDeriv_eq_iteratedFDeriv, ht]
    simp
  -- On `Re α > n - 1`, `R(α)[f ⊗ χ] = I^α_- f(0) = M(f, α) / Γ(α)`, so `L_f` is the continuation.
  have hF := eq_rieszPairing_of_differentiable (μ := volume) hφ hφc
    hdecay.differentiable_normalizedMellinContinuation ((finrank ℝ E : ℝ) - 1) fun z hz ↦ by
    have hz0 : 0 < z.re := by
      linarith [(by exact_mod_cast Module.finrank_pos : (1 : ℝ) ≤ finrank ℝ E)]
    rw [integral_rieszFunction_mul_of_eq_on_cone hz hφ.continuous hφc hcone, weylIntegral_def,
      hdecay.normalizedMellinContinuation_eq_mellin_div hz0]
    simp [mellin, div_eq_inv_mul]
  rw [← congrFun hF 0]
  simpa using hdecay.normalizedMellinContinuation_neg_nat 0

/-- **The Riesz distribution at zero is the Dirac measure**: `R(0) = δ₀`, that is, `R(0)[φ] = φ(0)`
for every smooth compactly supported `φ` on Minkowski space `ℝ × E`, with Lebesgue measure on
`E`. -/
theorem rieszPairing_zero (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    rieszPairing volume 0 φ = φ 0 := by
  -- A test function `ψ = f ⊗ χ` with `ψ(0) = 1` and `R(0)[ψ] = 1`.
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let χ : ContDiffBump (0 : E) := ⟨2, 3, two_pos, by norm_num⟩
  have hf : ContDiff ℝ ∞ fun t : ℝ ↦ (f t : ℂ) := ofRealCLM.contDiff.comp f.contDiff
  have hfc : HasCompactSupport fun t : ℝ ↦ (f t : ℂ) := f.hasCompactSupport.comp_left ofReal_zero
  have hχ : ContDiff ℝ ∞ fun x : E ↦ (χ x : ℂ) := ofRealCLM.contDiff.comp χ.contDiff
  have hχc : HasCompactSupport fun x : E ↦ (χ x : ℂ) := χ.hasCompactSupport.comp_left ofReal_zero
  set ψ : ℝ × E → ℂ := fun p ↦ (f p.1 : ℂ) * (χ p.2 : ℂ)
  have hψ : ContDiff ℝ ∞ ψ := (hf.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have hψc : HasCompactSupport ψ := hasCompactSupport_fst_mul_snd hfc hχc
  have hf0 : (f 0 : ℂ) = 1 := by
    rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le), ofReal_one]
  have hψ0 : ψ 0 = 1 := by
    simp [ψ, hf0, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]
  have hRψ : rieszPairing volume 0 ψ = 1 := by
    refine (rieszPairing_zero_mul hf hfc hχ hχc fun t ht x hx ↦ ?_).trans hf0
    have ht' : t ∈ Metric.closedBall (0 : ℝ) 2 :=
      f.tsupport_eq ▸ tsupport_comp_subset ofReal_zero _ ht
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht'
    have hx2 : ‖x‖ ≤ 2 := by linarith [le_abs_self t]
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx2), ofReal_one]
  -- `φ - φ(0) ψ` vanishes at the origin.
  have hcψ : ContDiff ℝ ∞ (φ 0 • ψ) := hψ.const_smul (φ 0)
  have hθ : ContDiff ℝ ∞ (φ - φ 0 • ψ) := hφ.sub hcψ
  have hθc : HasCompactSupport (φ - φ 0 • ψ) := hc.sub hψc.smul_left
  have h0 := rieszPairing_zero_eq_zero_of_apply_zero (μ := volume) hθ hθc (by simp [hψ0])
  rw [← sub_add_cancel φ (φ 0 • ψ), rieszPairing_add hθ hθc hcψ hψc.smul_left, h0,
    rieszPairing_const_smul hψ hψc, hRψ]
  simp

/-- **`R(0) = δ₀` as an entire continuation**: for every smooth compactly supported `φ`, the map
`α ↦ ∫ R(α) φ`, defined for `Re α > n - 1`, extends to an entire function whose value at `0` is
`φ(0)`, with Lebesgue measure on `E`. -/
theorem exists_entire_rieszPairing (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ α : ℂ, (finrank ℝ E : ℝ) - 1 < α.re →
        F α = ∫ p, rieszFunction α p * φ p ∂(volume.prod volume)) ∧
      F 0 = φ 0 :=
  ⟨(rieszPairing volume · φ), differentiable_rieszPairing hφ hc,
    fun _ hα ↦ rieszPairing_eq_integral hφ hc hα, rieszPairing_zero hφ hc⟩

/-- **`R(-2k) = □ᵏδ₀`**: `R(-2k)[φ] = (□ᵏφ)(0)` for every `k ∈ ℕ` and every smooth compactly
supported `φ`, with Lebesgue measure on `E`. Since `□` is formally self-adjoint, this is the
distribution `□ᵏδ₀`. -/
theorem rieszPairing_neg_two_mul (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (k : ℕ) :
    rieszPairing volume (-2 * k) φ = dAlembertian^[k] φ 0 := by
  rw [← rieszPairing_add_two_mul_iterate_dAlembertian hφ hc _ k, neg_mul, neg_add_cancel,
    rieszPairing_zero (hφ.iterate_dAlembertian k) (hc.iterate_dAlembertian k)]

/-- **`R(2)` is a fundamental solution of the d'Alembertian**, `□R(2) = δ₀`: `R(2)[□φ] = φ(0)` for
every smooth compactly supported `φ`, with Lebesgue measure on `E`. -/
theorem rieszPairing_two_dAlembertian (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    rieszPairing volume 2 (dAlembertian φ) = φ 0 := by
  rw [← zero_add (2 : ℂ), rieszPairing_add_two_dAlembertian hφ hc, rieszPairing_zero hφ hc]

/-- **`□R(2) = δ₀` as an entire continuation**: for every smooth compactly supported `φ`, the map
`α ↦ ∫ R(α) □φ`, defined for `Re α > n - 1`, extends to an entire function whose value at `2` is
`φ(0)`, with Lebesgue measure on `E`. -/
theorem exists_entire_rieszPairing_dAlembertian (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ α : ℂ, (finrank ℝ E : ℝ) - 1 < α.re →
        F α = ∫ p, rieszFunction α p * dAlembertian φ p ∂(volume.prod volume)) ∧
      F 2 = φ 0 :=
  have hφ' : ContDiff ℝ ∞ (dAlembertian φ) := hφ.iterate_dAlembertian 1
  ⟨(rieszPairing volume · (dAlembertian φ)), differentiable_rieszPairing hφ' hc.dAlembertian,
    fun _ hα ↦ rieszPairing_eq_integral hφ' hc.dAlembertian hα, rieszPairing_two_dAlembertian hφ hc⟩

/-- **For `n ≤ 2`, the Riesz function `R(2)` is a fundamental solution of the d'Alembertian**:
`∫ R(2) □φ = φ(0)` for every smooth compactly supported `φ`, with Lebesgue measure. In these
dimensions `R(2)` is locally integrable, so `□R(2) = δ₀` is an identity of integrals. -/
theorem integral_rieszFunction_two_mul_dAlembertian (hn : finrank ℝ E ≤ 2)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ p, rieszFunction 2 p * dAlembertian φ p ∂(volume.prod volume) = φ 0 := by
  have hn' : (finrank ℝ E : ℝ) - 1 < (2 : ℂ).re := by
    have : (finrank ℝ E : ℝ) ≤ 2 := by exact_mod_cast hn
    simp only [re_ofNat]
    linarith
  have hφ' : ContDiff ℝ ∞ (dAlembertian φ) := hφ.iterate_dAlembertian 1
  rw [← rieszPairing_eq_integral hφ' hc.dAlembertian hn',
    rieszPairing_two_dAlembertian hφ hc]

end TauCeti.Minkowski
