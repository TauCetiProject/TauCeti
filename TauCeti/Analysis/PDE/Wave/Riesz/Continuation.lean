/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Riesz.Recursion
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The analytic continuation of the Minkowski Riesz distributions

On Minkowski space `ℝ × E`, `n = dim E ≥ 1`, the Riesz function `R(α)` of
`TauCeti.Minkowski.rieszFunction` is locally integrable only for `Re α > n - 1`, where the
pairing `α ↦ ∫ R(α) φ` with a test function is holomorphic. Riesz's method continues it to an
entire function by the recursion `□R(α + 2) = R(α)`
(`TauCeti.Minkowski.integral_rieszFunction_add_two_mul_dAlembertian`):

`R(α)[φ] = ∫ R(α + 2k) □ᵏφ`, for any `k ∈ ℕ` with `Re α + 2k > n - 1`.

This file defines this continuation `TauCeti.Minkowski.rieszPairing` for smooth compactly
supported `φ` and proves that it is the unique entire extension, and that the identities of the
Riesz functions hold for every `α ∈ ℂ` in the sense of distributions.

## Main definitions

* `TauCeti.Minkowski.rieszPairing μ α φ`: the Riesz distribution `R(α)` applied to `φ`, defined as
  `∫ R(α + 2k) □ᵏφ` with `k = ⌈n - Re α⌉₊` (`rieszPairing_def`), for the product of Lebesgue
  measure in time and a Haar measure `μ` in space.

## Main results

All declarations are in the namespace `TauCeti.Minkowski`.

* `rieszPairing_eq_integral_iterate`: `R(α)[φ] = ∫ R(α + 2k) □ᵏφ` for every `k` with
  `Re α + 2k > n - 1`; in particular `rieszPairing_eq_integral`: `R(α)[φ] = ∫ R(α) φ` for
  `Re α > n - 1`.
* `rieszPairing_eq_integral_of_finrank_le_re`: for `Re α ≥ n`, `R(α)[φ] = ∫ R(α) φ` for every `φ`.
* `differentiable_rieszPairing`: `α ↦ R(α)[φ]` is entire.
* `existsUnique_entire_rieszPairing`, `eq_rieszPairing_of_differentiable`: it is the only entire
  extension of `α ↦ ∫ R(α) φ` from the half-plane `Re α > n - 1`, or from any right half-plane.
* `rieszPairing_add`, `rieszPairing_sum`, `rieszPairing_const_smul`: `R(α)` is linear in the
  test function.
* `rieszPairing_add_two_dAlembertian`: `□R(α + 2) = R(α)` for every `α ∈ ℂ`, and
  `rieszPairing_add_two_mul_iterate_dAlembertian`: `□ᵏR(α + 2k) = R(α)`.
* `rieszPairing_sq_sub_sq_norm_mul`: `γR(α) = α(α - n + 1)R(α + 2)` for every `α ∈ ℂ`,
  `γ(t, x) = t² - ‖x‖²`.
* `mul_rieszPairing_add_two_fderiv`: `α R(α + 2)[∂ᵥφ] = R(α)[η(·, v) φ]` for every `α ∈ ℂ`, `η`
  the Lorentz form; that is, `2α ∂_μR(α + 2) = R(α) ∂_μγ` as distributions.
* `rieszPairing_eq_zero_of_notMem_tsupport`: `supp R(α) ⊆ J⁺(0)` for every `α`.
* `rieszPairing_eq_zero_of_rieszConst_eq_zero`: at the zeros of the Riesz constant `C(α, n)`,
  `R(α)` is supported on the future light cone; `rieszPairing_two_eq_zero`: so is `R(2)` in odd
  space dimension `n ≥ 3`.

## Implementation notes

The definition does not ask `φ` to be a test function: for other `φ` its value is meaningless
unless `Re α ≥ n`, where it is `∫ R(α) φ`, and the theorems about the continuation assume `φ` smooth
with compact support. The choice
`k = ⌈n - Re α⌉₊` is immaterial: by the recursion, `∫ R(α + 2k) □ᵏφ` does not depend on `k` once
`Re α + 2k > n - 1`. The identities for every `α` follow from the identity theorem, since both
sides are entire in `α` and agree on a half-plane, where they are statements about locally
integrable functions.

The value `R(0) = δ₀` is proved in `TauCeti.Analysis.PDE.Wave.Riesz.ValueAtZero`.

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

/-- The exponent `k = ⌈n - Re α⌉₊` in the definition of `TauCeti.Minkowski.rieszPairing` brings
`α + 2k` into the half-plane of local integrability. -/
theorem lt_re_add_two_mul_ceil (n : ℕ) (α : ℂ) :
    (n : ℝ) - 1 < α.re + 2 * ⌈(n : ℝ) - α.re⌉₊ := by
  linarith [Nat.le_ceil ((n : ℝ) - α.re),
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌈(n : ℝ) - α.re⌉₊)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- The *Riesz distribution* `R(α)` on Minkowski space `ℝ × E`, `n = dim E`, applied to a
function `φ`: `∫ R(α + 2k) □ᵏφ` with `k = ⌈n - Re α⌉₊`, so that `Re α + 2k > n - 1` and
`R(α + 2k)` is locally integrable. Here `□ = ∂ₜ² - Δ` is `TauCeti.dAlembertian`, and the integral
is against Lebesgue measure in time times `μ` in space.

For smooth compactly supported `φ` this is the analytic continuation of `α ↦ ∫ R(α) φ` from the
half-plane `Re α > n - 1` (`TauCeti.Minkowski.rieszPairing_eq_integral`,
`TauCeti.Minkowski.differentiable_rieszPairing`); for other `φ` it is meaningless in
general. -/
def rieszPairing (μ : Measure E) (α : ℂ) (φ : ℝ × E → ℂ) : ℂ :=
  ∫ p, rieszFunction (α + 2 * ⌈(finrank ℝ E : ℝ) - α.re⌉₊) p *
    dAlembertian^[⌈(finrank ℝ E : ℝ) - α.re⌉₊] φ p ∂(volume.prod μ)

/-- The defining formula of the Riesz distribution: `R(α)[φ] = ∫ R(α + 2k) □ᵏφ` with
`k = ⌈n - Re α⌉₊`. For smooth compactly supported `φ`, any `k` with `Re α + 2k > n - 1` may be used
(`TauCeti.Minkowski.rieszPairing_eq_integral_iterate`). -/
theorem rieszPairing_def (μ : Measure E) (α : ℂ) (φ : ℝ × E → ℂ) :
    rieszPairing μ α φ = ∫ p, rieszFunction (α + 2 * ⌈(finrank ℝ E : ℝ) - α.re⌉₊) p *
      dAlembertian^[⌈(finrank ℝ E : ℝ) - α.re⌉₊] φ p ∂(volume.prod μ) :=
  (rfl)

/-- For `Re α ≥ n`, `n = dim E`, the definition of the Riesz distribution involves no derivative:
`R(α)[φ] = ∫ R(α) φ` for every function `φ`. For smooth compactly supported `φ` this holds on the
half-plane `Re α > n - 1` (`TauCeti.Minkowski.rieszPairing_eq_integral`). -/
theorem rieszPairing_eq_integral_of_finrank_le_re (μ : Measure E) {α : ℂ}
    (hα : (finrank ℝ E : ℝ) ≤ α.re) (φ : ℝ × E → ℂ) :
    rieszPairing μ α φ = ∫ p, rieszFunction α p * φ p ∂(volume.prod μ) := by
  simp [rieszPairing_def, Nat.ceil_eq_zero.2 (sub_nonpos.2 hα)]

/-- **`R(α)` is supported in the closed future cone** `J⁺(0) = {‖x‖ ≤ t}`, for every `α ∈ ℂ`: it
annihilates every function whose support misses `J⁺(0)`. -/
theorem rieszPairing_eq_zero_of_notMem_tsupport {μ : Measure E} {φ : ℝ × E → ℂ}
    (hcone : ∀ p : ℝ × E, ‖p.2‖ ≤ p.1 → p ∉ tsupport φ)
    (α : ℂ) : rieszPairing μ α φ = 0 := by
  rw [rieszPairing_def]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun p ↦ ?_)
  rcases lt_or_ge ‖p.2‖ p.1 with hp | hp
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦
      hcone p hp.le (tsupport_iterate_dAlembertian_subset φ _ h)]
  · simp [rieszFunction_of_le hp]

variable [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {φ : ℝ × E → ℂ}

variable [Nontrivial E]

/-- Raising `k` does not change `∫ R(α + 2k) □ᵏφ` once `Re α + 2k > n - 1`, by the recursion. -/
private theorem integral_rieszFunction_mul_iterate_add (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {α : ℂ} {k : ℕ} (hk : (finrank ℝ E : ℝ) - 1 < α.re + 2 * k)
    (j : ℕ) :
    ∫ p, rieszFunction (α + 2 * (k + j : ℕ)) p * dAlembertian^[k + j] φ p ∂(volume.prod μ) =
      ∫ p, rieszFunction (α + 2 * k) p * dAlembertian^[k] φ p ∂(volume.prod μ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih, ← add_assoc, Function.iterate_succ_apply',
      show α + 2 * ((k + j + 1 : ℕ) : ℂ) = α + 2 * ((k + j : ℕ) : ℂ) + 2 by push_cast; ring]
    refine integral_rieszFunction_add_two_mul_dAlembertian ?_
      (contDiff_infty.1 (hφ.iterate_dAlembertian _) 2)
      (hc.iterate_dAlembertian _)
    simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero]
    push_cast
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- **Riesz's formula for the continuation**: for a smooth compactly supported `φ` and every
`k ∈ ℕ` with `Re α + 2k > n - 1`, `R(α)[φ] = ∫ R(α + 2k) □ᵏφ`. -/
theorem rieszPairing_eq_integral_iterate (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {α : ℂ} {k : ℕ} (hk : (finrank ℝ E : ℝ) - 1 < α.re + 2 * k) :
    rieszPairing μ α φ =
      ∫ p, rieszFunction (α + 2 * k) p * dAlembertian^[k] φ p ∂(volume.prod μ) := by
  set k₀ := ⌈(finrank ℝ E : ℝ) - α.re⌉₊
  have hk₀ : (finrank ℝ E : ℝ) - 1 < α.re + 2 * k₀ := lt_re_add_two_mul_ceil (finrank ℝ E) α
  have h₀ := integral_rieszFunction_mul_iterate_add (μ := μ) hφ hc hk₀ (max k k₀ - k₀)
  have h₁ := integral_rieszFunction_mul_iterate_add (μ := μ) hφ hc hk (max k k₀ - k)
  rw [Nat.add_sub_cancel' (le_max_right k k₀)] at h₀
  rw [Nat.add_sub_cancel' (le_max_left k k₀)] at h₁
  rw [← h₁, h₀, rieszPairing_def]

/-- On the half-plane `Re α > n - 1` of local integrability, the Riesz distribution is the
pairing with the Riesz function: `R(α)[φ] = ∫ R(α) φ`. -/
theorem rieszPairing_eq_integral (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {α : ℂ}
    (hα : (finrank ℝ E : ℝ) - 1 < α.re) :
    rieszPairing μ α φ = ∫ p, rieszFunction α p * φ p ∂(volume.prod μ) := by
  rw [rieszPairing_eq_integral_iterate (k := 0) hφ hc (by simpa using hα)]
  simp

/-- **The continuation is entire**: for a smooth compactly supported `φ`, `α ↦ R(α)[φ]` is
holomorphic on all of `ℂ`. Near `α₀` it is `α ↦ ∫ R(α + 2k) □ᵏφ` for a fixed `k`, holomorphic by
`TauCeti.Minkowski.analyticOnNhd_integral_rieszFunction_mul`. -/
theorem differentiable_rieszPairing (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Differentiable ℂ fun α ↦ rieszPairing μ α φ := by
  intro α₀
  set k := ⌈(finrank ℝ E : ℝ) - α₀.re⌉₊
  set ψ := dAlembertian^[k] φ
  set U : Set ℂ := {α | (finrank ℝ E : ℝ) - 1 < α.re + 2 * k}
  have hU : U ∈ 𝓝 α₀ :=
    (isOpen_lt continuous_const (continuous_re.add continuous_const)).mem_nhds
      (lt_re_add_two_mul_ceil (finrank ℝ E) α₀)
  have han : AnalyticAt ℂ (fun α ↦ ∫ p, rieszFunction α p * ψ p ∂(volume.prod μ)) (α₀ + 2 * k) :=
    analyticOnNhd_integral_rieszFunction_mul (μ := μ)
      (hφ.iterate_dAlembertian k).continuous (hc.iterate_dAlembertian k) _
      (by simpa [add_re] using lt_re_add_two_mul_ceil (finrank ℝ E) α₀)
  refine ((han.comp (f := fun α : ℂ ↦ α + 2 * k) (x := α₀)
    (analyticAt_id.add analyticAt_const)).differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [hU] with α hα
  exact rieszPairing_eq_integral_iterate hφ hc hα

/-- **Uniqueness of the continuation**: an entire function that agrees with `α ↦ ∫ R(α) φ` on
some right half-plane `Re α > c` is `α ↦ R(α)[φ]`. -/
theorem eq_rieszPairing_of_differentiable (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (c : ℝ)
    (heq : ∀ α : ℂ, c < α.re → F α = ∫ p, rieszFunction α p * φ p ∂(volume.prod μ)) :
    F = fun α ↦ rieszPairing μ α φ := by
  set c' := max c ((finrank ℝ E : ℝ) - 1)
  refine (analyticOnNhd_univ_iff_differentiable.mpr hF).eq_of_eventuallyEq
    (analyticOnNhd_univ_iff_differentiable.mpr (differentiable_rieszPairing hφ hc))
    (z₀ := ((c' + 1 : ℝ) : ℂ)) ?_
  have hz : c' < (((c' + 1 : ℝ) : ℂ)).re := by simp
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with z hz
  exact (heq z ((le_max_left _ _).trans_lt hz)).trans
    (rieszPairing_eq_integral hφ hc ((le_max_right _ _).trans_lt hz)).symm

/-- **The analytic continuation of the Riesz pairing.** For a smooth compactly supported `φ`,
`α ↦ ∫ R(α) φ` extends from the half-plane `Re α > n - 1` to exactly one entire function, namely
`α ↦ R(α)[φ]`. -/
theorem existsUnique_entire_rieszPairing (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃! F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ α : ℂ, (finrank ℝ E : ℝ) - 1 < α.re →
      F α = ∫ p, rieszFunction α p * φ p ∂(volume.prod μ) :=
  ⟨fun α ↦ rieszPairing μ α φ,
    ⟨differentiable_rieszPairing hφ hc, fun _ hα ↦ rieszPairing_eq_integral hφ hc hα⟩,
    fun _ hF ↦ eq_rieszPairing_of_differentiable hφ hc hF.1 _ hF.2⟩

/-- The Riesz distribution is additive in the test function. -/
theorem rieszPairing_add {ψ : ℝ × E → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (α : ℂ) :
    rieszPairing μ α (φ + ψ) = rieszPairing μ α φ + rieszPairing μ α ψ := by
  refine (congrFun (eq_rieszPairing_of_differentiable (hφ.add hψ) (hφc.add hψc)
    (F := fun α ↦ rieszPairing μ α φ + rieszPairing μ α ψ)
    ((differentiable_rieszPairing hφ hφc).add (differentiable_rieszPairing hψ hψc))
    ((finrank ℝ E : ℝ) - 1) fun z hz ↦ ?_) α).symm
  have hloc := locallyIntegrable_rieszFunction (E := E) (μ := μ) hz
  have hiφ : Integrable (fun p ↦ rieszFunction z p * φ p) (volume.prod μ) :=
    hloc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have hiψ : Integrable (fun p ↦ rieszFunction z p * ψ p) (volume.prod μ) :=
    hloc.integrable_smul_right_of_hasCompactSupport hψ.continuous hψc
  rw [rieszPairing_eq_integral hφ hφc hz, rieszPairing_eq_integral hψ hψc hz,
    ← integral_add hiφ hiψ]
  simp [mul_add]

/-- The Riesz distribution is homogeneous in the test function. -/
theorem rieszPairing_const_smul (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (c : ℂ)
    (α : ℂ) : rieszPairing μ α (c • φ) = c * rieszPairing μ α φ := by
  have hcφ : ContDiff ℝ ∞ (c • φ) := hφ.const_smul c
  refine (congrFun (eq_rieszPairing_of_differentiable hcφ hc.smul_left
    (F := fun α ↦ c * rieszPairing μ α φ) ((differentiable_rieszPairing hφ hc).const_mul c)
    ((finrank ℝ E : ℝ) - 1) fun z hz ↦ ?_) α).symm
  rw [rieszPairing_eq_integral hφ hc hz, ← integral_const_mul]
  simp [mul_left_comm]

/-- The Riesz distribution is additive over finite sums of test functions. -/
theorem rieszPairing_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × E → ℂ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (hc : ∀ i ∈ s, HasCompactSupport (f i)) (α : ℂ) :
    rieszPairing μ α (∑ i ∈ s, f i) = ∑ i ∈ s, rieszPairing μ α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using rieszPairing_const_smul (μ := μ) (φ := 0) contDiff_const
      HasCompactSupport.zero 0 α
  | insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf hc
    have hs : ContDiff ℝ ∞ (∑ j ∈ s, f j) := by
      rw [Finset.sum_fn]
      exact ContDiff.sum fun j hj ↦ hf.2 j hj
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      rieszPairing_add hf.1 hc.1 hs (HasCompactSupport.finset_sum fun j hj ↦ hc.2 j hj),
      ih hf.2 hc.2]

/-- **The recursion `□R(α + 2) = R(α)` for every `α ∈ ℂ`**: for a smooth compactly supported `φ`,
`R(α + 2)[□φ] = R(α)[φ]`, with `□ = ∂ₜ² - Δ` the d'Alembertian `TauCeti.dAlembertian`. -/
theorem rieszPairing_add_two_dAlembertian (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (α : ℂ) : rieszPairing μ (α + 2) (dAlembertian φ) = rieszPairing μ α φ := by
  set k := ⌈(finrank ℝ E : ℝ) - α.re⌉₊
  have hk := lt_re_add_two_mul_ceil (finrank ℝ E) α
  have hφ' : ContDiff ℝ ∞ (dAlembertian φ) := hφ.iterate_dAlembertian 1
  rw [rieszPairing_eq_integral_iterate hφ' hc.dAlembertian (k := k) (by simp; linarith),
    rieszPairing_eq_integral_iterate hφ hc (k := k + 1) (by push_cast; linarith),
    Function.iterate_succ_apply, show α + 2 + 2 * (k : ℂ) = α + 2 * ((k + 1 : ℕ) : ℂ) by
      push_cast; ring]

/-- The iterated recursion `□ᵏR(α + 2k) = R(α)` for every `α ∈ ℂ` and `k ∈ ℕ`: for a smooth
compactly supported `φ`, `R(α + 2k)[□ᵏφ] = R(α)[φ]`. -/
theorem rieszPairing_add_two_mul_iterate_dAlembertian (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (α : ℂ) (k : ℕ) :
    rieszPairing μ (α + 2 * k) (dAlembertian^[k] φ) = rieszPairing μ α φ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', show α + 2 * ((k + 1 : ℕ) : ℂ) = α + 2 * k + 2 by
        push_cast; ring,
      rieszPairing_add_two_dAlembertian (hφ.iterate_dAlembertian k) (hc.iterate_dAlembertian k),
      ih]

/-- **The recursion `γR(α) = α(α - n + 1)R(α + 2)` for every `α ∈ ℂ`**, `γ(t, x) = t² - ‖x‖²`: for
a smooth compactly supported `φ`, `R(α)[γφ] = α(α - n + 1) R(α + 2)[φ]`. -/
theorem rieszPairing_sq_sub_sq_norm_mul (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (α : ℂ) :
    rieszPairing μ α (fun p ↦ ((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ) * φ p) =
      α * (α - finrank ℝ E + 1) * rieszPairing μ (α + 2) φ := by
  have hγ : ContDiff ℝ ∞ fun p : ℝ × E ↦ ((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp ((contDiff_fst.pow 2).sub ((contDiff_norm_sq ℝ).comp contDiff_snd))
  have hR := differentiable_rieszPairing (μ := μ) hφ hc
  refine (congrFun (eq_rieszPairing_of_differentiable (hγ.mul hφ) hc.mul_left
    (F := fun α ↦ α * (α - finrank ℝ E + 1) * rieszPairing μ (α + 2) φ)
    ((differentiable_id.mul ((differentiable_id.sub_const _).add_const _)).mul
      (hR.comp (differentiable_id.add_const 2)))
    ((finrank ℝ E : ℝ) - 1) fun z hz ↦ ?_) α).symm
  rw [rieszPairing_eq_integral hφ hc (by simp; linarith), ← integral_const_mul]
  congr 1
  funext p
  rw [← mul_assoc (rieszFunction z p), mul_comm (rieszFunction z p), mul_rieszFunction]
  ring

/-- **The derivative identity `2α ∂R(α + 2) = R(α) ∂γ` for every `α ∈ ℂ`**, `γ(t, x) = t² - ‖x‖²`:
for a smooth compactly supported `φ` and a direction `v`, `α R(α + 2)[∂ᵥφ] = R(α)[η(·, v) φ]`,
with `η` the Lorentz form `TauCeti.lorentzForm`. Since `∂ᵥγ = -2η(·, v)` and the distributional
derivative is `(∂ᵥT)[φ] = -T[∂ᵥφ]`, this is `2α ∂ᵥR(α + 2) = R(α) ∂ᵥγ`. -/
theorem mul_rieszPairing_add_two_fderiv (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (v : ℝ × E) (α : ℂ) :
    α * rieszPairing μ (α + 2) (fun p ↦ fderiv ℝ φ p v) =
      rieszPairing μ α (fun p ↦ (lorentzForm p v : ℂ) * φ p) := by
  have hd : ContDiff ℝ ∞ fun p ↦ fderiv ℝ φ p v :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdc : HasCompactSupport fun p ↦ fderiv ℝ φ p v := hc.fderiv_apply (𝕜 := ℝ) v
  have hη : ContDiff ℝ ∞ fun p : ℝ × E ↦ (lorentzForm p v : ℂ) :=
    ofRealCLM.contDiff.comp (lorentzForm.flip v).contDiff
  have hR := differentiable_rieszPairing (μ := μ) hd hdc
  refine congrFun (eq_rieszPairing_of_differentiable (hη.mul hφ) hc.mul_left
    (F := fun α ↦ α * rieszPairing μ (α + 2) (fun p ↦ fderiv ℝ φ p v))
    (differentiable_id.mul (hR.comp (differentiable_id.add_const 2)))
    ((finrank ℝ E : ℝ) + 1) fun z hz ↦ ?_) α
  rw [rieszPairing_eq_integral hd hdc (by simp; linarith)]
  exact mul_integral_rieszFunction_add_two_mul_fderiv hz (hφ.of_le (by simp)) hc v

/-- **At the zeros of the Riesz constant, `R(α)` is supported on the future light cone**: if
`C(α, n) = 0` (that is, `α ∈ {0, -2, …}` or `α ∈ {n - 1, n - 3, …}`), then `R(α)[φ] = 0` for every
smooth compactly supported `φ` whose support misses the light cone `{‖x‖ = t}`. -/
theorem rieszPairing_eq_zero_of_rieszConst_eq_zero (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hcone : ∀ p : ℝ × E, ‖p.2‖ = p.1 → p ∉ tsupport φ) {α : ℂ}
    (hα : rieszConst (finrank ℝ E) α = 0) : rieszPairing μ α φ = 0 :=
  eq_zero_of_rieszConst_eq_zero_of_disjoint hφ.continuous hc hcone
    (differentiable_rieszPairing hφ hc) (fun _ hz ↦ rieszPairing_eq_integral hφ hc hz) hα

/-- **In odd space dimension `n ≥ 3`, `R(2)` is supported on the future light cone**: `R(2)[φ] = 0`
for every smooth compactly supported `φ` whose support misses the light cone `{‖x‖ = t}`. This is
the support statement behind the flat Huygens principle. -/
theorem rieszPairing_two_eq_zero (hodd : Odd (finrank ℝ E)) (h3 : 3 ≤ finrank ℝ E)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hcone : ∀ p : ℝ × E, ‖p.2‖ = p.1 → p ∉ tsupport φ) : rieszPairing μ 2 φ = 0 := by
  obtain ⟨F, hF, heq, hF2⟩ := exists_entire_rieszPairing_two_eq_zero (ν := volume.prod μ) hodd h3
    hφ.continuous hc hcone
  rw [← hF2, eq_rieszPairing_of_differentiable hφ hc hF _ heq]

end TauCeti.Minkowski
