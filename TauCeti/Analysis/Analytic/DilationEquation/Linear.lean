/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Analytic solutions of the linear dilation equation

Let `l` be a function between normed spaces over a nontrivially normed field `𝕜`, with values in
a complete space and analytic at `0`, and let `a b : 𝕜` with `1 < ‖a‖`. This file solves the
equation

`s (a • z) = b • s z + l z`

for `s` analytic at `0`. If `l z = ∑ pₙ (z, …, z)` near `0`, comparing the parts of degree `n`
gives `(a ^ n - b) • sₙ = pₙ`. The degrees `n` with `a ^ n = b` are *resonant*: there the equation
has a solution only if the part of degree `n` of `l` vanishes. For the other degrees
`sₙ = (a ^ n - b)⁻¹ • pₙ`, and as `‖a ^ n - b‖` tends to infinity the series with these terms
converges on the same ball as that of `l`. As `1 < ‖a‖`, at most one degree is resonant.

For `b = a` and `l = 0` the degree `1` is resonant, and the solutions of `s (a • z) = a • s z`
that are differentiable at `0` are exactly the continuous linear maps: the difference quotients
of `s` at `0` along the sequence `a⁻¹ ^ n • z` are all equal to `s z`.
The same argument works on a ball.
If `s` has derivative `s'` at `0`, `1 < ‖a‖`, and `s (a • z) = a • s z` whenever `‖z‖ < r`, then
`s z = s' z` whenever `‖z‖ < r`.

## Main results

* `HasFPowerSeriesOnBall.exists_comp_smul_eq_smul_add`: if `l` has the power series `p` on the
  ball of radius `r` at `0` and `pₙ (z, …, z) = 0` for the resonant `n`, the function `s` with the
  power series `(a ^ n - b)⁻¹ • pₙ` on that ball satisfies `s (a • z) = b • s z + l z` whenever
  `a • z` lies in the ball.
* `HasFPowerSeriesOnBall.exists_comp_smul_eq_smul_add_sub`: if `a ^ k = b`, the same function
  satisfies `s (a • z) = b • s z + l z - pₖ (z, …, z)`, with no hypothesis on `p`.
* `AnalyticAt.exists_comp_smul_eq_smul_add` and `AnalyticAt.exists_comp_smul_eq_smul_add_sub`:
  the same statements for `l` analytic at `0` over a field of characteristic zero, with the part
  of degree `n` of `l` written `(n !)⁻¹ • iteratedFDeriv 𝕜 n l 0 (z, …, z)`.
* `HasFDerivAt.eq_of_comp_smul_eq_smul`: a solution on a ball about `0` agrees on that ball
  with its derivative at `0`.
* `DifferentiableAt.eq_fderiv_of_comp_smul_eq_smul`: a solution of `s (a • z) = a • s z` that is
  differentiable at `0` is the continuous linear map `fderiv 𝕜 s 0`.

## References

* Compare `New.exists_analyticAt_double_eq` (`Lib/Shimura/Uniformisation/AppellHumbert`, in the
  folder `grh` of https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207), cited for the doubling equation
  `σ (2 z) = σ z ^ 4 * c z`. For logarithms that equation is the case `a = 2`, `b = 4` of this
  file, with resonant degree `2`.
* `DifferentiableAt.eq_fderiv_of_comp_smul_eq_smul` generalises `New.eq_fderiv_of_double`
  (`Lib/General/Analysis/HolomorphicIntegrals`, in the same folder and commit of grh-lean, Apache
  2.0, Copyright 2026 Anthropic, PBC) from `a = 2` over `ℂ` to any `a` with `1 < ‖a‖`.
-/

public section

open Filter Topology
open scoped ENNReal Nat

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

section Series

variable [CompleteSpace F] {l : E → F} {p : FormalMultilinearSeries 𝕜 E F} {r : ℝ≥0∞} {a b : 𝕜}

/-- **The linear dilation equation, without resonance.** Let `l` have the power series `p` on the
ball of radius `r` at `0`, and let `1 < ‖a‖`. Suppose that `pₙ (z, …, z) = 0` for all `z` whenever
`a ^ n = b`. Then the function `s` with the power series `(a ^ n - b)⁻¹ • pₙ` on the same ball
satisfies `s (a • z) = b • s z + l z` whenever `a • z` lies in the ball. -/
theorem _root_.HasFPowerSeriesOnBall.exists_comp_smul_eq_smul_add
    (hl : HasFPowerSeriesOnBall l p 0 r) (ha : 1 < ‖a‖)
    (hres : ∀ n, a ^ n = b → ∀ z, p n (fun _ ↦ z) = 0) :
    ∃ s : E → F, HasFPowerSeriesOnBall s (fun n ↦ (a ^ n - b)⁻¹ • p n) 0 r ∧
      ∀ z, a • z ∈ Metric.eball 0 r → s (a • z) = b • s z + l z := by
  let q : FormalMultilinearSeries 𝕜 E F := fun n ↦ (a ^ n - b)⁻¹ • p n
  -- the coefficients `(a ^ n - b)⁻¹` are bounded, so `q` converges where `p` does
  have hlim : Tendsto (fun n : ℕ ↦ (a ^ n - b)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp <| tendsto_norm_atTop_iff_cobounded.1 <|
      tendsto_atTop_mono (fun n ↦ norm_sub_norm_le (a ^ n) b) <| by
        simpa only [norm_pow, sub_eq_add_neg] using
          tendsto_atTop_add_const_right atTop (-‖b‖) (tendsto_pow_atTop_atTop_of_one_lt ha)
  obtain ⟨M, hM⟩ := hlim.norm.bddAbove_range
  obtain ⟨m, hm⟩ := NormedField.exists_lt_norm 𝕜 M
  have hrad : p.radius ≤ q.radius :=
    p.radius_le_smul.trans <| FormalMultilinearSeries.radius_le_of_le (q := m • p) fun n ↦ by
      simpa only [q, FormalMultilinearSeries.smul_apply, norm_smul] using
        mul_le_mul_of_nonneg_right ((hM ⟨n, rfl⟩).trans hm.le) (norm_nonneg (p n))
  have hs : HasFPowerSeriesOnBall q.sum q 0 r :=
    (q.hasFPowerSeriesOnBall (hl.r_pos.trans_le (hl.r_le.trans hrad))).mono hl.r_pos
      (hl.r_le.trans hrad)
  refine ⟨q.sum, hs, fun z hz ↦ ?_⟩
  have hz' : z ∈ Metric.eball (0 : E) r := by
    rw [Metric.mem_eball, edist_zero_right] at hz ⊢
    refine lt_of_le_of_lt ?_ hz
    rw [eNorm_smul]
    exact le_mul_of_one_le_left' (by simpa [eNorm_eq_nnNorm, ← NNReal.coe_le_coe] using ha.le)
  -- compare the two sides degree by degree
  have key (n : ℕ) : q n (fun _ ↦ a • z) = b • q n (fun _ ↦ z) + p n fun _ ↦ z := by
    simp only [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin]
    by_cases h : a ^ n = b
    · simp [q, h, hres n h z]
    · rw [← sub_eq_iff_eq_add', ← sub_smul]
      exact smul_inv_smul₀ (sub_ne_zero.2 h) _
  have h₁ : HasSum (fun n ↦ b • q n (fun _ ↦ z) + p n fun _ ↦ z) (q.sum (a • z)) := by
    simpa only [key, zero_add] using hs.hasSum hz
  simpa only [zero_add] using h₁.unique (((hs.hasSum hz').const_smul b).add (hl.hasSum hz'))

/-- **The linear dilation equation at a resonant degree.** Let `l` have the power series `p` on
the ball of radius `r` at `0`, and let `1 < ‖a‖` and `a ^ k = b`. Then the function `s` with the
power series `(a ^ n - b)⁻¹ • pₙ` on the same ball, whose term of degree `k` is zero, satisfies
`s (a • z) = b • s z + l z - pₖ (z, …, z)` whenever `a • z` lies in the ball. -/
theorem _root_.HasFPowerSeriesOnBall.exists_comp_smul_eq_smul_add_sub
    (hl : HasFPowerSeriesOnBall l p 0 r) (ha : 1 < ‖a‖) {k : ℕ} (hk : a ^ k = b) :
    ∃ s : E → F, HasFPowerSeriesOnBall s (fun n ↦ (a ^ n - b)⁻¹ • p n) 0 r ∧
      ∀ z, a • z ∈ Metric.eball 0 r → s (a • z) = b • s z + l z - p k fun _ ↦ z := by
  -- remove the term of degree `k` from `p`; as `1 < ‖a‖`, it is the only resonant degree
  let p' : FormalMultilinearSeries 𝕜 E F := fun n ↦ if n = k then 0 else p n
  have hl' : HasFPowerSeriesOnBall (fun z ↦ l z - p k fun _ ↦ z) p' 0 r :=
    ⟨hl.r_le.trans <| FormalMultilinearSeries.radius_le_of_le fun n ↦ by
        by_cases hn : n = k <;> simp [p', hn],
      hl.r_pos, fun {z} hz ↦ by
        convert (hl.hasSum hz).update k 0 using 1
        · ext n
          by_cases hn : n = k <;> simp [p', hn]
        · rw [zero_add, zero_sub, neg_add_eq_sub]⟩
  have hinj (n : ℕ) (hn : a ^ n = b) : n = k :=
    pow_right_injective₀ (zero_lt_one.trans ha) ha.ne' <| by
      simp only [← norm_pow, hn, hk]
  obtain ⟨s, hs, h⟩ := hl'.exists_comp_smul_eq_smul_add (b := b) ha fun n hn z ↦ by
    simp [p', hinj n hn]
  have hq : (fun n ↦ (a ^ n - b)⁻¹ • p' n) = fun n ↦ (a ^ n - b)⁻¹ • p n := funext fun n ↦ by
    obtain rfl | hn := eq_or_ne n k
    · simp [p', hk]
    · simp [p', hn]
  exact ⟨s, hq ▸ hs, fun z hz ↦ by rw [h z hz, add_sub_assoc]⟩

end Series

section Analytic

variable [CharZero 𝕜] [CompleteSpace F] {l : E → F} {a b : 𝕜}

/-- **The linear dilation equation at a resonant degree, for analytic functions.** Let `l` be
analytic at `0`, and let `1 < ‖a‖` and `a ^ k = b`. Then there is a function `s`, analytic at `0`,
with `s (a • z) = b • s z + l z - (k !)⁻¹ • Dᵏ l (0) (z, …, z)` for `z` near `0`. -/
theorem _root_.AnalyticAt.exists_comp_smul_eq_smul_add_sub (hl : AnalyticAt 𝕜 l 0)
    (ha : 1 < ‖a‖) {k : ℕ} (hk : a ^ k = b) :
    ∃ s : E → F, AnalyticAt 𝕜 s 0 ∧ ∀ᶠ z in 𝓝 0,
      s (a • z) = b • s z + l z - (k ! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 k l 0 fun _ ↦ z := by
  obtain ⟨p, r, hp⟩ := hl
  obtain ⟨s, hs, h⟩ := hp.exists_comp_smul_eq_smul_add_sub ha hk
  refine ⟨s, hs.analyticAt, (((continuous_const_smul a).tendsto' 0 0 (smul_zero a)).eventually
    (Metric.eball_mem_nhds 0 hp.r_pos)).mono fun z hz ↦ ?_⟩
  rw [h z hz, ← hp.factorial_smul z k, ← Nat.cast_smul_eq_nsmul 𝕜,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]

/-- **The linear dilation equation without resonance, for analytic functions.** Let `l` be
analytic at `0` and let `1 < ‖a‖`. Suppose that the `n`-th derivative of `l` at `0` vanishes
whenever `a ^ n = b`; this holds if `a ^ n ≠ b` for all `n`. Then there is a function `s`,
analytic at `0`, with `s (a • z) = b • s z + l z` for `z` near `0`. -/
theorem _root_.AnalyticAt.exists_comp_smul_eq_smul_add (hl : AnalyticAt 𝕜 l 0) (ha : 1 < ‖a‖)
    (hres : ∀ n, a ^ n = b → iteratedFDeriv 𝕜 n l 0 = 0) :
    ∃ s : E → F, AnalyticAt 𝕜 s 0 ∧ ∀ᶠ z in 𝓝 0, s (a • z) = b • s z + l z := by
  obtain ⟨p, r, hp⟩ := hl
  obtain ⟨s, hs, h⟩ := hp.exists_comp_smul_eq_smul_add ha fun n hn z ↦ by
    have h := hp.factorial_smul z n
    rw [hres n hn, zero_apply, ← Nat.cast_smul_eq_nsmul 𝕜] at h
    exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 n.factorial_ne_zero)
  exact ⟨s, hs.analyticAt, (((continuous_const_smul a).tendsto' 0 0 (smul_zero a)).eventually
    (Metric.eball_mem_nhds 0 hp.r_pos)).mono h⟩

end Analytic

section Differentiable

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A function differentiable at zero that commutes with an expanding dilation on a ball
agrees with its derivative throughout that ball. -/
theorem _root_.HasFDerivAt.eq_of_comp_smul_eq_smul {s : E → F} {s' : E →L[𝕜] F} {a : 𝕜}
    {r : ℝ} (hs : HasFDerivAt s s' 0) (ha : 1 < ‖a‖)
    (h : ∀ z, ‖z‖ < r → s (a • z) = a • s z) {z : E} (hz : ‖z‖ < r) : s z = s' z := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans ha)
  have hs0 : s 0 = 0 := by
    have ha1 : a - 1 ≠ 0 := sub_ne_zero.2 fun h1 ↦ by simp [h1] at ha
    refine (smul_eq_zero.1 ?_).resolve_left ha1
    rw [sub_smul, one_smul, ← h 0 (by simpa using (norm_nonneg z).trans_lt hz), smul_zero, sub_self]
  -- the difference quotients `a ^ n • (s ((a ^ n)⁻¹ • z) - s 0)` all equal `s z`, and they tend
  -- to the derivative at `0` applied to `z`
  have hq (n : ℕ) : a ^ n • (s (0 + (a ^ n)⁻¹ • z) - s 0) = s z := by
    rw [zero_add, hs0, sub_zero]
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : ‖(a ^ (n + 1))⁻¹ • z‖ < r := by
        rw [norm_smul, norm_inv, norm_pow, inv_mul_eq_div]
        exact (div_le_self (norm_nonneg z) (one_le_pow₀ ha.le)).trans_lt hz
      have heq := h _ hlt
      rw [pow_succ, mul_inv_rev, mul_smul, smul_inv_smul₀ ha0] at heq
      rw [pow_succ, mul_inv_rev, mul_smul, mul_smul, ← heq, ih]
  have hlim : Tendsto (fun n : ℕ ↦ ‖a ^ n‖) atTop atTop := by
    simpa only [norm_pow] using tendsto_pow_atTop_atTop_of_one_lt ha
  exact tendsto_const_nhds_iff.1 ((hs.lim z hlim).congr hq)

/-- **Differentiable solutions of `s (a • z) = a • s z` are linear.** Let `1 < ‖a‖`, and let `s`
be differentiable at `0` with `s (a • z) = a • s z` for all `z`. Then `s` is the continuous linear
map `fderiv 𝕜 s 0`. This is the uniqueness statement for the homogeneous linear dilation equation
with `b = a`, the case in which the degree `1` is resonant. -/
theorem _root_.DifferentiableAt.eq_fderiv_of_comp_smul_eq_smul {s : E → F} {a : 𝕜}
    (hs : DifferentiableAt 𝕜 s 0) (ha : 1 < ‖a‖) (h : ∀ z, s (a • z) = a • s z) :
    s = fderiv 𝕜 s 0 := by
  funext z
  exact hs.hasFDerivAt.eq_of_comp_smul_eq_smul ha (fun x _ ↦ h x) (lt_add_one ‖z‖)

end Differentiable

end TauCeti

end
