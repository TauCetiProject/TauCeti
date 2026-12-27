/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# The absorption lemma for estimates between nested radii

Let `f` be bounded above on an interval `[r₀, r₁]` and satisfy

`f s ≤ θ f t + A (t - s)^{-β} + B` whenever `r₀ ≤ s < t ≤ r₁`,

with `0 ≤ θ < 1` and `A, B ≥ 0`. Then `f r₀ ≤ C (A (r₁ - r₀)^{-β} + B)`, where `C` depends only
on `θ` and `β`. The term `θ f t` is *absorbed*: iterating the inequality along the radii
`sᵢ = r₁ - τⁱ (r₁ - r₀)`, for a ratio `τ ∈ (0, 1)` with `θ < τ^β`, produces a convergent
geometric series, while the bounded remainder `θᵏ f(sₖ)` tends to zero.

This is the standard device for removing a fraction of the quantity being estimated from the
right-hand side of an estimate on concentric balls, where `f r` is a norm of the unknown on the
ball of radius `r`. In De Giorgi–Nash–Moser theory it turns an `L²` bound for the supremum of a
subsolution into an `Lᵖ` bound with `p < 2`.

## Main declarations

* `TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add`: the absorption lemma.
* `TauCeti.exists_le_mul_mul_ofReal_rpow_add_of_le_mul_add`: the absorption lemma for functions with
  values in `ℝ≥0∞`.
* `TauCeti.sq_mul_le_of_forall_le`: a coupled form for two quantities `k` and `h` on concentric
  balls, where `k` is bounded by `h` and `h` by an arbitrarily small multiple of `k`. It absorbs
  the weighted suprema `sup (R - σ) h(σ)` and `sup (R - σ)² k(σ)`, as in the interior `W^{2,p}`
  estimate.
* `TauCeti.le_add_mul_of_le_add_of_le_add_mul_add_mul`: absorbs bounded lower-order terms of a
  step estimate between concentric balls into the `(t - s)⁻¹` and `(t - s)⁻²` terms, so that
  `TauCeti.sq_mul_le_of_forall_le` applies.
* `TauCeti.exists_le_mul_add_rpow_mul_of_le`: absorbs, by Young's inequality, a step estimate
  between concentric balls whose right-hand side carries the quantity to the power `1 - θ`, as in
  the interior `W^{1,p}` estimate with VMO coefficients.
* `TauCeti.exists_add_add_le_mul_add_of_monotoneOn`: bounds three monotone quantities `k`, `h`, `y`,
  linked by an interior estimate for `k` and interpolation inequalities for `h` and `y`, by the
  data alone, as in the interior `W^{2,q}` estimate for solutions in `W^{2,p}`.

## References

* M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic
  Systems*, Chapter V, Lemma 3.1.
* Q. Han, F. Lin, *Elliptic Partial Differential Equations*, Lemma 4.3.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, proof of
  Theorem 9.11 (the weighted interior seminorms).
-/

public section

namespace TauCeti

open Filter Set Topology
open scoped ENNReal NNReal

/-- The radii iteration behind `TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add`. Applying the
step estimate `f s ≤ θ f t + A (t - s)^{-β} + B` along the radii `sᵢ = r₁ - τⁱ (r₁ - r₀)`
bounds `f r₀` by `θᵏ M` plus a partial geometric sum, for every `k`, where `M` bounds `f` above on
`[r₀, r₁]`. -/
private theorem le_pow_mul_max_add_sum_of_le_mul_add {f : ℝ → ℝ} {r₀ r₁ A B θ τ β M : ℝ}
    (hθ0 : 0 ≤ θ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hr : r₀ < r₁)
    (hM : M ∈ upperBounds (f '' Icc r₀ r₁))
    (hf : ∀ s t, r₀ ≤ s → s < t → t ≤ r₁ → f s ≤ θ * f t + A * (t - s) ^ (-β) + B) (k : ℕ) :
    f r₀ ≤ θ ^ k * max M 0 + ∑ i ∈ Finset.range k,
      (A * ((1 - τ) * (r₁ - r₀)) ^ (-β) * (θ * τ ^ (-β)) ^ i + B * θ ^ i) := by
  set d := r₁ - r₀
  have hd : 0 < d := sub_pos.2 hr
  -- The radii `sᵢ = r₁ - τⁱ d` increase from `s₀ = r₀` towards `r₁`.
  set s : ℕ → ℝ := fun i => r₁ - τ ^ i * d
  have hs_mem : ∀ i, s i ∈ Icc r₀ r₁ := fun i => by
    have h1 : τ ^ i ≤ 1 := pow_le_one₀ hτ0.le hτ1.le
    have h0 : 0 ≤ τ ^ i * d := by positivity
    constructor <;> nlinarith
  have hgap : ∀ i, s (i + 1) - s i = τ ^ i * ((1 - τ) * d) := fun i => by
    simp only [s, pow_succ]
    ring
  set K := ((1 - τ) * d) ^ (-β)
  have hgapβ : ∀ i, (s (i + 1) - s i) ^ (-β) = (τ ^ (-β)) ^ i * K := fun i => by
    rw [hgap, Real.mul_rpow (pow_nonneg hτ0.le i) (by nlinarith),
      Real.rpow_pow_comm hτ0.le]
  -- Iterating `k` times leaves `θᵏ f(sₖ)` and a partial geometric sum.
  have key : ∀ k : ℕ, f r₀ ≤ θ ^ k * f (s k) +
      ∑ i ∈ Finset.range k, (A * K * (θ * τ ^ (-β)) ^ i + B * θ ^ i) := by
    intro k
    induction k with
    | zero => simp [s, d]
    | succ k ih =>
      have hlt : s k < s (k + 1) := by
        have := mul_pos (pow_pos hτ0 k) (mul_pos (sub_pos.2 hτ1) hd)
        linarith [hgap k]
      have hstep := hf (s k) (s (k + 1)) (hs_mem k).1 hlt (hs_mem (k + 1)).2
      rw [hgapβ] at hstep
      have hθk : 0 ≤ θ ^ k := pow_nonneg hθ0 k
      have := mul_le_mul_of_nonneg_left hstep hθk
      rw [Finset.sum_range_succ, mul_pow]
      calc f r₀ ≤ θ ^ k * f (s k) +
            ∑ i ∈ Finset.range k, (A * K * (θ * τ ^ (-β)) ^ i + B * θ ^ i) := ih
        _ ≤ θ ^ k * (θ * f (s (k + 1)) + A * ((τ ^ (-β)) ^ k * K) + B) +
            ∑ i ∈ Finset.range k, (A * K * (θ * τ ^ (-β)) ^ i + B * θ ^ i) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  exact (key k).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((hM (mem_image_of_mem f (hs_mem k))).trans (le_max_left _ _)) (pow_nonneg hθ0 k)) _)

/-- **The absorption lemma.** Fix `0 ≤ θ < 1` and an exponent `β`. There is `C > 0`, depending
only on `θ` and `β`, such that the following holds. Let `f` be bounded above on `[r₀, r₁]`,
with `r₀ < r₁`, and suppose that

`f s ≤ θ f t + A (t - s)^{-β} + B` whenever `r₀ ≤ s < t ≤ r₁`,

for some `A, B ≥ 0`. Then `f r₀ ≤ C (A (r₁ - r₀)^{-β} + B)`. -/
theorem exists_le_mul_mul_rpow_add_of_le_mul_add {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℝ} {r₀ r₁ A B : ℝ}, r₀ < r₁ → 0 ≤ A → 0 ≤ B →
      BddAbove (f '' Icc r₀ r₁) →
      (∀ s t, r₀ ≤ s → s < t → t ≤ r₁ → f s ≤ θ * f t + A * (t - s) ^ (-β) + B) →
      f r₀ ≤ C * (A * (r₁ - r₀) ^ (-β) + B) := by
  obtain ⟨τ, hτ0, hτ1, hθτ⟩ := Real.exists_pos_lt_one_lt_rpow hθ1 β
  -- The ratio of the geometric series produced by the `A`-terms.
  set q := θ * τ ^ (-β)
  have hq0 : 0 ≤ q := mul_nonneg hθ0 (Real.rpow_nonneg hτ0.le _)
  have hq1 : θ * τ ^ (-β) < 1 := by
    rw [Real.rpow_neg hτ0.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hτ0 β)]
    exact hθτ
  have hθ' : 0 < 1 - θ := sub_pos.2 hθ1
  refine ⟨max ((1 - τ) ^ (-β) / (1 - q)) (1 - θ)⁻¹, lt_max_of_lt_right (inv_pos.2 hθ'), ?_⟩
  intro f r₀ r₁ A B hr hA hB hbdd hf
  obtain ⟨M, hM⟩ := hbdd
  set d := r₁ - r₀
  have hd : 0 < d := sub_pos.2 hr
  set K := ((1 - τ) * d) ^ (-β)
  -- The partial sums are bounded by the full geometric series.
  have hsum : ∀ k : ℕ, ∑ i ∈ Finset.range k, (A * K * q ^ i + B * θ ^ i) ≤
      A * K / (1 - q) + B / (1 - θ) := fun k => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, div_eq_mul_inv,
      div_eq_mul_inv]
    have hgq := geom_sum_Ico_le_of_lt_one (m := 0) (n := k) hq0 hq1
    have hgθ := geom_sum_Ico_le_of_lt_one (m := 0) (n := k) hθ0 hθ1
    rw [pow_zero, one_div, ← Finset.range_eq_Ico] at hgq hgθ
    gcongr
  have hbound : ∀ k : ℕ, f r₀ ≤ θ ^ k * max M 0 + (A * K / (1 - q) + B / (1 - θ)) := fun k =>
    (le_pow_mul_max_add_sum_of_le_mul_add hθ0 hτ0 hτ1 hr hM hf k).trans
      (add_le_add_right (hsum k) _)
  have hlim : Tendsto (fun k : ℕ => θ ^ k * max M 0 + (A * K / (1 - q) + B / (1 - θ))) atTop
      (𝓝 (A * K / (1 - q) + B / (1 - θ))) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (max M 0)).add_const
      (A * K / (1 - q) + B / (1 - θ))
  refine (ge_of_tendsto' hlim hbound).trans ?_
  -- Compare with the constant `C`.
  have hKd : K = (1 - τ) ^ (-β) * d ^ (-β) := Real.mul_rpow (by linarith) hd.le
  rw [hKd, mul_add]
  gcongr ?_ + ?_
  · calc A * ((1 - τ) ^ (-β) * d ^ (-β)) / (1 - q)
          = A * d ^ (-β) * ((1 - τ) ^ (-β) / (1 - q)) := by ring
      _ ≤ A * d ^ (-β) * max ((1 - τ) ^ (-β) / (1 - q)) (1 - θ)⁻¹ := by
          gcongr
          exact le_max_left _ _
      _ = _ := by ring
  · rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hB

/-- **The absorption lemma in `ℝ≥0∞`.** Fix `θ < 1` and an exponent `β`. There is a finite constant
`C > 0`, depending only on `θ` and `β`, such that the following holds. Let `f` be bounded on
`[r₀, r₁]` by a finite `M`, with `r₀ < r₁`, and suppose that

`f s ≤ θ f t + A (t - s)^{-β} + B` whenever `r₀ ≤ s < t ≤ r₁`.

Then `f r₀ ≤ C (A (r₁ - r₀)^{-β} + B)`. The coefficients `A` and `B` may be infinite. -/
theorem exists_le_mul_mul_ofReal_rpow_add_of_le_mul_add {θ : ℝ≥0∞} (hθ : θ < 1) (β : ℝ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : ℝ → ℝ≥0∞} {r₀ r₁ : ℝ} {A B M : ℝ≥0∞}, r₀ < r₁ → M ≠ ∞ →
      (∀ r ∈ Icc r₀ r₁, f r ≤ M) →
      (∀ s t, r₀ ≤ s → s < t → t ≤ r₁ →
        f s ≤ θ * f t + A * ENNReal.ofReal ((t - s) ^ (-β)) + B) →
      f r₀ ≤ C * (A * ENNReal.ofReal ((r₁ - r₀) ^ (-β)) + B) := by
  have hθ' : θ ≠ ∞ := hθ.ne_top
  obtain ⟨C, hC, habs⟩ := exists_le_mul_mul_rpow_add_of_le_mul_add ENNReal.toReal_nonneg
    (ENNReal.toReal_lt_of_lt_ofReal (by simpa using hθ)) β
  have hC0 : (C.toNNReal : ℝ≥0∞) ≠ 0 := by simpa using hC
  refine ⟨C.toNNReal, Real.toNNReal_pos.2 hC, fun {f r₀ r₁ A B M} hr hM hfM hf ↦ ?_⟩
  have hd : 0 < (r₁ - r₀) ^ (-β) := Real.rpow_pos_of_pos (sub_pos.2 hr) _
  rcases eq_or_ne A ∞ with rfl | hA
  · rw [ENNReal.top_mul (ENNReal.ofReal_pos.2 hd).ne', top_add, ENNReal.mul_top hC0]
    exact le_top
  rcases eq_or_ne B ∞ with rfl | hB
  · rw [add_top, ENNReal.mul_top hC0]
    exact le_top
  have hfin : ∀ r ∈ Icc r₀ r₁, f r ≠ ∞ := fun r hr' ↦ ne_top_of_le_ne_top hM (hfM r hr')
  have key := habs (f := fun r ↦ (f r).toReal) hr A.toReal_nonneg B.toReal_nonneg
    ⟨M.toReal, by rintro _ ⟨r, hr', rfl⟩; exact ENNReal.toReal_mono hM (hfM r hr')⟩
    fun s t hs hst ht ↦ by
      have hft := hfin t ⟨hs.trans hst.le, ht⟩
      have hle := ENNReal.toReal_mono (by finiteness) (hf s t hs hst ht)
      have hts : 0 ≤ (t - s) ^ (-β) := Real.rpow_nonneg (sub_nonneg.2 hst.le) _
      simpa (disch := first | assumption | finiteness) only [ENNReal.toReal_add,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal] using hle
  rw [← ENNReal.ofReal_toReal (hfin r₀ (left_mem_Icc.2 hr.le)), ← ENNReal.ofReal_toReal hA,
    ← ENNReal.ofReal_toReal hB, ENNReal.ofNNReal_toNNReal]
  simpa (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add]
    using ENNReal.ofReal_le_ofReal key

/-- The arithmetic of the absorption. If `θ (16 K c_A + 4 c_B + 1) = 1` and the weighted
suprema satisfy `Φ₂ ≤ P + 4 K c_A (Φ₁ + z)` and
`Φ₁ ≤ 2 θ Φ₂ + 2 θ c_B Φ₁ + (2 θ c_B + 2 N / θ) z`, then `Φ₁` can be absorbed and `Φ₂` is bounded
by `P` and `z` alone. -/
private theorem le_two_mul_add_mul_sq_mul_of_le_of_le {Φ₁ Φ₂ P z K cA cB N θ : ℝ}
    (hΦ₁0 : 0 ≤ Φ₁) (hz0 : 0 ≤ z) (hP0 : 0 ≤ P) (hK1 : 1 ≤ K) (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hN : 0 ≤ N) (hθ0 : 0 < θ) (hθ : θ * (16 * K * cA + 4 * cB + 1) = 1)
    (hΦ₂ : Φ₂ ≤ P + 4 * K * cA * (Φ₁ + z))
    (hΦ₁ : Φ₁ ≤ 2 * θ * Φ₂ + 2 * θ * cB * Φ₁ + (2 * θ * cB + 2 * N / θ) * z) :
    Φ₂ ≤ 2 * P + (8 * cA + 256 * cA ^ 2 * N + 16 * cA * N * (4 * cB + 1)) * K ^ 2 * z := by
  have hNθ : N / θ = N * (16 * K * cA + 4 * cB + 1) := by
    rw [div_eq_iff hθ0.ne']
    linear_combination (-N) * hθ
  have hα : θ * (16 * K * cA + 4 * cB) ≤ 1 := by nlinarith
  have h2θ : 2 * θ * Φ₂ ≤ 2 * θ * (P + 4 * K * cA * (Φ₁ + z)) :=
    mul_le_mul_of_nonneg_left hΦ₂ (by positivity)
  have hαΦ := mul_le_mul_of_nonneg_right hα hΦ₁0
  have hαz := mul_le_mul_of_nonneg_right hα hz0
  have hΦ₁' : Φ₁ ≤ 4 * θ * P + z + 4 * (N / θ) * z := by
    rw [mul_div_assoc] at hΦ₁
    linarith
  rw [hNθ] at hΦ₁'
  have h16 : 16 * K * cA * θ ≤ 1 := by nlinarith
  have hKK : K ≤ K ^ 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left hΦ₁' (by positivity : (0 : ℝ) ≤ 4 * K * cA)
  have h5 := mul_le_mul_of_nonneg_right h16 hP0
  have h6 := mul_le_mul_of_nonneg_right hKK
    (by positivity : (0 : ℝ) ≤ (8 * cA + 16 * cA * N * (4 * cB + 1)) * z)
  nlinarith

/-- The pointwise bound on the weighted quantity `(R - σ)² k(σ)` in the proof of
`TauCeti.sq_mul_le_of_forall_le`: the step estimate for `k` from `σ` to the midpoint
`(σ + R) / 2`, together with the bound `(R - σ') h(σ') ≤ Φ₁` at the midpoint, gives
`(R - σ)² k(σ) ≤ R² a₀ + 4 K c_A (Φ₁ + z)`. -/
private theorem sq_mul_le_add_of_step_midpoint {R z a₀ K cA Φ₁ : ℝ} {k h : ℝ → ℝ}
    (ha₀ : 0 ≤ a₀) (hK0 : 0 ≤ K) (hcA : 0 ≤ cA)
    (hA : ∀ {s t : ℝ}, 0 < s → s < t → t ≤ R →
      k s ≤ a₀ + K * (cA / (t - s) * h t + cA / (t - s) ^ 2 * z))
    (hΦ₁ : ∀ σ ∈ Set.Ioo 0 R, (R - σ) * h σ ≤ Φ₁) {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 R) :
    (R - σ) ^ 2 * k σ ≤ R ^ 2 * a₀ + 4 * K * cA * (Φ₁ + z) := by
  have hσ' : (σ + R) / 2 ∈ Set.Ioo 0 R := ⟨by linarith [hσ.1, hσ.2], by linarith [hσ.2]⟩
  have hσσ' : σ < (σ + R) / 2 := by linarith [hσ.2]
  set d := (R - σ) / 2 with hd
  have hd0 : 0 < d := by linarith [hσ.2]
  have hstep := hA hσ.1 hσσ' hσ'.2.le
  have h1 := hΦ₁ _ hσ'
  rw [show (σ + R) / 2 - σ = d by rw [hd]; ring] at hstep
  rw [show R - (σ + R) / 2 = d by rw [hd]; ring] at h1
  have hRσ : R - σ = 2 * d := by rw [hd]; ring
  calc (R - σ) ^ 2 * k σ
      ≤ (R - σ) ^ 2 * (a₀ + K * (cA / d * h ((σ + R) / 2) + cA / d ^ 2 * z)) :=
        mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
    _ = (R - σ) ^ 2 * a₀ + 4 * K * cA * (d * h ((σ + R) / 2)) +
          4 * K * cA * z := by
        rw [hRσ]
        field_simp
        ring
    _ ≤ R ^ 2 * a₀ + 4 * K * cA * Φ₁ + 4 * K * cA * z := by
        gcongr
        · linarith [hσ.2]
        · linarith [hσ.1]
    _ = _ := by ring

/-- **Absorption over concentric balls.** Let `0 < r < R`, and let `k`, `h`, `y` be nonnegative
functions of the radius, thought of as the norms of `D²u`, `∇u` and `u` on `B_σ`, with `k` and
`h` bounded on `(0, R)` by their values at `R` and `y ≤ z` there. Suppose that for `0 < s < t ≤ R`

`k(s) ≤ a₀ + K (c_A (t - s)⁻¹ h(t) + c_A (t - s)⁻² z)` and
`h(s) ≤ η (k(t) + c_B (t - s)⁻¹ h(t) + c_B (t - s)⁻² y(t)) + (N / η) y(t)` for all `η > 0`.

Then `(R - r)² k(r)` is bounded by `R² a₀` and `z` alone. The proof absorbs the weighted suprema
`sup (R - σ) h(σ)` and `sup (R - σ)² k(σ)` over `0 < σ < R`, applying both inequalities at `σ` and
the midpoint `(σ + R) / 2`. -/
theorem sq_mul_le_of_forall_le {R z a₀ K cA cB N : ℝ} {k h y : ℝ → ℝ} (hR0 : 0 < R)
    (ha₀ : 0 ≤ a₀) (hK1 : 1 ≤ K) (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) (hN : 0 ≤ N)
    (hk0 : ∀ σ, 0 ≤ k σ) (hh0 : ∀ σ, 0 ≤ h σ) (hkR : ∀ σ ∈ Set.Ioo 0 R, k σ ≤ k R)
    (hhR : ∀ σ ∈ Set.Ioo 0 R, h σ ≤ h R) (hyz : ∀ σ ∈ Set.Ioo 0 R, y σ ≤ z)
    (hA : ∀ {s t : ℝ}, 0 < s → s < t → t ≤ R →
      k s ≤ a₀ + K * (cA / (t - s) * h t + cA / (t - s) ^ 2 * z))
    (hB : ∀ {s t : ℝ}, 0 < s → s < t → t ≤ R → ∀ {η : ℝ}, 0 < η →
      h s ≤ η * (k t + cB / (t - s) * h t + cB / (t - s) ^ 2 * y t) + N / η * y t)
    {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    (R - r) ^ 2 * k r ≤
      2 * (R ^ 2 * a₀) + (8 * cA + 256 * cA ^ 2 * N + 16 * cA * N * (4 * cB + 1)) * K ^ 2 * z := by
  -- A negative `z` is excluded by `hA` unless `cA = 0`, and then `hA` gives the bound directly.
  by_cases hz0 : 0 ≤ z
  swap
  · rcases hcA.eq_or_lt with rfl | hcApos
    · have h1 : k r ≤ a₀ := by simpa using hA hr hrR le_rfl
      calc (R - r) ^ 2 * k r ≤ R ^ 2 * a₀ :=
            mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) h1 (hk0 r) (sq_nonneg R)
        _ ≤ 2 * (R ^ 2 * a₀) := by nlinarith [mul_nonneg (sq_nonneg R) ha₀]
        _ = _ := by ring
    · exfalso
      have hneg : K * cA * z < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.1 hz0)
      have hc : Continuous fun u : ℝ => a₀ * u ^ 2 + K * cA * h R * u + K * cA * z := by fun_prop
      obtain ⟨u, hu, hu0, huR⟩ := (((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by simpa using hneg))).and (Ioo_mem_nhdsGT hR0) |>.exists
      have hstep := hA (s := R - u) (t := R) (by linarith) (by linarith) le_rfl
      rw [sub_sub_cancel] at hstep
      have e : a₀ * u ^ 2 + K * cA * h R * u + K * cA * z =
          u ^ 2 * (a₀ + K * (cA / u * h R + cA / u ^ 2 * z)) := by
        field_simp
        ring
      have := mul_nonneg (sq_nonneg u) ((hk0 (R - u)).trans hstep)
      linarith
  -- The weighted suprema `Φ₁ = sup (R - σ) h(σ)` and `Φ₂ = sup (R - σ)² k(σ)` over `0 < σ < R`.
  set I := Set.Ioo (0 : ℝ) R
  have hI : R / 2 ∈ I := ⟨by positivity, by linarith⟩
  have hbdd₁ : BddAbove ((fun σ => (R - σ) * h σ) '' I) := ⟨R * h R, by
    rintro _ ⟨σ, hσ, rfl⟩
    exact mul_le_mul (by linarith [hσ.1]) (hhR σ hσ) (hh0 σ) hR0.le⟩
  have hbdd₂ : BddAbove ((fun σ => (R - σ) ^ 2 * k σ) '' I) := ⟨R ^ 2 * k R, by
    rintro _ ⟨σ, hσ, rfl⟩
    exact mul_le_mul (pow_le_pow_left₀ (by linarith [hσ.2]) (by linarith [hσ.1]) 2)
      (hkR σ hσ) (hk0 σ) (by positivity)⟩
  set Φ₁ := sSup ((fun σ => (R - σ) * h σ) '' I)
  set Φ₂ := sSup ((fun σ => (R - σ) ^ 2 * k σ) '' I)
  have hle₁ : ∀ σ ∈ I, (R - σ) * h σ ≤ Φ₁ := fun σ hσ => le_csSup hbdd₁ ⟨σ, hσ, rfl⟩
  have hle₂ : ∀ σ ∈ I, (R - σ) ^ 2 * k σ ≤ Φ₂ := fun σ hσ => le_csSup hbdd₂ ⟨σ, hσ, rfl⟩
  have hΦ₁0 : 0 ≤ Φ₁ := (mul_nonneg (by linarith) (hh0 _)).trans (hle₁ _ hI)
  have hmid : ∀ σ ∈ I, (σ + R) / 2 ∈ I ∧ σ < (σ + R) / 2 := fun σ hσ =>
    ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, by linarith [hσ.2]⟩
  -- Step (A) at `σ` and the midpoint `σ' = (σ + R) / 2` bounds `Φ₂` by `Φ₁`.
  have hΦ₂ : Φ₂ ≤ R ^ 2 * a₀ + 4 * K * cA * (Φ₁ + z) := by
    refine csSup_le ⟨_, Set.mem_image_of_mem _ hI⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact sq_mul_le_add_of_step_midpoint ha₀ (zero_le_one.trans hK1) hcA hA
      (fun σ hσ => hle₁ σ hσ) hσ
  -- Step (B) with `η = θ (R - σ) / 2` bounds `Φ₁` by a small multiple of `Φ₂` and of itself.
  set θ := 1 / (16 * K * cA + 4 * cB + 1) with hθ
  have hθ0 : 0 < θ := by positivity
  have hΦ₁ : Φ₁ ≤ 2 * θ * Φ₂ + 2 * θ * cB * Φ₁ + (2 * θ * cB + 2 * N / θ) * z := by
    refine csSup_le ⟨_, Set.mem_image_of_mem _ hI⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨hσ', hσσ'⟩ := hmid σ hσ
    set d := (R - σ) / 2 with hd
    have hd0 : 0 < d := by linarith [hσ.2]
    have hstep := hB hσ.1 hσσ' hσ'.2.le (η := θ * d) (by positivity)
    have h1 := hle₁ _ hσ'
    have h2 := hle₂ _ hσ'
    rw [show (σ + R) / 2 - σ = d by rw [hd]; ring] at hstep
    rw [show R - (σ + R) / 2 = d by rw [hd]; ring] at h1 h2
    have hyz' : y ((σ + R) / 2) ≤ z := hyz _ hσ'
    have hRσ : R - σ = 2 * d := by rw [hd]; ring
    calc (R - σ) * h σ
        ≤ (R - σ) * (θ * d * (k ((σ + R) / 2) + cB / d * h ((σ + R) / 2) +
            cB / d ^ 2 * y ((σ + R) / 2)) + N / (θ * d) * y ((σ + R) / 2)) :=
          mul_le_mul_of_nonneg_left hstep (by linarith [hσ.2])
      _ = 2 * θ * (d ^ 2 * k ((σ + R) / 2)) + 2 * θ * cB * (d * h ((σ + R) / 2)) +
            (2 * θ * cB + 2 * N / θ) * y ((σ + R) / 2) := by
          rw [hRσ]
          field_simp
          ring
      _ ≤ _ := by gcongr
  -- Absorbing `Φ₁`, then bounding `Φ₂`.
  have hθeq : θ * (16 * K * cA + 4 * cB + 1) = 1 := by
    rw [hθ]
    exact one_div_mul_cancel (by positivity)
  exact (hle₂ r ⟨hr, hrR⟩).trans
    (le_two_mul_add_mul_sq_mul_of_le_of_le hΦ₁0 hz0 (by positivity) hK1 hcA hcB hN hθ0 hθeq hΦ₂ hΦ₁)

/-- **Absorbing bounded lower-order terms in the step between concentric balls.** Let
`0 < s < t ≤ R`. If the step between `B_s` and `B_t` bounds `k` by `a G` plus terms in
`(t - s)⁻¹ h` and `(t - s)⁻² z`, and `G ≤ F + β h + γ z`, then since `t - s ≤ R` the terms `β h`
and `γ z` are absorbed into the last two terms: their coefficient `K` becomes
`K + a (β R + γ R²)` and the constant `cA` becomes `cA + 1`. This puts a step estimate with
lower-order terms into the form required by `TauCeti.sq_mul_le_of_forall_le`, as in the interior
`W^{2,p}` estimate with lower-order terms. -/
theorem le_add_mul_of_le_add_of_le_add_mul_add_mul {k G F h z a K cA β γ R s t : ℝ}
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hcA : 0 ≤ cA) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hh : 0 ≤ h)
    (hz : 0 ≤ z) (hs : 0 < s) (hst : s < t) (htR : t ≤ R)
    (hk : k ≤ a * G + K * (cA / (t - s) * h + cA / (t - s) ^ 2 * z))
    (hG : G ≤ F + β * h + γ * z) :
    k ≤ a * F + (K + a * (β * R + γ * R ^ 2)) *
      ((cA + 1) / (t - s) * h + (cA + 1) / (t - s) ^ 2 * z) := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hR0 : 0 < R := by linarith
  set P := h / (t - s) with hP
  set W := z / (t - s) ^ 2 with hW
  have hP0 : 0 ≤ P := div_nonneg hh hts.le
  have hW0 : 0 ≤ W := div_nonneg hz (by positivity)
  have e1 : ∀ e : ℝ, e / (t - s) * h = e * P := fun e => by rw [hP]; ring
  have e2 : ∀ e : ℝ, e / (t - s) ^ 2 * z = e * W := fun e => by rw [hW]; ring
  -- `h ≤ R P` and `z ≤ R² W`, because `t - s ≤ R`.
  have hhP : h ≤ R * P := by
    rw [hP, mul_div_assoc', le_div_iff₀ hts, mul_comm R]
    exact mul_le_mul_of_nonneg_left (by linarith) hh
  have hzW : z ≤ R ^ 2 * W := by
    rw [hW, mul_div_assoc', le_div_iff₀ (by positivity), mul_comm (R ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.le (by linarith) 2) hz
  rw [e1, e2] at hk ⊢
  have hβR : 0 ≤ β * R := mul_nonneg hβ hR0.le
  have hγR : 0 ≤ γ * R ^ 2 := mul_nonneg hγ (sq_nonneg R)
  have hQ0 : 0 ≤ a * (β * R + γ * R ^ 2) := by positivity
  have hlow : a * (β * h + γ * z) ≤ a * (β * R + γ * R ^ 2) * (P + W) := by
    have h1 : β * h + γ * z ≤ β * R * P + γ * R ^ 2 * W := by
      have := mul_le_mul_of_nonneg_left hhP hβ
      have := mul_le_mul_of_nonneg_left hzW hγ
      linarith
    have h2 : β * R * P + γ * R ^ 2 * W ≤ (β * R + γ * R ^ 2) * (P + W) := by
      linarith [mul_nonneg hβR hW0, mul_nonneg hγR hP0]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) ha
  have haG := mul_le_mul_of_nonneg_left hG ha
  have hPW : 0 ≤ P + W := add_nonneg hP0 hW0
  have hrest : 0 ≤ K * (P + W) + a * (β * R + γ * R ^ 2) * cA * (P + W) :=
    add_nonneg (mul_nonneg hK hPW) (mul_nonneg (mul_nonneg hQ0 hcA) hPW)
  linarith

/-- One step of the absorption: Young's inequality turns the step estimate into
`f s ≤ f t / 2 + A (t - s)^(-1/θ) + B`. -/
private theorem le_half_add_of_step {θ Cs R Γ X ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hCs : 0 ≤ Cs) (hΓ : 0 ≤ Γ) (hX : 0 ≤ X) (hε : 0 ≤ ε) {f : ℝ → ℝ} (hf0 : ∀ σ, 0 ≤ f σ)
    {s t : ℝ} (hs : R / 2 ≤ s) (hst : s < t) (htR : t ≤ R)
    (hstep : f s ≤ Cs * ((1 + t / (t - s)) * Γ + t / (t - s) * ε * (X ^ θ * f t ^ (1 - θ)))) :
    f s ≤ 1 / 2 * f t + ((2 * Cs * ε * R) ^ θ⁻¹ * X + Cs * Γ * R * (R / 2) ^ (θ⁻¹ - 1)) *
      (t - s) ^ (-θ⁻¹) + Cs * Γ := by
  set β := θ⁻¹
  have hβ1 : 1 ≤ β := one_le_inv₀ hθ0 |>.2 hθ1
  have hR : 0 < R := by linarith
  have hts : 0 < t - s := sub_pos.2 hst
  have htsR : t - s ≤ R / 2 := by linarith
  have ht : 0 < t := by linarith
  have hτ : t / (t - s) ≤ R * (R / 2) ^ (β - 1) * (t - s) ^ (-β) := by
    have e : (t - s)⁻¹ = (t - s) ^ (β - 1) * (t - s) ^ (-β) := by
      rw [← Real.rpow_add hts, show β - 1 + -β = -1 by ring, Real.rpow_neg_one]
    calc t / (t - s) ≤ R / (t - s) := by gcongr
      _ = R * ((t - s) ^ (β - 1) * (t - s) ^ (-β)) := by rw [div_eq_mul_inv, e]
      _ ≤ R * ((R / 2) ^ (β - 1) * (t - s) ^ (-β)) := by
        gcongr
      _ = _ := by ring
  have hK : (2 * (Cs * (t / (t - s)) * ε)) ^ β ≤ (2 * Cs * ε * R) ^ β * (t - s) ^ (-β) := by
    rw [Real.rpow_neg hts.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hts.le]
    gcongr
    rw [le_div_iff₀ hts]
    have : t / (t - s) * (t - s) = t := div_mul_cancel₀ _ hts.ne'
    nlinarith [mul_nonneg hCs hε]
  have hY := Real.mul_rpow_mul_rpow_le_half_add (K := Cs * (t / (t - s)) * ε)
    (mul_nonneg (mul_nonneg hCs (div_nonneg ht.le hts.le)) hε) hX (hf0 t) hθ0 hθ1
  calc f s ≤ Cs * ((1 + t / (t - s)) * Γ + t / (t - s) * ε * (X ^ θ * f t ^ (1 - θ))) :=
        hstep
    _ = Cs * Γ + Cs * Γ * (t / (t - s)) +
        Cs * (t / (t - s)) * ε * (X ^ θ * f t ^ (1 - θ)) := by ring
    _ ≤ Cs * Γ + Cs * Γ * (R * (R / 2) ^ (β - 1) * (t - s) ^ (-β)) +
        (f t / 2 + (2 * Cs * ε * R) ^ β * (t - s) ^ (-β) * X) := by
        refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hτ (by positivity)))
          (hY.trans ?_)
        gcongr
    _ = _ := by ring

/-- **Absorption over concentric balls.** Fix `0 < θ ≤ 1` and `Cs ≥ 0`. If a nonnegative function
`f`, bounded on `[R/2, R]`, satisfies for `R/2 ≤ s < t ≤ R`

`f s ≤ Cs ((1 + t/(t - s)) Γ + t/(t - s) ε X^θ (f t)^(1-θ))`,

then `f (R/2) ≤ C₁ (Γ + ε^(1/θ) X)`, with `C₁` depending only on `θ` and `Cs`. -/
theorem exists_le_mul_add_rpow_mul_of_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {Cs : ℝ}
    (hCs : 0 ≤ Cs) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {f : ℝ → ℝ} {R Γ X ε : ℝ}, 0 < R → 0 ≤ Γ → 0 ≤ X → 0 ≤ ε →
      (∀ σ, 0 ≤ f σ) → BddAbove (f '' Icc (R / 2) R) →
      (∀ s t, R / 2 ≤ s → s < t → t ≤ R →
        f s ≤ Cs * ((1 + t / (t - s)) * Γ + t / (t - s) * ε * (X ^ θ * f t ^ (1 - θ)))) →
      f (R / 2) ≤ C₁ * (Γ + ε ^ θ⁻¹ * X) := by
  obtain ⟨Cab, hCab, habs⟩ :=
    exists_le_mul_mul_rpow_add_of_le_mul_add (θ := 1 / 2) (by norm_num) (by norm_num) θ⁻¹
  refine ⟨Cab * ((4 * Cs) ^ θ⁻¹ + 3 * Cs), by positivity,
    fun {f R Γ X ε} hR hΓ hX hε hf0 hbdd hstep => ?_⟩
  set β := θ⁻¹
  set A := (2 * Cs * ε * R) ^ β * X + Cs * Γ * R * (R / 2) ^ (β - 1)
  have hA : 0 ≤ A := by positivity
  have key : ∀ s t, R / 2 ≤ s → s < t → t ≤ R →
      f s ≤ 1 / 2 * f t + A * (t - s) ^ (-β) + Cs * Γ := fun s t hs hst htR =>
    le_half_add_of_step hθ0 hθ1 hCs hΓ hX hε hf0 hs hst htR (hstep s t hs hst htR)
  have h := habs (f := f) (r₀ := R / 2) (r₁ := R) (by linarith) hA (by positivity) hbdd key
  have hR2 : 0 < R / 2 := by positivity
  have hAR : A * (R - R / 2) ^ (-β) = (4 * Cs) ^ β * ε ^ β * X + 2 * (Cs * Γ) := by
    rw [show R - R / 2 = R / 2 by ring]
    simp only [A, add_mul]
    congr 1
    · rw [mul_comm _ X, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_neg hR2.le, ← Real.inv_rpow hR2.le,
        ← Real.mul_rpow (by positivity) (by positivity),
        show 2 * Cs * ε * R * (R / 2)⁻¹ = 4 * Cs * ε by field_simp; ring,
        Real.mul_rpow (by positivity) hε]
      ring
    · rw [mul_assoc, ← Real.rpow_add hR2, show β - 1 + -β = -1 by ring, Real.rpow_neg_one]
      field_simp
  rw [hAR] at h
  calc f (R / 2) ≤ Cab * ((4 * Cs) ^ β * ε ^ β * X + 2 * (Cs * Γ) + Cs * Γ) := h
    _ ≤ Cab * (((4 * Cs) ^ β + 3 * Cs) * (Γ + ε ^ β * X)) := by
        gcongr
        nlinarith [mul_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * Cs) β)
          (mul_nonneg (Real.rpow_nonneg hε β) hX), mul_nonneg hCs hΓ,
          mul_nonneg hCs (mul_nonneg (Real.rpow_nonneg hε β) hX),
          mul_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * Cs) β) hΓ]
    _ = _ := by ring

/-- The interpolation inequality for `∇u` at the parameter `η = d / (4 (c + 1))`, where `d ≤ 1` is
the difference of the scaled radii. -/
private theorem le_quarter_add_of_forall_le {c N d h k' h' y' : ℝ} (hc : 0 ≤ c) (hN : 0 ≤ N)
    (hd : 0 < d) (hd1 : d ≤ 1) (hk' : 0 ≤ k') (hh' : 0 ≤ h') (hy' : 0 ≤ y')
    (hh : ∀ {η : ℝ}, 0 < η → h ≤ η * (k' + c / d * h' + c / d ^ 2 * y') + N / η * y') :
    h ≤ 1 / 4 * (k' + h') + (c + 4 * (c + 1) * N) * (d ^ 2)⁻¹ * y' := by
  have hη : 0 < d / (4 * (c + 1)) := by positivity
  refine (hh hη).trans ?_
  have e : d / (4 * (c + 1)) * (k' + c / d * h' + c / d ^ 2 * y') + N / (d / (4 * (c + 1))) * y' =
      d / (4 * (c + 1)) * k' + c / (4 * (c + 1)) * h' +
        (c / (4 * (c + 1)) * d + 4 * (c + 1) * N * d) * (d ^ 2)⁻¹ * y' := by
    field_simp
    ring
  have b1 : d / (4 * (c + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have b2 : c / (4 * (c + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have b3 : c / (4 * (c + 1)) * d + 4 * (c + 1) * N * d ≤ c + 4 * (c + 1) * N := by
    refine add_le_add ?_ (mul_le_of_le_one_right (by positivity) hd1)
    exact (mul_le_of_le_one_right (by positivity) hd1).trans
      (div_le_self hc (by nlinarith))
  rw [e, mul_add (1 / 4 : ℝ)]
  gcongr

/-- The interpolation inequality for `u` at the parameter `ε = d² / (4 A)`. -/
private theorem mul_inv_sq_mul_le_of_forall_le {A C₃ m d W h' y' : ℝ} (hA : 1 ≤ A) (hd : 0 < d)
    (hd1 : d ≤ 1)
    (hint : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → y' ≤ ε * h' + C₃ * ε ^ (-m) * W) :
    A * (d ^ 2)⁻¹ * y' ≤
      1 / 4 * h' + A * (C₃ * (4 * A) ^ m) * ((d ^ 2)⁻¹ * d ^ (-(2 * m))) * W := by
  have hd2 : 0 < d ^ 2 := by positivity
  have h4 := hint (ε := d ^ 2 / (4 * A)) (by positivity)
    ((div_le_one (by positivity)).2 (by linarith [pow_le_one₀ (n := 2) hd.le hd1]))
  have e2 : (d ^ 2 / (4 * A)) ^ (-m) = (4 * A) ^ m * d ^ (-(2 * m)) := by
    rw [Real.div_rpow hd2.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ 4 * A),
      div_inv_eq_mul, ← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le]
    push_cast
    ring_nf
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  rw [e2]
  field_simp

/-- **One step of the absorption.** The estimates for the scaled norms `k`, `h`, `y` of `D²u`, `∇u`
and `u` on `B_{σR}` combine, when `y` is interpolated with a parameter proportional to
`(τ - σ)²`, into a bound of `k + h + y` at `σ` by half of its value at `τ`. -/
private theorem add_add_le_half_mul_add_of_forall_le {A₁ c N C₃ m G W d k h y k' h' y' : ℝ}
    (hA₁ : 0 ≤ A₁) (hc : 0 ≤ c) (hN : 0 ≤ N) (hC₃ : 0 ≤ C₃) (hm : 0 ≤ m) (hG : 0 ≤ G) (hW : 0 ≤ W)
    (hd : 0 < d) (hd1 : d ≤ 1) (hk' : 0 ≤ k') (hh' : 0 ≤ h') (hy' : 0 ≤ y') (hy : y ≤ y')
    (hk : d ^ 2 * k ≤ A₁ * (G + y'))
    (hh : ∀ {η : ℝ}, 0 < η → h ≤ η * (k' + c / d * h' + c / d ^ 2 * y') + N / η * y')
    (hint : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → y' ≤ ε * h' + C₃ * ε ^ (-m) * W) :
    k + h + y ≤ 1 / 2 * (k' + h' + y') +
      ((A₁ + c + 4 * (c + 1) * N + 1) *
        (1 + C₃ * (4 * (A₁ + c + 4 * (c + 1) * N + 1)) ^ m) * (G + W)) * d ^ (-(2 + 2 * m)) := by
  set A := A₁ + c + 4 * (c + 1) * N + 1 with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith [mul_nonneg hc hN]
  have hd2 : 0 < d ^ 2 := by positivity
  have hd21 : d ^ 2 ≤ 1 := pow_le_one₀ hd.le hd1
  have hi1 : 1 ≤ (d ^ 2)⁻¹ := one_le_inv₀ hd2 |>.2 hd21
  -- The bound of `k + h + y` by the data and `y'`.
  have h1 : k ≤ A₁ * (G + y') * (d ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hd2]
    linarith
  have h2 : h ≤ 1 / 4 * (k' + h') + (c + 4 * (c + 1) * N) * (d ^ 2)⁻¹ * y' :=
    le_quarter_add_of_forall_le hc hN hd hd1 hk' hh' hy' hh
  have h3 : k + h + y ≤ 1 / 4 * (k' + h') + A * (d ^ 2)⁻¹ * (G + y') := by
    have b1 : y' ≤ (d ^ 2)⁻¹ * y' := le_mul_of_one_le_left hy' hi1
    have b2 : 0 ≤ (c + 4 * (c + 1) * N + 1) * (d ^ 2)⁻¹ * G := by positivity
    have e : A * (d ^ 2)⁻¹ * (G + y') = A₁ * (G + y') * (d ^ 2)⁻¹ +
        (c + 4 * (c + 1) * N) * (d ^ 2)⁻¹ * y' + (d ^ 2)⁻¹ * y' +
        (c + 4 * (c + 1) * N + 1) * (d ^ 2)⁻¹ * G := by rw [hA]; ring
    rw [e]
    linarith
  have e1 : (d ^ 2)⁻¹ * d ^ (-(2 * m)) = d ^ (-(2 + 2 * m)) := by
    rw [← Real.rpow_natCast d 2, ← Real.rpow_neg hd.le, ← Real.rpow_add hd]
    push_cast
    ring_nf
  have h5 := mul_inv_sq_mul_le_of_forall_le hA1 hd hd1 hint
  rw [e1] at h5
  have h6 : (d ^ 2)⁻¹ ≤ d ^ (-(2 + 2 * m)) := by
    rw [← e1]
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith))
  have h7 : A * (d ^ 2)⁻¹ * G ≤ A * d ^ (-(2 + 2 * m)) * G := by gcongr
  have h8 : 0 ≤ A * d ^ (-(2 + 2 * m)) * W := by positivity
  have h9 : 0 ≤ A * (C₃ * (4 * A) ^ m) * d ^ (-(2 + 2 * m)) * G := by positivity
  have e3 : A * (1 + C₃ * (4 * A) ^ m) * (G + W) * d ^ (-(2 + 2 * m)) =
      A * d ^ (-(2 + 2 * m)) * G + A * d ^ (-(2 + 2 * m)) * W +
        A * (C₃ * (4 * A) ^ m) * d ^ (-(2 + 2 * m)) * G +
        A * (C₃ * (4 * A) ^ m) * d ^ (-(2 + 2 * m)) * W := by ring
  rw [e3]
  linarith

/-- **Absorption for three monotone quantities over concentric balls.** Let `0 ≤ θ < 1`. There is
`C ≥ 0`, depending only on `A₁`, `c`, `N`, `C₃`, `m` and `θ`, with the following property. Let `k`,
`h`, `y` be nonnegative functions of the scaled radius, monotone on `[θ, 1]`, thought of as the
scaled norms of `D²u`, `∇u` and `u` on `B_{σR}`, and let `G, W ≥ 0`. Suppose that for
`θ ≤ σ < τ ≤ 1`

`(τ - σ)² k(σ) ≤ A₁ (G + y(τ))` and
`h(σ) ≤ η (k(τ) + c (τ - σ)⁻¹ h(τ) + c (τ - σ)⁻² y(τ)) + (N / η) y(τ)` for all `η > 0`,

and that `y(τ) ≤ ε h(τ) + C₃ ε⁻ᵐ W` for `θ ≤ τ ≤ 1` and `0 < ε ≤ 1`. Then
`k(θ) + h(θ) + y(θ) ≤ C (G + W)`.

In contrast to `TauCeti.sq_mul_le_of_forall_le`, the quantity `y` is absorbed as well, so that only
the data `G` and the lower norm `W` remain on the right. -/
theorem exists_add_add_le_mul_add_of_monotoneOn {A₁ c N C₃ m θ : ℝ} (hA₁ : 0 ≤ A₁) (hc : 0 ≤ c)
    (hN : 0 ≤ N) (hC₃ : 0 ≤ C₃) (hm : 0 ≤ m) (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k h y : ℝ → ℝ} {G W : ℝ}, 0 ≤ G → 0 ≤ W →
      (∀ σ, 0 ≤ k σ) → (∀ σ, 0 ≤ h σ) → (∀ σ, 0 ≤ y σ) →
      MonotoneOn k (Icc θ 1) → MonotoneOn h (Icc θ 1) → MonotoneOn y (Icc θ 1) →
      (∀ {σ τ : ℝ}, θ ≤ σ → σ < τ → τ ≤ 1 → (τ - σ) ^ 2 * k σ ≤ A₁ * (G + y τ)) →
      (∀ {σ τ : ℝ}, θ ≤ σ → σ < τ → τ ≤ 1 → ∀ {η : ℝ}, 0 < η →
        h σ ≤ η * (k τ + c / (τ - σ) * h τ + c / (τ - σ) ^ 2 * y τ) + N / η * y τ) →
      (∀ {τ : ℝ}, θ ≤ τ → τ ≤ 1 → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        y τ ≤ ε * h τ + C₃ * ε ^ (-m) * W) →
      k θ + h θ + y θ ≤ C * (G + W) := by
  obtain ⟨C, hC, H⟩ := exists_le_mul_mul_rpow_add_of_le_mul_add (θ := 1 / 2) (by norm_num)
    (by norm_num) (2 + 2 * m)
  set A := A₁ + c + 4 * (c + 1) * N + 1
  set D := A * (1 + C₃ * (4 * A) ^ m)
  have : 0 ≤ D := by positivity
  have : 0 < 1 - θ := sub_pos.2 hθ1
  refine ⟨C * (D * (1 - θ) ^ (-(2 + 2 * m))), by positivity,
    fun {k h y G W} hG hW hk0 hh0 hy0 hkm hhm hym h₁ h₂ h₃ => ?_⟩
  have h1mem : 1 ∈ Icc θ 1 := right_mem_Icc.2 hθ1.le
  have := H (f := fun σ => k σ + h σ + y σ) (A := D * (G + W)) (B := 0) hθ1 (by positivity)
    le_rfl ⟨k 1 + h 1 + y 1, by
      rintro _ ⟨σ, hσ, rfl⟩
      exact add_le_add (add_le_add (hkm hσ h1mem hσ.2) (hhm hσ h1mem hσ.2))
        (hym hσ h1mem hσ.2)⟩ fun σ τ hσ hστ hτ => by
      rw [add_zero]
      exact add_add_le_half_mul_add_of_forall_le hA₁ hc hN hC₃ hm hG hW (sub_pos.2 hστ)
        (by linarith) (hk0 τ) (hh0 τ) (hy0 τ)
        (hym ⟨hσ, hστ.le.trans hτ⟩ ⟨hσ.trans hστ.le, hτ⟩ hστ.le)
        (h₁ hσ hστ hτ) (h₂ hσ hστ hτ) (h₃ (hσ.trans hστ.le) hτ)
  refine this.trans_eq ?_
  ring

end TauCeti
