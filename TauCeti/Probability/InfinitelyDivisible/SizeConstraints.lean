/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.Probability.InfinitelyDivisible.Basic
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.Probability.InfinitelyDivisible.Stable

/-!
# Size constraints on infinitely divisible laws

The characteristic function `φ` of an infinitely divisible law `μ` on `ℝ` cannot decay faster
than a Gaussian, and `μ` cannot have bounded support unless it is a point mass.

* **Doubling.** `‖φ(t)‖ ^ 4 ≤ ‖φ(2t)‖` for every `t`. For every `n` the function `‖φ‖ ^ (2 / n)`
  is the characteristic function of a probability law (the symmetrised `n`-th root), so the
  doubling inequality `1 - ψ(2t)² ≤ 4 (1 - ψ(t)²)` of characteristic functions applies to it;
  letting `n → ∞` gives `-log ‖φ(2t)‖ ≤ -4 log ‖φ(t)‖`.
* **A Gaussian lower bound.** Some `γ > 0` has `exp (-γ t²) / 2 ≤ ‖φ(t)‖` for all `t`: iterate the
  doubling inequality from an interval `[-δ, δ]` on which `‖φ‖ ≥ 1/2`.
* **No bounded support.** If `μ` is carried by `[-R, R]`, then every `n`-th root of `μ` is carried
  by `[-R/n, R/n]`, so its characteristic function has modulus at least `1 - (tR/n)² / 2`, and
  `‖φ(t)‖ ≥ (1 - (tR/n)² / 2) ^ n ≥ 1 - (tR)² / (2n)`. Letting `n → ∞` gives `‖φ‖ = 1`, so `μ` is
  a point mass.
* **Consequence.** For `α > 2`, `exp (-|t| ^ α)` is not a characteristic function: if it were, the
  law would be infinitely divisible (its `n`-th roots are rescaled copies), and the function decays
  faster than every Gaussian.

## Main results

* `TauCeti.IsInfinitelyDivisible.norm_charFun_pow_four_le`: `‖φ(t)‖ ^ 4 ≤ ‖φ(2t)‖`.
* `TauCeti.IsInfinitelyDivisible.exists_norm_charFun_ge`: some `γ > 0` has
  `exp (-γ t²) / 2 ≤ ‖φ(t)‖` for all `t`.
* `TauCeti.ae_abs_le_div_of_iidSumLaw_compl_Icc`: if the sum of `n` independent draws from `ν`
  is carried by `[-R, R]`, then `ν` is carried by `[-R / n, R / n]`.
* `TauCeti.IsInfinitelyDivisible.isDegenerate_of_measure_compl_Icc`: an infinitely divisible law
  carried by `[-R, R]` is a point mass.
* `TauCeti.charFun_ne_exp_neg_abs_rpow`: for `α > 2`, `t ↦ exp (-|t| ^ α)` is not the
  characteristic function of a measure on `ℝ`.

## References

* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Corollary 16.11, p. 371, Example 16.2(x), p. 368, and Exercise 16.1.1, p. 381.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace TauCeti

/-- **Doubling.** The characteristic function `φ` of an infinitely divisible law on `ℝ` satisfies
`‖φ(t)‖ ^ 4 ≤ ‖φ(2t)‖`. -/
theorem IsInfinitelyDivisible.norm_charFun_pow_four_le {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) (t : ℝ) : ‖charFun μ t‖ ^ 4 ≤ ‖charFun μ (2 * t)‖ := by
  have ha : 0 < ‖charFun μ t‖ := norm_pos_iff.2 (hμ.charFun_ne_zero t)
  have hb : 0 < ‖charFun μ (2 * t)‖ := norm_pos_iff.2 (hμ.charFun_ne_zero _)
  set a := ‖charFun μ t‖
  set b := ‖charFun μ (2 * t)‖
  -- The doubling inequality for the law with characteristic function `‖φ‖ ^ (2 / (n + 1))`,
  -- together with `1 - y ≤ -log y ≤ (1 - y) / y`, gives `-log b * b ^ e ≤ -4 log a`.
  have key : ∀ n : ℕ, -Real.log b * b ^ (4 / ((n : ℝ) + 1)) ≤ -4 * Real.log a := by
    intro n
    obtain ⟨ρ, hρ⟩ := hμ.exists_charFun_eq_norm_rpow n
    have hd := Measure.one_sub_norm_charFun_two_mul_sq_le (ρ : Measure ℝ) t
    have hsq : ∀ s, ‖charFun (ρ : Measure ℝ) s‖ ^ 2 = ‖charFun μ s‖ ^ (4 / ((n : ℝ) + 1)) := by
      intro s
      rw [hρ, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      push_cast
      ring
    rw [hsq, hsq] at hd
    set e : ℝ := 4 / ((n : ℝ) + 1)
    have he : 0 < e := by positivity
    have hbe : 0 < b ^ e := Real.rpow_pos_of_pos hb e
    have h1 : 1 - a ^ e ≤ -(e * Real.log a) := by
      rw [← Real.log_rpow ha]
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha e)]
    have h2 : -(e * Real.log b) * b ^ e ≤ 1 - b ^ e := by
      have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hbe)
      rw [Real.log_inv, Real.log_rpow hb] at hl
      have := mul_le_mul_of_nonneg_right hl hbe.le
      rwa [sub_mul, inv_mul_cancel₀ hbe.ne', one_mul] at this
    refine le_of_mul_le_mul_left ?_ he
    nlinarith
  have hexp : Tendsto (fun n : ℕ ↦ 4 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h4 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
    rw [mul_zero] at h4
    exact h4.congr fun n ↦ by ring
  have hlim : Tendsto (fun n : ℕ ↦ -Real.log b * b ^ (4 / ((n : ℝ) + 1))) atTop
      (𝓝 (-Real.log b)) := by
    simpa using ((Real.continuousAt_const_rpow hb.ne').tendsto.comp hexp).const_mul (-Real.log b)
  have hlog := le_of_tendsto' hlim key
  rw [← Real.log_le_log_iff (by positivity) hb, Real.log_pow]
  push_cast
  linarith

/-- **A Gaussian lower bound.** The characteristic function `φ` of an infinitely divisible law on
`ℝ` satisfies `exp (-γ t²) / 2 ≤ ‖φ(t)‖` for some `γ > 0` and all `t`. -/
theorem IsInfinitelyDivisible.exists_norm_charFun_ge {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) :
    ∃ γ > 0, ∀ t, Real.exp (-γ * t ^ 2) / 2 ≤ ‖charFun μ t‖ := by
  have := hμ.isProbabilityMeasure
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ t, |t| ≤ δ → 1 / 2 ≤ ‖charFun μ t‖ := by
    obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.1
      (continuous_charFun_of_opensMeasurableSpace (μ := μ)).norm.continuousAt (1 / 2)
      (by norm_num)
    refine ⟨ε / 2, by positivity, fun t ht ↦ ?_⟩
    have h' := h (x := t) (by rw [Real.dist_0_eq_abs]; linarith)
    -- `‖φ(0)‖ = 1`, so `h'` reads `|‖φ(t)‖ - 1| < 1 / 2`.
    rw [charFun_zero, probReal_univ, Complex.ofReal_one, norm_one, Real.dist_eq] at h'
    linarith [(abs_lt.1 h').1]
  set γ := 4 * Real.log 2 / δ ^ 2
  have hγ : 0 < γ := by positivity
  have hγδ : γ * (δ / 2) ^ 2 = Real.log 2 := by
    simp only [γ]
    field_simp
    ring
  -- Iterating the doubling inequality: `exp (-γ t²) ≤ ‖φ(t)‖` for `δ / 2 ≤ |t| ≤ 2 ^ k δ`.
  have key : ∀ k : ℕ, ∀ t, δ / 2 ≤ |t| → |t| ≤ 2 ^ k * δ →
      Real.exp (-γ * t ^ 2) ≤ ‖charFun μ t‖ := by
    intro k
    induction k with
    | zero =>
      intro t h1 h2
      refine le_trans ?_ (hball t (by simpa using h2))
      have ht : (δ / 2) ^ 2 ≤ t ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) h1 2
      have hle : Real.log 2 ≤ γ * t ^ 2 := hγδ ▸ mul_le_mul_of_nonneg_left ht hγ.le
      calc Real.exp (-γ * t ^ 2) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    | succ k ih =>
      intro t h1 h2
      rcases le_or_gt |t| δ with h | h
      · exact ih t h1 (h.trans (le_mul_of_one_le_left hδ.le (one_le_pow₀ one_le_two)))
      have hs := ih (t / 2) (by rw [abs_div, abs_two]; linarith)
        (by rw [abs_div, abs_two]; rw [pow_succ] at h2; linarith)
      calc Real.exp (-γ * t ^ 2) = Real.exp (-γ * (t / 2) ^ 2) ^ 4 := by
            rw [← Real.exp_natCast_mul]
            ring_nf
        _ ≤ ‖charFun μ (t / 2)‖ ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le hs 4
        _ ≤ ‖charFun μ (2 * (t / 2))‖ := hμ.norm_charFun_pow_four_le _
        _ = ‖charFun μ t‖ := by rw [mul_div_cancel₀ t two_ne_zero]
  refine ⟨γ, hγ, fun t ↦ ?_⟩
  rcases lt_or_ge |t| (δ / 2) with h | h
  · refine le_trans ?_ (hball t (by linarith))
    have : Real.exp (-γ * t ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
    linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (|t| / δ) one_lt_two
  rw [div_lt_iff₀ hδ] at hk
  exact (half_le_self (Real.exp_pos _).le).trans (key k t h hk.le)

/-- **Roots of a law with bounded support.** If the sum of `n ≥ 1` independent draws from a
σ-finite measure `ν` on `ℝ` is carried by `[-R, R]`, then `ν` is carried by `[-R / n, R / n]`:
`n` draws above `R / n` sum to more than `R`. -/
theorem ae_abs_le_div_of_iidSumLaw_compl_Icc {ν : Measure ℝ} [SigmaFinite ν] {n : ℕ} (hn : 0 < n)
    {R : ℝ} (hR : iidSumLaw ν n (Icc (-R) R)ᶜ = 0) : ∀ᵐ x ∂ν, |x| ≤ R / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnull : ∀ s u : Set ℝ, u ⊆ (Icc (-R) R)ᶜ →
      (∀ x : Fin n → ℝ, (∀ i, x i ∈ s) → ∑ i, x i ∈ u) → ν s = 0 := fun s u hu hs ↦
    (pow_eq_zero_iff hn.ne').1 (nonpos_iff_eq_zero.1 ((measure_pow_le_iidSumLaw ν hs).trans
      (measure_mono_null hu hR).le))
  have hsum : ∀ (x : Fin n → ℝ) (f : ℝ → ℝ), (∀ i, R / n < f (x i)) → R < ∑ i, f (x i) := by
    intro x f hx
    have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
      fun i _ ↦ hx i
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn'.ne'] at this
  have hI : ν (Ioi (R / n)) = 0 :=
    hnull _ (Ioi R) (fun y hy h ↦ (not_lt.2 h.2) hy) fun x hx ↦ hsum x id hx
  have hI' : ν (Iio (-(R / n))) = 0 := by
    refine hnull _ (Iio (-R)) (fun y hy h ↦ (not_lt.2 h.1) hy) fun x hx ↦ ?_
    have := hsum x (fun y ↦ -y) fun i ↦ lt_neg_of_lt_neg (hx i)
    rw [Finset.sum_neg_distrib] at this
    exact lt_neg_of_lt_neg this
  refine ae_iff.2 (measure_mono_null (fun x hx ↦ ?_) (measure_union_null hI hI'))
  rcases lt_abs.1 (not_le.1 hx) with h | h
  · exact Or.inl h
  · exact Or.inr (lt_neg_of_lt_neg h)

/-- **No bounded support.** An infinitely divisible law on `ℝ` carried by `[-R, R]` is a point
mass. -/
theorem IsInfinitelyDivisible.isDegenerate_of_measure_compl_Icc {μ : Measure ℝ}
    (hμ : IsInfinitelyDivisible μ) {R : ℝ} (hR : μ (Icc (-R) R)ᶜ = 0) : IsDegenerate μ := by
  have := hμ.isProbabilityMeasure
  refine isDegenerate_of_forall_norm_charFun_eq_one μ fun t ↦
    le_antisymm (norm_charFun_le_one t) ?_
  -- For every `n ≥ 1`, `1 - (t R)² / 2 / n ≤ ‖φ(t)‖`.
  have key : ∀ n : ℕ, 0 < n → 1 - (t * R) ^ 2 / 2 / n ≤ ‖charFun μ t‖ := by
    intro n hn
    obtain ⟨ν, hν, rfl⟩ := hμ.exists_iidSumLaw_eq hn
    have hsupp := ae_abs_le_div_of_iidSumLaw_compl_Icc hn hR
    have hre := one_sub_sq_div_two_mul_le_re_charFun hsupp t
    rw [probReal_univ, mul_one] at hre
    rw [charFun_iidSumLaw, norm_pow]
    rcases le_or_gt (1 - (t * R) ^ 2 / 2 / n) 0 with h | h
    · exact h.trans (by positivity)
    set x := (t * (R / n)) ^ 2 / 2
    have hx : n * x = (t * R) ^ 2 / 2 / n := by
      simp only [x]
      field_simp
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ n * x := le_mul_of_one_le_left hx0 (Nat.one_le_cast.2 hn)
    calc 1 - (t * R) ^ 2 / 2 / n = 1 + n * (-x) := by rw [← hx]; ring
      _ ≤ (1 + -x) ^ n := one_add_mul_le_pow (by linarith) n
      _ ≤ ‖charFun ν t‖ ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith [hre.trans (re_le_norm _)]) n
  have hlim : Tendsto (fun n : ℕ ↦ 1 - (t * R) ^ 2 / 2 / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat ((t * R) ^ 2 / 2))
  exact le_of_tendsto hlim ((eventually_gt_atTop 0).mono key)

/-- For `α > 2`, `t ↦ exp (-|t| ^ α)` is not the characteristic function of a measure on `ℝ`:
such a law would be infinitely divisible, with the rescaled laws as roots, and its characteristic
function decays faster than every Gaussian. -/
theorem charFun_ne_exp_neg_abs_rpow (μ : Measure ℝ) {α : ℝ} (hα : 2 < α) :
    charFun μ ≠ fun t ↦ cexp (-((|t| ^ α : ℝ) : ℂ)) := by
  intro hφ
  have hα0 : 0 < α := by linarith
  have hprob : IsProbabilityMeasure μ := by
    suffices h0 : μ.real univ = 1 from ⟨(ENNReal.toReal_eq_one_iff _).1 h0⟩
    simpa [Real.zero_rpow hα0.ne'] using congrFun hφ 0
  -- The stability relation has index `α` and zero shift.
  have hstable : IsStableLawWithIndex α μ := by
    refine isStableLawWithIndex_iff_charFun.2 ⟨hprob, fun h ↦ ?_, fun n _ ↦ ⟨0, fun t ↦ ?_⟩⟩
    · have h1 := h.norm_charFun_eq_one 1
      simp [hφ, Complex.norm_exp] at h1
    · have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hscale : |(n : ℝ) ^ α⁻¹ * t| ^ α = n * |t| ^ α := by
        simp [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn' _),
          Real.mul_rpow (Real.rpow_nonneg hn' _) (abs_nonneg t),
          Real.rpow_inv_rpow hn' hα0.ne']
      simp only [hφ, ← Complex.exp_natCast_mul]
      rw [hscale]
      push_cast
      simp
  obtain ⟨γ, -, h⟩ := hstable.isStableLaw.isInfinitelyDivisible.exists_norm_charFun_ge
  -- For large `t`, `t ^ α = t ^ (α - 2) t² > γ t² + log 2`.
  obtain ⟨t, ht, ht1⟩ := (((tendsto_rpow_atTop (sub_pos.2 hα)).eventually_gt_atTop
    (γ + Real.log 2)).and (eventually_ge_atTop 1)).exists
  have ht0 : 0 < t := by linarith
  have hpow : t ^ α = t ^ (α - 2) * t ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht0]
    norm_num
  have hlt : γ * t ^ 2 + Real.log 2 < t ^ α := by
    rw [hpow]
    nlinarith [Real.log_pos one_lt_two, one_le_pow₀ (n := 2) ht1]
  have hle := h t
  rw [hφ, Complex.norm_exp, neg_re, ofReal_re, abs_of_pos ht0] at hle
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp, Real.log_exp] at hlog
  linarith

end TauCeti
