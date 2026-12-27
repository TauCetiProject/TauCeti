/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Probability.StochasticApproximation.Gain.Basic
public import TauCeti.Probability.StochasticApproximation.StepSize
import TauCeti.Analysis.Matrix.SchurStable
import TauCeti.Analysis.Normed.Algebra.GelfandRadius

/-!
# The gain lemma of averaged stochastic approximation

Let `A` be a positively stable real matrix and `γ` an admissible step schedule: a small enough
constant, or slowly decaying steps such as `(t + 1) ^ (-α)` with `0 < α < 1`. The gain lemma of
Polyak and Juditsky (`Matrix.IsAdmissibleStepSize.gainMatrix_bounded_and_cesaro_tendsto`) says that
the gain matrices `Bᵗᵢ` and the initial gains `Bₜ` are uniformly bounded, and that
`t⁻¹ ∑ i < t, ‖Bᵗᵢ - A⁻¹‖ → 0`. So on average every noise term enters the sum of the errors
through `A⁻¹`, whatever the admissible schedule. This is why the averaged iterates have asymptotic
covariance `A⁻¹ S A⁻ᵀ` when the noise is independent and identically distributed with covariance
`S`.

## The argument

Both regimes are treated together. All that is used of the steps is that they are positive, that
their reciprocals satisfy `1 / γ (t + 1) - 1 / γ t → 0` and `1 / γ t = o(t)`, and that eventually
`γ t ≤ η` for some `η` such that `1 - η • A` is Schur stable.

* The powers of `1 - η • A` decay geometrically, and for `0 ≤ g ≤ η` the step matrix `1 - g • A` is
  a convex combination of `1` and `1 - η • A`. By induction on their length, late step products are
  bounded by a constant times `∏ k, (1 - c γ k)`, for some `c > 0`.
* If the increments of `1 / γ` are at most `δ`, then `|γ i - γ j| ≤ δ (j - i) γ i γ j`, and the
  weights `c γ j ∏ k < j, (1 - c γ k)` telescope. This makes the weighted sum in
  `Matrix.gainMatrix_sub_inv` at most a constant times `δ`.
* The scalar products up to time `t` sum to at most `2 / (c γ t) = o(t)` over their starting times.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855, Lemma 1.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B, display (47).
-/

public section

open Filter Finset Topology
open scoped Matrix.Norms.L2Operator

namespace Matrix

/-! ### Scalar estimates -/

section Scalar

variable {g : ℕ → ℝ} {a c δ : ℝ}

/-- Summation by parts for the telescoping weights `c g m ∏ k < m, (1 - c g k)`. -/
private theorem sum_succ_mul_prod_le (hc : ∀ k, 0 ≤ 1 - c * g k) (M : ℕ) :
    ∑ m ∈ range M, (m + 1) * (c * g m * ∏ k ∈ range m, (1 - c * g k)) ≤
      ∑ m ∈ range M, ∏ k ∈ range m, (1 - c * g k) := by
  suffices h : ∑ m ∈ range M, (m + 1) * (c * g m * ∏ k ∈ range m, (1 - c * g k)) =
      ∑ m ∈ range M, ∏ k ∈ range m, (1 - c * g k) - M * ∏ k ∈ range M, (1 - c * g k) by
    rw [h]
    exact sub_le_self _ (mul_nonneg M.cast_nonneg (prod_nonneg fun k _ ↦ hc k))
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, sum_range_succ, prod_range_succ]
    push_cast
    ring

/-- The weights `c g m ∏ k < m, (1 - c g k)` sum to at most `1`. -/
private theorem sum_mul_prod_le_one (hc : ∀ k, 0 ≤ 1 - c * g k) (M : ℕ) :
    ∑ m ∈ range M, c * g m * ∏ k ∈ range m, (1 - c * g k) ≤ 1 := by
  have h := prod_one_sub_ordered (range M) fun k ↦ c * g k
  have hfilter : ∀ m ∈ range M, {k ∈ range M | k < m} = range m := fun m hm ↦ by
    ext k
    grind
  rw [sum_congr rfl fun m hm ↦ by rw [hfilter m hm]] at h
  linarith [prod_nonneg fun k (_ : k ∈ range M) ↦ hc k]

/-- If the reciprocals of the steps `a, g 0, g 1, …` move by at most `δ` at a time, then the
steps satisfy `|a - g m| ≤ δ (m + 1) a g m`. -/
private theorem abs_sub_le_of_abs_inv_sub_inv_le (ha : 0 < a) (hg : ∀ k, 0 < g k)
    (h0 : |(g 0)⁻¹ - a⁻¹| ≤ δ) (hδ : ∀ k, |(g (k + 1))⁻¹ - (g k)⁻¹| ≤ δ) (m : ℕ) :
    |a - g m| ≤ δ * (m + 1) * a * g m := by
  have hinv : |(g m)⁻¹ - a⁻¹| ≤ δ * (m + 1) := by
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      have := abs_sub_le (g (m + 1))⁻¹ (g m)⁻¹ a⁻¹
      push_cast
      linarith [hδ m]
  have heq : a - g m = ((g m)⁻¹ - a⁻¹) * (a * g m) := by
    have := (hg m).ne'
    field_simp
  have hpos : 0 < a * g m := mul_pos ha (hg m)
  rw [heq, abs_mul, abs_of_pos hpos, mul_assoc]
  exact mul_le_mul_of_nonneg_right hinv hpos.le

/-- The two sums controlling a gain matrix. If the reciprocals of the steps `a, g 0, g 1, …` move
by at most `δ ≤ c / 2` at a time, then the products `∏ k < m, (1 - c g k)`, multiplied by `a`, sum
to at most `2 / c`, and weighted by `|a - g m|` they sum to at most `2 δ / c ^ 2`. -/
private theorem mul_sum_prod_le_and_sum_abs_sub_mul_prod_le (hc0 : 0 < c) (ha : 0 < a)
    (hg : ∀ k, 0 < g k) (hc : ∀ k, 0 ≤ 1 - c * g k) (h0 : |(g 0)⁻¹ - a⁻¹| ≤ δ)
    (hδ : ∀ k, |(g (k + 1))⁻¹ - (g k)⁻¹| ≤ δ) (hδc : 2 * δ ≤ c) (M : ℕ) :
    a * ∑ m ∈ range M, ∏ k ∈ range m, (1 - c * g k) ≤ 2 / c ∧
      ∑ m ∈ range M, |a - g m| * ∏ k ∈ range m, (1 - c * g k) ≤ 2 * δ / c ^ 2 := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h0
  set S := ∑ m ∈ range M, ∏ k ∈ range m, (1 - c * g k) with hS
  have hp (m : ℕ) : 0 ≤ ∏ k ∈ range m, (1 - c * g k) := prod_nonneg fun k _ ↦ hc k
  have hD : c * ∑ m ∈ range M, |a - g m| * ∏ k ∈ range m, (1 - c * g k) ≤ δ * (a * S) := by
    calc c * ∑ m ∈ range M, |a - g m| * ∏ k ∈ range m, (1 - c * g k)
        ≤ c * ∑ m ∈ range M, δ * (m + 1) * a * g m * ∏ k ∈ range m, (1 - c * g k) := by
          gcongr with m
          · exact hp m
          · exact abs_sub_le_of_abs_inv_sub_inv_le ha hg h0 hδ m
      _ = δ * a * ∑ m ∈ range M, (m + 1) * (c * g m * ∏ k ∈ range m, (1 - c * g k)) := by
          simp only [mul_sum]
          exact sum_congr rfl fun m _ ↦ by ring
      _ ≤ δ * a * S := by
          gcongr
          exact sum_succ_mul_prod_le hc M
      _ = δ * (a * S) := by ring
  have hT : c * (a * S) ≤ 1 + δ * (a * S) := by
    calc c * (a * S)
        ≤ c * ∑ m ∈ range M, (g m + |a - g m|) * ∏ k ∈ range m, (1 - c * g k) := by
          rw [hS, mul_sum _ _ a]
          gcongr with m
          · exact hp m
          · linarith [le_abs_self (a - g m)]
      _ = ∑ m ∈ range M, c * g m * ∏ k ∈ range m, (1 - c * g k) +
            c * ∑ m ∈ range M, |a - g m| * ∏ k ∈ range m, (1 - c * g k) := by
          simp only [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun m _ ↦ by ring
      _ ≤ 1 + δ * (a * S) := add_le_add (sum_mul_prod_le_one hc M) hD
  have haS : 0 ≤ a * S := mul_nonneg ha.le (sum_nonneg fun m _ ↦ hp m)
  have h2 : a * S ≤ 2 / c := by
    rw [le_div_iff₀ hc0]
    nlinarith
  refine ⟨h2, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hc0] at h2
  nlinarith [mul_le_mul_of_nonneg_left hD hc0.le, mul_le_mul_of_nonneg_left h2 hδ0]

/-- The products `∏ (1 - c g k)` over `i < k ≤ t`, summed over their starting times `i < t`, are at
most `2 / (c g t)` when the reciprocals of the steps move by at most `δ ≤ c / 2` at a time. -/
private theorem sum_prod_le_two_div (hc0 : 0 < c) (hg : ∀ k, 0 < g k)
    (hc : ∀ k, 0 ≤ 1 - c * g k) (hδ : ∀ k, |(g (k + 1))⁻¹ - (g k)⁻¹| ≤ δ) (hδc : 2 * δ ≤ c)
    (t : ℕ) :
    ∑ i ∈ range t, ∏ k ∈ range (t - i), (1 - c * g (i + 1 + k)) ≤ 2 / c * (g t)⁻¹ := by
  induction t with
  | zero =>
    have := hg 0
    simp only [range_zero, sum_empty]
    positivity
  | succ t ih =>
    have hrec : ∑ i ∈ range (t + 1), ∏ k ∈ range (t + 1 - i), (1 - c * g (i + 1 + k)) =
        (∑ i ∈ range t, ∏ k ∈ range (t - i), (1 - c * g (i + 1 + k)) + 1) *
          (1 - c * g (t + 1)) := by
      rw [sum_range_succ, add_mul, sum_mul]
      congr 1
      · refine sum_congr rfl fun i hi ↦ ?_
        have hi' := mem_range.mp hi
        rw [Nat.sub_add_comm hi'.le, prod_range_succ]
        congr 4
        omega
      · simp
    have hstep : (g t)⁻¹ ≤ (g (t + 1))⁻¹ + δ := by linarith [(abs_le.mp (hδ t)).1]
    have hg1 := (hg (t + 1)).ne'
    calc _ ≤ (2 / c * ((g (t + 1))⁻¹ + δ) + 1) * (1 - c * g (t + 1)) := by
          rw [hrec]
          refine mul_le_mul_of_nonneg_right ?_ (hc _)
          grw [ih, hstep]
      _ ≤ (2 / c * (g (t + 1))⁻¹ + 2) * (1 - c * g (t + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (hc _)
          have : 2 / c * δ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hc0]; exact hδc
          linarith
      _ = 2 / c * (g (t + 1))⁻¹ - 2 * c * g (t + 1) := by
          field_simp
          ring
      _ ≤ 2 / c * (g (t + 1))⁻¹ := by
          have := hg (t + 1)
          exact sub_le_self _ (by positivity)

end Scalar

/-! ### Decay of the step products -/

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {γ : ℕ → ℝ} {η : ℝ}

/-- If the powers of `1 - η • A` are bounded by `K r ^ j` and the steps `γ k` lie in `[0, η]` from
time `i` on, then the step products are bounded by `K ∏ k, (1 - (1 - r) / η * γ k)`. The extra
power on the left makes the induction work. -/
private theorem norm_pow_mul_stepProduct_le {K r : ℝ} {i : ℕ} (hη : 0 < η)
    (hK : ∀ j, ‖(1 - η • A) ^ j‖ ≤ K * r ^ j) (hγ : ∀ k, i ≤ k → 0 ≤ γ k ∧ γ k ≤ η) (m j : ℕ) :
    ‖(1 - η • A) ^ j * A.stepProduct γ i m‖ ≤
      K * r ^ j * ∏ k ∈ range m, (1 - (1 - r) / η * γ (i + k)) := by
  induction m generalizing j with
  | zero => simpa using hK j
  | succ m ih =>
    obtain ⟨h0, h1⟩ := hγ (i + m) (by omega)
    set s := γ (i + m) / η with hs
    have hs0 : 0 ≤ s := by positivity
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr ((div_le_one hη).mpr h1)
    have hγs : γ (i + m) = s * η := by rw [hs, div_mul_cancel₀ _ hη.ne']
    -- the step matrix is a convex combination of `1` and `1 - η • A`
    have hconv : 1 - γ (i + m) • A = (1 - s) • 1 + s • (1 - η • A) := by
      rw [hγs]
      module
    have hsplit : (1 - η • A) ^ j * A.stepProduct γ i (m + 1) =
        (1 - s) • ((1 - η • A) ^ j * A.stepProduct γ i m) +
          s • ((1 - η • A) ^ (j + 1) * A.stepProduct γ i m) := by
      rw [stepProduct_succ, hconv]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, pow_succ, mul_assoc]
    calc _ ≤ (1 - s) * ‖(1 - η • A) ^ j * A.stepProduct γ i m‖ +
          s * ‖(1 - η • A) ^ (j + 1) * A.stepProduct γ i m‖ := by
          rw [hsplit]
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg hs1]
      _ ≤ (1 - s) * (K * r ^ j * ∏ k ∈ range m, (1 - (1 - r) / η * γ (i + k))) +
          s * (K * r ^ (j + 1) * ∏ k ∈ range m, (1 - (1 - r) / η * γ (i + k))) := by
          gcongr
          · exact ih j
          · exact ih (j + 1)
      _ = _ := by
          rw [prod_range_succ, hγs]
          field_simp
          ring

/-- If `1 - η • A` is Schur stable and the steps eventually lie in `(0, η]`, then late step
products decay at least as fast as `∏ k, (1 - c γ k)` for some `c > 0`. -/
private theorem exists_norm_stepProduct_le (hη : 0 < η) (hA : (1 - η • A).IsSchurStable)
    (hpos : ∀ t, 0 < γ t) (hγη : ∀ᶠ t in atTop, γ t ≤ η) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∃ N, (∀ k, N ≤ k → 0 ≤ 1 - c * γ k) ∧
      ∀ i, N ≤ i → ∀ m, ‖A.stepProduct γ i m‖ ≤ K * ∏ k ∈ range m, (1 - c * γ (i + k)) := by
  have hrad := TauCeti.isTopologicallyNilpotent_iff_gelfandRadius_lt_one.mp
    hA.isTopologicallyNilpotent
  obtain ⟨r, hr, hr1⟩ := exists_between hrad
  obtain ⟨K, hK0, hK⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (1 - η • A) hr
  have hr0 : 0 ≤ r := (gelfandRadius_nonneg _).trans hr.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hγη
  refine ⟨K, (1 - r) / η, hK0, div_pos (sub_pos.mpr hr1) hη, N, fun k hk ↦ ?_, fun i hi m ↦ ?_⟩
  · rw [div_mul_eq_mul_div, sub_nonneg, div_le_one hη]
    nlinarith [hN k hk, (hpos k).le]
  · simpa using norm_pow_mul_stepProduct_le hη hK
      (fun k hk ↦ ⟨(hpos k).le, hN k (hi.trans hk)⟩) m 0

/-- If the sums of step products started late are bounded, then so are those started at any
time: an earlier start multiplies by finitely many step matrices and adds finitely many terms. -/
private theorem exists_norm_sum_stepProduct_le {N : ℕ}
    (hN : ∃ C, ∀ M, ‖∑ m ∈ range M, A.stepProduct γ N m‖ ≤ C) {i : ℕ} (hi : i ≤ N) :
    ∃ C, ∀ M, ‖∑ m ∈ range M, A.stepProduct γ i m‖ ≤ C := by
  induction hi using Nat.decreasingInduction with
  | self => exact hN
  | of_succ i _ ih =>
    obtain ⟨C, hC⟩ := ih
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    refine ⟨C * ‖1 - γ i • A‖ + ‖(1 : Matrix n n ℝ)‖, fun M ↦ ?_⟩
    cases M with
    | zero =>
      simp only [range_zero, sum_empty, norm_zero]
      positivity
    | succ M =>
      rw [sum_range_succ', stepProduct_zero]
      simp only [stepProduct_succ', ← sum_mul]
      grw [norm_add_le, norm_mul_le, hC M]

/-! ### The gain lemma -/

/-- Late gain matrices are bounded, and their error is an endpoint term plus a small constant. -/
private theorem norm_gainMatrix_le_and_norm_gainMatrix_sub_inv_le (hA : IsUnit A)
    {K c δ : ℝ} {N : ℕ} (hK : 0 < K) (hc0 : 0 < c) (hpos : ∀ t, 0 < γ t)
    (hc : ∀ k, N ≤ k → 0 ≤ 1 - c * γ k)
    (hΦ : ∀ i, N ≤ i → ∀ m, ‖A.stepProduct γ i m‖ ≤ K * ∏ k ∈ range m, (1 - c * γ (i + k)))
    (hδ : ∀ k, N ≤ k → |(γ (k + 1))⁻¹ - (γ k)⁻¹| ≤ δ) (hδc : 2 * δ ≤ c)
    {i : ℕ} (hi : N ≤ i) (t : ℕ) :
    ‖A.gainMatrix γ t i‖ ≤ K * (2 / c) ∧
      ‖A.gainMatrix γ t i - A⁻¹‖ ≤
        ‖A⁻¹‖ * K * ∏ k ∈ range (t - i), (1 - c * γ (i + 1 + k)) + K * (2 * δ / c ^ 2) := by
  obtain ⟨h1, h2⟩ := mul_sum_prod_le_and_sum_abs_sub_mul_prod_le (g := fun k ↦ γ (i + 1 + k))
    hc0 (hpos i) (fun k ↦ hpos _) (fun k ↦ hc _ (by omega)) (hδ i hi)
    (fun k ↦ hδ (i + 1 + k) (by omega)) hδc (t - i)
  have hΦ' := hΦ (i + 1) (by omega)
  constructor
  · rw [gainMatrix_def, norm_smul, Real.norm_of_nonneg (hpos i).le]
    calc γ i * ‖∑ m ∈ range (t - i), A.stepProduct γ (i + 1) m‖
        ≤ γ i * ∑ m ∈ range (t - i), K * ∏ k ∈ range m, (1 - c * γ (i + 1 + k)) :=
          mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun m _ ↦ hΦ' m) (hpos i).le
      _ = K * (γ i * ∑ m ∈ range (t - i), ∏ k ∈ range m, (1 - c * γ (i + 1 + k))) := by
          rw [← mul_sum, mul_left_comm]
      _ ≤ K * (2 / c) := by grw [h1]
  · rw [gainMatrix_sub_inv hA]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg, mul_assoc]
      grw [norm_mul_le, hΦ' (t - i)]
    · calc ‖∑ m ∈ range (t - i), (γ i - γ (i + 1 + m)) • A.stepProduct γ (i + 1) m‖
          ≤ ∑ m ∈ range (t - i),
              K * (|γ i - γ (i + 1 + m)| * ∏ k ∈ range m, (1 - c * γ (i + 1 + k))) := by
            refine norm_sum_le_of_le _ fun m _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
            grw [hΦ' m]
        _ ≤ K * (2 * δ / c ^ 2) := by
            rw [← mul_sum]
            grw [h2]

/-- The gain matrices are bounded uniformly in both times. -/
private theorem exists_norm_gainMatrix_le (hη : 0 < η) (hS : (1 - η • A).IsSchurStable)
    (hA : IsUnit A) (hpos : ∀ t, 0 < γ t) (hγη : ∀ᶠ t in atTop, γ t ≤ η)
    (hinv : Tendsto (fun t ↦ (γ (t + 1))⁻¹ - (γ t)⁻¹) atTop (𝓝 0)) :
    ∃ C, ∀ t i, ‖A.gainMatrix γ t i‖ ≤ C := by
  obtain ⟨K, c, hK, hc0, N₀, hc, hΦ⟩ := exists_norm_stepProduct_le hη hS hpos hγη
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_zero_iff_abs_tendsto_zero _).mp hinv |>.eventually_le_const (half_pos hc0))
  set N := max N₀ N₁
  have hlate {i : ℕ} (hi : N ≤ i) (t : ℕ) : ‖A.gainMatrix γ t i‖ ≤ K * (2 / c) :=
    (norm_gainMatrix_le_and_norm_gainMatrix_sub_inv_le hA hK hc0 hpos
      (fun k hk ↦ hc k (le_of_max_le_left hk)) (fun i hi ↦ hΦ i (le_of_max_le_left hi))
      (fun k hk ↦ hN₁ k (le_of_max_le_right hk)) (by linarith) hi t).1
  -- a gain is `γ i` times a sum of step products, so late sums of step products are bounded
  have hsum : ∃ C, ∀ M, ‖∑ m ∈ range M, A.stepProduct γ (N + 1) m‖ ≤ C := by
    refine ⟨(γ N)⁻¹ * (K * (2 / c)), fun M ↦ ?_⟩
    have h := hlate le_rfl (N + M)
    rw [gainMatrix_def, Nat.add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hpos N).le] at h
    rwa [← div_eq_inv_mul, le_div_iff₀' (hpos N)]
  have hearly (i : ℕ) : ∃ C, i ≤ N → ∀ t, ‖A.gainMatrix γ t i‖ ≤ C := by
    by_cases hi : i ≤ N
    · obtain ⟨C, hC⟩ := exists_norm_sum_stepProduct_le hsum (Nat.succ_le_succ hi)
      refine ⟨γ i * C, fun _ t ↦ ?_⟩
      rw [gainMatrix_def, norm_smul, Real.norm_of_nonneg (hpos i).le]
      exact mul_le_mul_of_nonneg_left (hC _) (hpos i).le
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose C hC using hearly
  obtain ⟨D, hD⟩ := ((range (N + 1)).image C).bddAbove
  refine ⟨max D (K * (2 / c)), fun t i ↦ ?_⟩
  rcases le_total i N with hi | hi
  · exact (hC i hi t).trans (le_max_of_le_left
      (hD (mem_coe.mpr (mem_image_of_mem C (mem_range.mpr (by omega))))))
  · exact (hlate hi t).trans (le_max_right _ _)

/-- The late gain errors up to time `N + s` sum to at most a multiple of `1 / γ (N + s)` plus a
small multiple of `s`. -/
private theorem sum_norm_gainMatrix_sub_inv_le (hA : IsUnit A)
    {K c δ : ℝ} {N : ℕ} (hK : 0 < K) (hc0 : 0 < c) (hpos : ∀ t, 0 < γ t)
    (hc : ∀ k, N ≤ k → 0 ≤ 1 - c * γ k)
    (hΦ : ∀ i, N ≤ i → ∀ m, ‖A.stepProduct γ i m‖ ≤ K * ∏ k ∈ range m, (1 - c * γ (i + k)))
    (hδ : ∀ k, N ≤ k → |(γ (k + 1))⁻¹ - (γ k)⁻¹| ≤ δ) (hδc : 2 * δ ≤ c) (s : ℕ) :
    ∑ i ∈ range s, ‖A.gainMatrix γ (N + s) (N + i) - A⁻¹‖ ≤
      ‖A⁻¹‖ * K * (2 / c * (γ (N + s))⁻¹) + s * (K * (2 * δ / c ^ 2)) := by
  have hprod := sum_prod_le_two_div (g := fun k ↦ γ (N + k)) hc0 (fun k ↦ hpos _)
    (fun k ↦ hc _ (by omega)) (fun k ↦ hδ (N + k) (by omega)) hδc s
  calc _ ≤ ∑ i ∈ range s, (‖A⁻¹‖ * K * ∏ k ∈ range (s - i), (1 - c * γ (N + (i + 1 + k))) +
        K * (2 * δ / c ^ 2)) := by
        refine sum_le_sum fun i _ ↦ ?_
        have h := (norm_gainMatrix_le_and_norm_gainMatrix_sub_inv_le hA hK hc0 hpos hc hΦ hδ hδc
          (Nat.le_add_right N i) (N + s)).2
        simpa only [Nat.add_sub_add_left, Nat.add_assoc] using h
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
        gcongr

/-- The gain errors tend to `0` in Cesàro mean. -/
private theorem tendsto_inv_mul_sum_norm_gainMatrix_sub_inv (hη : 0 < η)
    (hS : (1 - η • A).IsSchurStable) (hA : IsUnit A) (hpos : ∀ t, 0 < γ t)
    (hγη : ∀ᶠ t in atTop, γ t ≤ η)
    (hinv : Tendsto (fun t ↦ (γ (t + 1))⁻¹ - (γ t)⁻¹) atTop (𝓝 0))
    (hinv' : (fun t ↦ (γ t)⁻¹) =o[atTop] (fun t : ℕ ↦ (t : ℝ))) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ i ∈ range t, ‖A.gainMatrix γ t i - A⁻¹‖) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_norm_gainMatrix_le hη hS hA hpos hγη hinv
  obtain ⟨K, c, hK, hc0, N₀, hc, hΦ⟩ := exists_norm_stepProduct_le hη hS hpos hγη
  set D := B + ‖A⁻¹‖
  refine tendsto_order.mpr ⟨fun b hb ↦ .of_forall fun t ↦ hb.trans_le (by positivity),
    fun ε hε ↦ ?_⟩
  -- choose `δ` so small that the constant part of the late gain errors is at most `ε / 2`
  obtain ⟨δ, hδ0, hδc, hδε⟩ : ∃ δ > 0, 2 * δ ≤ c ∧ K * (2 * δ / c ^ 2) ≤ ε / 2 := by
    refine ⟨min (c / 2) (ε * c ^ 2 / (4 * K)), by positivity, ?_, ?_⟩
    · linarith [min_le_left (c / 2) (ε * c ^ 2 / (4 * K))]
    · grw [min_le_right]
      field_simp
      norm_num
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_zero_iff_abs_tendsto_zero _).mp hinv |>.eventually_le_const hδ0)
  set N := max N₀ N₁
  -- the early gain errors and the endpoint terms contribute `o(t)`
  have hsmall : Tendsto (fun t : ℕ ↦ (N * D) * (t : ℝ)⁻¹ + ‖A⁻¹‖ * K * (2 / c) * ((γ t)⁻¹ / t))
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.const_mul (N * D)).add
      (hinv'.tendsto_div_nhds_zero.const_mul (‖A⁻¹‖ * K * (2 / c)))
  filter_upwards [hsmall.eventually_lt_const (half_pos hε), eventually_ge_atTop (N + 1)]
    with t ht hNt
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le hNt)
  have ht0 : (0 : ℝ) < (N + s : ℕ) := by exact_mod_cast (Nat.succ_pos N).trans_le hNt
  have hearly : ∑ i ∈ range N, ‖A.gainMatrix γ (N + s) i - A⁻¹‖ ≤ N * D := by
    refine (sum_le_card_nsmul _ _ D fun i _ ↦ ?_).trans_eq (by simp)
    exact (norm_sub_le _ _).trans (add_le_add_left (hB _ _) _)
  have hlate := sum_norm_gainMatrix_sub_inv_le hA hK hc0 hpos
    (fun k hk ↦ hc k (le_of_max_le_left hk)) (fun i hi ↦ hΦ i (le_of_max_le_left hi))
    (fun k hk ↦ hN₁ k (le_of_max_le_right hk)) hδc s
  have hs : (s : ℝ) * (K * (2 * δ / c ^ 2)) ≤ (N + s : ℕ) * (ε / 2) := by
    gcongr
    omega
  calc _ ≤ ((N + s : ℕ) : ℝ)⁻¹ * (N * D + (‖A⁻¹‖ * K * (2 / c * (γ (N + s))⁻¹) +
        (N + s : ℕ) * (ε / 2))) := by
        rw [sum_range_add]
        gcongr
        exact hlate.trans (by gcongr)
    _ = (N * D) * ((N + s : ℕ) : ℝ)⁻¹ +
          ‖A⁻¹‖ * K * (2 / c) * ((γ (N + s))⁻¹ / (N + s : ℕ)) + ε / 2 := by
        field_simp
        ring
    _ < ε := by linarith

/-- What the gain lemma uses of an admissible schedule: the reciprocals of the steps have
increments tending to `0` and grow sublinearly, and eventually the steps are at most some `η` for
which `1 - η • A` is Schur stable. -/
private theorem IsAdmissibleStepSize.exists_isSchurStable_and_tendsto (hA : A.IsPositivelyStable)
    (hγ : A.IsAdmissibleStepSize γ) :
    (∃ η : ℝ, 0 < η ∧ (1 - η • A).IsSchurStable ∧ ∀ᶠ t in atTop, γ t ≤ η) ∧
      Tendsto (fun t ↦ (γ (t + 1))⁻¹ - (γ t)⁻¹) atTop (𝓝 0) ∧
      (fun t ↦ (γ t)⁻¹) =o[atTop] (fun t : ℕ ↦ (t : ℝ)) := by
  rcases isAdmissibleStepSize_iff.mp hγ with ⟨η, hη, hγη, hspec⟩ | hγ
  · refine ⟨⟨η, hη, isSchurStable_one_sub_smul_iff.mpr hspec, .of_forall fun t ↦ (hγη t).le⟩,
      by simp [hγη], ?_⟩
    simp only [hγη]
    exact Asymptotics.isLittleO_const_left.mpr
      (.inr (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop))
  · obtain ⟨η, hη, hη0⟩ :=
      (hA.eventually_norm_one_sub_mul_lt_one.and self_mem_nhdsWithin).exists
    exact ⟨⟨η, hη0, isSchurStable_one_sub_smul_iff.mpr hη,
      hγ.tendsto_zero.eventually_le_const hη0⟩, hγ.tendsto_inv_succ_sub_inv, hγ.isLittleO_inv⟩

/-- **The gain lemma** of Polyak and Juditsky. For a positively stable matrix `A` and an admissible
step schedule, the gain matrices `Bᵗᵢ` and the initial gains `Bₜ` are uniformly bounded, and the
gain errors `‖Bᵗᵢ - A⁻¹‖` tend to `0` in Cesàro mean over `i < t`. -/
theorem IsAdmissibleStepSize.gainMatrix_bounded_and_cesaro_tendsto (hA : A.IsPositivelyStable)
    (hγ : A.IsAdmissibleStepSize γ) :
    (∃ C, ∀ t i, ‖A.gainMatrix γ t i‖ ≤ C) ∧ (∃ C, ∀ t, ‖A.initialGain γ t‖ ≤ C) ∧
      Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ i ∈ range t, ‖A.gainMatrix γ t i - A⁻¹‖)
        atTop (𝓝 0) := by
  obtain ⟨⟨η, hη, hS, hγη⟩, hinv, hinv'⟩ := hγ.exists_isSchurStable_and_tendsto hA
  obtain ⟨C, hC⟩ := exists_norm_gainMatrix_le hη hS hA.isUnit hγ.pos hγη hinv
  refine ⟨⟨C, hC⟩, ⟨(γ 0)⁻¹ * (C * ‖1 - γ 0 • A‖), fun t ↦ ?_⟩,
    tendsto_inv_mul_sum_norm_gainMatrix_sub_inv hη hS hA.isUnit hγ.pos hγη hinv hinv'⟩
  have h0 := hγ.pos 0
  rw [← div_eq_inv_mul, le_div_iff₀' h0]
  calc γ 0 * ‖A.initialGain γ t‖ = ‖A.gainMatrix γ t 0 * (1 - γ 0 • A)‖ := by
        rw [← smul_initialGain, norm_smul, Real.norm_of_nonneg h0.le]
    _ ≤ C * ‖1 - γ 0 • A‖ := by grw [norm_mul_le, hC t 0]

end Matrix
