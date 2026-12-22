/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.ODE.LinearMultistep.ZeroStability
import Mathlib.Analysis.Normed.Group.Uniform
import TauCeti.Algebra.BigOperators.Finset.SlidingWindow
import TauCeti.Analysis.ODE.Gronwall.Discrete
import TauCeti.Analysis.ODE.LinearMultistep.Generated

/-!
# Discrete stability of linear multistep methods

For a zero-stable linear `k`-step method `m` with `α_k ≠ 0` and a field that is Lipschitz in the
state, two sequences whose residuals differ by at most `Λ` stay close: their distance is bounded
by their starting distance and by `Λ`, with a factor that grows exponentially in `n h`. This
discrete stability estimate is what turns a bound on the defect of the exact solution into a
bound on the error of the numerical solution, in the convergence theorems for these methods.

The estimate rests on a bound for the inhomogeneous recurrence `∑ j, α_j e (i + j) = b i`
(`LinearMultistepMethod.IsZeroStableWith.norm_le_add_sum_norm_sum_smul`): if `K` is a
zero-stability constant, then
`‖e n‖ ≤ K ∑ s < k, ‖e s‖ + (K / |α_k|) ∑ i ≤ n - k, ‖b i‖`.
It comes from the discrete variation of constants formula, which writes `e` as the solution of the
homogeneous recurrence with the starting values of `e` plus a superposition of shifted copies of
the fundamental solution with starting values `0, …, 0, 1 / α_k`, weighted by the `b i`.
Both are bounded by the zero-stability constant. A sequence satisfying a recurrence up to an index
`N` is determined there by its starting values
(`LinearMultistepMethod.eq_of_sum_smul_eq`).

## Main statements

* `LinearMultistepMethod.IsZeroStableWith.norm_le_add_sum_norm_sum_smul`: the bound for the
  inhomogeneous recurrence above.
* `LinearMultistepMethod.norm_sub_le_of_isZeroStable`: the discrete stability estimate
  `‖Y n - Z n‖ ≤ (2 K ∑ s < k, ‖Y s - Z s‖ + 2 K n Λ / |α_k|) exp (2 K L B n h / |α_k|)`,
  with `B = ∑ j, |β_j|`, under the step size condition `2 h L |β_k| K ≤ |α_k|`.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 3.3, Lemma 2. There the space is `ℝ` and the constant is defined through
  `1 / ρ̂`; here it is the zero-stability constant, in a real normed space.
-/

public section

open Finset NNReal

namespace TauCeti.LinearMultistepMethod

variable {k : ℕ} {m : LinearMultistepMethod k}

/-- The fundamental solution of the recurrence, shifted so that it vanishes at `0`: the sequence
`g` with `g n = 0` for `n < k` whose shifted copies `n ↦ g (n - i)` have the combinations
`∑ j, α_j g (n + j - i) = [n = i]`. A zero-stability constant `K` bounds it by `K / |α_k|`. -/
private theorem exists_fundamental (hk : 0 < k) (hα : m.α (Fin.last k) ≠ 0) {K : ℝ}
    (hK : m.IsZeroStableWith K) :
    ∃ g : ℕ → ℝ, (∀ n < k, g n = 0) ∧
      (∀ i n, ∑ j : Fin (k + 1), m.α j * g (n + j - i) = if n = i then 1 else 0) ∧
      ∀ n, |g n| ≤ K / |m.α (Fin.last k)| := by
  classical
  -- `φ` is the solution of the homogeneous recurrence with starting values `0, …, 0, 1 / α_k`.
  let s₀ : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
  obtain ⟨φ, hφ, hinit⟩ :=
    m.exists_sum_mul_eq_zero_of_ne_zero hα (Pi.single s₀ (m.α (Fin.last k))⁻¹)
  have hφ0 (s : ℕ) (hs : s + 1 < k) : φ s = 0 := by
    have hs' := hinit ⟨s, by omega⟩
    rwa [Fin.val_mk, Pi.single_eq_of_ne (by simp only [ne_eq, Fin.ext_iff, s₀]; omega)] at hs'
  have hφk : φ (k - 1) = (m.α (Fin.last k))⁻¹ := by
    simpa only [s₀, Fin.val_mk, Pi.single_eq_same] using hinit s₀
  -- `g` is `φ` delayed by one step.
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else φ (n - 1)
  have hg0 (n : ℕ) (hn : n < k) : g n = 0 := by
    simp only [g]
    split_ifs with h
    · rfl
    · exact hφ0 _ (by omega)
  have hgrec (n : ℕ) :
      ∑ j : Fin (k + 1), m.α j * g (n + j) = if n = 0 then 1 else 0 := by
    rcases n with _ | n
    · rw [Fin.sum_univ_castSucc, sum_eq_zero fun j _ ↦ by
        rw [Fin.val_castSucc, hg0 _ (by omega), mul_zero]]
      simp only [Fin.val_last, zero_add, g, ite_eq_right hk.ne', hφk, ite_true]
      rw [mul_inv_cancel₀ hα]
    · rw [ite_eq_right n.succ_ne_zero, ← hφ n]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [g, ite_eq_right (show n + 1 + (j : ℕ) ≠ 0 by omega)]
      congr 2
      omega
  refine ⟨g, hg0, fun i n ↦ ?_, fun n ↦ ?_⟩
  · rcases le_or_gt i n with hin | hin
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hin
      simp only [show ∀ j : ℕ, i + d + j - i = d + j by omega, hgrec, add_eq_left]
    -- a copy shifted past `n` vanishes on the whole window
    rw [ite_eq_right hin.ne, sum_eq_zero fun j _ ↦ by rw [hg0 _ (by omega), mul_zero]]
  · have hK0 : 0 ≤ K := zero_le_one.trans (hK.one_le hk hα)
    simp only [g]
    split_ifs with h
    · simpa using div_nonneg hK0 (abs_nonneg _)
    have hsum : ∑ s ∈ range k, |φ s| = |(m.α (Fin.last k))⁻¹| := by
      rw [← Fin.sum_univ_eq_sum_range (fun s ↦ |φ s|), sum_eq_single s₀]
      · simp [hinit]
      · intro s _ hs
        simp [hinit, hs]
      · simp
    simpa [hsum, abs_inv, div_eq_mul_inv] using (m.isZeroStableWith_iff.1 hK) φ hφ (n - 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Zero-stability bound for the inhomogeneous recurrence.** Let `0 < k`, `α_k ≠ 0` and let `K`
be a zero-stability constant of `m`. Then every sequence `e` satisfies
`‖e n‖ ≤ K ∑ s < k, ‖e s‖ + (K / |α_k|) ∑ i ≤ n - k, ‖∑ j, α_j e (i + j)‖`: the value at `n` is
bounded by the starting values and by the combinations `∑ j, α_j e (i + j)` with `i + k ≤ n`. -/
theorem IsZeroStableWith.norm_le_add_sum_norm_sum_smul {K : ℝ} (hK : m.IsZeroStableWith K)
    (hk : 0 < k) (hα : m.α (Fin.last k) ≠ 0) (e : ℕ → E) (n : ℕ) :
    ‖e n‖ ≤ K * ∑ s ∈ range k, ‖e s‖ +
      K / |m.α (Fin.last k)| * ∑ i ∈ range (n + 1 - k), ‖∑ j : Fin (k + 1), m.α j • e (i + j)‖ := by
  obtain ⟨g, hg0, hgrec, hgle⟩ := exists_fundamental hk hα hK
  obtain ⟨H, hH, hHe⟩ := exists_sum_smul_eq_zero hα e
  set b : ℕ → E := fun i ↦ ∑ j : Fin (k + 1), m.α j • e (i + j)
  -- Variation of constants: `e` is `H` plus shifted fundamental solutions weighted by `b`.
  have hrep : e n = H n + ∑ i ∈ range (n + 1 - k), g (n - i) • b i := by
    refine eq_of_sum_smul_eq (x := e)
      (y := fun n' ↦ H n' + ∑ i ∈ range (n + 1 - k), g (n' - i) • b i) (N := n) hα
      (fun s hs ↦ ?_) (fun i' hi' ↦ ?_) le_rfl
    · rw [hHe s hs, sum_eq_zero fun i _ ↦ by rw [hg0 _ (by omega), zero_smul], add_zero]
    · simp only [smul_add, sum_add_distrib, hH, zero_add, smul_sum, smul_smul]
      rw [sum_comm]
      simp only [← sum_smul, hgrec, ite_smul, one_smul, zero_smul]
      rw [sum_ite_eq, ite_eq_left (mem_range.2 (by omega))]
  have hHn : ‖H n‖ ≤ K * ∑ s ∈ range k, ‖e s‖ := by
    refine (hK.norm_le hH n).trans_eq ?_
    rw [sum_congr rfl fun s hs ↦ by rw [hHe s (mem_range.1 hs)]]
  rw [hrep]
  refine (norm_add_le _ _).trans (add_le_add hHn ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hgle _) (norm_nonneg _)

/-- For a field `f` that is `L`-Lipschitz in the state and `h ≥ 0`, the combination
`∑ j, α_j (Y (i + j) - Z (i + j))` of the differences of two sequences is bounded by the difference
of their residuals at `i` plus `h L ∑ j, |β_j| ‖Y (i + j) - Z (i + j)‖`. -/
theorem norm_sum_smul_sub_le {f : ℝ → E → E} {L : ℝ≥0} (hf : ∀ t, LipschitzWith L (f t))
    {h : ℝ} (hh : 0 ≤ h) (t₀ : ℝ) (Y Z : ℕ → E) (i : ℕ) :
    ‖∑ j : Fin (k + 1), m.α j • (Y (i + j) - Z (i + j))‖ ≤
      ‖m.residual f t₀ h Y i - m.residual f t₀ h Z i‖ +
        h * L * ∑ j : Fin (k + 1), |m.β j| * ‖Y (i + j) - Z (i + j)‖ := by
  have hsplit : ∑ j : Fin (k + 1), m.α j • (Y (i + j) - Z (i + j)) =
      (m.residual f t₀ h Y i - m.residual f t₀ h Z i) +
        h • ∑ j : Fin (k + 1), m.β j • (f (t₀ + ((i + j : ℕ) : ℝ) * h) (Y (i + j)) -
          f (t₀ + ((i + j : ℕ) : ℝ) * h) (Z (i + j))) := by
    simp only [residual_apply, smul_sub, sum_sub_distrib]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_of_nonneg hh, mul_assoc, mul_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)) hh
  rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((hf _).norm_sub_le _ _) (abs_nonneg _)

/-- The implicit discrete Grönwall inequality behind `norm_sub_le_of_isZeroStable`: under its
hypotheses, the error at `n ≤ N` is at most
`2 K ∑ s < k, ‖Y s - Z s‖ + 2 K n Λ / |α_k| + (2 K L B / |α_k|) ∑ i < n, h ‖Y i - Z i‖`. -/
private theorem norm_sub_le_add_mul_sum {f : ℝ → E → E} {L : ℝ≥0} {K t₀ h Λ : ℝ} {N : ℕ}
    {Y Z : ℕ → E} (hk : 0 < k) (hα : m.α (Fin.last k) ≠ 0) (hK : m.IsZeroStableWith K)
    (hf : ∀ t, LipschitzWith L (f t)) (hh : 0 ≤ h)
    (hsmall : 2 * h * L * |m.β (Fin.last k)| * K ≤ |m.α (Fin.last k)|) (hΛ : 0 ≤ Λ)
    (hres : ∀ n, n + k ≤ N → ‖m.residual f t₀ h Y n - m.residual f t₀ h Z n‖ ≤ Λ)
    {n : ℕ} (hn : n ≤ N) :
    ‖Y n - Z n‖ ≤ 2 * K * ∑ s ∈ range k, ‖Y s - Z s‖ + 2 * K * n * Λ / |m.α (Fin.last k)| +
      2 * K * L * (∑ j : Fin (k + 1), |m.β j|) / |m.α (Fin.last k)| *
        ∑ i ∈ range n, h * ‖Y i - Z i‖ := by
  have ha : 0 < |m.α (Fin.last k)| := abs_pos.2 hα
  have hKa : 0 ≤ K / |m.α (Fin.last k)| :=
    div_nonneg (zero_le_one.trans (hK.one_le hk hα)) ha.le
  -- Each window combination is at most `Λ` plus the Lipschitz term; summing the windows counts
  -- the error at `n` once, with the weight `|β_k|`.
  have hsum : ∑ i ∈ range (n + 1 - k), ‖∑ j : Fin (k + 1), m.α j • (Y (i + j) - Z (i + j))‖ ≤
      n * Λ + h * L * (|m.β (Fin.last k)| * ‖Y n - Z n‖ +
        (∑ j : Fin (k + 1), |m.β j|) * ∑ i ∈ range n, ‖Y i - Z i‖) := by
    calc _ ≤ ∑ i ∈ range (n + 1 - k),
            (Λ + h * L * ∑ j : Fin (k + 1), |m.β j| * ‖Y (i + j) - Z (i + j)‖) :=
          sum_le_sum fun i hi ↦ (m.norm_sum_smul_sub_le hf hh t₀ Y Z i).trans
            (add_le_add (hres i (by rw [mem_range] at hi; omega)) le_rfl)
      _ = ((n + 1 - k : ℕ) : ℝ) * Λ + h * L * ∑ i ∈ range (n + 1 - k),
            ∑ j : Fin (k + 1), |m.β j| * ‖Y (i + j) - Z (i + j)‖ := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
      _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (show n + 1 - k ≤ n by omega)) hΛ)
          (mul_le_mul_of_nonneg_left
            (sum_range_sum_mul_le (c := fun j ↦ |m.β j|) (x := fun i ↦ ‖Y i - Z i‖)
              (fun j ↦ abs_nonneg _) (fun i ↦ norm_nonneg _) n)
            (mul_nonneg hh L.coe_nonneg))
  have hx := (hK.norm_le_add_sum_norm_sum_smul hk hα (fun i ↦ Y i - Z i) n).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hKa))
  -- The error at `n` enters with a coefficient at most `1 / 2`, so it can be absorbed.
  have hP : K / |m.α (Fin.last k)| * (h * L * |m.β (Fin.last k)|) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha]
    linarith
  have hPx := mul_le_mul_of_nonneg_right hP (norm_nonneg (Y n - Z n))
  have hexp : K / |m.α (Fin.last k)| * (n * Λ + h * L * (|m.β (Fin.last k)| * ‖Y n - Z n‖ +
      (∑ j : Fin (k + 1), |m.β j|) * ∑ i ∈ range n, ‖Y i - Z i‖)) =
      K * n * Λ / |m.α (Fin.last k)| +
        K / |m.α (Fin.last k)| * (h * L * |m.β (Fin.last k)|) * ‖Y n - Z n‖ +
        (2 * K * L * (∑ j : Fin (k + 1), |m.β j|) / |m.α (Fin.last k)| *
          ∑ i ∈ range n, h * ‖Y i - Z i‖) / 2 := by
    rw [← mul_sum]
    ring
  linear_combination 2 * hx + 2 * hPx + 2 * hexp

/-- **Discrete stability of a zero-stable linear multistep method.** Let `0 < k`, `α_k ≠ 0`, let
`K` be a zero-stability constant of `m`, and let `f` be `L`-Lipschitz in the state. Let `h ≥ 0`
satisfy `2 h L |β_k| K ≤ |α_k|`, let `Λ ≥ 0`, and let the residuals of `Y` and `Z` on the mesh
`t₀ + n h` differ by at most `Λ` at every `n` with `n + k ≤ N`. Then for `n ≤ N`, with
`B = ∑ j, |β_j|`,
`‖Y n - Z n‖ ≤ (2 K ∑ s < k, ‖Y s - Z s‖ + 2 K n Λ / |α_k|) exp (2 K L B n h / |α_k|)`. -/
theorem norm_sub_le_of_isZeroStable {f : ℝ → E → E} {L : ℝ≥0} {K t₀ h Λ : ℝ} {N : ℕ}
    {Y Z : ℕ → E} (hk : 0 < k) (hα : m.α (Fin.last k) ≠ 0) (hK : m.IsZeroStableWith K)
    (hf : ∀ t, LipschitzWith L (f t)) (hh : 0 ≤ h)
    (hsmall : 2 * h * L * |m.β (Fin.last k)| * K ≤ |m.α (Fin.last k)|) (hΛ : 0 ≤ Λ)
    (hres : ∀ n, n + k ≤ N → ‖m.residual f t₀ h Y n - m.residual f t₀ h Z n‖ ≤ Λ)
    {n : ℕ} (hn : n ≤ N) :
    ‖Y n - Z n‖ ≤
      (2 * K * ∑ s ∈ range k, ‖Y s - Z s‖ + 2 * K * n * Λ / |m.α (Fin.last k)|) *
        Real.exp (2 * K * L * (∑ j : Fin (k + 1), |m.β j|) * n * h / |m.α (Fin.last k)|) := by
  have hK0 : 0 ≤ K := zero_le_one.trans (hK.one_le hk hα)
  -- The forcing term grows with the index, so bound it by its value at `n` on `[0, n]`.
  have hle (n' : ℕ) (hn' : n' ≤ n) : ‖Y n' - Z n'‖ ≤
      2 * K * ∑ s ∈ range k, ‖Y s - Z s‖ + 2 * K * n * Λ / |m.α (Fin.last k)| +
        2 * K * L * (∑ j : Fin (k + 1), |m.β j|) / |m.α (Fin.last k)| *
          ∑ i ∈ range n', h * ‖Y i - Z i‖ :=
    (norm_sub_le_add_mul_sum hk hα hK hf hh hsmall hΛ hres (hn'.trans hn)).trans (by gcongr)
  refine (le_mul_exp_of_le_add_mul_sum (η := fun i ↦ ‖Y i - Z i‖) (h := fun _ ↦ h) (n := n)
    (C := 2 * K * ∑ s ∈ range k, ‖Y s - Z s‖ + 2 * K * n * Λ / |m.α (Fin.last k)|)
    (K := 2 * K * L * (∑ j : Fin (k + 1), |m.β j|) / |m.α (Fin.last k)|)
    (by positivity) (by positivity) (fun _ _ ↦ hh) hle).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  congr 2
  ring

end TauCeti.LinearMultistepMethod
