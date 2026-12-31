/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.DifferenceEquation.FormalSolution
import TauCeti.Algebra.LinearRecurrence.VariableCoefficient
import TauCeti.Analysis.Asymptotics.DifferenceEquation.Comparison
import TauCeti.Analysis.Asymptotics.DifferenceEquation.Dominant
import TauCeti.Analysis.Asymptotics.DiscreteVolterra
import TauCeti.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Recessive solutions of second-order linear difference equations

Consider the difference equation

  `w (n + 2) + f n * w (n + 1) + g n * w n = 0`

whose coefficients have Poincaré expansions `f n ∼ ∑ fₛ n⁻ˢ` and `g n ∼ ∑ gₛ n⁻ˢ` as `n → ∞`.
Let `ρ` be a root of the characteristic equation `ρ² + f₀ ρ + g₀ = 0` (DLMF 2.9.5) of at
most the modulus of the other root `g₀ / ρ`, that is `‖ρ‖ ^ 2 ≤ ‖g₀‖`, and let `α` and the
coefficients `aₛ = TauCeti.differenceCoeff fs gs ρ α` be given by DLMF 2.9.6 and 2.9.7. This file
proves that, for a simple root `ρ`, the equation has a solution with the asymptotic expansion

  `w n ∼ ρⁿ n^α ∑ aₛ n⁻ˢ`

of DLMF 2.9.8, and that two solutions asymptotic to `ρⁿ n^α` agree for large `n` if
`‖ρ‖ ^ 2 < ‖g₀‖`. More generally, by `TauCeti.exists_eventuallyEq_const_mul_of_isBigO_pow`, two
solutions that are `O(rⁿ)` with `r ^ 2 < ‖g₀‖` are proportional for large `n`, the first being
eventually nonzero; so for `‖ρ‖ ^ 2 < ‖g₀‖` the solution above is the recessive solution, unique up
to a constant factor among the solutions of this size.

With the solution of `TauCeti.Analysis.Asymptotics.DifferenceEquation.Dominant` for the root of
larger modulus, this gives a solution with the expansion for every simple root.

## Main results

* `TauCeti.exists_eventually_difference_solution`: for every simple root `ρ`, without a condition on
  its modulus, a solution for large `n` with the expansion `ρⁿ n^α ∑ aₛ n⁻ˢ`.
* `TauCeti.difference_solution_unique_of_norm_sq_lt`: two solutions asymptotic to `ρⁿ n^α` agree
  for large `n`, for `‖ρ‖ ^ 2 < ‖g₀‖`.

## Implementation notes

Let `u` be the truncation of the formal solution after `M` terms, whose residual
`r n = u (n + 2) + f n * u (n + 1) + g n * u n` is `O(|ρ|ⁿ n^{Re α - M - 1})` by
`TauCeti.isBigO_formalDifferenceSolution_residual`. Writing a solution as `w = u * x`, reduction of
order turns the equation into the summation equation

  `x n - 1 = -∑_{m ≥ n} K n m * r m * x (m + 1)`,
  `K n m = u (m + 1) * ∑_{k = n}^{m} (u k * u (k + 1) * g k ⋯ g m)⁻¹`,

which is solved by `TauCeti.exists_discrete_volterra_solution`. For `|ρ|² ≤ |g₀|` there is a
`p` with `‖g k‖ ≥ |ρ|² (k / (k + 1))^p` for large `k`, so that `|g k ⋯ g m|` is at least
`|ρ|^{2 (m + 1 - k)} (k / (m + 1))^p`. Hence `|ρ|ᵐ |K n m|` is bounded by a power of `m`, and the
forcing is summable once `M` is large. Each order of the expansion needs its own `M`. The solutions
so obtained coincide from some order on: the Casoratian of two solutions is multiplied by `g n` at
each step, so it is zero or at least of the order `|ρ|^{2n} n^{-p}`.

Independence, recessive solutions and uniqueness for two distinct roots are in
`TauCeti.Analysis.Asymptotics.DifferenceEquation.DistinctRoots`.

## References

* NIST Digital Library of Mathematical Functions, §2.9(i), equations (2.9.1)–(2.9.8),
  <https://dlmf.nist.gov/2.9.i>.
* R. Wong and H. Li, Asymptotic expansions for second-order linear difference equations,
  *J. Comput. Appl. Math.* 41 (1992), 65–94.
-/

public section

open Filter Finset Asymptotics
open scoped Topology

namespace TauCeti

/-! ### Reduction to a summation equation -/

/-- The product `g k * g (k + 1) * ⋯ * g m`. -/
private noncomputable def gProd (g : ℕ → ℂ) (k m : ℕ) : ℂ := ∏ j ∈ Ico k (m + 1), g j

/-- The kernel `u (m + 1) * ∑_{k = n}^{m} (u k * u (k + 1) * g k ⋯ g m)⁻¹` of the summation
equation for `w / u`, where `u` is an approximate solution. -/
private noncomputable def kernel (g u : ℕ → ℂ) (n m : ℕ) : ℂ :=
  u (m + 1) * ∑ k ∈ Ico n (m + 1), (u k * u (k + 1) * gProd g k m)⁻¹

private lemma kernel_of_lt {g u : ℕ → ℂ} {n m : ℕ} (h : m < n) : kernel g u n m = 0 := by
  simp [kernel, Ico_eq_empty_of_le (show m + 1 ≤ n by omega)]

private lemma kernel_sub_kernel_succ (g u : ℕ → ℂ) {n m : ℕ} (h : n ≤ m) :
    kernel g u n m - kernel g u (n + 1) m = u (m + 1) * (u n * u (n + 1) * gProd g n m)⁻¹ := by
  rw [kernel, kernel, sum_eq_sum_Ico_succ_bot (show n < m + 1 by omega)]
  ring

private lemma gProd_self (g : ℕ → ℂ) (n : ℕ) : gProd g n n = g n := by
  simp [gProd]

private lemma gProd_eq_mul (g : ℕ → ℂ) {n m : ℕ} (h : n < m) :
    gProd g n m = g n * gProd g (n + 1) m :=
  prod_eq_prod_Ico_succ_bot (by omega) g

private lemma kernel_shift (g u : ℕ → ℂ) (n₀ p m : ℕ) :
    kernel (fun k ↦ g (k + n₀)) (fun k ↦ u (k + n₀)) p m = kernel g u (p + n₀) (m + n₀) := by
  simp only [kernel, gProd]
  rw [show m + n₀ + 1 = m + 1 + n₀ by omega, ← sum_Ico_add']
  refine congrArg₂ _ rfl (sum_congr rfl fun k _ ↦ ?_)
  rw [← prod_Ico_add', show k + 1 + n₀ = k + n₀ + 1 by omega]

/-- The terms `u (m + 1) * (g (p + 1) ⋯ g m)⁻¹ * F m` for `m > p`, extended by `0`. -/
private noncomputable def tailTerm (g u F : ℕ → ℂ) (p m : ℕ) : ℂ :=
  if p < m then u (m + 1) * (gProd g (p + 1) m)⁻¹ * F m else 0

private lemma kernel_mul_sub_kernel_mul (g u F : ℕ → ℂ) (p m : ℕ) :
    kernel g u (p + 1) m * F m - kernel g u (p + 1 + 1) m * F m =
      (u (p + 1) * u (p + 2))⁻¹ * tailTerm g u F p m := by
  rcases lt_or_ge p m with hpm | hpm
  · rw [← sub_mul, kernel_sub_kernel_succ g u (show p + 1 ≤ m by omega)]
    simp only [tailTerm, hpm, ↓reduceIte, mul_inv]
    ring
  · simp [tailTerm, kernel_of_lt (show m < p + 1 by omega),
      kernel_of_lt (show m < p + 1 + 1 by omega), not_lt.2 hpm]

private lemma mul_tailTerm {g : ℕ → ℂ} (u F : ℕ → ℂ) {p : ℕ} (hg : g (p + 1) ≠ 0) (m : ℕ) :
    g (p + 1) * tailTerm g u F p m =
      (if m = p + 1 then u (p + 2) * F (p + 1) else 0) + tailTerm g u F (p + 1) m := by
  rcases lt_trichotomy m (p + 1) with hm | rfl | hm
  · simp [tailTerm, show ¬p < m by omega, show m ≠ p + 1 by omega, show ¬p + 1 < m by omega]
  · simp only [tailTerm, Nat.lt_succ_self p, gProd_self, lt_irrefl, ↓reduceIte, add_zero]
    field_simp [hg]
  · simp only [tailTerm, show p < m by omega, hm, show m ≠ p + 1 by omega, ↓reduceIte,
      zero_add, gProd_eq_mul g hm, mul_inv]
    field_simp [hg]

/-- A sequence `h` given by the kernel sums `h p = ∑ m, K (p + 1) m * F m`, with
`F m = -r m * (1 + h m)` and `r` the residual of `u`, makes `n ↦ u (n + 1) * (1 + h n)` a solution
of the shifted difference equation. -/
private lemma difference_eq_of_eq_tsum_kernel {f g u h F : ℕ → ℂ} (hu : ∀ n, u n ≠ 0)
    (hg : ∀ n, g n ≠ 0) (hF : ∀ m, F m = -(u (m + 2) + f m * u (m + 1) + g m * u m) * (1 + h m))
    (hsum : ∀ p, Summable fun m ↦ kernel g u (p + 1) m * F m)
    (hrep : ∀ p, h p = ∑' m, kernel g u (p + 1) m * F m)
    (n : ℕ) : u (n + 3) * (1 + h (n + 2)) + f (n + 1) * (u (n + 2) * (1 + h (n + 1))) +
      g (n + 1) * (u (n + 1) * (1 + h n)) = 0 := by
  set t := tailTerm g u F
  have hkt (p m : ℕ) : u (p + 1) * u (p + 2) *
      (kernel g u (p + 1) m * F m - kernel g u (p + 1 + 1) m * F m) = t p m := by
    rw [kernel_mul_sub_kernel_mul, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (hu _) (hu _)),
      one_mul]
  have ht_summ (p : ℕ) : Summable (t p) :=
    (((hsum p).sub (hsum (p + 1))).mul_left (u (p + 1) * u (p + 2))).congr (hkt p)
  -- `u (p + 1) * u (p + 2) * (h p - h (p + 1)) = T p` with `T p = ∑ m, t p m`, and
  -- `g (p + 1) * T p = u (p + 2) * F (p + 1) + T (p + 1)`
  have hstep₁ (p : ℕ) : u (p + 1) * u (p + 2) * (h p - h (p + 1)) = ∑' m, t p m := by
    rw [hrep p, hrep (p + 1), ← (hsum p).tsum_sub (hsum (p + 1)), ← tsum_mul_left]
    exact tsum_congr (hkt p)
  have hstep₂ (p : ℕ) :
      g (p + 1) * ∑' m, t p m = u (p + 2) * F (p + 1) + ∑' m, t (p + 1) m := by
    rw [← tsum_mul_left, tsum_congr (mul_tailTerm u F (hg (p + 1))),
      ((hasSum_ite_eq (p + 1) _).summable).tsum_add (ht_summ (p + 1)), tsum_ite_eq]
  -- the recursion for the differences is the difference equation
  have hA := hstep₁ n
  have hB := hstep₁ (n + 1)
  have hC := hstep₂ n
  rw [hF] at hC
  have key : u (n + 2) * (u (n + 3) * (1 + h (n + 2)) + f (n + 1) * (u (n + 2) * (1 + h (n + 1))) +
      g (n + 1) * (u (n + 1) * (1 + h n))) = 0 := by
    linear_combination g (n + 1) * hA - hB + hC
  exact (mul_eq_zero.1 key).resolve_left (hu (n + 2))

/-- **Reduction to a summation equation.** Let `u` be an approximate solution of
`w (n + 2) + f n * w (n + 1) + g n * w n = 0` with residual `r`, and let `u` and `g` vanish
nowhere. If the kernel is bounded by `Q m` and `∑ Q m * ‖r m‖` converges, then there is a sequence
`h`, bounded by the tails of that series, such that `n ↦ u (n + 1) * (1 + h n)` solves the
shifted equation. -/
private theorem exists_solution_of_norm_kernel_le {f g u : ℕ → ℂ} (hu : ∀ n, u n ≠ 0)
    (hg : ∀ n, g n ≠ 0) {Q : ℕ → ℝ} (hQ : ∀ m, 0 ≤ Q m)
    (hK : ∀ n m, n < m → ‖kernel g u (n + 1) m‖ ≤ Q m)
    (hr : Summable fun m ↦ Q m * ‖u (m + 2) + f m * u (m + 1) + g m * u m‖) :
    ∃ h : ℕ → ℂ, (∀ n, u (n + 3) * (1 + h (n + 2)) + f (n + 1) * (u (n + 2) * (1 + h (n + 1))) +
        g (n + 1) * (u (n + 1) * (1 + h n)) = 0) ∧
      ∀ n, ‖h n‖ ≤ (∑' m : Set.Ioi n, Q m * ‖u (m + 2) + f m * u (m + 1) + g m * u m‖) *
        Real.exp (∑' m : Set.Ioi n, Q m * ‖u (m + 2) + f m * u (m + 1) + g m * u m‖) := by
  set r : ℕ → ℂ := fun m ↦ u (m + 2) + f m * u (m + 1) + g m * u m
  have hr' : Summable fun m ↦ Q m * ‖-r m‖ := by simpa using hr
  obtain ⟨h, h_eq, h_le⟩ := exists_discrete_volterra_solution (E := ℂ)
    (K := fun n m ↦ kernel g u (n + 1) m) (J := fun m ↦ -r m) (ψ := fun m ↦ -r m)
    (P := fun _ ↦ 1) (fun _ ↦ zero_le_one) hQ (fun n m hnm ↦ by simpa using hK n m hnm) hr'
    (by simpa using hr')
  have h_le' (n : ℕ) : ‖h n‖ ≤ (∑' m : Set.Ioi n, Q m * ‖r m‖) *
      Real.exp (∑' m : Set.Ioi n, Q m * ‖r m‖) := by simpa using h_le n
  -- `h` is bounded by `S * exp S`
  have hw0 (m : ℕ) : 0 ≤ Q m * ‖r m‖ := mul_nonneg (hQ m) (norm_nonneg _)
  set S := ∑' m, Q m * ‖r m‖
  have hS (n : ℕ) : ∑' m : Set.Ioi n, Q m * ‖r m‖ ≤ S := hr.tsum_subtype_le _ _ hw0
  have hS0 : 0 ≤ S := tsum_nonneg hw0
  have hB (m : ℕ) : ‖h m‖ ≤ S * Real.exp S :=
    (h_le' m).trans (mul_le_mul (hS m) (Real.exp_le_exp.2 (hS m)) (Real.exp_pos _).le hS0)
  -- the summation equation as a series over all of `ℕ`
  set F : ℕ → ℂ := fun m ↦ -r m * (1 + h m)
  have hsum (p : ℕ) : Summable fun m ↦ kernel g u (p + 1) m * F m := by
    refine Summable.of_norm_bounded (hr.mul_left (1 + S * Real.exp S)) fun m ↦ ?_
    rcases lt_or_ge p m with hpm | hpm
    · calc ‖kernel g u (p + 1) m * F m‖ = ‖kernel g u (p + 1) m‖ * (‖r m‖ * ‖1 + h m‖) := by
            simp [F]
        _ ≤ Q m * (‖r m‖ * (1 + S * Real.exp S)) :=
            mul_le_mul (hK p m hpm) (mul_le_mul_of_nonneg_left
              ((norm_add_le _ _).trans (by simpa using hB m)) (norm_nonneg _)) (by positivity)
              (hQ m)
        _ = (1 + S * Real.exp S) * (Q m * ‖r m‖) := by ring
    · rw [kernel_of_lt (by omega), zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (hw0 m)
  have hrep (p : ℕ) : h p = ∑' m, kernel g u (p + 1) m * F m := by
    calc h p = ∑' m : Set.Ioi p, kernel g u (p + 1) m * F m := by
          rw [h_eq p]
          exact tsum_congr fun m ↦ by simp only [smul_eq_mul, F]; ring
      _ = _ := tsum_subtype_eq_of_support_subset (s := Set.Ioi p)
          (f := fun m ↦ kernel g u (p + 1) m * F m) fun m hm ↦ by
          by_contra hmp
          exact hm (by simp only; rw [kernel_of_lt (by simp at hmp; omega), zero_mul])
  exact ⟨h, difference_eq_of_eq_tsum_kernel hu hg (fun _ ↦ rfl) hsum hrep, h_le'⟩

/-! ### The kernel bound -/

/-- If `‖u k‖ ≤ 2 R ^ k * k ^ a` for `k > n₀`, then `R > 0`, or `R = 0` and `u k = 0` for
`k > n₀`. -/
private lemma pos_or_eq_zero_of_norm_le {u : ℕ → ℂ} {R a : ℝ} {n₀ : ℕ}
    (hu : ∀ k, n₀ < k → ‖u k‖ ≤ 2 * (R ^ k * (k : ℝ) ^ a)) :
    0 < R ∨ R = 0 ∧ ∀ k, n₀ < k → u k = 0 := by
  rcases lt_trichotomy R 0 with hR | rfl | hR
  · -- an odd power of a negative number is negative
    have h := (norm_nonneg _).trans (hu (2 * n₀ + 1) (by omega))
    have h1 : R ^ (2 * n₀ + 1) < 0 := (odd_two_mul_add_one n₀).pow_neg hR
    have h2 : 0 < ((2 * n₀ + 1 : ℕ) : ℝ) ^ a := by positivity
    linarith [mul_neg_of_neg_of_pos h1 h2]
  · refine .inr ⟨rfl, fun k hk ↦ norm_le_zero_iff.1 ?_⟩
    simpa [(show k ≠ 0 by omega)] using hu k hk
  · exact .inl hR

/-- If `‖g j‖ ≥ R² (j / (j + 1))^e` beyond `n₀`, then the product `g k ⋯ g (k + d)` with
`k ≥ n₀` is at least `(R²)^{d + 1} (k / (k + d + 1))^e` in norm. -/
private lemma le_norm_gProd {g : ℕ → ℂ} {R : ℝ} {n₀ e : ℕ}
    (hg : ∀ k, n₀ ≤ k → R ^ 2 * ((k : ℝ) / (k + 1)) ^ e ≤ ‖g k‖) {k : ℕ} (hk : n₀ ≤ k)
    (d : ℕ) :
    (R ^ 2) ^ (d + 1) * ((k : ℝ) / ((k + d : ℕ) + 1)) ^ e ≤ ‖gProd g k (k + d)‖ := by
  induction d with
  | zero => simpa [gProd_self] using hg k hk
  | succ d ih =>
    have hstep : gProd g k (k + (d + 1)) = gProd g k (k + d) * g (k + (d + 1)) :=
      prod_Ico_succ_top (by omega) g
    rw [hstep, norm_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul ih (hg (k + (d + 1)) (by omega)) (by positivity)
      (norm_nonneg _))
    rw [show ((k + (d + 1) : ℕ) : ℝ) = ((k + d : ℕ) : ℝ) + 1 by push_cast; ring]
    rw [div_pow, div_pow, div_pow]
    field_simp
    ring

/-- One term of the kernel: if `‖u k‖` is comparable to `R ^ k * k ^ a` and
`‖g k‖ ≥ R² (k / (k + 1))^e` beyond `n₀ ≥ 1`, then for `n₀ ≤ k ≤ m` the term of index `k` is at most
`8 (2m)^{3|a| + e} / (R² R^m)`. -/
private lemma norm_kernel_term_le {g u : ℕ → ℂ} {R a : ℝ} {n₀ e : ℕ} (hn₀ : 1 ≤ n₀)
    (hu : ∀ k, n₀ ≤ k → R ^ k * (k : ℝ) ^ a / 2 ≤ ‖u k‖ ∧ ‖u k‖ ≤ 2 * (R ^ k * (k : ℝ) ^ a))
    (hg : ∀ k, n₀ ≤ k → R ^ 2 * ((k : ℝ) / (k + 1)) ^ e ≤ ‖g k‖) {k m : ℕ} (hk : n₀ ≤ k)
    (hkm : k ≤ m) :
    ‖u (m + 1) * (u k * u (k + 1) * gProd g k m)⁻¹‖ ≤
      8 / R ^ 2 * ((2 * m : ℝ) ^ (3 * |a| + e) / R ^ m) := by
  rcases pos_or_eq_zero_of_norm_le (fun k hk ↦ (hu k hk.le).2) with hR | ⟨rfl, hu0⟩
  swap
  · simp [hu0 (m + 1) (by omega)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hn₀.trans hk
  set X : ℝ := 2 * ((k + d : ℕ) : ℝ) with hX_def
  have hkX : (k : ℝ) + d + 1 ≤ X := by simp only [hX_def]; push_cast; linarith
  have hX : 0 < X := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  -- the product of the `g j` is at least `(R²)^{d + 1} X^{-e}`
  have hG : (R ^ 2) ^ (d + 1) * (X ^ e)⁻¹ ≤ ‖gProd g k (k + d)‖ := by
    refine le_trans ?_ (le_norm_gProd hg hk d)
    rw [← inv_pow, inv_eq_one_div]
    gcongr
    push_cast
    exact hkX
  have hu0 := (hu k hk).1
  have hu1 := (hu (k + 1) (by omega)).1
  have hu2 := (hu (k + d + 1) (by omega)).2
  rw [norm_mul, norm_inv, norm_mul, norm_mul, ← div_eq_mul_inv]
  -- bound the norms of `u` and of the product
  calc ‖u (k + d + 1)‖ / (‖u k‖ * ‖u (k + 1)‖ * ‖gProd g k (k + d)‖)
      ≤ 2 * (R ^ (k + d + 1) * ((k + d + 1 : ℕ) : ℝ) ^ a) /
          (R ^ k * (k : ℝ) ^ a / 2 * (R ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ a / 2) *
            ((R ^ 2) ^ (d + 1) * (X ^ e)⁻¹)) := by
        gcongr
    _ = 8 * (((k + d + 1 : ℕ) : ℝ) ^ a * (k : ℝ) ^ (-a) * ((k + 1 : ℕ) : ℝ) ^ (-a)) *
          (X ^ e / (R ^ 2 * R ^ (k + d))) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        field_simp
        ring
    _ ≤ 8 * (X ^ |a| * X ^ |-a| * X ^ |-a|) * (X ^ e / (R ^ 2 * R ^ (k + d))) := by
        -- each base lies in `[1, X]`
        have hle {y : ℝ} (hy : 1 ≤ y) (hyX : y ≤ X) (t : ℝ) : y ^ t ≤ X ^ |t| :=
          Real.rpow_le_rpow_abs (by linarith) hyX ((inv_le_one_of_one_le₀ hy).trans (by linarith)) t
        gcongr
        · exact hle (by push_cast; linarith) (by push_cast; linarith) a
        · exact hle hk1 (by linarith) (-a)
        · exact hle (by push_cast; linarith) (by push_cast; linarith) (-a)
    _ = _ := by
        rw [abs_neg, ← Real.rpow_add hX, ← Real.rpow_add hX, Real.rpow_add hX (3 * |a|),
          Real.rpow_natCast, show |a| + |a| + |a| = 3 * |a| by ring]
        field_simp

/-- **The kernel bound.** If `‖u k‖` is comparable to `R ^ k * k ^ a` and
`‖g k‖ ≥ R² (k / (k + 1))^e` beyond `n₀ ≥ 1`, then for `n₀ ≤ p` the kernel is at most
`8 / R² * (2m)^{3|a| + e + 1} / R^m`. -/
private lemma norm_kernel_le {g u : ℕ → ℂ} {R a : ℝ} {n₀ e : ℕ} (hn₀ : 1 ≤ n₀)
    (hu : ∀ k, n₀ ≤ k → R ^ k * (k : ℝ) ^ a / 2 ≤ ‖u k‖ ∧ ‖u k‖ ≤ 2 * (R ^ k * (k : ℝ) ^ a))
    (hg : ∀ k, n₀ ≤ k → R ^ 2 * ((k : ℝ) / (k + 1)) ^ e ≤ ‖g k‖) {p : ℕ} (hp : n₀ ≤ p) (m : ℕ) :
    ‖kernel g u p m‖ ≤ 8 / R ^ 2 * ((2 * m : ℝ) ^ (3 * |a| + e + 1) / R ^ m) := by
  have hR : 0 ≤ R := (pos_or_eq_zero_of_norm_le fun k hk ↦ (hu k hk.le).2).elim le_of_lt (·.1.ge)
  rcases lt_or_ge m p with hmp | hmp
  · rw [kernel_of_lt hmp, norm_zero]
    positivity
  have hm : (0 : ℝ) < 2 * m := by
    have : 1 ≤ m := by omega
    positivity
  set c := 8 / R ^ 2 * ((2 * m : ℝ) ^ (3 * |a| + e) / R ^ m)
  rw [kernel, mul_sum]
  calc ‖∑ k ∈ Ico p (m + 1), u (m + 1) * (u k * u (k + 1) * gProd g k m)⁻¹‖
      ≤ ∑ _k ∈ Ico p (m + 1), c := (norm_sum_le _ _).trans <| sum_le_sum fun k hk ↦
        norm_kernel_term_le hn₀ hu hg (hp.trans (mem_Ico.1 hk).1)
          (Nat.lt_succ_iff.1 (mem_Ico.1 hk).2)
    _ = ((m + 1 - p : ℕ) : ℝ) * c := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ 2 * m * c := by
        gcongr
        exact_mod_cast (show m + 1 - p ≤ 2 * m by omega)
    _ = _ := by
        simp only [c]
        rw [Real.rpow_add_one hm.ne']
        ring

/-! ### Solutions near an approximate solution -/

/-- Undoing the shift: if `n ↦ u (n + 1 + n₀) * (1 + h n)` solves the difference equation shifted
by `n₀`, then `w k = u k * (1 + h (k - (n₀ + 1)))` solves it for `k > n₀`, and a bound on `h`
gives one on `w - u`. -/
private lemma exists_solution_of_shift {f g u h : ℕ → ℂ} {R a e B : ℝ} {n₀ : ℕ}
    (hrec : ∀ n, u (n + 3 + n₀) * (1 + h (n + 2)) +
      f (n + 1 + n₀) * (u (n + 2 + n₀) * (1 + h (n + 1))) +
        g (n + 1 + n₀) * (u (n + 1 + n₀) * (1 + h n)) = 0)
    (hu : ∀ k, n₀ < k → ‖u k‖ ≤ 2 * (R ^ k * (k : ℝ) ^ a))
    (hh : ∀ n, ‖h n‖ ≤ B * ((n + 1 + n₀ : ℕ) : ℝ) ^ e) :
    ∃ w : ℕ → ℂ, (∀ k, n₀ < k → w (k + 2) + f k * w (k + 1) + g k * w k = 0) ∧
      ∀ k, n₀ < k → ‖w k - u k‖ ≤ 2 * B * (R ^ k * (k : ℝ) ^ (a + e)) := by
  have hR : 0 ≤ R := (pos_or_eq_zero_of_norm_le hu).elim le_of_lt (·.1.ge)
  refine ⟨fun k ↦ u k * (1 + h (k - (n₀ + 1))), fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
    have := hrec n
    simp only
    rw [show n₀ + n + 1 + 2 - (n₀ + 1) = n + 2 by omega,
      show n₀ + n + 1 + 1 - (n₀ + 1) = n + 1 by omega, show n₀ + n + 1 - (n₀ + 1) = n by omega,
      show n₀ + n + 1 + 2 = n + 3 + n₀ by omega, show n₀ + n + 1 + 1 = n + 2 + n₀ by omega,
      show n₀ + n + 1 = n + 1 + n₀ by omega]
    exact this
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
    have hk0 : (0 : ℝ) < ((n₀ + n + 1 : ℕ) : ℝ) := by positivity
    simp only
    rw [show n₀ + n + 1 - (n₀ + 1) = n by omega, mul_add, mul_one, add_sub_cancel_left,
      norm_mul, Real.rpow_add hk0]
    have hhn := hh n
    rw [show n + 1 + n₀ = n₀ + n + 1 by omega] at hhn
    calc _ ≤ 2 * (R ^ (n₀ + n + 1) * ((n₀ + n + 1 : ℕ) : ℝ) ^ a) *
          (B * ((n₀ + n + 1 : ℕ) : ℝ) ^ e) :=
          mul_le_mul (hu _ hk) hhn (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- The bound `Q * y ≤ E * x ^ (t + P)` for the weighted residual, where
`Q = 8 / R² * (2x)^P / R^j` is the kernel bound at `x = j` and `y ≤ C R^j x^t`. -/
private lemma weight_mul_le {R P t C x y : ℝ} {j : ℕ} (hx : 0 < x) (hR : 0 ≤ R)
    (hy : y ≤ C * (R ^ j * x ^ t)) :
    8 / R ^ 2 * ((2 * x) ^ P / R ^ j) * y ≤ 8 * 2 ^ P / R ^ 2 * C * x ^ (t + P + 2 - 2) := by
  calc _ ≤ 8 / R ^ 2 * ((2 * x) ^ P / R ^ j) * (C * (R ^ j * x ^ t)) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ = 8 * 2 ^ P / R ^ 2 * C * (x ^ P * x ^ t) := by
        rw [Real.mul_rpow zero_le_two hx.le]
        rcases hR.eq_or_lt with rfl | hR
        · simp
        field_simp
    _ = _ := by
        rw [← Real.rpow_add hx]
        congr 2
        ring

/-- For `e ≥ 0` the zero solution is within `2 R ^ k * k ^ (a + e)` of `u`. -/
private lemma norm_zero_sub_le {x : ℂ} {R a e : ℝ} {k : ℕ} (hk : k ≠ 0) (he : 0 ≤ e)
    (hx : ‖x‖ ≤ 2 * (R ^ k * (k : ℝ) ^ a)) :
    ‖(0 : ℕ → ℂ) k - x‖ ≤ 2 * (R ^ k * (k : ℝ) ^ (a + e)) := by
  have hk0 : 0 < (k : ℝ) ^ a := by positivity
  have hR : 0 ≤ R ^ k := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_right ((norm_nonneg x).trans hx) two_pos) hk0
  rw [Pi.zero_apply, zero_sub, norm_neg]
  refine hx.trans ?_
  gcongr
  · exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  · linarith

/-- If `x ≤ T * exp T` and `T ≤ B * y` with `0 ≤ y ≤ 1` and `B ≥ 0`, then `x ≤ B * exp B * y`. -/
private lemma le_mul_exp_mul {x T B y : ℝ} (hx : x ≤ T * Real.exp T) (hT : T ≤ B * y) (hB : 0 ≤ B)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : x ≤ B * Real.exp B * y :=
  calc x ≤ B * y * Real.exp B := hx.trans <| mul_le_mul hT
        (Real.exp_le_exp.2 (hT.trans (mul_le_of_le_one_right hB hy1))) (Real.exp_pos _).le
        (mul_nonneg hB hy0)
    _ = _ := by ring

/-- **A solution near an approximate solution.** Let `u` be comparable to `R ^ k * k ^ a`, let
`‖g k‖ ≥ R² (k / (k + 1))^p`, and let the residual of `u` be at most `C * R ^ k * k ^ t`, all for
`k > n₁`. Then, with `P = 3|a| + p + 1`, the difference equation has a solution on `k > n₁ + 1` with
`‖w k - u k‖ ≤ D * R ^ k * k ^ (a + t + P + 2)`. -/
private theorem exists_solution_of_tail_bounds {f g u : ℕ → ℂ} {R a P t C : ℝ} {n₁ p : ℕ}
    (hP : P = 3 * |a| + p + 1)
    (hu : ∀ k, n₁ < k → R ^ k * (k : ℝ) ^ a / 2 ≤ ‖u k‖ ∧ ‖u k‖ ≤ 2 * (R ^ k * (k : ℝ) ^ a))
    (hg : ∀ k, n₁ < k → R ^ 2 * ((k : ℝ) / (k + 1)) ^ p ≤ ‖g k‖)
    (hr : ∀ k, n₁ < k → ‖u (k + 2) + f k * u (k + 1) + g k * u k‖ ≤ C * (R ^ k * (k : ℝ) ^ t)) :
    ∃ w : ℕ → ℂ, (∀ k, n₁ + 1 < k → w (k + 2) + f k * w (k + 1) + g k * w k = 0) ∧
      ∃ D, ∀ k, n₁ + 1 < k → ‖w k - u k‖ ≤ D * (R ^ k * (k : ℝ) ^ (a + (t + P + 2))) := by
  rcases pos_or_eq_zero_of_norm_le (fun k hk ↦ (hu k hk).2) with hR | ⟨rfl, hu0⟩
  swap
  · exact ⟨0, by simp, 0, fun k hk ↦ by simp [hu0 k (by omega)]⟩
  rcases lt_or_ge 0 (t + P + 2) with ht | ht
  · exact ⟨0, by simp, 2, fun k hk ↦ norm_zero_sub_le (by omega) ht.le (hu k (by omega)).2⟩
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hr (n₁ + 1) n₁.lt_succ_self)) (by positivity)
  set e := t + P + 2
  set n₀ := n₁ + 1
  have hcast (m : ℕ) : (1 : ℝ) ≤ ((m + n₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + n₀)
  -- the shifted problem has nonvanishing `u` and `g`
  have hu' (k : ℕ) : u (k + n₀) ≠ 0 := by
    refine norm_pos_iff.1 (lt_of_lt_of_le ?_ (hu (k + n₀) (by omega)).1)
    exact div_pos (mul_pos (pow_pos hR _) (Real.rpow_pos_of_pos (by linarith [hcast k]) a)) two_pos
  have hg' (k : ℕ) : g (k + n₀) ≠ 0 :=
    norm_pos_iff.1 (lt_of_lt_of_le (mul_pos (pow_pos hR 2) (pow_pos
      (div_pos (by linarith [hcast k]) (by positivity)) p)) (hg (k + n₀) (by omega)))
  set Q : ℕ → ℝ := fun m ↦ 8 / R ^ 2 * ((2 * ((m + n₀ : ℕ) : ℝ)) ^ P / R ^ (m + n₀))
  have hQ (m : ℕ) : 0 ≤ Q m := by positivity
  have hK (n m : ℕ) (_ : n < m) :
      ‖kernel (fun k ↦ g (k + n₀)) (fun k ↦ u (k + n₀)) (n + 1) m‖ ≤ Q m := by
    rw [kernel_shift]
    simp only [Q, hP]
    exact norm_kernel_le (by omega) hu hg (by omega) _
  -- the weighted residual is at most `E * (m + n₀) ^ (e - 2)`
  set E := 8 * 2 ^ P / R ^ 2 * C
  have hres (m : ℕ) : Q m * ‖u (m + 2 + n₀) + f (m + n₀) * u (m + 1 + n₀) +
      g (m + n₀) * u (m + n₀)‖ ≤ E * ((m + n₀ : ℕ) : ℝ) ^ (e - 2) := by
    have h := hr (m + n₀) (by omega)
    rw [show m + n₀ + 2 = m + 2 + n₀ by omega, show m + n₀ + 1 = m + 1 + n₀ by omega] at h
    exact weight_mul_le (by linarith [hcast m]) hR.le h
  have hsumm : Summable fun m : ℕ ↦ ((m + n₀ : ℕ) : ℝ) ^ (e - 2) :=
    (summable_nat_add_iff n₀).2 (Real.summable_nat_rpow.2 (by linarith))
  have hE : 0 ≤ E := by positivity
  have hr' : Summable fun m ↦ Q m * ‖u (m + 2 + n₀) + f (m + n₀) * u (m + 1 + n₀) +
      g (m + n₀) * u (m + n₀)‖ :=
    (hsumm.mul_left E).of_nonneg_of_le (fun m ↦ mul_nonneg (hQ m) (norm_nonneg _)) hres
  obtain ⟨h, hrec, hle⟩ := exists_solution_of_norm_kernel_le (f := fun k ↦ f (k + n₀))
    (g := fun k ↦ g (k + n₀)) (u := fun k ↦ u (k + n₀)) hu' hg' hQ hK hr'
  -- the tails of the weighted residual decay like `(n + 1 + n₀) ^ e`
  set S := ∑' m : ℕ, ((m + n₀ : ℕ) : ℝ) ^ (-2 : ℝ)
  have htail := tsum_Ioi_le_of_le_rpow hE ht one_lt_two
    (fun m ↦ mul_nonneg (hQ m) (norm_nonneg _)) hres
  have hh (n : ℕ) : ‖h n‖ ≤ E * S * Real.exp (E * S) * ((n + 1 + n₀ : ℕ) : ℝ) ^ e :=
    le_mul_exp_mul (hle n) (htail n) (by positivity) (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega)) ht)
  obtain ⟨w, hw, hwu⟩ := exists_solution_of_shift hrec (fun k hk ↦ (hu k (by omega)).2) hh
  exact ⟨w, hw, _, hwu⟩

/-! ### Uniqueness of small solutions -/

/-- **Uniqueness of the recessive solution.** Let `g n → g₀` and `‖ρ‖ ^ 2 < ‖g₀‖`. Two solutions
of `w (n + 2) + f n * w (n + 1) + g n * w n = 0` for large `n` that are both asymptotic to
`ρ ^ n * n ^ α` agree for large `n`. -/
theorem difference_solution_unique_of_norm_sq_lt {f g w w' : ℕ → ℂ} {g₀ ρ α : ℂ}
    (hg : Tendsto g atTop (𝓝 g₀)) (hlt : ‖ρ‖ ^ 2 < ‖g₀‖)
    (hw : ∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hw' : ∀ᶠ n in atTop, w' (n + 2) + f n * w' (n + 1) + g n * w' n = 0)
    (hwl : (fun n ↦ w n - ρ ^ n * (n : ℂ) ^ α) =o[atTop] fun n ↦ ρ ^ n * (n : ℂ) ^ α)
    (hw'l : (fun n ↦ w' n - ρ ^ n * (n : ℂ) ^ α) =o[atTop] fun n ↦ ρ ^ n * (n : ℂ) ^ α) :
    w =ᶠ[atTop] w' := by
  set φ : ℕ → ℂ := fun n ↦ ρ ^ n * (n : ℂ) ^ α with hφ_def
  -- for `ρ = 0` both solutions vanish for large `n`
  rcases eq_or_ne ρ 0 with rfl | hρ
  · have hφz : φ =ᶠ[atTop] 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [hφ_def, zero_pow (show n ≠ 0 by omega)]
    have hz {v : ℕ → ℂ} (hv : (fun n ↦ v n - φ n) =o[atTop] φ) : v =ᶠ[atTop] 0 := by
      filter_upwards [isLittleO_zero_right_iff.1 (hv.congr' .rfl hφz), hφz] with n h₁ h₂
      simpa [h₂] using h₁
    exact (hz hwl).trans (hz hw'l).symm
  have hφ0 : ∀ᶠ n in atTop, φ n ≠ 0 := eventually_pow_mul_cpow_ne_zero α hρ
  -- `w` is eventually nonzero, and `w` and `w'` are `O(φ)`
  have hw0 : ∀ᶠ n in atTop, w n ≠ 0 := by
    filter_upwards [hwl.bound (by norm_num : (0 : ℝ) < 1 / 2), hφ0] with n hn hφn h0
    rw [h0, zero_sub, norm_neg] at hn
    exact hφn (norm_eq_zero.1 (by linarith [norm_nonneg (φ n)]))
  have hO {v : ℕ → ℂ} (hv : (fun n ↦ v n - φ n) =o[atTop] φ) : v =O[atTop] φ :=
    (hv.isBigO.add (isBigO_refl φ atTop)).congr_left fun n ↦ by ring
  -- `φ = O(r ^ n)` for some `r` with `r ^ 2 < ‖g₀‖`
  obtain ⟨r, hRr, hr⟩ := exists_between ((Real.lt_sqrt (norm_nonneg ρ)).2 hlt)
  have hr2 : r ^ 2 < ‖g₀‖ := (Real.lt_sqrt ((norm_nonneg ρ).trans hRr.le)).1 hr
  have hφr : φ =O[atTop] fun n ↦ r ^ n := (isLittleO_pow_mul_cpow_pow_of_norm_lt α hRr).isBigO
  obtain ⟨γ, hrγ, hγg⟩ := exists_between hr2
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_mul_of_isBigO_pow hrγ
    (hg.norm.eventually (eventually_ge_nhds hγg)) hw hw' hw0
    ((hO hwl).trans hφr) ((hO hw'l).trans hφr)
  -- the constant is `1`, since `(c - 1) φ = o(φ)`
  obtain rfl : c = 1 := by
    by_contra hc1
    have hsmall : (fun n ↦ (c - 1) * φ n) =o[atTop] φ := by
      refine ((hw'l.sub hwl).sub (hwl.const_mul_left (c - 1))).congr' ?_ EventuallyEq.rfl
      filter_upwards [hc] with n hn
      rw [hn]
      ring
    exact isLittleO_irrefl hφ0.frequently ((isLittleO_const_mul_left_iff (sub_ne_zero.2 hc1)).1
      hsmall)
  filter_upwards [hc] with n hn
  rw [hn, one_mul]

/-! ### Solutions close to all orders -/

/-- If `‖ρ‖ ^ 2 ≤ ‖g₀‖` and `g n = g₀ + O(n⁻¹)`, then for some `p` the bound
`‖ρ‖² (n / (n + 1))^p ≤ ‖g n‖` holds for large `n`. -/
private lemma exists_eventually_le_norm {g : ℕ → ℂ} {g₀ ρ : ℂ}
    (hg : (fun n ↦ g n - g₀) =O[atTop] fun n : ℕ ↦ (n : ℂ)⁻¹) (hle : ‖ρ‖ ^ 2 ≤ ‖g₀‖) :
    ∃ p : ℕ, ∀ᶠ n : ℕ in atTop, ‖ρ‖ ^ 2 * ((n : ℝ) / (n + 1)) ^ p ≤ ‖g n‖ := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · exact ⟨0, .of_forall fun n ↦ by simp⟩
  obtain ⟨C, hC⟩ := hg.bound
  have hg0 : 0 < ‖g₀‖ := (by positivity : 0 < ‖ρ‖ ^ 2).trans_le hle
  set c := C / ‖g₀‖
  have hc : C = ‖g₀‖ * c := by simp only [c]; field_simp
  set p := ⌈2 * c⌉₊
  have hp : 2 * c ≤ p := Nat.le_ceil _
  refine ⟨p, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * c)] with n hn hn1 hnc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [norm_inv, Complex.norm_natCast, hc] at hn
  -- `(n / (n + 1))^p ≤ 1 / (1 + p / n) ≤ 1 - c / n`
  have hbern : ((n : ℝ) / (n + 1)) ^ p ≤ 1 - c * (n : ℝ)⁻¹ := by
    have h1 : 1 + (p : ℝ) * (n : ℝ)⁻¹ ≤ (1 + (n : ℝ)⁻¹) ^ p :=
      one_add_mul_le_pow (by linarith [inv_pos.2 hn0]) p
    have h2 : ((n : ℝ) / (n + 1)) ^ p = ((1 + (n : ℝ)⁻¹) ^ p)⁻¹ := by
      rw [← inv_pow]
      congr 1
      field_simp
    have h3 : 0 < 1 + (p : ℝ) * (n : ℝ)⁻¹ := by positivity
    rw [h2]
    refine (inv_anti₀ h3 h1).trans ?_
    rw [inv_le_iff_one_le_mul₀ h3]
    have h4 : 0 ≤ ((p : ℝ) * (n - c) - c * n) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
      refine mul_nonneg ?_ (by positivity)
      nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    have h5 : (1 - c * (n : ℝ)⁻¹) * (1 + (p : ℝ) * (n : ℝ)⁻¹) =
        1 + ((p : ℝ) * (n - c) - c * n) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
      field_simp
      ring
    linarith
  calc ‖ρ‖ ^ 2 * ((n : ℝ) / (n + 1)) ^ p ≤ ‖g₀‖ * (1 - c * (n : ℝ)⁻¹) :=
        mul_le_mul hle hbern (by positivity) hg0.le
    _ = ‖g₀‖ - ‖g₀‖ * c * (n : ℝ)⁻¹ := by ring
    _ ≤ ‖g n‖ := by
        have := norm_sub_norm_le g₀ (g₀ - g n)
        rw [sub_sub_cancel, norm_sub_rev] at this
        linarith

/-- The shift `n ↦ n + 1` keeps the bound `O(Rⁿ n^b)`. -/
private lemma isBigO_comp_add_one {v : ℕ → ℂ} {R b : ℝ}
    (hv : v =O[atTop] fun n : ℕ ↦ R ^ n * (n : ℝ) ^ b) :
    (fun n ↦ v (n + 1)) =O[atTop] fun n : ℕ ↦ R ^ n * (n : ℝ) ^ b := by
  refine (hv.comp_tendsto (tendsto_add_atTop_nat 1)).trans (IsBigO.of_bound (|R| * 2 ^ |b|) ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h2 : (((n + 1 : ℕ) : ℝ) / n) ^ b ≤ 2 ^ |b| := by
    refine Real.rpow_le_rpow_abs (by positivity) ?_ ?_ b
    · rw [div_le_iff₀ hn0]; push_cast; linarith
    · rw [inv_div, div_le_iff₀ (by positivity)]; push_cast; linarith
  have h3 : ((n + 1 : ℕ) : ℝ) ^ b = (((n + 1 : ℕ) : ℝ) / n) ^ b * (n : ℝ) ^ b := by
    rw [← Real.mul_rpow (by positivity) hn0.le, div_mul_cancel₀ _ hn0.ne']
  simp only [Function.comp_apply, norm_mul, norm_pow, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ b),
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ b), h3, pow_succ]
  calc |R| ^ n * |R| * ((((n + 1 : ℕ) : ℝ) / n) ^ b * (n : ℝ) ^ b)
      ≤ |R| ^ n * |R| * (2 ^ |b| * (n : ℝ) ^ b) := by gcongr
    _ = _ := by ring

/-- If `C (n + 1) = g n * C n` and `‖g n‖ ≥ R² (n / (n + 1))^p` for large `n`, then `‖C n‖` is
eventually zero or at least of the order `R^{2n} n^{-p}`. -/
private lemma eventually_eq_zero_of_isLittleO {g C : ℕ → ℂ} {R : ℝ} {p : ℕ}
    (hgp : ∀ᶠ n : ℕ in atTop, R ^ 2 * ((n : ℝ) / (n + 1)) ^ p ≤ ‖g n‖)
    (hrec : ∀ᶠ n in atTop, C (n + 1) = g n * C n)
    (hCo : C =o[atTop] fun n : ℕ ↦ (R ^ 2) ^ n * ((n : ℝ) ^ p)⁻¹) :
    ∀ᶠ n in atTop, C n = 0 := by
  rcases eq_or_ne R 0 with rfl | hR
  · refine isLittleO_zero_right_iff.1 (hCo.congr' .rfl ?_)
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [hn]
  set ψ : ℕ → ℝ := fun n ↦ (R ^ 2) ^ n * ((n : ℝ) ^ p)⁻¹ with hψ_def
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hrec.and (hgp.and (eventually_ge_atTop 1)))
  have hψ0 (n : ℕ) (hn : n₁ ≤ n) : 0 < ψ n := by
    have hn1 : (0 : ℝ) < n := by exact_mod_cast (hn₁ n hn).2.2
    positivity
  -- `‖C m‖ / ψ m` does not decrease
  have hstep (n : ℕ) (hn : n₁ ≤ n) (A : ℝ) (hA : 0 ≤ A) (h : A * ψ n ≤ ‖C n‖) :
      A * ψ (n + 1) ≤ ‖C (n + 1)‖ := by
    have hn1 : (0 : ℝ) < n := by exact_mod_cast (hn₁ n hn).2.2
    rw [(hn₁ n hn).1, norm_mul]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul (hn₁ n hn).2.1 h (mul_nonneg hA (hψ0 n hn).le) (norm_nonneg _))
    simp only [hψ_def]
    push_cast
    rw [div_pow]
    field_simp
    ring
  refine eventually_atTop.2 ⟨n₁, fun n hn ↦ ?_⟩
  by_contra hne
  have hA : 0 < ‖C n‖ / ψ n := div_pos (norm_pos_iff.2 hne) (hψ0 n hn)
  -- otherwise `ψ = O(C)`, against `C = o(ψ)`
  have hO : ψ =O[atTop] C := by
    refine IsBigO.of_bound (‖C n‖ / ψ n)⁻¹ ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [Real.norm_of_nonneg (hψ0 m (hn.trans hm)).le, inv_mul_eq_div, le_div_iff₀' hA]
    induction m, hm using Nat.le_induction with
    | base => exact (div_mul_cancel₀ _ (hψ0 n hn).ne').le
    | succ m hm ih => exact hstep m (hn.trans hm) _ hA.le ih
  refine isLittleO_irrefl ?_ (hO.trans_isLittleO hCo)
  exact (eventually_ge_atTop n₁).frequently.mono fun m hm ↦ (hψ0 m hm).ne'

/-- **Solutions that are close enough agree.** Let `‖g n‖ ≥ ‖ρ‖² (n / (n + 1))^p` for large `n`, and
let `w` and `w'` be solutions for large `n` with `w ∼ ρⁿ n^α` and `w' - w = O(|ρ|ⁿ n^{Re α - N})`,
where `N ≠ 0` and `2 Re α + p < N`. Then `w' = w` for large `n`: the Casoratian of `w` and `w' - w`
is `O(|ρ|^{2n} n^{2 Re α - N})`, and unless it vanishes it is at least of the order
`|ρ|^{2n} n^{-p}`. -/
private lemma eventuallyEq_of_isBigO_sub {f g w w' : ℕ → ℂ} {ρ α : ℂ} {p N : ℕ}
    (hgp : ∀ᶠ n : ℕ in atTop, ‖ρ‖ ^ 2 * ((n : ℝ) / (n + 1)) ^ p ≤ ‖g n‖)
    (hw : ∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0)
    (hw' : ∀ᶠ n in atTop, w' (n + 2) + f n * w' (n + 1) + g n * w' n = 0)
    (hwe : w ~[atTop] fun n : ℕ ↦ ρ ^ n * (n : ℂ) ^ α) (hN0 : N ≠ 0)
    (hN : 2 * α.re + p < N)
    (hd : (fun n ↦ w' n - w n) =O[atTop] fun n ↦ ‖ρ‖ ^ n * (n : ℝ) ^ (α.re - N)) :
    w' =ᶠ[atTop] w := by
  set d : ℕ → ℂ := fun n ↦ w' n - w n with hd_def
  rcases eq_or_ne ρ 0 with rfl | hρ
  · have hd0 : d =ᶠ[atTop] 0 := by
      refine isBigO_zero_right_iff.1 (hd.congr' .rfl ?_)
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp [hn]
    filter_upwards [hd0] with n hn using sub_eq_zero.1 hn
  have hdsol : ∀ᶠ n in atTop, d (n + 2) + f n * d (n + 1) + g n * d n = 0 := by
    filter_upwards [hw, hw'] with n h h'
    simp only [hd_def]
    linear_combination h' - h
  have hwO : w =O[atTop] fun n : ℕ ↦ ‖ρ‖ ^ n * (n : ℝ) ^ α.re := by
    refine hwe.isBigO.norm_right.congr' .rfl ?_
    filter_upwards [eventually_ne_atTop 0] with n hn using norm_pow_mul_cpow ρ α hn
  set C : ℕ → ℂ := fun n ↦ w n * d (n + 1) - w (n + 1) * d n
  -- the Casoratian is `o(|ρ|^{2n} n^{-p})`
  have hCo : C =o[atTop] fun n : ℕ ↦ (‖ρ‖ ^ 2) ^ n * ((n : ℝ) ^ p)⁻¹ := by
    have hCO : C =O[atTop] fun n : ℕ ↦ (‖ρ‖ ^ 2) ^ n * (n : ℝ) ^ (2 * α.re - N) := by
      refine ((hwO.mul (isBigO_comp_add_one hd)).sub
        ((isBigO_comp_add_one hwO).mul hd)).congr' .rfl ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [mul_mul_mul_comm, ← Real.rpow_add (by exact_mod_cast hn), ← pow_mul, mul_comm 2 n,
        pow_mul, sq]
      congr 2
      ring
    refine hCO.trans_isLittleO ((isBigO_refl _ _).mul_isLittleO ?_)
    have h1 := (isLittleO_rpow_rpow_atTop (show 2 * α.re - N < -(p : ℝ) by linarith)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact h1.congr_right fun n ↦ by simp
  have hCzero : ∀ᶠ n in atTop, C n = 0 := eventually_eq_zero_of_isLittleO hgp
    (by filter_upwards [hw, hdsol] with n h h' using casoratian_add_one_of_difference_eq_zero h h')
    hCo
  -- so `w' - w` is a multiple of `w`, and it is `o(w)`
  have hw0 : ∀ᶠ n in atTop, w n ≠ 0 := hwe.eventually_ne_zero (eventually_pow_mul_cpow_ne_zero α hρ)
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_mul_of_casoratian hw0 hCzero
  have hdo : d =o[atTop] w := (hd.trans_isLittleO (isLittleO_norm_pow_mul_rpow_pow_mul_cpow ρ
    (sub_lt_self _ (by positivity)))).trans_isBigO hwe.symm.isBigO
  obtain rfl : c = 0 := by
    by_contra hc0
    exact isLittleO_irrefl hw0.frequently
      ((isLittleO_const_mul_left_iff hc0).1 (hdo.congr' hc .rfl))
  filter_upwards [hc] with n hn
  simpa [hd_def, sub_eq_zero] using hn

/-! ### Existence -/

/-- For `M ≥ 1` and `a₀ = 1`, the truncation `ρⁿ n^α ∑_{s < M} aₛ n⁻ˢ` is eventually between
half and twice `|ρ|ⁿ n^{Re α}` in norm. -/
private lemma eventually_norm_formalDifferenceSolution {a : ℕ → ℂ} (ha : a 0 = 1) (ρ α : ℂ)
    {M : ℕ} (hM : 1 ≤ M) : ∀ᶠ k : ℕ in atTop,
      ‖ρ‖ ^ k * (k : ℝ) ^ α.re / 2 ≤ ‖formalDifferenceSolution a ρ α M k‖ ∧
        ‖formalDifferenceSolution a ρ α M k‖ ≤ 2 * (‖ρ‖ ^ k * (k : ℝ) ^ α.re) := by
  filter_upwards [(isEquivalent_formalDifferenceSolution ha ρ α hM).isLittleO.bound
    (by norm_num : (0 : ℝ) < 1 / 2), eventually_ne_atTop 0] with k hk hk0
  rw [Pi.sub_apply] at hk
  rw [← norm_pow_mul_cpow ρ α hk0]
  have h₁ := norm_sub_norm_le (ρ ^ k * (k : ℂ) ^ α) (formalDifferenceSolution a ρ α M k)
  have h₂ := norm_le_norm_add_norm_sub' (formalDifferenceSolution a ρ α M k) (ρ ^ k * (k : ℂ) ^ α)
  rw [norm_sub_rev] at h₁
  constructor <;> linarith [norm_nonneg (ρ ^ k * (k : ℂ) ^ α)]

/-- **A solution to a given order.** Let `‖g n‖ ≥ ‖ρ‖² (n / (n + 1))^p` for large `n`. For every
`N`, there is a solution for large `n` whose difference from each truncation
`ρⁿ n^α ∑_{s < N'} aₛ n⁻ˢ` with `N' ≤ N` is `O(|ρ|ⁿ n^{Re α - N'})`. -/
private theorem exists_eventually_solution_isBigO {f g fs gs : ℕ → ℂ} {ρ α : ℂ}
    (hf : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) fs f)
    (hg : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) gs g)
    (hρ : ρ ^ 2 + fs 0 * ρ + gs 0 = 0) (hα : α * (fs 0 * ρ + 2 * gs 0) = fs 1 * ρ + gs 1)
    (hρ₀ : fs 0 + 2 * ρ ≠ 0) {p : ℕ}
    (hgp : ∀ᶠ n : ℕ in atTop, ‖ρ‖ ^ 2 * ((n : ℝ) / (n + 1)) ^ p ≤ ‖g n‖) (N : ℕ) :
    ∃ w : ℕ → ℂ, (∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0) ∧
      ∀ N' ≤ N, (fun n ↦ w n - formalDifferenceSolution (differenceCoeff fs gs ρ α) ρ α N' n)
        =O[atTop] fun n ↦ ‖ρ‖ ^ n * (n : ℝ) ^ (α.re - N') := by
  set a := differenceCoeff fs gs ρ α
  rcases eq_or_ne ρ 0 with rfl | hρ1
  · -- for `ρ = 0` the truncations vanish for `n ≠ 0`
    refine ⟨0, .of_forall fun n ↦ by simp, fun N' _ ↦ (isBigO_zero _ _).congr' ?_ .rfl⟩
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [formalDifferenceSolution_def, hn]
  -- the comparison function `u` is the truncation after `M` terms
  set P : ℝ := 3 * |α.re| + p + 1 with hP
  set M := N + ⌈α.re + P⌉₊ + 1
  have hM : α.re + P + 1 + N ≤ M := by
    have := Nat.le_ceil (α.re + P)
    simp only [M]
    push_cast
    linarith
  obtain ⟨u, hu_def⟩ : ∃ u, u = formalDifferenceSolution a ρ α M := ⟨_, rfl⟩
  -- its residual is `O(|ρ|ⁿ n^{Re α - M - 1})`
  have hres := isBigO_formalDifferenceSolution_residual (a := a) (N := M) hρ hα
    (fun s _ ↦ mul_differenceCoeff (mul_ne_zero hρ1 hρ₀) α s)
    (by simpa [inv_pow] using hf.isBigO (M + 1))
    (by simpa [inv_pow] using hg.isBigO (M + 1))
  rw [← hu_def] at hres
  obtain ⟨Cr, hCr⟩ := hres.bound
  have hU := eventually_norm_formalDifferenceSolution (differenceCoeff_zero fs gs ρ α) ρ α
    (show 1 ≤ M by omega)
  rw [← hu_def] at hU
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hCr.and (hU.and hgp))
  obtain ⟨w, hrec, D, hD⟩ := exists_solution_of_tail_bounds (n₁ := n₁) hP
    (fun k hk ↦ (hn₁ k hk.le).2.1) (fun k hk ↦ (hn₁ k hk.le).2.2)
    (t := α.re - ((M : ℝ) + 1)) (C := Cr) fun k hk ↦ by
      simpa [abs_of_nonneg (Real.rpow_nonneg k.cast_nonneg _)] using (hn₁ k hk.le).1
  refine ⟨w, eventually_atTop.2 ⟨n₁ + 2, fun k hk ↦ hrec k (by omega)⟩, fun N' hN' ↦ ?_⟩
  -- `w - u` is `O(|ρ|ⁿ n^{Re α - N})`, and so is `u` minus each shorter truncation
  have hwu : (fun n ↦ w n - u n) =O[atTop] fun n ↦ ‖ρ‖ ^ n * (n : ℝ) ^ (α.re - N') := by
    refine IsBigO.of_bound |D| ?_
    filter_upwards [eventually_gt_atTop (n₁ + 1)] with k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hN'N : (N' : ℝ) ≤ N := by exact_mod_cast hN'
    rw [Real.norm_of_nonneg (by positivity)]
    refine (hD k hk).trans ((mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)).trans ?_)
    gcongr
    linarith
  have hut := isBigO_formalDifferenceSolution_sub a ρ α (show N' ≤ M by omega)
  rw [← hu_def] at hut
  exact (hwu.add hut).congr_left fun n ↦ by ring

/-- **Solutions of a difference equation for large `n`, for a root of at most the modulus of the
other root** (DLMF 2.9.8). Let `f n ∼ ∑ fₛ n⁻ˢ` and `g n ∼ ∑ gₛ n⁻ˢ`, let `ρ` be a simple root of
 `ρ² + f₀ ρ + g₀ = 0` (DLMF 2.9.5) with `‖ρ‖ ^ 2 ≤ ‖g₀‖`, that is, of modulus at most that of the
other root `g₀ / ρ`, and let `α` satisfy DLMF 2.9.6. Then there is a solution of
`w (n + 2) + f n * w (n + 1) + g n * w n = 0` for large `n` with the expansion
`w n ∼ ρⁿ n^α ∑ aₛ n⁻ˢ`, the coefficients `aₛ` being those of DLMF 2.9.7
(`TauCeti.differenceCoeff`). If `‖ρ‖ ^ 2 < ‖g₀‖`, it is unique for large `n` by
`TauCeti.difference_solution_unique_of_norm_sq_lt`. -/
private theorem exists_eventually_difference_solution_of_norm_sq_le {f g fs gs : ℕ → ℂ} {ρ α : ℂ}
    (hf : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) fs f)
    (hg : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) gs g)
    (hρ : ρ ^ 2 + fs 0 * ρ + gs 0 = 0) (hα : α * (fs 0 * ρ + 2 * gs 0) = fs 1 * ρ + gs 1)
    (hρ₀ : fs 0 + 2 * ρ ≠ 0) (hle : ‖ρ‖ ^ 2 ≤ ‖gs 0‖) :
    ∃ w : ℕ → ℂ, (∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0) ∧
      HasAsymptoticExpansion atTop (fun s (n : ℕ) ↦ ρ ^ n * (n : ℂ) ^ α * (n : ℂ)⁻¹ ^ s)
        (differenceCoeff fs gs ρ α) w := by
  obtain ⟨p, hgp⟩ := exists_eventually_le_norm (by simpa using hg.isBigO 1) hle
  have hex := exists_eventually_solution_isBigO hf hg hρ hα hρ₀ hgp
  -- the solution to a high order `N₀` has the whole expansion
  set N₀ := ⌈2 * α.re + p⌉₊ + 1
  have hN₀ : 2 * α.re + p < N₀ := by
    have := Nat.le_ceil (2 * α.re + p)
    simp only [N₀]
    push_cast
    linarith
  obtain ⟨w, hw, hwN⟩ := hex N₀
  have hwe := isEquivalent_of_isBigO_sub_formalDifferenceSolution_one
    (differenceCoeff_zero fs gs ρ α) (by simpa using hwN 1 (by omega))
  refine ⟨w, hw, hasAsymptoticExpansion_of_isBigO_sub_formalDifferenceSolution fun N ↦ ?_⟩
  rcases le_total N N₀ with hN | hN
  · exact hwN N hN
  obtain ⟨w', hw', hw'N⟩ := hex N
  have heq : w' =ᶠ[atTop] w := eventuallyEq_of_isBigO_sub hgp hw hw' hwe (by omega) hN₀
    (((hw'N N₀ hN).sub (hwN N₀ le_rfl)).congr_left fun n ↦ by ring)
  exact (hw'N N le_rfl).congr' (heq.mono fun n hn ↦ by simp only [hn]) .rfl

/-- **Solutions of a difference equation for large `n`, for distinct characteristic roots** (DLMF
2.9.8). Let `f n ∼ ∑ fₛ n⁻ˢ` and `g n ∼ ∑ gₛ n⁻ˢ`, let `ρ` be a simple root of
`ρ² + f₀ ρ + g₀ = 0` (DLMF 2.9.5), and let `α` satisfy DLMF 2.9.6. Then there is a solution of
`w (n + 2) + f n * w (n + 1) + g n * w n = 0` for large `n` with the expansion
`w n ∼ ρⁿ n^α ∑ aₛ n⁻ˢ`, the coefficients `aₛ` being those of DLMF 2.9.7
(`TauCeti.differenceCoeff`). -/
theorem exists_eventually_difference_solution {f g fs gs : ℕ → ℂ} {ρ α : ℂ}
    (hf : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) fs f)
    (hg : HasAsymptoticExpansion atTop (fun q (n : ℕ) ↦ (n : ℂ)⁻¹ ^ q) gs g)
    (hρ : ρ ^ 2 + fs 0 * ρ + gs 0 = 0) (hα : α * (fs 0 * ρ + 2 * gs 0) = fs 1 * ρ + gs 1)
    (hρ₀ : fs 0 + 2 * ρ ≠ 0) :
    ∃ w : ℕ → ℂ, (∀ᶠ n in atTop, w (n + 2) + f n * w (n + 1) + g n * w n = 0) ∧
      HasAsymptoticExpansion atTop (fun s (n : ℕ) ↦ ρ ^ n * (n : ℂ) ^ α * (n : ℂ)⁻¹ ^ s)
        (differenceCoeff fs gs ρ α) w := by
  rcases le_or_gt (‖ρ‖ ^ 2) ‖gs 0‖ with h | h
  · exact exists_eventually_difference_solution_of_norm_sq_le hf hg hρ hα hρ₀ h
  · exact exists_eventually_difference_solution_of_norm_sq_gt hf hg hρ hα h

end TauCeti
