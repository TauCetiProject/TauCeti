/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Convergence of one- and two-variable Euler recursions

Let `U` and `W` be bounded operators on a normed space. A formal power series solution
`F(x) = ∑ fₙ xⁿ` of the first-order system

`x F'(x) = (U + x / (1 - x) W) F(x)`

has coefficients satisfying `n fₙ = U fₙ + ∑_{i < n} W fᵢ`. We prove that every such series
converges absolutely for `|x| < 1`. Similarly, a formal solution `F(x, y) = ∑ fₙₘ xⁿ yᵐ` of

`(x ∂ₓ + y ∂_y) F = (U + x / (1 - x) V + y / (1 - y) W + x y / (1 - x y) Z) F`

converges absolutely on the bidisk `|x| < 1`, `|y| < 1`. The poles at `x = 1`, `y = 1` and
`x y = 1` are the collisions `z₂ = z₁`, `z₃ = z₂` and `z₃ = z₁` in the coordinates `x = z₂ / z₁`,
`y = z₃ / z₂`.

The operators need not commute, the space need not be complete or finite-dimensional, and no
condition is imposed on the spectrum of `U`: the recursion may be resonant.

## Main results

* `TauCeti.summable_mul_pow_of_natCast_mul_le_sum_range`: if `u ≥ 0` and `n uₙ ≤ B ∑_{i ≤ n} uᵢ`
  eventually, then `∑ uₙ qⁿ` converges for `|q| < 1`.
* `TauCeti.summable_mul_pow_mul_pow_of_natCast_mul_le_sum_range_sup'`: the analogue for double
  series, in which `uₖ` is the maximum of the coefficients of total degree `k`.
* `TauCeti.summable_norm_mul_pow_of_euler_recursion`: convergence on the unit disk for the
  one-variable recursion.
* `TauCeti.summable_norm_mul_pow_mul_pow_of_euler_recursion`: convergence on the unit bidisk for
  the two-variable recursion.

## Implementation notes

If `Sₙ = ∑_{i ≤ n} uᵢ`, the hypothesis `n uₙ ≤ B Sₙ` gives `(1 - B / n) Sₙ ≤ Sₙ₋₁`, so the ratio
test applies to `∑ Sₙ qⁿ`. In two variables, taking maxima rather than sums along the diagonals of
fixed total degree keeps the constant `B` independent of the degree, since each sum in the
recursion meets every diagonal at most once.

For scalar second-order equations with arbitrary convergent coefficients, see
`TauCeti.le_radius_ofScalars_of_regularSingular`.

## References

* K. Morrison, `fusion-implies-pivotal` (Lean formalization), files `SeriesMajorant.lean`,
  `RecursionConvergence.lean`, `BivariateMajorant.lean` and `BivariateRecursion.lean`, from which
  the statements and proofs are adapted.
-/

public section

open Filter Finset Finset.HasAntidiagonal

namespace TauCeti

/-! ### Majorants by partial sums -/

/-- If a nonnegative sequence satisfies `n uₙ ≤ B ∑_{i ≤ n} uᵢ` for all large `n`, then
`∑ uₙ qⁿ` converges for `|q| < 1`. -/
theorem summable_mul_pow_of_natCast_mul_le_sum_range {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {B : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, n * u n ≤ B * ∑ i ∈ range (n + 1), u i) {q : ℝ} (hq : |q| < 1) :
    Summable fun n ↦ u n * q ^ n := by
  let S (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), u i
  have hS (n : ℕ) : 0 ≤ S n := sum_nonneg fun i _ ↦ hu i
  obtain ⟨r, hqr, hr⟩ := exists_between hq
  have hr₀ : 0 ≤ r := (abs_nonneg q).trans hqr.le
  obtain ⟨k, hk⟩ := exists_nat_gt (r * B / (r - |q|))
  -- The ratio test applies to the series of partial sums.
  have hsum : Summable fun n ↦ S n * |q| ^ n := by
    apply summable_of_ratio_norm_eventually_le hr
    filter_upwards [eventually_ge_atTop k, (tendsto_add_atTop_nat 1).eventually h] with n hn hbound
    have hlarge : r * B ≤ (r - |q|) * (n + 1 : ℕ) := by
      rw [mul_comm (r - |q|), ← div_le_iff₀ (sub_pos.mpr hqr)]
      exact hk.le.trans (by exact_mod_cast hn.trans n.le_succ)
    have hterm : r * u (n + 1) ≤ (r - |q|) * S (n + 1) := by
      refine le_of_mul_le_mul_left ?_ (show 0 < ((n + 1 : ℕ) : ℝ) by positivity)
      have h₁ : r * ((n + 1 : ℕ) * u (n + 1)) ≤ r * (B * S (n + 1)) :=
        mul_le_mul_of_nonneg_left hbound hr₀
      have h₂ := mul_le_mul_of_nonneg_right hlarge (hS (n + 1))
      linarith only [h₁, h₂]
    have hstep : S (n + 1) * |q| ≤ r * S n := by
      have hsucc : S (n + 1) = S n + u (n + 1) := sum_range_succ u (n + 1)
      rw [hsucc] at hterm ⊢
      linarith only [hterm]
    rw [Real.norm_of_nonneg (mul_nonneg (hS _) (by positivity)),
      Real.norm_of_nonneg (mul_nonneg (hS _) (by positivity)), pow_succ', ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hstep (by positivity)
  refine hsum.of_norm_bounded fun n ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (hu n), norm_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (single_le_sum (fun i _ ↦ hu i) (self_mem_range_succ n)) (by positivity)

/-- Let `f` be a nonnegative double sequence and let `uₖ` be the maximum of its terms of total
degree `k`. If `(i + j) f (i, j) ≤ B ∑_{k ≤ i + j} uₖ` for all `i` and `j`, then
`∑ f (i, j) xⁱ yʲ` converges for `|x| < 1` and `|y| < 1`. -/
theorem summable_mul_pow_mul_pow_of_natCast_mul_le_sum_range_sup' {f : ℕ × ℕ → ℝ}
    (hf : ∀ p, 0 ≤ f p) {B : ℝ}
    (h : ∀ p : ℕ × ℕ, (p.1 + p.2 : ℕ) * f p ≤
      B * ∑ k ∈ range (p.1 + p.2 + 1), (antidiagonal k).sup' (nonempty_antidiagonal k) f)
    {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    Summable fun p : ℕ × ℕ ↦ f p * (x ^ p.1 * y ^ p.2) := by
  let u (k : ℕ) : ℝ := (antidiagonal k).sup' (nonempty_antidiagonal k) f
  have hle (p : ℕ × ℕ) : f p ≤ u (p.1 + p.2) := le_sup' f (mem_antidiagonal.mpr rfl)
  have hu (k : ℕ) : 0 ≤ u k := (hf (0, k)).trans (by simpa using hle (0, k))
  obtain ⟨r, hxyr, hr⟩ := exists_between (max_lt hx hy)
  have hxr : |x| < r := (le_max_left _ _).trans_lt hxyr
  have hyr : |y| < r := (le_max_right _ _).trans_lt hxyr
  have hr₀ : 0 < r := (abs_nonneg x).trans_lt hxr
  have hsum : Summable fun n ↦ u n * r ^ n := by
    refine summable_mul_pow_of_natCast_mul_le_sum_range hu (B := B) (.of_forall fun n ↦ ?_)
      (by rwa [abs_of_pos hr₀])
    obtain ⟨p, hp, hpn⟩ := exists_mem_eq_sup' (nonempty_antidiagonal n) f
    have hbound := h p
    rw [mem_antidiagonal.mp hp, ← hpn] at hbound
    exact hbound
  refine Summable.of_norm (summable_norm_of_norm_le_mul_pow_mul_pow
    (C := ∑' n, u n * r ^ n) (r := |x| / r) (s := |y| / r) (by positivity)
    ((div_lt_one hr₀).mpr hxr) (by positivity) ((div_lt_one hr₀).mpr hyr) fun i j ↦ ?_)
  have hcoeff : f (i, j) * r ^ (i + j) ≤ ∑' n, u n * r ^ n :=
    (mul_le_mul_of_nonneg_right (hle (i, j)) (by positivity)).trans
      (hsum.le_tsum (i + j) fun n _ ↦ mul_nonneg (hu n) (by positivity))
  calc
    ‖f (i, j) * (x ^ i * y ^ j)‖ = f (i, j) * r ^ (i + j) * ((|x| / r) ^ i * (|y| / r) ^ j) := by
      rw [norm_mul, Real.norm_of_nonneg (hf _), norm_mul, norm_pow, norm_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, div_pow, div_pow, pow_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity)

/-! ### Euler recursions -/

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A sum of values of `W` is bounded by `‖W‖` times a partial sum of `u`, if its terms are
bounded by distinct terms of that partial sum. -/
private theorem norm_sum_apply_le_opNorm_mul_sum_range {W : E →L[𝕜] E} {g : ℕ → E} {u : ℕ → ℝ}
    (hu : ∀ i, 0 ≤ u i) {k n : ℕ} {d : ℕ → ℕ} (hd : Set.InjOn d (range k))
    (hdn : ∀ i < k, d i ≤ n) (hg : ∀ i, ‖g i‖ ≤ u (d i)) :
    ‖∑ i ∈ range k, W (g i)‖ ≤ ‖W‖ * ∑ i ∈ range (n + 1), u i := by
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum_of_injOn d hd ?_ (fun i _ ↦ W.le_opNorm_of_le (hg i))
    fun i _ _ ↦ mul_nonneg (norm_nonneg _) (hu i)
  exact image_subset_iff.mpr fun i hi ↦ mem_range_succ_iff.mpr (hdn i (mem_range.mp hi))

/-- **Convergence of the one-variable Euler recursion.** If
`n fₙ = U fₙ + ∑_{i < n} W fᵢ` for bounded operators `U` and `W`, then `∑ fₙ qⁿ` converges
absolutely for `|q| < 1`. -/
theorem summable_norm_mul_pow_of_euler_recursion {f : ℕ → E} {U W : E →L[𝕜] E}
    (h : ∀ n : ℕ, (n : 𝕜) • f n = U (f n) + ∑ i ∈ range n, W (f i)) {q : ℝ} (hq : |q| < 1) :
    Summable fun n ↦ ‖f n‖ * q ^ n := by
  refine summable_mul_pow_of_natCast_mul_le_sum_range (fun n ↦ norm_nonneg (f n))
    (B := ‖U‖ + ‖W‖) (.of_forall fun n ↦ ?_) hq
  rw [← RCLike.norm_natCast (K := 𝕜), ← norm_smul, h, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (U.le_opNorm_of_le ?_) ?_)
  · exact single_le_sum (f := fun i ↦ ‖f i‖) (fun i _ ↦ norm_nonneg _) (self_mem_range_succ n)
  · exact norm_sum_apply_le_opNorm_mul_sum_range (fun i ↦ norm_nonneg (f i)) (d := id)
      Function.injective_id.injOn (fun i hi ↦ hi.le) fun i ↦ le_rfl

/-- **Convergence of the two-variable Euler recursion.** Suppose that
`(n + m) fₙₘ = U fₙₘ + ∑_{i < n} V fᵢₘ + ∑_{i < m} W fₙᵢ + ∑_{1 ≤ i ≤ min n m} Z fₙ₋ᵢ,ₘ₋ᵢ` for
bounded operators `U`, `V`, `W` and `Z`. Then `∑ fₙₘ xⁿ yᵐ` converges absolutely for `|x| < 1`
and `|y| < 1`. -/
theorem summable_norm_mul_pow_mul_pow_of_euler_recursion {f : ℕ × ℕ → E}
    {U V W Z : E →L[𝕜] E}
    (h : ∀ n m : ℕ, ((n + m : ℕ) : 𝕜) • f (n, m) =
      U (f (n, m)) + ∑ i ∈ range n, V (f (i, m)) + ∑ i ∈ range m, W (f (n, i)) +
        ∑ i ∈ range (min n m), Z (f (n - (i + 1), m - (i + 1))))
    {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖f p‖ * (x ^ p.1 * y ^ p.2) := by
  refine summable_mul_pow_mul_pow_of_natCast_mul_le_sum_range_sup' (fun p ↦ norm_nonneg (f p))
    (B := ‖U‖ + ‖V‖ + ‖W‖ + ‖Z‖) (fun ⟨n, m⟩ ↦ ?_) hx hy
  let u (k : ℕ) : ℝ := (antidiagonal k).sup' (nonempty_antidiagonal k) fun p ↦ ‖f p‖
  have hle (p : ℕ × ℕ) : ‖f p‖ ≤ u (p.1 + p.2) :=
    le_sup' (fun p ↦ ‖f p‖) (mem_antidiagonal.mpr rfl)
  have hu (k : ℕ) : 0 ≤ u k := (norm_nonneg (f (0, k))).trans (by simpa using hle (0, k))
  rw [← RCLike.norm_natCast (K := 𝕜), ← norm_smul, h, add_mul, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (U.le_opNorm_of_le ?_) ?_)) ?_)) ?_)
  · exact (hle (n, m)).trans (single_le_sum (fun i _ ↦ hu i) (self_mem_range_succ _))
  · exact norm_sum_apply_le_opNorm_mul_sum_range hu (d := fun i ↦ i + m)
      (fun i _ j _ hij ↦ by simpa using hij) (fun i hi ↦ by omega) fun i ↦ hle (i, m)
  · exact norm_sum_apply_le_opNorm_mul_sum_range hu (d := fun i ↦ n + i)
      (fun i _ j _ hij ↦ by simpa using hij) (fun i hi ↦ by omega) fun i ↦ hle (n, i)
  · refine norm_sum_apply_le_opNorm_mul_sum_range hu
      (d := fun i ↦ n - (i + 1) + (m - (i + 1))) (fun i hi j hj hij ↦ ?_) (fun i _ ↦ by omega)
      fun i ↦ hle (n - (i + 1), m - (i + 1))
    simp only [coe_range, Set.mem_Iio] at hi hj hij
    omega

end TauCeti
