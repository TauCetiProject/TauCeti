/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.NumericalAnalysis.Spectral.LegendreGalerkin
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.Analysis.OrthogonalPolynomials.MarkovStieltjes
import TauCeti.Analysis.SpecialFunctions.Jacobi.Sturm
import TauCeti.Analysis.SpecialFunctions.Jacobi.Zeros
import TauCeti.Analysis.Sobolev.Trace.Interval
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion

/-!
# Stability and quasi-optimality of Legendre–Gauss–Lobatto interpolation

Let `N = n + 1` and let `I_N u` be the interpolant of `u` at the `N + 1` Legendre–Gauss–Lobatto
nodes of `[-1, 1]`, a polynomial of degree at most `N`. This file proves, with a constant `C` that
does not depend on `N`, the stability of the interpolation in the energy

`E(v) = ∫ |v'|² dx + N² ∫ |v|² / (1 - x²) dx`, `E(I_N v) ≤ C E(v)`.

No boundary condition is imposed: if `v(1) ≠ 0` or `v(-1) ≠ 0`, the second integral is infinite.
Since `I_N` reproduces the polynomials of degree at most `N`, the interpolation error is
quasi-optimal, `E(I_N u - u) ≤ C E(p - u)` for every polynomial `p` of degree at most `N`. This
reduces error bounds for `I_N` to the approximation by any suitable polynomial.

## Main statements

* `TauCeti.arccos_lglNodes_castSucc_sub_arccos_lglNodes_succ_le`: consecutive nodes `cos θ` and
  `cos θ'` satisfy `|θ - θ'| ≤ 3 π / (N + 1 / 2)`.
* `TauCeti.exists_lglInterpolant_stability`: the stability of the interpolation.
* `TauCeti.exists_lglInterpolant_sub_le_eval_sub`: the quasi-optimality of the interpolation error.

## Proof outline

If `v(±1) = 0`, then `I_N v = (1 - X²) q` with `q` of degree at most `N - 2`. An inverse inequality
(`TauCeti.OrthogonalPolynomials.pairing_derivative_one_sub_X_sq_mul_le`) bounds `E(I_N v)` by a
multiple of `N² ∫ q² (1 - x²)`. The Gauss rule for the weight `1 - x²`, whose nodes are the interior
nodes `x_j`, integrates `q² (1 - x²)` exactly, so this integral is `∑ w_j (v(x_j) / (1 - x_j²))²`.

Each term is bounded by an integral of `v` over the two gaps next to `x_j`, with the pointwise
one-dimensional Sobolev inequality. This needs three facts, for which `x_j = cos θ_j`:
* the gaps in the angle are at most a multiple of `1 / N`, by Sturm's comparison theorem for the
  Jacobi equation (`Polynomial.exists_mem_Ioo_eval_cos_jacobi_eq_zero`);
* `sin θ_j` is at least a multiple of `1 / N`, by the Jacobi equation at `±1`
  (`TauCeti.OrthogonalPolynomials.inv_one_sub_zeros_jacobiMeasure_le`), so that `1 - x²` is at most
  a multiple of `1 - x_j²` on the two gaps;
* `w_j` is at most the mass of the two gaps, by the Markov–Stieltjes inequalities
  (`TauCeti.OrthogonalPolynomials.christoffelNumber_le_measureReal`).
Every point lies in at most two of the pairs of gaps, so the sum over `j` gives the bound.

## References

* J. Shen, T. Tang and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics 41, Springer, 2011, Theorem 3.44, p. 137, with its
  proof in §6.5, pp. 222–223, for the interpolation error in these norms.
* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, 4th ed., 1975, §6.3, for
  Sturm's comparison theorem and the zeros of the Jacobi polynomials.
-/

public section

open MeasureTheory Polynomial Real Set
open TauCeti.OrthogonalPolynomials
open scoped ENNReal NNReal

namespace TauCeti

/-! ### The spacing of the nodes -/

/-- Where `sin θ ≥ 1 / (n + 3 / 2)`, the coefficient of the normal form of the Jacobi equation for
`α = β = 1` in the angle is at least `(n + 3 / 2)² / 4`. -/
private theorem sq_div_two_le_of_one_div_le_sin {n : ℕ} {θ : ℝ}
    (hs : 1 / ((n : ℝ) + 3 / 2) ≤ sin θ) :
    (((n : ℝ) + 3 / 2) / 2) ^ 2 ≤ (n + (1 + 1 + 1) / 2) ^ 2 +
      (1 / 4 - 1 ^ 2) / (4 * sin (θ / 2) ^ 2) + (1 / 4 - 1 ^ 2) / (4 * cos (θ / 2) ^ 2) := by
  have hM : 0 < (n : ℝ) + 3 / 2 := by positivity
  have hs0 : 0 < sin θ := (one_div_pos.2 hM).trans_le hs
  have h2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hS : sin (θ / 2) ≠ 0 := fun h ↦ by simp [h2, h] at hs0
  have hC : cos (θ / 2) ≠ 0 := fun h ↦ by simp [h2, h] at hs0
  have hQ : ((n : ℝ) + (1 + 1 + 1) / 2) ^ 2 + (1 / 4 - 1 ^ 2) / (4 * sin (θ / 2) ^ 2) +
      (1 / 4 - 1 ^ 2) / (4 * cos (θ / 2) ^ 2) = (n + 3 / 2) ^ 2 - 3 / 4 * (1 / sin θ) ^ 2 := by
    rw [h2]
    field_simp
    linear_combination (-12) * sin_sq_add_cos_sq (θ / 2)
  have h4 : (1 / sin θ) ^ 2 ≤ ((n : ℝ) + 3 / 2) ^ 2 := by
    gcongr
    exact (one_div_le hs0 hM).2 hs
  rw [hQ]
  linarith

/-- **The gaps between the Legendre–Gauss–Lobatto nodes in the angle.** Two consecutive nodes
`cos θ` and `cos θ'` of degree `n + 1` satisfy `|θ - θ'| ≤ 3 π / (n + 3 / 2)`. The nodes increase,
so the angles decrease. -/
theorem arccos_lglNodes_castSucc_sub_arccos_lglNodes_succ_le (n : ℕ) (i : Fin (n + 1)) :
    arccos (lglNodes n i.castSucc) - arccos (lglNodes n i.succ) ≤ 3 * π / (n + 3 / 2) := by
  by_contra! hgap
  set M : ℝ := n + 3 / 2 with hM
  have hM0 : 0 < M := by positivity
  set a := arccos (lglNodes n i.succ) with ha
  set b := arccos (lglNodes n i.castSucc) with hb
  -- Shrink the gap `(a, b)` by `δ = π / (2 M)` on both sides, to stay away from `0` and `π`.
  set δ := π / (2 * M) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδM : 2 / π * δ = 1 / M := by rw [hδ]; field_simp
  have hgap' : 6 * δ < b - a := by convert hgap using 1; rw [hδ]; field_simp; norm_num
  have ha0 : 0 ≤ a := arccos_nonneg _
  have hbπ : b ≤ π := arccos_le_pi _
  have hsin {θ : ℝ} (hθ : θ ∈ Ioo (a + δ) (b - δ)) : 1 / M ≤ sin θ := by
    rw [← hδM]
    rcases le_total θ (π / 2) with h | h
    · exact (mul_le_mul_of_nonneg_left (by linarith [hθ.1]) (by positivity)).trans
        (mul_le_sin (by linarith [hθ.1]) h)
    · rw [← sin_pi_sub]
      exact (mul_le_mul_of_nonneg_left (by linarith [hθ.2]) (by positivity)).trans
        (mul_le_sin (by linarith [hθ.2]) (by linarith))
  obtain ⟨θ, hθ, h0⟩ := exists_mem_Ioo_eval_cos_jacobi_eq_zero 1 1 n (s := a + δ) (t := b - δ)
    (by linarith) (by linarith) (by linarith) fun θ hθ ↦ by
      have h3 : π / (b - δ - (a + δ)) < M / 2 := by
        rw [div_lt_iff₀ (by linarith)]
        have : M / 2 * (4 * δ) = π := by rw [hδ]; field_simp; norm_num
        nlinarith
      exact (pow_lt_pow_left₀ h3 (div_nonneg pi_nonneg (by linarith)) two_ne_zero).trans_le
        (sq_div_two_le_of_one_div_le_sin (hsin hθ))
  -- The zero of the Jacobi polynomial is a node strictly between two consecutive ones.
  have hJ := isOrthogonal_jacobi (α := 1) (β := 1) (by norm_num) (by norm_num)
  have hroot := (mem_roots (hJ.ne_zero n)).2 h0
  rw [hJ.roots_eq_map_zeros (isOrthogonalityMeasure_jacobiMeasure (by norm_num) (by norm_num)) n]
    at hroot
  obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 hroot
  rw [← lglNodes_succ_castSucc] at hk
  have hmono := lglNodes_strictMono n
  have hcos (j : Fin (n + 2)) : cos (arccos (lglNodes n j)) = lglNodes n j :=
    cos_arccos (lglNodes_mem_Icc n j).1 (lglNodes_mem_Icc n j).2
  have hlt : k.castSucc.succ < i.succ := hmono.lt_iff_lt.1 (by
    rw [hk, ← hcos i.succ, ← ha]
    exact cos_lt_cos_of_nonneg_of_le_pi ha0 (by linarith [hθ.2]) (by linarith [hθ.1]))
  have hgt : i.castSucc < k.castSucc.succ := hmono.lt_iff_lt.1 (by
    rw [hk, ← hcos i.castSucc, ← hb]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [hθ.1]) hbπ (by linarith [hθ.2]))
  rw [Fin.lt_def] at hlt hgt
  simp only [Fin.val_succ, Fin.val_castSucc] at hlt hgt
  omega

/-- The nodes as a sequence indexed by `ℕ`, constant from the last node on. -/
private noncomputable def node (n k : ℕ) : ℝ :=
  lglNodes n ⟨min k (n + 1), by omega⟩

/-- The sequence of the nodes is monotone. -/
private theorem node_monotone (n : ℕ) : Monotone (node n) := fun _ _ h ↦
  (lglNodes_strictMono n).monotone (Fin.le_def.2 (min_le_min_right _ h))

private theorem node_of_le {n k : ℕ} (hk : k ≤ n + 1) :
    node n k = lglNodes n ⟨k, by omega⟩ := by
  simp only [node, min_eq_left hk]

private theorem node_zero (n : ℕ) : node n 0 = -1 := by
  rw [node_of_le (Nat.zero_le _)]; exact lglNodes_zero n

private theorem node_last (n : ℕ) : node n (n + 1) = 1 := by
  rw [node_of_le le_rfl]; exact lglNodes_last n

private theorem node_add_one {n : ℕ} (j : Fin n) :
    node n (j + 1) = zeros (jacobiMeasure 1 1) n j := by
  rw [node_of_le (by omega), ← lglNodes_succ_castSucc]; rfl

private theorem node_mem_Icc (n k : ℕ) : node n k ∈ Icc (-1 : ℝ) 1 :=
  lglNodes_mem_Icc n _

private theorem node_lt_node {n k l : ℕ} (hkl : k < l) (hl : l ≤ n + 1) : node n k < node n l := by
  rw [node_of_le hl, node_of_le (by omega)]
  exact lglNodes_strictMono n (Fin.lt_def.2 hkl)

/-- An interior node `x` of degree `n + 1` satisfies `1 - x² ≥ 4 / (n + 3 / 2)²`. -/
private theorem four_div_sq_le_one_sub_zeros_sq (n : ℕ) (j : Fin n) :
    4 / ((n : ℝ) + 3 / 2) ^ 2 ≤ 1 - zeros (jacobiMeasure 1 1) n j ^ 2 := by
  set x := zeros (jacobiMeasure 1 1) n j with hx
  have hmem : x ∈ Ioo (-1 : ℝ) 1 := by
    rw [hx, ← node_add_one, ← node_zero n, ← node_last n]
    exact ⟨node_lt_node (by omega) (by omega), node_lt_node (by omega) le_rfl⟩
  have h1 : 0 < 1 - x := by linarith [hmem.2]
  have h2 : 0 < 1 + x := by linarith [hmem.1]
  have hl := inv_one_sub_zeros_jacobiMeasure_le (α := 1) (β := 1) (by norm_num) (by norm_num) n j
  have hr := inv_one_add_zeros_jacobiMeasure_le (α := 1) (β := 1) (by norm_num) (by norm_num) n j
  rw [← hx] at hl hr
  have hsq : 0 < 1 - x ^ 2 := by nlinarith
  have hinv : (1 - x ^ 2)⁻¹ = ((1 - x)⁻¹ + (1 + x)⁻¹) / 2 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
    field_simp
    ring
  have hle : (1 - x ^ 2)⁻¹ ≤ ((n : ℝ) + 3 / 2) ^ 2 / 4 := by rw [hinv]; linarith
  simpa using inv_anti₀ (inv_pos.2 hsq) hle

/-- The bound for the gaps in the angle, along the sequence of the nodes. -/
private theorem arccos_node_sub_arccos_node_le (n k : ℕ) :
    arccos (node n k) - arccos (node n (k + 1)) ≤ 3 * π / (n + 3 / 2) := by
  by_cases hk : k ≤ n
  · rw [node_of_le (by omega), node_of_le (by omega)]
    exact arccos_lglNodes_castSucc_sub_arccos_lglNodes_succ_le n ⟨k, by omega⟩
  · rw [show node n (k + 1) = node n k by simp only [node]; congr 2; omega, sub_self]
    positivity

/-- Along two neighbouring gaps the angles differ by at most `3 π / (n + 3 / 2)` from that of the
node in the middle. -/
private theorem abs_arccos_sub_arccos_node_le {n k : ℕ} {y : ℝ}
    (hy : y ∈ Icc (node n k) (node n (k + 2))) :
    |arccos y - arccos (node n (k + 1))| ≤ 3 * π / (n + 3 / 2) := by
  have h1 := arccos_node_sub_arccos_node_le n k
  have h2 := arccos_node_sub_arccos_node_le n (k + 1)
  have h3 := antitone_arccos hy.1
  have h4 := antitone_arccos hy.2
  rw [abs_le]
  constructor <;> linarith

/-- The square of the sine of the angle of a point of `[-1, 1]`. -/
private theorem sin_arccos_sq {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    sin (arccos y) ^ 2 = 1 - y ^ 2 := by
  rw [sin_sq, cos_arccos hy.1 hy.2]

/-- The sine of the angle of a point is nonnegative. -/
private theorem sin_arccos_nonneg (y : ℝ) : 0 ≤ sin (arccos y) :=
  sin_arccos y ▸ sqrt_nonneg _

/-- The sine grows by at most the factor `6` along the gaps next to an interior node. -/
private theorem sin_le_six_mul_sin_arccos_node {n : ℕ} (j : Fin n) {θ : ℝ}
    (hθ : |θ - arccos (node n (j + 1))| ≤ 3 * π / (n + 3 / 2)) :
    sin θ ≤ 6 * sin (arccos (node n (j + 1))) := by
  have : 0 < (n : ℝ) + 3 / 2 := by positivity
  have hs : 2 / ((n : ℝ) + 3 / 2) ≤ sin (arccos (node n (j + 1))) := by
    refine le_of_sq_le_sq ?_ (sin_arccos_nonneg _)
    rw [sin_arccos_sq (node_mem_Icc n _), node_add_one, div_pow]
    convert four_div_sq_le_one_sub_zeros_sq n j using 2
    norm_num
  have h1 := (le_abs_self _).trans ((abs_sin_sub_sin_le θ (arccos (node n (j + 1)))).trans hθ)
  have h2 : 3 * π / ((n : ℝ) + 3 / 2) = 3 * π / 2 * (2 / (n + 3 / 2)) := by field_simp
  have h3 : 3 * π / 2 * (2 / ((n : ℝ) + 3 / 2)) ≤ 5 * sin (arccos (node n (j + 1))) := by
    gcongr
    linarith [pi_lt_d4]
  linarith

/-- Next to an interior node `x` the weight `1 - y²` is at most `36 (1 - x²)`. -/
private theorem one_sub_sq_le {n : ℕ} (j : Fin n) {y : ℝ}
    (hy : y ∈ Icc (node n j) (node n (j + 2))) : 1 - y ^ 2 ≤ 36 * (1 - node n (j + 1) ^ 2) := by
  have hy' : y ∈ Icc (-1 : ℝ) 1 :=
    ⟨(node_mem_Icc n _).1.trans hy.1, hy.2.trans (node_mem_Icc n _).2⟩
  rw [← sin_arccos_sq hy', ← sin_arccos_sq (node_mem_Icc n (j + 1))]
  have := pow_le_pow_left₀ (sin_arccos_nonneg y)
    (sin_le_six_mul_sin_arccos_node j (abs_arccos_sub_arccos_node_le hy)) 2
  linarith

/-- The two gaps next to an interior node `x` have together at most the length
`36 π √(1 - x²) / (n + 3 / 2)`, stated here for the square, with `36² π² ≤ 13000`. -/
private theorem node_sub_node_sq_le {n : ℕ} (j : Fin n) :
    (node n (j + 2) - node n j) ^ 2 ≤
      13000 * (1 - node n (j + 1) ^ 2) / ((n : ℝ) + 3 / 2) ^ 2 := by
  set M : ℝ := n + 3 / 2
  have hM : 0 < M := by positivity
  have hab : node n j ≤ node n (j + 2) := node_monotone n (by omega)
  have h1 := abs_le.1 (abs_arccos_sub_arccos_node_le (left_mem_Icc.2 hab))
  have h2 := abs_le.1 (abs_arccos_sub_arccos_node_le (right_mem_Icc.2 hab))
  rw [← sin_arccos_sq (node_mem_Icc n (j + 1))]
  set s := sin (arccos (node n (j + 1)))
  set a := arccos (node n (j + 2)) with ha
  set b := arccos (node n j) with hb
  have ha0 : 0 ≤ a := arccos_nonneg _
  have hbπ : b ≤ π := arccos_le_pi _
  have hba : a ≤ b := antitone_arccos hab
  have hs0 : 0 ≤ s := sin_arccos_nonneg _
  have hdiff : node n (j + 2) - node n j = 2 * sin ((b + a) / 2) * sin ((b - a) / 2) := by
    have h := cos_sub_cos b a
    rw [ha, hb, cos_arccos (node_mem_Icc n _).1 (node_mem_Icc n _).2,
      cos_arccos (node_mem_Icc n _).1 (node_mem_Icc n _).2, ← ha, ← hb] at h
    linarith
  have hmid : sin ((b + a) / 2) ≤ 6 * s :=
    sin_le_six_mul_sin_arccos_node j (abs_le.2 ⟨by linarith, by linarith⟩)
  have hhalf : sin ((b - a) / 2) ≤ 3 * π / M := (sin_le (by linarith)).trans (by linarith)
  have hhalf0 : 0 ≤ sin ((b - a) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  calc _ ≤ (2 * (6 * s) * (3 * π / M)) ^ 2 := by
        refine pow_le_pow_left₀ (sub_nonneg.2 hab) ?_ 2
        rw [hdiff]
        gcongr
    _ = 1296 * π ^ 2 * s ^ 2 / M ^ 2 := by field_simp; ring
    _ ≤ _ := by
      gcongr
      nlinarith [pi_pos, pi_lt_d4]

/-! ### The Gauss quadrature of the squared interpolant -/

/-- The Christoffel number of an interior node `x` is at most `36 (1 - x²)` times the length of the
two neighbouring gaps. -/
private theorem christoffelNumber_le {n : ℕ} (j : Fin n) :
    christoffelNumber (jacobiMeasure 1 1) n j ≤
      36 * (1 - node n (j + 1) ^ 2) * (node n (j + 2) - node n j) := by
  have hμ := isOrthogonalityMeasure_jacobiMeasure (α := 1) (β := 1) (by norm_num) (by norm_num)
  have hσ : 0 ≤ 36 * (1 - node n (j + 1) ^ 2) := by
    have h := node_mem_Icc n (j + 1)
    nlinarith [h.1, h.2]
  have hab : node n j ≤ node n (j + 2) := node_monotone n (by omega)
  refine (christoffelNumber_le_measureReal hμ n j).trans
    (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hσ (sub_nonneg.2 hab)) ?_)
  calc jacobiMeasure 1 1 _ ≤ jacobiMeasure 1 1 (Ioo (node n j) (node n (j + 2))) := by
        refine measure_mono_ae ?_
        filter_upwards [ae_mem_Ioo_jacobiMeasure 1 1] with x hx hS
        constructor
        · rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
          · rw [h, node_zero]; exact hx.1
          · have := hS.1 ⟨j - 1, by omega⟩ (Fin.lt_def.2 (by simp only; omega))
            rwa [← node_add_one, Fin.val_mk, Nat.sub_add_cancel h] at this
        · by_cases h : (j : ℕ) + 1 < n
          · have := hS.2 ⟨j + 1, h⟩ (Fin.lt_def.2 (by simp only; omega))
            rwa [← node_add_one] at this
          · rw [show (j : ℕ) + 2 = n + 1 by omega, node_last]; exact hx.2
    _ = ∫⁻ x in Ioo (-1) 1, ENNReal.ofReal ((1 - x) ^ (1 : ℝ) * (1 + x) ^ (1 : ℝ)) *
          (Ioo (node n j) (node n (j + 2))).indicator 1 x := by
        rw [← lintegral_indicator_one measurableSet_Ioo, lintegral_jacobiMeasure]
    _ ≤ ∫⁻ x, (Ioo (node n j) (node n (j + 2))).indicator
          (fun _ ↦ ENNReal.ofReal (36 * (1 - node n (j + 1) ^ 2))) x := by
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x ↦ ?_)
        by_cases hx : x ∈ Ioo (node n j) (node n (j + 2))
        · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, mul_one, rpow_one, rpow_one]
          refine ENNReal.ofReal_le_ofReal ?_
          linarith [one_sub_sq_le j (Ioo_subset_Icc_self hx)]
        · simp [hx]
    _ = _ := by
        rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, ENNReal.ofReal_mul hσ]

/-- The pointwise inequality behind the bound for one node: here `σ = 1 - x²` at the node, `ρ` is
the weight `1 - y²` at a point `y` of the neighbouring gaps, `Δ` is their length, `w` is the
Christoffel number, and `V` and `D` are the squares of the function and of its derivative at `y`. -/
private theorem div_sq_mul_le {w σ ρ Δ M V D : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ)
    (hV : 0 ≤ V) (hD : 0 ≤ D) (hw : w ≤ 36 * σ * Δ) (hρσ : ρ ≤ 36 * σ)
    (hΔσ : Δ ^ 2 ≤ 13000 * σ / M ^ 2) :
    w / σ ^ 2 * (2 / Δ * (V + Δ ^ 2 * D)) ≤ 2592 * (ρ⁻¹ * V) + 936000 / M ^ 2 * D := by
  have hσ : 0 < σ := by linarith
  have h1 : σ⁻¹ ≤ 36 * ρ⁻¹ := by
    rwa [← div_eq_mul_inv, le_div_iff₀ hρ, inv_mul_le_iff₀ hσ, mul_comm]
  have h2 : Δ ^ 2 * σ⁻¹ ≤ 13000 / M ^ 2 := by
    rw [mul_inv_le_iff₀ hσ]
    exact hΔσ.trans_eq (by ring)
  calc w / σ ^ 2 * (2 / Δ * (V + Δ ^ 2 * D))
      ≤ 36 * σ * Δ / σ ^ 2 * (2 / Δ * (V + Δ ^ 2 * D)) := by gcongr
    _ = 72 * σ⁻¹ * V + 72 * (Δ ^ 2 * σ⁻¹) * D := by field_simp; ring
    _ ≤ 72 * (36 * ρ⁻¹) * V + 72 * (13000 / M ^ 2) * D := by gcongr
    _ = _ := by ring

/-- The bound for one node `x`: the term `w (v(x) / (1 - x²))²` of the quadrature sum is at most the
integral of `2592 v² / (1 - y²) + 936000 v'² / (n + 3 / 2)²` over the two neighbouring gaps. -/
private theorem ofReal_christoffelNumber_mul_sq_le {n : ℕ} {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc (-1) 1)) (hd : DifferentiableOn ℝ v (Ioo (-1) 1)) (j : Fin n) :
    ENNReal.ofReal (christoffelNumber (jacobiMeasure 1 1) n j *
        (v (node n (j + 1)) / (1 - node n (j + 1) ^ 2)) ^ 2) ≤
      ∫⁻ y in Ico (node n j) (node n (j + 2)),
        (ENNReal.ofReal 2592 *
            (ENNReal.ofReal ((1 - y) ^ (-1 : ℝ) * (1 + y) ^ (-1 : ℝ)) * ‖v y‖ₑ ^ 2) +
          ENNReal.ofReal (936000 / ((n : ℝ) + 3 / 2) ^ 2) * ‖deriv v y‖ₑ ^ 2) := by
  have hab : node n j < node n (j + 2) := node_lt_node (by omega) (by omega)
  have hax : node n j < node n (j + 1) := node_lt_node (by omega) (by omega)
  have hxb : node n (j + 1) < node n (j + 2) := node_lt_node (by omega) (by omega)
  have ha := (node_mem_Icc n j).1
  have hb := (node_mem_Icc n (j + 2)).2
  have hw := christoffelNumber_le j
  have hw0 := (isOrthogonalityMeasure_jacobiMeasure (α := 1) (β := 1) (by norm_num)
    (by norm_num)).christoffelNumber_pos n j
  have hsq {y : ℝ} := one_sub_sq_le j (y := y)
  have hΔ := node_sub_node_sq_le j
  have hsob := eNorm_sq_le_setLIntegral_Icc_norm_sq_add_mul_sq (g := v)
    (b_deriv := fun s ↦ ‖deriv v s‖) hab (hv.mono (Icc_subset_Icc ha hb))
    (fun s hs ↦ ⟨deriv v s, (hd.differentiableAt (Ioo_mem_nhds (ha.trans_lt hs.1)
      (hs.2.trans_le hb))).hasDerivAt, le_rfl⟩) ⟨hax.le, hxb.le⟩
  set x := node n (j + 1)
  set a := node n j
  set b := node n (j + 2)
  set w := christoffelNumber (jacobiMeasure 1 1) n j
  set M : ℝ := n + 3 / 2
  have : 0 < M := by positivity
  have hσ : 0 < 1 - x ^ 2 := by nlinarith
  have hesq (r : ℝ) : ‖r‖ₑ ^ 2 = ENNReal.ofReal (‖r‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg r), ofReal_norm]
  calc ENNReal.ofReal (w * (v x / (1 - x ^ 2)) ^ 2)
      = ENNReal.ofReal (w / (1 - x ^ 2) ^ 2) * ‖v x‖ₑ ^ 2 := by
        rw [hesq, ← ENNReal.ofReal_mul (by positivity), Real.norm_eq_abs, sq_abs]
        congr 1; field_simp
    _ ≤ ENNReal.ofReal (w / (1 - x ^ 2) ^ 2) * ∫⁻ y in Icc a b, ENNReal.ofReal
          (2 / (b - a) * (‖v y‖ ^ 2 + (b - a) ^ 2 * ‖deriv v y‖ ^ 2)) := by gcongr
    _ = ∫⁻ y in Ioo a b, ENNReal.ofReal (w / (1 - x ^ 2) ^ 2) * ENNReal.ofReal
          (2 / (b - a) * (‖v y‖ ^ 2 + (b - a) ^ 2 * ‖deriv v y‖ ^ 2)) := by
        rw [← setLIntegral_congr Ioo_ae_eq_Icc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ y in Ioo a b, _ := setLIntegral_mono' measurableSet_Ioo fun y hy ↦ by
        have hy1 : 0 < 1 - y := by linarith [hy.2]
        have hy2 : 0 < 1 + y := by linarith [hy.1]
        have hy3 : 0 < 1 - y ^ 2 := by nlinarith
        have : 0 < b - a := sub_pos.2 hab
        rw [hesq, hesq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), rpow_neg_one, rpow_neg_one,
          ← mul_inv, show (1 - y) * (1 + y) = 1 - y ^ 2 by ring]
        exact ENNReal.ofReal_le_ofReal (div_sq_mul_le hy3 (sub_pos.2 hab) (sq_nonneg _)
          (sq_nonneg _) hw (hsq (Ioo_subset_Icc_self hy)) hΔ)
    _ ≤ _ := lintegral_mono_set Ioo_subset_Ico_self

/-- The bound for the whole quadrature sum: every point lies in at most two of the pairs of gaps. -/
private theorem ofReal_sum_christoffelNumber_mul_sq_le (n : ℕ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc (-1) 1)) (hd : DifferentiableOn ℝ v (Ioo (-1) 1)) :
    ENNReal.ofReal (∑ j : Fin n, christoffelNumber (jacobiMeasure 1 1) n j *
        (v (node n (j + 1)) / (1 - node n (j + 1) ^ 2)) ^ 2) ≤
      ENNReal.ofReal 5184 * ∫⁻ x, ‖v x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) +
        ENNReal.ofReal (1872000 / ((n : ℝ) + 3 / 2) ^ 2) *
          ∫⁻ x in Ioo (-1) 1, ‖deriv v x‖ₑ ^ 2 := by
  have hw (j : Fin n) := (isOrthogonalityMeasure_jacobiMeasure (α := 1) (β := 1) (by norm_num)
    (by norm_num)).christoffelNumber_pos n j
  set g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal 2592 *
      (ENNReal.ofReal ((1 - y) ^ (-1 : ℝ) * (1 + y) ^ (-1 : ℝ)) * ‖v y‖ₑ ^ 2) +
    ENNReal.ofReal (936000 / ((n : ℝ) + 3 / 2) ^ 2) * ‖deriv v y‖ₑ ^ 2 with hg
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _)]
  calc _ ≤ ∑ j : Fin n, ∫⁻ y in Ico (node n j) (node n (j + 2)), g y :=
        Finset.sum_le_sum fun j _ ↦ ofReal_christoffelNumber_mul_sq_le hv hd j
    _ = ∑ j ∈ Finset.range n, ∫⁻ y in Ico (node n j) (node n (j + 1 + 1)), g y :=
        Fin.sum_univ_eq_sum_range (fun j ↦ ∫⁻ y in Ico (node n j) (node n (j + 2)), g y) n
    _ ≤ (1 + 1) * ∫⁻ y in Ico (node n 0) (node n (n + 1)), g y := by
        exact_mod_cast (node_monotone n).sum_setLIntegral_Ico_le 1 n g (μ := volume)
    _ = 2 * ∫⁻ y in Ioo (-1) 1, g y := by
        rw [node_zero, node_last, one_add_one_eq_two, setLIntegral_congr Ioo_ae_eq_Ico]
    _ = _ := by
        rw [hg, lintegral_add_right _ (((measurable_deriv v).eNorm.pow_const 2).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_jacobiMeasure, mul_add,
          ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 3 <;> ring_nf

/-! ### Stability and quasi-optimality -/

/-- A polynomial that vanishes at `±1` is a multiple of `1 - X²`. -/
private theorem exists_eq_one_sub_X_sq_mul {p : ℝ[X]} (h1 : p.eval 1 = 0) (h2 : p.eval (-1) = 0) :
    ∃ q, p = (1 - X ^ 2) * q := by
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 h1
  rw [eval_mul, mul_eq_zero, or_iff_right (by norm_num)] at h2
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 h2
  exact ⟨-q, by simp only [C_neg, C_1]; ring⟩

/-- For `p = (1 - X²) q` the weighted norm `∫ p² / (1 - x²)` is `∫ q² (1 - x²)`. -/
private theorem lintegral_enorm_sq_one_sub_X_sq_mul (q : ℝ[X]) :
    ∫⁻ x, ‖((1 - X ^ 2) * q).eval x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) =
      ENNReal.ofReal (pairing (jacobiMeasure 1 1) q q) := by
  have hμ := isOrthogonalityMeasure_jacobiMeasure (α := 1) (β := 1) (by norm_num) (by norm_num)
  rw [pairing_def, ofReal_integral_eq_lintegral_ofReal (hμ.integrable_eval_mul_eval q q)
    (ae_of_all _ fun _ ↦ mul_self_nonneg _), lintegral_jacobiMeasure, lintegral_jacobiMeasure]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have h2 : 0 < 1 + x := by linarith [hx.1]
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), rpow_neg_one, rpow_one]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), Real.norm_eq_abs,
    sq_abs]
  congr 1
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X]
  field_simp
  ring

/-- A function `v` that is continuous on `[-1, 1]` is at least `|v c| / 2` in absolute value on an
interval that contains the point `c`. -/
private theorem exists_Icc_forall_half_abs_le {v : ℝ → ℝ} (hv : ContinuousOn v (Icc (-1) 1)) {c : ℝ}
    (hc : c ∈ Icc (-1 : ℝ) 1) :
    ∃ a b, a < b ∧ c ∈ Icc a b ∧ Icc a b ⊆ Icc (-1) 1 ∧ ∀ x ∈ Icc a b, |v c| / 2 ≤ |v x| := by
  rcases eq_or_ne (v c) 0 with h0 | h0
  · exact ⟨-1, 1, by norm_num, hc, subset_rfl, fun x _ ↦ by simp [h0]⟩
  obtain ⟨ε, hε, h⟩ := Metric.continuousWithinAt_iff.1 (hv c hc) (|v c| / 2) (by positivity)
  have hlow {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hxc : |x - c| < ε) : |v c| / 2 ≤ |v x| := by
    have h1 := h hx (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at h1
    linarith [abs_sub_abs_le_abs_sub (v c) (v x), abs_sub_comm (v c) (v x)]
  have hm : 0 < min (ε / 2) 1 := by positivity
  have hm1 := min_le_left (ε / 2) 1
  have hm2 := min_le_right (ε / 2) 1
  rcases le_total c 0 with hc0 | hc0
  · exact ⟨c, c + min (ε / 2) 1, by linarith, ⟨le_rfl, by linarith⟩,
      Icc_subset_Icc hc.1 (by linarith), fun x hx ↦ hlow ⟨by linarith [hc.1, hx.1],
        by linarith [hx.2]⟩ (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)⟩
  · exact ⟨c - min (ε / 2) 1, c, by linarith, ⟨by linarith, le_rfl⟩,
      Icc_subset_Icc (by linarith) hc.2, fun x hx ↦ hlow ⟨by linarith [hx.1],
        by linarith [hc.2, hx.2]⟩ (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)⟩

/-- `∫ v² / (1 - x²) = ∞` for a function that is continuous on `[-1, 1]` and does not vanish at one
of the end points. -/
private theorem lintegral_enorm_sq_eq_top {v : ℝ → ℝ} (hv : ContinuousOn v (Icc (-1) 1)) {c : ℝ}
    (hc : c = -1 ∨ c = 1) (hvc : v c ≠ 0) :
    ∫⁻ x, ‖v x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) = ∞ := by
  by_contra htop
  have hpos : 0 < |v c| / 2 := by positivity
  obtain ⟨a, b, hab, hcab, hsub, hlow⟩ := exists_Icc_forall_half_abs_le hv (c := c)
    (by rcases hc with rfl | rfl <;> norm_num)
  -- If the integral were finite, `1 / (x - c)` would be integrable on `[a, b]`.
  have hnot : ¬IntervalIntegrable (fun x ↦ (x - c)⁻¹) volume a b := by
    rw [intervalIntegrable_sub_inv_iff, uIcc_of_le hab.le]
    exact not_or.2 ⟨hab.ne, not_not.2 hcab⟩
  refine hnot ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
    ⟨by fun_prop, lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top
      (r := 2 / (|v c| / 2) ^ 2)) (lt_top_iff_ne_top.2 htop))⟩)
  rw [lintegral_jacobiMeasure, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_).trans
    (lintegral_mono_set (Ioo_subset_Ioo (hsub (left_mem_Icc.2 hab.le)).1
      (hsub (right_mem_Icc.2 hab.le)).2))
  have h1 : 0 < 1 - x := by linarith [hx.2, (hsub (right_mem_Icc.2 hab.le)).2]
  have h2 : 0 < 1 + x := by linarith [hx.1, (hsub (left_mem_Icc.2 hab.le)).1]
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (|v c| / 2) ^ 2 ≤ |v x| ^ 2 := by gcongr; exact hlow x (Ioo_subset_Icc_self hx)
  have h4 : ‖(x - c)⁻¹‖ ≤ 2 * ((1 - x)⁻¹ * (1 + x)⁻¹) := by
    rcases hc with rfl | rfl
    · rw [Real.norm_eq_abs, abs_inv, sub_neg_eq_add, add_comm x 1, abs_of_pos h2]
      field_simp; linarith
    · rw [Real.norm_eq_abs, abs_inv, abs_sub_comm, abs_of_pos h1]
      field_simp; linarith
  rw [rpow_neg_one, rpow_neg_one, Real.norm_eq_abs (v x)]
  calc _ ≤ 2 * ((1 - x)⁻¹ * (1 + x)⁻¹) := h4
    _ = 2 / (|v c| / 2) ^ 2 * ((1 - x)⁻¹ * (1 + x)⁻¹ * (|v c| / 2) ^ 2) := by field_simp
    _ ≤ _ := by gcongr

/-- The Gauss rule is exact for `q²`, where `(1 - X²) q` is the interpolant of `v`, and it evaluates
`q` at the interior nodes. -/
private theorem pairing_self_eq_sum_of_lglInterpolant_eq {n : ℕ} {v : ℝ → ℝ} {q : ℝ[X]}
    (hq : lglInterpolant n v = (1 - X ^ 2) * q) :
    pairing (jacobiMeasure 1 1) q q =
      ∑ j : Fin n, christoffelNumber (jacobiMeasure 1 1) n j *
        (v (node n (j + 1)) / (1 - node n (j + 1) ^ 2)) ^ 2 := by
  have hval (j : Fin n) :
      q.eval (node n (j + 1)) = v (node n (j + 1)) / (1 - node n (j + 1) ^ 2) := by
    have h := eval_lglInterpolant_lglNodes n v j.castSucc.succ
    rw [lglNodes_succ_castSucc, ← node_add_one, hq] at h
    have hσ : 0 < 1 - node n (j + 1) ^ 2 := by
      rw [node_add_one]
      exact (by positivity : (0 : ℝ) < 4 / ((n : ℝ) + 3 / 2) ^ 2).trans_le
        (four_div_sq_le_one_sub_zeros_sq n j)
    rw [eq_div_iff hσ.ne', ← h, mul_comm]
    simp
  simp only [← hval]
  rcases eq_or_ne q 0 with rfl | h0
  · simp
  · have hdeg := natDegree_lglInterpolant_le n v
    have hX : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by compute_degree!
    rw [hq, natDegree_mul (fun h ↦ by simp [h] at hX) h0, hX] at hdeg
    have h := (isOrthogonalityMeasure_jacobiMeasure (α := 1) (β := 1) (by norm_num)
      (by norm_num)).integral_eq_sum_christoffelNumber (n := n) (q := q * q)
      (natDegree_mul_le.trans_lt (by omega))
    simpa only [pairing_def, eval_mul, ← node_add_one, ← sq (eval _ _)] using h

/-- The two terms of the energy of `(1 - X²) q`, a polynomial of degree at most `n + 1`, are at most
`2 (n + 3 / 2)² ∫ q² (1 - x²)` together. -/
private theorem energy_one_sub_X_sq_mul_le {n : ℕ} {q : ℝ[X]}
    (hdeg : ((1 - X ^ 2) * q).natDegree ≤ n + 1) :
    (∫⁻ x in Ioo (-1) 1, ‖(derivative ((1 - X ^ 2) * q)).eval x‖ₑ ^ 2) +
        ENNReal.ofReal (((n : ℝ) + 1) ^ 2) *
          ∫⁻ x, ‖((1 - X ^ 2) * q).eval x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) ≤
      ENNReal.ofReal (2 * ((n : ℝ) + 3 / 2) ^ 2) *
        ENNReal.ofReal (pairing (jacobiMeasure 1 1) q q) := by
  have hG0 := pairing_self_nonneg (jacobiMeasure 1 1) q
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  have hder : ∫⁻ x in Ioo (-1) 1, ‖(derivative ((1 - X ^ 2) * q)).eval x‖ₑ ^ 2 =
      ENNReal.ofReal (pairing (jacobiMeasure 0 0) (derivative ((1 - X ^ 2) * q))
        (derivative ((1 - X ^ 2) * q))) := by
    rw [pairing_def, ofReal_integral_eq_lintegral_ofReal ((isOrthogonalityMeasure_jacobiMeasure
      (by norm_num) (by norm_num)).integrable_eval_mul_eval _ _)
      (ae_of_all _ fun _ ↦ mul_self_nonneg _), jacobiMeasure_zero_zero]
    simp_rw [← sq, ← sq_abs (eval _ _), ← Real.norm_eq_abs, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  rw [hder, lintegral_enorm_sq_one_sub_X_sq_mul, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (pairing_self_nonneg _ _)
      (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [pairing_derivative_one_sub_X_sq_mul_le hdeg]

/-- The stability bound with an explicit constant. -/
private theorem lglInterpolant_stability (n : ℕ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc (-1) 1)) (hd : DifferentiableOn ℝ v (Ioo (-1) 1)) :
    (∫⁻ x in Ioo (-1) 1, ‖(derivative (lglInterpolant n v)).eval x‖ₑ ^ 2) +
        ((n : ℝ≥0∞) + 1) ^ 2 *
          ∫⁻ x, ‖(lglInterpolant n v).eval x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) ≤
      ENNReal.ofReal 4000000 * ((∫⁻ x in Ioo (-1) 1, ‖deriv v x‖ₑ ^ 2) +
        ((n : ℝ≥0∞) + 1) ^ 2 * ∫⁻ x, ‖v x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1)) := by
  by_cases h : v 1 = 0 ∧ v (-1) = 0
  swap
  · -- If `v` does not vanish at one of the end points, its weighted norm is infinite.
    have htop : ∫⁻ x, ‖v x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) = ∞ := by
      rcases not_and_or.1 h with h | h
      · exact lintegral_enorm_sq_eq_top hv (Or.inr rfl) h
      · exact lintegral_enorm_sq_eq_top hv (Or.inl rfl) h
    rw [htop, ENNReal.mul_top (by positivity), add_top, ENNReal.mul_top (by simp)]
    exact le_top
  obtain ⟨q, hq⟩ := exists_eq_one_sub_X_sq_mul (p := lglInterpolant n v) (by simpa using h.1)
    (by simpa using h.2)
  have hdeg := natDegree_lglInterpolant_le n v
  have hG := ofReal_sum_christoffelNumber_mul_sq_le n hv hd
  rw [← pairing_self_eq_sum_of_lglInterpolant_eq hq] at hG
  have hN : ((n : ℝ≥0∞) + 1) ^ 2 = ENNReal.ofReal (((n : ℝ) + 1) ^ 2) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have hM : 0 < (n : ℝ) + 3 / 2 := by positivity
  rw [hq] at hdeg ⊢
  rw [hN]
  refine (energy_one_sub_X_sq_mul_le hdeg).trans ((mul_le_mul_right hG _).trans ?_)
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), add_comm, mul_add, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  gcongr ?_ * _ + ?_ * _ <;> refine ENNReal.ofReal_le_ofReal ?_
  · field_simp
    norm_num
  · nlinarith [n.cast_nonneg (α := ℝ)]

/-- **Stability of Legendre–Gauss–Lobatto interpolation.** There is a constant `C` such that for
every `N = n + 1` and every function `v` that is continuous on `[-1, 1]` and differentiable on
`(-1, 1)`, the interpolant `I_N v` satisfies
`∫ |(I_N v)'|² + N² ∫ |I_N v|² / (1 - x²) ≤ C (∫ |v'|² + N² ∫ |v|² / (1 - x²))`.
The right side is infinite unless `v(±1) = 0`.

Continuity at the end points cannot be omitted, as the function that is `1` at `1` and `0` elsewhere
shows. Differentiability at almost every point is not enough: a continuous function that is `1` at a
node, `0` outside a small neighbourhood of it, and has derivative `0` almost everywhere makes the
right side as small as desired. -/
theorem exists_lglInterpolant_stability :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (v : ℝ → ℝ), ContinuousOn v (Icc (-1) 1) →
      DifferentiableOn ℝ v (Ioo (-1) 1) →
        (∫⁻ x in Ioo (-1) 1, ‖(derivative (lglInterpolant n v)).eval x‖ₑ ^ 2) +
            ((n : ℝ≥0∞) + 1) ^ 2 *
              ∫⁻ x, ‖(lglInterpolant n v).eval x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) ≤
          C * ((∫⁻ x in Ioo (-1) 1, ‖deriv v x‖ₑ ^ 2) +
            ((n : ℝ≥0∞) + 1) ^ 2 * ∫⁻ x, ‖v x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1)) :=
  ⟨Real.toNNReal 4000000, fun n _ hv hd ↦ lglInterpolant_stability n hv hd⟩

/-- The interpolation operator is linear and reproduces polynomials of degree at most `n + 1`. -/
private theorem lglInterpolant_eq_sub_lglInterpolant_sub {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n + 1) (u : ℝ → ℝ) :
    lglInterpolant n u = p - lglInterpolant n fun x ↦ p.eval x - u x := by
  rw [eq_comm, eq_lglInterpolant_iff]
  refine ⟨(natDegree_sub_le_of_le hp (natDegree_lglInterpolant_le n _)).trans_eq (max_self _),
    fun i ↦ ?_⟩
  rw [eval_sub, eval_lglInterpolant_lglNodes, sub_sub_cancel]

/-- `∫ |f + g|² ≤ 2 ∫ |f|² + 2 ∫ |g|²`, where only `g` has to be measurable. -/
private theorem lintegral_enorm_add_sq_le {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x + g x‖ₑ ^ 2 ∂μ ≤ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ + 2 * ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_const_mul' _ _
    ENNReal.ofNat_ne_top, ← lintegral_add_right' _ ((hg.eNorm.pow_const 2).const_mul 2)]
  refine lintegral_mono fun x ↦ ?_
  rw [← mul_add]
  exact (pow_le_pow_left (eNorm_add_le _ _) 2).trans (ENNReal.add_sq_le _ _)

/-- **Quasi-optimality of Legendre–Gauss–Lobatto interpolation.** There is a constant `C` such that
for every `N = n + 1`, every function `u` that is continuous on `[-1, 1]` and differentiable on
`(-1, 1)`, and every polynomial `p` of degree at most `N`,
`∫ |(I_N u - u)'|² + N² ∫ |I_N u - u|² / (1 - x²) ≤ C (∫ |(p - u)'|² + N² ∫ |p - u|² / (1 - x²))`.
The right side is infinite unless `p` agrees with `u` at `±1`. -/
theorem exists_lglInterpolant_sub_le_eval_sub :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (u : ℝ → ℝ) (p : ℝ[X]), ContinuousOn u (Icc (-1) 1) →
      DifferentiableOn ℝ u (Ioo (-1) 1) → p.natDegree ≤ n + 1 →
        (∫⁻ x in Ioo (-1) 1, ‖(derivative (lglInterpolant n u)).eval x - deriv u x‖ₑ ^ 2) +
            ((n : ℝ≥0∞) + 1) ^ 2 *
              ∫⁻ x, ‖(lglInterpolant n u).eval x - u x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) ≤
          C * ((∫⁻ x in Ioo (-1) 1, ‖(derivative p).eval x - deriv u x‖ₑ ^ 2) +
            ((n : ℝ≥0∞) + 1) ^ 2 *
              ∫⁻ x, ‖p.eval x - u x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1)) := by
  obtain ⟨C, hC⟩ := exists_lglInterpolant_stability
  refine ⟨2 * C + 2, fun n u p hu hd hp ↦ ?_⟩
  -- With `v = p - u` the error `I u - u` is `v - I v`, as `I p = p`.
  set v : ℝ → ℝ := fun x ↦ p.eval x - u x with hv
  have hvc : ContinuousOn v (Icc (-1) 1) := p.continuousOn.sub hu
  have hvd : DifferentiableOn ℝ v (Ioo (-1) 1) := p.differentiableOn.sub hd
  have hderiv {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : deriv v x = (derivative p).eval x - deriv u x :=
    ((Polynomial.hasDerivAt p x).sub
      (hd.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt).deriv
  have hI : lglInterpolant n u = p - lglInterpolant n v :=
    lglInterpolant_eq_sub_lglInterpolant_sub hp u
  have h1 : ∫⁻ x in Ioo (-1) 1, ‖(derivative (lglInterpolant n u)).eval x - deriv u x‖ₑ ^ 2 ≤
      2 * (∫⁻ x in Ioo (-1) 1, ‖deriv v x‖ₑ ^ 2) +
        2 * ∫⁻ x in Ioo (-1) 1, ‖(derivative (lglInterpolant n v)).eval x‖ₑ ^ 2 := by
    refine (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_).trans_le
      ((lintegral_enorm_add_sq_le (f := deriv v)
        (g := fun x ↦ -(derivative (lglInterpolant n v)).eval x)
        (derivative (lglInterpolant n v)).continuous.neg.aestronglyMeasurable).trans_eq
          (by simp only [eNorm_neg]))
    simp only [hderiv hx, hI, derivative_sub, eval_sub]
    ring_nf
  have h2 : ∫⁻ x, ‖(lglInterpolant n u).eval x - u x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) ≤
      2 * (∫⁻ x, ‖v x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1)) +
        2 * ∫⁻ x, ‖(lglInterpolant n v).eval x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) := by
    refine (lintegral_congr fun x ↦ ?_).trans_le ((lintegral_enorm_add_sq_le (f := v)
      (g := fun x ↦ -(lglInterpolant n v).eval x)
      (lglInterpolant n v).continuous.neg.aestronglyMeasurable).trans_eq (by simp only [eNorm_neg]))
    rw [hI, eval_sub, hv]
    ring_nf
  have h3 : ∫⁻ x in Ioo (-1) 1, ‖(derivative p).eval x - deriv u x‖ₑ ^ 2 =
      ∫⁻ x in Ioo (-1) 1, ‖deriv v x‖ₑ ^ 2 :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by simp only [hderiv hx]
  have h4 : ∫⁻ x, ‖p.eval x - u x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) =
      ∫⁻ x, ‖v x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1) := rfl
  rw [h3, h4]
  push_cast
  calc _ ≤ _ := add_le_add h1 (mul_le_mul_right h2 _)
    _ = 2 * ((∫⁻ x in Ioo (-1) 1, ‖deriv v x‖ₑ ^ 2) +
          ((n : ℝ≥0∞) + 1) ^ 2 * ∫⁻ x, ‖v x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1)) +
        2 * ((∫⁻ x in Ioo (-1) 1, ‖(derivative (lglInterpolant n v)).eval x‖ₑ ^ 2) +
          ((n : ℝ≥0∞) + 1) ^ 2 *
            ∫⁻ x, ‖(lglInterpolant n v).eval x‖ₑ ^ 2 ∂jacobiMeasure (-1) (-1)) := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_right (hC n v hvc hvd) 2) _
    _ = _ := by ring

end TauCeti
