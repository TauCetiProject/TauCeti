/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Central
public import TauCeti.Algebra.Polynomial.Homogenize.Basic
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# The binary form of a complex polynomial near one of its roots

Let `f ∈ ℂ[X]` have degree `d` and let `F(x, y) = y ^ d f(x / y)` be its homogenization of
degree `d`. If `α` is a root of `f`, then `F` is small at points `(x, y)` close to the line
`x = α y`: writing `f = a ∏ (X - αᵢ)` with `α₁ = α`, every other factor of
`F(x, y) = a ∏ (x - αᵢ y)` is at most `2 max(1, |αᵢ|) max(|x|, |y|)`, which gives
`|F(x, y)| ≤ 2 ^ (d - 1) M(f) max(|x|, |y|) ^ (d - 1) |x - α y|`, where `M(f)` is the Mahler
measure. Dividing by `y` turns this into a bound by the distance `|x / y - α|`.

Applied to a polynomial with integer coefficients at an integer point where `F` does not vanish,
the left-hand side is at least `1`; this is Liouville's inequality.

The file starts with three basic evaluations of the Mahler measure, of a power, of a finite
product and of `X`, with the lower bound of the logarithmic Mahler measure by the leading
coefficient, and with the bound of the Euclidean norm of the coefficients by the Mahler measure.

## Main results

* `Polynomial.mahlerMeasure_pow`: `M(p ^ n) = M(p) ^ n`.
* `Polynomial.mahlerMeasure_finsetProd`: `M(∏ i ∈ s, f i) = ∏ i ∈ s, M(f i)`.
* `Polynomial.mahlerMeasure_X`: `M(X) = 1`.
* `Polynomial.log_norm_leadingCoeff_le_logMahlerMeasure`: `log ‖a‖ ≤ m(p)`, with `a` the leading
  coefficient of `p` and `m(p)` the logarithmic Mahler measure.
* `Polynomial.sum_sq_norm_coeff_le_centralBinom_mul_sq_mahlerMeasure`:
  `∑ᵢ ‖pᵢ‖² ≤ (2d choose d) M(p)²` for `p` of degree `d`, a converse to Landau's inequality.
* `Polynomial.norm_eval_homogenize_le_mahlerMeasure_mul`:
  `‖F(x)‖ ≤ 2 ^ (d - 1) M(f) ‖x‖ ^ (d - 1) ‖x 0 - α x 1‖` for every `x : Fin 2 → ℂ`.
* `Polynomial.norm_eval_homogenize_le_mahlerMeasure_mul_norm_div_sub`:
  `‖F(x)‖ ≤ 2 ^ (d - 1) M(f) ‖x‖ ^ d ‖x 0 / x 1 - α‖` when `x 1 ≠ 0`.
* `Polynomial.mahlerMeasure_eq_norm_coeff_zero_of_one_le_norm`: if every complex root of `p`
  has absolute value at least `1`, the Mahler measure of `p` is `‖p.coeff 0‖`.

Here `‖x‖ = max ‖x 0‖ ‖x 1‖` is the sup norm on `Fin 2 → ℂ`.

## References

* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), ch. 6, proof of Theorem 6.1.
-/

public section

namespace Polynomial

/-- The Mahler measure of a power is the power of the Mahler measure. -/
@[simp]
theorem mahlerMeasure_pow (p : ℂ[X]) (n : ℕ) : (p ^ n).mahlerMeasure = p.mahlerMeasure ^ n := by
  simpa using prod_mahlerMeasure_eq_mahlerMeasure_prod (Multiset.replicate n p)

/-- The Mahler measure of a finite product is the product of the Mahler measures. -/
@[simp]
theorem mahlerMeasure_finsetProd {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    (∏ i ∈ s, f i).mahlerMeasure = ∏ i ∈ s, (f i).mahlerMeasure := by
  simpa only [Finset.prod, Multiset.map_map, Function.comp_def] using
    prod_mahlerMeasure_eq_mahlerMeasure_prod (s.val.map f)

/-- The Mahler measure of `X` is `1`. -/
@[simp]
theorem mahlerMeasure_X : (X : ℂ[X]).mahlerMeasure = 1 := by
  simpa using mahlerMeasure_X_sub_C 0

/-- The logarithm of the norm of the leading coefficient is at most the logarithmic Mahler
measure, by Jensen's formula; this is the logarithmic form of `leadingCoeff_le_mahlerMeasure`, and
it also holds for `p = 0`, where both sides are `0`. -/
theorem log_norm_leadingCoeff_le_logMahlerMeasure (p : ℂ[X]) :
    Real.log ‖p.leadingCoeff‖ ≤ p.logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots]
  refine le_add_of_nonneg_right (Multiset.sum_nonneg fun x hx ↦ ?_)
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
  exact Real.posLog_nonneg

/-- The squared Euclidean norm of the coefficients of a complex polynomial `p` of degree `d` is at
most `(2d choose d) M(p)²`, where `M(p)` is the Mahler measure. This is a converse to Landau's
inequality `mahlerMeasure_le_sqrt_sum_sq_norm_coeff`. -/
theorem sum_sq_norm_coeff_le_centralBinom_mul_sq_mahlerMeasure (p : ℂ[X]) :
    ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2 ≤ p.natDegree.centralBinom * p.mahlerMeasure ^ 2 := by
  calc ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg supp_subset_range_natDegree_succ
          fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1),
          (p.natDegree.choose i : ℝ) ^ 2 * p.mahlerMeasure ^ 2 := by
        gcongr with i
        rw [← mul_pow]
        gcongr
        exact norm_coeff_le_choose_mul_mahlerMeasure i p
    _ = p.natDegree.centralBinom * p.mahlerMeasure ^ 2 := by
        rw [← Finset.sum_mul, Nat.centralBinom_eq_two_mul_choose, ← Nat.sum_range_choose_sq]
        norm_cast

/-- If `α` is a root of `f ∈ ℂ[X]` of degree `d`, the homogenization `F` of `f` in degree `d`
satisfies `‖F(x)‖ ≤ 2 ^ (d - 1) M(f) ‖x‖ ^ (d - 1) ‖x 0 - α x 1‖` at every point
`x : Fin 2 → ℂ`, where `M(f)` is the Mahler measure and `‖x‖` the sup norm. -/
theorem norm_eval_homogenize_le_mahlerMeasure_mul (f : ℂ[X]) {α : ℂ} (hα : f.IsRoot α)
    (x : Fin 2 → ℂ) :
    ‖MvPolynomial.eval x (f.homogenize f.natDegree)‖ ≤
      2 ^ (f.natDegree - 1) * f.mahlerMeasure * ‖x‖ ^ (f.natDegree - 1) * ‖x 0 - α * x 1‖ := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  -- Each linear factor `x 0 - a x 1` is at most `2 max(1, ‖a‖) ‖x‖`.
  have hprod (s : Multiset ℂ) : ‖(s.map fun a ↦ x 0 - a * x 1).prod‖ ≤
      (2 * ‖x‖) ^ Multiset.card s * (s.map fun a ↦ max 1 ‖a‖).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ]
      have h0 := norm_le_pi_norm x 0
      have h1 := norm_le_pi_norm x 1
      have hfac : ‖x 0 - a * x 1‖ ≤ 2 * ‖x‖ * max 1 ‖a‖ := by
        calc ‖x 0 - a * x 1‖ ≤ ‖x 0‖ + ‖a‖ * ‖x 1‖ := (norm_sub_le _ _).trans_eq (by simp)
          _ ≤ max 1 ‖a‖ * ‖x‖ + max 1 ‖a‖ * ‖x‖ := by
            gcongr
            · exact h0.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
            · exact le_max_right _ _
          _ = 2 * ‖x‖ * max 1 ‖a‖ := by ring
      calc ‖x 0 - a * x 1‖ * ‖(s.map fun a ↦ x 0 - a * x 1).prod‖
          ≤ (2 * ‖x‖ * max 1 ‖a‖) * ((2 * ‖x‖) ^ Multiset.card s *
              (s.map fun a ↦ max 1 ‖a‖).prod) := by gcongr
        _ = _ := by ring
  have hroots : Multiset.card f.roots = f.natDegree := IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ((mem_roots hf).2 hα)
  have hd : f.natDegree - 1 = Multiset.card s := by
    rw [← hroots, hs, Multiset.card_cons, Nat.add_sub_cancel]
  rw [eval_homogenize_natDegree_of_card_roots hroots, mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    hs, hd]
  simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
  have hP : 0 ≤ (s.map fun a ↦ max 1 ‖a‖).prod :=
    Multiset.prod_nonneg fun b hb ↦ by
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hb
      positivity
  calc ‖f.leadingCoeff‖ * (‖x 0 - α * x 1‖ * ‖(s.map fun a ↦ x 0 - a * x 1).prod‖)
      ≤ ‖f.leadingCoeff‖ * (‖x 0 - α * x 1‖ *
          ((2 * ‖x‖) ^ Multiset.card s * (max 1 ‖α‖ * (s.map fun a ↦ max 1 ‖a‖).prod))) := by
        gcongr
        exact (hprod s).trans (by gcongr; exact le_mul_of_one_le_left hP (le_max_left _ _))
    _ = _ := by ring

/-- If `α` is a root of `f ∈ ℂ[X]` of degree `d`, the homogenization `F` of `f` in degree `d`
satisfies `‖F(x)‖ ≤ 2 ^ (d - 1) M(f) ‖x‖ ^ d ‖x 0 / x 1 - α‖` at every point `x : Fin 2 → ℂ`
with `x 1 ≠ 0`, where `M(f)` is the Mahler measure and `‖x‖` the sup norm. -/
theorem norm_eval_homogenize_le_mahlerMeasure_mul_norm_div_sub (f : ℂ[X]) {α : ℂ}
    (hα : f.IsRoot α) {x : Fin 2 → ℂ} (hx : x 1 ≠ 0) :
    ‖MvPolynomial.eval x (f.homogenize f.natDegree)‖ ≤
      2 ^ (f.natDegree - 1) * f.mahlerMeasure * ‖x‖ ^ f.natDegree * ‖x 0 / x 1 - α‖ := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2
    (natDegree_pos_iff_degree_pos.2 (degree_pos_of_root hf hα))
  have hsub : ‖x 0 - α * x 1‖ = ‖x 1‖ * ‖x 0 / x 1 - α‖ := by
    rw [← norm_mul, mul_sub, mul_div_cancel₀ _ hx, mul_comm]
  have hM := (mahlerMeasure_pos_of_ne_zero hf).le
  calc _ ≤ 2 ^ n * f.mahlerMeasure * ‖x‖ ^ n * (‖x 1‖ * ‖x 0 / x 1 - α‖) := by
        simpa [hn, hsub] using norm_eval_homogenize_le_mahlerMeasure_mul f hα x
    _ ≤ 2 ^ n * f.mahlerMeasure * ‖x‖ ^ n * (‖x‖ * ‖x 0 / x 1 - α‖) := by
        gcongr; exact norm_le_pi_norm x 1
    _ = _ := by rw [hn, Nat.add_sub_cancel, pow_succ]; ring

/-- If every complex root of `p` has absolute value at least `1`, the Mahler measure of `p` is
the absolute value of its constant coefficient. -/
theorem mahlerMeasure_eq_norm_coeff_zero_of_one_le_norm {p : ℂ[X]}
    (hp : ∀ z ∈ p.roots, 1 ≤ ‖z‖) : p.mahlerMeasure = ‖p.coeff 0‖ := by
  have hprod : (p.roots.map fun a ↦ max 1 ‖a‖) = p.roots.map fun a ↦ ‖a‖ :=
    Multiset.map_congr rfl fun a ha ↦ max_eq_right (hp a ha)
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hprod,
    (IsAlgClosed.splits p).coeff_zero_eq_leadingCoeff_mul_prod_roots]
  simp [norm_pow, Multiset.norm_prod]

end Polynomial
