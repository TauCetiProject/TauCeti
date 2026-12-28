/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.ChristoffelDarboux
public import TauCeti.Analysis.OrthogonalPolynomials.Zeros
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.OrthogonalPolynomials.KernelPolynomial
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Gauss quadrature and the Christoffel numbers

For a measure `μ` with finite moments and monic orthogonal polynomials `p_n = monic μ n`, whose
support has at least `n` points, let `x_1 < ⋯ < x_n` be the zeros of `p_n` (`zeros μ n`). The
*Christoffel numbers* are `w_i = ∫ p_n(x) / ((x − x_i) p′_n(x_i)) dμ(x)`, the integrand being the
polynomial `p_n /ₘ (X − x_i)` divided by `p′_n(x_i)` (DLMF 18.2.37). The `n`-point Gauss quadrature
rule `∫ q dμ ≈ Σ_i w_i q(x_i)` has positive weights and is exact for every polynomial `q` of degree
at most `2n − 1`, and the weights are the reciprocals of the Christoffel function:
`w_i = 1 / K_{n−1}(x_i, x_i)`.

Orthogonality measures, whose support is infinite, satisfy the hypothesis for every `n`. Measures
with finitely many atoms, such as the spectral measure of a Hermitian matrix at a vector, satisfy
it up to their number of atoms. There the rule recovers the measure: the nodes are the atoms and
the weights their masses.

## Main definitions

* `TauCeti.OrthogonalPolynomials.christoffelNumber μ n i`: the Christoffel number `w_i`.
* `TauCeti.OrthogonalPolynomials.gaussMeasure μ n`: the `n`-point Gauss measure, which is
  `Σ_i w_i δ_{x_i}` when `μ` has finite moments and at least `n` points in its support (in general
  the weights are truncated at `0`).

## Main results

For a measure with finite moments whose support has at least `n` points:

* `christoffelNumber_pos_of_le_encard`, `integral_eq_sum_christoffelNumber_of_le_encard`: `w_i > 0`,
  and `∫ q dμ = Σ_i w_i q(x_i)` for `deg q < 2n`.
* `integral_sub_sum_christoffelNumber_of_le_encard`: the exact error for `deg q ≤ 2n`. If the
  support has more than `n` points, the rule underestimates the integral of `p_n²`
  (`sum_christoffelNumber_mul_eval_monic_sq_lt_integral_of_lt_encard`).
* `christoffelNumber_eq_of_le_encard`: `w_i = 1 / K_n(x_i, x_i)` for the zeros `x_i` of `p_{n+1}`
  and the monic Christoffel–Darboux kernel `K_n`.
* `sum_christoffelNumber_of_le_encard`: `Σ_i w_i = μ(ℝ)` for `n ≥ 1`.
* `integral_gaussMeasure_of_le_encard`, `integral_eval_gaussMeasure_of_le_encard`: integrals against
  the Gauss measure are the quadrature sums, and agree with `∫ q dμ` for `deg q < 2n`.
* `modByMonic_eq_sum_C_mul_divByMonic_of_le_encard`: the remainder modulo `p_n` in the basis
  `p_n /ₘ (X − x_i)`.
* `gaussMeasure_eq_self_of_encard_eq`, `christoffelNumber_eq_measureReal_singleton_of_encard_eq`: if
  the support has exactly `n` points, the `n`-point Gauss measure is `μ`, and `w_i = μ{x_i}`.

For an orthogonality measure and every `n`:

* `gauss_quadrature`: `w_i > 0`, and `∫ q dμ = Σ_i w_i q(x_i)` for `deg q < 2n`.
* `IsOrthogonalityMeasure.integral_eq_sum_filter_christoffelNumber`: Gauss quadrature of a
  polynomial of degree less than `2n` whose values at the nodes are the indicator of a set of
  indices.
* `IsOrthogonalityMeasure.integral_sub_sum_christoffelNumber`, `christoffelNumber_eq`,
  `sum_christoffelNumber`, `IsOrthogonalityMeasure.integral_gaussMeasure`,
  `IsOrthogonalityMeasure.integral_eval_gaussMeasure`: the statements above.
* `IsOrthogonalityMeasure.ae_gaussMeasure_mem_Ioo`: if `μ` is concentrated on `[a, b]`, its Gauss
  measures are concentrated on `(a, b)`.

## Implementation notes

The exactness is the classical argument: divide `q` by `p_n`, `q = s p_n + r` with `deg s < n`
and `deg r < n`; then `∫ s p_n dμ = 0` by orthogonality, `q(x_i) = r(x_i)`, and `r` is its
Lagrange interpolant at the zeros. Positivity applies exactness to `ℓ_i²` for
`ℓ_i = p_n /ₘ (X − x_i)`, which vanishes at the other zeros and has degree below the number of
points of the support. The kernel formula, for the zeros of `p_{n+1}`, applies exactness to
`ℓ_i K_n(·, x_i)`, whose integral is `ℓ_i(x_i)` by the reproducing property.

The argument for exactness and positivity follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/OrthogonalPolynomials/QuadratureAndKernels.lean`
(`integral_eq_sum_gaussWeight_of_natDegree_lt`, `gaussWeight_eq_integral_sq`), where the weights are
defined through `Lagrange.basis`. The kernel formula is `gaussWeight_inv_eq_kernel` there.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 5.3.2, p. 250, and Theorem 5.6.4, p. 261.
* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Theorem 6.1, p. 32.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorems 2.4.1–2.4.2, p. 28.
* *NIST Digital Library of Mathematical Functions*, 18.2.37.
-/

public section

open MeasureTheory Polynomial Finset

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

/-- The Christoffel numbers `w_i = ∫ p_n(x) / ((x − x_i) p′_n(x_i)) dμ(x)` of the `n`-point Gauss
quadrature rule, for the monic orthogonal polynomial `p_n = monic μ n` and its zeros
`x_i = zeros μ n i` (DLMF 18.2.37). -/
noncomputable def christoffelNumber (μ : Measure ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  (∫ x, ((monic μ n /ₘ (X - C (zeros μ n i))).eval x) ∂μ) /
    (derivative (monic μ n)).eval (zeros μ n i)

theorem christoffelNumber_def (μ : Measure ℝ) (n : ℕ) (i : Fin n) :
    christoffelNumber μ n i = (∫ x, ((monic μ n /ₘ (X - C (zeros μ n i))).eval x) ∂μ) /
      (derivative (monic μ n)).eval (zeros μ n i) :=
  (rfl)

section FiniteMoments

variable (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
include hint

/-- If `μ` has finite moments and its support has at least `n` points, `p_n /ₘ (X − x_i)` is the
nodal polynomial `∏_{j ≠ i} (X − x_j)` of the other zeros. -/
theorem monic_divByMonic_eq_nodal_erase_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard)
    (i : Fin n) :
    monic μ n /ₘ (X - C (zeros μ n i)) = Lagrange.nodal (univ.erase i) (zeros μ n) := by
  rw [monic_eq_prod_zeros_of_le_encard hint hn, ← Lagrange.nodal,
    divByMonic_eq_div _ (monic_X_sub_C _), Lagrange.nodal_erase_eq_nodal_div (mem_univ i)]

/-- If `μ` has finite moments and its support has at least `n` points, `p_n /ₘ (X − x_i)` vanishes
at the other zeros `x_j`, `j ≠ i`. -/
theorem eval_monic_divByMonic_zeros_of_ne_of_le_encard {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) {i j : Fin n} (hji : j ≠ i) :
    (monic μ n /ₘ (X - C (zeros μ n i))).eval (zeros μ n j) = 0 := by
  rw [monic_divByMonic_eq_nodal_erase_of_le_encard hint hn]
  exact Lagrange.eval_nodal_at_node (mem_erase.2 ⟨hji, mem_univ j⟩)

/-- If `μ` has finite moments and its support has at least `n` points, `p_n /ₘ (X − x_i)` does not
vanish at `x_i`: the zeros of `p_n` are simple. -/
theorem eval_monic_divByMonic_zeros_ne_zero_of_le_encard {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) (i : Fin n) :
    (monic μ n /ₘ (X - C (zeros μ n i))).eval (zeros μ n i) ≠ 0 := by
  rw [monic_divByMonic_eq_nodal_erase_of_le_encard hint hn]
  exact Lagrange.eval_nodal_not_at_node fun j hj =>
    (zeros_injective_of_le_encard hint hn).ne (mem_erase.1 hj).1.symm

/-- If `μ` has finite moments and its support has at least `n` points, the remainder of `q` modulo
`p_n` is the Lagrange interpolant `Σ_i q(x_i) / ℓ_i(x_i) · ℓ_i` for `ℓ_i = p_n /ₘ (X − x_i)`. -/
theorem modByMonic_eq_sum_C_mul_divByMonic_of_le_encard {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) (q : ℝ[X]) :
    q %ₘ monic μ n = ∑ i, C (q.eval (zeros μ n i) /
      (monic μ n /ₘ (X - C (zeros μ n i))).eval (zeros μ n i)) *
        (monic μ n /ₘ (X - C (zeros μ n i))) := by
  conv_lhs => rw [monic_eq_prod_zeros_of_le_encard hint hn, ← Lagrange.nodal,
    Lagrange.modByMonic_nodal_eq_interpolate (zeros_injective_of_le_encard hint hn).injOn,
    Lagrange.interpolate_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (mem_univ i),
    Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
    ← Lagrange.nodal_erase_eq_nodal_div (mem_univ i),
    ← monic_divByMonic_eq_nodal_erase_of_le_encard hint hn, ← mul_assoc, ← C_mul, div_eq_mul_inv]

/-- **Exactness of Gauss quadrature.** If `μ` has finite moments and its support has at least `n`
points, then `∫ q dμ = Σ_i w_i q(x_i)` for every polynomial `q` of degree less than `2n`. -/
theorem integral_eq_sum_christoffelNumber_of_le_encard {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) {q : ℝ[X]} (hq : q.natDegree < 2 * n) :
    ∫ x, q.eval x ∂μ = ∑ i, christoffelNumber μ n i * q.eval (zeros μ n i) := by
  have hI (r : ℝ[X]) : Integrable (fun x => r.eval x) μ :=
    TauCeti.integrable_eval_of_forall_integrable_pow (g := id) hint r
  set P := monic μ n
  have hdec := modByMonic_add_div q P
  have hs : (q /ₘ P).natDegree < n := by
    rw [natDegree_divByMonic _ (monic_monic μ n), natDegree_monic]
    omega
  calc ∫ x, q.eval x ∂μ = ∫ x, (q %ₘ P).eval x + P.eval x * (q /ₘ P).eval x ∂μ := by
        conv_lhs => rw [← hdec]
        simp only [eval_add, eval_mul]
    _ = ∫ x, (q %ₘ P).eval x ∂μ + pairing μ P (q /ₘ P) := by
        rw [integral_add (hI _) (integrable_eval_mul_eval hint _ _), pairing_def]
    _ = ∫ x, (q %ₘ P).eval x ∂μ := by
        rw [pairing_monic_eq_zero hint hs, add_zero]
    _ = ∑ i, christoffelNumber μ n i * q.eval (zeros μ n i) := by
        rw [modByMonic_eq_sum_C_mul_divByMonic_of_le_encard hint hn q]
        simp only [eval_finsetSum, eval_mul, eval_C]
        rw [integral_finsetSum _ fun i _ => (hI _).const_mul _]
        refine sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, christoffelNumber_def, ← eval_divByMonic_X_sub_C_self]
        ring

/-- **The error in degree `2n`.** If `μ` has finite moments and its support has at least `n`
points, the Gauss quadrature error of a polynomial of degree at most `2n` is its coefficient of
`X^(2n)` times the squared norm of `monic μ n`. This norm is `0` if the support has exactly `n`
points. -/
theorem integral_sub_sum_christoffelNumber_of_le_encard {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) {q : ℝ[X]} (hq : q.natDegree ≤ 2 * n) :
    (∫ x, q.eval x ∂μ) - ∑ i, christoffelNumber μ n i * q.eval (zeros μ n i) =
      q.coeff (2 * n) * normSq μ (monic μ) n := by
  by_cases hn0 : n = 0
  · subst n
    rw [eq_C_of_natDegree_le_zero (by simpa using hq : q.natDegree ≤ 0)]
    simp [normSq_monic_zero, mul_comm]
  -- Cancel the top coefficient without changing the values at the nodes.
  have hd : (monic μ n ^ 2).natDegree = 2 * n := by
    rw [natDegree_pow, natDegree_monic, Nat.mul_comm]
  have hdeg : (q - C (q.coeff (2 * n)) * monic μ n ^ 2).natDegree < 2 * n := by
    refine lt_of_le_of_lt (natDegree_le_pred ((natDegree_sub_le _ _).trans
      (max_le hq ((natDegree_C_mul_le _ _).trans hd.le))) ?_) (by omega)
    have hc := ((monic_monic μ n).pow 2).coeff_natDegree
    rw [hd] at hc
    simp [hc]
  have h := integral_eq_sum_christoffelNumber_of_le_encard hint hn hdeg
  simp only [sq, eval_sub, eval_mul, eval_C, eval_monic_zeros_of_le_encard hint hn, mul_zero,
    sub_zero] at h
  have hI : Integrable (fun x => q.eval x) μ :=
    TauCeti.integrable_eval_of_forall_integrable_pow (g := id) hint q
  rw [integral_sub hI ((integrable_eval_mul_eval hint _ _).const_mul _),
    integral_const_mul, ← pairing_def, ← normSq_def] at h
  exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp h)

/-- **Positivity of the Christoffel numbers.** If `μ` has finite moments and its support has at
least `n` points, the Christoffel numbers of the `n`-point rule are positive. -/
theorem christoffelNumber_pos_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard)
    (i : Fin n) : 0 < christoffelNumber μ n i := by
  have hℓ := eval_monic_divByMonic_zeros_ne_zero_of_le_encard hint hn i
  set ℓ := monic μ n /ₘ (X - C (zeros μ n i))
  have hℓdeg : ℓ.natDegree < n := by
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_monic, natDegree_X_sub_C]
    have := i.pos
    omega
  have h := integral_eq_sum_christoffelNumber_of_le_encard hint hn (q := ℓ * ℓ)
    (natDegree_mul_le.trans_lt (by omega))
  rw [sum_eq_single i (fun j _ hji => by
    rw [eval_mul, eval_monic_divByMonic_zeros_of_ne_of_le_encard hint hn hji, zero_mul, mul_zero])
    (by simp)] at h
  have hpos : 0 < ∫ x, (ℓ * ℓ).eval x ∂μ := by
    simpa only [pairing_def, eval_mul] using pairing_self_pos_of_natDegree_lt hint
      (fun h0 => hℓ (by rw [h0, eval_zero])) ((Nat.cast_lt.2 hℓdeg).trans_le hn)
  rw [h, eval_mul] at hpos
  exact (pos_iff_pos_of_mul_pos hpos).2 (mul_self_pos.2 hℓ)

/-- **Gauss quadrature is inexact in degree `2n`.** If `μ` has finite moments and its support has
more than `n` points, the `n`-point rule strictly underestimates the integral of the squared monic
polynomial of degree `n`. -/
theorem sum_christoffelNumber_mul_eval_monic_sq_lt_integral_of_lt_encard {n : ℕ}
    (hn : (n : ℕ∞) < μ.support.encard) :
    ∑ i, christoffelNumber μ n i * (monic μ n).eval (zeros μ n i) ^ 2 <
      ∫ x, (monic μ n).eval x ^ 2 ∂μ := by
  have h := integral_sub_sum_christoffelNumber_of_le_encard hint hn.le (q := monic μ n ^ 2)
    (by simp [natDegree_pow, Nat.mul_comm])
  have hc := coeff_pow_mul_natDegree (monic μ n) 2
  rw [natDegree_monic, (monic_monic μ n).leadingCoeff, one_pow] at hc
  simp only [eval_pow, hc, one_mul] at h
  rw [← sub_pos, h]
  exact (normSq_monic_pos_iff hint).2 hn

/-- **The Christoffel numbers are the reciprocals of the Christoffel function.** If `μ` has finite
moments and its support has at least `n + 1` points, then `w_i = 1 / K_n(x_i, x_i)` for the zeros
`x_i` of `p_{n+1}` and the monic kernel `K_n`. -/
theorem christoffelNumber_eq_of_le_encard {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) ≤ μ.support.encard)
    (i : Fin (n + 1)) :
    christoffelNumber μ (n + 1) i = (cdKernel μ (monic μ) n (zeros μ (n + 1) i)
      (zeros μ (n + 1) i))⁻¹ := by
  -- Pair `ℓ = p_{n+1} /ₘ (X − x_i)` with `K_n(·, x_i)`: the reproducing property gives `ℓ(x_i)`,
  -- and the quadrature rule gives `w_i ℓ(x_i) K_n(x_i, x_i)`, as `ℓ` vanishes at the other zeros.
  have hℓ := eval_monic_divByMonic_zeros_ne_zero_of_le_encard hint hn i
  set y := zeros μ (n + 1) i
  set ℓ := monic μ (n + 1) /ₘ (X - C y)
  have hℓdeg : ℓ.natDegree = n := by
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_monic, natDegree_X_sub_C,
      Nat.add_sub_cancel]
  have hKdeg := natDegree_kernelPolynomial_le (n := n) μ (fun ℓ _ ↦ (natDegree_monic μ ℓ).le) y
  have h := pairing_kernelPolynomial_of_natDegree_le_of_lt_encard hint (isOrthogonal_monic hint)
    hℓdeg.le (by rw [hℓdeg]; exact (Nat.cast_lt.2 n.lt_succ_self).trans_le hn) y
  simp only [pairing_def, ← eval_mul] at h
  rw [integral_eq_sum_christoffelNumber_of_le_encard hint hn
      (natDegree_mul_le.trans_lt (by omega)), sum_eq_single i (fun j _ hji => by
    rw [eval_mul, eval_monic_divByMonic_zeros_of_ne_of_le_encard hint hn hji, zero_mul, mul_zero])
    (by simp), eval_mul, eval_kernelPolynomial, mul_left_comm] at h
  exact eq_inv_of_mul_eq_one_left (mul_left_cancel₀ hℓ (h.trans (mul_one _).symm))

/-- If `μ` has finite moments and its support has at least `n` points, the squared length of the
vector of orthonormal polynomial values at a Gauss node is the reciprocal of its Christoffel
number. -/
theorem sum_sq_eval_orthonormal_zeros_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard)
    (i : Fin n) :
    ∑ j : Fin n, (eval (zeros μ n i) (orthonormal μ j)) ^ 2 =
      (christoffelNumber μ n i)⁻¹ := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [christoffelNumber_eq_of_le_encard hint hn, inv_inv, cdKernel_monic_eq_sum_orthonormal,
      ← Fin.sum_univ_eq_sum_range]
    simp only [sq]

/-- If `μ` has finite moments and its support has at least `n ≥ 1` points, the Christoffel numbers
sum to the total mass: `Σ_i w_i = μ(ℝ)`. -/
theorem sum_christoffelNumber_of_le_encard {n : ℕ} (hn0 : 0 < n)
    (hn : (n : ℕ∞) ≤ μ.support.encard) : ∑ i, christoffelNumber μ n i = μ.real Set.univ := by
  have := integral_eq_sum_christoffelNumber_of_le_encard hint hn (q := 1) (by simp; omega)
  simpa using this.symm

end FiniteMoments

namespace IsOrthogonalityMeasure

variable (hμ : IsOrthogonalityMeasure μ)
include hμ

/-- `p_n /ₘ (X − x_i)` vanishes at the other zeros `x_j`, `j ≠ i`. -/
theorem eval_monic_divByMonic_zeros_of_ne (n : ℕ) {i j : Fin n} (hji : j ≠ i) :
    (monic μ n /ₘ (X - C (zeros μ n i))).eval (zeros μ n j) = 0 :=
  eval_monic_divByMonic_zeros_of_ne_of_le_encard hμ.integrable_pow
    (hμ.natCast_le_encard_support n) hji

/-- `p_n /ₘ (X − x_i)` does not vanish at `x_i`: the zeros of `p_n` are simple. -/
theorem eval_monic_divByMonic_zeros_ne_zero (n : ℕ) (i : Fin n) :
    (monic μ n /ₘ (X - C (zeros μ n i))).eval (zeros μ n i) ≠ 0 :=
  eval_monic_divByMonic_zeros_ne_zero_of_le_encard hμ.integrable_pow
    (hμ.natCast_le_encard_support n) i

/-- **Exactness of Gauss quadrature** (DLMF 18.2.37): `∫ q dμ = Σ_i w_i q(x_i)` for every
polynomial `q` of degree less than `2n`. -/
theorem integral_eq_sum_christoffelNumber {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < 2 * n) :
    ∫ x, q.eval x ∂μ = ∑ i, christoffelNumber μ n i * q.eval (zeros μ n i) :=
  integral_eq_sum_christoffelNumber_of_le_encard hμ.integrable_pow
    (hμ.natCast_le_encard_support n) hq

/-- Gauss quadrature of a polynomial `q` of degree less than `2n` whose values at the zeros of
`monic μ n` are `1` on the indices in `S` and `0` elsewhere: `∫ q dμ = Σ_{i ∈ S} w_i`. -/
theorem integral_eq_sum_filter_christoffelNumber
    {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < 2 * n)
    (S : Fin n → Prop) [DecidablePred S]
    (hv : ∀ i, q.eval (zeros μ n i) = if S i then 1 else 0) :
    ∫ x, q.eval x ∂μ = ∑ i ∈ univ.filter S, christoffelNumber μ n i := by
  rw [hμ.integral_eq_sum_christoffelNumber hq, sum_filter]
  exact sum_congr rfl fun i _ => by rw [hv, mul_ite, mul_one, mul_zero]

/-- For a polynomial of degree at most `2n`, the Gauss quadrature error is its coefficient
of `X^(2n)` times the squared norm of the monic orthogonal polynomial of degree `n`. -/
theorem integral_sub_sum_christoffelNumber {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ 2 * n) :
    (∫ x, q.eval x ∂μ) - ∑ i, christoffelNumber μ n i * q.eval (zeros μ n i) =
      q.coeff (2 * n) * normSq μ (monic μ) n :=
  integral_sub_sum_christoffelNumber_of_le_encard hμ.integrable_pow
    (hμ.natCast_le_encard_support n) hq

/-- The Christoffel numbers of an orthogonality measure are positive. -/
theorem christoffelNumber_pos (n : ℕ) (i : Fin n) : 0 < christoffelNumber μ n i :=
  christoffelNumber_pos_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n) i

end IsOrthogonalityMeasure

/-- **Gauss quadrature** (Andrews–Askey–Roy, Theorem 5.3.2; DLMF 18.2.37). For an orthogonality
measure `μ`, the Christoffel numbers are positive and the `n`-point rule at the zeros of
`monic μ n` is exact for every polynomial of degree at most `2n − 1`. -/
theorem gauss_quadrature (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    (∀ i, 0 < christoffelNumber μ n i) ∧
      ∀ q : ℝ[X], q.natDegree < 2 * n →
        ∫ x, q.eval x ∂μ = ∑ i, christoffelNumber μ n i * q.eval (zeros μ n i) :=
  ⟨hμ.christoffelNumber_pos n, fun _ hq => hμ.integral_eq_sum_christoffelNumber hq⟩

/-- The Gauss rule strictly underestimates the integral of the squared monic polynomial
of degree `n`. Thus exactness on all polynomials cannot extend to degree `2n`. -/
theorem sum_christoffelNumber_mul_eval_monic_sq_lt_integral
    (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    ∑ i, christoffelNumber μ n i * (monic μ n).eval (zeros μ n i) ^ 2 <
      ∫ x, (monic μ n).eval x ^ 2 ∂μ :=
  sum_christoffelNumber_mul_eval_monic_sq_lt_integral_of_lt_encard hμ.integrable_pow
    (by simp [hμ.encard_support])

/-- **The Christoffel numbers are the reciprocals of the Christoffel function**
(Andrews–Askey–Roy, Theorem 5.6.4): for the zeros `x_i` of `p_{n+1}`,
`w_i = 1 / K_n(x_i, x_i)` with the monic kernel `K_n`. -/
theorem christoffelNumber_eq (hμ : IsOrthogonalityMeasure μ) (n : ℕ) (i : Fin (n + 1)) :
    christoffelNumber μ (n + 1) i = (cdKernel μ (monic μ) n (zeros μ (n + 1) i)
      (zeros μ (n + 1) i))⁻¹ :=
  christoffelNumber_eq_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support (n + 1)) i

/-- The squared length of the vector of orthonormal polynomial values at a Gauss node
is the reciprocal of its Christoffel number. -/
theorem sum_sq_eval_orthonormal_zeros (hμ : IsOrthogonalityMeasure μ) {n : ℕ} (i : Fin n) :
    ∑ j : Fin n, (eval (zeros μ n i) (orthonormal μ j)) ^ 2 =
      (christoffelNumber μ n i)⁻¹ :=
  sum_sq_eval_orthonormal_zeros_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n) i

/-- The Christoffel numbers sum to the total mass: `Σ_i w_i = μ(ℝ)` for `n ≥ 1`. -/
theorem sum_christoffelNumber (hμ : IsOrthogonalityMeasure μ) {n : ℕ} (hn : 0 < n) :
    ∑ i, christoffelNumber μ n i = μ.real Set.univ :=
  sum_christoffelNumber_of_le_encard hμ.integrable_pow hn (hμ.natCast_le_encard_support n)

/-! ### The Gauss measure -/

/-- The `n`-point *Gauss measure* of `μ`: the point masses at the nodes `zeros μ n i`, weighted
by `ENNReal.ofReal (christoffelNumber μ n i)`, the Christoffel numbers truncated at `0` (for an
arbitrary measure a Christoffel number may be negative). If `μ` has finite moments and its support
has at least `n` points, as for an orthogonality measure, the nodes are the `n` distinct real zeros
`x_i` of `monic μ n` (`eval_monic_zeros_of_le_encard`) and the Christoffel numbers `w_i` are
positive (`christoffelNumber_pos_of_le_encard`), so no truncation occurs, the Gauss measure is
`Σ_i w_i δ_{x_i}`, and integrating against it is the `n`-point Gauss quadrature rule
(`integral_gaussMeasure_of_le_encard`). -/
noncomputable def gaussMeasure (μ : Measure ℝ) (n : ℕ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (christoffelNumber μ n i) • Measure.dirac (zeros μ n i)

theorem gaussMeasure_def (μ : Measure ℝ) (n : ℕ) :
    gaussMeasure μ n =
      ∑ i, ENNReal.ofReal (christoffelNumber μ n i) • Measure.dirac (zeros μ n i) :=
  (rfl)

/-- The Gauss measure of a set is the total weight `ENNReal.ofReal (christoffelNumber μ n i)` of
the nodes `zeros μ n i` it contains; for an orthogonality measure these weights are the
Christoffel numbers themselves. -/
theorem gaussMeasure_apply (μ : Measure ℝ) (n : ℕ) (s : Set ℝ) :
    gaussMeasure μ n s =
      ∑ i, ENNReal.ofReal (christoffelNumber μ n i) * s.indicator 1 (zeros μ n i) := by
  simp [gaussMeasure_def, Measure.dirac_apply]

instance (μ : Measure ℝ) (n : ℕ) : IsFiniteMeasure (gaussMeasure μ n) :=
  ⟨by simp [gaussMeasure_apply, ENNReal.sum_lt_top]⟩

/-- The Gauss measure is concentrated on its nodes `zeros μ n i` (which, for an orthogonality
measure, are the zeros of `monic μ n`). -/
theorem ae_gaussMeasure_mem_range_zeros (μ : Measure ℝ) (n : ℕ) :
    ∀ᵐ x ∂gaussMeasure μ n, x ∈ Set.range (zeros μ n) := by
  rw [ae_iff, gaussMeasure_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [Set.indicator_of_notMem (by simp), mul_zero]

/-- Every function is integrable for the Gauss measure, a finite sum of point masses. -/
@[simp]
theorem integrable_gaussMeasure {E : Type*} [SeminormedAddGroup E] (μ : Measure ℝ) (n : ℕ)
    (f : ℝ → E) : Integrable f (gaussMeasure μ n) := by
  rw [gaussMeasure_def]
  exact integrable_finsetSum_measure.2 fun i _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

section FiniteMoments

variable (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
include hint

/-- If `μ` has finite moments and its support has at least `n` points, integration against its
`n`-point Gauss measure is the Gauss quadrature rule: `∫ f d(Σ_i w_i δ_{x_i}) = Σ_i w_i f(x_i)`. -/
theorem integral_gaussMeasure_of_le_encard {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) (f : ℝ → E) :
    ∫ x, f x ∂gaussMeasure μ n = ∑ i, christoffelNumber μ n i • f (zeros μ n i) := by
  rw [gaussMeasure_def, ← Measure.sum_fintype,
    integral_sum_dirac_eq_tsum (fun _ => ENNReal.ofReal_ne_top) .of_finite, tsum_fintype]
  exact sum_congr rfl fun i _ => by
    rw [ENNReal.toReal_ofReal (christoffelNumber_pos_of_le_encard hint hn i).le]

/-- If `μ` has finite moments and its support has at least `n` points, its `n`-point Gauss measure
has the same integrals as `μ` for the polynomials of degree less than `2n`. -/
theorem integral_eval_gaussMeasure_of_le_encard {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard)
    {q : ℝ[X]} (hq : q.natDegree < 2 * n) :
    ∫ x, q.eval x ∂gaussMeasure μ n = ∫ x, q.eval x ∂μ := by
  simp_rw [integral_gaussMeasure_of_le_encard hint hn,
    integral_eq_sum_christoffelNumber_of_le_encard hint hn hq, smul_eq_mul]

/-- If `μ` has finite moments and its support has at least `n ≥ 1` points, its `n`-point Gauss
measure has the same total mass as `μ`. -/
theorem measureReal_gaussMeasure_univ_of_le_encard {n : ℕ} (hn0 : 0 < n)
    (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (gaussMeasure μ n).real Set.univ = μ.real Set.univ := by
  simpa using integral_eval_gaussMeasure_of_le_encard hint hn (q := 1) (by simp; omega)

/-- **The Gauss rule at the size of a finite support.** If `μ` has finite moments and its support
has exactly `n` points, its `n`-point Gauss measure is `μ` itself: the nodes are the points of the
support, and the two measures have the same moments of degree less than `2n`. -/
theorem gaussMeasure_eq_self_of_encard_eq {n : ℕ} (hn : μ.support.encard = n) :
    gaussMeasure μ n = μ := by
  have hfin := Set.finite_of_encard_eq_coe hn
  have hcard : hfin.toFinset.card = n := by
    rw [← Nat.cast_inj (R := ℕ∞), ← hfin.encard_eq_coe_toFinset_card, hn]
  have : IsFiniteMeasure μ :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).1 (by simpa using hint 0)
  refine Measure.ext_of_forall_lt_card_integral_pow_eq_of_support hfin.toFinset ?_ ?_ fun k hk ↦ ?_
  · rw [hfin.coe_toFinset]
    refine mem_ae_iff.1 ((ae_gaussMeasure_mem_range_zeros μ n).mono ?_)
    rintro _ ⟨i, rfl⟩
    exact (mem_roots_monic_iff_mem_support hint hn).1 (zeros_mem_roots_of_le_encard hint hn.ge i)
  · rw [hfin.coe_toFinset]
    exact Measure.measure_compl_support
  · simpa using integral_eval_gaussMeasure_of_le_encard hint hn.ge (q := X ^ k)
      (by rw [natDegree_X_pow]; omega)

/-- If `μ` has finite moments and its support has exactly `n` points, the Christoffel numbers of
the `n`-point rule are the masses of the points of the support. -/
theorem christoffelNumber_eq_measureReal_singleton_of_encard_eq {n : ℕ}
    (hn : μ.support.encard = n) (i : Fin n) :
    christoffelNumber μ n i = μ.real {zeros μ n i} := by
  have h : gaussMeasure μ n {zeros μ n i} = ENNReal.ofReal (christoffelNumber μ n i) := by
    rw [gaussMeasure_apply, sum_eq_single i (fun j _ hji => by
      simp [(zeros_injective_of_le_encard hint hn.ge).ne hji]) (by simp)]
    simp
  rw [gaussMeasure_eq_self_of_encard_eq hint hn] at h
  rw [measureReal_def, h,
    ENNReal.toReal_ofReal (christoffelNumber_pos_of_le_encard hint hn.ge i).le]

/-- If `μ` has finite moments, is concentrated on `[a, b]`, and its support has more than `n`
points, its `n`-point Gauss measure is concentrated on `(a, b)`. -/
theorem ae_gaussMeasure_mem_Ioo_of_lt_encard {a b : ℝ} (hab : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) {n : ℕ}
    (hn : (n : ℕ∞) < μ.support.encard) : ∀ᵐ x ∂gaussMeasure μ n, x ∈ Set.Ioo a b :=
  (ae_gaussMeasure_mem_range_zeros μ n).mono fun _ ⟨i, hi⟩ =>
    hi ▸ zeros_mem_Ioo_of_lt_encard hint hab hn i

end FiniteMoments

namespace IsOrthogonalityMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integration against the Gauss measure of an orthogonality measure is the Gauss quadrature
rule: `∫ f d(Σ_i w_i δ_{x_i}) = Σ_i w_i f(x_i)`. -/
theorem integral_gaussMeasure (hμ : IsOrthogonalityMeasure μ) (n : ℕ) (f : ℝ → E) :
    ∫ x, f x ∂gaussMeasure μ n = ∑ i, christoffelNumber μ n i • f (zeros μ n i) :=
  integral_gaussMeasure_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n) f

/-- The Gauss measure of an orthogonality measure has the same integrals as `μ` for the
polynomials of degree less than `2n`. -/
theorem integral_eval_gaussMeasure (hμ : IsOrthogonalityMeasure μ) {n : ℕ} {q : ℝ[X]}
    (hq : q.natDegree < 2 * n) :
    ∫ x, q.eval x ∂gaussMeasure μ n = ∫ x, q.eval x ∂μ :=
  integral_eval_gaussMeasure_of_le_encard hμ.integrable_pow (hμ.natCast_le_encard_support n) hq

/-- For `n ≥ 1`, the Gauss measure of an orthogonality measure has the same total mass as `μ`. -/
theorem measureReal_gaussMeasure_univ (hμ : IsOrthogonalityMeasure μ) {n : ℕ} (hn : 0 < n) :
    (gaussMeasure μ n).real Set.univ = μ.real Set.univ :=
  measureReal_gaussMeasure_univ_of_le_encard hμ.integrable_pow hn (hμ.natCast_le_encard_support n)

/-- If an orthogonality measure is concentrated on `[a, b]`, its Gauss measures are concentrated
on `(a, b)`. -/
theorem ae_gaussMeasure_mem_Ioo (hμ : IsOrthogonalityMeasure μ) {a b : ℝ}
    (hab : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (n : ℕ) : ∀ᵐ x ∂gaussMeasure μ n, x ∈ Set.Ioo a b :=
  ae_gaussMeasure_mem_Ioo_of_lt_encard hμ.integrable_pow hab (by simp [hμ.encard_support])

end IsOrthogonalityMeasure

end TauCeti.OrthogonalPolynomials
