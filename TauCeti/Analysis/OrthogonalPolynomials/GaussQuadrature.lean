/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.ChristoffelDarboux
public import TauCeti.Analysis.OrthogonalPolynomials.Zeros

/-!
# Gauss quadrature and the Christoffel numbers

For an orthogonality measure `μ` with monic orthogonal polynomials `p_n = monic μ n` and zeros
`x_1 < ⋯ < x_n` of `p_n` (`zeros μ n`), the *Christoffel numbers* are
`w_i = ∫ p_n(x) / ((x − x_i) p′_n(x_i)) dμ(x)`, the integrand being the polynomial
`p_n /ₘ (X − x_i)` divided by `p′_n(x_i)` (DLMF 18.2.37). The `n`-point Gauss quadrature rule
`∫ q dμ ≈ Σ_i w_i q(x_i)` has positive weights and is exact for every polynomial `q` of degree at
most `2n − 1`, and the weights are the reciprocals of the Christoffel function:
`w_i = 1 / K_{n−1}(x_i, x_i)`.

## Main definitions

* `TauCeti.OrthogonalPolynomials.christoffelNumber μ n i`: the Christoffel number `w_i`.

## Main results

* `TauCeti.OrthogonalPolynomials.gauss_quadrature`: `w_i > 0`, and
  `∫ q dμ = Σ_i w_i q(x_i)` for `deg q < 2n`.
* `TauCeti.OrthogonalPolynomials.christoffelNumber_eq`: `w_i = 1 / K_n(x_i, x_i)` for the zeros
  `x_i` of `p_{n+1}` and the monic Christoffel–Darboux kernel `K_n`.
* `TauCeti.OrthogonalPolynomials.sum_christoffelNumber`: `Σ_i w_i = μ(ℝ)` for `n ≥ 1`.
* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.eq_sum_C_mul_divByMonic`: Lagrange
  interpolation at the zeros of `p_n`, with the basis `p_n /ₘ (X − x_i)`.

## Implementation notes

The exactness is the classical argument: divide `q` by `p_n`, `q = s p_n + r` with `deg s < n`
and `deg r < n`; then `∫ s p_n dμ = 0` by orthogonality, `q(x_i) = r(x_i)`, and `r` is its
Lagrange interpolant at the zeros. Positivity applies exactness to `(p_n /ₘ (X − x_i))²`, and the
kernel formula applies it to `K_{n}(·, x_i)`, whose integral is `1` by the reproducing property
and which vanishes at the other zeros by the Christoffel–Darboux identity.

The argument follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/OrthogonalPolynomials/QuadratureAndKernels.lean`
(`integral_eq_sum_gaussWeight_of_natDegree_lt`, `gaussWeight_eq_integral_sq`,
`gaussWeight_inv_eq_kernel`), where the weights are defined through `Lagrange.basis`.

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

namespace IsOrthogonalityMeasure

variable (hμ : IsOrthogonalityMeasure μ)
include hμ

/-- `p_n /ₘ (X − x_i) = ∏_{j ≠ i} (X − x_j)` for the zeros `x_j` of `p_n`. -/
theorem monic_divByMonic_eq_prod (n : ℕ) (i : Fin n) :
    monic μ n /ₘ (X - C (zeros μ n i)) = ∏ j ∈ univ.erase i, (X - C (zeros μ n j)) := by
  conv_lhs => rw [hμ.monic_eq_prod_zeros n, ← mul_prod_erase _ _ (mem_univ i)]
  exact mul_divByMonic_cancel_left _ (monic_X_sub_C _)

/-- `p_n /ₘ (X − x_i)` vanishes at the other zeros `x_j`, `j ≠ i`. -/
theorem eval_monic_divByMonic_zeros_of_ne (n : ℕ) {i j : Fin n} (hji : j ≠ i) :
    (monic μ n /ₘ (X - C (zeros μ n i))).eval (zeros μ n j) = 0 := by
  rw [hμ.monic_divByMonic_eq_prod, eval_prod]
  exact prod_eq_zero (mem_erase.2 ⟨hji, mem_univ j⟩) (by simp)

/-- `p_n /ₘ (X − x_i)` does not vanish at `x_i`: the zeros of `p_n` are simple. -/
theorem eval_monic_divByMonic_zeros_ne_zero (n : ℕ) (i : Fin n) :
    (monic μ n /ₘ (X - C (zeros μ n i))).eval (zeros μ n i) ≠ 0 := by
  rw [hμ.monic_divByMonic_eq_prod, eval_prod]
  refine prod_ne_zero_iff.2 fun j hj => ?_
  rw [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact (hμ.zeros_injective n).ne (mem_erase.1 hj).1.symm

/-- `p′_n(x_i) = (p_n /ₘ (X − x_i))(x_i)` at a zero `x_i` of `p_n`. -/
theorem eval_derivative_monic_zeros (n : ℕ) (i : Fin n) :
    (derivative (monic μ n)).eval (zeros μ n i) =
      (monic μ n /ₘ (X - C (zeros μ n i))).eval (zeros μ n i) := by
  conv_lhs => rw [← mul_divByMonic_eq_iff_isRoot.2 (hμ.eval_monic_zeros n i)]
  simp [derivative_mul]

/-- **Lagrange interpolation at the zeros of `p_n`.** A polynomial `r` of degree less than `n` is
`Σ_i r(x_i) / ℓ_i(x_i) · ℓ_i` for `ℓ_i = p_n /ₘ (X − x_i)`. -/
theorem eq_sum_C_mul_divByMonic {n : ℕ} {r : ℝ[X]} (hr : r.natDegree < n) :
    r = ∑ i, C (r.eval (zeros μ n i) /
      (monic μ n /ₘ (X - C (zeros μ n i))).eval (zeros μ n i)) *
        (monic μ n /ₘ (X - C (zeros μ n i))) := by
  refine (sub_eq_zero.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (hμ.zeros_injective n)
    (fun j => ?_) ?_)).symm
  · rw [eval_sub, eval_finsetSum, sum_eq_single j (fun i _ hij => by
      rw [eval_mul, hμ.eval_monic_divByMonic_zeros_of_ne n hij.symm, mul_zero]) (by simp),
      eval_mul, eval_C, div_mul_cancel₀ _ (hμ.eval_monic_divByMonic_zeros_ne_zero n j), sub_self]
  · rw [Fintype.card_fin]
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ hr)
    refine (natDegree_sum_le_of_forall_le _ _ (n := n - 1) fun i _ => ?_).trans_lt (by omega)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_monic, natDegree_X_sub_C]

/-- **Exactness of Gauss quadrature** (DLMF 18.2.37): `∫ q dμ = Σ_i w_i q(x_i)` for every
polynomial `q` of degree less than `2n`. -/
theorem integral_eq_sum_christoffelNumber {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < 2 * n) :
    ∫ x, q.eval x ∂μ = ∑ i, christoffelNumber μ n i * q.eval (zeros μ n i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  set P := monic μ n
  have hdec := modByMonic_add_div q P
  have hs : (q /ₘ P).natDegree < n := by
    rw [natDegree_divByMonic _ (monic_monic μ n), natDegree_monic]
    omega
  have hr : (q %ₘ P).natDegree < n := by
    have := natDegree_modByMonic_lt q (monic_monic μ n) fun h => by
      have h' := congrArg natDegree h
      rw [natDegree_one, natDegree_monic] at h'
      omega
    rwa [natDegree_monic] at this
  have hqr : ∀ i, q.eval (zeros μ n i) = (q %ₘ P).eval (zeros μ n i) := fun i => by
    conv_lhs => rw [← hdec]
    rw [eval_add, eval_mul, hμ.eval_monic_zeros n i, zero_mul, add_zero]
  calc ∫ x, q.eval x ∂μ = ∫ x, (q %ₘ P).eval x + P.eval x * (q /ₘ P).eval x ∂μ := by
        conv_lhs => rw [← hdec]
        simp only [eval_add, eval_mul]
    _ = ∫ x, (q %ₘ P).eval x ∂μ + pairing μ P (q /ₘ P) := by
        rw [integral_add (hμ.integrable_eval _) (hμ.integrable_eval_mul_eval _ _), pairing_def]
    _ = ∫ x, (q %ₘ P).eval x ∂μ := by
        rw [pairing_monic_eq_zero hμ.integrable_pow hs, add_zero]
    _ = ∑ i, christoffelNumber μ n i * q.eval (zeros μ n i) := by
        conv_lhs => rw [hμ.eq_sum_C_mul_divByMonic hr]
        simp only [eval_finsetSum, eval_mul, eval_C]
        rw [integral_finsetSum _ fun i _ => (hμ.integrable_eval _).const_mul _]
        refine sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, christoffelNumber_def, hμ.eval_derivative_monic_zeros, hqr]
        ring

/-- The Christoffel numbers are positive: `w_i = ∫ ℓ_i² dμ / ℓ_i(x_i)²` for
`ℓ_i = p_n /ₘ (X − x_i)`, by exactness for `ℓ_i²`. -/
theorem christoffelNumber_pos (n : ℕ) (i : Fin n) : 0 < christoffelNumber μ n i := by
  set ℓ := monic μ n /ₘ (X - C (zeros μ n i))
  have hℓ := hμ.eval_monic_divByMonic_zeros_ne_zero n i
  have hdeg : (ℓ * ℓ).natDegree < 2 * n := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_monic, natDegree_X_sub_C]
    have := i.pos
    omega
  have h := hμ.integral_eq_sum_christoffelNumber hdeg
  rw [sum_eq_single i (fun j _ hji => by
    rw [eval_mul, hμ.eval_monic_divByMonic_zeros_of_ne n hji, zero_mul, mul_zero]) (by simp)] at h
  have hpos : 0 < ∫ x, (ℓ * ℓ).eval x ∂μ := by
    simpa only [pairing_def, eval_mul] using hμ.pairing_self_pos fun h0 => hℓ
      (by rw [show monic μ n /ₘ (X - C (zeros μ n i)) = 0 from h0, eval_zero])
  rw [h, eval_mul] at hpos
  exact (pos_iff_pos_of_mul_pos hpos).2 (mul_self_pos.2 hℓ)

end IsOrthogonalityMeasure

/-- **Gauss quadrature** (Andrews–Askey–Roy, Theorem 5.3.2; DLMF 18.2.37). For an orthogonality
measure `μ`, the Christoffel numbers are positive and the `n`-point rule at the zeros of
`monic μ n` is exact for every polynomial of degree at most `2n − 1`. -/
theorem gauss_quadrature (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    (∀ i, 0 < christoffelNumber μ n i) ∧
      ∀ q : ℝ[X], q.natDegree < 2 * n →
        ∫ x, q.eval x ∂μ = ∑ i, christoffelNumber μ n i * q.eval (zeros μ n i) :=
  ⟨hμ.christoffelNumber_pos n, fun _ hq => hμ.integral_eq_sum_christoffelNumber hq⟩

/-- **The Christoffel numbers are the reciprocals of the Christoffel function**
(Andrews–Askey–Roy, Theorem 5.6.4): for the zeros `x_i` of `p_{n+1}`,
`w_i = 1 / K_n(x_i, x_i)` with the monic kernel `K_n`. -/
theorem christoffelNumber_eq (hμ : IsOrthogonalityMeasure μ) (n : ℕ) (i : Fin (n + 1)) :
    christoffelNumber μ (n + 1) i = (cdKernel μ (monic μ) n (zeros μ (n + 1) i)
      (zeros μ (n + 1) i))⁻¹ := by
  have hp := isOrthogonal_monic hμ.integrable_pow
  set y := zeros μ (n + 1) i
  set K := ∑ ℓ ∈ range (n + 1), C ((monic μ ℓ).eval y / normSq μ (monic μ) ℓ) * monic μ ℓ
  have hK : ∀ t, K.eval t = cdKernel μ (monic μ) n t y := fun t => by
    simp only [K, eval_finsetSum, eval_mul, eval_C, sum_eval_div_normSq_mul_eval]
  have hdeg : K.natDegree < 2 * (n + 1) := by
    refine (natDegree_sum_le_of_forall_le _ _ (n := n) fun ℓ hℓ => ?_).trans_lt (by omega)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_monic]
    exact Nat.lt_succ_iff.1 (mem_range.1 hℓ)
  -- `∫ K(·, y) dμ = 1` by the reproducing property, and `K(x_j, y) = 0` for `j ≠ i`
  have h1 : ∫ t, K.eval t ∂μ = 1 := by
    have := integral_mul_cdKernel_of_natDegree_le hμ hp (n := n) (q := 1) (by simp) y
    simp only [eval_one, one_mul] at this
    simpa only [hK, cdKernel_comm μ (monic μ) n _ y] using this
  rw [hμ.integral_eq_sum_christoffelNumber hdeg, sum_eq_single i (fun j _ hji => by
    rw [hK, cdKernel_eq hμ hp n ((hμ.zeros_injective _).ne hji), hμ.eval_monic_zeros,
      hμ.eval_monic_zeros]
    simp) (by simp), hK] at h1
  exact eq_inv_of_mul_eq_one_left h1

/-- The Christoffel numbers sum to the total mass: `Σ_i w_i = μ(ℝ)` for `n ≥ 1`. -/
theorem sum_christoffelNumber (hμ : IsOrthogonalityMeasure μ) {n : ℕ} (hn : 0 < n) :
    ∑ i, christoffelNumber μ n i = μ.real Set.univ := by
  have := hμ.integral_eq_sum_christoffelNumber (q := 1) (by simp; omega)
  simpa using this.symm

end TauCeti.OrthogonalPolynomials
