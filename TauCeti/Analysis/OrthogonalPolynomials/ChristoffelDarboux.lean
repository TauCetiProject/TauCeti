/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Recurrence
import TauCeti.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence

/-!
# The Christoffel–Darboux kernel

For a sequence `p` of real polynomials and a measure `μ` on `ℝ`, with squared norms
`h_ℓ = ⟨p_ℓ, p_ℓ⟩`, the Christoffel–Darboux kernel is
`K_n(x, y) = ∑_{ℓ ≤ n} p_ℓ(x) p_ℓ(y) / h_ℓ`. It does not change when each `p_ℓ` is multiplied by
a nonzero constant.

For an orthogonal system of an orthogonality measure, with leading coefficients `k_n`, the
three-term recurrence, divided by `h_n`, is symmetric and telescopes to the
Christoffel–Darboux identity (DLMF 18.2.12)
`(x - y) K_n(x, y) = (k_n / (h_n k_{n+1})) (p_{n+1}(x) p_n(y) - p_n(x) p_{n+1}(y))`.
This is an identity of polynomials in `x`; its derivative at `x = y` is the confluent form
(DLMF 18.2.13)
`K_n(x, x) = (k_n / (h_n k_{n+1})) (p'_{n+1}(x) p_n(x) - p'_n(x) p_{n+1}(x))`.
Since `K_n(x, x) > 0`, the bracket is positive when `k_n / k_{n+1} > 0`.

The kernel reproduces polynomials of degree at most `n`:
`∫ q(y) K_n(x, y) dμ(y) = q(x)`, and it annihilates the square-integrable functions orthogonal
to `p_0, …, p_n` (DLMF 18.2.12_5). Both follow from
`∫ f(y) K_n(x, y) dμ(y) = ∑_{ℓ ≤ n} (∫ f p_ℓ dμ / h_ℓ) p_ℓ(x)`.

## Main definitions

* `TauCeti.OrthogonalPolynomials.cdKernel μ p n x y`: the Christoffel–Darboux kernel
  `K_n(x, y)`.
* `kernelPolynomial μ p y n`: the kernel polynomial `K_n(·, y)`.

## Main results

* `cdKernel_C_mul`: the kernel does not depend on the standardization.
* `sub_mul_cdKernel`, `cdKernel_eq`: the Christoffel–Darboux identity.
* `kernelPolynomial_mul_sub`: the Christoffel–Darboux identity for polynomials, DLMF 18.2.17.
* `cdKernel_self`: the confluent form.
* `cdKernel_self_pos`, `IsOrthogonalityMeasure.cdKernel_self_pos`,
  `IsOrthogonal.eval_derivative_mul_eval_sub_pos`: `K_n(x, x) > 0` for a nonzero finite measure
  and for an orthogonality measure, and `p'_{n+1} p_n - p'_n p_{n+1} > 0` when
  `k_n / k_{n+1} > 0`.
* `integral_mul_cdKernel`: the integral of a function against the kernel.
* `integral_mul_cdKernel_of_natDegree_le_of_lt_encard`: for a measure with finite moments, the
  kernel reproduces polynomials of degree at most `n` and less than the support cardinality.
* `integral_mul_cdKernel_of_natDegree_le`: the kernel reproduces polynomials of degree at most
  `n`.
* `integral_mul_cdKernel_of_orthogonal`: the kernel annihilates the square-integrable functions
  orthogonal to `p_0, …, p_n`.

## References

* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Encyclopedia of Mathematics and its
  Applications 71, Cambridge University Press, 1999: Theorem 5.2.4 and Remark 5.2.2, p. 246,
  Theorem 5.2.5 and Corollary 5.2.6, p. 247, Lemma 5.6.2, p. 260.
* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978: Ch. I,
  Theorems 4.5 and 4.6, pp. 23–24.
* *NIST Digital Library of Mathematical Functions*, §18.2(v), 18.2.12, 18.2.12_5, 18.2.13.

The kernel and the derivation of the confluent form from a polynomial identity are adapted from
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/OrthogonalPolynomials/Basic/NormsAndKernels.lean` (`christoffelDarbouxKernel`,
`christoffel_darboux_diagonal`), with AI assistance; the identity itself follows from the
three-term recurrence `X_mul_eq_recurrence` by the telescoping identity
`TauCeti.christoffelDarboux_of_recurrence`.
-/

public section

open MeasureTheory Polynomial Finset

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]}

/-- The Christoffel–Darboux kernel `K_n(x, y) = ∑_{ℓ ≤ n} p_ℓ(x) p_ℓ(y) / h_ℓ` of a sequence of
polynomials `p` and a measure `μ`, where `h_ℓ = ⟨p_ℓ, p_ℓ⟩` (DLMF 18.2.12). A member with
`h_ℓ = 0` contributes the junk value `0`. -/
noncomputable def cdKernel (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ ℓ ∈ range (n + 1), (p ℓ).eval x * (p ℓ).eval y / normSq μ p ℓ

/-- `K_n(x, y)` is the sum of the `p_ℓ(x) p_ℓ(y) / h_ℓ` over `ℓ ≤ n`. -/
theorem cdKernel_def (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) (x y : ℝ) :
    cdKernel μ p n x y = ∑ ℓ ∈ range (n + 1), (p ℓ).eval x * (p ℓ).eval y / normSq μ p ℓ :=
  (rfl)

/-- The monic kernel is the sum of products of orthonormal polynomial values.
This holds even when some squared norms vanish. -/
theorem cdKernel_monic_eq_sum_orthonormal (μ : Measure ℝ) (n : ℕ) (x y : ℝ) :
    cdKernel μ (monic μ) n x y =
      ∑ ℓ ∈ range (n + 1), (orthonormal μ ℓ).eval x * (orthonormal μ ℓ).eval y := by
  rw [cdKernel_def]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [orthonormal_def, eval_mul, eval_mul, eval_C, eval_C, mul_mul_mul_comm,
    ← sq, inv_pow, Real.sq_sqrt (normSq_nonneg _ _ _), div_eq_inv_mul]

/-- `K_0(x, y) = p_0(x) p_0(y) / h_0`. -/
@[simp]
theorem cdKernel_zero (μ : Measure ℝ) (p : ℕ → ℝ[X]) (x y : ℝ) :
    cdKernel μ p 0 x y = (p 0).eval x * (p 0).eval y / normSq μ p 0 := by
  rw [cdKernel_def, sum_range_one]

/-- `K_{n+1}(x, y) = K_n(x, y) + p_{n+1}(x) p_{n+1}(y) / h_{n+1}` (DLMF 18.2.16). -/
theorem cdKernel_succ (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) (x y : ℝ) :
    cdKernel μ p (n + 1) x y =
      cdKernel μ p n x y + (p (n + 1)).eval x * (p (n + 1)).eval y / normSq μ p (n + 1) := by
  rw [cdKernel_def, sum_range_succ, ← cdKernel_def]

/-- The kernel is symmetric: `K_n(x, y) = K_n(y, x)`. -/
theorem cdKernel_comm (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) (x y : ℝ) :
    cdKernel μ p n x y = cdKernel μ p n y x := by
  simp only [cdKernel_def]
  exact sum_congr rfl fun ℓ _ ↦ by rw [mul_comm]

/-- `K_n(x, x) ≥ 0`, for every measure and every sequence of polynomials. -/
theorem cdKernel_self_nonneg (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) (x : ℝ) :
    0 ≤ cdKernel μ p n x x := by
  rw [cdKernel_def]
  exact sum_nonneg fun ℓ _ ↦ div_nonneg (mul_self_nonneg _) (normSq_nonneg μ p ℓ)

/-- **The kernel does not depend on the standardization**: multiplying `p_ℓ` by a nonzero
constant `c_ℓ` for every `ℓ ≤ n` does not change `K_n`. -/
theorem cdKernel_C_mul (μ : Measure ℝ) (p : ℕ → ℝ[X]) {n : ℕ} {c : ℕ → ℝ}
    (hc : ∀ ℓ ≤ n, c ℓ ≠ 0) (x y : ℝ) :
    cdKernel μ (fun ℓ ↦ C (c ℓ) * p ℓ) n x y = cdKernel μ p n x y := by
  simp only [cdKernel_def, normSq_def, pairing_C_mul_left, pairing_C_mul_right, eval_mul, eval_C]
  refine sum_congr rfl fun ℓ hℓ ↦ ?_
  have := hc ℓ (mem_range_succ_iff.1 hℓ)
  field_simp

/-! ## The Christoffel–Darboux identity -/

/-- The Christoffel–Darboux identity with the constant written as `a_n / h_n`: the recurrence
divided by `h_n` is symmetric, with off-diagonal coefficients `c_n / h_n = a_{n-1} / h_{n-1}`. -/
private theorem sub_mul_cdKernel_eq_recA (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p)
    (n : ℕ) (x y : ℝ) :
    (x - y) * cdKernel μ p n x y = recA p n / normSq μ p n *
      ((p (n + 1)).eval x * (p n).eval y - (p n).eval x * (p (n + 1)).eval y) := by
  have hc (k : ℕ) : recC μ p (k + 1) / normSq μ p (k + 1) = recA p k / normSq μ p k := by
    rw [recC_succ, div_right_comm,
      mul_div_cancel_right₀ _ (hμ.normSq_pos (hp.ne_zero (k + 1))).ne']
  have hrec (k : ℕ) (z : ℝ) : recC μ p (k + 1) / normSq μ p (k + 1) * (p (k + 1)).eval z =
      ((normSq μ p k)⁻¹ * z + -(recB μ p k / normSq μ p k)) * (p k).eval z -
        recC μ p k / normSq μ p k * (p (k - 1)).eval z := by
    rw [hc]
    cases k with
    | zero =>
      have e := congrArg (eval z) (X_mul_eq_recurrence hμ hp 0).1
      simp only [eval_mul, eval_add, eval_C, eval_X] at e
      rw [recC_zero]
      linear_combination (-(normSq μ p 0)⁻¹) * e
    | succ k =>
      have e := congrArg (eval z) (X_mul_eq_recurrence hμ hp k).2
      simp only [eval_mul, eval_add, eval_C, eval_X] at e
      rw [Nat.add_sub_cancel]
      linear_combination (-(normSq μ p (k + 1))⁻¹) * e
  have h := christoffelDarboux_of_recurrence (fun k z ↦ (p k).eval z)
    (fun k ↦ recC μ p k / normSq μ p k) (fun k ↦ -(recB μ p k / normSq μ p k))
    (fun k ↦ (normSq μ p k)⁻¹) (by rw [recC_zero, zero_div]) hrec n x y
  rw [hc] at h
  rw [← h, cdKernel_def]
  exact congrArg _ (sum_congr rfl fun ℓ _ ↦ by ring)

/-- **The Christoffel–Darboux identity**, multiplied by `x - y` (DLMF 18.2.12). For an orthogonal
system `p` of an orthogonality measure `μ`, with leading coefficients `k_n` and squared norms
`h_n`, `(x - y) K_n(x, y) = (k_n / (h_n k_{n+1})) (p_{n+1}(x) p_n(y) - p_n(x) p_{n+1}(y))` for
all real `x` and `y`. -/
theorem sub_mul_cdKernel (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (n : ℕ)
    (x y : ℝ) :
    (x - y) * cdKernel μ p n x y =
      (p n).leadingCoeff / (normSq μ p n * (p (n + 1)).leadingCoeff) *
        ((p (n + 1)).eval x * (p n).eval y - (p n).eval x * (p (n + 1)).eval y) := by
  rw [sub_mul_cdKernel_eq_recA hμ hp, recA_def, div_div, mul_comm (p (n + 1)).leadingCoeff]

/-- **The Christoffel–Darboux identity** (DLMF 18.2.12; Chihara, Ch. I, Theorem 4.5;
Andrews–Askey–Roy, Theorem 5.2.4). For an orthogonal system `p` of an orthogonality measure `μ`
and `x ≠ y`,
`K_n(x, y) = (k_n / (h_n k_{n+1})) (p_{n+1}(x) p_n(y) - p_n(x) p_{n+1}(y)) / (x - y)`. -/
theorem cdKernel_eq (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (n : ℕ) {x y : ℝ}
    (hxy : x ≠ y) :
    cdKernel μ p n x y = (p n).leadingCoeff / (normSq μ p n * (p (n + 1)).leadingCoeff) *
      (((p (n + 1)).eval x * (p n).eval y - (p n).eval x * (p (n + 1)).eval y) / (x - y)) := by
  rw [← mul_div_assoc, eq_div_iff (sub_ne_zero.2 hxy), mul_comm, sub_mul_cdKernel hμ hp]

/-- The kernel `K_n(t, y)` as the value at `t` of a combination of `p_0, …, p_n`. -/
theorem sum_eval_div_normSq_mul_eval (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) (t y : ℝ) :
    ∑ ℓ ∈ range (n + 1), (p ℓ).eval y / normSq μ p ℓ * (p ℓ).eval t = cdKernel μ p n t y := by
  rw [cdKernel_def]
  exact sum_congr rfl fun ℓ _ ↦ by ring

/-- The *kernel polynomial* `q_n = ∑_{ℓ ≤ n} (p_ℓ(y) / h_ℓ) p_ℓ` at `y` of a sequence of polynomials
`p` and a measure `μ`, where `h_ℓ = ⟨p_ℓ, p_ℓ⟩` (DLMF 18.2.14). A member with `h_ℓ = 0` contributes
the junk value `0`. -/
noncomputable def kernelPolynomial (μ : Measure ℝ) (p : ℕ → ℝ[X]) (y : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ ℓ ∈ range (n + 1), C ((p ℓ).eval y / normSq μ p ℓ) * p ℓ

/-- The kernel polynomial is the sum of the `(p_ℓ(y) / h_ℓ) p_ℓ` over `ℓ ≤ n`. -/
theorem kernelPolynomial_def (μ : Measure ℝ) (p : ℕ → ℝ[X]) (y : ℝ) (n : ℕ) :
    kernelPolynomial μ p y n = ∑ ℓ ∈ range (n + 1), C ((p ℓ).eval y / normSq μ p ℓ) * p ℓ :=
  (rfl)

/-- The kernel polynomial at `y` takes the value `K_n(x, y)` at `x`. -/
@[simp]
theorem eval_kernelPolynomial (μ : Measure ℝ) (p : ℕ → ℝ[X]) (y : ℝ) (n : ℕ) (x : ℝ) :
    (kernelPolynomial μ p y n).eval x = cdKernel μ p n x y := by
  simp only [kernelPolynomial_def, eval_finsetSum, eval_mul, eval_C, sum_eval_div_normSq_mul_eval]

/-- The Christoffel–Darboux identity as an identity of polynomials in the first variable. -/
private theorem X_sub_C_mul_kernelPolynomial (hμ : IsOrthogonalityMeasure μ)
    (hp : IsOrthogonal μ p)
    (n : ℕ) (y : ℝ) :
    (X - C y) * kernelPolynomial μ p y n =
      C ((p n).leadingCoeff / (normSq μ p n * (p (n + 1)).leadingCoeff)) *
        (p (n + 1) * C ((p n).eval y) - p n * C ((p (n + 1)).eval y)) := by
  refine Polynomial.funext fun t ↦ ?_
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_kernelPolynomial]
  exact sub_mul_cdKernel hμ hp n t y

/-- **The Christoffel–Darboux identity for polynomials** (DLMF 18.2.17): for every real `y`,
`p_n(y) p_{n+1} - p_{n+1}(y) p_n = (h_n k_{n+1} / k_n) (X - y) q_n`, where `q_n` is the kernel
polynomial at `y`. -/
theorem kernelPolynomial_mul_sub (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (y : ℝ)
    (n : ℕ) :
    C ((p n).eval y) * p (n + 1) - C ((p (n + 1)).eval y) * p n =
      C (normSq μ p n * (p (n + 1)).leadingCoeff / (p n).leadingCoeff) * (X - C y) *
        kernelPolynomial μ p y n := by
  have hn := leadingCoeff_ne_zero.2 (hp.ne_zero n)
  have hn' := leadingCoeff_ne_zero.2 (hp.ne_zero (n + 1))
  have hh := (hμ.normSq_pos (hp.ne_zero n)).ne'
  rw [mul_assoc, X_sub_C_mul_kernelPolynomial hμ hp, ← mul_assoc,
    ← C_mul, div_mul_div_cancel₀ hn, div_self (mul_ne_zero hh hn'), C_1, one_mul]
  ring

/-- **The confluent Christoffel–Darboux identity** (DLMF 18.2.13; Chihara, Ch. I, Theorem 4.6;
Andrews–Askey–Roy, Theorem 5.2.5). For an orthogonal system `p` of an orthogonality measure `μ`,
`K_n(x, x) = (k_n / (h_n k_{n+1})) (p'_{n+1}(x) p_n(x) - p'_n(x) p_{n+1}(x))`. -/
theorem cdKernel_self (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (n : ℕ) (x : ℝ) :
    cdKernel μ p n x x = (p n).leadingCoeff / (normSq μ p n * (p (n + 1)).leadingCoeff) *
      ((derivative (p (n + 1))).eval x * (p n).eval x -
        (derivative (p n)).eval x * (p (n + 1)).eval x) := by
  -- differentiate the polynomial identity and evaluate at `x`
  have hd := congrArg (fun q : ℝ[X] ↦ (derivative q).eval x)
    (X_sub_C_mul_kernelPolynomial hμ hp n x)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, eval_add,
    eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
    one_mul, mul_zero, zero_add, eval_kernelPolynomial] at hd
  exact hd

/-- For an orthogonal system of a nonzero finite measure, `K_n(x, x) > 0`: the term `ℓ = 0` is
positive, since `p_0` is a nonzero constant. -/
theorem cdKernel_self_pos [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hp : IsOrthogonal μ p) (n : ℕ)
    (x : ℝ) : 0 < cdKernel μ p n x x := by
  let : NeZero μ := ⟨hμ⟩
  have hC := hp.eq_C_leadingCoeff_zero
  have h0 : (p 0).eval x ≠ 0 := by
    rw [hC, eval_C]
    exact fun h ↦ hp.ne_zero 0 (by rw [hC, h, C_0])
  rw [cdKernel_def]
  refine sum_pos' (fun ℓ _ ↦ div_nonneg (mul_self_nonneg _) (normSq_nonneg μ p ℓ))
    ⟨0, mem_range.2 n.succ_pos, ?_⟩
  refine div_pos (mul_self_pos.2 h0) ?_
  rw [normSq_def, pairing_def, hC]
  simp only [eval_C, integral_const, smul_eq_mul]
  exact mul_pos measureReal_univ_pos (mul_self_pos.2 (by rwa [hC, eval_C] at h0))

/-- `K_n(y, y) > 0` for an orthogonal system of an orthogonality measure. -/
theorem IsOrthogonalityMeasure.cdKernel_self_pos (hμ : IsOrthogonalityMeasure μ)
    (hp : IsOrthogonal μ p) (n : ℕ) (y : ℝ) : 0 < cdKernel μ p n y y := by
  have := hμ.isFiniteMeasure
  refine OrthogonalPolynomials.cdKernel_self_pos (fun h ↦ hμ.support_infinite ?_) hp n y
  simp [h]

/-- **Positivity of the Christoffel–Darboux bracket** (Andrews–Askey–Roy, Corollary 5.2.6). For
an orthogonal system `p` of an orthogonality measure with `k_n / k_{n+1} > 0`,
`p'_{n+1}(x) p_n(x) - p'_n(x) p_{n+1}(x) > 0` for every real `x`. -/
theorem IsOrthogonal.eval_derivative_mul_eval_sub_pos (hp : IsOrthogonal μ p)
    (hμ : IsOrthogonalityMeasure μ) {n : ℕ}
    (hk : 0 < (p n).leadingCoeff / (p (n + 1)).leadingCoeff) (x : ℝ) :
    0 < (derivative (p (n + 1))).eval x * (p n).eval x -
      (derivative (p n)).eval x * (p (n + 1)).eval x := by
  have hpos := hμ.cdKernel_self_pos hp n x
  rw [cdKernel_self hμ hp, mul_comm (normSq μ p n), ← div_div] at hpos
  exact (pos_iff_pos_of_mul_pos hpos).1 (div_pos hk (hμ.normSq_pos (hp.ne_zero n)))

/-! ## The reproducing property -/

/-- **The integral against the Christoffel–Darboux kernel.** If `f p_ℓ` is integrable for every
`ℓ ≤ n` with `h_ℓ ≠ 0`, then
`∫ f(y) K_n(x, y) dμ(y) = ∑_{ℓ ≤ n} (∫ f p_ℓ dμ / h_ℓ) p_ℓ(x)`. -/
theorem integral_mul_cdKernel {n : ℕ} {f : ℝ → ℝ}
    (hf : ∀ ℓ ≤ n, normSq μ p ℓ ≠ 0 → Integrable (fun y ↦ f y * (p ℓ).eval y) μ) (x : ℝ) :
    ∫ y, f y * cdKernel μ p n x y ∂μ =
      ∑ ℓ ∈ range (n + 1), (∫ y, f y * (p ℓ).eval y ∂μ) / normSq μ p ℓ * (p ℓ).eval x := by
  have hterm (ℓ : ℕ) (y : ℝ) : f y * ((p ℓ).eval x * (p ℓ).eval y / normSq μ p ℓ) =
      (p ℓ).eval x / normSq μ p ℓ * (f y * (p ℓ).eval y) := by ring
  simp only [cdKernel_def, mul_sum, hterm]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun ℓ _ ↦ by rw [integral_const_mul]; ring
  · intro ℓ hℓ
    rcases eq_or_ne (normSq μ p ℓ) 0 with h0 | h0
    · simp only [h0, div_zero, zero_mul]
      exact integrable_zero _ _ _
    · exact (hf ℓ (mem_range_succ_iff.1 hℓ) h0).const_mul _

/-- **Reproducing property of the kernel (finite support).** For a measure `μ` with finite
moments and an orthogonal system `p`, the kernel `K_n` reproduces every polynomial `q` of degree at
most `n` and strictly less than the cardinality of the support of `μ`:
`∫ q(y) K_n(x, y) dμ(y) = q(x)`. -/
theorem integral_mul_cdKernel_of_natDegree_le_of_lt_encard
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hp : IsOrthogonal μ p) {n : ℕ}
    {q : ℝ[X]} (hq : q.natDegree ≤ n) (hcard : (q.natDegree : ℕ∞) < μ.support.encard) (x : ℝ) :
    ∫ y, q.eval y * cdKernel μ p n x y ∂μ = q.eval x := by
  -- the members `p ℓ` with `deg q < ℓ ≤ n` are orthogonal to `q`
  have hsub : ∑ ℓ ∈ range (q.natDegree + 1), pairing μ q (p ℓ) / normSq μ p ℓ * (p ℓ).eval x =
      ∑ ℓ ∈ range (n + 1), pairing μ q (p ℓ) / normSq μ p ℓ * (p ℓ).eval x :=
    sum_subset (range_subset_range.2 (Nat.succ_le_succ hq)) fun ℓ _ hℓ ↦ by
      rw [pairing_comm, hp.pairing_eq_zero_of_natDegree_lt hint
        (Nat.lt_of_succ_le (not_lt.1 (mem_range.not.1 hℓ))), zero_div, zero_mul]
  rw [integral_mul_cdKernel (fun ℓ _ _ ↦ integrable_eval_mul_eval hint q (p ℓ))]
  simp only [← pairing_def]
  rw [← hsub]
  conv_rhs => rw [eq_sum_pairing_of_natDegree_lt hint hp hcard]
  simp only [eval_finsetSum, eval_mul, eval_C]

/-- **The reproducing property** (DLMF 18.2.12_5; Andrews–Askey–Roy, Lemma 5.6.2). For an
orthogonal system `p` of an orthogonality measure `μ` and a polynomial `q` of degree at most
`n`, `∫ q(y) K_n(x, y) dμ(y) = q(x)`. -/
theorem integral_mul_cdKernel_of_natDegree_le (hμ : IsOrthogonalityMeasure μ)
    (hp : IsOrthogonal μ p) {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ n) (x : ℝ) :
    ∫ y, q.eval y * cdKernel μ p n x y ∂μ = q.eval x :=
  integral_mul_cdKernel_of_natDegree_le_of_lt_encard hμ.integrable_pow hp hq
    (by simp [hμ.encard_support]) x

/-- **The kernel annihilates the orthogonal complement** (DLMF 18.2.12_5). For a
square-integrable `f` with `∫ f p_ℓ dμ = 0` for every `ℓ ≤ n`,
`∫ f(y) K_n(x, y) dμ(y) = 0`. No assumption on `μ` or `p` is needed: a member `p_ℓ` that is not
square-integrable has `h_ℓ = 0` and does not enter the kernel. -/
theorem integral_mul_cdKernel_of_orthogonal {n : ℕ} {f : ℝ → ℝ} (hf : MemLp f 2 μ)
    (horth : ∀ ℓ ≤ n, ∫ y, f y * (p ℓ).eval y ∂μ = 0) (x : ℝ) :
    ∫ y, f y * cdKernel μ p n x y ∂μ = 0 := by
  rw [integral_mul_cdKernel fun ℓ _ h ↦ hf.integrable_mul
    ((p ℓ).continuous.aestronglyMeasurable.memLp_two_of_integral_norm_sq_ne_zero
      (by simpa only [normSq_def, pairing_def, Real.norm_eq_abs, sq_abs, ← sq] using h))]
  exact sum_eq_zero fun ℓ hℓ ↦ by rw [horth ℓ (mem_range_succ_iff.1 hℓ), zero_div, zero_mul]

end TauCeti.OrthogonalPolynomials
