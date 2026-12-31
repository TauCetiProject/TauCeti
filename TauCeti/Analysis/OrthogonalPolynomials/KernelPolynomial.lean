/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.ChristoffelDarboux
import TauCeti.Analysis.OrthogonalPolynomials.Zeros

/-!
# Kernel polynomials and the Christoffel function

For a sequence `p` of real polynomials and a measure `μ` on `ℝ`, with squared norms
`h_ℓ = ⟨p_ℓ, p_ℓ⟩`, the *kernel polynomial* of degree index `n` at `y` is
`q_n = ∑_{ℓ ≤ n} (p_ℓ(y) / h_ℓ) p_ℓ`, the Christoffel–Darboux kernel `K_n(·, y)` as a polynomial in
its first variable (DLMF 18.2.14).

For an orthogonal system of an orthogonality measure, pairing with `q_n` evaluates polynomials of
degree at most `n` at `y`. This gives the bound `q(y)² ≤ K_n(y, y) ∫ q² dμ` for `deg q ≤ n`, with
equality exactly for the multiples of `q_n`, so that `1 / K_n(y, y)`, the *Christoffel function*, is
the minimum of `∫ q² dμ` over the `q` with `q(y) = 1`.

If `μ` is concentrated on one side of `y`, the kernel polynomials at `y` are an orthogonal system
for the measure `|y - x| dμ(x)`, the *Christoffel transform* of `μ` (DLMF 18.2.15). The degree of
`q_n` is then `n` because `p_n(y) ≠ 0`.

## Main results

* `kernelPolynomial_succ`: DLMF 18.2.16.
* `pairing_kernelPolynomial_of_natDegree_le_of_lt_encard`,
  `pairing_kernelPolynomial_of_natDegree_le`: the reproducing property.
* `eq_kernelPolynomial_of_pairing`: uniqueness of the kernel polynomial from its pairings.
* `sq_eval_le_cdKernel_self_mul_pairing`, `sq_eval_eq_cdKernel_self_mul_pairing_iff`: the bound on
  `q(y)²` and its equality case.
* `inv_cdKernel_self_le`, `isGreatest_sq_eval`: the extremal property of the Christoffel function,
  as a minimum and as a maximum.
* `isOrthogonal_kernelPolynomial`: the Christoffel transformation, DLMF 18.2.15.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Theorem 7.1, p. 36, and Theorem 7.3, p. 38.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 5.6.3, p. 260, and Theorem 5.6.5, p. 262.
* NIST Digital Library of Mathematical Functions, §18.2(v), <https://dlmf.nist.gov/18.2.v>.

The extremal property is adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/OrthogonalPolynomials/QuadratureAndKernels.lean`.
-/

public section

open Finset MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]} {q : ℝ[X]} {n : ℕ}

/-! ### The kernel polynomial -/

/-- `q_0 = (p_0(y) / h_0) p_0`. -/
@[simp]
theorem kernelPolynomial_zero (μ : Measure ℝ) (p : ℕ → ℝ[X]) (y : ℝ) :
    kernelPolynomial μ p y 0 = C ((p 0).eval y / normSq μ p 0) * p 0 := by
  rw [kernelPolynomial_def, sum_range_one]

/-- `q_{n+1} = q_n + (p_{n+1}(y) / h_{n+1}) p_{n+1}` (DLMF 18.2.16). -/
theorem kernelPolynomial_succ (μ : Measure ℝ) (p : ℕ → ℝ[X]) (y : ℝ) (n : ℕ) :
    kernelPolynomial μ p y (n + 1) = kernelPolynomial μ p y n +
      C ((p (n + 1)).eval y / normSq μ p (n + 1)) * p (n + 1) := by
  rw [kernelPolynomial_def, sum_range_succ, ← kernelPolynomial_def]

/-- The kernel polynomials do not depend on the standardization of `p`. -/
theorem kernelPolynomial_C_mul (μ : Measure ℝ) (p : ℕ → ℝ[X]) {c : ℕ → ℝ}
    (hc : ∀ ℓ ≤ n, c ℓ ≠ 0) (y : ℝ) :
    kernelPolynomial μ (fun ℓ ↦ C (c ℓ) * p ℓ) y n = kernelPolynomial μ p y n :=
  Polynomial.funext fun x ↦ by simp only [eval_kernelPolynomial, cdKernel_C_mul μ p hc]

/-- The kernel polynomial `q_n` has degree at most `n` if `p_ℓ` has degree at most `ℓ` for every
`ℓ ≤ n`. -/
theorem natDegree_kernelPolynomial_le (μ : Measure ℝ) (hp : ∀ ℓ ≤ n, (p ℓ).natDegree ≤ ℓ) (y : ℝ) :
    (kernelPolynomial μ p y n).natDegree ≤ n := by
  rw [kernelPolynomial_def]
  refine natDegree_sum_le_of_forall_le _ _ fun ℓ hℓ ↦ ?_
  have hℓn := mem_range_succ_iff.1 hℓ
  exact (natDegree_C_mul_le _ _).trans ((hp ℓ hℓn).trans hℓn)

/-- The kernel polynomial `K_n(·, a)` of the monic system has degree less than `n + 1`. -/
theorem natDegree_kernelPolynomial_monic_lt (a : ℝ) (μ : Measure ℝ) (n : ℕ) :
    (kernelPolynomial μ (monic μ) a n).natDegree < n + 1 :=
  Nat.lt_succ_of_le (natDegree_kernelPolynomial_le μ (fun ℓ _ ↦ (natDegree_monic μ ℓ).le) a)

/-- The coefficient of `xⁿ` in the kernel polynomial `q_n` is `p_n(y) k_n / h_n`, where `k_n` is the
leading coefficient of `p_n`, if `p_ℓ` has degree `ℓ` for every `ℓ ≤ n`. -/
theorem coeff_kernelPolynomial (μ : Measure ℝ) (hp : ∀ ℓ ≤ n, (p ℓ).natDegree = ℓ) (y : ℝ) :
    (kernelPolynomial μ p y n).coeff n =
      (p n).eval y / normSq μ p n * (p n).leadingCoeff := by
  have hlead : (p n).coeff n = (p n).leadingCoeff := by rw [leadingCoeff, hp n le_rfl]
  cases n with
  | zero => rw [kernelPolynomial_zero, coeff_C_mul, hlead]
  | succ n =>
    have h := natDegree_kernelPolynomial_le (n := n) μ
      (fun ℓ hℓ ↦ (hp ℓ (hℓ.trans n.le_succ)).le) y
    rw [kernelPolynomial_succ, coeff_add, coeff_C_mul, hlead,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h), zero_add]

/-! ### The extremal property of the Christoffel function -/

/-- **Reproducing property (finite support).** For a measure `μ` with finite moments and an
orthogonal system `p`, pairing a polynomial `q` of degree at most `n` and strictly less than the
cardinality of the support of `μ` with the kernel polynomial `q_n` at `y` evaluates `q` at `y`. -/
theorem pairing_kernelPolynomial_of_natDegree_le_of_lt_encard
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hp : IsOrthogonal μ p)
    (hq : q.natDegree ≤ n) (hcard : (q.natDegree : ℕ∞) < μ.support.encard) (y : ℝ) :
    pairing μ q (kernelPolynomial μ p y n) = q.eval y := by
  rw [pairing_def]
  simp only [eval_kernelPolynomial, cdKernel_comm μ p n _ y]
  exact integral_mul_cdKernel_of_natDegree_le_of_lt_encard hint hp hq hcard y

/-- **Reproducing property.** Pairing a polynomial of degree at most `n` with the kernel polynomial
`q_n` at `y` evaluates it at `y`. -/
theorem pairing_kernelPolynomial_of_natDegree_le (hμ : IsOrthogonalityMeasure μ)
    (hp : IsOrthogonal μ p) (hq : q.natDegree ≤ n) (y : ℝ) :
    pairing μ q (kernelPolynomial μ p y n) = q.eval y :=
  pairing_kernelPolynomial_of_natDegree_le_of_lt_encard hμ.integrable_pow hp hq
    (by simp [hμ.encard_support]) y

/-- **Uniqueness of the kernel polynomial.** For a measure `μ` with finite moments and an
orthogonal system `p`, a polynomial `q` of degree at most `n` and strictly less than the
cardinality of the support of `μ` that satisfies `⟨q, p_i⟩ = p_i(y)` for every `i ≤ n` equals
the kernel polynomial `kernelPolynomial μ p y n`. -/
theorem eq_kernelPolynomial_of_pairing
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (hp : IsOrthogonal μ p)
    (hq : q.natDegree ≤ n) (hcard : (q.natDegree : ℕ∞) < μ.support.encard) {y : ℝ}
    (hpair : ∀ i ≤ n, pairing μ q (p i) = (p i).eval y) :
    q = kernelPolynomial μ p y n := by
  rw [eq_sum_pairing_of_natDegree_lt hint hp hcard, kernelPolynomial_def]
  refine (sum_subset (range_subset_range.2 (Nat.succ_le_succ hq)) fun i _ hni ↦ ?_).trans
    (sum_congr rfl fun i hi ↦ by rw [hpair i (mem_range_succ_iff.1 hi)])
  rw [pairing_comm, hp.pairing_eq_zero_of_natDegree_lt hint
    (Nat.lt_of_succ_le (not_lt.1 (mem_range.not.1 hni))), zero_div, C_0, zero_mul]

/-- The squared norm of the kernel polynomial at `y` is `K_n(y, y)`, for an orthogonal system of
a measure with finite moments. -/
theorem pairing_kernelPolynomial_self (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hp : IsOrthogonal μ p) (y : ℝ) (n : ℕ) :
    pairing μ (kernelPolynomial μ p y n) (kernelPolynomial μ p y n) = cdKernel μ p n y y := by
  simp only [kernelPolynomial_def, pairing_sum_left hint, pairing_sum_right hint,
    pairing_C_mul_left, pairing_C_mul_right, cdKernel_def]
  refine sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [sum_eq_single ℓ (fun m _ hm ↦ by simp [hp.pairing_eq_zero ℓ m hm.symm])
    (fun h ↦ (h hℓ).elim), ← normSq_def]
  rcases eq_or_ne (normSq μ p ℓ) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- The squared distance of `K_n(y, y) q` from `q(y) q_n`, where `q_n` is the kernel polynomial
at `y`. -/
private theorem pairing_self_sub_kernelPolynomial (hμ : IsOrthogonalityMeasure μ)
    (hp : IsOrthogonal μ p) (hq : q.natDegree ≤ n) (y : ℝ) :
    pairing μ (C (cdKernel μ p n y y) * q - C (q.eval y) * kernelPolynomial μ p y n)
        (C (cdKernel μ p n y y) * q - C (q.eval y) * kernelPolynomial μ p y n) =
      cdKernel μ p n y y * (cdKernel μ p n y y * pairing μ q q - q.eval y ^ 2) := by
  simp only [pairing_sub_left hμ.integrable_pow, pairing_sub_right hμ.integrable_pow,
    pairing_C_mul_left, pairing_C_mul_right, pairing_comm μ (kernelPolynomial μ p y n) q,
    pairing_kernelPolynomial_of_natDegree_le hμ hp hq,
    pairing_kernelPolynomial_self hμ.integrable_pow hp]
  ring

/-- **The Christoffel bound**: `q(y)² ≤ K_n(y, y) ∫ q² dμ` for every polynomial `q` of degree at
most `n` and every real `y`. -/
theorem sq_eval_le_cdKernel_self_mul_pairing (hμ : IsOrthogonalityMeasure μ)
    (hp : IsOrthogonal μ p) (hq : q.natDegree ≤ n) (y : ℝ) :
    q.eval y ^ 2 ≤ cdKernel μ p n y y * pairing μ q q := by
  have h := pairing_self_sub_kernelPolynomial hμ hp hq y ▸ pairing_self_nonneg μ _
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h (hμ.cdKernel_self_pos hp n y))

/-- **Equality in the Christoffel bound** holds exactly when `q` is the multiple
`(q(y) / K_n(y, y)) q_n` of the kernel polynomial `q_n` at `y`. -/
theorem sq_eval_eq_cdKernel_self_mul_pairing_iff (hμ : IsOrthogonalityMeasure μ)
    (hp : IsOrthogonal μ p) (hq : q.natDegree ≤ n) (y : ℝ) :
    q.eval y ^ 2 = cdKernel μ p n y y * pairing μ q q ↔
      q = C (q.eval y / cdKernel μ p n y y) * kernelPolynomial μ p y n := by
  have hK := (hμ.cdKernel_self_pos hp n y).ne'
  have h := pairing_self_sub_kernelPolynomial hμ hp hq y
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at h
    have h0 : C (cdKernel μ p n y y) * q - C (q.eval y) * kernelPolynomial μ p y n = 0 :=
      by_contra fun hne ↦ (hμ.pairing_self_pos hne).ne' h
    rw [div_eq_inv_mul, C_mul, mul_assoc, ← sub_eq_zero.1 h0, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ hK, C_1, one_mul]
  · intro he
    have he' : pairing μ q q = q.eval y ^ 2 / cdKernel μ p n y y := by
      conv_lhs => rw [he, pairing_C_mul_left, pairing_C_mul_right,
        pairing_kernelPolynomial_self hμ.integrable_pow hp]
      field_simp
    rw [he', mul_div_cancel₀ _ hK]

/-- **The extremal property of the Christoffel function** (Chihara, Ch. I, Theorem 7.3;
Andrews–Askey–Roy, Theorem 5.6.5): `1 / K_n(y, y)` is the minimum of `∫ q² dμ` over the polynomials
`q` of degree at most `n` with `q(y) = 1`, attained at `K_n(·, y) / K_n(y, y)`. By
`sq_eval_eq_cdKernel_self_mul_pairing_iff` this is the only minimizer. -/
theorem inv_cdKernel_self_le (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (n : ℕ)
    (y : ℝ) :
    (∀ q : ℝ[X], q.natDegree ≤ n → q.eval y = 1 → (cdKernel μ p n y y)⁻¹ ≤ pairing μ q q) ∧
      (C (cdKernel μ p n y y)⁻¹ * kernelPolynomial μ p y n).eval y = 1 ∧
      pairing μ (C (cdKernel μ p n y y)⁻¹ * kernelPolynomial μ p y n)
        (C (cdKernel μ p n y y)⁻¹ * kernelPolynomial μ p y n) = (cdKernel μ p n y y)⁻¹ := by
  have hK := hμ.cdKernel_self_pos hp n y
  refine ⟨fun q hq h1 ↦ ?_, ?_, ?_⟩
  · have h := sq_eval_le_cdKernel_self_mul_pairing hμ hp hq y
    rwa [h1, one_pow, ← inv_le_iff_one_le_mul₀' hK] at h
  · rw [eval_mul, eval_C, eval_kernelPolynomial, inv_mul_cancel₀ hK.ne']
  · rw [pairing_C_mul_left, pairing_C_mul_right,
      pairing_kernelPolynomial_self hμ.integrable_pow hp, inv_mul_cancel₀ hK.ne', mul_one]

/-- `K_n(y, y)` is the maximum of `q(y)²` over the polynomials `q` of degree at most `n` with
`∫ q² dμ = 1`. -/
theorem isGreatest_sq_eval (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (n : ℕ)
    (y : ℝ) :
    IsGreatest ((fun q : ℝ[X] ↦ q.eval y ^ 2) '' {q | q.natDegree ≤ n ∧ pairing μ q q = 1})
      (cdKernel μ p n y y) := by
  have hK := hμ.cdKernel_self_pos hp n y
  have hs := Real.sq_sqrt hK.le
  refine ⟨⟨C (Real.sqrt (cdKernel μ p n y y))⁻¹ * kernelPolynomial μ p y n, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans
      (natDegree_kernelPolynomial_le μ (fun ℓ _ ↦ (hp.natDegree_eq ℓ).le) y)
  · rw [pairing_C_mul_left, pairing_C_mul_right,
      pairing_kernelPolynomial_self hμ.integrable_pow hp, ← mul_assoc, ← sq, inv_pow, hs,
      inv_mul_cancel₀ hK.ne']
  · simp only [eval_mul, eval_C, eval_kernelPolynomial, mul_pow, inv_pow, hs]
    rw [sq, inv_mul_cancel_left₀ hK.ne']
  · rintro _ ⟨q, ⟨hq, h1⟩, rfl⟩
    simpa only [h1, mul_one] using sq_eval_le_cdKernel_self_mul_pairing hμ hp hq y

/-! ### The Christoffel transformation -/

/-- For `m ≠ n` the kernel polynomials `q_m` and `q_n` at `y` satisfy
`∫ (x - y) q_m(x) q_n(x) dμ(x) = 0`, for every real `y`. -/
theorem pairing_X_sub_C_mul_kernelPolynomial_eq_zero (hμ : IsOrthogonalityMeasure μ)
    (hp : IsOrthogonal μ p) (y : ℝ) {m n : ℕ} (hmn : m ≠ n) :
    pairing μ ((X - C y) * kernelPolynomial μ p y m) (kernelPolynomial μ p y n) = 0 := by
  wlog h : m < n generalizing m n
  · have h' := this hmn.symm (hmn.lt_or_gt.resolve_left h)
    simp only [pairing_def, eval_mul] at h' ⊢
    rw [← h']
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [pairing_kernelPolynomial_of_natDegree_le hμ hp]
  · simp
  · have h := natDegree_kernelPolynomial_le (n := m) μ (fun ℓ _ ↦ (hp.natDegree_eq ℓ).le) y
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C]
    omega

/-- **The Christoffel transformation** (DLMF 18.2.15; Chihara, Ch. I, Theorem 7.1). Let `p` be an
orthogonal system of an orthogonality measure `μ` that is concentrated on `(-∞, y]` or on
`[y, ∞)`. Then `|y - x| dμ(x)` is an orthogonality measure and the kernel polynomials at `y` are an
orthogonal system for it. -/
theorem isOrthogonal_kernelPolynomial (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p)
    {y : ℝ} (hy : (∀ᵐ x ∂μ, x ≤ y) ∨ ∀ᵐ x ∂μ, y ≤ x) :
    IsOrthogonalityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal |y - x|) ∧
      IsOrthogonal (μ.withDensity fun x ↦ ENNReal.ofReal |y - x|) (kernelPolynomial μ p y) := by
  have hw : (fun x ↦ ENNReal.ofReal |y - x|) = fun x ↦ ENNReal.ofReal |(X - C y).eval x| := by
    simp only [eval_sub, eval_X, eval_C, abs_sub_comm y]
  rw [hw]
  have hcoeff (n : ℕ) : (kernelPolynomial μ p y n).coeff n ≠ 0 := by
    rw [coeff_kernelPolynomial μ fun ℓ _ ↦ hp.natDegree_eq ℓ]
    exact mul_ne_zero (div_ne_zero (hp.eval_ne_zero_of_ae_le hμ hy n)
      (hμ.normSq_pos (hp.ne_zero n)).ne') (leadingCoeff_ne_zero.2 (hp.ne_zero n))
  have horth {m n : ℕ} (hmn : m ≠ n) : pairing
      (μ.withDensity fun x ↦ ENNReal.ofReal |(X - C y).eval x|)
      (kernelPolynomial μ p y m) (kernelPolynomial μ p y n) = 0 := by
    have h := pairing_X_sub_C_mul_kernelPolynomial_eq_zero hμ hp y hmn
    simp only [pairing_def, eval_mul, mul_assoc] at h
    rw [pairing_withDensity_abs_eval]
    rcases hy with hy | hy
    · rw [← neg_eq_zero, ← integral_neg, ← h]
      refine integral_congr_ae (hy.mono fun x hx ↦ ?_)
      simp only [eval_sub, eval_X, eval_C, abs_of_nonpos (sub_nonpos.2 hx), neg_mul, neg_neg]
    · rw [← h]
      refine integral_congr_ae (hy.mono fun x hx ↦ ?_)
      simp only [eval_sub, eval_X, eval_C, abs_of_nonneg (sub_nonneg.2 hx)]
  refine ⟨hμ.withDensity_abs_eval (X_sub_C_ne_zero y), fun n ↦ ?_, fun n h ↦ ?_, fun _ _ ↦ horth⟩
  · exact (natDegree_kernelPolynomial_le μ (fun ℓ _ ↦ (hp.natDegree_eq ℓ).le) y).antisymm
      (le_natDegree_of_ne_zero (hcoeff n))
  · exact hcoeff n (by rw [h, coeff_zero])

end TauCeti.OrthogonalPolynomials
