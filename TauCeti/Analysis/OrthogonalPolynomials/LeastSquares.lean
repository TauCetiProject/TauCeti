/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.System
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space.RealQuadratic
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Least-squares approximation by orthogonal polynomials

Let `μ` be a measure on `ℝ` with pairing `⟨p, q⟩ = ∫ p q dμ` on the real
polynomials. This file proves the two extremal properties of orthogonal polynomials in `L²(μ)`.

* Assume all moments of `μ` are finite. Among the monic polynomials of degree `n`,
  the monic orthogonal polynomial `monic μ n` has the least squared norm `∫ q² dμ`.
  It is the only minimizer when the support of `μ` has at least `n` points.
* Assume moments of `μ` are finite through order `2 * n`.
  For an orthogonal system `p` with squared norms `h_k` and a function `f ∈ L²(μ)` with
  coefficients `λ_k = (∫ f p_k dμ) / h_k`, the partial sum `S_n f = ∑_{k ≤ n} λ_k p_k` is a best
  approximation of `f` in `L²(μ)` by polynomials of degree at most `n`, and every best
  approximation equals it `μ`-almost everywhere. For polynomial representation, residual
  orthogonality and uniqueness of the polynomial with orthogonal residual, it suffices that
  `f * t` be integrable for every polynomial `t` of degree at most `n`.

Both follow from Pythagoras' theorem: the residual is orthogonal to the polynomials of lower
degree, respectively of degree at most `n`. No support condition is needed for the least-squares
statements: where `h_k = 0` the polynomial `p_k` vanishes `μ`-almost everywhere, and the term
`λ_k p_k`, with the junk coefficient `λ_k = (∫ f p_k dμ) / 0 = 0`, is zero.

## Main results

* `TauCeti.OrthogonalPolynomials.pairing_self_eq_pairing_monic_add`: for a monic `q` of degree
  `n`, `⟨q, q⟩ = ⟨monic μ n, monic μ n⟩ + ⟨q - monic μ n, q - monic μ n⟩`.
* `TauCeti.OrthogonalPolynomials.pairing_monic_le`: `⟨monic μ n, monic μ n⟩ ≤ ⟨q, q⟩` for every
  monic `q` of degree `n`; `eq_monic_of_pairing_eq`: equality forces `q = monic μ n` when the
  support of `μ` has at least `n` points.
* `TauCeti.OrthogonalPolynomials.exists_partialSum_eq_eval` represents the partial sum by
  a polynomial with orthogonal residual. When the support has more than `n` points,
  `eq_of_integral_sub_mul_eval_eq_zero` gives uniqueness.
* `TauCeti.OrthogonalPolynomials.integral_sub_partialSum_mul_eval_eq_zero`: the residual
  `f - S_n f` is orthogonal to every polynomial of degree at most `n`.
* `integral_sub_mul_eval_eq_zero_iff_forall_integral_sq_sub_le` characterizes orthogonality of
  the residual by minimal squared error for `f ∈ L²(μ)`.
* `TauCeti.OrthogonalPolynomials.integral_sq_sub_eval_eq_add`: for `q` of degree at most `n`,
  `∫ (f - q)² dμ = ∫ (f - S_n f)² dμ + ∫ (S_n f - q)² dμ`.
* `TauCeti.OrthogonalPolynomials.integral_sq_sub_partialSum_le`: the least-squares property
  `∫ (f - S_n f)² dμ ≤ ∫ (f - q)² dμ`, for measurable `f`;
  `ae_eq_partialSum_of_integral_sq_sub_eq`: for `f ∈ L²(μ)`, equality forces `q = S_n f`
  `μ`-almost everywhere.

* `TauCeti.OrthogonalPolynomials.integral_sq_sum_mul_eval`: Parseval's identity
  `∫ (∑ k ∈ s, c_k p_k)² dμ = ∑ k ∈ s, c_k² h_k` for finite orthogonal combinations.
* `TauCeti.OrthogonalPolynomials.sum_normSq_mul_sq_le_integral_sq`: Bessel's inequality
  `∑ k ∈ s, h_k λ_k² ≤ ∫ f² dμ` for finite orthogonal families.

## References

* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorem 1.24, p. 8.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Encyclopedia of Mathematics and its
  Applications 71, Cambridge University Press, 1999, Theorem 5.7.1, p. 263, and Corollary 5.7.2,
  p. 264.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Encyclopedia
  of Mathematics and its Applications 98, Cambridge University Press, 2005, Theorem 2.1.5, p. 21.

The least-squares argument is adapted from B. Braams, `lean-DLMF`,
`DLMF/OrthogonalPolynomials/LeastSquaresProjection.lean` (<https://github.com/bjbraams/lean-DLMF>;
`polynomial_projection_leastSquares`).
-/

public section

open MeasureTheory Polynomial Finset

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]} {q : ℝ[X]} {f : ℝ → ℝ} {n : ℕ}

/-! ## The extremal property of the monic orthogonal polynomials -/

/-- **Pythagoras for monic polynomials.** For a measure with finite moments and a monic
polynomial `q` of degree `n`, `⟨q, q⟩ = ⟨monic μ n, monic μ n⟩ + ⟨q - monic μ n, q - monic μ n⟩`:
the difference `q - monic μ n` has degree less than `n`, so it is orthogonal to `monic μ n`. -/
theorem pairing_self_eq_pairing_monic_add (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hq : q.Monic) :
    pairing μ q q = pairing μ (monic μ q.natDegree) (monic μ q.natDegree) +
      pairing μ (q - monic μ q.natDegree) (q - monic μ q.natDegree) := by
  have horth : pairing μ (monic μ q.natDegree) (q - monic μ q.natDegree) = 0 := by
    rcases eq_or_ne (q - monic μ q.natDegree) 0 with h0 | h0
    · rw [h0, pairing_zero_right]
    · exact pairing_monic_eq_zero hint (natDegree_lt_natDegree h0 (degree_sub_lt_left
        (by rw [degree_monic, degree_eq_natDegree hq.ne_zero]) hq.ne_zero
        (by rw [hq.leadingCoeff, (monic_monic μ _).leadingCoeff])))
  nth_rewrite 1 2 [← add_sub_cancel (monic μ q.natDegree) q]
  rw [pairing_add_left hint, pairing_add_right hint, pairing_add_right hint,
    pairing_comm μ (q - monic μ q.natDegree) (monic μ q.natDegree), horth, add_zero, zero_add]

/-- **The monic extremal property.** For a measure with finite moments, `monic μ n` has the least
squared norm `∫ q² dμ` among the monic polynomials `q` of degree `n` (Gautschi,
Theorem 1.24). -/
theorem pairing_monic_le (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) (hq : q.Monic) :
    pairing μ (monic μ q.natDegree) (monic μ q.natDegree) ≤ pairing μ q q := by
  rw [pairing_self_eq_pairing_monic_add hint hq]
  exact le_add_of_nonneg_right (pairing_self_nonneg μ _)

/-- **Uniqueness of the monic minimizer.** For a measure with finite moments whose support has at
least `n` points, a monic polynomial `q` of degree `n` with `∫ q² dμ = ∫ (monic μ n)² dμ` is
`monic μ n` (Gautschi, Theorem 1.24). -/
theorem eq_monic_of_pairing_eq (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hn : (q.natDegree : ℕ∞) ≤ μ.support.encard) (hq : q.Monic)
    (h : pairing μ q q = pairing μ (monic μ q.natDegree) (monic μ q.natDegree)) :
    q = monic μ q.natDegree := by
  rw [pairing_self_eq_pairing_monic_add hint hq, add_eq_left] at h
  refine eq_monic hint hn hq rfl fun r hr ↦ ?_
  calc pairing μ q r = pairing μ (monic μ q.natDegree + (q - monic μ q.natDegree)) r := by
        rw [add_sub_cancel]
    _ = 0 := by
        rw [pairing_add_left hint, pairing_monic_eq_zero hint hr, zero_add,
          pairing_eq_zero_of_forall_mem_support
            ((pairing_self_eq_zero_iff (integrable_eval_mul_eval hint _ _)).1 h)]

/-! ## Least squares -/

/-- **Parseval's identity for a finite combination.** For polynomials pairwise orthogonal
on `s` whose weighted terms `c_k p_k` are square integrable,
`∫ (∑ k ∈ s, c_k p_k)² dμ = ∑ k ∈ s, c_k² h_k`. -/
theorem integral_sq_sum_mul_eval {s : Finset ℕ} (c : ℕ → ℝ)
    (hint : ∀ k ∈ s, MemLp (fun x ↦ c k * (p k).eval x) 2 μ)
    (hp : Set.Pairwise ↑s fun i j ↦ pairing μ (p i) (p j) = 0) :
    ∫ x, (∑ k ∈ s, c k * (p k).eval x) ^ 2 ∂μ = ∑ k ∈ s, c k ^ 2 * normSq μ p k := by
  rw [TauCeti.integral_sq_sum_of_pairwise_integral_mul_eq_zero
    hint (fun i hi j hj hij ↦ by
      simp_rw [mul_mul_mul_comm, integral_const_mul, ← pairing_def, hp hi hj hij, mul_zero])]
  simp_rw [mul_pow, integral_const_mul, normSq_def, pairing_def, sq]

/-- **Bessel's inequality.** For any finite pairwise orthogonal family of polynomials and
`f ∈ L²(μ)`, `∑ k ∈ s, h_k ((∫ f p_k dμ) / h_k)² ≤ ∫ f² dμ`
(Andrews–Askey–Roy, Corollary 5.7.2). No moment hypothesis is needed: when `h_k = 0` its
summand is zero, and otherwise `p_k` is square integrable. -/
theorem sum_normSq_mul_sq_le_integral_sq {s : Finset ℕ}
    (hp : Set.Pairwise ↑s fun i j ↦ pairing μ (p i) (p j) = 0) {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    ∑ k ∈ s, normSq μ p k * ((∫ y, f y * (p k).eval y ∂μ) / normSq μ p k) ^ 2 ≤
      ∫ x, f x ^ 2 ∂μ := by
  let c := fun k ↦ (∫ y, f y * (p k).eval y ∂μ) / normSq μ p k
  have hmem (k : ℕ) : MemLp (fun x ↦ c k * (p k).eval x) 2 μ := by
    by_cases h0 : normSq μ p k = 0
    · simp [c, h0]
    · have hpk : MemLp (fun x ↦ (p k).eval x) 2 μ :=
        (p k).continuous.aestronglyMeasurable.memLp_two_of_integral_norm_sq_ne_zero (by
          simpa only [Real.norm_eq_abs, sq_abs, normSq_def, pairing_def, ← sq] using h0)
      exact hpk.const_mul (c k)
  have hc (k : ℕ) : c k * (∫ y, f y * (p k).eval y ∂μ) = normSq μ p k * c k ^ 2 := by
    dsimp [c]
    by_cases h0 : normSq μ p k = 0
    · simp [h0]
    · field_simp
  have hS := memLp_finsetSum s fun k _ ↦ hmem k
  have hnorm : ∫ x, (∑ k ∈ s, c k * (p k).eval x) ^ 2 ∂μ =
      ∑ k ∈ s, normSq μ p k * c k ^ 2 := by
    simpa only [mul_comm] using integral_sq_sum_mul_eval c (fun k _ ↦ hmem k) hp
  have hcross : ∫ x, f x * (∑ k ∈ s, c k * (p k).eval x) ∂μ =
      ∑ k ∈ s, normSq μ p k * c k ^ 2 := by
    simp_rw [Finset.mul_sum, mul_left_comm (f _)]
    rw [integral_finsetSum s fun k _ ↦ by
      have hi : Integrable (fun x ↦ f x * (c k * (p k).eval x)) μ :=
        hf.integrable_mul (hmem k)
      simpa only [mul_left_comm] using hi]
    simp_rw [integral_const_mul, hc]
  have hnonneg := integral_nonneg (μ := μ) fun x ↦
    sq_nonneg (f x + -(∑ k ∈ s, c k * (p k).eval x))
  have hex := hf.integral_add_sq hS.neg
  simp only [Pi.neg_apply, neg_sq, mul_neg, integral_neg, hnorm, hcross] at hex
  rw [hex] at hnonneg
  linarith

/-- The residual of the partial sum is orthogonal to each member `p k`, `k ≤ n`, of the
system. Where `h_k = 0` both `∫ f p_k dμ` and the pairings with `p_k` vanish. -/
private theorem integral_sub_partialSum_mul_eval_self
    (hint : ∀ k ≤ 2 * n, Integrable (fun x : ℝ => x ^ k) μ) (hp : IsOrthogonal μ p)
    (hf : ∀ t : ℝ[X], t.natDegree ≤ n → Integrable (fun x ↦ f x * t.eval x) μ)
    {k : ℕ} (hk : k ≤ n) :
    ∫ x, (f x - ∑ j ∈ range (n + 1),
      (∫ y, f y * (p j).eval y ∂μ) / normSq μ p j * (p j).eval x) * (p k).eval x ∂μ = 0 := by
  have hfk := hf (p k) ((hp.natDegree_eq k).le.trans hk)
  have hi (j : ℕ) (hj : j ∈ range (n + 1)) :=
    integrable_eval_mul_eval_of_natDegree_le hint
      ((hp.natDegree_eq j).le.trans (Nat.lt_succ_iff.mp (mem_range.mp hj)))
      ((hp.natDegree_eq k).le.trans hk)
  simp_rw [sub_mul, sum_mul, mul_assoc]
  rw [integral_sub hfk (integrable_finsetSum _ fun j hj ↦
      (hi j hj).const_mul _),
    integral_finsetSum _ fun j hj ↦ (hi j hj).const_mul _]
  simp_rw [integral_const_mul, ← pairing_def]
  rw [sum_eq_single k (fun j _ hjk ↦ by rw [hp.pairing_eq_zero j k hjk, mul_zero])
    (fun hk' ↦ absurd (mem_range.2 (Nat.lt_succ_of_le hk)) hk'), ← normSq_def]
  rcases eq_or_ne (normSq μ p k) 0 with h0 | h0
  · rw [h0, mul_zero, sub_zero]
    rw [normSq_def] at h0
    exact integral_mul_eval_eq_zero_of_pairing_self_eq_zero
      (hi k (mem_range.mpr (by omega))) h0 f
  · rw [div_mul_cancel₀ _ h0, sub_self]

/-- For a measure with finite moments through order `2 * n` and more than `n` support points,
two polynomials of degree at most `n` whose residuals against `f` are orthogonal to all such
polynomials coincide if `f` has moments through degree `n`. -/
theorem eq_of_integral_sub_mul_eval_eq_zero
    (hint : ∀ k ≤ 2 * n, Integrable (fun x : ℝ => x ^ k) μ) (hn : (n : ℕ∞) < μ.support.encard)
    (hf : ∀ t : ℝ[X], t.natDegree ≤ n → Integrable (fun x ↦ f x * t.eval x) μ)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hporth : ∀ r : ℝ[X], r.natDegree ≤ n → ∫ x, (f x - p.eval x) * r.eval x ∂μ = 0)
    (hqorth : ∀ r : ℝ[X], r.natDegree ≤ n → ∫ x, (f x - q.eval x) * r.eval x ∂μ = 0) :
    p = q := by
  by_contra hne
  have hd : (p - q).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le hp hq)
  have hi (r : ℝ[X]) (hr : r.natDegree ≤ n) :
      Integrable (fun x ↦ (f x - r.eval x) * (p - q).eval x) μ := by
    simp_rw [sub_mul]
    exact (hf _ hd).sub (integrable_eval_mul_eval_of_natDegree_le hint hr hd)
  refine (pairing_self_pos_of_natDegree_lt
    (integrable_eval_mul_eval_of_natDegree_le hint hd hd) (sub_ne_zero.2 hne)
    ((Nat.cast_le.2 hd).trans_lt hn)).ne' ?_
  have h := integral_sub (hi q hq) (hi p hp)
  rw [hqorth _ hd, hporth _ hd, sub_zero] at h
  rw [pairing_def]
  refine Eq.trans ?_ h
  simp only [eval_sub]
  congr with x
  ring

/-- For a measure with finite moments through order `2 * n`, an orthogonal system `p`
with squared norms `h_k` and `f` with moments through degree `n`, the partial sum
`∑_{k ≤ n} ((∫ f p_k dμ) / h_k) p_k` is the evaluation of a
polynomial `s` of degree at most `n` whose residual
`f - s` is orthogonal to every polynomial of degree at most `n`. -/
theorem exists_partialSum_eq_eval (n : ℕ)
    (hint : ∀ k ≤ 2 * n, Integrable (fun x : ℝ => x ^ k) μ)
    (hp : IsOrthogonal μ p)
    (hf : ∀ t : ℝ[X], t.natDegree ≤ n → Integrable (fun x ↦ f x * t.eval x) μ) :
    ∃ s : ℝ[X], s.natDegree ≤ n ∧
      (∀ x, ∑ k ∈ range (n + 1),
        (∫ y, f y * (p k).eval y ∂μ) / normSq μ p k * (p k).eval x = s.eval x) ∧
      ∀ r : ℝ[X], r.natDegree ≤ n → ∫ x, (f x - s.eval x) * r.eval x ∂μ = 0 := by
  have hS (x : ℝ) : ∑ k ∈ range (n + 1),
      (∫ y, f y * (p k).eval y ∂μ) / normSq μ p k * (p k).eval x =
        (∑ k ∈ range (n + 1), C ((∫ y, f y * (p k).eval y ∂μ) / normSq μ p k) * p k).eval x := by
    simp only [eval_finsetSum, eval_mul, eval_C]
  have hs : (∑ k ∈ range (n + 1),
      C ((∫ y, f y * (p k).eval y ∂μ) / normSq μ p k) * p k).natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_C_mul_le _ _).trans
      ((hp.natDegree_eq k).le.trans (Nat.lt_succ_iff.1 (mem_range.1 hk)))
  refine ⟨_, hs, hS, fun r hr ↦ ?_⟩
  have hi (t : ℝ[X]) (ht : t ∈ Submodule.span ℝ (p '' Set.Iio (n + 1))) :
      Integrable (fun x ↦ (f x - (∑ k ∈ range (n + 1),
        C ((∫ y, f y * (p k).eval y ∂μ) / normSq μ p k) * p k).eval x) * t.eval x) μ := by
    rw [hp.span_image_Iio] at ht
    have htn := mem_degreeLT_succ_iff_natDegree_le.mp ht
    simp_rw [sub_mul]
    exact (hf t htn).sub (integrable_eval_mul_eval_of_natDegree_le hint hs htn)
  have hmem : r ∈ Submodule.span ℝ (p '' Set.Iio (n + 1)) := by
    rw [hp.span_image_Iio]
    exact mem_degreeLT_succ_iff_natDegree_le.mpr hr
  clear hr
  induction hmem using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨k, hk, rfl⟩ := ht
    simp_rw [← hS]
    exact integral_sub_partialSum_mul_eval_self hint hp hf (Nat.lt_succ_iff.1 hk)
  | zero => simp only [eval_zero, mul_zero, integral_zero]
  | add t u htm hum ht hu =>
    simp_rw [eval_add, mul_add]
    rw [integral_add (hi t htm) (hi u hum), ht, hu, add_zero]
  | smul a t _ ht =>
    simp_rw [eval_smul, smul_eq_mul, mul_left_comm _ a]
    rw [integral_const_mul, ht, mul_zero]

/-- **Orthogonality of the residual.** With moments through order `2 * n`, an orthogonal system
`p` and mixed moments of `f` through degree `n`, the residual `f - S_n f` of the partial sum
`S_n f = ∑_{k ≤ n} ((∫ f p_k dμ) / h_k) p_k` is orthogonal to every polynomial of degree at most
`n`. -/
theorem integral_sub_partialSum_mul_eval_eq_zero
    (hint : ∀ k ≤ 2 * n, Integrable (fun x : ℝ => x ^ k) μ)
    (hp : IsOrthogonal μ p)
    (hf : ∀ t : ℝ[X], t.natDegree ≤ n → Integrable (fun x ↦ f x * t.eval x) μ)
    (hq : q.natDegree ≤ n) :
    ∫ x, (f x - ∑ k ∈ range (n + 1),
      (∫ y, f y * (p k).eval y ∂μ) / normSq μ p k * (p k).eval x) * q.eval x ∂μ = 0 := by
  obtain ⟨s, -, hS, horth⟩ := exists_partialSum_eq_eval n hint hp hf
  simp_rw [hS]
  exact horth q hq

/-- With finite moments through order `2 * n`, a polynomial of degree at most `n` minimizes
the squared error for `f ∈ L²(μ)` exactly when its residual is orthogonal to every polynomial
of degree at most `n`. -/
theorem integral_sub_mul_eval_eq_zero_iff_forall_integral_sq_sub_le {p : ℝ[X]}
    (hint : ∀ k ≤ 2 * n, Integrable (fun x : ℝ => x ^ k) μ)
    (hf : MemLp f 2 μ) (hp : p.natDegree ≤ n) :
    (∀ r : ℝ[X], r.natDegree ≤ n → ∫ x, (f x - p.eval x) * r.eval x ∂μ = 0) ↔
      ∀ q : ℝ[X], q.natDegree ≤ n →
        ∫ x, (f x - p.eval x) ^ 2 ∂μ ≤ ∫ x, (f x - q.eval x) ^ 2 ∂μ := by
  have hres : MemLp (fun x ↦ f x - p.eval x) 2 μ :=
    hf.sub (memLp_two_eval_of_natDegree_le hint hp)
  constructor
  · intro horth q hq
    have hd := (natDegree_sub_le p q).trans (max_le hp hq)
    have hle := hres.integral_norm_sq_le_integral_norm_add_sq_of_integral_inner_eq_zero
      (𝕜 := ℝ) (memLp_two_eval_of_natDegree_le hint hd)
      (by simpa only [Real.inner_apply] using horth (p - q) hd)
    simpa only [Real.norm_eq_abs, sq_abs, eval_sub, sub_add_sub_cancel] using hle
  · intro hmin q hq
    refine hres.integral_mul_eq_zero_of_forall_integral_sq_le
      (memLp_two_eval_of_natDegree_le hint hq) fun t ↦ ?_
    have h := hmin (p - C t * q)
      ((natDegree_sub_le _ _).trans (max_le hp ((natDegree_C_mul_le _ _).trans hq)))
    simpa only [eval_sub, eval_mul, eval_C, sub_sub_eq_add_sub, add_sub_right_comm] using h

/-- **Pythagoras for the partial sum.** For moments through order `2 * n`, an orthogonal system
`p`, `f ∈ L²(μ)` and a polynomial `q` of degree at most `n`,
`∫ (f - q)² dμ = ∫ (f - S_n f)² dμ + ∫ (S_n f - q)² dμ`, where
`S_n f = ∑_{k ≤ n} ((∫ f p_k dμ) / h_k) p_k`. -/
theorem integral_sq_sub_eval_eq_add
    (hint : ∀ k ≤ 2 * n, Integrable (fun x : ℝ => x ^ k) μ)
    (hp : IsOrthogonal μ p) (hf : MemLp f 2 μ) (hq : q.natDegree ≤ n) :
    ∫ x, (f x - q.eval x) ^ 2 ∂μ =
      ∫ x, (f x - ∑ k ∈ range (n + 1),
        (∫ y, f y * (p k).eval y ∂μ) / normSq μ p k * (p k).eval x) ^ 2 ∂μ +
      ∫ x, (∑ k ∈ range (n + 1),
        (∫ y, f y * (p k).eval y ∂μ) / normSq μ p k * (p k).eval x - q.eval x) ^ 2 ∂μ := by
  obtain ⟨s, hsn, hS, horth⟩ := exists_partialSum_eq_eval n hint hp
    (fun _ ht ↦ hf.integrable_mul (memLp_two_eval_of_natDegree_le hint ht))
  simp_rw [hS]
  have hcross := horth (s - q) ((natDegree_sub_le _ _).trans (max_le hsn hq))
  have hfs : MemLp (fun x ↦ f x - s.eval x) 2 μ :=
    hf.sub (memLp_two_eval_of_natDegree_le hint hsn)
  have hsq : MemLp (fun x ↦ s.eval x - q.eval x) 2 μ :=
    (memLp_two_eval_of_natDegree_le hint hsn).sub
      (memLp_two_eval_of_natDegree_le hint hq)
  have h := hfs.integral_add_sq hsq
  simp only [sub_add_sub_cancel] at h
  simp only [eval_sub] at hcross
  rwa [hcross, mul_zero, add_zero] at h

/-- **Least squares.** For moments through order `2 * n`, an orthogonal system `p` and a
measurable function `f`, the partial sum `S_n f = ∑_{k ≤ n} ((∫ f p_k dμ) / h_k) p_k`
approximates `f` in `L²(μ)` at least as well as every polynomial `q` of degree at most `n`
(Andrews–Askey–Roy, Theorem 5.7.1; Ismail, Theorem 2.1.5). For `f ∉ L²(μ)` both integrals are
zero, as `f - S_n f` and `f - q` are not square integrable. -/
theorem integral_sq_sub_partialSum_le
    (hint : ∀ k ≤ 2 * n, Integrable (fun x : ℝ => x ^ k) μ)
    (hp : IsOrthogonal μ p) (hf : AEStronglyMeasurable f μ) (hq : q.natDegree ≤ n) :
    ∫ x, (f x - ∑ k ∈ range (n + 1),
        (∫ y, f y * (p k).eval y ∂μ) / normSq μ p k * (p k).eval x) ^ 2 ∂μ ≤
      ∫ x, (f x - q.eval x) ^ 2 ∂μ := by
  by_cases h2 : MemLp f 2 μ
  · rw [integral_sq_sub_eval_eq_add hint hp h2 hq]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hS : MemLp (fun x ↦ ∑ k ∈ range (n + 1),
        (∫ y, f y * (p k).eval y ∂μ) / normSq μ p k * (p k).eval x) 2 μ :=
      memLp_finsetSum _ fun k hk ↦
        (memLp_two_eval_of_natDegree_le hint
          ((hp.natDegree_eq k).le.trans (Nat.lt_succ_iff.1 (mem_range.1 hk)))).const_mul _
    rw [integral_undef fun hi ↦ h2 ?_]
    · exact integral_nonneg fun _ ↦ sq_nonneg _
    · have h := ((memLp_two_iff_integrable_sq (hf.sub hS.aestronglyMeasurable)).2 hi).add hS
      rwa [sub_add_cancel] at h

/-- **Uniqueness of the least-squares approximation.** A polynomial `q` of degree at most `n`
that approximates `f ∈ L²(μ)` as well as the partial sum
`S_n f = ∑_{k ≤ n} ((∫ f p_k dμ) / h_k) p_k` equals it `μ`-almost everywhere. -/
theorem ae_eq_partialSum_of_integral_sq_sub_eq
    (hint : ∀ k ≤ 2 * n, Integrable (fun x : ℝ => x ^ k) μ)
    (hp : IsOrthogonal μ p)
    (hf : MemLp f 2 μ) (hq : q.natDegree ≤ n)
    (h : ∫ x, (f x - q.eval x) ^ 2 ∂μ = ∫ x, (f x - ∑ k ∈ range (n + 1),
        (∫ y, f y * (p k).eval y ∂μ) / normSq μ p k * (p k).eval x) ^ 2 ∂μ) :
    (fun x ↦ q.eval x) =ᵐ[μ] fun x ↦ ∑ k ∈ range (n + 1),
      (∫ y, f y * (p k).eval y ∂μ) / normSq μ p k * (p k).eval x := by
  rw [integral_sq_sub_eval_eq_add hint hp hf hq, add_eq_left] at h
  obtain ⟨s, hsn, hS, -⟩ := exists_partialSum_eq_eval n hint hp
    (fun _ ht ↦ hf.integrable_mul (memLp_two_eval_of_natDegree_le hint ht))
  simp_rw [hS] at h ⊢
  have hsq : MemLp (fun x ↦ s.eval x - q.eval x) 2 μ :=
    (memLp_two_eval_of_natDegree_le hint hsn).sub
      (memLp_two_eval_of_natDegree_le hint hq)
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq.integrable_sq] at h
  filter_upwards [h] with x hx
  exact (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hx)).symm

end TauCeti.OrthogonalPolynomials
