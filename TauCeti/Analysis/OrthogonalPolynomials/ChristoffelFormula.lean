/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.System
import TauCeti.Algebra.Polynomial.Roots

/-!
# Christoffel's formula

Let `p` be an orthogonal system of an orthogonality measure `μ` on `ℝ`, and let
`Φ(x) = ∏_{i < m} (x - a_i)` be a polynomial with real zeros that does not change sign on the
support: `Φ ≥ 0` almost everywhere or `Φ ≤ 0` almost everywhere. *Christoffel's formula* expresses
the monic orthogonal polynomials `S_n` of the measure `|Φ| dμ` through the `p_k`: the determinant
of order `m + 1` with the rows `(p_n(a_i), …, p_{n+m}(a_i))` for `i < m` and the last row
`(p_n, …, p_{n+m})` is `k C Φ S_n`, where `k` is the leading coefficient of `p_{n+m}` and
`C = det (p_{n+j}(a_i))_{i, j < m}`. If the `a_i` are distinct, then `C ≠ 0`, so that the formula
determines `S_n`. If two of the `a_i` coincide, both sides are zero.

The zeros `a_i` may lie in the support of `μ`, and `Φ` may be negative there.

## Main results

* `TauCeti.OrthogonalPolynomials.pairing_withDensity_abs_eval_of_nonneg`,
  `TauCeti.OrthogonalPolynomials.pairing_withDensity_abs_eval_of_nonpos`: if `r ≥ 0` or `r ≤ 0`
  almost everywhere, the pairing `⟨q, s⟩` for `|r| dμ` is `⟨r q, s⟩` or `-⟨r q, s⟩` for `μ`; hence
  the two vanish together
  (`TauCeti.OrthogonalPolynomials.pairing_withDensity_abs_eval_eq_zero_iff`).
* `TauCeti.OrthogonalPolynomials.IsOrthogonal.det_eval_ne_zero`: for distinct `a_i`, the
  determinant `C` does not vanish.
* `TauCeti.OrthogonalPolynomials.IsOrthogonal.det_eq_mul_monic_withDensity`: the formula for any
  orthogonal system `p` of `μ`.
* `TauCeti.OrthogonalPolynomials.christoffel_det`: **Christoffel's formula** for the monic
  orthogonal polynomials and distinct `a_i`.

## Implementation notes

The polynomial `Φ S_n` has degree `n + m` and is orthogonal, for `μ`, to all polynomials of degree
less than `n`, so it is a linear combination of `p_n, …, p_{n+m}`. It vanishes at the `a_i`, so the
vector of the coefficients solves a linear system whose matrix is that of the formula, and the
formula is Cramer's rule for the last coefficient. This does not need the `a_i` to be distinct.

## References

* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 2.7.1, p. 37.
* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Exercise 7.12, p. 40.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorem 2.52, pp. 122–123.
-/

public section

open MeasureTheory Polynomial Matrix

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]} {m : ℕ} {a : Fin m → ℝ}

/-! ### The pairing for the density `|r|` -/

/-- If the polynomial `r` is nonnegative almost everywhere, the pairing of `q` and `s` for the
measure `|r| dμ` is the pairing of `r q` and `s` for `μ`. -/
theorem pairing_withDensity_abs_eval_of_nonneg {r : ℝ[X]} (hr : ∀ᵐ x ∂μ, 0 ≤ r.eval x)
    (q s : ℝ[X]) :
    pairing (μ.withDensity fun x ↦ ENNReal.ofReal |r.eval x|) q s = pairing μ (r * q) s := by
  rw [pairing_withDensity_abs_eval, pairing_def]
  refine integral_congr_ae ?_
  filter_upwards [hr] with x hx
  rw [abs_of_nonneg hx, eval_mul, mul_assoc]

/-- If the polynomial `r` is nonpositive almost everywhere, the pairing of `q` and `s` for the
measure `|r| dμ` is minus the pairing of `r q` and `s` for `μ`. -/
theorem pairing_withDensity_abs_eval_of_nonpos {r : ℝ[X]} (hr : ∀ᵐ x ∂μ, r.eval x ≤ 0)
    (q s : ℝ[X]) :
    pairing (μ.withDensity fun x ↦ ENNReal.ofReal |r.eval x|) q s = -pairing μ (r * q) s := by
  have h := pairing_withDensity_abs_eval_of_nonneg (r := -r) (by simpa using hr) q s
  simpa only [eval_neg, abs_neg, neg_mul, pairing_neg_left] using h

/-- If the polynomial `r` is nonnegative almost everywhere or nonpositive almost everywhere, then
`q` and `s` are orthogonal for `|r| dμ` iff `r q` and `s` are orthogonal for `μ`. -/
theorem pairing_withDensity_abs_eval_eq_zero_iff {r : ℝ[X]}
    (hr : (∀ᵐ x ∂μ, 0 ≤ r.eval x) ∨ ∀ᵐ x ∂μ, r.eval x ≤ 0) {q s : ℝ[X]} :
    pairing (μ.withDensity fun x ↦ ENNReal.ofReal |r.eval x|) q s = 0 ↔
      pairing μ (r * q) s = 0 := by
  rcases hr with hr | hr
  · rw [pairing_withDensity_abs_eval_of_nonneg hr]
  · rw [pairing_withDensity_abs_eval_of_nonpos hr, neg_eq_zero]

/-! ### Christoffel's formula -/

/-- **The determinant in Christoffel's formula does not vanish.** Let `p` be an orthogonal system
of an orthogonality measure `μ`, and let `a₀, …, a_{m-1}` be distinct real numbers such that
`∏ (x - a_i)` is nonnegative almost everywhere or nonpositive almost everywhere. Then
`det (p_{n+j}(a_i))_{i, j < m} ≠ 0`. -/
theorem IsOrthogonal.det_eval_ne_zero (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p)
    (ha : Function.Injective a)
    (hsign : (∀ᵐ x ∂μ, 0 ≤ ∏ i, (x - a i)) ∨ ∀ᵐ x ∂μ, ∏ i, (x - a i) ≤ 0) (n : ℕ) :
    (Matrix.of fun i j : Fin m ↦ (p (n + (j : ℕ))).eval (a i)).det ≠ 0 := by
  intro hdet
  have hΦ : (Lagrange.nodal Finset.univ a).Monic := Lagrange.nodal_monic
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  -- the combination `π` of `p_n, …, p_{n+m-1}` with the coefficients `v` vanishes at every `a_i`
  set π : ℝ[X] := ∑ j : Fin m, C (v j) * p (n + j) with hπ
  have hπdeg : π.degree < (n + m : ℕ) := by
    refine mem_degreeLT.1 (Submodule.sum_mem _ fun j _ ↦ ?_)
    rw [C_mul']
    refine Submodule.smul_mem _ _ (mem_degreeLT.2 ?_)
    rw [hp.degree_eq]
    exact_mod_cast Nat.add_lt_add_left j.isLt n
  obtain ⟨G, hG⟩ : Lagrange.nodal Finset.univ a ∣ π := by
    rw [Lagrange.nodal_eq, ← Finset.prod_image (s := Finset.univ) (g := a)
      (f := fun c ↦ X - C c) ha.injOn, Finset.prod_X_sub_C_dvd_iff]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, IsRoot.def]
    intro i
    simpa [hπ, eval_finsetSum, mulVec, dotProduct, mul_comm] using congrFun hMv i
  have hGdeg : G ≠ 0 → G.natDegree < n := fun hG₀ ↦ by
    have := (natDegree_lt_iff_degree_lt (hG ▸ mul_ne_zero hΦ.ne_zero hG₀)).2 hπdeg
    rw [hG, hΦ.natDegree_mul' hG₀, Lagrange.natDegree_nodal, Finset.card_fin] at this
    omega
  -- `G` is orthogonal to itself for the measure `|Φ| dμ`, so it is zero
  have hG₀ : G = 0 := by
    by_contra hG₀
    simp only [← Lagrange.eval_nodal] at hsign
    refine ((hμ.withDensity_abs_eval hΦ.ne_zero).pairing_self_pos hG₀).ne' ?_
    rw [pairing_withDensity_abs_eval_eq_zero_iff hsign, ← hG, hπ,
      pairing_sum_left hμ.integrable_pow]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [pairing_C_mul_left, hp.pairing_eq_zero_of_natDegree_lt hμ.integrable_pow
      ((hGdeg hG₀).trans_le (Nat.le_add_right n j)), mul_zero]
  refine hv (funext fun k ↦ ?_)
  have hk : pairing μ π (p (n + k)) = v k * normSq μ p (n + k) := by
    rw [hπ, pairing_sum_left hμ.integrable_pow, Finset.sum_eq_single k]
    · rw [pairing_C_mul_left, normSq_def]
    · intro j _ hjk
      rw [pairing_C_mul_left, hp.pairing_eq_zero _ _ (by simpa [Fin.val_inj] using hjk), mul_zero]
    · simp
  rw [hG, hG₀, mul_zero, pairing_zero_left] at hk
  exact (mul_eq_zero.1 hk.symm).resolve_right (hμ.normSq_pos (hp.ne_zero _)).ne'

/-- For `Φ = ∏ (x - a_i)`, `ν = |Φ| dμ` and `S = monic ν n`, the polynomial `Φ S` is a linear
combination of `p_n, …, p_{n+m}`, and the coefficient of `p_{n+m}` in it is the inverse of the
leading coefficient of `p_{n+m}`. -/
private theorem exists_prod_mul_monic_eq_sum (hμ : IsOrthogonalityMeasure μ)
    (hp : IsOrthogonal μ p)
    (hsign : (∀ᵐ x ∂μ, 0 ≤ ∏ i, (x - a i)) ∨ ∀ᵐ x ∂μ, ∏ i, (x - a i) ≤ 0) (n : ℕ) :
    ∃ c : Fin (m + 1) → ℝ, (Lagrange.nodal Finset.univ a *
      monic (μ.withDensity fun x ↦ ENNReal.ofReal |∏ i, (x - a i)|) n =
        ∑ j, C (c j) * p (n + j)) ∧ c (Fin.last m) * (p (n + m)).leadingCoeff = 1 := by
  have hΦ : (Lagrange.nodal Finset.univ a).Monic := Lagrange.nodal_monic
  simp only [← Lagrange.eval_nodal] at hsign ⊢
  set S := monic (μ.withDensity fun x ↦ ENNReal.ofReal |(Lagrange.nodal Finset.univ a).eval x|) n
  have hS : S.Monic := monic_monic _ n
  have hdeg : (Lagrange.nodal Finset.univ a * S).natDegree = n + m := by
    rw [hΦ.natDegree_mul hS, Lagrange.natDegree_nodal, Finset.card_fin, natDegree_monic, add_comm]
  have hsum : Lagrange.nodal Finset.univ a * S = ∑ j : Fin (m + 1),
      C (pairing μ (Lagrange.nodal Finset.univ a * S) (p (n + j)) / normSq μ p (n + j)) *
        p (n + j) := by
    conv_lhs => rw [eq_sum_pairing hμ hp (Lagrange.nodal Finset.univ a * S), hdeg, add_assoc,
      Finset.sum_range_add]
    rw [Finset.sum_eq_zero, zero_add, Finset.sum_range]
    intro k hk
    have horth := pairing_monic_eq_zero (hμ.withDensity_abs_eval hΦ.ne_zero).integrable_pow
      ((hp.natDegree_eq k).trans_lt (Finset.mem_range.1 hk))
    rw [(pairing_withDensity_abs_eval_eq_zero_iff hsign).1 horth, zero_div, C_0, zero_mul]
  refine ⟨_, hsum, ?_⟩
  -- compare the coefficients of degree `n + m`
  have hcoeff := (hΦ.mul hS).coeff_natDegree
  rw [hdeg, hsum, finsetSum_coeff, Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add, coeff_C_mul,
    Fin.val_last, hp.coeff_self] at hcoeff
  · exact hcoeff
  · intro j _
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [hp.natDegree_eq, Fin.val_castSucc]
    exact Nat.add_lt_add_left j.isLt n

/-- **Christoffel's formula for an orthogonal system.** Let `p` be an orthogonal system of an
orthogonality measure `μ`, and let `a₀, …, a_{m-1}` be real numbers such that `Φ = ∏ (x - a_i)` is
nonnegative almost everywhere or nonpositive almost everywhere. The determinant with the rows
`(p_n(a_i), …, p_{n+m}(a_i))` for `i < m` and the last row `(p_n, …, p_{n+m})` is `k C Φ S_n`, where
`k` is the leading coefficient of `p_{n+m}`, `C = det (p_{n+j}(a_i))_{i, j < m}`, and `S_n` is the
monic orthogonal polynomial of degree `n` of the measure `|Φ| dμ`. If two of the `a_i` coincide,
both sides are zero. -/
theorem IsOrthogonal.det_eq_mul_monic_withDensity (hμ : IsOrthogonalityMeasure μ)
    (hp : IsOrthogonal μ p)
    (hsign : (∀ᵐ x ∂μ, 0 ≤ ∏ i, (x - a i)) ∨ ∀ᵐ x ∂μ, ∏ i, (x - a i) ≤ 0) (n : ℕ) :
    (Matrix.of fun i j : Fin (m + 1) ↦
        if h : (i : ℕ) < m then C ((p (n + (j : ℕ))).eval (a ⟨i, h⟩)) else p (n + (j : ℕ))).det =
      C ((p (n + m)).leadingCoeff *
          (Matrix.of fun i j : Fin m ↦ (p (n + (j : ℕ))).eval (a i)).det) *
        (∏ i, (X - C (a i))) *
          monic (μ.withDensity fun x ↦ ENNReal.ofReal |∏ i, (x - a i)|) n := by
  rw [← Lagrange.nodal_eq]
  obtain ⟨c, hc, hlead⟩ := exists_prod_mul_monic_eq_sum hμ hp hsign n
  set S := monic (μ.withDensity fun x ↦ ENNReal.ofReal |∏ i, (x - a i)|) n
  set A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ[X] := Matrix.of fun i j ↦
    if h : (i : ℕ) < m then C ((p (n + (j : ℕ))).eval (a ⟨i, h⟩)) else p (n + (j : ℕ)) with hA
  -- the coefficients solve a linear system with the matrix `A`
  have hsys : A *ᵥ (fun j ↦ C (c j)) =
      Pi.single (Fin.last m) (Lagrange.nodal Finset.univ a * S) := by
    ext1 i
    induction i using Fin.lastCases with
    | last => simp [hA, mulVec, dotProduct, hc, mul_comm]
    | cast i =>
      have h₀ : (∑ j, C (c j) * p (n + j)).eval (a i) = 0 := by
        rw [← hc, eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ i), zero_mul]
      rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne, ← C_0, ← h₀]
      simp [hA, mulVec, dotProduct, eval_finsetSum, mul_comm]
  have hminor : A.adjugate (Fin.last m) (Fin.last m) =
      C (Matrix.of fun i j : Fin m ↦ (p (n + (j : ℕ))).eval (a i)).det := by
    rw [adjugate_fin_succ_eq_det_submatrix, RingHom.map_det, ← two_mul,
      (even_two_mul _).neg_one_pow, one_mul]
    congr 1
    ext1 i j
    simp [hA]
  -- Cramer's rule for the last coefficient
  have hcramer := congrFun (congrArg (A.adjugate *ᵥ ·) hsys) (Fin.last m)
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_single, col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hminor] at hcramer
  have hleadC : C (c (Fin.last m)) * C (p (n + m)).leadingCoeff = 1 := by
    rw [← C_mul, hlead, C_1]
  rw [C_mul]
  linear_combination C (p (n + m)).leadingCoeff * hcramer - A.det * hleadC

/-- **Christoffel's formula** (Ismail, Theorem 2.7.1). Let `μ` be an orthogonality measure with
monic orthogonal polynomials `p_n`, and let `a₀, …, a_{m-1}` be distinct real numbers such that
`Φ = ∏ (x - a_i)` is nonnegative almost everywhere or nonpositive almost everywhere. Then
`|Φ| dμ` is an orthogonality measure, `C = det (p_{n+j}(a_i))_{i, j < m}` is nonzero, and the
determinant with the rows `(p_n(a_i), …, p_{n+m}(a_i))` for `i < m` and the last row
`(p_n, …, p_{n+m})` is `C Φ S_n`, where `S_n` is the monic orthogonal polynomial of degree `n` of
`|Φ| dμ`. -/
theorem christoffel_det (hμ : IsOrthogonalityMeasure μ) (ha : Function.Injective a)
    (hsign : (∀ᵐ x ∂μ, 0 ≤ ∏ i, (x - a i)) ∨ ∀ᵐ x ∂μ, ∏ i, (x - a i) ≤ 0) (n : ℕ) :
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal |∏ i, (x - a i)|
    IsOrthogonalityMeasure ν ∧
      (Matrix.of fun i j : Fin m ↦ (monic μ (n + (j : ℕ))).eval (a i)).det ≠ 0 ∧
      (Matrix.of fun i j : Fin (m + 1) ↦
          if h : (i : ℕ) < m then C ((monic μ (n + (j : ℕ))).eval (a ⟨i, h⟩))
          else monic μ (n + (j : ℕ))).det =
        C (Matrix.of fun i j : Fin m ↦ (monic μ (n + (j : ℕ))).eval (a i)).det *
          (∏ i, (X - C (a i))) * monic ν n := by
  have hp := isOrthogonal_monic hμ.integrable_pow
  refine ⟨?_, hp.det_eval_ne_zero hμ ha hsign n, ?_⟩
  · simpa only [Lagrange.eval_nodal] using hμ.withDensity_abs_eval
      (Lagrange.nodal_ne_zero (s := Finset.univ) (v := a))
  · simpa only [(monic_monic μ _).leadingCoeff, one_mul] using
      hp.det_eq_mul_monic_withDensity hμ hsign n

end TauCeti.OrthogonalPolynomials
