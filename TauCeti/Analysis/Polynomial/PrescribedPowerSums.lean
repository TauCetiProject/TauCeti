/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.PrescribedPowerSums
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Analysis.Polynomial.L1Norm
import TauCeti.Analysis.Polynomial.Monic.RootBound

/-!
# Bounds on Newton coefficients and on the roots of the Newton polynomial

Let `M : ℕ → K` be a sequence in `ℝ` or `ℂ` with `‖M k‖ ≤ V Rᵏ` for `k ≥ 1`, as for the
moments `M k = ∫ wᵏ dσ` of a signed measure `σ` of total variation at most `V` carried by the
closed disc of radius `R`. This file bounds the Newton coefficients `b_j` of `M`
(`TauCeti.newtonCoeff`) and the roots of the Newton polynomial
`P = Xᵐ - b₁ Xᵐ⁻¹ + ⋯ + (-1)ᵐ bₘ` (`TauCeti.newtonPolynomial`) in terms of `V` and `R` alone:

* `‖b_j‖ ≤ ((V + 1) R)ʲ` (`TauCeti.norm_newtonCoeff_le`);
* every root `z` of `P` satisfies `‖z‖ ≤ 2 (V + 1) R`
  (`TauCeti.norm_le_of_mem_roots_newtonPolynomial`).

Only finitely many moments enter: the bound on `b_j` uses `1 ≤ k ≤ j`, the bound on the roots
uses `1 ≤ k ≤ m`.

The Newton coefficients are polynomials in the moments, so they depend smoothly on moments that
depend smoothly on a parameter (`TauCeti.contDiffAt_newtonCoeff`).

Both bounds are homogeneous in `R`, as they must be: rescaling the points by `t` multiplies `M k`
by `tᵏ` and `b_j` by `tʲ`. They hold whatever the sequence is, before `P` is known to
approximate any point configuration, and they depend on no lower bound on the masses. The first
follows from Newton's recursion `j b_j = ∑_{k=1}^{j} (-1)^(k-1) b_{j-k} M_k` by induction and the
geometric sum `V ∑_{i<j} (V + 1)ⁱ = (V + 1)ʲ - 1`; the second from the first and Fujiwara's root
bound `Polynomial.IsRoot.norm_le_two_mul`.

On bounded sequences the Newton coefficients are Lipschitz, with a bound of the same homogeneous
shape: if `‖M k‖ ≤ V Rᵏ` and `‖M' k - M k‖ ≤ δ Rᵏ` with `δ ≤ 1` for `1 ≤ k ≤ j`, then
`‖b_j(M') - b_j(M)‖ ≤ δ ((2V + 3) R)ʲ` (`TauCeti.norm_newtonCoeff_sub_le`), so the coefficients
of `Xⁱ` in the Newton polynomials of degree `m` differ by at most `δ ((2V + 3) R)^(m - i)`
(`TauCeti.norm_coeff_newtonPolynomial_sub_coeff_newtonPolynomial_le`). This controls how far the
Newton polynomial moves when the moments move a little. On the closed disc of radius `R` the
Newton polynomial itself is at most `(m + 1) ((V + 1) R)ᵐ`
(`TauCeti.norm_eval_newtonPolynomial_le`), and the two Newton polynomials differ by at most
`(m + 1) δ ((2V + 3) R)ᵐ` (`TauCeti.norm_eval_newtonPolynomial_sub_eval_newtonPolynomial_le`).

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford (1995), Ch. I,
  §2.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {K : Type*} [RCLike K]

/-- **Newton coefficients of a bounded sequence.** If `‖M k‖ ≤ V Rᵏ` for every `1 ≤ k ≤ j`, with
`V, R ≥ 0`, then the `j`-th Newton coefficient of `M` satisfies `‖b_j‖ ≤ ((V + 1) R)ʲ`. -/
theorem norm_newtonCoeff_le {M : ℕ → K} {V R : ℝ} (hV : 0 ≤ V) (hR : 0 ≤ R) {j : ℕ}
    (hM : ∀ k ≠ 0, k ≤ j → ‖M k‖ ≤ V * R ^ k) : ‖newtonCoeff M j‖ ≤ ((V + 1) * R) ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  -- Newton's recursion bounds `j ‖b_j‖` by `∑_{i<j} ((V + 1) R)ⁱ V R^(j-i) = ((V + 1)ʲ - 1) Rʲ`.
  have hsum : (j : ℝ) * ‖newtonCoeff M j‖ ≤
      ∑ i ∈ range j, R ^ j * ((V + 1) ^ i * (V + 1 - 1)) := by
    have h := congrArg norm (mul_newtonCoeff_eq_sum M j)
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, RCLike.norm_natCast] at h
    rw [h, sum_filter, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => if i < j then (-1) ^ i * newtonCoeff M i * M k else 0), sum_range_succ,
      ite_eq_right (lt_irrefl j), add_zero]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [mem_range] at hi
    rw [ite_eq_left hi]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc ‖newtonCoeff M i‖ * ‖M (j - i)‖ ≤ ((V + 1) * R) ^ i * (V * R ^ (j - i)) := by
          gcongr
          exacts [ih i hi fun k hk hki => hM k hk (hki.trans hi.le), hM _ (by omega) (by omega)]
      _ = R ^ j * ((V + 1) ^ i * (V + 1 - 1)) := by
        rw [mul_pow, ← pow_sub_mul_pow R hi.le]
        ring
  rw [← mul_sum, ← sum_mul, geom_sum_mul] at hsum
  calc ‖newtonCoeff M j‖ ≤ (j : ℝ) * ‖newtonCoeff M j‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj)
    _ ≤ R ^ j * ((V + 1) ^ j - 1) := by simpa using hsum
    _ ≤ ((V + 1) * R) ^ j := by
      rw [mul_pow, mul_comm]
      gcongr
      linarith

/-- **Roots of the Newton polynomial of a bounded sequence.** If `‖M k‖ ≤ V Rᵏ` for every
`1 ≤ k ≤ m`, with `V, R ≥ 0`, then every root `z` of the Newton polynomial
`Xᵐ - b₁ Xᵐ⁻¹ + ⋯ + (-1)ᵐ bₘ` of `M` satisfies `‖z‖ ≤ 2 (V + 1) R`. -/
theorem norm_le_of_mem_roots_newtonPolynomial {M : ℕ → K} {V R : ℝ} (hV : 0 ≤ V) (hR : 0 ≤ R)
    {m : ℕ} (hM : ∀ k ≠ 0, k ≤ m → ‖M k‖ ≤ V * R ^ k) {z : K}
    (hz : z ∈ (newtonPolynomial M m).roots) :
    ‖z‖ ≤ 2 * ((V + 1) * R) := by
  refine IsRoot.norm_le_two_mul (monic_newtonPolynomial M m) (fun i hi => ?_)
    (isRoot_of_mem_roots hz)
  rw [natDegree_newtonPolynomial] at hi ⊢
  have h := coeff_newtonPolynomial_sub M (Nat.sub_le m i)
  rw [Nat.sub_sub_self hi.le] at h
  simpa [h] using norm_newtonCoeff_le hV hR fun k hk hki => hM k hk (hki.trans (Nat.sub_le m i))

/-- **Newton coefficients are Lipschitz on bounded sequences.** If `‖M k‖ ≤ V Rᵏ` and
`‖M' k - M k‖ ≤ δ Rᵏ` for every `1 ≤ k ≤ j`, with `V, R ≥ 0` and `0 ≤ δ ≤ 1`, then the `j`-th
Newton coefficients of `M` and `M'` satisfy `‖b_j(M') - b_j(M)‖ ≤ δ ((2V + 3) R)ʲ`. -/
theorem norm_newtonCoeff_sub_le {M M' : ℕ → K} {V R δ : ℝ} (hV : 0 ≤ V) (hR : 0 ≤ R)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1) {j : ℕ} (hM : ∀ k ≠ 0, k ≤ j → ‖M k‖ ≤ V * R ^ k)
    (hM' : ∀ k ≠ 0, k ≤ j → ‖M' k - M k‖ ≤ δ * R ^ k) :
    ‖newtonCoeff M' j - newtonCoeff M j‖ ≤ δ * ((2 * V + 3) * R) ^ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using hδ₀
  -- Each term `b'_{j-l} M'_l - b_{j-l} M_l = b'_{j-l} (M'_l - M_l) + (b'_{j-l} - b_{j-l}) M_l` of
  -- Newton's recursion is at most `δ (V + 1) (2V + 3)^(j-1) Rʲ`, by the induction hypothesis and
  -- `‖b'_i‖ ≤ ((V + 2) R)ⁱ` (the moments of `M'` are at most `(V + 1) Rᵏ`).
  have hterm (l : ℕ) (hl : l ∈ Icc 1 j) :
      ‖(-1) ^ (l - 1) * newtonCoeff M' (j - l) * M' l -
          (-1) ^ (l - 1) * newtonCoeff M (j - l) * M l‖ ≤
        δ * (V + 1) * (2 * V + 3) ^ (j - 1) * R ^ j := by
    rw [mem_Icc] at hl
    have hpow : (2 * V + 3) ^ (j - l) ≤ (2 * V + 3) ^ (j - 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hb' : ‖newtonCoeff M' (j - l)‖ ≤ (2 * V + 3) ^ (j - 1) * R ^ (j - l) := by
      refine (norm_newtonCoeff_le (V := V + 1) (by linarith) hR fun k hk hkj ↦ ?_).trans ?_
      · nlinarith [norm_le_norm_sub_add (M' k) (M k), hM' k hk (by omega), hM k hk (by omega),
          pow_nonneg hR k]
      · rw [mul_pow]
        gcongr
        exact (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hpow
    have hb : ‖newtonCoeff M' (j - l) - newtonCoeff M (j - l)‖ ≤
        δ * ((2 * V + 3) ^ (j - 1) * R ^ (j - l)) :=
      (ih (j - l) (by omega) (fun k hk _ ↦ hM k hk (by omega))
        fun k hk _ ↦ hM' k hk (by omega)).trans (by rw [mul_pow]; gcongr)
    rw [mul_assoc, mul_assoc, ← mul_sub]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [show newtonCoeff M' (j - l) * M' l - newtonCoeff M (j - l) * M l =
        newtonCoeff M' (j - l) * (M' l - M l) +
          (newtonCoeff M' (j - l) - newtonCoeff M (j - l)) * M l by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul hb' (hM' l (by omega) hl.2) (norm_nonneg _) (by positivity))
      (mul_le_mul hb (hM l (by omega) hl.2) (norm_nonneg _) (by positivity))).trans_eq ?_
    rw [← pow_sub_mul_pow R hl.2]
    ring
  have hsum : (j : ℝ) * ‖newtonCoeff M' j - newtonCoeff M j‖ ≤
      j * (δ * (V + 1) * (2 * V + 3) ^ (j - 1) * R ^ j) := by
    have h := congrArg norm (show (j : K) * (newtonCoeff M' j - newtonCoeff M j) =
        ∑ l ∈ Icc 1 j, ((-1) ^ (l - 1) * newtonCoeff M' (j - l) * M' l -
          (-1) ^ (l - 1) * newtonCoeff M (j - l) * M l) by
      rw [mul_sub, mul_newtonCoeff_eq_sum_Icc, mul_newtonCoeff_eq_sum_Icc, sum_sub_distrib])
    rw [norm_mul, RCLike.norm_natCast] at h
    rw [h]
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq ?_)
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  calc ‖newtonCoeff M' j - newtonCoeff M j‖ ≤ δ * (V + 1) * (2 * V + 3) ^ (j - 1) * R ^ j :=
        le_of_mul_le_mul_left hsum (Nat.cast_pos.2 (Nat.pos_of_ne_zero hj))
    _ ≤ δ * (2 * V + 3) * (2 * V + 3) ^ (j - 1) * R ^ j := by gcongr <;> linarith
    _ = _ := by rw [mul_assoc δ, ← pow_succ', Nat.sub_add_cancel (by omega), mul_pow, mul_assoc]

/-- **The Newton polynomial is Lipschitz on bounded sequences.** If `‖M k‖ ≤ V Rᵏ` and
`‖M' k - M k‖ ≤ δ Rᵏ` for every `1 ≤ k ≤ m`, with `V, R ≥ 0` and `0 ≤ δ ≤ 1`, then the
coefficients of `Xⁱ` in the Newton polynomials of degree `m` of `M` and `M'` differ by at most
`δ ((2V + 3) R)^(m - i)`. -/
theorem norm_coeff_newtonPolynomial_sub_coeff_newtonPolynomial_le {M M' : ℕ → K} {V R δ : ℝ}
    (hV : 0 ≤ V) (hR : 0 ≤ R) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1) {m : ℕ}
    (hM : ∀ k ≠ 0, k ≤ m → ‖M k‖ ≤ V * R ^ k) (hM' : ∀ k ≠ 0, k ≤ m → ‖M' k - M k‖ ≤ δ * R ^ k)
    (i : ℕ) :
    ‖(newtonPolynomial M' m).coeff i - (newtonPolynomial M m).coeff i‖ ≤
      δ * ((2 * V + 3) * R) ^ (m - i) := by
  rcases lt_trichotomy i m with hi | rfl | hi
  · -- Below the degree the coefficients are `± b_{m-i}`.
    obtain ⟨j, hj, rfl⟩ : ∃ j ≤ m, i = m - j := ⟨m - i, Nat.sub_le m i, by omega⟩
    rw [coeff_newtonPolynomial_sub M' hj, coeff_newtonPolynomial_sub M hj, ← mul_sub]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [Nat.sub_sub_self hj]
    exact norm_newtonCoeff_sub_le hV hR hδ₀ hδ (fun k hk hkj ↦ hM k hk (hkj.trans hj))
      fun k hk hkj ↦ hM' k hk (hkj.trans hj)
  · -- Both polynomials are monic of degree `m`.
    have h := (monic_newtonPolynomial M' i).coeff_natDegree
    have h' := (monic_newtonPolynomial M i).coeff_natDegree
    rw [natDegree_newtonPolynomial] at h h'
    rw [h, h', sub_self, norm_zero]
    positivity
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_newtonPolynomial M' m).trans_lt hi),
      coeff_eq_zero_of_natDegree_lt ((natDegree_newtonPolynomial M m).trans_lt hi), sub_self,
      norm_zero]
    positivity

/-- **Values of the Newton polynomial on a disc.** If `‖M k‖ ≤ V Rᵏ` for every `1 ≤ k ≤ m`, with
`V ≥ 0`, then the Newton polynomial of degree `m` of `M` is bounded by `(m + 1) ((V + 1) R)ᵐ`
on the closed disc of radius `R`. -/
theorem norm_eval_newtonPolynomial_le {M : ℕ → K} {V R : ℝ} (hV : 0 ≤ V) {m : ℕ}
    (hM : ∀ k ≠ 0, k ≤ m → ‖M k‖ ≤ V * R ^ k) {w : K} (hw : ‖w‖ ≤ R) :
    ‖(newtonPolynomial M m).eval w‖ ≤ (m + 1) * ((V + 1) * R) ^ m := by
  have hR : 0 ≤ R := (norm_nonneg w).trans hw
  -- The coefficient of `Xⁱ` is `± b_{m-i}`, of norm at most `((V + 1) R)^(m-i)`.
  have hc (i : ℕ) (hi : i ≤ m) :
      ‖(newtonPolynomial M m).coeff i‖ ≤ (V + 1) ^ m * R ^ (m - i) := by
    have h := coeff_newtonPolynomial_sub M (Nat.sub_le m i)
    rw [Nat.sub_sub_self hi] at h
    rw [h, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_newtonCoeff_le hV hR fun k hk hki ↦ hM k hk (hki.trans (Nat.sub_le m i))).trans ?_
    rw [mul_pow]
    gcongr
    · linarith
    · exact Nat.sub_le m i
  refine (Polynomial.norm_eval_le_add_one_mul_mul_pow (natDegree_newtonPolynomial M m).le hc
    hw).trans_eq ?_
  rw [mul_pow, mul_assoc]

/-- **Values of the Newton polynomial are Lipschitz on bounded sequences, uniformly on a disc.**
If `‖M k‖ ≤ V Rᵏ` and `‖M' k - M k‖ ≤ δ Rᵏ` for every `1 ≤ k ≤ m`, with `V ≥ 0` and `0 ≤ δ ≤ 1`,
then at every point `w` of the closed disc of radius `R` the values of the Newton polynomials of
degree `m` of `M` and `M'` differ by at most `(m + 1) δ ((2V + 3) R)ᵐ`. -/
theorem norm_eval_newtonPolynomial_sub_eval_newtonPolynomial_le {M M' : ℕ → K} {V R δ : ℝ}
    (hV : 0 ≤ V) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1) {m : ℕ}
    (hM : ∀ k ≠ 0, k ≤ m → ‖M k‖ ≤ V * R ^ k) (hM' : ∀ k ≠ 0, k ≤ m → ‖M' k - M k‖ ≤ δ * R ^ k)
    {w : K} (hw : ‖w‖ ≤ R) :
    ‖(newtonPolynomial M' m).eval w - (newtonPolynomial M m).eval w‖ ≤
      (m + 1) * δ * ((2 * V + 3) * R) ^ m := by
  have hR : 0 ≤ R := (norm_nonneg w).trans hw
  have hdeg : (newtonPolynomial M' m - newtonPolynomial M m).natDegree ≤ m :=
    (natDegree_sub_le _ _).trans (by simp)
  have hc (i : ℕ) (_ : i ≤ m) :
      ‖(newtonPolynomial M' m - newtonPolynomial M m).coeff i‖ ≤
        δ * (2 * V + 3) ^ m * R ^ (m - i) := by
    rw [coeff_sub]
    refine (norm_coeff_newtonPolynomial_sub_coeff_newtonPolynomial_le hV hR hδ₀ hδ hM hM' i).trans
      ?_
    rw [mul_pow, ← mul_assoc]
    gcongr
    · linarith
    · exact Nat.sub_le m i
  rw [← eval_sub]
  refine (Polynomial.norm_eval_le_add_one_mul_mul_pow hdeg hc hw).trans_eq ?_
  rw [mul_pow]
  ring

/-- **Uniform convergence of Newton polynomials.** Let `M i x` be sequences depending on a
parameter `x` and converging, along a filter and uniformly in `x ∈ s`, to sequences `M₀ x` with
`‖M₀ x k‖ ≤ V Rᵏ` for `1 ≤ k ≤ m`. Then every coefficient of the Newton polynomial of degree `m`
of `M i x` converges uniformly on `s` to that of `M₀ x`. -/
theorem tendstoUniformlyOn_coeff_newtonPolynomial {ι X : Type*} {l : Filter ι} {s : Set X}
    {M : ι → X → ℕ → K} {M₀ : X → ℕ → K} {V R : ℝ} {m : ℕ} (hV : 0 ≤ V) (hR : 0 ≤ R)
    (hM₀ : ∀ x ∈ s, ∀ k ≠ 0, k ≤ m → ‖M₀ x k‖ ≤ V * R ^ k)
    (hM : ∀ k ≠ 0, k ≤ m → TendstoUniformlyOn (fun i x ↦ M i x k) (fun x ↦ M₀ x k) l s)
    (j : ℕ) :
    TendstoUniformlyOn (fun i x ↦ (newtonPolynomial (M i x) m).coeff j)
      (fun x ↦ (newtonPolynomial (M₀ x) m).coeff j) l s := by
  -- With `R₁ = max R 1 ≥ 1`, moments within `δ ≤ 1` are within `δ R₁ᵏ`, and the Lipschitz bound
  -- moves the coefficient of `Xʲ` by at most `δ C` with `C = ((2V + 3) R₁)^(m - j)`.
  set R₁ := max R 1
  set C := ((2 * V + 3) * R₁) ^ (m - j)
  have hR₁ : 1 ≤ R₁ := le_max_right R 1
  have hC : 0 < C := pow_pos (mul_pos (by linarith) (by linarith)) _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set δ := min 1 (ε / (2 * C))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hev : ∀ᶠ i in l, ∀ k ∈ Finset.Icc 1 m, ∀ x ∈ s, dist (M₀ x k) (M i x k) < δ :=
    (Finset.eventually_all _).2 fun k hk ↦ Metric.tendstoUniformlyOn_iff.1
      (hM k (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hk).1) (Finset.mem_Icc.1 hk).2) δ hδ
  filter_upwards [hev] with i hi x hx
  rw [dist_eq_norm, ← norm_neg, neg_sub]
  have hlip := norm_coeff_newtonPolynomial_sub_coeff_newtonPolynomial_le hV (hR.trans
    (le_max_left R 1)) hδ.le (min_le_left _ _) (M := M₀ x) (M' := M i x)
    (fun k hk hkm ↦ (hM₀ x hx k hk hkm).trans (by gcongr; exact le_max_left R 1))
    (fun k hk hkm ↦ by
      rw [← dist_eq_norm, dist_comm]
      exact (hi k (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hk, hkm⟩) x hx).le.trans
        (le_mul_of_one_le_right hδ.le (one_le_pow₀ hR₁))) j
  calc _ ≤ δ * C := hlip
    _ ≤ ε / (2 * C) * C := by gcongr; exact min_le_right _ _
    _ < ε := by field_simp; linarith

section Smooth

variable {𝕜 E L : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedField L] [NormedAlgebra 𝕜 L]

/-- **Newton coefficients of smooth families.** If every term `M u j` of a family of sequences is
`Cⁿ` in `u` at `u₀`, then so is every Newton coefficient of `M u`. -/
theorem contDiffAt_newtonCoeff {M : E → ℕ → L} {u₀ : E} {n : WithTop ℕ∞}
    (hM : ∀ j, ContDiffAt 𝕜 n (fun u ↦ M u j) u₀) (k : ℕ) :
    ContDiffAt 𝕜 n (fun u ↦ newtonCoeff (M u) k) u₀ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases eq_or_ne k 0 with rfl | hk
  · simpa only [newtonCoeff_zero] using contDiffAt_const
  simp_rw [newtonCoeff_of_ne_zero _ hk]
  refine contDiffAt_const.mul (contDiffAt_const.mul (ContDiffAt.sum fun a ha ↦ ?_))
  exact (contDiffAt_const.mul (ih a.1 (mem_filter.1 ha).2)).mul (hM a.2)

end Smooth

end TauCeti
