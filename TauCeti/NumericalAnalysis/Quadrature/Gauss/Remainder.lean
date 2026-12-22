/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
import TauCeti.Analysis.Calculus.HermiteInterpolation
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.MeanValue

/-!
# The remainder of Gauss quadrature

Let `μ` be an orthogonality measure carried by `[a, b]`, with monic orthogonal polynomials `π_n`
(`TauCeti.OrthogonalPolynomials.monic`). If `f` is `2n` times continuously differentiable on
`[a, b]`, the error of the `n`-point Gauss rule, with the zeros `x_i` of `π_n` as nodes and the
Christoffel numbers `w_i` as weights, is
`∫ f dμ - ∑ i, w_i f(x_i) = f⁽²ⁿ⁾(ξ) / (2n)! · ∫ π_n² dμ` for some `ξ ∈ (a, b)`
(`TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.exists_gauss_remainder`). For `n = 0` the
rule is empty and this is the first mean value theorem for integrals. Derivatives are taken within
`[a, b]`, so `f` need only be smooth there.

The point `ξ` is interior even when `μ` has atoms at `a` or `b`.

## Implementation notes

Let `H` be the Hermite interpolant of `f` and `f'` at the zeros of `π_n`, of degree below `2n`
(`Polynomial.ordinaryHermiteJet_bijective`). The Gauss rule integrates `H` exactly and agrees with
the rule for `f`, so the error is `∫ (f - H) dμ`. By the error formula of Hermite interpolation
(`TauCeti.exists_sub_eval_eq_hermite`), `f(t) - H(t) = f⁽²ⁿ⁾(η) / (2n)! · π_n(t)²` with
`η ∈ [a, b]`, and with `η ∈ (a, b)` for `t ∈ (a, b)`, applying the formula on a closed interval
inside `(a, b)` containing `t` and the zeros. Since the support of `μ` is infinite, `μ` charges the
points of `(a, b)` that are not zeros of `π_n`, and the interior mean value theorem
`TauCeti.exists_mem_Ioo_integral_eq_mul_integral` gives `ξ`.

## References

* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorem 1.48 and its corollary, (1.4.14), p. 24.
* B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>), `NASC/Quadrature.lean`,
  `NASC.exists_gauss_remainder`, which proves this for a Gauss rule given by hypotheses.
-/

public section

open MeasureTheory Polynomial Set
open scoped Nat

namespace TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure

/-- A nonempty finite subset of `(a, b)` lies in a closed interval `[c, d]` with
`a < c < d < b`. -/
private theorem exists_Icc_of_finset_subset_Ioo {a b : ℝ} (S : Finset ℝ) (hne : S.Nonempty)
    (hS : ∀ y ∈ S, y ∈ Ioo a b) : ∃ c d, a < c ∧ c < d ∧ d < b ∧ ∀ y ∈ S, y ∈ Icc c d := by
  have hmin := (hS _ (S.min'_mem hne)).1
  have hmax := (hS _ (S.max'_mem hne)).2
  have hle := S.min'_le_max' hne
  refine ⟨(a + S.min' hne) / 2, (b + S.max' hne) / 2, by linarith, by linarith, by linarith,
    fun y hy ↦ ?_⟩
  have := S.min'_le y hy
  have := S.le_max' y hy
  constructor <;> linarith

variable {μ : Measure ℝ} (hμ : IsOrthogonalityMeasure μ)
include hμ

/-- The Hermite interpolant at the zeros of `monic μ n`: a polynomial of degree below `2 * n`
with the values of `f` and of its derivative within `s` there. -/
private theorem exists_hermite_zeros (n : ℕ) (f : ℝ → ℝ) (s : Set ℝ) :
    ∃ H : ℝ[X], H.degree < (2 * n : ℕ) ∧ ∀ i, ∀ k < 2,
      iteratedDerivWithin k f s (zeros μ n i) = (derivative^[k] H).eval (zeros μ n i) := by
  obtain ⟨⟨H, hH⟩, hjet⟩ := (ordinaryHermiteJet_bijective (hμ.zeros_injective n) (fun _ ↦ 2)
    fun _ k _ ↦ (Nat.cast_ne_zero.2 k.factorial_ne_zero).isUnit).2
    fun i k ↦ iteratedDerivWithin k f s (zeros μ n i)
  refine ⟨H, ?_, fun i k hk ↦ ?_⟩
  · simpa [mul_comm] using mem_degreeLT.1 hH
  · simpa using (congr_fun (congr_fun hjet i) ⟨k, hk⟩).symm

/-- The error of Hermite interpolation at the zeros of `monic μ n`, each of multiplicity `2`, on
an interval `[c, d]` containing them. -/
private theorem exists_sub_eval_eq_mul_eval_mul_eval {n : ℕ} {c d : ℝ}
    (hx : ∀ i, zeros μ n i ∈ Icc c d) {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * n : ℕ) f (Icc c d))
    {H : ℝ[X]} (hH : H.degree < (2 * n : ℕ))
    (hfit : ∀ i, ∀ k < 2,
      iteratedDerivWithin k f (Icc c d) (zeros μ n i) = (derivative^[k] H).eval (zeros μ n i))
    {t : ℝ} (ht : t ∈ Icc c d) :
    ∃ η ∈ Icc c d, f t - H.eval t = iteratedDerivWithin (2 * n) f (Icc c d) η / (2 * n)! *
      ((monic μ n).eval t * (monic μ n).eval t) := by
  have hN : ∑ _i : Fin n, 2 = 2 * n := by simp [mul_comm]
  obtain ⟨η, hη, h⟩ := exists_sub_eval_eq_hermite (s := Finset.univ) (hμ.zeros_injective n).injOn
    (fun _ ↦ 2) (fun i _ ↦ hx i) (by rwa [hN]) (by rwa [hN]) (fun i _ ↦ hfit i) ht
  refine ⟨η, hη, ?_⟩
  rw [h, hN, hμ.monic_eq_prod_zeros, eval_prod, ← sq, ← Finset.prod_pow]
  simp

/-- At a point `t ∈ (a, b)`, the Hermite error at the zeros of `monic μ n` is given by a
derivative of `f` at a point of `(a, b)`: the error formula is applied on a closed interval inside
`(a, b)` containing `t` and the zeros. -/
private theorem exists_mem_Ioo_sub_eval_eq {a b : ℝ} (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) {n : ℕ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * n : ℕ) f (Icc a b)) {H : ℝ[X]}
    (hH : H.degree < (2 * n : ℕ))
    (hfit : ∀ i, ∀ k < 2,
      iteratedDerivWithin k f (Icc a b) (zeros μ n i) = (derivative^[k] H).eval (zeros μ n i))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ η ∈ Ioo a b, f t - H.eval t = iteratedDerivWithin (2 * n) f (Icc a b) η / (2 * n)! *
      ((monic μ n).eval t * (monic μ n).eval t) := by
  classical
  -- A closed interval `[c, d] ⊆ (a, b)` containing `t` and the zeros.
  set S := insert t (Finset.univ.image (zeros μ n))
  have hS : ∀ y ∈ S, y ∈ Ioo a b := by
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    rintro y (rfl | ⟨i, rfl⟩)
    exacts [ht, hμ.zeros_mem_Ioo hab n i]
  obtain ⟨c, d, hac, hcd, hdb, hSc⟩ :=
    exists_Icc_of_finset_subset_Ioo S (Finset.insert_nonempty _ _) hS
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  have hderiv {k : ℕ} (hk : k ≤ 2 * n) {y : ℝ} (hy : y ∈ Icc c d) :
      iteratedDerivWithin k f (Icc c d) y = iteratedDerivWithin k f (Icc a b) y :=
    hf.iteratedDerivWithin_eq_of_subset (by exact_mod_cast hk) hsub (uniqueDiffOn_Icc hcd)
      (uniqueDiffOn_Icc (hac.trans (hcd.trans hdb))) hy
  have hx (i : Fin n) : zeros μ n i ∈ Icc c d := hSc _ (by simp [S])
  obtain ⟨η, hη, h⟩ := hμ.exists_sub_eval_eq_mul_eval_mul_eval hx (hf.mono hsub) hH
    (fun i k hk ↦ by rw [hderiv (by have := i.pos; omega) (hx i)]; exact hfit i k hk)
    (hSc t (Finset.mem_insert_self _ _))
  exact ⟨η, ⟨hac.trans_le hη.1, hη.2.trans_lt hdb⟩, by rwa [hderiv le_rfl hη] at h⟩

/-- An orthogonality measure carried by `[a, b]` charges the points of `(a, b)` where `monic μ n`
does not vanish: otherwise the nonzero polynomial `(X - a) (X - b) π_n` would vanish
`μ`-almost everywhere. -/
private theorem measure_Ioo_inter_eval_monic_ne_zero {a b : ℝ} (hab : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (n : ℕ) : μ (Ioo a b ∩ {t | (monic μ n).eval t ≠ 0}) ≠ 0 := by
  intro h0
  set q := (X - C a) * (X - C b) * monic μ n
  have hq : q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)) (monic_ne_zero μ n)
  refine (hμ.pairing_self_pos hq).ne' ?_
  rw [pairing_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hab, measure_eq_zero_iff_ae_notMem.1 h0] with t ht ht0
  have : t = a ∨ t = b ∨ (monic μ n).eval t = 0 := by
    by_contra! h
    exact ht0 ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm h.1), lt_of_le_of_ne ht.2 h.2.1⟩, h.2.2⟩
  rcases this with rfl | rfl | h
  · simp [q]
  · simp [q]
  · simp [q, h]

/-- **The remainder of Gauss quadrature** (Gautschi, *Orthogonal Polynomials*, (1.4.14)). Let `μ`
be an orthogonality measure carried by `[a, b]` and let `f` be `2n` times continuously
differentiable on `[a, b]`. Then for some `ξ ∈ (a, b)`, the error of the `n`-point Gauss rule is
`∫ f dμ - ∑ i, w_i f(x_i) = f⁽²ⁿ⁾(ξ) / (2n)! · ∫ π_n² dμ`, where `π_n = monic μ n`, the nodes `x_i`
are its zeros and the weights `w_i` are the Christoffel numbers; the derivative is taken within
`[a, b]`. The measure may have atoms at `a` and `b`. -/
theorem exists_gauss_remainder {a b : ℝ} (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * n : ℕ) f (Icc a b)) :
    ∃ ξ ∈ Ioo a b, (∫ x, f x ∂μ) - ∑ i, christoffelNumber μ n i * f (zeros μ n i) =
      iteratedDerivWithin (2 * n) f (Icc a b) ξ / (2 * n)! * normSq μ (monic μ) n := by
  have := hμ.isFiniteMeasure
  have hpos := hμ.measure_Ioo_inter_eval_monic_ne_zero hab n
  have hlt : a < b := by
    obtain ⟨t, ht, -⟩ := nonempty_of_measure_ne_zero hpos
    exact ht.1.trans ht.2
  obtain ⟨H, hH, hfit⟩ := hμ.exists_hermite_zeros n f (Icc a b)
  -- The rule integrates the interpolant `H` exactly, and agrees with it at the nodes.
  have hrule : ∑ i, christoffelNumber μ n i * f (zeros μ n i) = ∫ x, H.eval x ∂μ := by
    have hfx (i : Fin n) : f (zeros μ n i) = H.eval (zeros μ n i) := by
      simpa using hfit i 0 two_pos
    simp only [hfx]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [show H = 0 by simpa using hH]
    · refine (hμ.integral_eq_sum_christoffelNumber ?_).symm
      rcases eq_or_ne H 0 with rfl | hH0
      · simp only [natDegree_zero]
        omega
      · exact (natDegree_lt_iff_degree_lt hH0).2 hH
  have hfi : Integrable f μ :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).integrable_of_ae_notMem_eq_zero
      (hab.mono fun _ ht h ↦ (h ht).elim)
  rw [hrule, ← integral_sub hfi (hμ.integrable_eval H), normSq_def, pairing_def]
  -- The interior mean value theorem applied to `f - H = F(η) π_n²`.
  refine exists_mem_Ioo_integral_eq_mul_integral
    (F := fun η ↦ iteratedDerivWithin (2 * n) f (Icc a b) η / (2 * n)!)
    ((hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hlt)).div_const _)
    (hfi.sub (hμ.integrable_eval H)).aestronglyMeasurable (hμ.integrable_eval_mul_eval _ _)
    (ae_of_all _ fun _ ↦ mul_self_nonneg _) ?_ ?_
  · filter_upwards [hab] with t ht
    exact hμ.exists_sub_eval_eq_mul_eval_mul_eval (fun i ↦ Ioo_subset_Icc_self
      (hμ.zeros_mem_Ioo hab n i)) hf hH hfit ht
  · refine fun h ↦ hpos (measure_mono_null ?_ h)
    rintro t ⟨ht, hπ⟩
    exact ⟨mul_ne_zero hπ hπ, hμ.exists_mem_Ioo_sub_eval_eq hab hf hH hfit ht⟩

end TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure
