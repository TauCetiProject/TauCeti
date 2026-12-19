/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
public import TauCeti.Analysis.OrthogonalPolynomials.System
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.HermiteInterpolation
import TauCeti.Analysis.OrthogonalPolynomials.Zeros
import TauCeti.LinearAlgebra.HermiteInterpolation

/-!
# The error of Gauss quadrature

Let `μ` be an orthogonality measure carried by `[a, b]`, and let `f` be `2n` times continuously
differentiable on `[a, b]`. The `n`-point Gauss rule of `μ`, with nodes the zeros `x_i` of the
monic orthogonal polynomial `π_n` and weights the Christoffel numbers `λ_i`, has the error
`∫ f dμ - ∑ λ_i f(x_i) = f⁽²ⁿ⁾(ξ) / (2n)! · ∫ π_n² dμ` for some `ξ ∈ (a, b)`
(`TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.exists_gauss_remainder`). For `n = 0` the
rule is empty and this is the mean value theorem for integrals.

The proof interpolates `f` in the sense of Hermite, with values and first derivatives at the
nodes, by a polynomial `H` of degree less than `2n`; the Gauss rule is exact on `H`. The Hermite
error formula gives `f(t) - H(t) = f⁽²ⁿ⁾(ξ_t) / (2n)! · π_n(t)²` with `ξ_t ∈ [a, b]`, and with
`ξ_t ∈ (a, b)` when `t ∈ (a, b)`, by applying it on a subinterval of `(a, b)` that contains `t`
and the nodes. Integrating against `μ`, the quotient `∫ (f - H) dμ / ∫ π_n² dμ` is a value of
`f⁽²ⁿ⁾ / (2n)!` on `(a, b)`: otherwise the continuous function `f⁽²ⁿ⁾ / (2n)!` stays on one side
of it on `(a, b)`, hence on `[a, b]`, and the integral comparison is strict because `μ` is not
carried by a finite set. Derivatives are taken within `[a, b]`.

## Main results

* `TauCeti.iteratedDerivWithin_subset`: iterated derivatives within a smaller set with unique
  derivatives agree with those within the larger set.
* `TauCeti.exists_degree_lt_eval_eq_and_eval_derivative_eq`: Hermite interpolation of values and
  first derivatives at distinct nodes.
* `TauCeti.exists_sub_eval_eq_mul_prod_sq`: the error formula of this interpolation, and
  `TauCeti.exists_sub_eval_eq_mul_prod_sq_of_mem_Ioo`: with an interior intermediate point at
  interior points, for interior nodes.
* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.not_ae_mem_finset`: an orthogonality
  measure is not carried by a finite set.
* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.exists_gauss_remainder`: the error of the
  `n`-point Gauss rule.

## References

* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Corollary to Theorem 1.48.
* P. J. Davis, P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press, 1984,
  §2.7.
* The argument follows `NASC.exists_gauss_remainder` of B. Braams, `lean-NASC`,
  https://github.com/bjbraams/lean-NASC (`NASC/Quadrature/Errors.lean`).
-/

public section

open MeasureTheory Polynomial Set
open scoped Nat

namespace TauCeti

/-- Iterated derivatives within a smaller set with unique derivatives agree with those within the
larger set, for a function of class `C^k` on the larger set. -/
theorem iteratedDerivWithin_subset {f : ℝ → ℝ} {s t : Set ℝ} {k : ℕ} {x : ℝ} (hst : s ⊆ t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hf : ContDiffOn ℝ k f t) (hx : x ∈ s) :
    iteratedDerivWithin k f s x = iteratedDerivWithin k f t x := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hst hs ht hf hx]

/-- **Hermite interpolation of values and first derivatives.** At `n` distinct nodes, values
`f (x i)` and slopes `g (x i)` are matched by a polynomial of degree less than `2n`. -/
theorem exists_degree_lt_eval_eq_and_eval_derivative_eq {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (f g : ℝ → ℝ) :
    ∃ H : ℝ[X], H.degree < (2 * n : ℕ) ∧ (∀ i, H.eval (x i) = f (x i)) ∧
      ∀ i, H.derivative.eval (x i) = g (x i) := by
  obtain ⟨H, hH⟩ := (Polynomial.ordinaryHermiteJet_bijective hx (fun _ ↦ 2)
    fun _ k _ ↦ isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))).2
    fun i k ↦ if (k : ℕ) = 0 then f (x i) else g (x i)
  refine ⟨H, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa [mul_comm] using mem_degreeLT.1 H.property
  · simpa using congrFun (congrFun hH i) ⟨0, by decide⟩
  · simpa using congrFun (congrFun hH i) ⟨1, by decide⟩

/-- **The error of Hermite interpolation with double nodes.** Let `H` of degree less than `2n`
match the values and first derivatives of `f` at `n` distinct nodes of `[c, d] ⊆ [a, b]`, with
`f` of class `C^{2n}` on `[a, b]`. At every `t ∈ [c, d]`,
`f(t) - H(t) = f⁽²ⁿ⁾(ξ) / (2n)! · ∏ (t - x_i)²` for some `ξ ∈ [c, d]`, the derivatives being
taken within `[a, b]`. -/
theorem exists_sub_eval_eq_mul_prod_sq {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hsub : Icc c d ⊆ Icc a b)
    (hxcd : ∀ i, x i ∈ Icc c d) {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * n : ℕ) f (Icc a b))
    {H : ℝ[X]} (hH : H.degree < (2 * n : ℕ)) (hHv : ∀ i, H.eval (x i) = f (x i))
    (hHd : ∀ i, H.derivative.eval (x i) = iteratedDerivWithin 1 f (Icc a b) (x i))
    {t : ℝ} (ht : t ∈ Icc c d) :
    ∃ ξ ∈ Icc c d, f t - H.eval t =
      iteratedDerivWithin (2 * n) f (Icc a b) ξ / (2 * n)! * (∏ i, (t - x i)) ^ 2 := by
  have hu := uniqueDiffOn_Icc hcd
  have hu' := uniqueDiffOn_Icc hab
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin n)), (fun _ ↦ 2 : Fin n → ℕ) i) = 2 * n := by
    simp [mul_comm]
  have hfit : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ k < (fun _ ↦ 2 : Fin n → ℕ) i,
      iteratedDerivWithin k f (Icc c d) (x i) = (derivative^[k] H).eval (x i) := by
    intro i _ k hk
    interval_cases k
    · simp [hHv]
    · have hn : (1 : ℕ) ≤ 2 * n := by have := i.pos; omega
      rw [iteratedDerivWithin_subset hsub hu hu' (hf.of_le (by exact_mod_cast hn)) (hxcd i),
        ← hHd i]
      simp
  obtain ⟨ξ, hξ, he⟩ := exists_sub_eval_eq_hermite (s := Finset.univ) hx.injOn
    (fun _ ↦ 2) (fun i _ ↦ hxcd i) (f := f) (hsum ▸ hf.mono hsub) (p := H) (hsum ▸ hH) hfit ht
  refine ⟨ξ, hξ, ?_⟩
  rw [he, hsum, iteratedDerivWithin_subset hsub hu hu' hf hξ, Finset.prod_pow]

/-- **The error of Hermite interpolation with interior double nodes.** With the nodes in
`(a, b)` and the hypotheses of `TauCeti.exists_sub_eval_eq_mul_prod_sq` on `[a, b]`, at every
`t ∈ [a, b]` the error is `f⁽²ⁿ⁾(ξ) / (2n)! · ∏ (t - x_i)²` for some `ξ ∈ [a, b]`, and `ξ` can be
taken in `(a, b)` when `t` is. -/
theorem exists_sub_eval_eq_mul_prod_sq_of_mem_Ioo {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) {a b : ℝ} (hab : a < b) (hxab : ∀ i, x i ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * n : ℕ) f (Icc a b)) {H : ℝ[X]} (hH : H.degree < (2 * n : ℕ))
    (hHv : ∀ i, H.eval (x i) = f (x i))
    (hHd : ∀ i, H.derivative.eval (x i) = iteratedDerivWithin 1 f (Icc a b) (x i))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ ξ ∈ Icc a b, (t ∈ Ioo a b → ξ ∈ Ioo a b) ∧ f t - H.eval t =
      iteratedDerivWithin (2 * n) f (Icc a b) ξ / (2 * n)! * (∏ i, (t - x i)) ^ 2 := by
  by_cases hto : t ∈ Ioo a b
  · -- a closed subinterval of `(a, b)` containing `t` and the nodes
    let T := insert t (Finset.univ.image x)
    have hT : T.Nonempty := Finset.insert_nonempty _ _
    have hTab (s : ℝ) (hs : s ∈ T) : s ∈ Ioo a b := by
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact hto
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
        exact hxab i
    have hc := hTab _ (T.min'_mem hT)
    have hd := hTab _ (T.max'_mem hT)
    have hcT (s : ℝ) (hs : s ∈ T) : s ∈ Icc ((a + T.min' hT) / 2) ((b + T.max' hT) / 2) :=
      ⟨by linarith [T.min'_le s hs, hc.1], by linarith [T.le_max' s hs, hd.2]⟩
    have hsub : Icc ((a + T.min' hT) / 2) ((b + T.max' hT) / 2) ⊆ Ioo a b :=
      fun y hy ↦ ⟨by linarith [hy.1, hc.1], by linarith [hy.2, hd.2]⟩
    obtain ⟨ξ, hξ, he⟩ := exists_sub_eval_eq_mul_prod_sq hx hab
      (by linarith [hc.1, hd.2, T.min'_le _ (T.max'_mem hT)]) (hsub.trans Ioo_subset_Icc_self)
      (fun i ↦ hcT _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      hf hH hHv hHd (hcT t (Finset.mem_insert_self _ _))
    exact ⟨ξ, Ioo_subset_Icc_self (hsub hξ), fun _ ↦ hsub hξ, he⟩
  · obtain ⟨ξ, hξ, he⟩ := exists_sub_eval_eq_mul_prod_sq hx hab hab subset_rfl
      (fun i ↦ Ioo_subset_Icc_self (hxab i)) hf hH hHv hHd ht
    exact ⟨ξ, hξ, fun h ↦ absurd h hto, he⟩

namespace OrthogonalPolynomials.IsOrthogonalityMeasure

variable {μ : Measure ℝ}

/-- An orthogonality measure is not carried by a finite set. -/
theorem not_ae_mem_finset (hμ : IsOrthogonalityMeasure μ) (S : Finset ℝ) :
    ¬ ∀ᵐ x ∂μ, x ∈ S := fun h ↦
  hμ.support_infinite (S.finite_toSet.subset
    (Measure.support_subset_of_isClosed S.finite_toSet.isClosed h))

/-- An interval `[a, b]` carrying an orthogonality measure is nondegenerate. -/
theorem lt_of_ae_mem_Icc (hμ : IsOrthogonalityMeasure μ) {a b : ℝ}
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) : a < b := by
  by_contra h
  refine hμ.not_ae_mem_finset {a} (hab.mono fun x hx ↦ ?_)
  simpa using le_antisymm (hx.2.trans (not_lt.1 h)) hx.1

/-- If `F = D(ξ_t) W` with `ξ_t ∈ [a, b]`, interior when `t` is, `W ≥ 0` vanishing only on a finite
set, and `D < c` on `(a, b)` with `D` continuous on `[a, b]`, then `∫ F dμ < c ∫ W dμ`. -/
private theorem integral_lt_mul_integral (hμ : IsOrthogonalityMeasure μ) {a b : ℝ} (hab' : a < b)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) {F W D : ℝ → ℝ} (hF : Integrable F μ) (hW : Integrable W μ)
    {S : Finset ℝ} (hW0 : ∀ t, 0 ≤ W t) (hWp : ∀ t ∉ S, 0 < W t)
    (hD : ContinuousOn D (Icc a b))
    (hrep : ∀ t ∈ Icc a b, ∃ ξ ∈ Icc a b, (t ∈ Ioo a b → ξ ∈ Ioo a b) ∧ F t = D ξ * W t)
    {c : ℝ} (hlt : ∀ z ∈ Ioo a b, D z < c) : ∫ t, F t ∂μ < c * ∫ t, W t ∂μ := by
  have hle (z : ℝ) (hz : z ∈ Icc a b) : D z ≤ c :=
    ContinuousWithinAt.closure_le (by rwa [closure_Ioo hab'.ne])
      ((hD z hz).mono Ioo_subset_Icc_self) continuousWithinAt_const fun y hy ↦ (hlt y hy).le
  have hnonneg : 0 ≤ᵐ[μ] fun t ↦ c * W t - F t := hab.mono fun t ht ↦ by
    obtain ⟨ξ, hξ, -, he⟩ := hrep t ht
    simp only [Pi.zero_apply, he, sub_nonneg]
    exact mul_le_mul_of_nonneg_right (hle ξ hξ) (hW0 t)
  rw [← integral_const_mul, ← sub_pos, ← integral_sub (hW.const_mul c) hF]
  refine (integral_nonneg_of_ae hnonneg).lt_of_ne fun h ↦
    hμ.not_ae_mem_finset (insert a (insert b S)) ?_
  filter_upwards [hab, (integral_eq_zero_iff_of_nonneg_ae hnonneg
    ((hW.const_mul c).sub hF)).1 h.symm] with t ht h0
  by_contra hS
  simp only [Finset.mem_insert, not_or] at hS
  obtain ⟨ξ, -, hξ, he⟩ := hrep t ht
  have hlt' : F t < c * W t := by
    rw [he]
    exact mul_lt_mul_of_pos_right (hlt ξ (hξ ⟨ht.1.lt_of_ne (Ne.symm hS.1),
      ht.2.lt_of_ne hS.2.1⟩)) (hWp t hS.2.2)
  simp only [Pi.zero_apply] at h0
  linarith

/-- Under the hypotheses of `integral_lt_mul_integral`, with `∫ W dμ > 0`, the weighted mean
`∫ F dμ / ∫ W dμ` is a value of `D` on `(a, b)`. -/
private theorem exists_mem_Ioo_eq_div (hμ : IsOrthogonalityMeasure μ) {a b : ℝ} (hab' : a < b)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) {F W D : ℝ → ℝ} (hF : Integrable F μ) (hW : Integrable W μ)
    {S : Finset ℝ} (hW0 : ∀ t, 0 ≤ W t) (hWp : ∀ t ∉ S, 0 < W t)
    (hD : ContinuousOn D (Icc a b))
    (hrep : ∀ t ∈ Icc a b, ∃ ξ ∈ Icc a b, (t ∈ Ioo a b → ξ ∈ Ioo a b) ∧ F t = D ξ * W t)
    (hWpos : 0 < ∫ t, W t ∂μ) : ∃ ξ ∈ Ioo a b, D ξ = (∫ t, F t ∂μ) / ∫ t, W t ∂μ := by
  set c₀ := (∫ t, F t ∂μ) / ∫ t, W t ∂μ
  have hc₀ : c₀ * ∫ t, W t ∂μ = ∫ t, F t ∂μ := div_mul_cancel₀ _ hWpos.ne'
  by_contra! hnone
  obtain ⟨z₀, hz₀⟩ := nonempty_Ioo.2 hab'
  have hDo := hD.mono Ioo_subset_Icc_self
  rcases (hnone z₀ hz₀).lt_or_gt with hlt | hgt
  · have h (z : ℝ) (hz : z ∈ Ioo a b) : D z < c₀ := by
      by_contra! h
      obtain ⟨w, hw, hw'⟩ := isPreconnected_Ioo.intermediate_value₂ hz₀ hz hDo
        continuousOn_const hlt.le h
      exact hnone w hw hw'
    exact (integral_lt_mul_integral hμ hab' hab hF hW hW0 hWp hD hrep h).ne hc₀.symm
  · have h (z : ℝ) (hz : z ∈ Ioo a b) : -D z < -c₀ := by
      by_contra! h
      obtain ⟨w, hw, hw'⟩ := isPreconnected_Ioo.intermediate_value₂ hz hz₀ hDo
        continuousOn_const (neg_le_neg_iff.1 h) hgt.le
      exact hnone w hw hw'
    have hlt := integral_lt_mul_integral hμ hab' hab hF.neg hW (D := fun z ↦ -D z)
      hW0 hWp hD.neg (fun t ht ↦ by
        obtain ⟨ξ, hξ, hξo, he⟩ := hrep t ht
        exact ⟨ξ, hξ, hξo, by simp only [Pi.neg_apply, he, neg_mul]⟩) h
    simp only [Pi.neg_apply, integral_neg] at hlt
    linarith

/-- **The error of Gauss quadrature** (Gautschi, Corollary to Theorem 1.48). For an orthogonality
measure `μ` carried by `[a, b]` and `f` of class `C^{2n}` on `[a, b]`, the error of the `n`-point
Gauss rule is `f⁽²ⁿ⁾(ξ) / (2n)! · ∫ π_n² dμ` for some `ξ ∈ (a, b)`, where `π_n = monic μ n`. -/
theorem exists_gauss_remainder (hμ : IsOrthogonalityMeasure μ) {a b : ℝ}
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * n : ℕ) f (Icc a b)) :
    ∃ ξ ∈ Ioo a b, (∫ x, f x ∂μ) - ∑ i, christoffelNumber μ n i * f (zeros μ n i) =
      iteratedDerivWithin (2 * n) f (Icc a b) ξ / (2 * n)! * normSq μ (monic μ) n := by
  have hab' := hμ.lt_of_ae_mem_Icc hab
  have := hμ.isFiniteMeasure
  have hxIn (i : Fin n) : zeros μ n i ∈ Ioo a b := hμ.zeros_mem_Ioo hab n i
  obtain ⟨H, hH, hHv, hHd⟩ := exists_degree_lt_eval_eq_and_eval_derivative_eq
    (hμ.zeros_injective n) f (iteratedDerivWithin 1 f (Icc a b))
  let D (z : ℝ) : ℝ := iteratedDerivWithin (2 * n) f (Icc a b) z / (2 * n)!
  let W (t : ℝ) : ℝ := (monic μ n).eval t ^ 2
  let F (t : ℝ) : ℝ := f t - H.eval t
  have hW_eq (t : ℝ) : W t = (∏ i, (t - zeros μ n i)) ^ 2 := by
    simp only [W, hμ.monic_eq_prod_zeros n, eval_prod, eval_sub, eval_X, eval_C]
  have hfi : Integrable f μ := by
    have h : IntegrableOn f (Icc a b) μ := hf.continuousOn.integrableOn_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hab] at h
  have hF : Integrable F μ := hfi.sub (hμ.integrable_eval H)
  have hW : Integrable W μ := by
    simpa only [W, sq] using hμ.integrable_eval_mul_eval (monic μ n) (monic μ n)
  have hWI : ∫ t, W t ∂μ = normSq μ (monic μ) n := by simp only [W, normSq_def, pairing_def, sq]
  have hWpos : 0 < ∫ t, W t ∂μ := by
    rw [hWI, normSq_def]
    exact hμ.pairing_self_pos (monic_ne_zero μ n)
  have hD : ContinuousOn D (Icc a b) :=
    (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab')).div_const _
  have hWp (t : ℝ) (ht : t ∉ (monic μ n).roots.toFinset) : 0 < W t :=
    sq_pos_of_ne_zero fun h ↦ ht
      (Multiset.mem_toFinset.2 ((mem_roots (monic_ne_zero μ n)).2 h))
  obtain ⟨ξ, hξ, hDξ⟩ := exists_mem_Ioo_eq_div hμ hab' hab hF hW (fun t ↦ sq_nonneg _) hWp hD
    (fun t ht ↦ by
      simpa only [hW_eq] using exists_sub_eval_eq_mul_prod_sq_of_mem_Ioo (hμ.zeros_injective n)
        hab' hxIn hf hH hHv hHd ht) hWpos
  refine ⟨ξ, hξ, ?_⟩
  -- the Gauss rule is exact on the interpolant
  have hsum : ∑ i, christoffelNumber μ n i * f (zeros μ n i) = ∫ t, H.eval t ∂μ := by
    simp only [← hHv]
    rcases eq_or_ne H 0 with rfl | hH0
    · simp
    · exact (hμ.integral_eq_sum_christoffelNumber ((natDegree_lt_iff_degree_lt hH0).2 hH)).symm
  rw [hsum, ← integral_sub hfi (hμ.integrable_eval H), ← hWI]
  exact (show D ξ * ∫ t, W t ∂μ = ∫ t, F t ∂μ by rw [hDξ, div_mul_cancel₀ _ hWpos.ne']).symm

end OrthogonalPolynomials.IsOrthogonalityMeasure

end TauCeti
