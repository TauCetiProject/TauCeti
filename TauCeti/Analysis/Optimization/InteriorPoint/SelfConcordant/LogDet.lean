/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Affine
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Sum

/-!
# Self-concordance of the log-determinant along lines

For real square matrices `X` and `V` with `V` symmetric, the function
`t ↦ -log det (X + t V)` is self-concordant on the open interval of those `t` for which
`X + t V` is positive definite. This is the one-variable form of the self-concordance of
`-log det` on the cone of positive definite matrices (Boyd and Vandenberghe, *Convex
Optimization*, Cambridge University Press, 2004, Example 9.5, p. 499).

At a point `t₀` of the interval, `Y = X + t₀ V` is positive definite, so `Y` and `V` are
simultaneously diagonalized by a congruence: with `μ` the generalized eigenvalues of `V` relative
to `Y`, one has `det (X + t V) = det Y * ∏ᵢ (1 + (t - t₀) μᵢ)` for every `t`. Near `t₀`, the
function `-log det (X + t V)` is therefore a constant plus a finite sum of the self-concordant
functions `t ↦ -log (1 + (t - t₀) μᵢ)`, and self-concordance at `t₀` follows from the calculus of
self-concordant functions.

## Main results

* `TauCeti.selfConcordantOn_neg_log_det`: self-concordance of `t ↦ -log det (X + t V)` on
  `{t | (X + t V).PosDef}`.
* `Matrix.PosDef.exists_det_add_smul_eq`: for `Y` positive definite and `V` symmetric,
  `det (Y + t V) = det Y * ∏ᵢ (1 + t μᵢ)` for some real numbers `μᵢ`.
-/

public section

open Set Filter Matrix
open scoped Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The determinant along a line.** If `Y` is positive definite and `V` is symmetric, there are
real numbers `μᵢ`, the generalized eigenvalues of `V` relative to `Y`, such that
`det (Y + t V) = det Y * ∏ᵢ (1 + t μᵢ)` for every real `t`. -/
theorem PosDef.exists_det_add_smul_eq {Y V : Matrix n n ℝ} (hY : Y.PosDef) (hV : V.IsHermitian) :
    ∃ μ : n → ℝ, ∀ t : ℝ, det (Y + t • V) = det Y * ∏ i, (1 + t * μ i) := by
  obtain ⟨P, μ, hY', hV'⟩ := hY.exists_simultaneous_diagonal_real hV
  refine ⟨μ, fun t ↦ ?_⟩
  have hP : (P : Matrix n n ℝ)ᵀ * (Y + t • V) * (P : Matrix n n ℝ) =
      diagonal fun i ↦ 1 + t * μ i := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hY', hV', ← diagonal_one,
      ← diagonal_smul, ← diagonal_add]
    rfl
  have h := congrArg det hP
  have hd := congrArg det hY'
  rw [det_mul, det_mul, det_transpose, det_diagonal] at h
  rw [det_mul, det_mul, det_transpose, det_one] at hd
  calc det (Y + t • V) = (det (P : Matrix n n ℝ) * det Y * det (P : Matrix n n ℝ)) *
        det (Y + t • V) := by rw [hd, one_mul]
    _ = det Y * ∏ i, (1 + t * μ i) := by rw [← h]; ring

end Matrix

namespace TauCeti

variable {n : Type*}

/-- The set of `t` with `X + t V` positive definite is open. -/
private theorem isOpen_setOf_posDef_add_smul [Finite n] (X V : Matrix n n ℝ)
    (hV : V.IsHermitian) : IsOpen {t : ℝ | (X + t • V).PosDef} := by
  have := Fintype.ofFinite n
  by_cases hX : X.IsHermitian
  · have hH (t : ℝ) : (X + t • V).IsHermitian := hX.add (hV.smul (.all t))
    have := (isOpen_setOfPred_re_dotProduct_pos (ι := n) (𝕜 := ℝ)).preimage
      (show Continuous fun t : ℝ ↦ X + t • V by fun_prop)
    convert this using 1
    ext t
    exact ⟨fun h x hx ↦ by simpa using h.dotProduct_mulVec_pos hx,
      fun h ↦ PosDef.of_dotProduct_mulVec_pos (hH t) fun x hx ↦ by simpa using h x hx⟩
  · have : {t : ℝ | (X + t • V).PosDef} = ∅ :=
      eq_empty_of_forall_notMem fun t ht ↦ hX (by simpa using ht.isHermitian.sub (hV.smul (.all t)))
    rw [this]
    exact isOpen_empty

/-- The set of `t` with `X + t V` positive definite is convex. -/
private theorem convex_setOf_posDef_add_smul (X V : Matrix n n ℝ) :
    Convex ℝ {t : ℝ | (X + t • V).PosDef} := by
  rw [convex_iff_forall_pos]
  intro s hs t ht a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have e : X + (a • s + (1 - a) • t) • V = a • (X + s • V) + (1 - a) • (X + t • V) := by
    module
  have : (X + (a • s + (1 - a) • t) • V).PosDef := by
    rw [e]
    exact (hs.smul ha).add (ht.smul hb)
  exact this

variable [Fintype n] [DecidableEq n]

/-- Near a point `t₀` where `X + t₀ V` is positive definite, `-log det (X + t V)` is, as a function
of `t`, the restriction of a self-concordant function: by `Matrix.PosDef.exists_det_add_smul_eq` it
is `-log det Y - ∑ᵢ log (1 + (t - t₀) μᵢ)` with `Y = X + t₀ V`, a constant plus a sum of affine
substitutions in `-log`. -/
private theorem exists_selfConcordantOn_eqOn {X V : Matrix n n ℝ} (hV : V.IsHermitian) {t₀ : ℝ}
    (ht₀ : (X + t₀ • V).PosDef) :
    ∃ (G : ℝ → ℝ) (D : Set ℝ), SelfConcordantOn G D ∧ t₀ ∈ D ∧
      EqOn (fun t ↦ -Real.log (X + t • V).det) G D := by
  obtain ⟨μ, hμ⟩ := ht₀.exists_det_add_smul_eq hV
  let A : n → ℝ →L[ℝ] ℝ := fun i ↦ μ i • ContinuousLinearMap.id ℝ ℝ
  let b : n → ℝ := fun i ↦ 1 - t₀ * μ i
  have hsc : ∀ i ∈ Finset.univ, SelfConcordantOn (fun t : ℝ ↦ -Real.log (A i t + b i))
      {t | A i t + b i ∈ Ioi 0} := fun i _ ↦ selfConcordantOn_neg_log.comp_affine (A i) (b i)
  have hsum := SelfConcordantOn.sum Finset.univ (α := fun _ ↦ (1 : ℝ)) hsc (fun _ _ ↦ le_rfl)
  have hG := hsum.add ((0 : ℝ →L[ℝ] ℝ).selfConcordantOn_add_const (-Real.log (X + t₀ • V).det)
    isOpen_univ convex_univ)
  refine ⟨_, _, hG, ?_, fun t ht ↦ ?_⟩
  · simp only [mem_inter_iff, mem_univ, and_true, mem_iInter, Finset.mem_univ, forall_const]
    intro i
    simp [A, b]
    linarith [mul_comm (μ i) t₀]
  · have hpos (i : n) : 0 < A i t + b i :=
      mem_Ioi.1 (mem_iInter₂.1 ht.1 i (Finset.mem_univ i))
    have hfac (i : n) : A i t + b i = 1 + (t - t₀) * μ i := by
      simp [A, b]
      ring
    have hdet : (X + t • V).det = (X + t₀ • V).det * ∏ i, (A i t + b i) := by
      simp only [hfac]
      rw [← hμ (t - t₀), show X + t₀ • V + (t - t₀) • V = X + t • V by module]
    have hY := ht₀.det_pos
    have hne : ∏ i, (A i t + b i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ (hpos i).ne'
    beta_reduce
    rw [hdet, Real.log_mul hY.ne' hne, Real.log_prod fun i _ ↦ (hpos i).ne']
    simp [Finset.sum_neg_distrib]

/-- The first three derivatives at `t₀` of a function agreeing, on a neighbourhood of `t₀`, with a
self-concordant function. -/
private theorem contDiffAt_and_derivs_of_eqOn {f G : ℝ → ℝ} {D : Set ℝ}
    (hG : SelfConcordantOn G D) {t₀ : ℝ} (ht₀ : t₀ ∈ D) (heq : EqOn f G D) :
    ContDiffAt ℝ 3 f t₀ ∧ 0 ≤ deriv (deriv f) t₀ ∧
      |deriv (deriv (deriv f)) t₀| ≤ 2 * deriv (deriv f) t₀ ^ ((3 : ℝ) / 2) := by
  have hev : f =ᶠ[𝓝 t₀] G := heq.eventuallyEq_of_mem (hG.isOpen.mem_nhds ht₀)
  have h2 : deriv (deriv f) t₀ = deriv (deriv G) t₀ := hev.deriv.deriv_eq
  have h3 : deriv (deriv (deriv f)) t₀ = deriv (deriv (deriv G)) t₀ := hev.deriv.deriv.deriv_eq
  refine ⟨(hG.contDiffOn.contDiffAt (hG.isOpen.mem_nhds ht₀)).congr_of_eventuallyEq hev, ?_, ?_⟩
  · rw [h2]
    have := hG.fderiv_fderiv_self_nonneg ht₀ 1
    rwa [fderiv_fderiv_apply_one_one] at this
  · rw [h2, h3]
    exact (selfConcordantOn_iff_abs_deriv_deriv_deriv_le.1 hG).2.2.2 t₀ ht₀

/-- **Self-concordance of `-log det` along lines.** For real square matrices `X` and `V` with `V`
symmetric, `t ↦ -log det (X + t V)` is self-concordant on the open interval of those `t` for which
`X + t V` is positive definite. -/
theorem selfConcordantOn_neg_log_det (X V : Matrix n n ℝ) (hV : V.IsHermitian) :
    SelfConcordantOn (fun t : ℝ ↦ -Real.log (X + t • V).det) {t : ℝ | (X + t • V).PosDef} := by
  have hopen := isOpen_setOf_posDef_add_smul X V hV
  have hloc (t₀ : ℝ) (ht₀ : t₀ ∈ {t : ℝ | (X + t • V).PosDef}) :=
    let ⟨_, _, hG, ht, heq⟩ := exists_selfConcordantOn_eqOn hV ht₀
    contDiffAt_and_derivs_of_eqOn hG ht heq
  have hcd : ContDiffOn ℝ 3 (fun t : ℝ ↦ -Real.log (X + t • V).det)
      {t : ℝ | (X + t • V).PosDef} := fun t ht ↦ (hloc t ht).1.contDiffWithinAt
  refine selfConcordantOn_iff_abs_deriv_deriv_deriv_le.2
    ⟨hopen, hcd, ?_, fun t ht ↦ (hloc t ht).2.2⟩
  refine convexOn_of_deriv2_nonneg (convex_setOf_posDef_add_smul X V) hcd.continuousOn
    ((hcd.differentiableOn (by norm_num)).mono interior_subset) ?_ fun t ht ↦ ?_
  · rw [hopen.interior_eq]
    exact (ContDiffOn.deriv_of_isOpen hcd hopen (m := 2) (by norm_num)).differentiableOn
      (by norm_num)
  · rw [hopen.interior_eq] at ht
    simpa using (hloc t ht).2.1

end TauCeti
