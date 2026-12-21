/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Affine
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Sum

/-!
# Self-concordance of the log-determinant along lines

For real square matrices `X` and `V` with `V` symmetric, the function
`t ↦ -log det (X + t V)` is self-concordant on the open interval of those `t` for which
`X + t V` is positive definite; this interval may be empty or all of `ℝ`. This is the
one-variable form of the self-concordance of `-log det` on the cone of positive definite matrices
(Boyd and Vandenberghe,
*Convex Optimization*, Cambridge University Press, 2004, Example 9.5, p. 499).

At a point `t₀` of the interval, `Y = X + t₀ V` is positive definite, so `Y` and `V` are
simultaneously diagonalized by a congruence: with `μ` the generalized eigenvalues of `V` relative
to `Y`, one has `det (X + t V) = det Y * ∏ᵢ (1 + (t - t₀) μᵢ)` for every `t`. Near `t₀`, the
function `-log det (X + t V)` is therefore a constant plus a finite sum of the self-concordant
functions `t ↦ -log (1 + (t - t₀) μᵢ)`, and self-concordance at `t₀` follows from the calculus of
self-concordant functions.

## Main results

* `Matrix.selfConcordantOn_neg_log_det`: self-concordance of `t ↦ -log det (X + t V)` on
  `{t | (X + t V).PosDef}`.

It uses `Matrix.PosDef.exists_det_add_smul_eq` (the determinant formula),
`Matrix.isOpen_setOf_posDef_add_smul` and `Matrix.convex_setOf_posDef_add_smul` (the domain), and
`IsOpen.selfConcordantOn_of_forall_exists_eqOn` (on an open interval, self-concordance is a
local property).
-/

public section

open Set TauCeti

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Near a point `t₀` where `X + t₀ V` is positive definite, for symmetric `V`, `-log det (X + t V)`
is, as a function of `t`, the restriction of a self-concordant function: by
`Matrix.PosDef.exists_det_add_smul_eq` it is `-log det Y - ∑ᵢ log (1 + (t - t₀) μᵢ)` with
`Y = X + t₀ V`, a constant plus a sum of affine substitutions in `-log`. -/
private theorem exists_selfConcordantOn_eqOn {X V : Matrix n n ℝ} (hV : V.IsHermitian) {t₀ : ℝ}
    (ht₀ : (X + t₀ • V).PosDef) :
    ∃ (G : ℝ → ℝ) (D : Set ℝ), TauCeti.SelfConcordantOn G D ∧ t₀ ∈ D ∧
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

/-- **Self-concordance of `-log det` along lines.** For real square matrices `X` and `V` with `V`
symmetric, `t ↦ -log det (X + t V)` is self-concordant on the open interval of those `t` for which
`X + t V` is positive definite (possibly empty, possibly all of `ℝ`). -/
theorem selfConcordantOn_neg_log_det (X V : Matrix n n ℝ) (hV : V.IsHermitian) :
    TauCeti.SelfConcordantOn (fun t : ℝ ↦ -Real.log (X + t • V).det)
      {t : ℝ | (X + t • V).PosDef} :=
  (isOpen_setOf_posDef_add_smul X V hV).selfConcordantOn_of_forall_exists_eqOn
    (convex_setOf_posDef_add_smul X V) fun _ ht₀ ↦ exists_selfConcordantOn_eqOn hV ht₀

end Matrix
