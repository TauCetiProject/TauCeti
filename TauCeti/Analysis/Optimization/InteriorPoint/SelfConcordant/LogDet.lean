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
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Barrier.Calculus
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
function `-log det (X + t V)` is therefore a constant plus the logarithmic barrier
`-∑ᵢ log (1 + (t - t₀) μᵢ)` of finitely many affine inequalities, which is self-concordant.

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
agrees, as a function of `t`, with a self-concordant function: a constant plus the logarithmic
barrier of the inequalities `1 + (t - t₀) μᵢ > 0`, where the `μᵢ` are the generalized eigenvalues
of `V` relative to `X + t₀ V`. -/
private theorem exists_selfConcordantOn_eqOn {X V : Matrix n n ℝ} (hV : V.IsHermitian) {t₀ : ℝ}
    (ht₀ : (X + t₀ • V).PosDef) :
    ∃ (G : ℝ → ℝ) (D : Set ℝ), TauCeti.SelfConcordantOn G D ∧ t₀ ∈ D ∧
      EqOn (fun t ↦ -Real.log (X + t • V).det) G D := by
  obtain ⟨μ, hμ⟩ := ht₀.exists_det_add_smul_eq hV
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hμ
  -- The inequalities `1 + (t - t₀) μᵢ > 0`, written as `a i t < b i`.
  let a : n → ℝ →L[ℝ] ℝ := fun i ↦ -μ i • ContinuousLinearMap.id ℝ ℝ
  let b : n → ℝ := fun i ↦ 1 - t₀ * μ i
  have hab (i : n) (t : ℝ) : a i t - b i = -(1 + (t - t₀) * μ i) := by
    simp [a, b]
    ring
  have hG := (isSelfConcordantBarrier_logBarrier a b).toSelfConcordantOn.add
    ((0 : ℝ →L[ℝ] ℝ).selfConcordantOn_add_const (-Real.log (X + t₀ • V).det) isOpen_univ
      convex_univ)
  refine ⟨_, _, hG, by simp [hab], fun t ht ↦ ?_⟩
  have hpos (i : n) : 0 < 1 + (t - t₀) * μ i :=
    neg_lt_zero.1 (hab i t ▸ (mem_strictFeasibleSet.1 ht.1).2 i)
  have hdet : (X + t • V).det = (X + t₀ • V).det * ∏ i, (1 + (t - t₀) * μ i) := by
    rw [← hμ (t - t₀), show X + t₀ • V + (t - t₀) • V = X + t • V by module]
  beta_reduce
  rw [hdet, Real.log_mul ht₀.det_pos.ne' (Finset.prod_ne_zero_iff.2 fun i _ ↦ (hpos i).ne'),
    Real.log_prod fun i _ ↦ (hpos i).ne']
  simp only [logBarrier_def, hab, neg_neg, zero_apply, zero_add]
  ring

/-- **Self-concordance of `-log det` along lines.** For real square matrices `X` and `V` with `V`
symmetric, `t ↦ -log det (X + t V)` is self-concordant on the open interval of those `t` for which
`X + t V` is positive definite (possibly empty, possibly all of `ℝ`). -/
theorem selfConcordantOn_neg_log_det (X V : Matrix n n ℝ) (hV : V.IsHermitian) :
    TauCeti.SelfConcordantOn (fun t : ℝ ↦ -Real.log (X + t • V).det)
      {t : ℝ | (X + t • V).PosDef} :=
  (isOpen_setOf_posDef_add_smul X V hV).selfConcordantOn_of_forall_exists_eqOn
    (convex_setOf_posDef_add_smul X V) fun _ ht₀ ↦ exists_selfConcordantOn_eqOn hV ht₀

end Matrix
