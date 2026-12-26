/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Completion.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# The maximum-determinant completion of a partial matrix

Let `A` be a partial matrix with pattern a graph `G` on a finite index type, over `ℝ` or `ℂ`. If
`A` has a positive definite completion, then it has a unique one, `F`, of maximal determinant, and
`F` is the only positive definite completion whose inverse vanishes at every position off the
pattern (`SimpleGraph.exists_posDef_completion_isGreatest_det`). No condition on `G` is needed.

* *Vanishing inverse implies maximal determinant*
  (`SimpleGraph.IsPatternCompletion.re_det_lt_of_inv_apply_eq_zero`). If `F⁻¹` vanishes off the
  pattern and `B` agrees with `F` on it, then `tr (B F⁻¹) = tr (F F⁻¹) = n`, since only entries of
  `B` in the pattern contribute (`SimpleGraph.IsPatternCompletion.trace_mul_eq`). By the
  inequality of arithmetic and geometric means for the eigenvalues of `F^(-1/2) B F^(-1/2)`,
  `det B < det F` unless `B = F`. This also gives uniqueness.
* *Maximal determinant implies vanishing inverse*
  (`Matrix.PosDef.inv_apply_eq_zero_of_forall_re_det_le`). If `E` is Hermitian and supported at the
  positions `(i, j)` and `(j, i)` off the pattern, then `F + t E` is a completion, positive
  definite for small real `t`. By Jacobi's formula the derivative of its determinant at `t = 0` is
  `det F · tr (F⁻¹ E)`, which is `2 det F · |F⁻¹ i j|²` for a suitable `E`.
* *Existence*. The positive semidefinite completions form a compact set
  (`SimpleGraph.isCompact_setOf_posSemidef_isPatternCompletion`), as the diagonal bounds every
  entry. The determinant attains its maximum on it, which is positive when there is a positive
  definite completion.

For a Gaussian vector whose covariance is known on the pattern, `F` is the covariance of largest
entropy, and the zeros of `F⁻¹` are conditional independences.

## Main results

* `SimpleGraph.exists_posDef_completion_isGreatest_det`: existence, uniqueness and the
  characterization by the inverse of the **maximum-determinant completion**.
* `SimpleGraph.IsPatternCompletion.re_det_lt_of_inv_apply_eq_zero` and
  `Matrix.PosDef.inv_apply_eq_zero_of_forall_re_det_le`: the two halves of the characterization.

## References

* M. Bakonyi and H. J. Woerdeman, *Matrix Completions, Moments, and Sums of Hermitian Squares*,
  Princeton University Press, 2011, Theorem 1.4.3, pp. 42–43, and Corollary 1.4.5, p. 44.
* R. Grone, C. R. Johnson, E. M. Sá and H. Wolkowicz, *Positive definite completions of partial
  Hermitian matrices*, Linear Algebra Appl. 58 (1984), 109–124.
-/

public section

open Matrix
open scoped ComplexOrder

namespace SimpleGraph

variable {V 𝕜 : Type*} [RCLike 𝕜] {G : SimpleGraph V} {A B F : Matrix V V 𝕜}

/-- The positive semidefinite completions of a partial matrix form a compact set. -/
theorem isCompact_setOf_posSemidef_isPatternCompletion [Finite V] (G : SimpleGraph V)
    (A : Matrix V V 𝕜) :
    IsCompact {B : Matrix V V 𝕜 | B.PosSemidef ∧ G.IsPatternCompletion A B} := by
  have := Fintype.ofFinite V
  -- every entry of a positive semidefinite completion is bounded by the diagonal of `A`
  obtain ⟨C, hC⟩ := (Set.finite_range fun i ↦ ‖A i i‖).bddAbove
  have hK : IsCompact (Set.pi Set.univ fun _ : V ↦ Set.pi Set.univ fun _ : V ↦
      Metric.closedBall (0 : 𝕜) C) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  refine hK.of_isClosed_subset ?_ fun B hB i _ j _ ↦ ?_
  · simp only [isPatternCompletion_iff, Set.ofPred_and, Set.ofPred_forall]
    refine isClosed_setOfPred_posSemidef.inter ?_
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (f := fun B : Matrix V V 𝕜 ↦ B i j) (by fun_prop) continuous_const
  · rw [mem_closedBall_zero_iff]
    refine hB.1.norm_le_of_norm_apply_self_le (fun k ↦ ?_) i j
    rw [hB.2.apply_eq (Or.inl rfl)]
    exact hC ⟨k, rfl⟩

variable [Fintype V] [DecidableEq V]

/-- **A completion whose inverse vanishes off the pattern has the largest determinant.** Let `F`
be positive definite with `F⁻¹` vanishing off the pattern `G`. Every positive semidefinite
`B ≠ F` that agrees with `F` on the pattern has `det B < det F`. -/
theorem IsPatternCompletion.re_det_lt_of_inv_apply_eq_zero (h : G.IsPatternCompletion F B)
    (hF : F.PosDef) (hinv : ∀ i j, i ≠ j → ¬G.Adj i j → F⁻¹ i j = 0) (hB : B.PosSemidef)
    (hne : B ≠ F) : RCLike.re B.det < RCLike.re F.det := by
  refine hB.re_det_lt_of_re_trace_mul_inv_le_card hF (le_of_eq ?_) hne
  rw [h.trace_mul_eq hinv, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hF.isUnit), trace_one,
    RCLike.natCast_re]

/-- **The inverse of a completion of largest determinant vanishes off the pattern.** If `F` is
positive definite and no positive definite matrix that agrees with `F` on the pattern `G` has a
larger determinant, then `F⁻¹ i j = 0` for all `i ≠ j` not adjacent in `G`. -/
theorem _root_.Matrix.PosDef.inv_apply_eq_zero_of_forall_re_det_le (hF : F.PosDef)
    (hmax : ∀ B : Matrix V V 𝕜, B.PosDef → G.IsPatternCompletion F B →
      RCLike.re B.det ≤ RCLike.re F.det)
    {i j : V} (hij : i ≠ j) (hadj : ¬G.Adj i j) : F⁻¹ i j = 0 := by
  -- the direction `E` is Hermitian, supported at `(i, j)` and `(j, i)`, and `tr (F⁻¹ E) = 2 |c|²`
  set c := F⁻¹ i j with hc
  have hc' : F⁻¹ j i = star c := (hF.inv.isHermitian.apply j i).symm
  let E : Matrix V V 𝕜 := single i j c + single j i (star c)
  have hE : E.IsHermitian := by
    simp [E, IsHermitian, conjTranspose_add, conjTranspose_single, add_comm]
  have hcompl (t : ℝ) : G.IsPatternCompletion F (F + t • E) := by
    refine isPatternCompletion_iff.2 fun k l hkl ↦ ?_
    have h₁ : ¬(i = k ∧ j = l) := by
      rintro ⟨rfl, rfl⟩
      exact hkl.elim hij hadj
    have h₂ : ¬(j = k ∧ i = l) := by
      rintro ⟨rfl, rfl⟩
      exact hkl.elim hij.symm fun h ↦ hadj h.symm
    simp [E, h₁, h₂]
  have htr : (F⁻¹ * E).trace = ((2 * ‖c‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [E, mul_add, trace_add, trace_mul_single, ← hc, hc', RCLike.star_def,
      op_smul_eq_mul]
    push_cast
    rw [RCLike.conj_mul, RCLike.mul_conj]
    ring
  -- `t = 0` is a local maximum of `det (F + t E)`
  have hloc : IsLocalMax (fun t : ℝ ↦ RCLike.re (F + t • E).det) 0 := by
    filter_upwards [(isOpen_setOf_posDef_add_smul F E hE).mem_nhds
      (show (0 : ℝ) ∈ {t : ℝ | (F + t • E).PosDef} by simpa using hF)] with t ht
    simpa using hmax _ ht (hcompl t)
  have hderiv : HasDerivAt (fun t : ℝ ↦ (F + t • E).det) (F.det * (F⁻¹ * E).trace) 0 := by
    have hentry (k l : V) : HasDerivAt (fun t : ℝ ↦ (F + t • E) k l) (E k l) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (E k l)).const_add (F k l)
    simpa using hasDerivAt_det_of_entries hentry
      (by simpa using (isUnit_iff_isUnit_det _).1 hF.isUnit)
  have hzero := hloc.hasDerivAt_eq_zero (RCLike.reCLM.hasFDerivAt.comp_hasDerivAt 0 hderiv)
  rw [RCLike.reCLM_apply, htr, RCLike.re_mul_ofReal] at hzero
  have hdet := (RCLike.pos_iff.1 hF.det_pos).1.ne'
  simpa [hdet] using hzero

/-- **The maximum-determinant completion.** If a partial matrix `A` with pattern `G` has a positive
definite completion, then it has one, `F`, whose determinant is larger than that of every other
positive definite completion, and `F` is the only positive definite completion whose inverse
vanishes at every position off the pattern. -/
theorem exists_posDef_completion_isGreatest_det
    (h : ∃ B : Matrix V V 𝕜, B.PosDef ∧ G.IsPatternCompletion A B) :
    ∃ F : Matrix V V 𝕜, F.PosDef ∧ G.IsPatternCompletion A F ∧
      (∀ B, B.PosDef → G.IsPatternCompletion A B → B ≠ F → RCLike.re B.det < RCLike.re F.det) ∧
      ∀ B, B.PosDef → G.IsPatternCompletion A B →
        ((∀ i j, i ≠ j → ¬G.Adj i j → B⁻¹ i j = 0) ↔ B = F) := by
  obtain ⟨B₀, hB₀, hB₀A⟩ := h
  obtain ⟨F, ⟨hF, hFA⟩, hmax⟩ :=
    (isCompact_setOf_posSemidef_isPatternCompletion G A).exists_isMaxOn ⟨B₀, hB₀.posSemidef, hB₀A⟩
      (RCLike.continuous_re.comp (continuous_id.matrix_det (R := 𝕜))).continuousOn
  replace hmax (B : Matrix V V 𝕜) (hB : B.PosSemidef) (hBA : G.IsPatternCompletion A B) :
      RCLike.re B.det ≤ RCLike.re F.det := hmax ⟨hB, hBA⟩
  have hFpos : F.PosDef := hF.posDef_iff_det_ne_zero.2 fun h0 ↦ by
    have := (RCLike.pos_iff.1 hB₀.det_pos).1.trans_le (hmax B₀ hB₀.posSemidef hB₀A)
    simp [h0] at this
  have hinv (i j : V) (hij : i ≠ j) (hadj : ¬G.Adj i j) : F⁻¹ i j = 0 :=
    hFpos.inv_apply_eq_zero_of_forall_re_det_le
      (fun B hB hBF ↦ hmax B hB.posSemidef (hFA.trans hBF)) hij hadj
  have hlt (B : Matrix V V 𝕜) (hB : B.PosDef) (hBA : G.IsPatternCompletion A B) (hne : B ≠ F) :
      RCLike.re B.det < RCLike.re F.det :=
    (hFA.symm.trans hBA).re_det_lt_of_inv_apply_eq_zero hFpos hinv hB.posSemidef hne
  refine ⟨F, hFpos, hFA, hlt, fun B hB hBA ↦ ⟨fun hBinv ↦ ?_, fun h ↦ h ▸ hinv⟩⟩
  by_contra hne
  exact (hlt B hB hBA hne).not_gt
    ((hBA.symm.trans hFA).re_det_lt_of_inv_apply_eq_zero hB hBinv hF (Ne.symm hne))

end SimpleGraph
