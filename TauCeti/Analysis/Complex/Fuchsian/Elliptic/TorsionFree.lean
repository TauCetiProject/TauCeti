/-
Copyright (c) 2026 The Tau Ceti contributors, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.ProperAction
public import Mathlib.LinearAlgebra.Matrix.Trace

import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree

/-!
# Elliptic exclusion in discrete torsion-free projective subgroups

The free action on the upper half-plane excludes elliptic elements. In terms of an
`SL(2, ℝ)` lift this gives an absolute trace of at least two.

The argument is adapted from PaperLib's TwoGeneratorFree.lean under Apache 2.0.
[Public adaptation](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Analysis/Complex/Fuchsian/TwoGeneratorFree.lean#L186),
[original file](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Analysis/Complex/Fuchsian/TwoGeneratorFree.lean).
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups

namespace Subgroup

/-- Every lift of an element of a discrete torsion-free projective subgroup has absolute trace
at least two. An elliptic lift would give a nonidentity element fixing an interior point. -/
theorem two_le_abs_trace_of_mem_of_isMulTorsionFree (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] [IsMulTorsionFree Γ] {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) ∈ Γ) :
    2 ≤ |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)| := by
  by_contra! h
  have hell : (mapGL ℝ A).IsElliptic := (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).2 h
  let z : ℍ := UpperHalfPlane.fixedPt (mapGL ℝ A) hell
  have hz : (A : PSL(2, ℝ)) • z = z := by
    rw [UpperHalfPlane.pslMk_smul, ← mapGL_smul]
    exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by simp) hell).2 rfl
  let a : Γ := ⟨(A : PSL(2, ℝ)), hA⟩
  have hfree := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree (G := Γ) (X := ℍ)
  have ha : a = 1 := isCancelSMul_iff_eq_one_of_smul_eq.mp hfree a z hz
  have hA1 : (A : PSL(2, ℝ)) = 1 := congrArg Subtype.val ha
  rw [QuotientGroup.eq_one_iff, mem_center_iff_eq_one_or_eq_neg_one] at hA1
  rcases hA1 with rfl | rfl <;> norm_num [Matrix.trace_fin_two] at h

end Subgroup
