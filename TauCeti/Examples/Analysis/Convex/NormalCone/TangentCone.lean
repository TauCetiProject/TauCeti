/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.TangentCone.DimOne
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.Convex.NormalCone.TangentCone

/-!
# Checks: tangent cones of the unit interval

Checks of the polarity between tangent and normal cones for `C = [0, 1] ⊆ ℝ` at its endpoint `0`.

* The numbers `u` with `u * c ≤ 0` for all `c ∈ C` are those with `u ≤ 0`
  (`forall_inner_Icc_nonpos_iff`), and the positive tangent cone is their polar `[0, ∞)`
  (`posTangentConeAt_Icc_zero`).
* The two-sided tangent cone at `0` is all of `ℝ` (`tangentConeAt_Icc_zero`), whose polar is `{0}`.
  So the polarity fails if it is stated with `tangentConeAt ℝ`.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti.Examples.NormalCone

/-- The outward normals of `[0, 1]` at `0` are the nonpositive numbers. -/
theorem forall_inner_Icc_nonpos_iff {u : ℝ} :
    (∀ c ∈ Icc (0 : ℝ) 1, ⟪u, c - 0⟫ ≤ 0) ↔ u ≤ 0 := by
  simp only [sub_zero, RCLike.inner_apply, conj_trivial]
  refine ⟨fun h ↦ ?_, fun hu c hc ↦ mul_nonpos_of_nonneg_of_nonpos hc.1 hu⟩
  simpa only [one_mul] using h 1 (right_mem_Icc.2 zero_le_one)

/-- The positive tangent cone of `[0, 1]` at `0` is `[0, ∞)`. -/
theorem posTangentConeAt_Icc_zero : posTangentConeAt (Icc (0 : ℝ) 1) 0 = Ici 0 := by
  ext v
  rw [(convex_Icc (0 : ℝ) 1).mem_posTangentConeAt_iff_forall_inner_nonpos
    (subset_closure (left_mem_Icc.2 zero_le_one)), mem_Ici]
  simp only [forall_inner_Icc_nonpos_iff]
  simp only [RCLike.inner_apply, conj_trivial]
  refine ⟨fun h ↦ ?_, fun hv u hu ↦ mul_nonpos_of_nonneg_of_nonpos hv hu⟩
  linarith [h (-1) (by norm_num)]

/-- The two-sided tangent cone of `[0, 1]` at `0` is the whole line. -/
theorem tangentConeAt_Icc_zero : tangentConeAt ℝ (Icc (0 : ℝ) 1) 0 = univ :=
  tangentConeAt_eq_univ
    (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.2 zero_le_one)).accPt

end TauCeti.Examples.NormalCone
