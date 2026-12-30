/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.OrientedLine.Basic
public import TauCeti.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Oriented lines and measure

An oriented line of the plane is a pair `(e, c) ∈ Circle × ℝ` (`TauCeti.orientedLineSet`), and the
space of oriented lines carries the measure `dθ ⊗ dc`, the product of the arclength measure
`TauCeti.circleArcLength` with Lebesgue measure. This file proves:

* `TauCeti.volume_orientedLineSet`: a line is a null set of the plane;
* `TauCeti.measurePreserving_orientedLineReversal`: reversing the orientation of lines,
  `(e, c) ↦ (−e, −c)`, preserves `dθ ⊗ dc` on the lines meeting an open set.

## References

* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

open Set MeasureTheory

namespace TauCeti

/-- A line in the plane is Lebesgue-null. -/
@[simp]
theorem volume_orientedLineSet (p : Circle × ℝ) : volume (orientedLineSet p) = 0 := by
  have hne : Complex.I * (p.1 : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero p.1.coe_ne_zero
  convert Measure.addHaar_setOf_inner_eq volume hne p.2 using 2
  ext z
  simp [mem_orientedLineSet, Complex.inner, add_comm, mul_comm]

/-- **Reversing lines preserves `dθ ⊗ dc`.** For an open set `U ⊆ ℂ`, the reversal
`(e, c) ↦ (−e, −c)` of the oriented lines meeting `U` (`TauCeti.orientedLineReversal`) preserves
the restriction of `dθ ⊗ dc` to them. -/
theorem measurePreserving_orientedLineReversal {U : Set ℂ} (hU : IsOpen U) :
    MeasurePreserving (orientedLineReversal U)
      ((circleArcLength.prod volume).comap Subtype.val)
      ((circleArcLength.prod volume).comap Subtype.val) := by
  have hS := (isOpen_setOf_orientedLineSet_inter_nonempty hU).measurableSet
  have hneg : MeasurePreserving (Neg.neg : Circle × ℝ → Circle × ℝ)
      (circleArcLength.prod volume) (circleArcLength.prod volume) := by
    have hn : (Neg.neg : Circle × ℝ → Circle × ℝ) = Prod.map ((-1 : Circle) * ·) Neg.neg :=
      funext fun p => Prod.ext (neg_one_mul p.1).symm rfl
    rw [hn]
    exact (measurePreserving_mul_left circleArcLength (-1)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hS' : Neg.neg ⁻¹' {p : Circle × ℝ | (orientedLineSet p ∩ U).Nonempty} =
      {p | (orientedLineSet p ∩ U).Nonempty} :=
    ext fun _ => neg_mem_setOf_orientedLineSet_inter_nonempty_iff
  have hres := hneg.restrict_preimage hS
  rw [hS'] at hres
  have hmap : ((circleArcLength.prod volume).comap
      (Subtype.val : {p : Circle × ℝ // (orientedLineSet p ∩ U).Nonempty} → Circle × ℝ)).map
        Subtype.val = (circleArcLength.prod volume).restrict
          {p | (orientedLineSet p ∩ U).Nonempty} :=
    map_comap_subtypeVal hS _
  -- Naming `ι'` elaborates it on the subtype `{p // …}` rather than on the set coercion that
  -- `.subtypeVal hS` would give, so both sides have the form that `hmap` rewrites.
  refine .of_comp_eq_comp (ι' := Subtype.val) measurable_subtypeVal (.subtypeVal hS) ?_
    (funext (coe_orientedLineReversal_apply U))
  rw [hmap]
  exact hres

end TauCeti
