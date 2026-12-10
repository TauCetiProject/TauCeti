/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Shifted

/-!
# Dyadic maximal functions of the shifted grids

For a shift `a : ι → Fin 3`, the **shifted dyadic maximal function** of `f : ℝⁿ → F` is

`M^a f x = sup_{Q ∋ x} ⨍_Q ‖f‖`,

the supremum of the averages of `‖f‖` over the cubes `Q` of the shifted dyadic grid with shift `a`
containing `x`, one of each level (`TauCeti.shiftedDyadicMaximalFunction`). The zero shift gives
the dyadic maximal function `TauCeti.dyadicMaximalFunction`.

The `3ⁿ` shifted grids together control the uncentred maximal function
`TauCeti.uncenteredMaximalFunction`, whose balls for the sup norm on `ℝⁿ` are the open cubes,
pointwise and in both directions:

* `M^a f ≤ M_u f` for every shift `a`: a shifted dyadic cube containing `x` lies in the closed cube
  of the same volume around its centre, and closed cubes containing `x` are approximated from
  outside by open cubes containing `x`;
* `M_u f ≤ 3ⁿ sup_a M^a f`: by the one-third trick
  (`TauCeti.exists_closedBall_subset_shiftedDyadicCube`), an open cube of side `2r` lies in a cube
  of one of the shifted grids of side at most `6r`, hence of at most `3ⁿ` times its volume.

Each shifted grid is nested like the standard one, so `M^a` is the maximal function of the
martingale of averages along a dyadic filtration. The comparison therefore transfers estimates
for martingale maximal functions to the uncentred maximal function, at the cost of the factor
`3ⁿ` and of a union or sum over the `3ⁿ` shifts.

## Main declarations

* `TauCeti.shiftedDyadicMaximalFunction`, with
  `TauCeti.setLAverage_le_shiftedDyadicMaximalFunction`, `TauCeti.shiftedDyadicMaximalFunction_le`
  and `TauCeti.lt_shiftedDyadicMaximalFunction_iff` as its interface, and
  `TauCeti.shiftedDyadicMaximalFunction_zero` for the zero shift.
* `TauCeti.measurable_shiftedDyadicMaximalFunction`: `M^a f` is Borel measurable.
* `TauCeti.shiftedDyadicMaximalFunction_le_uncenteredMaximalFunction`: `M^a f ≤ M_u f`.
* `TauCeti.uncenteredMaximalFunction_le_three_pow_mul_iSup_shiftedDyadicMaximalFunction`:
  `M_u f ≤ 3ⁿ sup_a M^a f`.
* `TauCeti.setOf_three_pow_mul_lt_uncenteredMaximalFunction_subset`: the superlevel set
  `{M_u f > 3ⁿ t}` lies in the union of the superlevel sets `{M^a f > t}`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.2.c, pp. 193–196.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal

variable {ι : Type*} [Fintype ι] {F : Type*} [ENorm F] {f : (ι → ℝ) → F} {x : ι → ℝ}
  {a : ι → Fin 3} {k : ℤ} {m : ι → ℤ} {b t : ℝ≥0∞}

/-- The **shifted dyadic maximal function** of `f` for the shift `a`: the supremum of the averages
of `‖f‖` over the cubes of the shifted dyadic grid with shift `a` containing `x`, one of each
level. -/
noncomputable def shiftedDyadicMaximalFunction (a : ι → Fin 3) (f : (ι → ℝ) → F) (x : ι → ℝ) :
    ℝ≥0∞ :=
  ⨆ k : ℤ, ⨍⁻ y in shiftedDyadicCube a k (shiftedDyadicIndex a k x), ‖f y‖ₑ ∂volume

theorem shiftedDyadicMaximalFunction_def (a : ι → Fin 3) (f : (ι → ℝ) → F) (x : ι → ℝ) :
    shiftedDyadicMaximalFunction a f x =
      ⨆ k : ℤ, ⨍⁻ y in shiftedDyadicCube a k (shiftedDyadicIndex a k x), ‖f y‖ₑ ∂volume :=
  (rfl)

/-- The zero shift gives the dyadic maximal function. -/
@[simp]
theorem shiftedDyadicMaximalFunction_zero (f : (ι → ℝ) → F) :
    shiftedDyadicMaximalFunction 0 f = dyadicMaximalFunction f := by
  ext x
  simp [shiftedDyadicMaximalFunction_def, dyadicMaximalFunction_def]

/-- The average of `‖f‖` over a cube of the shifted grid containing `x` is at most the shifted
dyadic maximal function at `x`. -/
theorem setLAverage_le_shiftedDyadicMaximalFunction (f : (ι → ℝ) → F)
    (hx : x ∈ shiftedDyadicCube a k m) :
    ⨍⁻ y in shiftedDyadicCube a k m, ‖f y‖ₑ ∂volume ≤ shiftedDyadicMaximalFunction a f x := by
  rw [← mem_shiftedDyadicCube.1 hx]
  exact le_iSup (fun k => ⨍⁻ y in shiftedDyadicCube a k (shiftedDyadicIndex a k x), ‖f y‖ₑ ∂volume)
    k

/-- The shifted dyadic maximal function at `x` is at most any bound for the averages of `‖f‖`
over the cubes of the shifted grid containing `x`. -/
theorem shiftedDyadicMaximalFunction_le
    (h : ∀ k m, x ∈ shiftedDyadicCube a k m → ⨍⁻ y in shiftedDyadicCube a k m, ‖f y‖ₑ ∂volume ≤ b) :
    shiftedDyadicMaximalFunction a f x ≤ b :=
  iSup_le fun k => h k _ (mem_shiftedDyadicCube_shiftedDyadicIndex a k x)

/-- The shifted dyadic maximal function exceeds `t` at `x` exactly when the average of `‖f‖` over
some cube of the shifted grid containing `x` does. -/
theorem lt_shiftedDyadicMaximalFunction_iff :
    t < shiftedDyadicMaximalFunction a f x ↔
      ∃ k m, x ∈ shiftedDyadicCube a k m ∧ t < ⨍⁻ y in shiftedDyadicCube a k m, ‖f y‖ₑ ∂volume := by
  refine ⟨fun h => ?_, fun ⟨k, m, hx, hlt⟩ => hlt.trans_le
    (setLAverage_le_shiftedDyadicMaximalFunction f hx)⟩
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 h
  exact ⟨k, _, mem_shiftedDyadicCube_shiftedDyadicIndex a k x, hk⟩

/-- The shifted dyadic maximal function is Borel measurable: at each level it depends on `x` only
through the shifted dyadic index, and it is a countable supremum over the levels. No hypothesis
on `f` is needed. -/
@[fun_prop]
theorem measurable_shiftedDyadicMaximalFunction (a : ι → Fin 3) (f : (ι → ℝ) → F) :
    Measurable (shiftedDyadicMaximalFunction a f) := by
  refine Measurable.iSup fun k => (measurable_of_countable
    fun m : ι → ℤ => ⨍⁻ y in shiftedDyadicCube a k m, ‖f y‖ₑ ∂volume).comp ?_
  refine measurable_to_countable' fun m => ?_
  rw [show shiftedDyadicIndex a k ⁻¹' {m} = shiftedDyadicCube a k m from
    Set.ext fun _ => mem_shiftedDyadicCube.symm]
  exact measurableSet_shiftedDyadicCube a k m

/-- **Each shifted dyadic maximal function is controlled by the uncentred one**: `M^a f ≤ M_u f`,
for the sup norm on `ℝⁿ`. A shifted dyadic cube containing `x` lies in the closed cube of the same
volume around its centre, whose average is at most `M_u f x`. -/
theorem shiftedDyadicMaximalFunction_le_uncenteredMaximalFunction (a : ι → Fin 3)
    (f : (ι → ℝ) → F) (x : ι → ℝ) :
    shiftedDyadicMaximalFunction a f x ≤ uncenteredMaximalFunction volume f x := by
  refine shiftedDyadicMaximalFunction_le fun k m hx => ?_
  have hk : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hsub := shiftedDyadicCube_subset_closedBall a k m
  set B := closedBall (fun i => ((m i : ℝ) + (-1) ^ k * (a i : ℕ) / 3 + 2⁻¹) * 2 ^ k) (2 ^ k / 2)
  have hvol : volume B = volume (shiftedDyadicCube a k m) := by
    rw [Real.volume_pi_closedBall _ (by positivity), volume_shiftedDyadicCube,
      mul_div_cancel₀ _ two_ne_zero]
  calc ⨍⁻ y in shiftedDyadicCube a k m, ‖f y‖ₑ ∂volume
      ≤ ⨍⁻ y in B, ‖f y‖ₑ ∂volume := by
        rw [setLAverage_eq, setLAverage_eq, hvol]
        gcongr
    _ ≤ uncenteredMaximalFunction volume f x :=
        setLAverage_closedBall_le_uncenteredMaximalFunction
          ⟨2 ^ k, half_lt_self hk, measure_ball_lt_top.ne⟩ (hsub hx)

/-- **The uncentred maximal function is controlled by the shifted dyadic ones**:
`M_u f ≤ 3ⁿ sup_a M^a f`, the supremum over the `3ⁿ` shifts, for the sup norm on `ℝⁿ`. By the
one-third trick an open cube of side `2r` containing `x` lies in a cube of one of the shifted grids
whose side is at most `6r`, so whose volume is at most `3ⁿ` times that of the open cube. -/
theorem uncenteredMaximalFunction_le_three_pow_mul_iSup_shiftedDyadicMaximalFunction
    (f : (ι → ℝ) → F) (x : ι → ℝ) :
    uncenteredMaximalFunction volume f x ≤
      3 ^ Fintype.card ι * ⨆ a, shiftedDyadicMaximalFunction a f x := by
  refine uncenteredMaximalFunction_le fun y r hx => ?_
  have hr : 0 < r := pos_of_mem_ball hx
  obtain ⟨k, a, m, -, hk, hsub⟩ := exists_closedBall_subset_shiftedDyadicCube y hr
  have hBQ : ball y r ⊆ shiftedDyadicCube a k m := ball_subset_closedBall.trans hsub
  have hvol : volume (shiftedDyadicCube a k m) ≤ 3 ^ Fintype.card ι * volume (ball y r) := by
    rw [volume_shiftedDyadicCube, Real.volume_pi_ball _ hr]
    calc ENNReal.ofReal ((2 ^ k) ^ Fintype.card ι)
        ≤ ENNReal.ofReal ((3 * (2 * r)) ^ Fintype.card ι) :=
          ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (zpow_pos two_pos k).le (by linarith) _)
      _ = 3 ^ Fintype.card ι * ENNReal.ofReal ((2 * r) ^ Fintype.card ι) := by
          rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat]
  calc ⨍⁻ z in ball y r, ‖f z‖ₑ ∂volume
      ≤ volume (shiftedDyadicCube a k m) / volume (ball y r) *
          ⨍⁻ z in shiftedDyadicCube a k m, ‖f z‖ₑ ∂volume :=
        setLAverage_le_div_mul_setLAverage_of_subset hBQ
          (by rw [volume_shiftedDyadicCube]; exact ENNReal.ofReal_ne_top)
    _ ≤ 3 ^ Fintype.card ι * shiftedDyadicMaximalFunction a f x := by
        gcongr
        · exact ENNReal.div_le_of_le_mul hvol
        · exact setLAverage_le_shiftedDyadicMaximalFunction f (hBQ hx)
    _ ≤ 3 ^ Fintype.card ι * ⨆ a, shiftedDyadicMaximalFunction a f x := by
        gcongr
        exact le_iSup (fun a => shiftedDyadicMaximalFunction a f x) a

/-- The superlevel set of the uncentred maximal function at height `3ⁿ t` lies in the union over
the `3ⁿ` shifts of the superlevel sets of the shifted dyadic maximal functions at height `t`. -/
theorem setOf_three_pow_mul_lt_uncenteredMaximalFunction_subset (f : (ι → ℝ) → F) (t : ℝ≥0∞) :
    {x | 3 ^ Fintype.card ι * t < uncenteredMaximalFunction volume f x} ⊆
      ⋃ a, {x | t < shiftedDyadicMaximalFunction a f x} := by
  intro x hx
  have h := (mem_ofPred_eq ▸ hx).trans_le
    (uncenteredMaximalFunction_le_three_pow_mul_iSup_shiftedDyadicMaximalFunction f x)
  rw [ENNReal.mul_lt_mul_iff_right (by positivity) (by simp)] at h
  simpa only [mem_iUnion, mem_ofPred_eq] using lt_iSup_iff.1 h

end TauCeti
