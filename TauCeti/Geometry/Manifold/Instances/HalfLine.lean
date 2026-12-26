/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# The closed and open half-lines

This file collects the elementary geometry of the one-dimensional closed half-line
`EuclideanHalfSpace 1` (`[0, ∞)`) and its open interior `(0, ∞)`
(`⟨Set.Ioi 0, isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ`):

* `TauCeti.EuclideanHalfSpace.normalRay`: the inward normal ray `ℝ → EuclideanHalfSpace 1`,
  sending `r` to the point with zeroth coordinate `max r 0`, and its smoothness on `Ici 0`
  (`TauCeti.EuclideanHalfSpace.contMDiffOn_normalRay`) and along nonnegative `C^k` functions
  (`ContMDiff.normalRay`).
* `TauCeti.EuclideanHalfSpace.symm_normalRay_coord`, `TauCeti.EuclideanHalfSpace.injOn_coord` and
  `TauCeti.EuclideanHalfSpace.continuousOn_coord`: a point of a chart domain is recovered from its
  normal coordinate, and the normal coordinate of a chart into `EuclideanHalfSpace 1` is injective
  and continuous on the chart source.
* `TauCeti.EuclideanHalfSpace.reflectChart`: reversal `s ↦ C - s` of the normal coordinate on the
  open interval `(0, C)`, as an open partial homeomorphism of `EuclideanHalfSpace 1`, with its
  action on points and coordinates.
* `TauCeti.openHalfLineInclusion`, `TauCeti.contMDiff_openHalfLineInclusion`: the smooth inclusion
  of `(0, ∞)` into `EuclideanHalfSpace 1`.
-/

public section

noncomputable section

open Function Set Topology WithLp
open scoped Manifold ContDiff

namespace TauCeti

namespace EuclideanHalfSpace

/-- The inward normal ray of the one-dimensional half-space model: the point of
`EuclideanHalfSpace 1` at normal distance `r` from the boundary, for `r ≤ 0` the origin.

Truncating at `0` is what makes the ray a globally defined continuous map on `ℝ`; it is used
only for `0 ≤ r`, where `normalRay_normalCoord` inverts it. -/
def normalRay (r : ℝ) : EuclideanHalfSpace 1 := ⟨toLp 2 fun _ ↦ max r 0, le_max_right r 0⟩

/-- The normal coordinate of a point of the normal ray. -/
@[simp]
theorem normalRay_coe_apply (r : ℝ) : (normalRay r).val 0 = max r 0 := (rfl)

/-- The normal coordinate of a nonnegative point on the normal ray is its parameter. -/
theorem normalRay_coe_apply_of_nonneg {r : ℝ} (hr : 0 ≤ r) : (normalRay r).val 0 = r :=
  (normalRay_coe_apply r).trans (max_eq_left hr)

/-- The origin of the one-dimensional half-space model has vanishing normal coordinate. -/
@[simp]
theorem val_zero_apply : (0 : EuclideanHalfSpace 1).val 0 = 0 := (rfl)

/-- The normal ray starts at the origin. -/
@[simp]
theorem normalRay_zero : normalRay 0 = 0 := by
  refine _root_.EuclideanHalfSpace.ext _ _ ?_
  ext i
  rw [Subsingleton.elim i 0]
  simp [normalRay]

/-- The normal ray parametrizes the one-dimensional half-space model by its normal coordinate. -/
@[simp]
theorem normalRay_normalCoord (t : EuclideanHalfSpace 1) : normalRay (t.val 0) = t := by
  refine _root_.EuclideanHalfSpace.ext _ _ ?_
  ext i
  rw [Subsingleton.elim i 0]
  simp [normalRay, max_eq_left t.property]

/-- `normalRay` agrees on all reals with the totalized inverse `(𝓡∂ 1).symm` (which clips
negative coordinates to zero), and is a genuine inverse of `𝓡∂ 1` on the nonnegative reals. -/
theorem normalRay_eq_symm (r : ℝ) :
    normalRay r = (𝓡∂ 1).symm ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm r) := by
  refine _root_.EuclideanHalfSpace.ext _ _ ?_
  ext i
  rw [Subsingleton.elim i 0]
  simp [modelWithCornersEuclideanHalfSpace_symm_apply]

/-- The normal coordinate `t ↦ t.val 0` on the one-dimensional half-space model is `C^k`. -/
theorem contMDiff_val_zero {k : WithTop ℕ∞} :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ) k (fun t : EuclideanHalfSpace 1 ↦ t.val 0) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.contMDiff.comp
    (𝓡∂ 1).contMDiff).congr fun t ↦ by simp [modelWithCornersEuclideanHalfSpace_apply]

/-- The normal ray is continuous. -/
theorem continuous_normalRay : Continuous normalRay := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- The normal ray along a nonnegative `C^k` function is `C^k` into the one-dimensional
half-space model. -/
theorem _root_.ContMDiff.normalRay {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H' M] {k : WithTop ℕ∞} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f)
    (hf0 : ∀ x, 0 ≤ f x) : ContMDiff I (𝓡∂ 1) k fun x ↦ normalRay (f x) := by
  have hcoord : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) k
      fun x ↦ (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm (f x) :=
    (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm.contDiff.contMDiff.comp hf
  have hrange (x : M) : (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm (f x) ∈ range (𝓡∂ 1) := by
    rw [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq]
    simpa using hf0 x
  exact ((𝓡∂ 1).contMDiffOn_symm.comp_contMDiff hcoord hrange).congr fun x ↦ normalRay_eq_symm _

/-- A point of the one-dimensional half-space model vanishes exactly when its normal coordinate
does. -/
@[simp]
theorem eq_zero_iff {t : EuclideanHalfSpace 1} : t = 0 ↔ t.val 0 = 0 := by
  refine ⟨fun h ↦ by rw [h]; rfl, fun h ↦ ?_⟩
  rw [← normalRay_normalCoord t, h, normalRay_zero]

/-- The normal ray is `C^k` on the nonnegative reals, where it is the inverse of the model with
corners of the half-line. -/
theorem contMDiffOn_normalRay {k : WithTop ℕ∞} :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) k normalRay (Ici 0) := by
  refine ((𝓡∂ 1).contMDiffOn_symm.comp
    (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm.contDiff.contMDiff.contMDiffOn
    fun r hr ↦ ?_).congr fun r _ ↦ normalRay_eq_symm r
  rw [mem_preimage, range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq]
  simpa using hr

section Chart

variable {M : Type*} [TopologicalSpace M] {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)}

/-- A point of a chart domain is recovered from its normal coordinate. -/
theorem symm_normalRay_coord {y : M} (hy : y ∈ e.source) :
    e.symm (normalRay ((e y).val 0)) = y := by
  rw [normalRay_normalCoord, e.left_inv hy]

/-- The normal coordinate is injective on the source of a chart into `EuclideanHalfSpace 1`. -/
theorem injOn_coord : InjOn (fun y ↦ (e y).val 0) e.source := fun y hy z hz h ↦ by
  rw [← symm_normalRay_coord hy, ← symm_normalRay_coord hz]
  exact congrArg (fun s ↦ e.symm (normalRay s)) h

/-- The normal coordinate is continuous on the source of a chart into `EuclideanHalfSpace 1`. -/
theorem continuousOn_coord : ContinuousOn (fun y ↦ (e y).val 0) e.source := by
  have h : Continuous fun t : EuclideanHalfSpace 1 ↦ t.val 0 := by fun_prop
  exact h.comp_continuousOn e.continuousOn

end Chart

/-- Reversal of the normal coordinate `s ↦ C - s` on the open interval `(0, C)`, as an open
partial homeomorphism of the half-line `EuclideanHalfSpace 1`. -/
noncomputable def reflectChart (C : ℝ) :
    OpenPartialHomeomorph (EuclideanHalfSpace 1) (EuclideanHalfSpace 1) where
  toFun := fun w => normalRay (C - w.val 0)
  invFun := fun w => normalRay (C - w.val 0)
  source := {w | 0 < w.val 0 ∧ w.val 0 < C}
  target := {w | 0 < w.val 0 ∧ w.val 0 < C}
  map_source' := fun w hw => by
    simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [normalRay_coe_apply_of_nonneg (by linarith [hw.2])]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  map_target' := fun w hw => by
    simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [normalRay_coe_apply_of_nonneg (by linarith [hw.2])]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  left_inv' := fun w hw => by
    simp only [Set.mem_ofPred_eq] at hw
    rw [normalRay_coe_apply_of_nonneg (by linarith [hw.2])]
    rw [show C - (C - w.val 0) = w.val 0 by ring, normalRay_normalCoord]
  right_inv' := fun w hw => by
    simp only [Set.mem_ofPred_eq] at hw
    rw [normalRay_coe_apply_of_nonneg (by linarith [hw.2])]
    rw [show C - (C - w.val 0) = w.val 0 by ring, normalRay_normalCoord]
  open_source := by
    have hc : Continuous fun w : EuclideanHalfSpace 1 => w.val 0 := by fun_prop
    exact isOpen_Ioo.preimage hc
  open_target := by
    have hc : Continuous fun w : EuclideanHalfSpace 1 => w.val 0 := by fun_prop
    exact isOpen_Ioo.preimage hc
  continuousOn_toFun := by
    have hc : Continuous fun w : EuclideanHalfSpace 1 => w.val 0 := by fun_prop
    exact (continuous_normalRay.comp (continuous_const.sub hc)).continuousOn
  continuousOn_invFun := by
    have hc : Continuous fun w : EuclideanHalfSpace 1 => w.val 0 := by fun_prop
    exact (continuous_normalRay.comp (continuous_const.sub hc)).continuousOn

/-- On a point `w` of the half-line with coordinate `s = w.val 0`, `reflectChart C` sends `w` to
`normalRay (C - s)`; when `s ≤ C`, `reflectChart_coord` gives the coordinate `C - s`. -/
lemma reflectChart_apply (C : ℝ) (w : EuclideanHalfSpace 1) :
    reflectChart C w = normalRay (C - w.val 0) := (rfl)

@[simp]
lemma reflectChart_source (C : ℝ) :
    (reflectChart C).source = {w : EuclideanHalfSpace 1 | 0 < w.val 0 ∧ w.val 0 < C} := (rfl)

@[simp]
lemma reflectChart_target (C : ℝ) :
    (reflectChart C).target = {w : EuclideanHalfSpace 1 | 0 < w.val 0 ∧ w.val 0 < C} := (rfl)

@[simp]
lemma reflectChart_symm (C : ℝ) : (reflectChart C).symm = reflectChart C := (rfl)

/-- On the half-line, the coordinate of the reflected point is `C - s` when `s ≤ C`. -/
@[simp]
lemma reflectChart_coord {C : ℝ} {w : EuclideanHalfSpace 1} (hw : w.val 0 ≤ C) :
    (reflectChart C w).val 0 = C - w.val 0 := by
  rw [reflectChart_apply, normalRay_coe_apply_of_nonneg (by linarith)]

lemma reflectChart_apply_normalRay (C s : ℝ) (hs : 0 ≤ s) :
    reflectChart C (normalRay s) = normalRay (C - s) := by
  rw [reflectChart_apply, normalRay_coe_apply_of_nonneg hs]

end EuclideanHalfSpace

/-- Inclusion of the open half-line `(0, ∞)` into the closed half-line `EuclideanHalfSpace 1`. -/
def openHalfLineInclusion (y : (⟨Ioi 0, isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ)) :
    EuclideanHalfSpace 1 :=
  EuclideanHalfSpace.normalRay y.val

/-- The `0`-th coordinate of `openHalfLineInclusion y` is `y`. -/
@[simp]
theorem coe_openHalfLineInclusion_apply
    (y : (⟨Ioi 0, isOpen_Ioi⟩ : TopologicalSpace.Opens ℝ)) :
    (openHalfLineInclusion y).val 0 = y.val := by
  rw [openHalfLineInclusion, EuclideanHalfSpace.normalRay_coe_apply,
    max_eq_left (Set.mem_Ioi.mp y.property).le]

/-- The inclusion `(0, ∞) → [0, ∞)` is smooth with respect to `𝓘(ℝ, ℝ)` and `𝓡∂ 1`. -/
theorem contMDiff_openHalfLineInclusion :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ openHalfLineInclusion :=
  contMDiff_subtypeVal.normalRay fun y ↦ (Set.mem_Ioi.mp y.property).le

end TauCeti
