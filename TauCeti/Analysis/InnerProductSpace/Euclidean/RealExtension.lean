/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Restricting complex coordinates, and extending them by real functions

Write `ℂ^ι` in real coordinates as `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`, and let `A` be a set
of indices. Reading the coordinates in `A` of a point of `ℂ^ι` is a continuous linear map
`ℂ^ι → ℂ^A` (`TauCeti.coordRestrict`). In the other direction, let `r : ℂ^A → ℝ^ι` be a function.
The *real extension* of `w ∈ ℂ^A` by `r` is the point of `ℂ^ι` whose coordinates in `A` are those of
`w` and whose coordinates outside `A` are the real numbers `r_j(w)` (`TauCeti.realExtension`). For
`r = 0` it is the extension by zero.

## Main definitions

* `TauCeti.coordRestrict`: the coordinates in `A` of a point of `ℂ^ι`.
* `TauCeti.realExtension`: the extension of `w ∈ ℂ^A` by real coordinates outside `A`.

## Main results

* `TauCeti.coordRestrict_realExtension`: restricting a real extension gives back the point.
* `TauCeti.eq_realExtension`: a point is a real extension as soon as its coordinates are the
  prescribed ones.
* `TauCeti.continuous_realExtension`, `TauCeti.contDiffAt_realExtension`: the real extension by a
  continuous function is continuous, and by a smooth function it is smooth.
-/

public section

noncomputable section

namespace TauCeti

variable {ι : Type*} {A : Set ι}

variable (A) in
/-- The coordinates `z_j`, `j ∈ A`, of a point of `ℂ^ι = ℝ^ι × ℝ^ι`. -/
def coordRestrict :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℝ A × EuclideanSpace ℝ A :=
  let r : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ A :=
    { toLinearMap := (LinearMap.funLeft ℝ ℝ (Subtype.val : A → ι)).withLpMap 2
      cont := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (j : ι)) }
  r.prodMap r

/-- The `q`-coordinates of `TauCeti.coordRestrict A v` are those of `v` indexed by `A`. -/
@[simp]
theorem coordRestrict_apply_fst (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (j : A) :
    (coordRestrict A v).1 j = v.1 j :=
  (rfl)

/-- The `p`-coordinates of `TauCeti.coordRestrict A v` are those of `v` indexed by `A`. -/
@[simp]
theorem coordRestrict_apply_snd (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (j : A) :
    (coordRestrict A v).2 j = v.2 j :=
  (rfl)

/-- The point of `ℂ^ι` whose coordinates in `A` are those of `w ∈ ℂ^A` and whose coordinates
outside `A` are the real numbers `r w j`. -/
def realExtension (r : EuclideanSpace ℝ A × EuclideanSpace ℝ A → ι → ℝ)
    (w : EuclideanSpace ℝ A × EuclideanSpace ℝ A) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (WithLp.toLp 2 (Function.extend Subtype.val w.1 (r w)),
    WithLp.toLp 2 (Function.extend Subtype.val w.2 0))

variable (r : EuclideanSpace ℝ A × EuclideanSpace ℝ A → ι → ℝ)
  (w : EuclideanSpace ℝ A × EuclideanSpace ℝ A) {j : ι}

@[simp]
theorem realExtension_fst_of_mem (hj : j ∈ A) : (realExtension r w).1 j = w.1 ⟨j, hj⟩ :=
  Function.extend_val_apply hj

@[simp]
theorem realExtension_snd_of_mem (hj : j ∈ A) : (realExtension r w).2 j = w.2 ⟨j, hj⟩ :=
  Function.extend_val_apply hj

@[simp]
theorem realExtension_fst_of_notMem (hj : j ∉ A) : (realExtension r w).1 j = r w j :=
  Function.extend_val_apply' hj

@[simp]
theorem realExtension_snd_of_notMem (hj : j ∉ A) : (realExtension r w).2 j = 0 :=
  Function.extend_val_apply' hj

/-- The coordinates in `A` of a real extension of `w` are those of `w`. -/
@[simp]
theorem coordRestrict_realExtension : coordRestrict A (realExtension r w) = w := by
  ext j <;> simp

variable {r w}

/-- A point of `ℂ^ι` is the real extension of `w` as soon as its coordinates in `A` are those of `w`
and its coordinates outside `A` are the real numbers `r w j`. -/
theorem eq_realExtension {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hA : ∀ j : A, x.1 j = w.1 j ∧ x.2 j = w.2 j) (hr : ∀ j ∉ A, x.1 j = r w j ∧ x.2 j = 0) :
    x = realExtension r w := by
  ext j <;> by_cases hj : j ∈ A
  · simpa [hj] using (hA ⟨j, hj⟩).1
  · simpa [hj] using (hr j hj).1
  · simpa [hj] using (hA ⟨j, hj⟩).2
  · simpa [hj] using (hr j hj).2

/-- The real extension by a continuous function is continuous. -/
theorem continuous_realExtension (hr : ∀ j ∉ A, Continuous (r · j)) :
    Continuous (realExtension r) := by
  refine Continuous.prodMk (PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun j ↦ ?_))
    (PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun j ↦ ?_)) <;>
    by_cases hj : j ∈ A
  · simp only [Function.extend_val_apply hj]
    fun_prop
  · simpa only [Function.extend_val_apply' hj] using hr j hj
  · simp only [Function.extend_val_apply hj]
    fun_prop
  · simpa only [Function.extend_val_apply' hj] using continuous_const

/-- The real extension by a smooth function is smooth. -/
theorem contDiffAt_realExtension [Fintype ι] [Fintype A] {n : WithTop ℕ∞}
    (hr : ∀ j ∉ A, ContDiffAt ℝ n (r · j) w) : ContDiffAt ℝ n (realExtension r) w := by
  refine ContDiffAt.prodMk (contDiffAt_piLp' 2 fun j ↦ ?_) (contDiffAt_piLp' 2 fun j ↦ ?_) <;>
    by_cases hj : j ∈ A
  · simp only [Function.extend_val_apply hj]
    fun_prop
  · simpa only [Function.extend_val_apply' hj] using hr j hj
  · simp only [Function.extend_val_apply hj]
    fun_prop
  · simpa only [Function.extend_val_apply' hj] using contDiffAt_const

end TauCeti
