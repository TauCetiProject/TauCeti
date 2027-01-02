/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Topology.Constructions.Pi

/-!
# Restricting complex coordinates, and extending them by real functions

Write `ℂ^ι` in real coordinates as `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`, and let `A` be a set
of indices. Reading the coordinates in `A` of a point of `ℂ^ι` is a continuous linear map
`ℂ^ι → ℂ^A` (`TauCeti.coordRestrict`). In the other direction, let `r : ℂ^A → ℝ^ι` be a function.
The *real extension* of `w ∈ ℂ^A` by `r` is the point of `ℂ^ι` whose coordinates in `A` are those of
`w` and whose coordinates outside `A` are the real numbers `r_j(w)` (`TauCeti.realExtension`). For
`r = 0` it is the extension by zero, which is linear (`TauCeti.coordExtend`).

## Main definitions

* `TauCeti.coordRestrict`: the coordinates in `A` of a point of `ℂ^ι`.
* `TauCeti.realExtension`: the extension of `w ∈ ℂ^A` by real coordinates outside `A`.
* `TauCeti.coordExtend`: the extension by zero, as a linear map.

## Main results

* `TauCeti.coordRestrict_realExtension`: restricting a real extension gives back the point.
* `TauCeti.eq_realExtension`: a point is a real extension as soon as its coordinates are the
  prescribed ones.
* `TauCeti.realExtension_zero_coordRestrict`: a point supported in `A` is the extension by zero of
  its coordinates in `A`.
* `TauCeti.continuous_realExtension`, `TauCeti.contDiffAt_realExtension`: the real extension by a
  continuous function is continuous, and by a smooth function it is smooth.
* `TauCeti.range_prod_coordRestrict_eq_top`: a surjective continuous linear map which does not see
  the coordinates in `A` stays surjective when it is paired with these coordinates.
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

/-- A point of `ℂ^ι` whose coordinates outside `A` vanish is the extension by zero of its
coordinates in `A`. -/
theorem realExtension_zero_coordRestrict {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hx : ∀ j ∉ A, x.1 j = 0 ∧ x.2 j = 0) : realExtension 0 (coordRestrict A x) = x :=
  (eq_realExtension (fun j ↦ ⟨(coordRestrict_apply_fst x j).symm,
    (coordRestrict_apply_snd x j).symm⟩) hx).symm

variable (A) in
/-- The extension by zero `ℂ^A → ℂ^ι`, as a linear map. -/
def coordExtend :
    (EuclideanSpace ℝ A × EuclideanSpace ℝ A) →ₗ[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι where
  toFun := realExtension 0
  map_add' z w := by ext j <;> by_cases hj : j ∈ A <;> simp [hj]
  map_smul' c z := by ext j <;> by_cases hj : j ∈ A <;> simp [hj]

/-- The linear map `TauCeti.coordExtend A` is the real extension by `0`. -/
@[simp]
theorem coordExtend_apply (z : EuclideanSpace ℝ A × EuclideanSpace ℝ A) :
    coordExtend A z = realExtension 0 z :=
  (rfl)

/-- The real extension by a continuous function is continuous. -/
theorem continuous_realExtension (hr : ∀ j ∉ A, Continuous (r · j)) :
    Continuous (realExtension r) := by
  refine Continuous.prodMk (PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun j ↦ ?_))
    (PiLp.continuous_toLp _ _ |>.comp ((continuous_extend_subtypeVal 0).comp
      ((PiLp.continuous_ofLp _ _).comp continuous_snd)))
  by_cases hj : j ∈ A
  · simp only [Function.extend_val_apply hj]
    fun_prop
  · simpa only [Function.extend_val_apply' hj] using hr j hj

/-- The real extension by a smooth function is smooth. -/
theorem contDiffAt_realExtension [Fintype ι] [Fintype A] {n : WithTop ℕ∞}
    (hr : ∀ j ∉ A, ContDiffAt ℝ n (r · j) w) : ContDiffAt ℝ n (realExtension r) w := by
  refine ContDiffAt.prodMk (contDiffAt_piLp' 2 fun j ↦ ?_)
    ((LinearIsometry.piLpExtendByZero 2 ℝ ℝ
      (Function.Embedding.subtype (· ∈ A))).contDiff.comp contDiff_snd).contDiffAt
  by_cases hj : j ∈ A
  · simp only [Function.extend_val_apply hj]
    fun_prop
  · simpa only [Function.extend_val_apply' hj] using hr j hj

/-- If a surjective continuous linear map `T` on `ℂ^ι` vanishes on the vectors supported in `A`,
then `v ↦ (T v, (z_j)_{j ∈ A})` is surjective. -/
theorem range_prod_coordRestrict_eq_top {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {T : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] W}
    (hT : Function.Surjective T)
    (hvan : ∀ v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (∀ j ∉ A, v.1 j = 0 ∧ v.2 j = 0) → T v = 0) :
    (T.prod (coordRestrict A)).range = ⊤ := by
  have hker : T.ker ⊔ (coordRestrict A).ker = ⊤ := by
    refine eq_top_iff.2 fun v _ ↦ Submodule.mem_sup.2 ⟨realExtension 0 (coordRestrict A v),
      hvan _ fun j hj ↦ ⟨realExtension_fst_of_notMem 0 _ hj, realExtension_snd_of_notMem 0 _ hj⟩,
      v - realExtension 0 (coordRestrict A v), ?_, add_sub_cancel _ _⟩
    simp
  rw [ContinuousLinearMap.range_prod_eq hker, LinearMap.range_eq_top.2 hT,
    LinearMap.range_eq_top.2 fun z ↦ ⟨realExtension 0 z, coordRestrict_realExtension 0 z⟩,
    Submodule.prod_top]

end TauCeti
