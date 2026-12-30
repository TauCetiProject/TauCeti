/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Restricting complex coordinates, and extending them by real functions

Let `A` be a set of indices. Reading the coordinates in `A` of a point of `ℂ^ι` is a continuous
linear map `ℂ^ι → ℂ^A` (`TauCeti.coordRestrict`). In the other direction, let `r : ℂ^A → ℝ^ι` be a
function. The *real extension* of `w ∈ ℂ^A` by `r` is the point of `ℂ^ι` whose coordinates in `A`
are those of `w` and whose coordinates outside `A` are the real numbers `r_j(w)`
(`TauCeti.realExtension`). Since the new coordinates have no imaginary part, they do not contribute
to the standard symplectic form `Σ_j dq_j ∧ dp_j`: for every differentiable `r`, the map
`w ↦ realExtension r w` pulls the standard form of `ℂ^ι` back to that of `ℂ^A`
(`TauCeti.stdSymplecticForm_fderiv_realExtension`). It also
intertwines the rotations of `ℂ^A` with those of the coordinates of `ℂ^ι` in `A`, when `r` is
invariant (`TauCeti.realExtension_weightRotation`). For `r = 0` it is the extension by zero.

Maps of this form are slices for the kernel torus on the level sets of Delzant's construction: the
moduli of the coordinates outside `A` are determined by those in `A`, and the kernel torus rotates
them to positive real numbers.

## Main definitions

* `TauCeti.coordRestrict`: the coordinates in `A` of a point of `ℂ^ι`.
* `TauCeti.realExtension`: the extension of `w ∈ ℂ^A` by real coordinates outside `A`.

## Main results

* `TauCeti.halfSqRadii_realExtension_of_mem`, `TauCeti.halfSqRadii_realExtension_of_notMem`: the
  half squared radii of a real extension, and `TauCeti.halfSqRadii_realExtension_sqrt_add`: real
  extensions with prescribed half squared radii.
* `TauCeti.contDiffAt_realExtension`: the real extension by a smooth function is smooth.
* `TauCeti.halfSqRadii_coordRestrict`, `TauCeti.coordRestrict_weightRotation`: the half squared
  radii of the coordinates in `A`, and their rotations.
* `TauCeti.stdSymplecticForm_coordRestrict`: the standard form of two vectors with no imaginary part
  outside `A` is that of their coordinates in `A`.
* `TauCeti.stdSymplecticForm_realExtension`, `TauCeti.stdSymplecticForm_fderiv_realExtension`:
  real extensions are symplectic.
* `TauCeti.realExtension_weightRotation`: real extensions by invariant functions are equivariant.

## References

* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1.
-/

public section

noncomputable section

open Real

namespace TauCeti

variable {ι : Type*} {A : Set ι}

section Restrict

variable [Fintype ι] [Fintype A]

variable (A) in
/-- The coordinates `z_j`, `j ∈ A`, of a point of `ℂ^ι = ℝ^ι × ℝ^ι`. -/
def coordRestrict :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℝ A × EuclideanSpace ℝ A :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (WithLp.toLp 2 fun j ↦ v.1 j, WithLp.toLp 2 fun j ↦ v.2 j)
      map_add' := fun v w ↦ by ext <;> simp
      map_smul' := fun c v ↦ by ext <;> simp }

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

/-- The half squared radii of `TauCeti.coordRestrict A x` are those of `x` indexed by `A`. -/
@[simp]
theorem halfSqRadii_coordRestrict (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (j : A) :
    halfSqRadii (coordRestrict A x) j = halfSqRadii x j := by
  simp

/-- Restricting to the coordinates in `A` intertwines the rotation of `ℂ^ι` by the angles `θ` with
the rotation of `ℂ^A` by the angles `θ_j`, `j ∈ A`. -/
theorem coordRestrict_weightRotation (θ : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    coordRestrict A (weightRotation θ x) =
      weightRotation (fun j : A ↦ θ j) (coordRestrict A x) := by
  ext j <;> simp

/-- The standard symplectic form of two vectors of `ℂ^ι` whose coordinates outside `A` are real is
that of their coordinates in `A`. -/
theorem stdSymplecticForm_coordRestrict {x y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hx : ∀ j ∉ A, x.2 j = 0) (hy : ∀ j ∉ A, y.2 j = 0) :
    stdSymplecticForm (coordRestrict A x) (coordRestrict A y) = stdSymplecticForm x y := by
  have hsplit (f : ι → ℝ) (hf : ∀ j ∉ A, f j = 0) : ∑ j : A, f j = ∑ j, f j :=
    Fintype.sum_of_injective _ Subtype.val_injective _ _ (by simpa using hf) fun _ ↦ rfl
  simp only [stdSymplecticForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    coordRestrict_apply_fst, coordRestrict_apply_snd]
  rw [hsplit (fun j ↦ y.2 j * x.1 j) fun j hj ↦ by rw [hy j hj, zero_mul],
    hsplit (fun j ↦ y.1 j * x.2 j) fun j hj ↦ by rw [hx j hj, mul_zero]]

end Restrict

open Classical in
/-- The point of `ℂ^ι` whose coordinates in `A` are those of `w ∈ ℂ^A` and whose coordinates
outside `A` are the real numbers `r w j`. -/
def realExtension (r : EuclideanSpace ℝ A × EuclideanSpace ℝ A → ι → ℝ)
    (w : EuclideanSpace ℝ A × EuclideanSpace ℝ A) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (WithLp.toLp 2 fun j ↦ if h : j ∈ A then w.1 ⟨j, h⟩ else r w j,
    WithLp.toLp 2 fun j ↦ if h : j ∈ A then w.2 ⟨j, h⟩ else 0)

variable (r : EuclideanSpace ℝ A × EuclideanSpace ℝ A → ι → ℝ)
  (w : EuclideanSpace ℝ A × EuclideanSpace ℝ A) {j : ι}

@[simp]
theorem realExtension_fst_of_mem (hj : j ∈ A) : (realExtension r w).1 j = w.1 ⟨j, hj⟩ := by
  simp only [realExtension, PiLp.toLp_apply, dite_eq_left_of_eq_true (eq_true hj)]

@[simp]
theorem realExtension_snd_of_mem (hj : j ∈ A) : (realExtension r w).2 j = w.2 ⟨j, hj⟩ := by
  simp only [realExtension, PiLp.toLp_apply, dite_eq_left_of_eq_true (eq_true hj)]

@[simp]
theorem realExtension_fst_of_notMem (hj : j ∉ A) : (realExtension r w).1 j = r w j := by
  simp only [realExtension, PiLp.toLp_apply, dite_eq_right_of_eq_false (eq_false hj)]

@[simp]
theorem realExtension_snd_of_notMem (hj : j ∉ A) : (realExtension r w).2 j = 0 := by
  simp only [realExtension, PiLp.toLp_apply, dite_eq_right_of_eq_false (eq_false hj)]

/-- The half squared radii of a real extension in `A` are those of the given point. -/
@[simp]
theorem halfSqRadii_realExtension_of_mem (hj : j ∈ A) :
    halfSqRadii (realExtension r w) j = halfSqRadii w ⟨j, hj⟩ := by
  simp [hj]

/-- Outside `A`, the half squared radius of a real extension is half the square of the prescribed
real coordinate. -/
@[simp]
theorem halfSqRadii_realExtension_of_notMem (hj : j ∉ A) :
    halfSqRadii (realExtension r w) j = r w j ^ 2 / 2 := by
  simp [hj]

variable {r w}

/-- **Real extensions with prescribed half squared radii.** Let `y` and `c` be such that
`y w j - c j` is the half squared radius of `w` for `j ∈ A`, and nonnegative for `j ∉ A`. Then the
extension of `w` by the real coordinates `√(2 (y w j - c j))` has all half squared radii
`y w j - c j`. -/
theorem halfSqRadii_realExtension_sqrt_add
    {y : EuclideanSpace ℝ A × EuclideanSpace ℝ A → ι → ℝ} {c : ι → ℝ}
    (hA : ∀ j : A, y w j = halfSqRadii w j + c j) (hc : ∀ j ∉ A, c j ≤ y w j) (j : ι) :
    halfSqRadii (realExtension (fun w j ↦ √(2 * (y w j - c j))) w) j + c j = y w j := by
  by_cases hj : j ∈ A
  · rw [halfSqRadii_realExtension_of_mem _ _ hj, hA ⟨j, hj⟩]
  · rw [halfSqRadii_realExtension_of_notMem _ _ hj, Real.sq_sqrt (by linarith [hc j hj])]
    ring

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
  · simp only [hj, dite_true]
    fun_prop
  · simpa only [hj, dite_false] using hr j hj
  · simp only [hj, dite_true]
    fun_prop
  · simpa only [hj, dite_false] using continuous_const

section Symplectic

variable [Fintype ι] [Fintype A]

/-- The coordinates in `A` of a real extension of `w` are those of `w`. -/
@[simp]
theorem coordRestrict_realExtension (r : EuclideanSpace ℝ A × EuclideanSpace ℝ A → ι → ℝ)
    (w : EuclideanSpace ℝ A × EuclideanSpace ℝ A) : coordRestrict A (realExtension r w) = w := by
  ext j <;> simp

/-- **Real extensions preserve the standard symplectic form** of `ℂ^A`; in particular the extension
by zero does. -/
theorem stdSymplecticForm_realExtension
    (r r' : EuclideanSpace ℝ A × EuclideanSpace ℝ A → ι → ℝ)
    (z w : EuclideanSpace ℝ A × EuclideanSpace ℝ A) :
    stdSymplecticForm (realExtension r z) (realExtension r' w) = stdSymplecticForm z w := by
  rw [← stdSymplecticForm_coordRestrict (fun _ ↦ realExtension_snd_of_notMem r z)
    fun _ ↦ realExtension_snd_of_notMem r' w, coordRestrict_realExtension,
    coordRestrict_realExtension]

/-- The real extension by a smooth function is smooth. -/
theorem contDiffAt_realExtension {n : WithTop ℕ∞} (hr : ∀ j ∉ A, ContDiffAt ℝ n (r · j) w) :
    ContDiffAt ℝ n (realExtension r) w := by
  refine ContDiffAt.prodMk (contDiffAt_piLp' 2 fun j ↦ ?_) (contDiffAt_piLp' 2 fun j ↦ ?_) <;>
    by_cases hj : j ∈ A
  · simp only [hj, dite_true]
    fun_prop
  · simpa only [hj, dite_false] using hr j hj
  · simp only [hj, dite_true]
    fun_prop
  · simpa only [hj, dite_false] using contDiffAt_const

/-- **Real extensions are symplectic.** The differential of `w ↦ realExtension r w` pulls the
standard symplectic form of `ℂ^ι` back to that of `ℂ^A`: the coordinates outside `A` are real, so
they contribute nothing. -/
theorem stdSymplecticForm_fderiv_realExtension (hd : DifferentiableAt ℝ (realExtension r) w)
    (a b : EuclideanSpace ℝ A × EuclideanSpace ℝ A) :
    stdSymplecticForm (fderiv ℝ (realExtension r) w a) (fderiv ℝ (realExtension r) w b) =
      stdSymplecticForm a b := by
  -- The coordinates in `A` of the derivative are the identity, and those outside `A` are real.
  have h₁ (a) : coordRestrict A (fderiv ℝ (realExtension r) w a) = a := by
    have h := (coordRestrict A).hasFDerivAt.comp w hd.hasFDerivAt
    rw [show coordRestrict A ∘ realExtension r = id from
      funext (coordRestrict_realExtension r)] at h
    exact congrArg (· a) (h.unique (hasFDerivAt_id w))
  have h₀ (a) (j : ι) (hj : j ∉ A) : (fderiv ℝ (realExtension r) w a).2 j = 0 := by
    have h := ((PiLp.proj 2 (fun _ ↦ ℝ) j).comp (.snd ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι))).hasFDerivAt.comp w hd.hasFDerivAt
    exact congrArg (· a) ((h.congr_of_eventuallyEq (.of_forall fun w ↦
      (realExtension_snd_of_notMem r w hj).symm)).unique (hasFDerivAt_const 0 w))
  rw [← stdSymplecticForm_coordRestrict (h₀ a) (h₀ b), h₁, h₁]

/-- **Real extensions by invariant functions are equivariant**: if the real coordinates outside `A`
are the same for `w` and its rotation by the angles `θ`, then rotating `w` by `θ` rotates its real
extension by `θ` in `A`, and by `0` outside `A`. -/
theorem realExtension_weightRotation {θ : A → ℝ}
    (hr : ∀ j ∉ A, r (weightRotation θ w) j = r w j) :
    realExtension r (weightRotation θ w) =
      weightRotation (Function.extend Subtype.val θ 0) (realExtension r w) := by
  ext j <;> by_cases hj : j ∈ A <;>
    simp [hj, hr, Function.extend_val_apply]

end Symplectic

end TauCeti
