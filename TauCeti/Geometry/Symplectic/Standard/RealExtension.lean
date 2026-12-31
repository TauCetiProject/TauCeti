/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.RealExtension
public import TauCeti.Geometry.Symplectic.Standard.Compatible

/-!
# The standard symplectic form of real extensions

Let `A` be a set of indices. For a function `r : ℂ^A → ℝ^ι`, the real extension of `w ∈ ℂ^A` by `r`
is the point of `ℂ^ι` whose coordinates in `A` are those of `w` and whose coordinates outside `A`
are the real numbers `r_j(w)` (`TauCeti.realExtension`). Since the new coordinates have no imaginary
part, they do not contribute to the standard symplectic form `Σ_j dq_j ∧ dp_j`: for every
differentiable `r`, the map `w ↦ realExtension r w` pulls the standard form of `ℂ^ι` back to that of
`ℂ^A`.

## Main results

* `TauCeti.stdSymplecticForm_coordRestrict`: the standard form of two vectors with no imaginary part
  outside `A` is that of their coordinates in `A`.
* `TauCeti.stdSymplecticForm_realExtension`, `TauCeti.stdSymplecticForm_fderiv_realExtension`:
  real extensions are symplectic.
-/

public section

namespace TauCeti

variable {ι : Type*} {A : Set ι} [Fintype ι] [Fintype A]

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

variable {r : EuclideanSpace ℝ A × EuclideanSpace ℝ A → ι → ℝ}
  {w : EuclideanSpace ℝ A × EuclideanSpace ℝ A}

/-- **Real extensions preserve the standard symplectic form** of `ℂ^A`; in particular the extension
by zero does. -/
theorem stdSymplecticForm_realExtension
    (r r' : EuclideanSpace ℝ A × EuclideanSpace ℝ A → ι → ℝ)
    (z w : EuclideanSpace ℝ A × EuclideanSpace ℝ A) :
    stdSymplecticForm (realExtension r z) (realExtension r' w) = stdSymplecticForm z w := by
  rw [← stdSymplecticForm_coordRestrict (fun _ ↦ realExtension_snd_of_notMem r z)
    fun _ ↦ realExtension_snd_of_notMem r' w, coordRestrict_realExtension,
    coordRestrict_realExtension]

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

end TauCeti
