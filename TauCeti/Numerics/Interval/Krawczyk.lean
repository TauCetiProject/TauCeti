/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Numerics.Interval.VerifiedLinearSystem

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Numerics.Interval.InteriorInclusion
import TauCeti.Numerics.Interval.MeanValue.Matrix

/-!
# Krawczyk's test

Krawczyk's test certifies that a system of equations has exactly one solution in a box around an
approximate solution, and encloses that solution. Let `ι` be a finite index type, let
`f : (ι → ℝ) → ι → ℝ`, let `x` be a point, `R` a real matrix and `X` a box with `0 ∈ X`, let
`y ↦ f (x + y)` have the derivative `A y` within `X` at every point `y ∈ X`, and let every entry
`A y (Pi.single j 1) i` at every `y ∈ X` lie in the interval `J i j`. The Krawczyk values are the
vectors `-R f(x) + (I - R M) y` for the real matrices `M` of `J` and the points `y ∈ X`. If all of
them lie in the interior of `X`, then
* `R` and every real matrix of `J` are nonsingular;
* there is exactly one `y ∈ X` with `f (x + y) = 0`;
* this `y` is one of the Krawczyk values.

This is `TauCeti.krawczyk_of_hasFDerivWithinAt`; continuity of the derivative is not needed.
`TauCeti.krawczyk` states it with Lean's derivative `fderiv ℝ f (x + y)` as `A y`. There
differentiability of `f` is not a separate hypothesis: every matrix of `J` is nonsingular
(`TauCeti.det_ne_zero_of_forall_mem_matrixBox_mapsTo_interior`, in
`TauCeti.Numerics.Interval.InteriorInclusion`), and a nonsingular interval Jacobian implies it
(`TauCeti.differentiableAt_of_forall_mem_matrixBox_det_ne_zero`, in
`TauCeti.Numerics.Interval.MeanValue.Matrix`).

In applications `R` is an approximate inverse of a Jacobian of `f` near `x`. The Krawczyk values lie
in `box (TauCeti.linearResidual J b R 0 X)` when `-f x ∈ box b`
(`TauCeti.mulVec_add_mulVec_mem_box_linearResidual`). So if this interval box lies in the interior
of `X`, all the conclusions hold, with `y ∈ box (TauCeti.linearResidual J b R 0 X)`. This interval
form is stated in `TauCeti.krawczyk_of_hasFDerivWithinAt_of_linearResidual` and
`TauCeti.krawczyk_of_linearResidual`.

If some interval of `X` is a single point, the interior of `X` is empty and the hypothesis on the
Krawczyk values fails, because there is at least one Krawczyk value. For an empty index type, the
space `ι → ℝ` has exactly one point and the only square matrix is the empty matrix, whose
determinant is one, so the hypotheses and the conclusions all hold.

## Main results

* `TauCeti.krawczyk_of_hasFDerivWithinAt`: Krawczyk's test for a map `y ↦ f (x + y)` that has a
  derivative within `box X` at every point of `box X`, with the entries of these derivatives in an
  interval matrix.
* `TauCeti.krawczyk`: Krawczyk's test for the entries of `fderiv ℝ f (x + y)`, without assuming
  differentiability.
* `TauCeti.krawczyk_of_hasFDerivWithinAt_of_linearResidual`: interval form of
  `TauCeti.krawczyk_of_hasFDerivWithinAt`, using `TauCeti.linearResidual J b R 0 X` for
  `-f x ∈ box b`.
* `TauCeti.krawczyk_of_linearResidual`: interval form of `TauCeti.krawczyk`, using
  `TauCeti.linearResidual J b R 0 X` for `-f x ∈ box b`.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, Theorem 13.3, p. 375.
* M. T. Nakao, M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations* (2019), (12.14), p. 433, and Theorem 12.6, p. 434.
* lean-NASC, commit `e3d2bb7`, `NASC/VerifiedComputation/Enclosures.lean`,
  `NASC.existsUnique_zero_of_krawczyk_subset_interior`, Apache-2.0. It has the conclusions of
  `TauCeti.krawczyk`, for a map that is continuously differentiable at every point of `x + X`. The
  proof here follows its plan: nonsingularity of `R` and of the matrices of `J`, existence by
  Brouwer's theorem for `y ↦ y - R f(x + y)`, whose values on `X` are Krawczyk values, uniqueness
  from a matrix of `J` that relates the values of `f` at two zeros, and the enclosure of a zero as
  its own image under this map. There the matrices of `J` are averaged Jacobians, and
  nonsingularity comes from a diagonal similarity; here they come from the interval mean value
  theorem, which needs no continuity of the derivative, and nonsingularity from the spectral radius
  of `I - R M`.
* math-convex-analysis, commit `9b561c9`, `ConvexAnalysis/IntervalNewton.lean`,
  `ConvexAnalysis.isUnit_of_krawczyk_subset_interior`,
  `ConvexAnalysis.isUnit_of_mem_of_krawczyk_subset_interior`,
  `ConvexAnalysis.existsUnique_eq_zero_of_krawczyk_subset_interior` and
  `ConvexAnalysis.mem_krawczyk_of_eq_zero`, Apache-2.0. Together they give the conclusions of
  `TauCeti.krawczyk` on a box that contains the base point, for a continuous map and any set of
  matrices that encloses its slopes. Existence, uniqueness and enclosure are proved there by the
  same plan, with `ConvexAnalysis.sub_mulVec_mem_krawczyk` for the values of the map in Brouwer's
  theorem; nonsingularity is proved by a scaling argument. The theorems here assume instead that the
  entries of derivatives lie in an interval matrix, from which the interval mean value theorem gives
  the slopes.
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Krawczyk's test for derivatives within the box.** Let `ι` be finite, let `0 ∈ box X`, and let
`y ↦ f (x + y)` have the derivative `A y` within `box X` at every `y ∈ box X`, with
`A y (Pi.single j 1) i ∈ J i j` for every such `y` and all `i`, `j`. Suppose that
`-(R *ᵥ f x) + (1 - R * M) *ᵥ y` lies in the interior of `box X` for all `M ∈ matrixBox J` and
`y ∈ box X`. Then `R` and every matrix of `matrixBox J` are nonsingular, there is exactly one
`y ∈ box X` with `f (x + y) = 0`, and this `y` is one of the values
`-(R *ᵥ f x) + (1 - R * M) *ᵥ y'` with `M ∈ matrixBox J` and `y' ∈ box X`. -/
theorem krawczyk_of_hasFDerivWithinAt (f : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (R : Matrix ι ι ℝ)
    (X : ι → NonemptyInterval ℝ) (J : ι → ι → NonemptyInterval ℝ)
    {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} (h0 : (0 : ι → ℝ) ∈ box X)
    (hf : ∀ y ∈ box X, HasFDerivWithinAt (fun y ↦ f (x + y)) (A y) (box X) y)
    (hJ : ∀ y ∈ box X, ∀ i j, A y (Pi.single j 1) i ∈ J i j)
    (hK : ∀ M ∈ matrixBox J, ∀ y ∈ box X,
      -(R *ᵥ f x) + (1 - R * M) *ᵥ y ∈ interior (box X)) :
    R.det ≠ 0 ∧ (∀ M ∈ matrixBox J, M.det ≠ 0) ∧ (∃! y, y ∈ box X ∧ f (x + y) = 0) ∧
      ∀ y ∈ box X, f (x + y) = 0 →
        ∃ M ∈ matrixBox J, ∃ y' ∈ box X, y = -(R *ᵥ f x) + (1 - R * M) *ᵥ y' := by
  obtain ⟨hR, hJdet⟩ := det_ne_zero_of_forall_mem_matrixBox_mapsTo_interior hK
  -- By the mean value theorem between `y` and `0`, `y - R f(x + y)` is a Krawczyk value.
  have hval (y : ι → ℝ) (hy : y ∈ box X) : ∃ M ∈ matrixBox J,
      y - R *ᵥ f (x + y) = -(R *ᵥ f x) + (1 - R * M) *ᵥ y := by
    obtain ⟨M, hM, h⟩ := exists_mem_matrixBox_eq_add_mulVec _ X hf J hJ hy h0
    refine ⟨M, hM, ?_⟩
    rw [h, add_zero, sub_zero, mulVec_add, sub_mulVec, one_mulVec, mulVec_mulVec]
    abel
  have hcont : ContinuousOn (fun y ↦ y - R *ᵥ f (x + y)) (box X) :=
    continuousOn_id.sub ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn
      fun y hy ↦ (hf y hy).continuousWithinAt)
  -- So `y ↦ y - R f(x + y)` maps the box into itself, and Brouwer's theorem gives a fixed point.
  obtain ⟨y, hy, hfix⟩ := brouwerFixedPoint_compactConvex_continuousOn (isCompact_box X)
    (convex_box X) ⟨0, h0⟩ hcont fun y hy ↦ by
      obtain ⟨M, hM, h⟩ := hval y hy
      exact Set.mem_of_eq_of_mem h (interior_subset (hK M hM y hy))
  have hy0 : f (x + y) = 0 := eq_zero_of_mulVec_eq_zero hR (sub_eq_self.mp hfix.eq)
  refine ⟨hR, hJdet, ⟨y, ⟨hy, hy0⟩, fun z ⟨hz, hz0⟩ ↦ ?_⟩, fun z hz hz0 ↦ ?_⟩
  · exact (convex_box X).injOn_of_forall_mem_matrixBox_det_ne_zero hf hJ hJdet hz hy
      (hz0.trans hy0.symm)
  · obtain ⟨M, hM, h⟩ := hval z hz
    exact ⟨M, hM, z, hz, by rw [← h, hz0, mulVec_zero, sub_zero]⟩

private theorem hasFDerivWithinAt_comp_add_left_of_forall_mem_matrixBox_det_ne_zero
    {f : (ι → ℝ) → ι → ℝ} {J : ι → ι → NonemptyInterval ℝ} {s : Set (ι → ℝ)} {x y : ι → ℝ}
    (hJ : ∀ i j, fderiv ℝ f (x + y) (Pi.single j 1) i ∈ J i j)
    (hJdet : ∀ M ∈ matrixBox J, M.det ≠ 0) :
    HasFDerivWithinAt (fun y ↦ f (x + y)) (fderiv ℝ f (x + y)) s y :=
  ((hasFDerivAt_comp_add_left x).mpr
    (differentiableAt_of_forall_mem_matrixBox_det_ne_zero hJ hJdet).hasFDerivAt).hasFDerivWithinAt

/-- **Krawczyk's test.** Let `ι` be finite, let `0 ∈ box X`, and let every Jacobian entry
`fderiv ℝ f (x + y) (Pi.single j 1) i` of `f : (ι → ℝ) → ι → ℝ` with `y ∈ box X` lie in `J i j`.
Suppose that `-(R *ᵥ f x) + (1 - R * M) *ᵥ y` lies in the interior of `box X` for all
`M ∈ matrixBox J` and `y ∈ box X`. Then `R` and every matrix of `matrixBox J` are nonsingular, there
is exactly one `y ∈ box X` with `f (x + y) = 0`, and this `y` is one of the values
`-(R *ᵥ f x) + (1 - R * M) *ᵥ y'` with `M ∈ matrixBox J` and `y' ∈ box X`. The hypotheses imply that
`f` is differentiable at `x + y` for every `y ∈ box X`
(`TauCeti.differentiableAt_of_forall_mem_matrixBox_det_ne_zero`). -/
theorem krawczyk (f : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (R : Matrix ι ι ℝ)
    (X : ι → NonemptyInterval ℝ) (J : ι → ι → NonemptyInterval ℝ) (h0 : (0 : ι → ℝ) ∈ box X)
    (hJ : ∀ y ∈ box X, ∀ i j, fderiv ℝ f (x + y) (Pi.single j 1) i ∈ J i j)
    (hK : ∀ M ∈ matrixBox J, ∀ y ∈ box X,
      -(R *ᵥ f x) + (1 - R * M) *ᵥ y ∈ interior (box X)) :
    R.det ≠ 0 ∧ (∀ M ∈ matrixBox J, M.det ≠ 0) ∧ (∃! y, y ∈ box X ∧ f (x + y) = 0) ∧
      ∀ y ∈ box X, f (x + y) = 0 →
        ∃ M ∈ matrixBox J, ∃ y' ∈ box X, y = -(R *ᵥ f x) + (1 - R * M) *ᵥ y' :=
  krawczyk_of_hasFDerivWithinAt f x R X J h0
    (fun y hy ↦ hasFDerivWithinAt_comp_add_left_of_forall_mem_matrixBox_det_ne_zero (hJ y hy)
      (det_ne_zero_of_forall_mem_matrixBox_mapsTo_interior hK).2) hJ hK

/-- **Interval form of Krawczyk's test for derivatives within the box.** Let `ι` be finite, let
`0 ∈ box X`, let `-f x ∈ box b`, and let `y ↦ f (x + y)` have the derivative `A y` within `box X`
at every `y ∈ box X`, with `A y (Pi.single j 1) i ∈ J i j` for every such `y` and all `i`, `j`. If
`box (linearResidual J b R 0 X)` lies in the interior of `box X`, then `R` and every matrix of
`matrixBox J` are nonsingular, there is exactly one `y ∈ box X` with `f (x + y) = 0`, and this `y`
lies in `box (linearResidual J b R 0 X)`. -/
theorem krawczyk_of_hasFDerivWithinAt_of_linearResidual (f : (ι → ℝ) → ι → ℝ) (x : ι → ℝ)
    (R : Matrix ι ι ℝ) (X b : ι → NonemptyInterval ℝ) (J : ι → ι → NonemptyInterval ℝ)
    {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} (h0 : (0 : ι → ℝ) ∈ box X) (hb : -f x ∈ box b)
    (hf : ∀ y ∈ box X, HasFDerivWithinAt (fun y ↦ f (x + y)) (A y) (box X) y)
    (hJ : ∀ y ∈ box X, ∀ i j, A y (Pi.single j 1) i ∈ J i j)
    (hK : box (linearResidual J b R 0 X) ⊆ interior (box X)) :
    R.det ≠ 0 ∧ (∀ M ∈ matrixBox J, M.det ≠ 0) ∧ (∃! y, y ∈ box X ∧ f (x + y) = 0) ∧
      ∀ y ∈ box X, f (x + y) = 0 → y ∈ box (linearResidual J b R 0 X) := by
  have hmem (M : Matrix ι ι ℝ) (hM : M ∈ matrixBox J) (y : ι → ℝ) (hy : y ∈ box X) :
      -(R *ᵥ f x) + (1 - R * M) *ᵥ y ∈ box (linearResidual J b R 0 X) := by
    simpa only [mulVec_zero, sub_zero, mulVec_neg] using
      mulVec_add_mulVec_mem_box_linearResidual (R := R) (x := 0) hM hb hy
  obtain ⟨hR, hJdet, huniq, henc⟩ :=
    krawczyk_of_hasFDerivWithinAt f x R X J h0 hf hJ fun M hM y hy ↦ hK (hmem M hM y hy)
  refine ⟨hR, hJdet, huniq, fun y hy hy0 ↦ ?_⟩
  obtain ⟨M, hM, y', hy', rfl⟩ := henc y hy hy0
  exact hmem M hM y' hy'

/-- **Interval form of Krawczyk's test.** Let `ι` be finite, let `0 ∈ box X`, let `-f x ∈ box b`,
and let every Jacobian entry `fderiv ℝ f (x + y) (Pi.single j 1) i` of `f : (ι → ℝ) → ι → ℝ` with
`y ∈ box X` lie in `J i j`. If `box (linearResidual J b R 0 X)` lies in the interior of `box X`,
then `R` and every matrix of `matrixBox J` are nonsingular, there is exactly one `y ∈ box X` with
`f (x + y) = 0`, and this `y` lies in `box (linearResidual J b R 0 X)`. Differentiability of `f` at
every `x + y` with `y ∈ box X` follows from the hypotheses. -/
theorem krawczyk_of_linearResidual (f : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (R : Matrix ι ι ℝ)
    (X b : ι → NonemptyInterval ℝ) (J : ι → ι → NonemptyInterval ℝ) (h0 : (0 : ι → ℝ) ∈ box X)
    (hb : -f x ∈ box b) (hJ : ∀ y ∈ box X, ∀ i j, fderiv ℝ f (x + y) (Pi.single j 1) i ∈ J i j)
    (hK : box (linearResidual J b R 0 X) ⊆ interior (box X)) :
    R.det ≠ 0 ∧ (∀ M ∈ matrixBox J, M.det ≠ 0) ∧ (∃! y, y ∈ box X ∧ f (x + y) = 0) ∧
      ∀ y ∈ box X, f (x + y) = 0 → y ∈ box (linearResidual J b R 0 X) :=
  krawczyk_of_hasFDerivWithinAt_of_linearResidual f x R X b J h0 hb
    (fun y hy ↦ hasFDerivWithinAt_comp_add_left_of_forall_mem_matrixBox_det_ne_zero (hJ y hy)
      fun M hM ↦ ((verified_linearSystem_of_fintype J b R 0 X hK).2 M hM).1) hJ hK

end TauCeti
