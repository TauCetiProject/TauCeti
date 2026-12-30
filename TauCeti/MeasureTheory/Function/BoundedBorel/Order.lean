/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.CStarAlgebra.Matrix.Order
public import TauCeti.MeasureTheory.Function.BoundedBorel.Basic

/-!
# The C⋆-algebra order on bounded Borel symbols

The commutative unital C⋆-algebra `TauCeti.BoundedBorelFunction X` carries its spectral order
`CStarAlgebra.spectralOrder`, making it a `StarOrderedRing`. This file identifies that order
pointwise: a symbol is nonnegative exactly when every value lies in `[0, ∞)` in `ℂ`, and a
`CStarMatrix` of symbols is positive exactly when it is positive semidefinite at every point of `X`.

These characterizations feed the Stinespring route to Naimark's dilation theorem: integration
against a positive operator-valued measure defines a positive, hence completely positive, map from
`BoundedBorelFunction X` into `H →L[ℂ] H`.

## Main declarations

* `TauCeti.BoundedBorelFunction.instPartialOrder` and
  `TauCeti.BoundedBorelFunction.instStarOrderedRing`: the C⋆-algebra order on
  `BoundedBorelFunction X`.
* `TauCeti.BoundedBorelFunction.nonneg_iff` and `TauCeti.BoundedBorelFunction.le_iff`: pointwise
  characterizations of positivity and order.
* `TauCeti.BoundedBorelFunction.ofRealFunction_nonneg_iff`: positivity for real-valued symbols.
* `TauCeti.BoundedBorelFunction.indicator_one_nonneg` and
  `TauCeti.BoundedBorelFunction.indicator_one_le_one`: indicators of measurable sets are effects.
* `TauCeti.BoundedBorelFunction.cstarMatrix_nonneg_iff`: a matrix over `BoundedBorelFunction X`
  is positive iff it is pointwise positive semidefinite.
-/

public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace TauCeti.BoundedBorelFunction

variable {X : Type*} [MeasurableSpace X]

/-- The C⋆-algebra spectral order on `BoundedBorelFunction X`. -/
instance instPartialOrder : PartialOrder (BoundedBorelFunction X) :=
  CStarAlgebra.spectralOrder _

/-- `BoundedBorelFunction X` is a star-ordered ring for its spectral order. -/
instance instStarOrderedRing : StarOrderedRing (BoundedBorelFunction X) :=
  CStarAlgebra.spectralOrderedRing _

/-- A bounded Borel symbol is nonnegative iff all of its values are nonnegative in `ℂ`. -/
theorem nonneg_iff {f : BoundedBorelFunction X} : 0 ≤ f ↔ ∀ x, 0 ≤ f x := by
  refine ⟨fun hf x => ?_, fun hf => ?_⟩
  · obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf
    rw [_root_.mul_apply, star_apply]
    exact star_mul_self_nonneg (s x)
  · have hre_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |(f x).re| ≤ M :=
      ⟨‖f‖, norm_nonneg f, fun x => (Complex.abs_re_le_norm (f x)).trans (norm_coe_le_norm f x)⟩
    have hre_meas : Measurable (Complex.re ∘ ⇑f) :=
      Complex.continuous_re.measurable.comp f.measurable
    have hEq : f = ofRealFunction (Complex.re ∘ ⇑f) hre_meas hre_bound := by
      ext x
      have hx := Complex.nonneg_iff.mp (hf x)
      rw [ofRealFunction_apply]
      exact Complex.ext rfl hx.2.symm
    obtain ⟨s, hs⟩ := exists_star_mul_self_ofRealFunction hre_meas hre_bound
      (fun x => (Complex.nonneg_iff.mp (hf x)).1)
    rw [hEq, hs]
    exact star_mul_self_nonneg s

/-- Order on bounded Borel symbols is pointwise order of values in `ℂ`. -/
theorem le_iff {f g : BoundedBorelFunction X} : f ≤ g ↔ ∀ x, f x ≤ g x := by
  rw [← sub_nonneg, nonneg_iff]
  simp [sub_nonneg]

/-- A real-valued bounded Borel symbol is nonnegative iff its real values are nonnegative. -/
@[simp]
theorem ofRealFunction_nonneg_iff {g : X → ℝ} (hg : Measurable g)
    (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M) :
    0 ≤ ofRealFunction g hg hbound ↔ ∀ x, 0 ≤ g x := by
  rw [nonneg_iff]
  simp [Complex.nonneg_iff]

/-- The indicator of a measurable set is nonnegative. -/
theorem indicator_one_nonneg (s : Set X) (hs : MeasurableSet s) :
    0 ≤ indicator s hs 1 := by
  rw [nonneg_iff]
  intro x
  by_cases hx : x ∈ s <;> simp [hx]

/-- The indicator of a measurable set is bounded above by `1`. -/
theorem indicator_one_le_one (s : Set X) (hs : MeasurableSet s) :
    indicator s hs 1 ≤ 1 := by
  rw [le_iff]
  intro x
  by_cases hx : x ∈ s <;> simp [hx]

/-- A matrix of bounded Borel symbols is positive in `CStarMatrix n n (BoundedBorelFunction X)`
iff evaluating it at every point `x : X` produces a positive semidefinite complex matrix. -/
theorem cstarMatrix_nonneg_iff {n : Type*} [Fintype n]
    (M : CStarMatrix n n (BoundedBorelFunction X)) :
    0 ≤ M ↔ ∀ x : X, (Matrix.of fun i j => M i j x).PosSemidef := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  refine ⟨fun hM x => ?_, fun hM z => ?_⟩
  · have hpos : 0 ≤ M := CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr hM
    have hsa : IsSelfAdjoint M := IsSelfAdjoint.of_nonneg hpos
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      have hij : star (M j i) = M i j := by
        have := congrArg (fun N : CStarMatrix n n (BoundedBorelFunction X) => N i j) hsa.star_eq
        simpa [CStarMatrix.star_apply] using this
      simpa [Matrix.conjTranspose_apply] using congrArg (fun f : BoundedBorelFunction X => f x) hij
    · have hv := (nonneg_iff.mp (hM fun i => algebraMap ℂ (BoundedBorelFunction X) (v i))) x
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, algebraMap_apply] using hv
  · rw [nonneg_iff]
    intro x
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hM x)).2 (fun i => z i x)
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hv

end TauCeti.BoundedBorelFunction
