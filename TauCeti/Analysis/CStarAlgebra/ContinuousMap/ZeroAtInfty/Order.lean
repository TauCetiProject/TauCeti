/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star

/-!
# The order of `C₀(X, A)`

For a topological space `X` and a C⋆-algebra `A`, the order of the C⋆-algebra `C₀(X, A)` is the
pointwise one: `0 ≤ f` iff `0 ≤ f x` for every `x` (`ZeroAtInftyContinuousMap.nonneg_iff`), and
`f ≤ g` iff `f x ≤ g x` for every `x` (`ZeroAtInftyContinuousMap.le_iff`). There is no instance
of this order on `C₀(X, A)`; the statements hold for every partial order that makes `C₀(X, A)` a
`StarOrderedRing`, for instance `CStarAlgebra.spectralOrder`.

The absolute value of a function and the positive and negative parts of a self-adjoint function are
computed pointwise as well (`ZeroAtInftyContinuousMap.abs_apply`,
`ZeroAtInftyContinuousMap.posPart_apply`, `ZeroAtInftyContinuousMap.negPart_apply`).
-/

public section

open scoped CStarAlgebra ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable {X A : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra A] {f g : C₀(X, A)}

/-- The positive part of a self-adjoint function in `C₀(X, A)` is computed pointwise. -/
theorem posPart_apply (hf : IsSelfAdjoint f) (x : X) : f⁺ x = (f x)⁺ := by
  rw [CFC.posPart_def, CFC.posPart_def]
  simpa using (evalNonUnitalStarAlgHom ℂ A x).map_cfcₙ (·⁺ : ℝ → ℝ) f (by fun_prop) (by simp)
    (map_continuous _) hf (hf.map _)

/-- The negative part of a self-adjoint function in `C₀(X, A)` is computed pointwise. -/
theorem negPart_apply (hf : IsSelfAdjoint f) (x : X) : f⁻ x = (f x)⁻ := by
  rw [CFC.negPart_def, CFC.negPart_def]
  simpa using (evalNonUnitalStarAlgHom ℂ A x).map_cfcₙ (·⁻ : ℝ → ℝ) f (by fun_prop) (by simp)
    (map_continuous _) hf (hf.map _)

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder C₀(X, A)] [StarOrderedRing C₀(X, A)]

/-- A function in `C₀(X, A)` is positive iff all its values are. -/
theorem nonneg_iff : 0 ≤ f ↔ ∀ x, 0 ≤ f x := by
  refine ⟨fun h x ↦ by simpa using map_nonneg (evalNonUnitalStarAlgHom ℂ A x) h, fun h ↦ ?_⟩
  have hf : IsSelfAdjoint f := ext fun x ↦ (h x).isSelfAdjoint
  refine (CFC.negPart_eq_zero_iff f hf).1 (ext fun x ↦ ?_)
  rw [negPart_apply hf, (CFC.negPart_eq_zero_iff (f x) (h x).isSelfAdjoint).2 (h x), zero_apply]

/-- The order of `C₀(X, A)` is the pointwise one. -/
theorem le_iff : f ≤ g ↔ ∀ x, f x ≤ g x := by
  rw [← sub_nonneg, nonneg_iff]
  simp [sub_nonneg]

/-- The absolute value of a function in `C₀(X, A)` is computed pointwise. -/
theorem abs_apply (f : C₀(X, A)) (x : X) : CFC.abs f x = CFC.abs (f x) := by
  simpa [CFC.abs] using
    CFC.map_sqrt (evalNonUnitalStarAlgHom ℂ A x) (star_mul_self_nonneg f)

end ZeroAtInftyContinuousMap
