/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.LinearAlgebra.Complex.LinearPart

/-!
# The antilinear part of a covariant derivative

Let `V` be a real vector bundle with a field `J` of complex structures and a covariant
derivative `∇`, over a manifold `M` with an almost complex structure `j`. The `j`-antilinear part
of the covariant derivative of a section `α` is

`∂bar_∇ α = (∇α + J ∇α ∘ j) / 2`

(`CovariantDerivative.covariantDBar`), pointwise the complex-antilinear part
`TauCeti.complexAntilinearPart` of `∇α` (`CovariantDerivative.toLinearMap_covariantDBar`).
Where `J² = -1` it is antilinear, `∂bar_∇ α (j v) = -J ∂bar_∇ α (v)`
(`CovariantDerivative.covariantDBar_apply_apply`). No integrability of `j`, no compatibility of
`∇` with `J` and no metric are assumed.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)] [FiberBundle F V]
  (cov : CovariantDerivative I F V) (J : Π x : M, V x →L[ℝ] V x)
  (j : TauCeti.SmoothAlmostComplexStructure I M)

/-- The `j`-antilinear part `∂bar_∇ α = (∇α + J ∇α ∘ j) / 2` of the covariant derivative of a
section `α` of a bundle with a field `J` of complex structures, over a manifold with an almost
complex structure `j`. -/
def covariantDBar (α : Π x : M, V x) (x : M) : TangentSpace I x →L[ℝ] V x :=
  (2⁻¹ : ℝ) • (cov α x + (J x).comp ((cov α x).comp (j.toEndomorphism x)))

/-- `∂bar_∇ α` evaluated on a vector. -/
@[simp]
theorem covariantDBar_apply (α : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    cov.covariantDBar J j α x v = (2⁻¹ : ℝ) • (cov α x v + J x (cov α x (j x v))) := by
  simp [covariantDBar]

/-- Pointwise, `∂bar_∇ α` is the complex-antilinear part `TauCeti.complexAntilinearPart` of
`∇α` for `j` and `J`. -/
theorem toLinearMap_covariantDBar (α : Π x : M, V x) (x : M) :
    (cov.covariantDBar J j α x).toLinearMap = TauCeti.complexAntilinearPart
      (j.toEndomorphism x).toLinearMap (J x).toLinearMap (cov α x).toLinearMap := by
  ext v
  simp [covariantDBar_apply, TauCeti.complexAntilinearPart_apply]

/-- `∂bar_∇ α` is antilinear: `∂bar_∇ α (j v) = -J ∂bar_∇ α (v)`. -/
theorem covariantDBar_apply_apply (α : Π x : M, V x) {x : M} (hJ : ∀ a, J x (J x a) = -a)
    (v : TangentSpace I x) :
    cov.covariantDBar J j α x (j x v) = -J x (cov.covariantDBar J j α x v) := by
  have h := TauCeti.isComplexAntilinear_complexAntilinearPart
    (j.almostComplexStructureAt x).square_neg (J' := (J x).toLinearMap) (LinearMap.ext hJ)
    (cov α x).toLinearMap
  rw [j.almostComplexStructureAt_toLinearMap, ← toLinearMap_covariantDBar] at h
  exact h.apply v

end CovariantDerivative
