/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The classical gradient matrix

`TauCeti.classicalGradMatrix` records the derivative of a map on Euclidean space as a
function of a component and a coordinate. This indexing lets a bilinear form on matrices
act directly on gradients. `HasFDerivAt.classicalGradMatrix_eq` computes the matrix from
a known derivative. For a constant map it is zero. The support and topological support lie in
the topological support of the map, so the gradient preserves compact support. We give
rules for addition, negation, subtraction and scaling by constants or functions, and prove
continuity on open sets for `Cⁿ` maps with finitely many components and `1 ≤ n`, so that a
continuous function vanishing at `0` of the gradient of a compactly supported such map is
integrable.
At a point of differentiability, `DifferentiableAt.classicalGradMatrix_apply` expresses
each entry as a partial derivative of the corresponding component.
-/

public noncomputable section

open scoped ContDiff

namespace TauCeti

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] {u : EuclideanSpace 𝕜 ι → κ → 𝕜}
  {v : EuclideanSpace 𝕜 ι → κ → 𝕜} {x : EuclideanSpace 𝕜 ι}

/-- The classical gradient matrix, indexed by component and then coordinate. -/
def classicalGradMatrix (u : EuclideanSpace 𝕜 ι → κ → 𝕜) (x : EuclideanSpace 𝕜 ι) :
    κ × ι → 𝕜 := fun q ↦ fderiv 𝕜 u x (EuclideanSpace.basisFun ι 𝕜 q.2) q.1

/-- Each entry evaluates the Fréchet derivative on a coordinate vector. -/
@[simp low]
theorem classicalGradMatrix_apply (u : EuclideanSpace 𝕜 ι → κ → 𝕜) (x : EuclideanSpace 𝕜 ι)
    (q : κ × ι) :
    classicalGradMatrix u x q = fderiv 𝕜 u x (EuclideanSpace.basisFun ι 𝕜 q.2) q.1 := (rfl)

/-- If `u` has derivative `f'` at `x`, its gradient matrix has the images of the coordinate
vectors under `f'` as columns. -/
theorem _root_.HasFDerivAt.classicalGradMatrix_eq {f' : EuclideanSpace 𝕜 ι →L[𝕜] (κ → 𝕜)}
    (h : HasFDerivAt u f' x) :
    classicalGradMatrix u x = fun q ↦ f' (EuclideanSpace.basisFun ι 𝕜 q.2) q.1 := by
  ext
  rw [classicalGradMatrix_apply, h.fderiv]

/-- The classical gradient of a constant map is zero. -/
@[simp]
theorem classicalGradMatrix_const (c : κ → 𝕜) (x : EuclideanSpace 𝕜 ι) :
    classicalGradMatrix (fun _ ↦ c) x = 0 := by
  ext
  simp [fderiv_const_apply]

/-- The classical gradient of the zero map is zero. -/
@[simp]
theorem classicalGradMatrix_zero (x : EuclideanSpace 𝕜 ι) :
    classicalGradMatrix (0 : EuclideanSpace 𝕜 ι → κ → 𝕜) x = 0 := by
  rw [Pi.zero_def, classicalGradMatrix_const]

/-- The classical gradient vanishes outside the topological support of the map. -/
theorem classicalGradMatrix_eq_zero_of_notMem_tsupport (hx : x ∉ tsupport u) :
    classicalGradMatrix u x = 0 := by
  ext
  simp [fderiv_of_notMem_tsupport 𝕜 hx]

/-- The classical gradient is supported in the topological support of the map. -/
theorem support_classicalGradMatrix_subset :
    Function.support (classicalGradMatrix u) ⊆ tsupport u :=
  Function.support_subset_iff'.2 fun _ h ↦ classicalGradMatrix_eq_zero_of_notMem_tsupport h

/-- Taking the classical gradient does not enlarge the topological support. -/
theorem tsupport_classicalGradMatrix_subset :
    tsupport (classicalGradMatrix u) ⊆ tsupport u :=
  closure_minimal support_classicalGradMatrix_subset (isClosed_tsupport u)

/-- The classical gradient of a compactly supported map has compact support. -/
theorem _root_.HasCompactSupport.classicalGradMatrix (hu : HasCompactSupport u) :
    HasCompactSupport (classicalGradMatrix u) :=
  hu.mono' support_classicalGradMatrix_subset

/-- The classical gradient is additive where both maps are differentiable. -/
theorem _root_.DifferentiableAt.classicalGradMatrix_add (hu : DifferentiableAt 𝕜 u x)
    (hv : DifferentiableAt 𝕜 v x) :
    classicalGradMatrix (u + v) x = classicalGradMatrix u x + classicalGradMatrix v x := by
  ext
  simp [fderiv_add hu hv]

/-- Negation commutes with the classical gradient even at singular points. -/
@[simp]
theorem classicalGradMatrix_neg (u : EuclideanSpace 𝕜 ι → κ → 𝕜) (x : EuclideanSpace 𝕜 ι) :
    classicalGradMatrix (-u) x = -classicalGradMatrix u x := by
  ext
  simp [fderiv_neg]

/-- The classical gradient preserves differences where both maps are differentiable. -/
theorem _root_.DifferentiableAt.classicalGradMatrix_sub (hu : DifferentiableAt 𝕜 u x)
    (hv : DifferentiableAt 𝕜 v x) :
    classicalGradMatrix (u - v) x = classicalGradMatrix u x - classicalGradMatrix v x := by
  ext
  simp [fderiv_sub hu hv]

/-- Constant scaling commutes with the classical gradient, even at singular points. -/
@[simp]
theorem classicalGradMatrix_const_smul (c : 𝕜) (u : EuclideanSpace 𝕜 ι → κ → 𝕜)
    (x : EuclideanSpace 𝕜 ι) : classicalGradMatrix (c • u) x = c • classicalGradMatrix u x := by
  ext
  simp [fderiv_const_smul_field]

/-- At a point of differentiability, each gradient entry is the derivative of the
corresponding component along the coordinate vector. -/
theorem _root_.DifferentiableAt.classicalGradMatrix_apply (hu : DifferentiableAt 𝕜 u x)
    (q : κ × ι) :
    classicalGradMatrix u x q = fderiv 𝕜 (fun y ↦ u y q.1) x (EuclideanSpace.basisFun ι 𝕜 q.2) := by
  rw [TauCeti.classicalGradMatrix_apply, fderiv_apply hu, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

/-- If `g` and `u` are differentiable at `x`, the gradient of `g • u` there is `g x` times
the gradient of `u` plus a term of rank at most one. -/
theorem _root_.DifferentiableAt.classicalGradMatrix_smul {g : EuclideanSpace 𝕜 ι → 𝕜}
    (hg : DifferentiableAt 𝕜 g x) (hu : DifferentiableAt 𝕜 u x) :
    classicalGradMatrix (g • u) x = g x • classicalGradMatrix u x +
      fun q ↦ u x q.1 * fderiv 𝕜 g x (EuclideanSpace.basisFun ι 𝕜 q.2) := by
  -- Apply the product rule componentwise so the component type need not be finite.
  have hgu : DifferentiableAt 𝕜 (g • u) x := by
    refine differentiableAt_pi.mpr fun i ↦ ?_
    simp only [Pi.smul_apply', Pi.smul_apply, smul_eq_mul]
    exact hg.fun_mul (differentiableAt_pi.mp hu i)
  funext q
  rw [hgu.classicalGradMatrix_apply, Pi.add_apply, Pi.smul_apply, hu.classicalGradMatrix_apply]
  simp only [Pi.smul_apply', Pi.smul_apply, smul_eq_mul,
    fderiv_fun_mul hg (differentiableAt_pi.mp hu q.1), add_apply, smul_apply]

/-- A `Cⁿ` map of order at least one on an open set has a continuous gradient matrix there. -/
theorem _root_.ContDiffOn.continuousOn_classicalGradMatrix_of_isOpen [Fintype κ]
    {n : WithTop ℕ∞} {Ω : Set (EuclideanSpace 𝕜 ι)} (hu : ContDiffOn 𝕜 n u Ω)
    (hΩ : IsOpen Ω) (hn : 1 ≤ n) :
    ContinuousOn (classicalGradMatrix u) Ω := by
  refine continuousOn_pi.mpr fun q ↦ ?_
  simp only [classicalGradMatrix_apply]
  simpa only [Function.comp_def] using (continuous_apply q.1).comp_continuousOn
    ((hu.continuousOn_fderiv_of_isOpen hΩ hn).clm_apply
      (continuousOn_const (c := EuclideanSpace.basisFun ι 𝕜 q.2)))

/-- The classical gradient of a continuously differentiable map is continuous. -/
theorem _root_.ContDiff.continuous_classicalGradMatrix [Fintype κ] {n : WithTop ℕ∞}
    (hu : ContDiff 𝕜 n u) (hn : n ≠ 0) : Continuous (classicalGradMatrix u) :=
  continuousOn_univ.mp (hu.contDiffOn.continuousOn_classicalGradMatrix_of_isOpen isOpen_univ
    (ENat.one_le_iff_ne_zero_withTop.mpr hn))

open MeasureTheory in
/-- A continuous function, vanishing at `0`, of the classical gradient of a compactly supported
continuously differentiable map is integrable. -/
theorem _root_.ContDiff.integrable_comp_classicalGradMatrix [Fintype κ] {n : WithTop ℕ∞}
    {F : Type*} [NormedAddCommGroup F] {μ : Measure (EuclideanSpace 𝕜 ι)}
    [IsFiniteMeasureOnCompacts μ] (hu : ContDiff 𝕜 n u) (hn : n ≠ 0) (hc : HasCompactSupport u)
    {g : (κ × ι → 𝕜) → F} (hg : Continuous g) (hg0 : g 0 = 0) :
    Integrable (fun x ↦ g (classicalGradMatrix u x)) μ :=
  (hg.comp (hu.continuous_classicalGradMatrix hn)).integrable_of_hasCompactSupport
    (hc.classicalGradMatrix.comp_left hg0)

end TauCeti
