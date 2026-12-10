/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Frame

/-!
# Components of the covariant curvature derivative

In a smooth local tangent frame, write `Rⁱⱼₖₗ` for the components of `R` and `Γⁱₐⱼ`
for the connection coefficients. The components of `∇R` are

`(∇ₐR)ⁱⱼₖₗ = eₐ(Rⁱⱼₖₗ) + Σₘ Γⁱₐₘ Rᵐⱼₖₗ
  - Σₘ Γᵐₐⱼ Rⁱₘₖₗ - Σₘ Γᵐₐₖ Rⁱⱼₘₗ - Σₘ Γᵐₐₗ Rⁱⱼₖₘ`.

The formula uses the existing pointwise curvature derivative and the coefficient maps of
bundle trivializations. It applies to noncoordinate frames as well as coordinate frames,
without a metric or a torsion condition. All identities hold on the frame domain, including
boundary points. This reads the tensor used in curvature differentiation and metric jets
in terms of scalar functions and connection coefficients.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 4
  (covariant differentiation of tensors) and Chapter 7 (curvature).
* `IsLocalFrameOn.coeff_derivCurvatureTensor` gives the formula with connection one-forms
  in arbitrary smooth local frames.
-/

public section

noncomputable section

open Bundle FiberBundle Module TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
  (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M))
  [MemTrivializationAtlas e]

local notation "X" => e.localFrame b
local notation "Γ" => christoffelSymbol I b e cov
local notation "R" => fun i j k l y ↦
  e.localFrameCoeff I b l y (cov.curvatureTensor y (X i y) (X j y) (X k y))

/-- The component formula for the covariant derivative of curvature in a smooth local frame.
There is one positive connection correction for the output and one negative correction for
each of the three input slots. The frame need not be a coordinate frame. -/
theorem localFrameCoeff_derivCurvatureTensor {x : M} (hx : x ∈ e.baseSet)
    (a i j k l : ι) :
    e.localFrameCoeff I b l x
        (cov.derivCurvatureTensor cov x (X a x) (X i x) (X j x) (X k x)) =
      mvfderiv I (R i j k l) x (X a x) +
        ∑ m, R i j k m x * Γ a m l x -
        ∑ m, Γ a i m x * R m j k l x -
        ∑ m, Γ a j m x * R i m k l x -
        ∑ m, Γ a k m x * R i j m l x := by
  let hFrame := e.isLocalFrameOn_localFrame_baseSet I ∞ b
  have hcoeff (m : ι) (y : M) : hFrame.coeff m y = e.localFrameCoeff I b m y := by
    rw [Trivialization.localFrameCoeff]
    -- The regularity index changes no data in the pointwise basis.
    rfl
  simpa only [IsLocalFrameOn.connectionForm_apply, Matrix.cons_val_zero,
    christoffelSymbol_apply, hcoeff] using
    hFrame.coeff_derivCurvatureTensor cov hFrame cov e.open_baseSet hx (X a x) i j k l

end CovariantDerivative
