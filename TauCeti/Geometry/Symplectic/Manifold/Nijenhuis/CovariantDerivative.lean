/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Covariant derivative formula for the Nijenhuis tensor

A torsion-free connection expresses each Lie bracket as a difference of covariant derivatives.
The resulting formula for the Nijenhuis tensor involves only the derivative of the almost
complex structure.
-/

public noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M)

/-- The Nijenhuis tensor in terms of the covariant derivative of the almost complex structure
for a torsion-free connection. -/
theorem nijenhuis_eq_hom_of_isTorsionFree
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ht : cov.IsTorsionFree) (x : M) (u v : TangentSpace I x) :
    J.nijenhuis x u v =
      cov.hom cov J.toEndomorphism x (J x u) v -
        cov.hom cov J.toEndomorphism x (J x v) u +
        J x (cov.hom cov J.toEndomorphism x v u) -
        J x (cov.hom cov J.toEndomorphism x u v) := by
  let X := extend E u
  let Y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hx : X x = u := extend_apply_self E u
  have hy : Y x = v := extend_apply_self E v
  have hJX := J.mdifferentiableAt_apply hX
  have hJY := J.mdifferentiableAt_apply hY
  have hcovX (w : TangentSpace I x) :
      cov (fun y ↦ J y (X y)) x w =
        cov.hom cov J.toEndomorphism x w (X x) + J x (cov X x w) :=
    cov.covariantDerivative_clm_apply cov (J.mdifferentiableAt_toEndomorphism x) hX w
  have hcovY (w : TangentSpace I x) :
      cov (fun y ↦ J y (Y y)) x w =
        cov.hom cov J.toEndomorphism x w (Y x) + J x (cov Y x w) :=
    cov.covariantDerivative_clm_apply cov (J.mdifferentiableAt_toEndomorphism x) hY w
  rw [← hx, ← hy, J.nijenhuis_apply hX hY,
    ← (CovariantDerivative.isTorsionFree_iff cov).mp ht hJX hJY,
    ← (CovariantDerivative.isTorsionFree_iff cov).mp ht hX hY,
    ← (CovariantDerivative.isTorsionFree_iff cov).mp ht hJX hY,
    ← (CovariantDerivative.isTorsionFree_iff cov).mp ht hX hJY]
  simp only [hcovX, hcovY, map_sub, map_add, apply_apply]
  abel

end TauCeti.SmoothAlmostComplexStructure
