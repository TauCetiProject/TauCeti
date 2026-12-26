/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Geometry.Lie.Adjoint.Units.LieMap
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The trace form of a real matrix representation of a Lie group

Let `f : G → GL m ℝ` be a continuous homomorphism from a real Lie group, with differential
`df : 𝔤 → Matrix m m ℝ` (`ContinuousMonoidHom.unitsLieMap`). Its trace form is the bilinear form
`(X, Y) ↦ tr (df X * df Y)` on the Lie algebra of `G`. It is symmetric and invariant under the
adjoint action of `G`.

## Main definitions

* `ContinuousMonoidHom.traceForm`: the trace form of `f : G →ₜ* GL m ℝ`.

## Main results

* `ContinuousMonoidHom.isSymm_traceForm`: the trace form is symmetric.
* `ContinuousMonoidHom.traceForm_Ad`: the trace form is invariant under `Ad g`.
-/

public section

noncomputable section

open Matrix TauCeti TauCeti.Lie

open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace ContinuousMonoidHom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {m : Type*} [Fintype m] [DecidableEq m]

variable (I) in
/-- The trace form `(X, Y) ↦ tr (df X * df Y)` of a continuous homomorphism `f : G → GL m ℝ`, a
bilinear form on the Lie algebra of `G`. -/
def traceForm (f : G →ₜ* GL m ℝ) : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G) :=
  (traceBilinForm ℝ m).compl₁₂ (f.unitsLieMap I).toLinearMap (f.unitsLieMap I).toLinearMap

/-- The trace form of `f` is `(X, Y) ↦ tr (df X * df Y)`. -/
@[simp]
theorem traceForm_apply (f : G →ₜ* GL m ℝ) (X Y : LeftInvariantDerivation I G) :
    f.traceForm I X Y = (f.unitsLieMap I X * f.unitsLieMap I Y).trace :=
  traceBilinForm_apply _ _

/-- The trace form is symmetric. -/
theorem isSymm_traceForm (f : G →ₜ* GL m ℝ) : (f.traceForm I).IsSymm :=
  (traceBilinForm_isSymm ℝ m).compl₁₂ _

-- High priority, so that `simp` tries this before unfolding the form with `traceForm_apply`.
/-- The trace form is invariant under the adjoint action of `G`. -/
@[simp high]
theorem traceForm_Ad (f : G →ₜ* GL m ℝ) (g : G) (X Y : LeftInvariantDerivation I G) :
    f.traceForm I (Ad (I := I) g X) (Ad (I := I) g Y) = f.traceForm I X Y := by
  rw [traceForm_apply, traceForm_apply, unitsLieMap_Ad, unitsLieMap_Ad,
    ← trace_units_conj (f g) (f.unitsLieMap I X * f.unitsLieMap I Y)]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

end ContinuousMonoidHom
