/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The smooth constant metric on a trivial bundle

The real inner product of the model fibre gives a bundled smooth Riemannian metric on any
trivial bundle over a real manifold. Its value at every base point is the given inner product.
-/

public noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace

namespace Bundle.Trivial

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (n : ℕ∞ω)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The constant real inner product on a trivial bundle, as a bundled `C^n` Riemannian metric. -/
def contMDiffRiemannianMetric : ContMDiffRiemannianMetric I n F (Trivial M F) :=
  let h := (ContinuousLinearEquiv.refl ℝ F).mem_setOfPred_symm_pos_isVonNBounded_of_inner
    (g := innerSL ℝ) (fun _ _ ↦ rfl)
  { inner := fun _ ↦ innerSL ℝ
    symm := fun _ ↦ h.1
    pos := fun _ ↦ h.2.1
    isVonNBounded := fun _ ↦ h.2.2
    contMDiff := IsContMDiffRiemannianBundle.contMDiff_innerSL }

/-- The fibre metric evaluates to the original inner product at each base point. -/
@[simp]
theorem contMDiffRiemannianMetric_inner_apply (x : M) (u v : F) :
    (contMDiffRiemannianMetric I n M F).inner x u v = ⟪u, v⟫ :=
  innerSL_apply_apply ℝ u v

end Bundle.Trivial
