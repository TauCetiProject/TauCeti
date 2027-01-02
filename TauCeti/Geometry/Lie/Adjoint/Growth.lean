/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Topology.Algebra.Group.Height
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Lie.Subgroup.Kernel

/-!
# Growth of the adjoint representation

Let `ρ : G → R` be a homomorphism from a finite-dimensional real Lie group to a normed algebra,
for instance a matrix representation, whose differential at the identity is injective. If `ρ` has
moderate growth with respect to a height on `G`, so has the adjoint representation. This follows
from `dρ (Ad g X) = ρ g * dρ X * ρ g⁻¹`. If the algebra is finite-dimensional and `ρ` is
continuous, the differential is injective as soon as the kernel of `ρ` is discrete.

In particular the hypothesis holds for the height `1 + ‖ρ g‖ + ‖ρ g⁻¹‖` of `ρ` itself
(`TauCeti.GroupHeight.ofMonoidHom`).

## Main results

* `MonoidHom.hasModerateGrowth_adjointContinuousLinearMap`: if `ρ` has moderate growth and its
  differential at the identity is injective, the adjoint representation has moderate growth.
* `MonoidHom.hasModerateGrowth_adjointContinuousLinearMap_of_discreteTopology_ker`: the same if `ρ`
  is continuous with discrete kernel and the algebra is finite-dimensional.
-/

public section

open Function
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Moderate growth of the adjoint representation.** Let `ρ` be a homomorphism from `G` to a
normed algebra whose differential at the identity is injective. If `ρ` has moderate growth for a
height `H`, then so has `g ↦ l (Ad g X)`, for every `X` in the Lie algebra and every linear map `l`
to a normed space. -/
theorem _root_.MonoidHom.hasModerateGrowth_adjointContinuousLinearMap [LieGroup I 1 G]
    (ρ : G →* R) (hρ : Injective (mvfderiv I ρ 1)) {H : GroupHeight G} (hH : HasModerateGrowth H ρ)
    (X : GroupLieAlgebra I G) (l : GroupLieAlgebra I G →ₗ[ℝ] F) :
    HasModerateGrowth H fun g ↦ l (Lie.adjointContinuousLinearMap (I := I) g X) := by
  -- The linear map `l` is bounded for the norm `‖dρ Y‖`; the norm of `E` is used on the way.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ Y, ‖l Y‖ ≤ C * ‖mvfderiv I ρ 1 Y‖ := by
    let d : E →L[ℝ] R := mvfderiv I ρ 1
    let l' : E →L[ℝ] F := LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) l
    obtain ⟨K, -, hK⟩ := d.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hρ)
    refine ⟨‖l'‖ * K, fun Y ↦ (l'.le_opNorm Y).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK.le_mul_norm (map_zero _) Y) (norm_nonneg _)
  have hinv : HasModerateGrowth H fun g ↦ ρ g⁻¹ :=
    hH.comp H.hasModerateGrowth_self_comp_inv H.nonneg
  refine (((hH.mul (.const (mvfderiv I ρ 1 X)) H.nonneg).mul hinv H.nonneg).const_smul
    (R := ℝ) C).of_norm_le fun g ↦ ?_
  refine (hC _).trans ?_
  rw [ρ.mvfderiv_adjointContinuousLinearMap, Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_right (Real.le_norm_self C) (norm_nonneg _)

/-- **Moderate growth of the adjoint representation, for a discrete kernel.** Let `ρ` be a
continuous homomorphism with discrete kernel from `G` to a finite-dimensional real algebra. If `ρ`
has moderate growth for a height `H`, then so has `g ↦ l (Ad g X)`, for every `X` in the Lie algebra
and every linear map `l` to a normed space. -/
theorem _root_.MonoidHom.hasModerateGrowth_adjointContinuousLinearMap_of_discreteTopology_ker
    [LieGroup I ∞ G] [FiniteDimensional ℝ R] (ρ : G →* R) (hρ : Continuous ρ)
    [DiscreteTopology ρ.ker] {H : GroupHeight G} (hH : HasModerateGrowth H ρ)
    (X : GroupLieAlgebra I G) (l : GroupLieAlgebra I G →ₗ[ℝ] F) :
    HasModerateGrowth H fun g ↦ l (Lie.adjointContinuousLinearMap (I := I) g X) :=
  ρ.hasModerateGrowth_adjointContinuousLinearMap
    (ρ.injective_mvfderiv_of_discreteTopology_ker hρ 1) hH X l

end TauCeti
