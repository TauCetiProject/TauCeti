/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import TauCeti.Algebra.Lie.CartanInvolution.Decomposition
public import TauCeti.Geometry.Lie.Adjoint.Units.LieMap

/-!
# Homomorphisms into a star algebra carrying an automorphism to the star-inverse

Let `R` be a finite-dimensional real normed algebra with a continuous star operation, for example
the real `m × m` matrices with the transpose, and let `f : G → Rˣ` be a continuous homomorphism from
a real Lie group. Let `θ` be an automorphism of `G` which `f` carries to `u ↦ (star u)⁻¹`, that is
`f (θ g) = (star (f g))⁻¹`. Then the differential `df` (`ContinuousMonoidHom.unitsLieMap`) carries
`dθ` to `x ↦ -star x` (`ContinuousMonoidHom.unitsLieMap_lieEquiv`). So if `df` is injective, which
holds exactly when the kernel of `f` is discrete, the `-1`-eigenspace of `dθ` consists of the `X`
with `df X` self-adjoint, and its fixed subalgebra of the `X` with `star (df X) = -df X`.

Cartan involutions of linear groups and of their finite covers have this form.
-/

public section

open TauCeti TauCeti.Lie

open scoped ContDiff Manifold

attribute [local instance] TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace ContinuousMonoidHom

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] [StarRing R]
  [ContinuousStar R] [StarModule ℝ R]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {f : G →ₜ* Rˣ} {θ : G ≃ₜ* G} (hθ : ∀ g, f (θ g) = (star (f g))⁻¹)

local instance finiteDimensionalCompleteSpaceStarInverse : CompleteSpace R :=
  FiniteDimensional.completeSpace ℝ R

include hθ

/-- If `f (θ g) = (star (f g))⁻¹` for all `g`, then `df (dθ X) = -star (df X)`. -/
theorem unitsLieMap_lieEquiv (X : LeftInvariantDerivation I G) :
    f.unitsLieMap I (θ.lieEquiv I I X) = -star (f.unitsLieMap I X) := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  refine eq_of_forall_exp_smul_eq fun t ↦ ?_
  have h : t • -star (f.unitsLieMap I X) = -star (t • f.unitsLieMap I X) := by
    rw [star_smul, star_trivial t, smul_neg]
  rw [h, exp_smul_unitsLieMap, ← map_smul, ← ContinuousMulEquiv.map_lieExp, hθ]
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [Units.coe_star, ← exp_smul_unitsLieMap, NormedSpace.star_exp,
    ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

/-- If `f (θ g) = (star (f g))⁻¹` and `df` is injective, then `X` is in the `-1`-eigenspace of `dθ`
exactly when `df X` is self-adjoint. -/
theorem mem_cartanP_lieEquiv_iff (hf : Function.Injective (f.unitsLieMap I))
    {X : LeftInvariantDerivation I G} :
    X ∈ (θ.lieEquiv I I).cartanP ↔ IsSelfAdjoint (f.unitsLieMap I X) := by
  rw [LieEquiv.mem_cartanP, ← hf.eq_iff, unitsLieMap_lieEquiv hθ, map_neg, neg_inj,
    isSelfAdjoint_iff]

/-- If `f (θ g) = (star (f g))⁻¹` and `df` is injective, then `X` is fixed by `dθ` exactly when
`df X` is skew-adjoint. -/
theorem mem_fixedSubalgebra_lieEquiv_iff (hf : Function.Injective (f.unitsLieMap I))
    {X : LeftInvariantDerivation I G} :
    X ∈ (θ.lieEquiv I I).toLieHom.fixedSubalgebra ↔
      star (f.unitsLieMap I X) = -f.unitsLieMap I X := by
  rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom, ← hf.eq_iff, unitsLieMap_lieEquiv hθ,
    neg_eq_iff_eq_neg]

end ContinuousMonoidHom
