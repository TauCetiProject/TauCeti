/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Geometry.Lie.Adjoint.LieMap
import TauCeti.Geometry.Lie.AlgebraHom
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Kernel

/-!
# The differential of a homomorphism into the units of an algebra

Let `R` be a finite-dimensional real normed algebra, `G` a real Lie group and `f : G → Rˣ` a
continuous homomorphism, for example a finite-dimensional real representation or the inclusion of a
linear group. The Lie algebra of `Rˣ` is `R` (`TauCeti.Lie.unitsLieAlgebraLieEquiv`), so the
differential of `f` is a homomorphism of Lie algebras `df = f.unitsLieMap I` from the Lie algebra of
`G` to `R`.

No smoothness of `f` is assumed, since continuous homomorphisms of Lie groups are smooth.

## Main definitions

* `ContinuousMonoidHom.unitsLieMap`: the differential of `f : G →ₜ* Rˣ`, with values in `R`.

## Main results

* `ContinuousMonoidHom.exp_unitsLieMap`: `exp (df X) = f (exp X)`.
* `ContinuousMonoidHom.unitsLieMap_apply_eq_of_lieExp`: `df` is the only real-linear map with this
  property.
* `ContinuousMonoidHom.mvfderiv_coe_one_apply`: `df` is the manifold differential of `G → R` at the
  identity.
* `ContinuousMonoidHom.unitsLieMap_comp`: `d(f ∘ h) = df ∘ dh` for a continuous homomorphism `h` of
  Lie groups.
* `ContinuousMonoidHom.unitsLieMap_Ad`: `df (Ad g X) = f g * df X * (f g)⁻¹`.
* `ContinuousMonoidHom.unitsLieMap_eq_apply_of_forall_eq`: `df' = φ ∘ df` if `f' = φ ∘ f` for a
  homomorphism of algebras `φ`.
* `ContinuousMonoidHom.unitsLieMap_injective_of_discreteTopology_ker`: `df` is injective if the
  kernel of `f` is discrete.
* `ContinuousMonoidHom.unitsLieMap_mem_linearLieSubalgebra`: if `f` takes values in a subgroup `K`,
  then `df` takes values in the Lie algebra of `K` in `R`.
-/

public section

noncomputable section

open TauCeti TauCeti.Lie

open scoped ContDiff Manifold

attribute [local instance] TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace ContinuousMonoidHom

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local instance finiteDimensionalCompleteSpaceUnitsLieMap : CompleteSpace R :=
  FiniteDimensional.completeSpace ℝ R

variable (I) in
/-- The differential of a continuous homomorphism `f : G → Rˣ` into the units of a
finite-dimensional real algebra, as a homomorphism from the Lie algebra of `G` to `R`. -/
def unitsLieMap (f : G →ₜ* Rˣ) : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ R :=
  (unitsLieAlgebraLieEquiv (R := R)).toLieHom.comp (lieMap f)

/-- `f.unitsLieMap I` is the Lie map of `f`, read in `R`. -/
theorem unitsLieMap_apply (f : G →ₜ* Rˣ) (X : LeftInvariantDerivation I G) :
    f.unitsLieMap I X = unitsLieAlgebraEquiv (lieMap f X) :=
  unitsLieAlgebraLieEquiv_apply _

/-- `exp (df X) = f (exp X)`, for the exponential of `R` on the left and that of `G` on the
right. -/
theorem exp_unitsLieMap [T2Space G] (f : G →ₜ* Rˣ) (X : LeftInvariantDerivation I G) :
    NormedSpace.exp (f.unitsLieMap I X) = (f (lieExp X) : R) := by
  have h := congrArg Units.val (map_lieExp (I' := 𝓘(ℝ, R)) f X)
  rw [lieExp_eq_expUnit, expUnit_coe] at h
  rw [unitsLieMap_apply]
  exact h.symm

/-- `exp (t df X) = f (exp (t X))`. -/
theorem exp_smul_unitsLieMap [T2Space G] (f : G →ₜ* Rˣ) (t : ℝ)
    (X : LeftInvariantDerivation I G) :
    NormedSpace.exp (t • f.unitsLieMap I X) = (f (lieExp (t • X)) : R) := by
  rw [← exp_unitsLieMap, map_smul]

/-- **The differential of `f : G → Rˣ` is determined by the exponential.** A real-linear map
`φ : 𝔤 → R` with `exp (φ X) = f (exp X)` for every `X` is the differential of `f`. -/
theorem unitsLieMap_apply_eq_of_lieExp [T2Space G] (f : G →ₜ* Rˣ)
    (φ : LeftInvariantDerivation I G →ₗ[ℝ] R)
    (h : ∀ X, NormedSpace.exp (φ X) = (f (lieExp X) : R)) (X : LeftInvariantDerivation I G) :
    f.unitsLieMap I X = φ X := by
  rw [unitsLieMap_apply, ← LinearEquiv.eq_symm_apply]
  refine lieMap_apply_eq_of_lieExp f (unitsLieAlgebraEquiv.symm.toLinearMap ∘ₗ φ) (fun Y ↦ ?_) X
  refine Units.ext ?_
  rw [lieExp_eq_expUnit, expUnit_coe, ← h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

/-- The exponential line `t ↦ f (exp (t X))` has initial velocity `df X` in `R`. -/
theorem hasDerivAt_coe_lieExp_smul_zero [T2Space G] (f : G →ₜ* Rˣ)
    (X : LeftInvariantDerivation I G) :
    HasDerivAt (fun t : ℝ ↦ (f (lieExp (t • X)) : R)) (f.unitsLieMap I X) 0 := by
  simp only [← exp_smul_unitsLieMap]
  simpa only [expUnitHom_apply, expUnit_coe] using
    hasDerivAt_expUnitHom_val_zero (f.unitsLieMap I X)

section Tangent

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The Lie map is the differential at the identity.** The manifold differential of `f`, read in
`R`, sends a tangent vector at the identity to `df` of its left-invariant derivation. -/
theorem mvfderiv_coe_one_apply [T2Space G] (f : G →ₜ* Rˣ) (v : GroupLieAlgebra I G) :
    mvfderiv I (fun g : G ↦ (f g : R)) 1 v =
      f.unitsLieMap I (tangentToLeftInvariantDerivation v) := by
  have hf : MDifferentiableAt I 𝓘(ℝ, R) (fun g : G ↦ (f g : R)) 1 :=
    (((Units.contMDiff_val (𝕜 := ℝ)).comp
      (contMDiff_of_continuous_monoidHom f f.continuous_toFun)).mdifferentiable
        (by simp)).mdifferentiableAt
  have hv : leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint (tangentToLeftInvariantDerivation v) = v := by
    rw [← leftInvariantDerivationEquivGroupLieAlgebra_symm_apply
      BoundarylessManifold.isInteriorPoint, LinearEquiv.apply_symm_apply]
  -- Both sides are the initial velocity in `R` of the exponential line of `v`.
  have h := f.hasDerivAt_coe_lieExp_smul_zero (tangentToLeftInvariantDerivation v)
  simp only [lieExp_smul_eq_mulInvariantExp, hv] at h
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact (hf.hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_zero v).unique h

end Tangent

/-- **Functoriality in the group.** The differential of `f ∘ h`, for a continuous homomorphism
`h : G' → G` of Lie groups, is `df ∘ dh`. -/
theorem unitsLieMap_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    (f : G →ₜ* Rˣ) (h : G' →ₜ* G) (X : LeftInvariantDerivation I' G') :
    (f.comp h).unitsLieMap I' X = f.unitsLieMap I (lieMap (I := I') (I' := I) h X) := by
  rw [unitsLieMap_apply, unitsLieMap_apply, lieMap_comp (I' := I), LieHom.comp_apply]

/-- **The differential of `f : G → Rˣ` carries `Ad g` to conjugation by `f g`.** -/
@[simp]
theorem unitsLieMap_Ad (f : G →ₜ* Rˣ) (g : G) (X : LeftInvariantDerivation I G) :
    f.unitsLieMap I (Ad (I := I) g X) =
      (f g : R) * f.unitsLieMap I X * (((f g)⁻¹ : Rˣ) : R) := by
  rw [unitsLieMap_apply, lieMap_Ad, unitsLieAlgebraEquiv_Ad, ← unitsLieMap_apply]

/-- **Naturality in the algebra.** If `f' : G → Sˣ` is `f : G → Rˣ` followed by a homomorphism of
algebras `φ : R → S`, then `df' = φ ∘ df`. -/
theorem unitsLieMap_eq_apply_of_forall_eq {S : Type*} [NormedRing S] [NormedAlgebra ℝ S]
    [FiniteDimensional ℝ S] {f : G →ₜ* Rˣ} {f' : G →ₜ* Sˣ} (φ : R →ₐ[ℝ] S)
    (h : ∀ g, (f' g : S) = φ (f g)) (X : LeftInvariantDerivation I G) :
    f'.unitsLieMap I X = φ (f.unitsLieMap I X) := by
  have := FiniteDimensional.completeSpace ℝ S
  have hf : f'.toContMDiffMonoidMorphism I 𝓘(ℝ, S) =
      φ.unitsSmoothHom.comp (f.toContMDiffMonoidMorphism I 𝓘(ℝ, R)) := by
    refine DFunLike.ext _ _ fun g ↦ Units.ext ?_
    simpa using h g
  rw [unitsLieMap_apply, unitsLieMap_apply, ← unitsLieAlgebraLieEquiv_apply,
    ← unitsLieAlgebraLieEquiv_apply, lieMap_def, lieMap_def, hf, _root_.lieMap_comp,
    LieHom.comp_apply, AlgHom.unitsLieAlgebraLieEquiv_lieMap_unitsSmoothHom]

/-- The differential of a continuous homomorphism `f : G → Rˣ` with discrete kernel is
injective. -/
theorem unitsLieMap_injective_of_discreteTopology_ker (f : G →ₜ* Rˣ) [DiscreteTopology f.ker] :
    Function.Injective (f.unitsLieMap I) :=
  unitsLieAlgebraLieEquiv.injective.comp (lieMap_injective_of_discreteTopology_ker (I := I) f)

/-- If `f : G → Rˣ` takes values in a subgroup `K`, then its differential takes values in the Lie
algebra of `K` in `R`. -/
theorem unitsLieMap_mem_linearLieSubalgebra (f : G →ₜ* Rˣ) {K : Subgroup Rˣ} (hf : ∀ g, f g ∈ K)
    (X : LeftInvariantDerivation I G) : f.unitsLieMap I X ∈ K.linearLieSubalgebra := by
  rw [Subgroup.mem_linearLieSubalgebra, unitsLieMap, LieHom.comp_apply, LieEquiv.coe_toLieHom,
    LieEquiv.symm_apply_apply, lieMap_def]
  refine range_lieMap_le_lieSubalgebraOfSubgroup (f.toContMDiffMonoidMorphism I _) ?_ ⟨X, rfl⟩
  rintro _ ⟨g, rfl⟩
  rw [ContMDiffMonoidMorphism.coe_toMonoidHom, coe_toContMDiffMonoidMorphism]
  exact hf g

end ContinuousMonoidHom
