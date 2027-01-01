/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Lie maps of homomorphisms with discrete kernel

If a continuous homomorphism `f : G → G'` of finite-dimensional real Lie groups has discrete kernel,
then its Lie map `df` is injective. For `df X = 0` the one-parameter subgroup `t ↦ exp(t X)` lies in
`ker f`, so `X` lies in the Lie algebra of the closed subgroup `ker f`, which is trivial because
`ker f` is discrete (`TauCeti.Lie.discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot`).

The Lie map is the differential at the identity. A homomorphism carries left-invariant vector
fields to left-invariant vector fields, so such a homomorphism has injective differential at every
point and is an immersion. In particular this applies to injective continuous homomorphisms, whose
kernel is trivial.

## Main results

* `ContinuousMonoidHom.lieMap_eq_zero_iff_forall_lieExp_smul_mem_ker`: the Lie map kills `X` exactly
  when the one-parameter subgroup `t ↦ exp(t X)` lies in the kernel.
* `ContinuousMonoidHom.lieMap_injective_of_discreteTopology_ker`: a continuous homomorphism with
  discrete kernel has injective Lie map.
* `ContinuousMonoidHom.injective_mfderiv_of_discreteTopology_ker`,
  `ContinuousMonoidHom.isImmersion_of_discreteTopology_ker`: a continuous homomorphism with discrete
  kernel has injective differential at every point, so it is an immersion.
* `ContinuousMonoidHom.isImmersion_of_injective`: in particular an injective continuous
  homomorphism is an immersion.
* `MonoidHom.injective_mvfderiv_of_discreteTopology_ker`: the differential of a continuous
  representation in a finite-dimensional real algebra is injective if the kernel is discrete.
* `TauCeti.Lie.injective_groupLieAlgebraMap_subtype`: the differential at `1` of the inclusion of a
  Lie subgroup is injective on tangent Lie algebras, for any Lie group structure on the subgroup.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter I, § 3 (The Exponential Map).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace ContinuousMonoidHom

open TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [LieGroup I ∞ G] [LieGroup I' ∞ G']

/-- **The kernel of the Lie map.** The Lie map of a continuous homomorphism `f` kills `X` if and
only if `exp(t X)` lies in the kernel of `f` for every real `t`. -/
theorem lieMap_eq_zero_iff_forall_lieExp_smul_mem_ker [T2Space G] [BoundarylessManifold I G]
    [T2Space G'] [BoundarylessManifold I' G'] (f : G →ₜ* G') {X : LeftInvariantDerivation I G} :
    lieMap (I := I) (I' := I') f X = 0 ↔ ∀ t : ℝ, lieExp (t • X) ∈ f.ker := by
  refine ⟨fun hX t ↦ ?_, fun hX ↦ ?_⟩
  · rw [MonoidHom.mem_ker, coe_toMonoidHom, MonoidHom.coe_ofClass, map_lieExp (I' := I'),
      map_smul, hX, smul_zero, lieExp_zero]
  · apply oneParameterSubgroup_injective (I := I') (G := G')
    ext t
    obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective t
    simpa [← map_smul, ← map_lieExp (I' := I')] using hX t

/-- **A continuous homomorphism with discrete kernel has injective Lie map.** In particular the Lie
map of a homomorphism with finite kernel is injective. -/
theorem lieMap_injective_of_discreteTopology_ker (f : G →ₜ* G') [DiscreteTopology f.ker] :
    Function.Injective (lieMap (I := I) (I' := I') f) := by
  refine (injective_iff_map_eq_zero (lieMap (I := I) (I' := I') f).toLinearMap).2 fun X hX ↦ ?_
  have hX' : lieMap (I := I) (I' := I') f X = 0 := hX
  -- The exponentials of `G` and `G'` need these instances; they hold for every Lie group.
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  have : T2Space G' := I'.t2Space_of_lieGroup ∞
  have : BoundarylessManifold I' G' := ContMDiffMul.boundarylessManifold
  -- The one-parameter subgroup through `X` lies in the kernel of `f`.
  have hker := (lieMap_eq_zero_iff_forall_lieExp_smul_mem_ker f).1 hX'
  -- So `X` lies in the Lie algebra of the closed discrete subgroup `ker f`, which is trivial.
  have hclosed : IsClosed (f.ker : Set G) := isClosed_singleton.preimage f.continuous
  have hmem := mem_lieSubalgebraOfSubgroup_of_forall (K := f.ker) hker
  rwa [(discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot (I := I) hclosed).1 inferInstance,
    LieSubalgebra.mem_bot] at hmem

/-- **A continuous homomorphism with discrete kernel has injective differential** at every point.
Its Lie map, which is its differential at the identity, is injective
(`ContinuousMonoidHom.lieMap_injective_of_discreteTopology_ker`). The differential at `g` carries
the left-invariant vector field of `X` to that of its image
(`ContMDiffMonoidMorphism.mfderiv_mulInvariantVectorField`), so it is injective too. -/
theorem injective_mfderiv_of_discreteTopology_ker (f : G →ₜ* G') [DiscreteTopology f.ker]
    (g : G) : Function.Injective (mfderiv I I' f g) := by
  let φ := f.toContMDiffMonoidMorphism I I'
  -- At the identity the differential is the Lie map, read through evaluation at the identity.
  have h1 : Function.Injective (mfderiv I I' f 1) := by
    let e := leftInvariantDerivationLieEquivGroupLieAlgebra
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
    let e' := leftInvariantDerivationLieEquivGroupLieAlgebra
      (ContMDiffMul.isInteriorPoint (I := I') (n := ∞) (by simp) (1 : G'))
    intro v w hvw
    obtain ⟨X, rfl⟩ := e.surjective v
    obtain ⟨Y, rfl⟩ := e.surjective w
    have hX := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap φ X
    have hY := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap φ Y
    rw [coe_toContMDiffMonoidMorphism, ← lieMap_def] at hX hY
    exact congrArg e (lieMap_injective_of_discreteTopology_ker (I := I) (I' := I') f
      (e'.injective (hX.trans (hvw.trans hY.symm))))
  -- Every tangent vector at `g` is the value of a left-invariant vector field, and the
  -- differential at `g` carries these fields to the fields of their images.
  intro v w hvw
  obtain ⟨X, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq (I := I) v
  obtain ⟨Y, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq (I := I) w
  have h := φ.mfderiv_mulInvariantVectorField g X
  rw [coe_toContMDiffMonoidMorphism, hvw, ← coe_toContMDiffMonoidMorphism (I := I) (I' := I'),
    φ.mfderiv_mulInvariantVectorField g Y, ← TauCeti.mulInvariantVectorFieldEquiv_apply,
    ← TauCeti.mulInvariantVectorFieldEquiv_apply] at h
  have hXY := (TauCeti.mulInvariantVectorFieldEquiv I' (φ g)).injective h
  rw [MonoidHom.groupLieAlgebraMap_apply, MonoidHom.groupLieAlgebraMap_apply,
    ContMDiffMonoidMorphism.coe_toMonoidHom, coe_toContMDiffMonoidMorphism] at hXY
  rw [h1 hXY.symm]

/-- **A continuous homomorphism with discrete kernel is an immersion.** It is smooth by automatic
smoothness (`TauCeti.Lie.contMDiff_of_continuous_monoidHom`), and its differential is injective at
every point (`ContinuousMonoidHom.injective_mfderiv_of_discreteTopology_ker`). -/
theorem isImmersion_of_discreteTopology_ker [I.Boundaryless] [I'.Boundaryless] (f : G →ₜ* G')
    [DiscreteTopology f.ker] : Manifold.IsImmersion I I' ∞ f :=
  (contMDiff_of_continuous_monoidHom f f.continuous).isImmersion_of_injective_mfderiv (by simp)
    (injective_mfderiv_of_discreteTopology_ker f)

/-- **An injective continuous homomorphism is an immersion**, since its kernel is trivial, hence
discrete (`ContinuousMonoidHom.isImmersion_of_discreteTopology_ker`). -/
theorem isImmersion_of_injective [I.Boundaryless] [I'.Boundaryless] (f : G →ₜ* G')
    (hf : Function.Injective f) : Manifold.IsImmersion I I' ∞ f := by
  have : DiscreteTopology f.ker := by
    rw [(MonoidHom.ker_eq_bot_iff _).2 hf]
    infer_instance
  exact isImmersion_of_discreteTopology_ker f

end ContinuousMonoidHom

/-- **A continuous representation with discrete kernel has injective differential** at every point.
Here a representation is a homomorphism `ρ` to the multiplicative monoid of a finite-dimensional
real algebra, such as an algebra of matrices. Its values are units. -/
theorem MonoidHom.injective_mvfderiv_of_discreteTopology_ker {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
    (ρ : G →* R) (hρ : Continuous ρ) [DiscreteTopology ρ.ker] (g : G) :
    Function.Injective (mvfderiv I ρ g) := by
  have := FiniteDimensional.completeSpace ℝ R
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  let f : G →ₜ* Rˣ := ⟨ρ.toHomUnits, Units.continuous_iff.2
    ⟨hρ, by simpa [Function.comp_def, ← map_inv] using hρ.comp continuous_inv⟩⟩
  have hf : ⇑ρ = Units.val ∘ f := funext fun x ↦ (ρ.coe_toHomUnits x).symm
  have hker : f.ker = ρ.ker := by
    ext x
    simp [MonoidHom.mem_ker, f]
  have : DiscreteTopology f.ker := hker ▸ ‹_›
  have hfd := TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := I) (I' := 𝓘(ℝ, R)) f f.continuous
  rw [TauCeti.injective_mvfderiv_iff, hf,
    mfderiv_comp g (Units.hasMFDerivAt_val (𝕜 := ℝ) _).mdifferentiableAt
      (hfd.mdifferentiableAt (by simp)), (Units.hasMFDerivAt_val (𝕜 := ℝ) _).mfderiv]
  exact f.injective_mfderiv_of_discreteTopology_ker g

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']

/-- Let `K` be a subgroup of a Lie group, itself a Lie group for its subspace topology, with any
finite-dimensional model. The differential at `1` of the inclusion `K → G'`, as a map of tangent Lie
algebras, is injective. -/
theorem injective_groupLieAlgebraMap_subtype (K : Subgroup G') [ChartedSpace H K]
    [LieGroup I ∞ K] : Function.Injective (K.subtype.groupLieAlgebraMap I I') := by
  have hι : ⇑(ContinuousMonoidHom.subgroupSubtype K) = K.subtype :=
    funext (ContinuousMonoidHom.subgroupSubtype_apply K)
  have : DiscreteTopology (ContinuousMonoidHom.subgroupSubtype K).ker := by
    rw [ContinuousMonoidHom.coe_toMonoidHom, ContinuousMonoidHom.coe_subgroupSubtype, K.ker_subtype]
    infer_instance
  intro X Y h
  rw [MonoidHom.groupLieAlgebraMap_apply, MonoidHom.groupLieAlgebraMap_apply, ← hι] at h
  exact ContinuousMonoidHom.injective_mfderiv_of_discreteTopology_ker (I := I) (I' := I')
    (ContinuousMonoidHom.subgroupSubtype K) 1 h

end TauCeti.Lie
