/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Geometry.Lie.Exponential.Classification

/-!
# The Lie algebra of an embedded subgroup

The differential of the inclusion of a finite-dimensional embedded Lie subgroup is an injective
Lie-algebra homomorphism whose range is `TauCeti.Lie.lieSubalgebraOfSubgroup K`. It identifies
the subgroup's native Lie algebra, formed from its own left-invariant derivations, with the
one-parameter-subgroup description inside the ambient Lie algebra. This identification is
independent of the choice of finite-dimensional model for the subgroup.

## Main results

* `TauCeti.Lie.range_lieMap_le_lieSubalgebraOfSubgroup`: a smooth homomorphism whose image lies in
  a subgroup has Lie-map range in that subgroup's ambient Lie algebra.
* `TauCeti.Lie.range_lieMap_subgroupSubtype`: for any Lie group structure on a subgroup `K`, the
  Lie map of the inclusion has range `lieSubalgebraOfSubgroup K`.
* `TauCeti.Lie.EmbeddedLieSubgroupData.lieMapSubtypeVal`: the Lie map induced by inclusion.
* `TauCeti.Lie.EmbeddedLieSubgroupData.coe_lieExp_smul`: the subgroup exponential, coerced to an
  ambient algebra, is its Banach-algebra exponential.
* `TauCeti.Lie.EmbeddedLieSubgroupData.injective_lieMapSubtypeVal`: this Lie map is injective.
* `TauCeti.Lie.EmbeddedLieSubgroupData.range_lieMapSubtypeVal_le`: its range lies in
  `lieSubalgebraOfSubgroup K`.
* `TauCeti.Lie.EmbeddedLieSubgroupData.range_lieMapSubtypeVal_eq`: its range equals the
  ambient subgroup Lie algebra for every finite-dimensional subgroup model.
* `TauCeti.Lie.EmbeddedLieSubgroupData.range_groupLieAlgebraMap_subtype`: equivalently, the
  differential at `1` of the inclusion, on tangent Lie algebras, has range the image of that
  subalgebra under evaluation at the identity.
* `TauCeti.Lie.EmbeddedLieSubgroupData.range_groupLieAlgebraMap_subtype_eq_map`: the same range
  as the image of a submodule under a linear equivalence.
* `TauCeti.Lie.EmbeddedLieSubgroupData.mem_range_groupLieAlgebraMap_subtype_iff`: that range
  consists of the `ξ` whose one-parameter subgroup `t ↦ exp (t ξ)` lies in `K`.
* `TauCeti.Lie.EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup`: the inclusion differential
  is a Lie equivalence onto that subalgebra.
* `TauCeti.Lie.EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup_apply`: the equivalence is
  the inclusion differential on underlying elements.
* `TauCeti.Lie.EmbeddedLieSubgroupData.finrank_eq_finrank_lieSubalgebraOfSubgroup`: the model
  space of the subgroup has the dimension of that subalgebra.
* `TauCeti.Lie.EmbeddedLieSubgroupData.exists_continuousLinearEquiv_comp_groupLieAlgebraMap`:
  a bilinear form separating on the subgroup Lie algebra identifies it with the continuous
  dual of the subgroup model.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Theorem 8.46, Proposition 20.3, and Theorem 20.12.
* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups* (2012), Section 9.1.
-/

public section

noncomputable section

open scoped ContDiff Manifold

universe u v w

namespace TauCeti.Lie

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type w} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [LieGroup I ∞ G] [LieGroup I' ∞ G']

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- If the image of a smooth homomorphism lies in a subgroup, then the range of its Lie map lies
in the ambient Lie algebra associated to that subgroup. -/
theorem range_lieMap_le_lieSubalgebraOfSubgroup {K : Subgroup G'} [T2Space G']
    (φ : ContMDiffMonoidMorphism I I' ∞ G G')
    (hφ : MonoidHom.range φ.toMonoidHom ≤ K) :
    (lieMap φ).range ≤ lieSubalgebraOfSubgroup (I := I') K := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  rintro _ ⟨X, rfl⟩
  apply mem_lieSubalgebraOfSubgroup_of_forall
  intro t
  have hmap : φ (lieExp (t • X)) = lieExp (t • lieMap φ X) := by
    simpa only [map_smul] using map_lieExp φ (t • X)
  exact hmap ▸ hφ ⟨lieExp (t • X), rfl⟩

/-- **The image of the Lie map of a subgroup inclusion.** Let `K` be a subgroup of a Lie group,
itself a Lie group for its subspace topology, with any model. The Lie map of the inclusion has as
its range the ambient Lie algebra associated to `K`. -/
theorem range_lieMap_subgroupSubtype [T2Space G'] (K : Subgroup G') [ChartedSpace H K]
    [LieGroup I ∞ K] :
    (ContinuousMonoidHom.lieMap (I := I) (I' := I')
      (ContinuousMonoidHom.subgroupSubtype K)).range = lieSubalgebraOfSubgroup (I := I') K := by
  refine le_antisymm ?_ (lieSubalgebraOfSubgroup_le_iff.mpr fun X hX ↦ ?_)
  · rw [ContinuousMonoidHom.lieMap_def]
    apply range_lieMap_le_lieSubalgebraOfSubgroup
    rintro _ ⟨k, rfl⟩
    rw [ContMDiffMonoidMorphism.coe_toMonoidHom, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
    exact k.property
  · -- the one-parameter subgroup of `X` restricts to one of `K`, whose generator maps to `X`
    have hline (t : Multiplicative ℝ) : oneParameterSubgroup X t ∈ K := by
      simpa only [← oneParameterSubgroup_apply, ofAdd_toAdd] using hX t.toAdd
    let χ : Multiplicative ℝ →ₜ* K :=
      { toMonoidHom := (oneParameterSubgroup X).toMonoidHom.codRestrict K hline
        continuous_toFun := (oneParameterSubgroup X).continuous.subtype_mk hline }
    -- Codomain restriction retains the values of the ambient one-parameter subgroup.
    have hχ (t : Multiplicative ℝ) : (χ t : G') = oneParameterSubgroup X t := rfl
    obtain ⟨Y, hY⟩ := oneParameterSubgroup_surjective (I := I) (G := K) χ
    refine (LieHom.mem_range _ _).2 ⟨Y, oneParameterSubgroup_injective (I := I') (G := G') ?_⟩
    ext t
    rw [← hχ, ← hY, ← ofAdd_toAdd t, oneParameterSubgroup_apply, oneParameterSubgroup_apply,
      ← ContinuousMonoidHom.subgroupSubtype_apply, ContinuousMonoidHom.map_lieExp (I' := I'),
      map_smul]

end TauCeti.Lie

namespace TauCeti.Lie.EmbeddedLieSubgroupData

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type w} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {K : Subgroup G} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The subgroup inclusion as a smooth monoid morphism, using the smooth structure carried by
embedded-Lie-subgroup data. -/
def subtypeVal (d : EmbeddedLieSubgroupData I K E') :
    let _ : ChartedSpace E' K := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
    ContMDiffMonoidMorphism 𝓘(ℝ, E') I ∞ K G := by
  let _ : ChartedSpace E' K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
  exact
    { toMonoidHom := K.subtype
      contMDiff_toFun := d.contMDiff_subtypeVal }

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [LieGroup I ∞ G] [T2Space G] in
@[simp]
theorem subtypeVal_apply (d : EmbeddedLieSubgroupData I K E') (k : K) :
    let _ : ChartedSpace E' K := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
    d.subtypeVal k = (k : G) := by
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [LieGroup I ∞ G] [T2Space G] in
/-- The smooth inclusion of an embedded Lie subgroup is the subgroup inclusion `K.subtype`. -/
@[simp]
theorem toMonoidHom_subtypeVal (d : EmbeddedLieSubgroupData I K E') :
    let _ : ChartedSpace E' K := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
    d.subtypeVal.toMonoidHom = K.subtype := by
  rfl

/-- The differential at the identity of the inclusion of an embedded Lie subgroup. -/
noncomputable def lieMapSubtypeVal (d : EmbeddedLieSubgroupData I K E') :
    let _ : ChartedSpace E' K := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
    LeftInvariantDerivation 𝓘(ℝ, E') K →ₗ⁅ℝ⁆ LeftInvariantDerivation I G := by
  let _ : ChartedSpace E' K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
  exact lieMap d.subtypeVal

omit [T2Space G] in
/-- The subgroup inclusion Lie map is the Lie functor applied to the smooth inclusion. -/
@[simp]
theorem lieMapSubtypeVal_apply (d : EmbeddedLieSubgroupData I K E') :
    let _ : ChartedSpace E' K := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
    ∀ X : LeftInvariantDerivation 𝓘(ℝ, E') K,
      d.lieMapSubtypeVal X = lieMap d.subtypeVal X := by
  dsimp only
  intro X
  rfl

/-- The inclusion of an embedded Lie subgroup intertwines the exponentials: the ambient exponential
of `dι Z` is the subgroup exponential of `Z`. -/
theorem lieExp_lieMapSubtypeVal (d : EmbeddedLieSubgroupData I K E') :
    let _ : ChartedSpace E' K := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
    ∀ Z : LeftInvariantDerivation 𝓘(ℝ, E') K,
      lieExp (d.lieMapSubtypeVal Z) = ((lieExp Z : K) : G) := by
  let _ : ChartedSpace E' K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
  dsimp only
  intro Z
  rw [d.lieMapSubtypeVal_apply, ← map_lieExp d.subtypeVal, d.subtypeVal_apply]

section Units

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {K : Subgroup Rˣ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ R] [FiniteDimensional ℝ E']

/-- Coercing the exponential of an embedded subgroup of algebra units to the ambient algebra gives
the Banach-algebra exponential of its inclusion differential. -/
theorem coe_lieExp_smul
    (d : EmbeddedLieSubgroupData (modelWithCornersSelf ℝ R) K E') :
    let _ : ChartedSpace E' K := d.chartedSpace
    let _ : LieGroup (modelWithCornersSelf ℝ E') ∞ K := d.lieGroup
    ∀ (X : LeftInvariantDerivation (modelWithCornersSelf ℝ E') K) (t : ℝ),
      (((d.subtypeVal (lieExp (t • X)) : Rˣ) : R)) =
        NormedSpace.exp (t • unitsLieAlgebraEquiv (d.lieMapSubtypeVal X)) := by
  let _ : ChartedSpace E' K := d.chartedSpace
  let _ : LieGroup (modelWithCornersSelf ℝ E') ∞ K := d.lieGroup
  dsimp only
  intro X t
  have hmap : d.subtypeVal (lieExp (t • X)) =
      lieExp (d.lieMapSubtypeVal (t • X)) := by
    simpa only [lieMapSubtypeVal_apply] using map_lieExp d.subtypeVal (t • X)
  calc
    _ = ((lieExp (d.lieMapSubtypeVal (t • X)) : Rˣ) : R) := congrArg Units.val hmap
    _ = NormedSpace.exp (unitsLieAlgebraEquiv (d.lieMapSubtypeVal (t • X))) := by
      simpa only [TauCeti.expUnit_coe] using congrArg Units.val
        (lieExp_eq_expUnit (d.lieMapSubtypeVal (t • X)))
    _ = NormedSpace.exp (t • unitsLieAlgebraEquiv (d.lieMapSubtypeVal X)) := by
      congr 2
      rw [map_smul, map_smul]

end Units

omit [T2Space G] in
/-- The Lie map induced by an embedded subgroup inclusion is injective. -/
theorem injective_lieMapSubtypeVal (d : EmbeddedLieSubgroupData I K E') :
    let _ : ChartedSpace E' K := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
    Function.Injective d.lieMapSubtypeVal := by
  let _ : ChartedSpace E' K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
  dsimp only
  apply ContMDiffMonoidMorphism.lieMap_injective_of_mfderiv_injective
  have hderiv :
      mfderiv 𝓘(ℝ, E') I d.subtypeVal 1 =
        mfderiv 𝓘(ℝ, E') I (fun k : K ↦ (k : G)) 1 :=
    mfderiv_congr (funext fun k ↦ d.subtypeVal_apply k)
  rw [hderiv]
  exact d.injective_mfderiv_subtypeVal 1

/-- The differential of an embedded subgroup inclusion takes values in the ambient Lie
subalgebra associated to the subgroup. -/
theorem lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup
    (d : EmbeddedLieSubgroupData I K E') :
    let _ : ChartedSpace E' K := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
    ∀ X : LeftInvariantDerivation 𝓘(ℝ, E') K,
      d.lieMapSubtypeVal X ∈ lieSubalgebraOfSubgroup (I := I) K := by
  let _ : ChartedSpace E' K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
  dsimp only
  intro X
  apply range_lieMap_le_lieSubalgebraOfSubgroup d.subtypeVal
  · rintro _ ⟨k, rfl⟩
    -- Expose the bundled morphism's underlying function so the inclusion formula applies.
    change d.subtypeVal k ∈ K
    simpa only [subtypeVal_apply] using k.property
  · exact ⟨X, rfl⟩

/-- The range of the differential of an embedded subgroup inclusion is contained in the ambient
Lie subalgebra associated to the subgroup. -/
theorem range_lieMapSubtypeVal_le (d : EmbeddedLieSubgroupData I K E') :
    let _ : ChartedSpace E' K := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
    d.lieMapSubtypeVal.range ≤ lieSubalgebraOfSubgroup (I := I) K := by
  let _ : ChartedSpace E' K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
  dsimp only
  apply range_lieMap_le_lieSubalgebraOfSubgroup d.subtypeVal
  rintro _ ⟨k, rfl⟩
  -- Expose the bundled morphism's underlying function so the inclusion formula applies.
  change d.subtypeVal k ∈ K
  simpa only [subtypeVal_apply] using k.property

variable (d : EmbeddedLieSubgroupData I K E')

/-- The differential of an embedded subgroup inclusion has the ambient subgroup Lie algebra as
its range, independently of the finite-dimensional model chosen for the subgroup. -/
theorem range_lieMapSubtypeVal_eq :
    let _ : ChartedSpace E' K := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
    d.lieMapSubtypeVal.range = lieSubalgebraOfSubgroup (I := I) K := by
  let _ : ChartedSpace E' K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
  dsimp only
  have h : d.subtypeVal =
      (ContinuousMonoidHom.subgroupSubtype K).toContMDiffMonoidMorphism 𝓘(ℝ, E') I := by
    apply DFunLike.coe_injective
    rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
    exact funext fun k ↦ d.subtypeVal_apply k
  have hd : d.lieMapSubtypeVal =
      ContinuousMonoidHom.lieMap (ContinuousMonoidHom.subgroupSubtype K) := by
    ext1 X
    rw [d.lieMapSubtypeVal_apply, ContinuousMonoidHom.lieMap_def, h]
  rw [hd, range_lieMap_subgroupSubtype]

/-- **The image of the differential of an embedded subgroup inclusion.** The differential at `1`
of the inclusion `K → G`, as a map of tangent Lie algebras, has as its range the Lie algebra
`TauCeti.Lie.lieSubalgebraOfSubgroup K`, transported from left-invariant derivations to `𝔤` by
evaluation at the identity. This holds for every finite-dimensional model of `K`. -/
theorem range_groupLieAlgebraMap_subtype :
    let _ : ChartedSpace E' K := d.chartedSpace
    (K.subtype.groupLieAlgebraMap 𝓘(ℝ, E') I).range =
      ((lieSubalgebraOfSubgroup (I := I) K).map
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLieHom).toSubmodule := by
  let _ : ChartedSpace E' K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  let eK := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, E')) (G := K)
    BoundarylessManifold.isInteriorPoint
  -- Read at the identity, the Lie map of the inclusion is its differential `dι`.
  have hι (Y : LeftInvariantDerivation 𝓘(ℝ, E') K) :
      e.symm (K.subtype.groupLieAlgebraMap 𝓘(ℝ, E') I (eK Y)) = d.lieMapSubtypeVal Y := by
    rw [← d.toMonoidHom_subtypeVal, d.lieMapSubtypeVal_apply]
    exact leftInvariantDerivationLieEquivGroupLieAlgebra_symm_groupLieAlgebraMap _ Y
  ext ξ
  rw [LieSubalgebra.mem_toSubmodule, ← d.range_lieMapSubtypeVal_eq, LieSubalgebra.mem_map]
  constructor
  · rintro ⟨η, rfl⟩
    exact ⟨_, d.lieMapSubtypeVal.mem_range_self (eK.symm η), by
      rw [LieEquiv.coe_toLieHom, ← hι, eK.apply_symm_apply, e.apply_symm_apply,
        ContinuousLinearMap.coe_coe]⟩
  · rintro ⟨_, hY, rfl⟩
    obtain ⟨Y, rfl⟩ := (LieHom.mem_range _ _).1 hY
    exact ⟨eK Y, by
      rw [LieEquiv.coe_toLieHom, ← hι, e.apply_symm_apply, ContinuousLinearMap.coe_coe]⟩

/-- **The image of the differential of an embedded subgroup inclusion, as a submodule.** The
linear map underlying the differential at `1` of the inclusion `K → G` has as its range the image
of `TauCeti.Lie.lieSubalgebraOfSubgroup K`, as a submodule, under the linear equivalence given by
evaluation at the identity. This is
`TauCeti.Lie.EmbeddedLieSubgroupData.range_groupLieAlgebraMap_subtype` stated with
`Submodule.map` instead of `LieSubalgebra.map`. -/
theorem range_groupLieAlgebraMap_subtype_eq_map :
    let _ : ChartedSpace E' K := d.chartedSpace
    LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, E') I).toLinearMap =
      (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap := by
  intro _
  have hr := d.range_groupLieAlgebraMap_subtype
  dsimp only at hr
  ext ξ
  have hξ := SetLike.ext_iff.1 hr ξ
  rw [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map] at hξ
  simpa only [Submodule.mem_map, LinearMap.mem_range, LieSubalgebra.mem_toSubmodule,
    LieEquiv.coe_toLieHom, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv] using hξ

omit [FiniteDimensional ℝ E'] [T2Space G] in
/-- **The Lie algebra of an embedded Lie subgroup is its exponential Lie algebra.** For any
embedded Lie subgroup structure `d` on `K`, the differential at `1` of the inclusion `K → G` has
as its range the `ξ ∈ 𝔤` whose one-parameter subgroup `t ↦ exp (t ξ)` lies in `K`. -/
theorem mem_range_groupLieAlgebraMap_subtype_iff {ξ : GroupLieAlgebra I G} :
    letI := d.chartedSpace
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    ξ ∈ (K.subtype.groupLieAlgebraMap 𝓘(ℝ, E') I).range ↔
      ∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ K := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let := d.chartedSpace
  have := d.finiteDimensional
  have hrange := d.range_groupLieAlgebraMap_subtype
  dsimp only at hrange
  set e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  -- The exponential of a derivation `X` is that of the tangent vector `e X`.
  have hexp (t : ℝ) (X : LeftInvariantDerivation I G) :
      lieExp (I := I) (t • X) = mulInvariantExp (I := I) (t • e X) := by
    rw [lieExp_eq_mulInvariantExp, ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
      map_smul]
  rw [hrange, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
  refine ⟨fun ⟨X, hX, hXξ⟩ t ↦ ?_, fun hξ ↦ ⟨e.symm ξ, ?_, e.apply_symm_apply ξ⟩⟩
  · rw [← hXξ, LieEquiv.coe_toLieHom, ← hexp]
    exact (mem_lieSubalgebraOfSubgroup d.isClosed).1 hX t
  · refine (mem_lieSubalgebraOfSubgroup d.isClosed).2 fun t ↦ ?_
    rw [hexp, e.apply_symm_apply]
    exact hξ t

/-- The differential of an embedded subgroup inclusion identifies its native Lie algebra with
the one-parameter-subgroup Lie subalgebra in the ambient group. -/
noncomputable def lieEquivLieSubalgebraOfSubgroup :
    let _ : ChartedSpace E' K := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
    LeftInvariantDerivation 𝓘(ℝ, E') K ≃ₗ⁅ℝ⁆
      lieSubalgebraOfSubgroup (I := I) K := by
  let _ : ChartedSpace E' K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
  dsimp only
  exact (d.lieMapSubtypeVal.equivRangeOfInjective d.injective_lieMapSubtypeVal).trans
    (LieEquiv.ofEq _ _ (by rw [d.range_lieMapSubtypeVal_eq]))

/-- The Lie equivalence from the subgroup Lie algebra to the ambient subgroup Lie algebra is the
differential of inclusion on underlying elements. -/
@[simp]
theorem lieEquivLieSubalgebraOfSubgroup_apply :
    let _ : ChartedSpace E' K := d.chartedSpace
    let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
    ∀ X : LeftInvariantDerivation 𝓘(ℝ, E') K,
      (d.lieEquivLieSubalgebraOfSubgroup X : LeftInvariantDerivation I G) =
        d.lieMapSubtypeVal X := by
  dsimp only
  intro X
  simp only [lieEquivLieSubalgebraOfSubgroup, id_eq, LieEquiv.trans_apply,
    LieHom.equivRangeOfInjective_apply, LieEquiv.ofEq_apply]

include d in
/-- **The dimension of an embedded Lie subgroup is that of its Lie algebra.** The model vector
space of any finite-dimensional embedded-Lie-subgroup structure on `K` has the dimension of the
ambient Lie subalgebra `TauCeti.Lie.lieSubalgebraOfSubgroup K`. -/
theorem finrank_eq_finrank_lieSubalgebraOfSubgroup :
    Module.finrank ℝ E' = Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) K) := by
  let _ : ChartedSpace E' K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, E') ∞ K := d.lieGroup
  rw [← finrank_leftInvariantDerivation_eq_modelVectorSpace (I := 𝓘(ℝ, E')) (G := K)
    BoundarylessManifold.isInteriorPoint]
  exact d.lieEquivLieSubalgebraOfSubgroup.toLinearEquiv.finrank_eq

omit [FiniteDimensional ℝ E'] in
/-- **Duality via the inclusion differential.** Let `t` be the Lie algebra of an embedded
subgroup `K` and let `B` be a bilinear form separating on `t`. Then `p ↦ (B p) ∘ dι`, with
`dι` the differential of the inclusion, identifies `t` with the continuous dual of the
model space of `K`. -/
theorem exists_continuousLinearEquiv_comp_groupLieAlgebraMap
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {t : Submodule ℝ (GroupLieAlgebra I G)}
    (ht : t = (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (hsep : (B.restrict t).SeparatingLeft) :
    letI := d.chartedSpace
    letI := d.finiteDimensional
    ∃ Ψ : t ≃L[ℝ] StrongDual ℝ E', ∀ p : t,
      Ψ p = LinearMap.toContinuousLinearMap
        ((B p).comp (K.subtype.groupLieAlgebraMap 𝓘(ℝ, E') I).toLinearMap) := by
  let := d.chartedSpace
  have := d.finiteDimensional
  set dι := (K.subtype.groupLieAlgebraMap 𝓘(ℝ, E') I).toLinearMap
  have hrange : LinearMap.range dι = t := ht ▸ d.range_groupLieAlgebraMap_subtype_eq_map
  let e := (LinearEquiv.ofInjective dι d.injective_groupLieAlgebraMap_subtype).trans
    (LinearEquiv.ofEq _ _ hrange)
  let Ψ : t ≃ₗ[ℝ] StrongDual ℝ E' :=
    (((B.restrict t).toDual (.ofSeparatingLeft hsep)).trans e.dualMap).trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E') (F' := ℝ))
  -- The inclusion equivalence acts by dι, so its dual precomposes the restricted form with dι.
  exact ⟨Ψ.toContinuousLinearEquiv, fun p ↦ rfl⟩

end TauCeti.Lie.EmbeddedLieSubgroupData
