/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.ReducedSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.ReducedSpace
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Determinant
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Submersion
import TauCeti.GroupTheory.Coset.Fiber

-- Elaboration performance: the statements about `U(2)` below are about smooth forms on manifolds
-- with long instance-laden presentations, and checking that two such form types agree needs the
-- bodies of `smoothBundleForms` and `SmoothForm.mpullback`.
import all TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth

/-!
# Examples: the first stage of reducing `T*U(n)` by `U(n)` through `SU(n)`

The unitary group `U(n)` acts on its cotangent bundle `T*U(n)` by the cotangent lift of left
multiplication, and so does its normal subgroup `SU(n)`, the kernel of the determinant
`det : U(n) → U(1)`. Reduction in stages first reduces `T*U(n)` by `SU(n)` at zero. This file
identifies that first stage:

`T*U(n) //₀ SU(n) ≅ T*U(1)`,

by a diffeomorphism sending the orbit of a covector `p` at `g` in the zero level of the `SU(n)`
moment map to the covector `p'` at `det g` with `p = p' ∘ d(det)_g`, pulling the canonical
symplectic form of `T*U(1)` back to the reduced symplectic form and the Liouville form of `T*U(1)`
back to the descended Liouville form of `T*U(n)`
(`TauCeti.Examples.UnitaryCotangentStages.exists_diffeomorph_reducedSpace_specialUnitaryGroup`).
For `n = 2` the reduced space has dimension `8 - 2 · 3 = 2`.

The cotangent moment map of `SU(n)` is coadjoint equivariant and every value is regular, since
`SU(n)` acts freely on `U(n)`
(`TauCeti.Examples.UnitaryCotangentStages.isEquivariantMomentMap_specialUnitaryGroup`,
`TauCeti.Examples.UnitaryCotangentStages.differential_momentMap_specialUnitaryGroup_surjective`).
The determinant is a surjective submersion whose fibres are the `SU(n)`-orbits
(`Matrix.UnitaryGroup.isSubmersion_detCircle`, `Matrix.UnitaryGroup.detCircle_eq_detCircle_iff`),
so cotangent reduction at zero along a submersion presenting the orbit space
(`TauCeti.CotangentBundle.exists_diffeomorph_quotientMk_eq_reductionMap`) applies with the circle
`U(1)` in place of the homogeneous space `U(n) ⧸ SU(n)`.

## The first stage for `U(2)` with the atlas of the stages theorems

The second stage reduces the first by the residual group `U(n) ⧸ SU(n)`, which acts on the
first-stage reduced space of the stages theorems for a closed normal subgroup: the orbit space
`Q₁ = μ_SU(2)⁻¹(0) ⧸ SU(2)` of the level of the restricted moment map `μ_SU(2) = μ ∘ dι`, with the
atlas and reduced form of `existsUnique_isSymplectic_mpullback_quotientMk_subtypeLevel` (in the
namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). For `U(2)`, acting on `T*U(2)` of
dimension `8`, the declarations below in the namespace
`TauCeti.Examples.UnitaryCotangentStages.UnitaryTwo` identify this presentation of the first stage
with `T*U(1)` as well.

* **Dimensions.** `𝔲(2)` has dimension `4` and `𝔰𝔲(2)` dimension `3`
  (`finrank_lieSubalgebraOfSubgroup_specialUnitary`), so the level `μ_SU(2)⁻¹(0)` has dimension
  `8 - 3 = 5` and `Q₁` has dimension `8 - 2 · 3 = 2`.
* **The first stage is `T*U(1)`.** The map sending the orbit of a covector `p` at `U` to the
  covector `p'` at `det U` with `p = p' ∘ d(det)_U` is a diffeomorphism `Φ : Q₁ ≅ T*U(1)` carrying
  the canonical symplectic form of `T*U(1)` to the first-stage reduced form
  (`exists_diffeomorph_comp_quotientMk_firstStage`).
* **The tautological forms descend compatibly.** The reduction map `p ↦ p'` pulls the Liouville
  form and the canonical symplectic form of `T*U(1)` back to the restrictions of those of `T*U(2)`
  to the level (`mpullback_reductionMap_comp_firstStage_liouvilleForm`,
  `mpullback_reductionMap_comp_firstStage_symplecticForm`).

The proof is cotangent reduction at zero along the determinant
(`TauCeti.CotangentBundle.exists_diffeomorph_comp_eq_reductionMap_comp`), applied to the
presentation of the level and of its orbit space used by the stages theorems. The cotangent moment
map of `SU(2)` is the restriction of that of `U(2)`, and the cotangent lift of the action of
`SU(2)` on `U(2)` is the restriction of that of `U(2)`
(`TauCeti.CotangentBundle.subgroup_smul_eq_coe_smul`), so the two descriptions of the level and of
its `SU(2)`-orbits agree.

## References

* Jerrold Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor Ratiu,
  *Hamiltonian Reduction by Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 2
  (cotangent bundle reduction at zero) and Chapter 5 (reduction by a normal subgroup).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lectures 23–24.
-/

public section

noncomputable section

open Function Manifold Module Matrix
open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Examples.UnitaryCotangentStages

open CotangentBundle

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- The cotangent lift of the action of `SU(n)` on `U(n)` by left multiplication is Hamiltonian,
with the cotangent moment map `⟨μ(g, p), ξ⟩ = p(ξ_U(n)(g))`. -/
theorem isEquivariantMomentMap_specialUnitaryGroup :
    (symplecticForm (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).IsEquivariantMomentMap
      (momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)) :=
  isEquivariantMomentMap_momentMap

/-- Every value of the moment map of `SU(n)` on `T*U(n)` is regular, since `SU(n)` acts freely on
`U(n)`. -/
theorem differential_momentMap_specialUnitaryGroup_surjective
    (z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) :
    Surjective ((isEquivariantMomentMap_specialUnitaryGroup n).differential z) :=
  differential_momentMap_surjective (isEquivariantMomentMap_specialUnitaryGroup n) z

/-! ### The action of the coadjoint stabilizer on the zero level

Instance search for the action of the coadjoint stabilizer of `0` on the zero level tries the
actions of the ambient matrices first and exhausts its budget on these large types, so the
action and its freeness are supplied directly. -/

/-- The coadjoint stabilizer of `0` acts on the zero level by restricting the action of `SU(n)`. -/
scoped instance (priority := high) : SMul ((Lie.coadjointRepresentation ℝ
      (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)).stabilizer 0)
    ((isEquivariantMomentMap_specialUnitaryGroup n).levelSubMulAction 0) :=
  @SubMulAction.instSMulSubtypeMem _ _ Subgroup.instMulActionSubtypeMem.toSMul
    ((isEquivariantMomentMap_specialUnitaryGroup n).levelSubMulAction 0)

/-- The coadjoint stabilizer of `0` acts on the zero level by restricting the action of `SU(n)`. -/
scoped instance (priority := high) : MulAction ((Lie.coadjointRepresentation ℝ
      (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)).stabilizer 0)
    ((isEquivariantMomentMap_specialUnitaryGroup n).levelSubMulAction 0) :=
  SubMulAction.mulAction _

/-- The coadjoint stabilizer of `0` acts freely on the zero level. -/
scoped instance : IsCancelSMul ((Lie.coadjointRepresentation ℝ (specialUnitaryGroup.model n ℂ)
      (specialUnitaryGroup n ℂ)).stabilizer 0)
    ((isEquivariantMomentMap_specialUnitaryGroup n).levelSubMulAction 0) :=
  (isEquivariantMomentMap_specialUnitaryGroup n).isCancelSMul_levelSubMulAction
    fun x _ ↦ IsCancelSMul.stabilizer_eq_bot x

/-! ### The first stage -/

/-- **The first stage of reducing `T*U(n)` by `U(n)` in stages: `T*U(n) //₀ SU(n) ≅ T*U(1)`.**
For a nonempty index type, the Marsden–Weinstein–Meyer reduced space `μ⁻¹(0) / SU(n)` of the
cotangent bundle of `U(n)` by `SU(n)` at zero, with the atlas built from any Lie group structure
`d` on the coadjoint stabilizer of `0`, is diffeomorphic to the cotangent bundle of the circle
`U(1)`. For every form `η` with `π^* η = i^* ω` (the reduced symplectic form), there is a
diffeomorphism `Φ` that

* sends the orbit of a covector `p` at `g` in the zero level to the covector `p'` at `det g` with
  `p = p' ∘ d(det)_g` (`TauCeti.CotangentBundle.reductionMap` along the determinant);
* pulls the canonical symplectic form of `T*U(1)` back to `η`;
* pulls the Liouville form of `T*U(1)` back to a form whose pullback to the zero level is the
  restriction of the Liouville form of `T*U(n)`.

The statement is that of `TauCeti.CotangentBundle.exists_diffeomorph_quotientMk_eq_reductionMap`
for the determinant. It is taken from that instance (`type_of%`), since elaborating the restated
signature for these large types exceeds the default heartbeat budget. -/
theorem exists_diffeomorph_reducedSpace_specialUnitaryGroup [Nonempty n] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (d : Lie.EmbeddedLieSubgroupData (specialUnitaryGroup.model n ℂ)
      ((Lie.coadjointRepresentation ℝ (specialUnitaryGroup.model n ℂ)
        (specialUnitaryGroup n ℂ)).stabilizer 0) F) :
    type_of% (exists_diffeomorph_quotientMk_eq_reductionMap
      (isEquivariantMomentMap_specialUnitaryGroup n)
      (fun z _ ↦ differential_momentMap_specialUnitaryGroup_surjective z) rfl d
      UnitaryGroup.isSubmersion_detCircle UnitaryGroup.detCircle_surjective
      fun _ _ ↦ UnitaryGroup.detCircle_eq_detCircle_iff) :=
  exists_diffeomorph_quotientMk_eq_reductionMap (isEquivariantMomentMap_specialUnitaryGroup n)
    (fun z _ ↦ differential_momentMap_specialUnitaryGroup_surjective z) rfl d
    UnitaryGroup.isSubmersion_detCircle UnitaryGroup.detCircle_surjective
    fun _ _ ↦ UnitaryGroup.detCircle_eq_detCircle_iff

end TauCeti.Examples.UnitaryCotangentStages

namespace TauCeti.Examples.UnitaryCotangentStages.UnitaryTwo

open CotangentBundle Matrix.UnitaryGroup

attribute [local instance] finrank_real_complex_fact'

/-- The unitary group `U(2)`. -/
local notation "U₂" => Matrix.unitaryGroup (Fin 2) ℂ

/-- The model of `U(2)`. -/
local notation "𝓤" => Unitary.model (Matrix (Fin 2) (Fin 2) ℂ)

/-- The special unitary group `SU(2)`, the kernel of the determinant of `U(2)`. -/
local notation "SU₂" => MonoidHom.ker (detCircle : U₂ →* Circle)

/-- The cotangent bundle `T*U(2)`. -/
local notation "T*U₂" => CotangentBundle 𝓤 U₂

/-- The model space of `U(2)`, its Lie algebra `𝔲(2)`. -/
local notation "𝔲₂" => LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
  (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) (unitarySubgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ))

/-- The Lie algebra `𝔰𝔲(2)` of `SU(2)`, the model of its closed-subgroup structure. -/
local notation "𝔰𝔲₂" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓤) SU₂)

/-- `SU(2)` is closed in `U(2)` (`Matrix.UnitaryGroup.isClosed_ker_detCircle`). -/
local notation "hSU₂" => isClosed_ker_detCircle (n := Fin 2)

/-- The cotangent moment map of left multiplication of `U(2)` on `T*U(2)` is a
coadjoint-equivariant moment map for the canonical symplectic form
(`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap`). -/
local notation "hμ" => isEquivariantMomentMap_momentMap (IG := 𝓤) (G := U₂) (I := 𝓤) (M := U₂)

/-! ### Instances -/

-- Elaboration performance: instance searches on `T*U(2)` and on the reduced spaces are expensive,
-- and the stages statements install their instances one after the other, so every structure
-- used below is cached here once.
local instance : T2Space U₂ := inferInstance
local instance : ProperSMul U₂ T*U₂ := properSMul (IG := 𝓤) (G := U₂) (I := 𝓤) (M := U₂)
local instance : T2Space T*U₂ := t2Space_of_properSMul_of_t1Group (G := U₂)
/-- The charts of `SU(2)` as a closed subgroup of `U(2)`. -/
local instance : ChartedSpace 𝔰𝔲₂ SU₂ :=
  (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓤) hSU₂).chartedSpace
local instance : LieGroup 𝓘(ℝ, 𝔰𝔲₂) ∞ SU₂ :=
  (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓤) hSU₂).lieGroup
local instance : IsClosed (SU₂ : Set U₂) := hSU₂
local instance : ContMDiffSMul 𝓘(ℝ, 𝔰𝔲₂) 𝓤 ∞ SU₂ U₂ :=
  (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓤) hSU₂).contMDiffSMul
    (I'' := 𝓤) (M := U₂)
local instance : ContMDiffSMul 𝓤 (ModelWithCorners.prod 𝓤 𝓘(ℝ, 𝔲₂ →L[ℝ] ℝ)) ∞ U₂ T*U₂ :=
  inferInstance

-- `SU(2)` acts on `T*U(2)` by restricting the action of `U(2)`, as in the stages theorems for a
-- closed subgroup. The cotangent lift of the action of `SU(2)` on `U(2)` is the same action, but
-- it is not definitionally recognisable as such, so the restriction is given priority.
/-- `SU(2)` acts on `T*U(2)` by restricting the action of `U(2)`. -/
local instance (priority := high) : SMul SU₂ T*U₂ :=
  Subgroup.instMulActionSubtypeMem.toSMul

local instance : ContMDiffSMul 𝓘(ℝ, 𝔰𝔲₂) (ModelWithCorners.prod 𝓤 𝓘(ℝ, 𝔲₂ →L[ℝ] ℝ)) ∞ SU₂ T*U₂ :=
  (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓤) hSU₂).contMDiffSMul
    (I'' := ModelWithCorners.prod 𝓤 𝓘(ℝ, 𝔲₂ →L[ℝ] ℝ)) (M := T*U₂)

/-! ### Dimensions -/

/-- The charts of the homogeneous space `U(2) ⧸ SU(2)`. -/
local instance : ChartedSpace (Subgroup.QuotientModelSpace 𝓤 SU₂) (U₂ ⧸ SU₂) :=
  Subgroup.quotientChartedSpaceOfIsClosed 𝓤 hSU₂
local instance : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace 𝓤 SU₂) ∞ (U₂ ⧸ SU₂) :=
  Subgroup.isManifold_quotientOfIsClosed (I := 𝓤) hSU₂

/-- The Lie algebra `𝔰𝔲(2)` has dimension `3`. -/
theorem finrank_lieSubalgebraOfSubgroup_specialUnitary : finrank ℝ 𝔰𝔲₂ = 3 := by
  have h := finrank_lieSubalgebraOfSubgroup_ker_detCircle_add_one (n := Fin 2)
  rw [Fintype.card_fin] at h
  omega

/-! ### The first stage: reduction by `SU(2)` -/

/-- The restricted moment map `μ_SU(2) = μ ∘ dι` of `SU(2)` on `T*U(2)`. -/
local notation "μ₁" => fun x : T*U₂ ↦ LinearMap.comp (momentMap 𝓤 U₂ x)
  (ContinuousLinearMap.toLinearMap (MonoidHom.groupLieAlgebraMap (Subgroup.subtype SU₂)
    𝓘(ℝ, 𝔰𝔲₂) 𝓤))

/-- The restricted moment map of `SU(2)` is a coadjoint-equivariant moment map. -/
theorem isEquivariantMomentMap_restrict : (symplecticForm 𝓤 U₂).IsEquivariantMomentMap μ₁ :=
  (hμ).comp_subtype_ofIsClosed hSU₂

/-- Every value of the restricted moment map of `SU(2)` is regular, since `SU(2)` acts freely. -/
theorem forall_differential_surjective_restrict :
    ∀ x, μ₁ x = 0 → Surjective (isEquivariantMomentMap_restrict.differential x) :=
  isEquivariantMomentMap_restrict.forall_differential_surjective_of_stabilizer_eq_bot
    isSymplectic_symplecticForm.isNondegenerate fun z _ ↦ IsCancelSMul.stabilizer_eq_bot z

/-- The first-stage level `μ_SU(2)⁻¹(0)` has dimension `dim T*U(2) - dim SU(2) = 8 - 3 = 5`. -/
theorem finrank_sub_finrank_specialUnitary :
    finrank ℝ (𝔲₂ × (𝔲₂ →L[ℝ] ℝ)) - finrank ℝ (GroupLieAlgebra 𝓘(ℝ, 𝔰𝔲₂) SU₂) = 5 := by
  -- `GroupLieAlgebra I G` is by definition the model space of `I`: `𝔲(2)` for `U(2)` and `𝔰𝔲(2)`
  -- for its closed subgroup `SU(2)`.
  have hU : finrank ℝ 𝔲₂ = 2 * 2 := finrank_groupLieAlgebra_unitaryGroup (ι := Fin 2)
  have hSU : finrank ℝ (GroupLieAlgebra 𝓘(ℝ, 𝔰𝔲₂) SU₂) = 3 :=
    finrank_lieSubalgebraOfSubgroup_specialUnitary
  rw [finrank_prod, ContinuousLinearMap.dual_finrank_eq]
  omega

/-- The first-stage level `Z₁ = μ_SU(2)⁻¹(0)`. -/
local notation "Z₁" => isEquivariantMomentMap_restrict.levelSubMulAction 0

/-- The charts of the regular level `Z₁`. -/
local instance : ChartedSpace (Fin 5 → ℝ) Z₁ :=
  isEquivariantMomentMap_restrict.levelSubMulActionChartedSpace 0
    forall_differential_surjective_restrict
    finrank_sub_finrank_specialUnitary
local instance : IsManifold 𝓘(ℝ, Fin 5 → ℝ) ∞ Z₁ :=
  isEquivariantMomentMap_restrict.isManifold_levelSubMulAction
    forall_differential_surjective_restrict
    finrank_sub_finrank_specialUnitary
/-- `U(2)` acts on the first-stage level, which is invariant since `SU(2)` is normal. -/
local instance (priority := high) instMulActionLevel : MulAction U₂ Z₁ :=
  (hμ).subtypeLevelMulAction hSU₂
/-- The action of `U(2)` on the first-stage level. -/
local instance (priority := high) : SMul U₂ Z₁ := instMulActionLevel.toSMul
/-- `SU(2)` acts on the first-stage level by restricting the action of `U(2)`. -/
local instance (priority := high) instMulActionLevelSU : MulAction SU₂ Z₁ :=
  Subgroup.instMulActionSubtypeMem
/-- The action of `SU(2)` on the first-stage level. -/
local instance (priority := high) : SMul SU₂ Z₁ := instMulActionLevelSU.toSMul
local instance : ContMDiffSMul 𝓤 𝓘(ℝ, Fin 5 → ℝ) ∞ U₂ Z₁ :=
  (hμ).contMDiffSMul_subtypeLevelMulAction hSU₂
    forall_differential_surjective_restrict
    finrank_sub_finrank_specialUnitary
local instance : ProperSMul U₂ Z₁ :=
  (hμ).properSMul_subtypeLevelMulAction hSU₂
local instance : IsCancelSMul SU₂ Z₁ :=
  (hμ).isCancelSMul_subtypeLevelMulAction hSU₂
    fun z _ ↦ IsCancelSMul.stabilizer_eq_bot z

/-- The first-stage reduced space `Q₁ = Z₁ ⧸ SU(2)`. -/
local notation "Q₁" => MulAction.orbitRel.Quotient SU₂ Z₁

/-- The charts of the first-stage reduced space, those of the stages theorems. -/
local instance : ChartedSpace (ProperSMul.QuotientModelSpace 𝔰𝔲₂ (Fin 5 → ℝ)) Q₁ :=
  Subgroup.orbitRelQuotientChartedSpaceOfIsClosed 𝓤 𝓘(ℝ, Fin 5 → ℝ) Z₁ hSU₂
local instance : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace 𝔰𝔲₂ (Fin 5 → ℝ)) ∞ Q₁ :=
  Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := 𝓤) (I' := 𝓘(ℝ, Fin 5 → ℝ)) (M := Z₁)
    hSU₂

/-- The orbit projection `Z₁ → Q₁` of the first stage is a submersion. -/
theorem isSubmersion_quotientMk_firstStage :
    IsSubmersion 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ProperSMul.QuotientModelSpace 𝔰𝔲₂ (Fin 5 → ℝ)) ∞
      (Quotient.mk (MulAction.orbitRel SU₂ Z₁)) :=
  Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := 𝓤) (I' := 𝓘(ℝ, Fin 5 → ℝ)) (M := Z₁)
    hSU₂

/-- The first-stage level is an embedded submanifold of `T*U(2)`. -/
theorem isSmoothEmbedding_coe_firstStageLevel :
    IsSmoothEmbedding 𝓘(ℝ, Fin 5 → ℝ) (ModelWithCorners.prod 𝓤 𝓘(ℝ, 𝔲₂ →L[ℝ] ℝ)) ∞
      (Subtype.val : Z₁ → T*U₂) :=
  isEquivariantMomentMap_restrict.isSmoothEmbedding_coe_levelSubMulAction
    forall_differential_surjective_restrict finrank_sub_finrank_specialUnitary

/-! ### The first stage is `T*U(1)` -/

/-- The first-stage level is the zero level of the cotangent moment map of `SU(2)`, acting on
`U(2)` by left multiplication. -/
theorem momentMap_specialUnitary_eq_zero_iff (x : T*U₂) :
    momentMap 𝓘(ℝ, 𝔰𝔲₂) SU₂ x = 0 ↔ x ∈ Z₁ := by
  rw [isEquivariantMomentMap_restrict.mem_levelSubMulAction, ← momentMap_comp_groupLieAlgebraMap
    (Subgroup.subtype SU₂) ((Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓤)
      hSU₂).contMDiff_subtypeVal.mdifferentiableAt (by simp)) (fun _ _ ↦ rfl)]

/-- The fibres of the first-stage orbit projection are the `SU(2)`-orbits, for the cotangent lift
of the action of `SU(2)` on `U(2)`. -/
theorem quotientMk_eq_quotientMk_iff_firstStage (z z' : Z₁) :
    Quotient.mk (MulAction.orbitRel SU₂ Z₁) z = Quotient.mk _ z' ↔
      ∃ k : SU₂, @HSMul.hSMul SU₂ T*U₂ T*U₂ (@instHSMul _ _ CotangentBundle.instSMul) k z =
        (z' : T*U₂) := by
  refine eq_comm.trans (((hμ).quotientMk_eq_quotientMk_iff_subtypeLevel
    hSU₂ z' z).trans (exists_congr fun k ↦ ?_))
  rw [subgroup_smul_eq_coe_smul, Subgroup.smul_def]

/-- The first-stage reduced form: a symplectic form on `Q₁` whose pullback to the level is the
restriction of the canonical symplectic form of `T*U(2)`. -/
theorem exists_isSymplectic_mpullback_firstStage :
    ∃ η₁ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace 𝔰𝔲₂ (Fin 5 → ℝ)) Q₁,
      η₁.IsSymplectic ∧
        SmoothForm.mpullback _ isSubmersion_quotientMk_firstStage.contMDiff η₁ =
          SmoothForm.mpullback Subtype.val isSmoothEmbedding_coe_firstStageLevel.contMDiff
            (symplecticForm 𝓤 U₂) :=
  ((hμ).existsUnique_isSymplectic_mpullback_quotientMk_subtypeLevel
    hSU₂ isSymplectic_symplecticForm
    (fun k ↦ mpullback_smul_symplecticForm (k : U₂))
    (fun z _ ↦ IsCancelSMul.stabilizer_eq_bot z) finrank_sub_finrank_specialUnitary).exists

/-- The first stage has the dimension `5 - 3 = 2` of `T*U(1)`. -/
theorem finrank_quotientModelSpace_firstStage :
    finrank ℝ (ProperSMul.QuotientModelSpace 𝔰𝔲₂ (Fin 5 → ℝ)) =
      finrank ℝ (EuclideanSpace ℝ (Fin 1) × (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) := by
  rw [ProperSMul.finrank_quotientModelSpace, finrank_fin_fun,
    finrank_lieSubalgebraOfSubgroup_specialUnitary, finrank_prod,
    ContinuousLinearMap.dual_finrank_eq, finrank_euclideanSpace_fin]

/-- The model of the first-stage reduced space. -/
local notation "𝓠₁" => 𝓘(ℝ, ProperSMul.QuotientModelSpace 𝔰𝔲₂ (Fin 5 → ℝ))

/-- The model of `T*U(1)`. -/
local notation "𝓣₁" => ModelWithCorners.prod (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)

-- Elaboration performance: the forms and diffeomorphisms below need these manifolds at lower
-- smoothness, which is otherwise searched for at every use; it is cached here.
local instance : IsManifold 𝓣₁ ∞ (CotangentBundle (𝓡 1) Circle) := inferInstance
local instance : IsManifold 𝓣₁ 2 (CotangentBundle (𝓡 1) Circle) := .of_le (n := ∞) (by simp)
local instance : IsManifold 𝓣₁ 1 (CotangentBundle (𝓡 1) Circle) := .of_le (n := ∞) (by simp)
local instance : IsManifold (ModelWithCorners.prod 𝓤 𝓘(ℝ, 𝔲₂ →L[ℝ] ℝ)) 2 T*U₂ :=
  .of_le (n := ∞) (by simp)
local instance : IsManifold (ModelWithCorners.prod 𝓤 𝓘(ℝ, 𝔲₂ →L[ℝ] ℝ)) 1 T*U₂ :=
  .of_le (n := ∞) (by simp)
local instance : IsManifold 𝓠₁ 2 Q₁ := .of_le (n := ∞) (by simp)
local instance : IsManifold 𝓠₁ 1 Q₁ := .of_le (n := ∞) (by simp)
local instance : IsManifold 𝓘(ℝ, Fin 5 → ℝ) 2 Z₁ := .of_le (n := ∞) (by simp)
local instance : IsManifold 𝓘(ℝ, Fin 5 → ℝ) 1 Z₁ := .of_le (n := ∞) (by simp)

/-- The covectors of the first-stage level vanish on the vertical directions of the determinant. -/
theorem snd_eq_zero_of_mfderiv_detCircle_eq_zero (z : Z₁) (v : TangentSpace 𝓤 (z : T*U₂).proj)
    (hv : mfderiv 𝓤 (𝓡 1) (detCircle : U₂ → Circle) (z : T*U₂).proj v = 0) :
    (z : T*U₂).snd v = 0 :=
  (momentMap_eq_zero_iff_of_ker_eq (ProperSMul.ker_mfderiv_eq_orbitTangent_of_isSubmersion
    𝓘(ℝ, 𝔰𝔲₂) (isSubmersion_detCircle (n := Fin 2))
    (detCircle : U₂ →* Circle).apply_eq_apply_iff_exists_smul_eq _)).1
    ((momentMap_specialUnitary_eq_zero_iff _).2 z.property) v hv

/-- The reduction map along the determinant is smooth on the first-stage level. -/
theorem contMDiff_reductionMap_comp_firstStage :
    ContMDiff 𝓘(ℝ, Fin 5 → ℝ) 𝓣₁ ∞
      (reductionMap 𝓤 (𝓡 1) detCircle ∘ (Subtype.val : Z₁ → T*U₂)) :=
  contMDiff_reductionMap_comp (isSubmersion_detCircle (n := Fin 2))
    isSmoothEmbedding_coe_firstStageLevel.contMDiff
    snd_eq_zero_of_mfderiv_detCircle_eq_zero le_rfl

/-- **The Liouville form descends to the first stage.** The reduction map along the determinant,
from the first-stage level to `T*U(1)`, pulls the Liouville form of `T*U(1)` back to the
restriction of the Liouville form of `T*U(2)`. -/
theorem mpullback_reductionMap_comp_firstStage_liouvilleForm :
    SmoothForm.mpullback _ contMDiff_reductionMap_comp_firstStage (liouvilleForm (𝓡 1) Circle) =
      SmoothForm.mpullback Subtype.val isSmoothEmbedding_coe_firstStageLevel.contMDiff
        (liouvilleForm 𝓤 U₂) :=
  mpullback_reductionMap_comp_liouvilleForm (isSubmersion_detCircle (n := Fin 2))
    isSmoothEmbedding_coe_firstStageLevel.contMDiff snd_eq_zero_of_mfderiv_detCircle_eq_zero

/-- **The symplectic form descends to the first stage.** The reduction map along the
determinant, from the first-stage level to `T*U(1)`, pulls the canonical symplectic form of
`T*U(1)` back to the restriction of the canonical symplectic form of `T*U(2)`. -/
theorem mpullback_reductionMap_comp_firstStage_symplecticForm :
    SmoothForm.mpullback _ contMDiff_reductionMap_comp_firstStage (symplecticForm (𝓡 1) Circle) =
      SmoothForm.mpullback Subtype.val isSmoothEmbedding_coe_firstStageLevel.contMDiff
        (symplecticForm 𝓤 U₂) :=
  mpullback_reductionMap_comp_symplecticForm (isSubmersion_detCircle (n := Fin 2))
    isSmoothEmbedding_coe_firstStageLevel.contMDiff snd_eq_zero_of_mfderiv_detCircle_eq_zero

/-- **Reducing `T*U(2)` by `SU(2)` at zero gives `T*U(1)`.** The first-stage reduced space
`Q₁ = μ_SU(2)⁻¹(0) ⧸ SU(2)` of reduction in stages, with the atlas of the stages theorem, is
diffeomorphic to `T*U(1)` by a diffeomorphism `Φ` sending the orbit of a covector `p` at `U` with
`μ_SU(2)(p) = 0` to the unique covector `p'` at `det U` with `p = p' ∘ d(det)_U`: the composite of
`Φ` with the orbit projection `π₁` is the reduction map along the determinant. The canonical
symplectic form of `T*U(1)` pulls back along `Φ` and `π₁` to the restriction of the canonical
symplectic form of `T*U(2)` to the level, so `Φ` carries it to the first-stage reduced form. -/
theorem exists_diffeomorph_comp_quotientMk_firstStage :
    ∃ Φ : Q₁ ≃ₘ⟮𝓠₁, 𝓣₁⟯ CotangentBundle (𝓡 1) Circle,
      ⇑Φ ∘ Quotient.mk _ = reductionMap 𝓤 (𝓡 1) detCircle ∘ Subtype.val ∧
      SmoothForm.mpullback _ isSubmersion_quotientMk_firstStage.contMDiff
          (SmoothForm.mpullback Φ Φ.contMDiff (symplecticForm (𝓡 1) Circle)) =
        SmoothForm.mpullback Subtype.val isSmoothEmbedding_coe_firstStageLevel.contMDiff
          (symplecticForm 𝓤 U₂) := by
  obtain ⟨η₁, hη₁, hπη₁⟩ := exists_isSymplectic_mpullback_firstStage
  obtain ⟨Φ, hΦp, hΦω, -⟩ := exists_diffeomorph_comp_eq_reductionMap_comp
    (isSubmersion_detCircle (n := Fin 2)) (detCircle_surjective (n := Fin 2))
    (ProperSMul.ker_mfderiv_eq_orbitTangent_of_isSubmersion 𝓘(ℝ, 𝔰𝔲₂)
      (isSubmersion_detCircle (n := Fin 2))
      (detCircle : U₂ →* Circle).apply_eq_apply_iff_exists_smul_eq)
    (detCircle : U₂ →* Circle).apply_eq_apply_iff_exists_smul_eq
    isSmoothEmbedding_coe_firstStageLevel.contMDiff
    (fun z ↦ (momentMap_specialUnitary_eq_zero_iff _).2 z.property)
    (fun x hx ↦ ⟨⟨x, (momentMap_specialUnitary_eq_zero_iff x).1 hx⟩, rfl⟩)
    isSubmersion_quotientMk_firstStage Quotient.mk_surjective
    quotientMk_eq_quotientMk_iff_firstStage hη₁.isNondegenerate hπη₁
    finrank_quotientModelSpace_firstStage
  exact ⟨Φ, hΦp, hΦω ▸ hπη₁⟩

end TauCeti.Examples.UnitaryCotangentStages.UnitaryTwo
