/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.Determinant
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.LieGroup
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.ReducedSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.ReducedSpace
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Submersion
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.Geometry.Manifold.Submersion.Split

-- Elaboration performance: the statements about `U(2)` below are about smooth forms on manifolds
-- with long instance-laden presentations, and checking that two such form types agree needs the
-- bodies of `smoothBundleForms` and `SmoothForm.mpullback`.
import all TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth

/-!
# Examples: reducing `T*U(n)` by `U(n)` in stages through `SU(n)`

The unitary group `U(n)` acts on its cotangent bundle `T*U(n)` by the cotangent lift of left
multiplication, and so does its normal subgroup `SU(n)`, the kernel of the determinant
`det : U(n) → U(1)`. This file computes the reduced spaces at zero that appear when this example
is reduced in stages. For `U(2)`, it also shows that a lift of the reduction map along the
determinant intertwines the residual action of `U(2) ⧸ SU(2)` on the first stage with the
cotangent lift of left multiplication of `U(1)` on `T*U(1)`, and matches the moment maps, and it
feeds these residual data into the normal-subgroup reduction by stages theorem, so that the
two-stage and the direct reductions of `T*U(2)` are compared by that theorem.

* **First stage, by `SU(n)` at zero.** The cotangent moment map of `SU(n)` is coadjoint
  equivariant and every value is regular, since `SU(n)` acts freely on `U(n)`
  (`TauCeti.Examples.UnitaryCotangentStages.isEquivariantMomentMap_specialUnitaryGroup`,
  `TauCeti.Examples.UnitaryCotangentStages.differential_momentMap_specialUnitaryGroup_surjective`).
  The determinant is a surjective submersion whose fibres are the `SU(n)`-orbits
  (`Matrix.UnitaryGroup.isSubmersion_detCircle`, `Matrix.UnitaryGroup.detCircle_eq_detCircle_iff`),
  so cotangent reduction at zero along an orbit submersion
  (`TauCeti.CotangentBundle.orbitSubmersionReducedSpaceDiffeomorph`) gives the symplectomorphism
  `T*U(n) //₀ SU(n) ≅ T*U(1)` (`TauCeti.Examples.UnitaryCotangentStages.firstStageDiffeomorph`,
  `TauCeti.Examples.UnitaryCotangentStages.mpullback_firstStageDiffeomorph_symplecticForm`). It
  sends the orbit of a covector `p` at `g` in the zero level to the covector `p'` at `det g` with
  `p'(d det_g v) = p(v)`
  (`TauCeti.Examples.UnitaryCotangentStages.firstStageDiffeomorph_mk_snd_apply_mfderiv`), and the
  tautological forms descend compatibly
  (`mpullback_quotientMk_mpullback_firstStageDiffeomorph_liouvilleForm`, in the namespace
  `TauCeti.Examples.UnitaryCotangentStages`). For `n = 2` the reduced space has dimension
  `8 - 2 · 3 = 2`.
* **Second stage, by `U(1)` at zero, computed on `T*U(1)`.** The circle `U(1)` acts on `T*U(1)` by
  the cotangent lift of left multiplication, and its reduced space `T*U(1) //₀ U(1)` is a single
  point. It has at most one point, as has every reduced space `T*G //₀ G` of the cotangent lift of
  left multiplication of a Lie group on itself
  (`TauCeti.CotangentBundle.subsingleton_orbitRel_quotient_levelSubMulAction_iff`, with the
  coadjoint stabilizer of `0` the whole group), and it is nonempty, as is every such reduced space
  (the `Nonempty` instance of `TauCeti.CotangentBundle` in
  `TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.LieGroup`).
* **Direct reduction, by `U(n)` at zero.** In the same way, `T*U(n) //₀ U(n)` is a single point,
  as is `T*U(1) //₀ U(1)` above, in line with what reduction by stages predicts.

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
* **The residual data along `Φ`.** Every lift `Φ : Q₁ → T*U(1)` of the reduction map along the
  determinant, such as the diffeomorphism above, intertwines the residual action
  `[g] • [z] = [g • z]` of `U(2) ⧸ SU(2)` on `Q₁` with the cotangent lift of left multiplication
  of `U(1)` on `T*U(1)`, through the determinant: `Φ ([g] • x) = det g • Φ x`
  (`apply_smul_firstStage`). The cotangent moment map of `U(1)` pulls back along `Φ` and `d det`
  to the moment map of `U(2)` on the level, `μ_U(1) (Φ [z]) ∘ d det = μ_U(2) z`
  (`momentMap_apply_quotientMk_firstStage_comp`): this is the equation that characterizes the
  residual moment map of reduction in stages. These are the residual data that the
  normal-subgroup stages theorem `exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range`
  (in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`) needs. Both statements come
  from the equivariance of the reduction map along the determinant, proved for all `n`
  (`reductionMap_detCircle_smul`, `momentMap_reductionMap_detCircle_comp_groupLieAlgebraMap`, in
  the namespace `TauCeti.Examples.UnitaryCotangentStages`).
* **The tautological forms descend compatibly.** The reduction map `p ↦ p'` pulls the Liouville
  form and the canonical symplectic form of `T*U(1)` back to the restrictions of those of `T*U(2)`
  to the level (`mpullback_reductionMap_comp_firstStage_liouvilleForm`,
  `mpullback_reductionMap_comp_firstStage_symplecticForm`).
* **Reduction in stages.** The closing example applies the stages theorem to the homomorphisms
  `SU(2) →ι U(2) →det U(1)`, whose Lie algebra sequence `0 → 𝔰𝔲(2) → 𝔲(2) → 𝔲(1) → 0` is exact in
  the middle (`Matrix.UnitaryGroup.range_groupLieAlgebraMap_subtype_ker_detCircle`). The first
  stage is presented by the reduction map along the determinant onto `T*U(1)`, a submersion whose
  fibres are the `SU(2)`-orbits. The second stage, by `U(1)` on `T*U(1)` at zero, and the direct
  reduction, by `U(2)` on `T*U(2)` at zero, are presented by the maps to a point: each zero level is
  a single orbit (`TauCeti.CotangentBundle.exists_smul_eq_of_stabilizer_eq_top`) on which the
  canonical form restricts to zero
  (`TauCeti.CotangentBundle.mpullback_coe_levelSubMulAction_zero_symplecticForm_eq_zero`).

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
  LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold

-- The special unitary group is a submonoid of the matrices, so without this priority the search
-- for the action on a level of the moment map first explores actions of submonoids.
attribute [local instance 2000] SubMulAction.mulAction SetLike.instIsCancelSMulSubtypeMem

namespace TauCeti.Examples.UnitaryCotangentStages

open CotangentBundle UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The residual symmetry of reduction along the determinant -/

section Residual

-- Elaboration performance: the cotangent-lifted action of `U(n)` on `T*U(n)` is otherwise found
-- only after a long search through the actions on total spaces of bundles.
/-- `U(n)` acts on `T*U(n)` by the cotangent lift of left multiplication. -/
local instance : SMul (unitaryGroup n ℂ)
    (CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) :=
  CotangentBundle.instSMul

/-- **The reduction map along the determinant is equivariant.** For a covector `p` at `q` vanishing
on the vertical tangent vectors of `det : U(n) → U(1)`, the reduced covector of `g • p` is
`det g • p'`: the reduction map intertwines the cotangent lift of left multiplication of `U(n)`
with the cotangent lift of left multiplication of `U(1)` on `T*U(1)`, through the determinant. -/
theorem reductionMap_detCircle_smul [Nonempty n] (g : unitaryGroup n ℂ)
    {z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)}
    (hz : ∀ v, mfderiv (Unitary.model (Matrix n n ℂ)) (𝓡 1)
      (detCircle : unitaryGroup n ℂ → Circle) z.proj v = 0 → z.snd v = 0) :
    reductionMap (Unitary.model (Matrix n n ℂ)) (𝓡 1) detCircle (g • z) =
      detCircle g • reductionMap (Unitary.model (Matrix n n ℂ)) (𝓡 1) detCircle z :=
  reductionMap_smul_of_apply_smul g (detCircle g) (fun q ↦ detCircle.map_mul g q)
    (contMDiff_detCircle.mdifferentiableAt (by simp))
    ((isSubmersion_detCircle.isSubmersionAt _).hasRightInverse_mfderiv (by simp)) hz

/-- **The reduction map along the determinant matches the moment maps.** For a covector `p`
vanishing on the vertical tangent vectors of `det : U(n) → U(1)`, the cotangent moment map of
`U(1)` at the reduced covector `p'`, composed with the differential `d det : 𝔲(n) → 𝔲(1)` at the
identity, is the cotangent moment map of `U(n)` at `p`. -/
theorem momentMap_reductionMap_detCircle_comp_groupLieAlgebraMap [Nonempty n]
    {z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)}
    (hz : ∀ v, mfderiv (Unitary.model (Matrix n n ℂ)) (𝓡 1)
      (detCircle : unitaryGroup n ℂ → Circle) z.proj v = 0 → z.snd v = 0) :
    (momentMap (𝓡 1) Circle
        (reductionMap (Unitary.model (Matrix n n ℂ)) (𝓡 1) detCircle z)).comp
        ((detCircle : unitaryGroup n ℂ →* Circle).groupLieAlgebraMap
          (Unitary.model (Matrix n n ℂ)) (𝓡 1)).toLinearMap =
      momentMap (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ) z :=
  momentMap_reductionMap_comp_groupLieAlgebraMap detCircle
    (contMDiff_detCircle.mdifferentiableAt (by simp)) (fun g q ↦ detCircle.map_mul g q)
    (contMDiff_detCircle.mdifferentiableAt (by simp))
    ((isSubmersion_detCircle.isSubmersionAt _).hasRightInverse_mfderiv (by simp)) hz

end Residual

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

/-! ### The first stage: `T*U(n) //₀ SU(n) ≅ T*U(1)` -/

end TauCeti.Examples.UnitaryCotangentStages

namespace TauCeti.Examples.UnitaryCotangentStages

open CotangentBundle UnitaryGroup

/-- The cotangent lift of the action of `SU(n)` to `T*U(n)`, recorded to shorten instance
searches. -/
local instance instMulActionCotangentBundle {n : Type*} [Fintype n] [DecidableEq n] :
    MulAction (specialUnitaryGroup n ℂ)
      (CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) :=
  CotangentBundle.instMulAction

/-- The cotangent lift of the action of `SU(n)` is free, recorded to shorten instance searches. -/
local instance instIsCancelSMulCotangentBundle {n : Type*} [Fintype n] [DecidableEq n] :
    IsCancelSMul (specialUnitaryGroup n ℂ)
      (CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) :=
  CotangentBundle.instIsCancelSMul

/-- **The first stage of reducing `T*U(n)` by `U(n)` in stages: `T*U(n) //₀ SU(n) ≅ T*U(1)`.**
For a nonempty index type, the reduced space at zero of the cotangent lift of left multiplication
of `SU(n)` on `U(n)`, with the atlas of the Marsden–Weinstein–Meyer theorem, is diffeomorphic to
the cotangent bundle of the circle `U(1)`, through the determinant.

The hypotheses `h` and `hreg` are those of the atlas: they hold by
`TauCeti.Examples.UnitaryCotangentStages.isEquivariantMomentMap_specialUnitaryGroup` and
`TauCeti.Examples.UnitaryCotangentStages.differential_momentMap_specialUnitaryGroup_surjective`. -/
def firstStageDiffeomorph {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (h : (symplecticForm (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).IsEquivariantMomentMap
      (momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)))
    (hreg : ∀ z, momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ) z = 0 →
      Surjective (h.differential z))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ}
    (hm : finrank ℝ (TangentSpace (Unitary.model (Matrix n n ℂ)) (1 : unitaryGroup n ℂ) ×
        (TangentSpace (Unitary.model (Matrix n n ℂ)) (1 : unitaryGroup n ℂ) →L[ℝ] ℝ)) -
      finrank ℝ (GroupLieAlgebra (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)) = m)
    (d : Lie.EmbeddedLieSubgroupData (specialUnitaryGroup.model n ℂ)
      ((Lie.coadjointRepresentation ℝ (specialUnitaryGroup.model n ℂ)
        (specialUnitaryGroup n ℂ)).stabilizer 0) F) :
    haveI := properSMul (IG := specialUnitaryGroup.model n ℂ) (G := specialUnitaryGroup n ℂ)
      (I := Unitary.model (Matrix n n ℂ)) (M := unitaryGroup n ℂ)
    letI := h.orbitRelQuotientChartedSpace 0 hreg hm d
    MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ (specialUnitaryGroup.model n ℂ)
        (specialUnitaryGroup n ℂ)).stabilizer 0) (h.levelSubMulAction 0) ≃ₘ⟮
        𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin m → ℝ)),
        (𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)⟯ CotangentBundle (𝓡 1) Circle :=
  orbitSubmersionReducedSpaceDiffeomorph h hreg hm d isSubmersion_detCircle detCircle_surjective
    fun _ _ ↦ eq_comm.trans detCircle_eq_detCircle_iff

/-- The symplectomorphism `T*U(n) //₀ SU(n) ≅ T*U(1)` sends the orbit of a covector at `q` to a
covector at `det q`. -/
theorem proj_firstStageDiffeomorph_mk {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {h : (symplecticForm (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).IsEquivariantMomentMap
      (momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ))}
    (hreg : ∀ z, momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ) z = 0 →
      Surjective (h.differential z))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ}
    (hm : finrank ℝ (TangentSpace (Unitary.model (Matrix n n ℂ)) (1 : unitaryGroup n ℂ) ×
        (TangentSpace (Unitary.model (Matrix n n ℂ)) (1 : unitaryGroup n ℂ) →L[ℝ] ℝ)) -
      finrank ℝ (GroupLieAlgebra (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)) = m)
    (d : Lie.EmbeddedLieSubgroupData (specialUnitaryGroup.model n ℂ)
      ((Lie.coadjointRepresentation ℝ (specialUnitaryGroup.model n ℂ)
        (specialUnitaryGroup n ℂ)).stabilizer 0) F)
    (z : h.levelSubMulAction 0) :
    haveI := properSMul (IG := specialUnitaryGroup.model n ℂ) (G := specialUnitaryGroup n ℂ)
      (I := Unitary.model (Matrix n n ℂ)) (M := unitaryGroup n ℂ)
    letI := h.orbitRelQuotientChartedSpace 0 hreg hm d
    (firstStageDiffeomorph h hreg hm d (Quotient.mk _ z)).proj =
      detCircle (z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).proj :=
  (congrArg Bundle.TotalSpace.proj (orbitSubmersionReducedSpaceDiffeomorph_mk hreg hm d
    isSubmersion_detCircle detCircle_surjective _ z)).trans (proj_reductionMap _)

/-- **The reduced covector.** The symplectomorphism `T*U(n) //₀ SU(n) ≅ T*U(1)` sends the orbit of
a covector `p` at `q` in the zero level to the covector `p'` at `det q` with `p'(d det_q v) = p(v)`.
-/
theorem firstStageDiffeomorph_mk_snd_apply_mfderiv {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n]
    {h : (symplecticForm (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).IsEquivariantMomentMap
      (momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ))}
    (hreg : ∀ z, momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ) z = 0 →
      Surjective (h.differential z))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ}
    (hm : finrank ℝ (TangentSpace (Unitary.model (Matrix n n ℂ)) (1 : unitaryGroup n ℂ) ×
        (TangentSpace (Unitary.model (Matrix n n ℂ)) (1 : unitaryGroup n ℂ) →L[ℝ] ℝ)) -
      finrank ℝ (GroupLieAlgebra (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)) = m)
    (d : Lie.EmbeddedLieSubgroupData (specialUnitaryGroup.model n ℂ)
      ((Lie.coadjointRepresentation ℝ (specialUnitaryGroup.model n ℂ)
        (specialUnitaryGroup n ℂ)).stabilizer 0) F)
    (z : h.levelSubMulAction 0)
    (v : TangentSpace (Unitary.model (Matrix n n ℂ))
      (z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).proj) :
    haveI := properSMul (IG := specialUnitaryGroup.model n ℂ) (G := specialUnitaryGroup n ℂ)
      (I := Unitary.model (Matrix n n ℂ)) (M := unitaryGroup n ℂ)
    letI := h.orbitRelQuotientChartedSpace 0 hreg hm d
    (firstStageDiffeomorph h hreg hm d (Quotient.mk _ z)).snd
        (mfderiv (Unitary.model (Matrix n n ℂ)) (𝓡 1) detCircle
          (z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).proj v) =
      (z : CotangentBundle (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).snd v :=
  orbitSubmersionReducedSpaceDiffeomorph_mk_snd_apply_mfderiv hreg hm d _ _ _ z v

/-- **`T*U(n) //₀ SU(n) ≅ T*U(1)` is a symplectomorphism.** It pulls the canonical symplectic form
of `T*U(1)` back to the reduced symplectic form `η` of the Marsden–Weinstein–Meyer theorem. -/
theorem mpullback_firstStageDiffeomorph_symplecticForm {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n]
    {h : (symplecticForm (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).IsEquivariantMomentMap
      (momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ))}
    (hreg : ∀ z, momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ) z = 0 →
      Surjective (h.differential z))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ}
    (hm : finrank ℝ (TangentSpace (Unitary.model (Matrix n n ℂ)) (1 : unitaryGroup n ℂ) ×
        (TangentSpace (Unitary.model (Matrix n n ℂ)) (1 : unitaryGroup n ℂ) →L[ℝ] ℝ)) -
      finrank ℝ (GroupLieAlgebra (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)) = m)
    (d : Lie.EmbeddedLieSubgroupData (specialUnitaryGroup.model n ℂ)
      ((Lie.coadjointRepresentation ℝ (specialUnitaryGroup.model n ℂ)
        (specialUnitaryGroup n ℂ)).stabilizer 0) F) :
    haveI := properSMul (IG := specialUnitaryGroup.model n ℂ) (G := specialUnitaryGroup n ℂ)
      (I := Unitary.model (Matrix n n ℂ)) (M := unitaryGroup n ℂ)
    letI := h.levelSubMulActionChartedSpace 0 hreg hm
    letI := h.orbitRelQuotientChartedSpace 0 hreg hm d
    haveI := h.isManifold_levelSubMulAction hreg hm
    haveI := h.isManifold_orbitRelQuotient hreg hm d
    haveI : IsManifold 𝓘(ℝ, Fin m → ℝ) 1 (h.levelSubMulAction 0) := .of_le (n := ∞) (by simp)
    haveI : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin m → ℝ)) 1
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
          (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)).stabilizer 0)
          (h.levelSubMulAction 0)) := .of_le (n := ∞) (by simp)
    ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin m → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
          (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)).stabilizer 0)
          (h.levelSubMulAction 0)),
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ
            (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)).stabilizer 0)
            (h.levelSubMulAction 0)))
          (h.isSubmersion_quotientMk_levelSubMulAction hreg hm d).contMDiff η =
          SmoothForm.mpullback Subtype.val
            (h.isSmoothEmbedding_coe_levelSubMulAction hreg hm).contMDiff
            (symplecticForm (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) →
        SmoothForm.mpullback (firstStageDiffeomorph h hreg hm d)
            (firstStageDiffeomorph h hreg hm d).contMDiff (symplecticForm (𝓡 1) Circle) = η :=
  mpullback_orbitSubmersionReducedSpaceDiffeomorph_symplecticForm hreg hm d _ _ _

/-- **The tautological forms descend compatibly.** Along the orbit projection of the zero level onto
`T*U(n) //₀ SU(n)`, the symplectomorphism with `T*U(1)` pulls the Liouville form of `T*U(1)` back to
the restriction of the Liouville form of `T*U(n)`. -/
theorem mpullback_quotientMk_mpullback_firstStageDiffeomorph_liouvilleForm
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {h : (symplecticForm (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)).IsEquivariantMomentMap
      (momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ))}
    (hreg : ∀ z, momentMap (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ) z = 0 →
      Surjective (h.differential z))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ}
    (hm : finrank ℝ (TangentSpace (Unitary.model (Matrix n n ℂ)) (1 : unitaryGroup n ℂ) ×
        (TangentSpace (Unitary.model (Matrix n n ℂ)) (1 : unitaryGroup n ℂ) →L[ℝ] ℝ)) -
      finrank ℝ (GroupLieAlgebra (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)) = m)
    (d : Lie.EmbeddedLieSubgroupData (specialUnitaryGroup.model n ℂ)
      ((Lie.coadjointRepresentation ℝ (specialUnitaryGroup.model n ℂ)
        (specialUnitaryGroup n ℂ)).stabilizer 0) F) :
    haveI := properSMul (IG := specialUnitaryGroup.model n ℂ) (G := specialUnitaryGroup n ℂ)
      (I := Unitary.model (Matrix n n ℂ)) (M := unitaryGroup n ℂ)
    letI := h.levelSubMulActionChartedSpace 0 hreg hm
    letI := h.orbitRelQuotientChartedSpace 0 hreg hm d
    haveI := h.isManifold_levelSubMulAction hreg hm
    haveI := h.isManifold_orbitRelQuotient hreg hm d
    haveI : IsManifold 𝓘(ℝ, Fin m → ℝ) 1 (h.levelSubMulAction 0) := .of_le (n := ∞) (by simp)
    haveI : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin m → ℝ)) 1
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ
          (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)).stabilizer 0)
          (h.levelSubMulAction 0)) := .of_le (n := ∞) (by simp)
    SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ
          (specialUnitaryGroup.model n ℂ) (specialUnitaryGroup n ℂ)).stabilizer 0)
          (h.levelSubMulAction 0)))
        (h.isSubmersion_quotientMk_levelSubMulAction hreg hm d).contMDiff
        (SmoothForm.mpullback (firstStageDiffeomorph h hreg hm d)
          (firstStageDiffeomorph h hreg hm d).contMDiff (liouvilleForm (𝓡 1) Circle)) =
      SmoothForm.mpullback Subtype.val (h.isSmoothEmbedding_coe_levelSubMulAction hreg hm).contMDiff
        (liouvilleForm (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ)) :=
  mpullback_quotientMk_mpullback_orbitSubmersionReducedSpaceDiffeomorph_liouvilleForm hreg hm d
    _ _ _

/-! ### The second stage and the direct reduction are points -/

/-- **The second stage `T*U(1) //₀ U(1)` is a point**: the reduced space at zero of the cotangent
lift of left multiplication of the circle `U(1)` on itself is nonempty and has at most one point.
For `U(2)`, a lift `Φ` of the reduction map intertwines the residual action of `U(2) ⧸ SU(2)` on
the first stage with this action of `U(1)`, through the determinant
(`TauCeti.Examples.UnitaryCotangentStages.UnitaryTwo.apply_smul_firstStage`). -/
example {h₁ : (symplecticForm (𝓡 1) Circle).IsEquivariantMomentMap (momentMap (𝓡 1) Circle)} :
    Nonempty (MulAction.orbitRel.Quotient
      ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer 0) (h₁.levelSubMulAction 0)) ∧
    Subsingleton (MulAction.orbitRel.Quotient
      ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer 0) (h₁.levelSubMulAction 0)) :=
  ⟨inferInstance, inferInstance⟩

/-- **The direct reduction `T*U(n) //₀ U(n)` is a point**: the reduced space at zero of the
cotangent lift of left multiplication of `U(n)` on itself is nonempty and has at most one
point. -/
example {n : Type*} [Fintype n] [DecidableEq n]
    {h₀ : (symplecticForm (Unitary.model (Matrix n n ℂ))
      (unitaryGroup n ℂ)).IsEquivariantMomentMap
        (momentMap (Unitary.model (Matrix n n ℂ)) (unitaryGroup n ℂ))} :
    Nonempty (MulAction.orbitRel.Quotient
      ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix n n ℂ))
        (unitaryGroup n ℂ)).stabilizer 0) (h₀.levelSubMulAction 0)) ∧
    Subsingleton (MulAction.orbitRel.Quotient
      ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix n n ℂ))
        (unitaryGroup n ℂ)).stabilizer 0) (h₀.levelSubMulAction 0)) :=
  ⟨inferInstance, inferInstance⟩

end TauCeti.Examples.UnitaryCotangentStages

namespace TauCeti.Examples.UnitaryCotangentStages.UnitaryTwo

open CotangentBundle Matrix.UnitaryGroup

attribute [local instance] finrank_real_complex_fact'

/-- The unitary group `U(2)`. -/
abbrev U₂ := Matrix.unitaryGroup (Fin 2) ℂ

/-- The model of `U(2)`. -/
abbrev 𝓤 := Unitary.model (Matrix (Fin 2) (Fin 2) ℂ)

/-- The special unitary group `SU(2)`, the kernel of the determinant of `U(2)`. -/
abbrev SU₂ := MonoidHom.ker (detCircle : U₂ →* Circle)

/-- The cotangent bundle `T*U(2)`. -/
abbrev TU₂ := CotangentBundle 𝓤 U₂

/-- The model space of `U(2)`, its Lie algebra `𝔲(2)`. -/
abbrev 𝔲₂ := LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
  (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) (unitarySubgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ))

/-- The Lie algebra `𝔰𝔲(2)` of `SU(2)`, the model of its closed-subgroup structure. -/
abbrev 𝔰𝔲₂ :=
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓤) SU₂)

/-- `SU(2)` is closed in `U(2)` (`Matrix.UnitaryGroup.isClosed_ker_detCircle`). -/
theorem isClosed_SU₂ : IsClosed (SU₂ : Set U₂) := isClosed_ker_detCircle (n := Fin 2)

/-- The cotangent moment map of left multiplication of `U(2)` on `T*U(2)` is a
coadjoint-equivariant moment map for the canonical symplectic form
(`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap`). -/
theorem isEquivariantMomentMap_TU₂ :
    (symplecticForm 𝓤 U₂).IsEquivariantMomentMap (momentMap 𝓤 U₂) :=
  isEquivariantMomentMap_momentMap (IG := 𝓤) (G := U₂) (I := 𝓤) (M := U₂)

/-! ### Instances -/

-- Elaboration performance: instance searches on `T*U(2)` and on the reduced spaces are expensive,
-- and the stages statements install their instances one after the other, so every structure
-- used below is cached here once.
local instance : T2Space U₂ := inferInstance
local instance : ProperSMul U₂ TU₂ := properSMul (IG := 𝓤) (G := U₂) (I := 𝓤) (M := U₂)
local instance : T2Space TU₂ := t2Space_of_properSMul_of_t1Group (G := U₂)
/-- The charts of `SU(2)` as a closed subgroup of `U(2)`. -/
local instance : ChartedSpace 𝔰𝔲₂ SU₂ :=
  (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓤) isClosed_SU₂).chartedSpace
local instance : LieGroup 𝓘(ℝ, 𝔰𝔲₂) ∞ SU₂ :=
  (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓤) isClosed_SU₂).lieGroup
local instance : IsClosed (SU₂ : Set U₂) := isClosed_SU₂
local instance : ContMDiffSMul 𝓘(ℝ, 𝔰𝔲₂) 𝓤 ∞ SU₂ U₂ :=
  (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓤) isClosed_SU₂).contMDiffSMul
    (I'' := 𝓤) (M := U₂)
local instance : ContMDiffSMul 𝓤 (ModelWithCorners.prod 𝓤 𝓘(ℝ, 𝔲₂ →L[ℝ] ℝ)) ∞ U₂ TU₂ :=
  inferInstance

-- `SU(2)` acts on `T*U(2)` by restricting the action of `U(2)`, as in the stages theorems for a
-- closed subgroup. The cotangent lift of the action of `SU(2)` on `U(2)` is the same action, but
-- it is not definitionally recognisable as such, so the restriction is given priority.
/-- `SU(2)` acts on `T*U(2)` by restricting the action of `U(2)`. -/
local instance (priority := high) : SMul SU₂ TU₂ :=
  Subgroup.instMulActionSubtypeMem.toSMul

local instance : ContMDiffSMul 𝓘(ℝ, 𝔰𝔲₂) (ModelWithCorners.prod 𝓤 𝓘(ℝ, 𝔲₂ →L[ℝ] ℝ)) ∞ SU₂ TU₂ :=
  (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓤) isClosed_SU₂).contMDiffSMul
    (I'' := ModelWithCorners.prod 𝓤 𝓘(ℝ, 𝔲₂ →L[ℝ] ℝ)) (M := TU₂)

/-! ### Dimensions -/

/-- The charts of the homogeneous space `U(2) ⧸ SU(2)`. -/
local instance : ChartedSpace (Subgroup.QuotientModelSpace 𝓤 SU₂) (U₂ ⧸ SU₂) :=
  Subgroup.quotientChartedSpaceOfIsClosed 𝓤 isClosed_SU₂
local instance : IsManifold 𝓘(ℝ, Subgroup.QuotientModelSpace 𝓤 SU₂) ∞ (U₂ ⧸ SU₂) :=
  Subgroup.isManifold_quotientOfIsClosed (I := 𝓤) isClosed_SU₂

/-- The Lie algebra `𝔰𝔲(2)` has dimension `3`. -/
theorem finrank_lieSubalgebraOfSubgroup_specialUnitary : finrank ℝ 𝔰𝔲₂ = 3 := by
  have h := finrank_lieSubalgebraOfSubgroup_ker_detCircle_add_one (n := Fin 2)
  rw [Fintype.card_fin] at h
  dsimp only [𝔰𝔲₂, SU₂, U₂, 𝓤]
  omega

/-! ### The first stage: reduction by `SU(2)` -/

/-- The restricted moment map `μ_SU(2) = μ ∘ dι` of `SU(2)` on `T*U(2)`. -/
abbrev μ₁ : TU₂ → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, 𝔰𝔲₂) SU₂) :=
  fun x : TU₂ ↦ LinearMap.comp (momentMap 𝓤 U₂ x)
  (ContinuousLinearMap.toLinearMap (MonoidHom.groupLieAlgebraMap (Subgroup.subtype SU₂)
    𝓘(ℝ, 𝔰𝔲₂) 𝓤))

/-- The restricted moment map of `SU(2)` is a coadjoint-equivariant moment map. -/
theorem isEquivariantMomentMap_restrict : (symplecticForm 𝓤 U₂).IsEquivariantMomentMap μ₁ :=
  (isEquivariantMomentMap_TU₂).comp_subtype_ofIsClosed isClosed_SU₂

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
abbrev Z₁ := isEquivariantMomentMap_restrict.levelSubMulAction 0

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
  (isEquivariantMomentMap_TU₂).subtypeLevelMulAction isClosed_SU₂
/-- The action of `U(2)` on the first-stage level. -/
local instance (priority := high) : SMul U₂ Z₁ := instMulActionLevel.toSMul
/-- `SU(2)` acts on the first-stage level by restricting the action of `U(2)`. -/
local instance (priority := high) instMulActionLevelSU : MulAction SU₂ Z₁ :=
  Subgroup.instMulActionSubtypeMem
/-- The action of `SU(2)` on the first-stage level. -/
local instance (priority := high) : SMul SU₂ Z₁ := instMulActionLevelSU.toSMul
local instance : ContMDiffSMul 𝓤 𝓘(ℝ, Fin 5 → ℝ) ∞ U₂ Z₁ :=
  (isEquivariantMomentMap_TU₂).contMDiffSMul_subtypeLevelMulAction isClosed_SU₂
    forall_differential_surjective_restrict
    finrank_sub_finrank_specialUnitary
local instance : ProperSMul U₂ Z₁ :=
  (isEquivariantMomentMap_TU₂).properSMul_subtypeLevelMulAction isClosed_SU₂
local instance : IsCancelSMul SU₂ Z₁ :=
  (isEquivariantMomentMap_TU₂).isCancelSMul_subtypeLevelMulAction isClosed_SU₂
    fun z _ ↦ IsCancelSMul.stabilizer_eq_bot z

/-- The first-stage reduced space `Q₁ = Z₁ ⧸ SU(2)`. -/
abbrev Q₁ := MulAction.orbitRel.Quotient SU₂ Z₁

/-- The charts of the first-stage reduced space, those of the stages theorems. -/
local instance : ChartedSpace (ProperSMul.QuotientModelSpace 𝔰𝔲₂ (Fin 5 → ℝ)) Q₁ :=
  Subgroup.orbitRelQuotientChartedSpaceOfIsClosed 𝓤 𝓘(ℝ, Fin 5 → ℝ) Z₁ isClosed_SU₂
local instance : IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace 𝔰𝔲₂ (Fin 5 → ℝ)) ∞ Q₁ :=
  Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := 𝓤) (I' := 𝓘(ℝ, Fin 5 → ℝ)) (M := Z₁)
    isClosed_SU₂

/-- The orbit projection `Z₁ → Q₁` of the first stage is a submersion. -/
theorem isSubmersion_quotientMk_firstStage :
    IsSubmersion 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, ProperSMul.QuotientModelSpace 𝔰𝔲₂ (Fin 5 → ℝ)) ∞
      (Quotient.mk (MulAction.orbitRel SU₂ Z₁)) :=
  Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := 𝓤) (I' := 𝓘(ℝ, Fin 5 → ℝ)) (M := Z₁)
    isClosed_SU₂

/-- The first-stage level is an embedded submanifold of `T*U(2)`. -/
theorem isSmoothEmbedding_coe_firstStageLevel :
    IsSmoothEmbedding 𝓘(ℝ, Fin 5 → ℝ) (ModelWithCorners.prod 𝓤 𝓘(ℝ, 𝔲₂ →L[ℝ] ℝ)) ∞
      (Subtype.val : Z₁ → TU₂) :=
  isEquivariantMomentMap_restrict.isSmoothEmbedding_coe_levelSubMulAction
    forall_differential_surjective_restrict finrank_sub_finrank_specialUnitary

/-! ### The first stage is `T*U(1)` -/

/-- The first-stage level is the zero level of the cotangent moment map of `SU(2)`, acting on
`U(2)` by left multiplication. -/
theorem momentMap_specialUnitary_eq_zero_iff (x : TU₂) :
    momentMap 𝓘(ℝ, 𝔰𝔲₂) SU₂ x = 0 ↔ x ∈ Z₁ := by
  rw [isEquivariantMomentMap_restrict.mem_levelSubMulAction, ← momentMap_comp_groupLieAlgebraMap
    (Subgroup.subtype SU₂) ((Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓤)
      isClosed_SU₂).contMDiff_subtypeVal.mdifferentiableAt (by simp)) (fun _ _ ↦ rfl)]

/-- The fibres of the first-stage orbit projection are the `SU(2)`-orbits, for the cotangent lift
of the action of `SU(2)` on `U(2)`. -/
theorem quotientMk_eq_quotientMk_iff_firstStage (z z' : Z₁) :
    Quotient.mk (MulAction.orbitRel SU₂ Z₁) z = Quotient.mk _ z' ↔
      ∃ k : SU₂, @HSMul.hSMul SU₂ TU₂ TU₂ (@instHSMul _ _ CotangentBundle.instSMul) k z =
        (z' : TU₂) := by
  refine eq_comm.trans (((isEquivariantMomentMap_TU₂).quotientMk_eq_quotientMk_iff_subtypeLevel
    isClosed_SU₂ z' z).trans (exists_congr fun k ↦ ?_))
  rw [subgroup_smul_eq_coe_smul, Subgroup.smul_def]

/-- The first-stage reduced form: a symplectic form on `Q₁` whose pullback to the level is the
restriction of the canonical symplectic form of `T*U(2)`. -/
theorem exists_isSymplectic_mpullback_firstStage :
    ∃ η₁ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace 𝔰𝔲₂ (Fin 5 → ℝ)) Q₁,
      η₁.IsSymplectic ∧
        SmoothForm.mpullback _ isSubmersion_quotientMk_firstStage.contMDiff η₁ =
          SmoothForm.mpullback Subtype.val isSmoothEmbedding_coe_firstStageLevel.contMDiff
            (symplecticForm 𝓤 U₂) :=
  ((isEquivariantMomentMap_TU₂).existsUnique_isSymplectic_mpullback_quotientMk_subtypeLevel
    isClosed_SU₂ isSymplectic_symplecticForm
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
abbrev 𝓠₁ := 𝓘(ℝ, ProperSMul.QuotientModelSpace 𝔰𝔲₂ (Fin 5 → ℝ))

/-- The model of `T*U(1)`. -/
abbrev 𝓣₁ := ModelWithCorners.prod (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)

-- Elaboration performance: the forms and diffeomorphisms below need these manifolds at lower
-- smoothness, which is otherwise searched for at every use; it is cached here.
local instance : IsManifold 𝓣₁ ∞ (CotangentBundle (𝓡 1) Circle) := inferInstance
local instance : IsManifold 𝓣₁ 2 (CotangentBundle (𝓡 1) Circle) := .of_le (n := ∞) (by simp)
local instance : IsManifold 𝓣₁ 1 (CotangentBundle (𝓡 1) Circle) := .of_le (n := ∞) (by simp)
local instance : IsManifold (ModelWithCorners.prod 𝓤 𝓘(ℝ, 𝔲₂ →L[ℝ] ℝ)) 2 TU₂ :=
  .of_le (n := ∞) (by simp)
local instance : IsManifold (ModelWithCorners.prod 𝓤 𝓘(ℝ, 𝔲₂ →L[ℝ] ℝ)) 1 TU₂ :=
  .of_le (n := ∞) (by simp)
local instance : IsManifold 𝓠₁ 2 Q₁ := .of_le (n := ∞) (by simp)
local instance : IsManifold 𝓠₁ 1 Q₁ := .of_le (n := ∞) (by simp)
local instance : IsManifold 𝓘(ℝ, Fin 5 → ℝ) 2 Z₁ := .of_le (n := ∞) (by simp)
local instance : IsManifold 𝓘(ℝ, Fin 5 → ℝ) 1 Z₁ := .of_le (n := ∞) (by simp)

/-- The covectors of the first-stage level vanish on the vertical directions of the determinant. -/
theorem snd_eq_zero_of_mfderiv_detCircle_eq_zero (z : Z₁) (v : TangentSpace 𝓤 (z : TU₂).proj)
    (hv : mfderiv 𝓤 (𝓡 1) (detCircle : U₂ → Circle) (z : TU₂).proj v = 0) :
    (z : TU₂).snd v = 0 :=
  (momentMap_eq_zero_iff_of_ker_eq (ProperSMul.ker_mfderiv_eq_orbitTangent_of_isSubmersion
    𝓘(ℝ, 𝔰𝔲₂) (isSubmersion_detCircle (n := Fin 2))
    (detCircle : U₂ →* Circle).apply_eq_apply_iff_exists_smul_eq _)).1
    ((momentMap_specialUnitary_eq_zero_iff _).2 z.property) v hv

/-- The reduction map along the determinant is smooth on the first-stage level. -/
theorem contMDiff_reductionMap_comp_firstStage :
    ContMDiff 𝓘(ℝ, Fin 5 → ℝ) 𝓣₁ ∞
      (reductionMap 𝓤 (𝓡 1) detCircle ∘ (Subtype.val : Z₁ → TU₂)) :=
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

/-! ### The residual action on the first stage is that of `U(1)` -/

/-- **The residual action on the first stage is the cotangent lift of `U(1)`.** Let
`Φ : Q₁ → T*U(1)` lift the reduction map along the determinant, as the symplectomorphism of
`exists_diffeomorph_comp_quotientMk_firstStage` does. Then `Φ` intertwines the residual action
`[g] • [z] = [g • z]` of `U(2) ⧸ SU(2)` on the first stage `Q₁` with the cotangent lift of left
multiplication of `U(1)` on `T*U(1)`, through the determinant: `Φ ([g] • x) = det g • Φ x`. -/
theorem apply_smul_firstStage {Φ : Q₁ → CotangentBundle (𝓡 1) Circle}
    (hΦ : Φ ∘ Quotient.mk _ = reductionMap 𝓤 (𝓡 1) detCircle ∘ (Subtype.val : Z₁ → TU₂))
    (g : U₂) (x : Q₁) : Φ ((g : U₂ ⧸ SU₂) • x) = detCircle g • Φ x := by
  induction x using Quotient.inductionOn with | h z => ?_
  calc Φ ((g : U₂ ⧸ SU₂) • Quotient.mk _ z) = Φ (Quotient.mk _ (g • z)) :=
      congrArg Φ (MulAction.orbitRel.Quotient.mk_smul_mk _ g z)
    _ = reductionMap 𝓤 (𝓡 1) detCircle ((g • z : Z₁) : TU₂) := congrFun hΦ (g • z)
    _ = detCircle g • reductionMap 𝓤 (𝓡 1) detCircle (z : TU₂) :=
      (congrArg (reductionMap 𝓤 (𝓡 1) detCircle)
        ((isEquivariantMomentMap_TU₂).coe_smul_subtypeLevelMulAction isClosed_SU₂ g z)).trans
        (reductionMap_detCircle_smul g (snd_eq_zero_of_mfderiv_detCircle_eq_zero z))
    _ = detCircle g • Φ (Quotient.mk _ z) := congrArg (detCircle g • ·) (congrFun hΦ z).symm

/-- **The residual moment map on the first stage is that of `U(1)`.** For `Φ : Q₁ → T*U(1)`
lifting the reduction map along the determinant, the cotangent moment map of `U(1)` at `Φ [z]`,
composed with the differential `d det : 𝔲(2) → 𝔲(1)` at the identity, is the cotangent moment map
of `U(2)` at `z`, for every `z` in the first-stage level. This is the equation characterizing the
moment map of the residual action of reduction in stages. -/
theorem momentMap_apply_quotientMk_firstStage_comp {Φ : Q₁ → CotangentBundle (𝓡 1) Circle}
    (hΦ : Φ ∘ Quotient.mk _ = reductionMap 𝓤 (𝓡 1) detCircle ∘ (Subtype.val : Z₁ → TU₂))
    (z : Z₁) :
    (momentMap (𝓡 1) Circle (Φ (Quotient.mk _ z))).comp
        ((detCircle : U₂ →* Circle).groupLieAlgebraMap 𝓤 (𝓡 1)).toLinearMap =
      momentMap 𝓤 U₂ (z : TU₂) := by
  have hΦz : Φ (Quotient.mk _ z) = reductionMap 𝓤 (𝓡 1) detCircle (z : TU₂) := congrFun hΦ z
  rw [hΦz]
  exact momentMap_reductionMap_detCircle_comp_groupLieAlgebraMap
    (snd_eq_zero_of_mfderiv_detCircle_eq_zero z)

/-! ### Reduction in stages for `T*U(2)` -/

/-- The cotangent moment map of left multiplication of `U(1)` on `T*U(1)` is a
coadjoint-equivariant moment map for the canonical symplectic form. -/
private theorem isEquivariantMomentMap_TU₁ :
    (symplecticForm (𝓡 1) Circle).IsEquivariantMomentMap (momentMap (𝓡 1) Circle) :=
  isEquivariantMomentMap_momentMap (IG := 𝓡 1) (G := Circle) (I := 𝓡 1) (M := Circle)

-- Elaboration performance: the action of `U(1)` on `T*U(1)` is otherwise found only after a long
-- search through the actions on total spaces of bundles.
local instance : ContMDiffSMul (𝓡 1) 𝓣₁ ∞ Circle (CotangentBundle (𝓡 1) Circle) := inferInstance

/-- `T*U(2)` has dimension `dim U(2) + 4`, so its level `μ⁻¹(0)` has dimension `8 - 4 = 4`. -/
private theorem finrank_sub_finrank_unitary :
    finrank ℝ (𝔲₂ × (𝔲₂ →L[ℝ] ℝ)) - finrank ℝ (GroupLieAlgebra 𝓤 U₂) = 4 := by
  -- `GroupLieAlgebra 𝓤 U₂` is by definition the model space `𝔲(2)`.
  have hU : finrank ℝ 𝔲₂ = 2 * 2 := finrank_groupLieAlgebra_unitaryGroup (ι := Fin 2)
  have hU' : finrank ℝ (GroupLieAlgebra 𝓤 U₂) = 2 * 2 :=
    finrank_groupLieAlgebra_unitaryGroup (ι := Fin 2)
  rw [finrank_prod, ContinuousLinearMap.dual_finrank_eq]
  omega

/-- `T*U(1)` has dimension `2`, so its level `μ⁻¹(0)` has dimension `2 - 1 = 1`. -/
private theorem finrank_sub_finrank_circle :
    finrank ℝ (EuclideanSpace ℝ (Fin 1) × (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) -
      finrank ℝ (GroupLieAlgebra (𝓡 1) Circle) = 1 := by
  have hC : finrank ℝ (GroupLieAlgebra (𝓡 1) Circle) = 1 := finrank_euclideanSpace_fin
  rw [finrank_prod, ContinuousLinearMap.dual_finrank_eq, finrank_euclideanSpace_fin, hC]

/-- The reduction map along the determinant, from the first-stage level to `T*U(1)`, is a
submersion: it is the orbit projection `Z₁ → Q₁` followed by the diffeomorphism `Q₁ ≅ T*U(1)`. -/
private theorem isSubmersion_reductionMap_comp_firstStage :
    IsSubmersion 𝓘(ℝ, Fin 5 → ℝ) 𝓣₁ ∞
      (reductionMap 𝓤 (𝓡 1) detCircle ∘ (Subtype.val : Z₁ → TU₂)) := by
  obtain ⟨Φ, hΦ, -⟩ := exists_diffeomorph_comp_quotientMk_firstStage
  rw [← hΦ]
  exact isSubmersion_quotientMk_firstStage.diffeomorph_comp Φ (by simp)

-- `SU(2)` acts on `T*U(2)` by restricting the action of `U(2)`, as for the `SMul` above: the
-- stages theorem takes the action as an instance, and its smoothness instance is stated for the
-- restriction.
/-- `SU(2)` acts on `T*U(2)` by restricting the action of `U(2)`. -/
local instance (priority := high) : MulAction SU₂ TU₂ := Subgroup.instMulActionSubtypeMem

/-- The reduction map along the determinant from the first-stage level onto `T*U(1)`. -/
private abbrev π₁ : Z₁ → CotangentBundle (𝓡 1) Circle :=
  reductionMap 𝓤 (𝓡 1) detCircle ∘ (Subtype.val : Z₁ → TU₂)

/-- The reduction map along the determinant is onto `T*U(1)`. -/
private theorem surjective_reductionMap_comp_firstStage : Surjective π₁ := by
  obtain ⟨Φ, hΦ, -⟩ := exists_diffeomorph_comp_quotientMk_firstStage
  dsimp only [π₁]
  exact hΦ ▸ Φ.surjective.comp Quotient.mk_surjective

/-- The fibres of the reduction map along the determinant on the first-stage level are the
`SU(2)`-orbits. -/
private theorem reductionMap_comp_firstStage_eq_iff (z z' : Z₁) :
    π₁ z = π₁ z' ↔ ∃ k : SU₂, k • (z' : TU₂) = z := by
  obtain ⟨Φ, hΦ, -⟩ := exists_diffeomorph_comp_quotientMk_firstStage
  dsimp only [π₁]
  rw [← hΦ, Function.comp_apply, Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]
  exact (isEquivariantMomentMap_TU₂).quotientMk_eq_quotientMk_iff_subtypeLevel isClosed_SU₂ z z'

/-- The reduction map along the determinant intertwines the actions through the determinant. -/
private theorem reductionMap_comp_firstStage_smul (g : U₂) (z z' : Z₁)
    (h : (z' : TU₂) = g • (z : TU₂)) : π₁ z' = detCircle g • π₁ z := by
  dsimp only [π₁]
  rw [Function.comp_apply, Function.comp_apply, h]
  exact reductionMap_detCircle_smul g (snd_eq_zero_of_mfderiv_detCircle_eq_zero z)

open SmoothTwoForm.IsEquivariantMomentMap in
/-- **Reduction in stages for `T*U(2)`.** Reducing `T*U(2)` first by the normal subgroup `SU(2)` at
zero, presented by the reduction map along the determinant onto `T*U(1)` with its residual action
and moment map of `U(1)`, and then `T*U(1)` by `U(1)` at zero, onto a point, agrees with the
direct reduction by `U(2)` at zero, onto a point: these presentations satisfy every hypothesis of
the normal-subgroup stages theorem for `SU(2) →ι U(2) →det U(1)`
(`IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range`). Both
zero levels, of `U(1)` on `T*U(1)` and of `U(2)` on `T*U(2)`, are single orbits on which the
canonical forms restrict to zero, so the forms on the two points are zero. -/
example : ∃ Φ : PUnit.{1} ≃ₘ⟮𝓘(ℝ, PUnit.{1}), 𝓘(ℝ, PUnit.{1})⟯ PUnit.{1},
    SmoothForm.mpullback Φ Φ.contMDiff (0 : SmoothTwoForm 𝓘(ℝ, PUnit.{1}) PUnit.{1}) = 0 := by
  obtain ⟨Φ, -, hΦ⟩ := exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range
    isEquivariantMomentMap_TU₂
    ((Lie.EmbeddedLieSubgroupData.ofIsClosed
      (I := 𝓤) isClosed_SU₂).contMDiff_subtypeVal.mdifferentiableAt (by simp))
    (fun _ _ ↦ rfl) (detCircle_surjective (n := Fin 2))
    (surjective_groupLieAlgebraMap_detCircle (n := Fin 2))
    (range_groupLieAlgebraMap_subtype_ker_detCircle (n := Fin 2)).ge
    forall_differential_surjective_restrict finrank_sub_finrank_specialUnitary
    finrank_sub_finrank_unitary isEquivariantMomentMap_TU₁
    (fun y _ ↦ differential_momentMap_surjective isEquivariantMomentMap_TU₁ y)
    finrank_sub_finrank_circle surjective_reductionMap_comp_firstStage
    reductionMap_comp_firstStage_eq_iff reductionMap_comp_firstStage_smul
    (fun z ↦ momentMap_reductionMap_detCircle_comp_groupLieAlgebraMap
      (snd_eq_zero_of_mfderiv_detCircle_eq_zero z))
    (fun _ ↦ ⟨Classical.arbitrary _, rfl⟩)
    (fun y y' ↦ ⟨fun _ ↦ exists_smul_eq_of_stabilizer_eq_top
      (Representation.stabilizer_zero _) y y', fun _ ↦ rfl⟩)
    (fun _ ↦ ⟨Classical.arbitrary _, rfl⟩)
    (fun z z' ↦ ⟨fun _ ↦ exists_smul_eq_of_stabilizer_eq_top
      (Representation.stabilizer_zero _) z z', fun _ ↦ rfl⟩)
    isSubmersion_reductionMap_comp_firstStage (isSubmersion_levelSubMulAction_punit _ _ _)
    (isSubmersion_levelSubMulAction_punit _ _ _)
    mpullback_reductionMap_comp_firstStage_symplecticForm
    (by rw [map_zero, mpullback_coe_levelSubMulAction_zero_symplecticForm_eq_zero])
    (by rw [map_zero, mpullback_coe_levelSubMulAction_zero_symplecticForm_eq_zero])
  exact ⟨Φ, hΦ⟩

end TauCeti.Examples.UnitaryCotangentStages.UnitaryTwo
