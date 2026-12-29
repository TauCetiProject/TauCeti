/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.CStarAlgebra.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
public import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
public import TauCeti.Geometry.Lie.Submersion
public import TauCeti.Geometry.Lie.Subgroup.Unitary.UnitaryGroup
public import TauCeti.Geometry.Manifold.Instances.Unitary
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
public import TauCeti.Topology.Algebra.ProperAction.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Submersion
import TauCeti.GroupTheory.Coset.Fiber

/-!
# The quotient `U(n) ⧸ SU(n)` is the circle group

The special unitary group `SU(n)` is the kernel of the determinant
`Matrix.UnitaryGroup.detCircle : U(n) →* Circle` of the unitary group
`U(n) = Matrix.unitaryGroup n ℂ`
(`Matrix.UnitaryGroup.mem_ker_detCircle_iff_mem_specialUnitaryGroup`).
It is a closed normal subgroup, so `U(n) ⧸ SU(n)` is a Lie group, with the charts of
`Subgroup.quotientChartedSpaceOfIsClosed` and the structure of
`Subgroup.lieGroup_quotientOfIsClosed`, where `U(n)` carries its native Lie group structure as the
unitary group of the matrices with the `ℓ²` operator norm. This file identifies it with the circle.

* **The determinant as a smooth homomorphism.** The determinant `U(n) → U(1)` is a smooth
  homomorphism (`Matrix.UnitaryGroup.detCircleSmoothHom`). For an index `i`, the diagonal matrices
  `diag(1, …, z, …, 1)` with `z` in position `i` form a smooth homomorphism `U(1) → U(n)`
  (`Matrix.UnitaryGroup.diagonalCircleSmoothHom`), built from the diagonal torus
  `TauCeti.unitaryTorusHom`, whose composite with the determinant is the identity
  (`Matrix.UnitaryGroup.detCircleSmoothHom_comp_diagonalCircleSmoothHom`). So for a nonempty index
  type the Lie map of the determinant is surjective
  (`Matrix.UnitaryGroup.surjective_lieMap_detCircleSmoothHom`); with the surjectivity of the
  determinant these are the hypotheses of the first isomorphism theorem for Lie groups
  (`Subgroup.quotientKerDiffeomorph`).
* **The group.** For a nonempty index type, the determinant descends to a diffeomorphism of Lie
  groups from `U(n) ⧸ SU(n)` onto the circle `Circle`, with its Lie group structure as the unit
  sphere of `ℂ` (`Matrix.UnitaryGroup.quotientKerDetCircleDiffeomorph`). The determinant is onto
  the circle (`Matrix.UnitaryGroup.detCircle_surjective`) and `U(n)` is compact, so the first
  isomorphism theorem for topological groups (`ContinuousMulEquiv.quotientKerEquivOfSurjective`)
  makes the induced map an isomorphism of topological groups, which is smooth in both directions
  by automatic smoothness of continuous homomorphisms of Lie groups
  (`ContinuousMulEquiv.toDiffeomorph`). Composed with the projection it is the determinant, so the
  projection `U(n) → U(n) ⧸ SU(n) ≅ U(1)` is `det`.
* **The Lie algebra.** The differential at the identity of the determinant of `U(n)`, read in `ℂ`,
  is the trace: under the identification `TauCeti.unitaryLieAlgebraEquiv` of the Lie algebra of
  `U(n)` with the skew-Hermitian matrices `𝔲(n)`, it sends `X` to `trace X`
  (`Matrix.UnitaryGroup.mfderiv_coe_detCircle_one`), an imaginary number
  (`TauCeti.re_trace_coe_unitaryLieAlgebra`). This is Jacobi's formula at the identity. So the
  kernel of this differential consists of the trace-free skew-Hermitian matrices, `𝔰𝔲(n)`, and
  the real weight `ξ ↦ Im (ι_* (d det ξ))` of the determinant, as a continuous character
  (`ContinuousMonoidHom.groupLieAlgebraWeight`), sends `X` to `Im (trace X)`
  (`Matrix.UnitaryGroup.groupLieAlgebraWeight_ofClass_detCircleSmoothHom`).

* **The determinant as an orbit projection.** `SU(n)` acts on `U(n)` by left multiplication,
  smoothly, freely and properly, and the fibres of the determinant are its orbits
  (`Matrix.UnitaryGroup.detCircle_eq_detCircle_iff`). For a nonempty index type the determinant is
  a surjective submersion (`Matrix.UnitaryGroup.isSubmersion_detCircle`, by
  `ContMDiffMonoidMorphism.isSubmersion_of_surjective_lieMap`), so it presents `U(1)` as the orbit
  space `SU(n) \ U(n)`.

* **The kernel of the determinant as a closed subgroup.** The kernel `SU(n)` of the determinant,
  with its closed-subgroup Lie group structure, has dimension `n² - 1`
  (`Matrix.UnitaryGroup.finrank_lieSubalgebraOfSubgroup_ker_detCircle_add_one`): acting on `U(n)`
  by left multiplication, its orbits are the fibres of the determinant
  (`MonoidHom.apply_eq_apply_iff_exists_smul_eq`), so the dimension count for an orbit projection
  (`ProperSMul.finrank_eq_add_of_isSubmersion`) gives `dim U(n) = dim U(1) + dim SU(n)`.

These identify the residual group `U(n) ⧸ SU(n)`, acting on spaces reduced by `SU(n)`, with the
circle, through the determinant.

## Main declarations

All declarations are in the namespace `Matrix.UnitaryGroup`.

* `detCircleSmoothHom`: the determinant `U(n) → U(1)` as a smooth homomorphism.
* `diagonalCircleSmoothHom`: the section `z ↦ diag(1, …, z, …, 1)` of the determinant.
* `surjective_lieMap_detCircleSmoothHom`: for nonempty `n` the Lie map of the determinant is
  surjective.
* `detCircle_eq_detCircle_iff`, `isSubmersion_detCircle`: the determinant is a surjective
  submersion whose fibres are the orbits of `SU(n)` acting by left multiplication.
* `quotientKerDetCircleDiffeomorph`: the diffeomorphism of Lie groups `U(n) ⧸ SU(n) ≃ U(1)`.
* `coe_quotientKerDetCircleDiffeomorph`: its underlying map is the isomorphism of topological
  groups `ContinuousMulEquiv.quotientKerEquivOfSurjective detCircle`, so it is a group isomorphism.
* `quotientKerDetCircleDiffeomorph_mk`, `quotientKerDetCircleDiffeomorph_symm_detCircle`: it sends
  the class of `U` to `det U`.
* `mfderiv_coe_detCircle_one`: the differential of the determinant at the identity is the trace.
* `groupLieAlgebraWeight_ofClass_detCircleSmoothHom`: the real weight of the determinant is the
  imaginary part of the trace.
* `finrank_lieSubalgebraOfSubgroup_ker_detCircle_add_one`: the kernel `SU(n)` of the determinant
  has dimension `n² - 1`.
* `surjective_groupLieAlgebraMap_detCircle`, `range_groupLieAlgebraMap_subtype_ker_detCircle`: the
  Lie algebra sequence `0 → 𝔰𝔲(n) → 𝔲(n) → 𝔲(1) → 0` of the inclusion and the determinant is
  exact at `𝔲(n)` and at `𝔲(1)`.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222 (2015),
  Sections 1.3, 3.3 and 3.4 (the groups `U(n)` and `SU(n)` and their Lie algebras).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 21
  (quotients of Lie groups by closed normal subgroups).
-/

public section

noncomputable section

open Function Manifold
open scoped Matrix.Norms.L2Operator ContDiff

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField finrank_real_complex_fact'

namespace Matrix.UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The determinant as a smooth homomorphism -/

/-- The determinant `U(n) → U(1)` is smooth. -/
theorem contMDiff_detCircle :
    ContMDiff (Unitary.model (Matrix n n ℂ)) (𝓡 1) ∞ (detCircle : unitaryGroup n ℂ → Circle) := by
  have hdet : ContDiff ℝ ∞ (fun A : Matrix n n ℂ ↦ A.det) :=
    ContDiff.matrix_det fun i j ↦ (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff
  have hmem (U : unitaryGroup n ℂ) : (U : Matrix n n ℂ).det ∈ Metric.sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.2 (CStarRing.norm_of_mem_unitary (det_of_mem_unitary U.property))
  exact ((hdet.contMDiff.comp Unitary.contMDiff_val).codRestrict_sphere hmem).congr fun U ↦
    Circle.ext (coe_detCircle U)

/-- The determinant `U(n) → U(1)` is smooth for every Lie group structure on `U(n)`. -/
theorem contMDiff_detCircle_of_lieGroup
    {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU] [FiniteDimensional ℝ EU]
    {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
    [ChartedSpace HU (unitaryGroup n ℂ)] [LieGroup IU ∞ (unitaryGroup n ℂ)] :
    ContMDiff IU (𝓡 1) ∞ (detCircle : unitaryGroup n ℂ → Circle) :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom detCircle contMDiff_detCircle.continuous

/-- **The determinant of `U(n)` as a smooth homomorphism** to the circle `U(1)`. -/
def detCircleSmoothHom :
    ContMDiffMonoidMorphism (Unitary.model (Matrix n n ℂ)) (𝓡 1) ∞ (unitaryGroup n ℂ) Circle where
  toMonoidHom := detCircle
  contMDiff_toFun := contMDiff_detCircle

@[simp]
theorem coe_detCircleSmoothHom :
    ⇑(detCircleSmoothHom : ContMDiffMonoidMorphism (Unitary.model (Matrix n n ℂ)) (𝓡 1) ∞
      (unitaryGroup n ℂ) Circle) = detCircle :=
  (rfl)

@[simp]
theorem toMonoidHom_detCircleSmoothHom :
    (detCircleSmoothHom : ContMDiffMonoidMorphism (Unitary.model (Matrix n n ℂ)) (𝓡 1) ∞
      (unitaryGroup n ℂ) Circle).toMonoidHom = detCircle :=
  (rfl)

/-! ### A smooth section of the determinant -/

/-- The section `z ↦ diag(1, …, z, …, 1)` of the determinant, with `z` in position `i`, is
smooth. -/
theorem contMDiff_unitaryTorusHom_mulSingle (i : n) :
    ContMDiff (𝓡 1) (Unitary.model (Matrix n n ℂ)) ∞
      (fun z : Circle ↦ TauCeti.unitaryTorusHom n (Pi.mulSingle i z)) := by
  rw [Unitary.contMDiff_iff]
  -- `Pi.mulSingle i = Function.update 1 i` by definition, and `diagonal` is linear.
  have h : ContDiff ℝ ∞ (fun w : ℂ ↦ diagonal (Pi.mulSingle i w)) :=
    (diagonalLinearMap n ℝ ℂ).toContinuousLinearMap.contDiff.comp
      (contDiff_update ∞ (1 : n → ℂ) i)
  refine (h.contMDiff.comp (contMDiff_coe_sphere.of_le le_top)).congr fun z : Circle ↦ ?_
  rw [TauCeti.coe_unitaryTorusHom]
  congr 1
  funext j
  exact Pi.apply_mulSingle (fun _ ↦ ((↑) : Circle → ℂ)) (fun _ ↦ Circle.coe_one) i z j

/-- **A section of the determinant of `U(n)`**: the diagonal matrix `diag(1, …, z, …, 1)` with
`z ∈ U(1)` in position `i`, a point of the diagonal torus `TauCeti.unitaryTorusHom`, as a smooth
homomorphism. -/
def diagonalCircleSmoothHom (i : n) :
    ContMDiffMonoidMorphism (𝓡 1) (Unitary.model (Matrix n n ℂ)) ∞ Circle (unitaryGroup n ℂ) where
  toMonoidHom := (TauCeti.unitaryTorusHom n).comp (MonoidHom.mulSingle (fun _ ↦ Circle) i)
  contMDiff_toFun := contMDiff_unitaryTorusHom_mulSingle i

@[simp]
theorem coe_diagonalCircleSmoothHom (i : n) :
    ⇑(diagonalCircleSmoothHom i) = fun z ↦ TauCeti.unitaryTorusHom n (Pi.mulSingle i z) :=
  (rfl)

/-- The determinant composed with its section is the identity of `U(1)`. -/
@[simp]
theorem detCircleSmoothHom_comp_diagonalCircleSmoothHom (i : n) :
    detCircleSmoothHom.comp (diagonalCircleSmoothHom i) = ContMDiffMonoidMorphism.id :=
  DFunLike.ext _ _ fun z ↦ by simp

/-- **The Lie map of the determinant of `U(n)` is surjective** for a nonempty index type: the Lie
map of the section `z ↦ diag(1, …, z, …, 1)` is a right inverse. -/
theorem surjective_lieMap_detCircleSmoothHom [Nonempty n] :
    Surjective (lieMap (detCircleSmoothHom :
      ContMDiffMonoidMorphism (Unitary.model (Matrix n n ℂ)) (𝓡 1) ∞ (unitaryGroup n ℂ) Circle)) :=
  fun X ↦ ⟨lieMap (diagonalCircleSmoothHom (Classical.arbitrary n)) X, by
    rw [← LieHom.comp_apply, ← lieMap_comp, detCircleSmoothHom_comp_diagonalCircleSmoothHom,
      lieMap_id, one_apply_eq_self]⟩

/-! ### The determinant as an orbit projection -/

section Orbit

/-- `SU(n)` acts on `U(n)` by left multiplication. -/
instance instMulActionSpecialUnitaryGroup :
    MulAction (specialUnitaryGroup n ℂ) (unitaryGroup n ℂ) :=
  MulAction.compHom _ (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup)

/-- `SU(n)` acts on `U(n)` by left multiplication. -/
theorem specialUnitaryGroup_smul_def (k : specialUnitaryGroup n ℂ) (g : unitaryGroup n ℂ) :
    k • g = Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup k * g :=
  (rfl)

/-- The matrix of `k • g` for `SU(n)` acting on `U(n)` by left multiplication is `k * g`. -/
@[simp]
theorem coe_specialUnitaryGroup_smul (k : specialUnitaryGroup n ℂ) (g : unitaryGroup n ℂ) :
    ((k • g : unitaryGroup n ℂ) : Matrix n n ℂ) = (k : Matrix n n ℂ) * g :=
  (rfl)

/-- The action of `SU(n)` on `U(n)` by left multiplication is smooth. -/
instance instContMDiffSMulSpecialUnitaryGroup : ContMDiffSMul (specialUnitaryGroup.model n ℂ)
    (Unitary.model (Matrix n n ℂ)) ∞ (specialUnitaryGroup n ℂ) (unitaryGroup n ℂ) :=
  MulAction.contMDiffSMul_compHom (f := Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup)
    specialUnitaryGroup.isSmoothEmbedding_inclusion_unitaryGroup.contMDiff

/-- `SU(n)` acts on `U(n)` by smooth maps. -/
instance instContMDiffConstSMulSpecialUnitaryGroup :
    ContMDiffConstSMul (Unitary.model (Matrix n n ℂ)) ∞ (specialUnitaryGroup n ℂ)
      (unitaryGroup n ℂ) :=
  ContMDiffSMul.contMDiffConstSMul (specialUnitaryGroup.model n ℂ)

/-- The compact group `SU(n)` acts properly on `U(n)`. -/
instance instProperSMulSpecialUnitaryGroup :
    ProperSMul (specialUnitaryGroup n ℂ) (unitaryGroup n ℂ) :=
  have : ContinuousSMul (specialUnitaryGroup n ℂ) (unitaryGroup n ℂ) :=
    ⟨(ContMDiffSMul.contMDiff_smul (I := specialUnitaryGroup.model n ℂ)
      (I' := Unitary.model (Matrix n n ℂ)) (n := ∞)).continuous⟩
  TauCeti.properSMul_of_compactSpace _ _

/-- `SU(n)` acts freely on `U(n)`. -/
instance instIsCancelSMulSpecialUnitaryGroup :
    IsCancelSMul (specialUnitaryGroup n ℂ) (unitaryGroup n ℂ) where
  left_cancel' k g g' h := by simpa only [specialUnitaryGroup_smul_def, mul_right_inj] using h
  right_cancel' k k' g h := by
    simp only [specialUnitaryGroup_smul_def, mul_left_inj] at h
    exact Submonoid.inclusion_injective _ h

/-- **The fibres of the determinant are the `SU(n)`-orbits**: two unitary matrices have the same
determinant exactly when they differ by left multiplication by an element of `SU(n)`. -/
theorem detCircle_eq_detCircle_iff {g g' : unitaryGroup n ℂ} :
    detCircle g = detCircle g' ↔ ∃ k : specialUnitaryGroup n ℂ, k • g = g' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hu : g' * g⁻¹ ∈ (detCircle : unitaryGroup n ℂ →* Circle).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ← h, mul_inv_cancel]
    refine ⟨⟨((g' * g⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ),
      mem_ker_detCircle_iff_mem_specialUnitaryGroup.1 hu⟩, ?_⟩
    ext : 1
    rw [coe_specialUnitaryGroup_smul, Subtype.coe_mk, ← Submonoid.coe_mul, inv_mul_cancel_right]
  · rintro ⟨k, rfl⟩
    have hk : detCircle (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup k) = 1 :=
      mem_ker_detCircle_iff_mem_specialUnitaryGroup.2 k.property
    rw [specialUnitaryGroup_smul_def, map_mul, hk, one_mul]

/-- **The determinant `U(n) → U(1)` is a submersion** for a nonempty index type: it is a surjective
homomorphism of Lie groups with surjective Lie map. With
`Matrix.UnitaryGroup.detCircle_eq_detCircle_iff` it presents `U(1)` as the orbit space of `SU(n)`
acting on `U(n)`. -/
theorem isSubmersion_detCircle [Nonempty n] :
    IsSubmersion (Unitary.model (Matrix n n ℂ)) (𝓡 1) ∞
      (detCircle : unitaryGroup n ℂ → Circle) := by
  simpa using detCircleSmoothHom.isSubmersion_of_surjective_lieMap
    surjective_lieMap_detCircleSmoothHom

end Orbit

/-! ### The quotient Lie group -/

section Quotient

variable [Nonempty n]

/-- **`U(n) ⧸ SU(n)` is diffeomorphic to `U(1)` as a Lie group.** For a nonempty index type, the
determinant descends to a diffeomorphism from the quotient Lie group of the unitary group by the
special unitary group, the kernel of the determinant, onto the circle. Its underlying map is the
isomorphism of topological groups induced by the determinant
(`coe_quotientKerDetCircleDiffeomorph`), so it is also a group isomorphism. -/
def quotientKerDetCircleDiffeomorph :
    letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix n n ℂ))
      (isClosed_ker_detCircle (n := n))
    (unitaryGroup n ℂ ⧸ (detCircle : unitaryGroup n ℂ →* Circle).ker) ≃ₘ⟮𝓘(ℝ,
      Subgroup.QuotientModelSpace (Unitary.model (Matrix n n ℂ))
        (detCircle : unitaryGroup n ℂ →* Circle).ker), 𝓡 1⟯ Circle :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))
  haveI := Subgroup.lieGroup_quotientOfIsClosed (I := Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))
  (ContinuousMulEquiv.quotientKerEquivOfSurjective detCircle
    (continuous_detCircle.isClosedMap.isStrictMap continuous_detCircle)
    detCircle_surjective).toDiffeomorph _ _

/-- The diffeomorphism `U(n) ⧸ SU(n) ≃ U(1)` is the isomorphism of topological groups induced by
the determinant; in particular it is multiplicative. -/
theorem coe_quotientKerDetCircleDiffeomorph :
    ⇑(quotientKerDetCircleDiffeomorph (n := n)) =
      ContinuousMulEquiv.quotientKerEquivOfSurjective detCircle
        (continuous_detCircle.isClosedMap.isStrictMap continuous_detCircle)
        detCircle_surjective :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))
  haveI := Subgroup.lieGroup_quotientOfIsClosed (I := Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))
  ContinuousMulEquiv.coe_toDiffeomorph _

/-- The diffeomorphism `U(n) ⧸ SU(n) ≃ U(1)` sends the class of `U` to its determinant. -/
theorem quotientKerDetCircleDiffeomorph_mk (U : unitaryGroup n ℂ) :
    quotientKerDetCircleDiffeomorph (n := n)
        (U : unitaryGroup n ℂ ⧸ (detCircle : unitaryGroup n ℂ →* Circle).ker) =
      detCircle U := by
  rw [coe_quotientKerDetCircleDiffeomorph,
    ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk]

/-- The inverse of the diffeomorphism `U(n) ⧸ SU(n) ≃ U(1)` sends `det U` to the class of `U`. -/
theorem quotientKerDetCircleDiffeomorph_symm_detCircle (U : unitaryGroup n ℂ) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix n n ℂ))
      (isClosed_ker_detCircle (n := n))
    (quotientKerDetCircleDiffeomorph (n := n)).symm (detCircle U) =
      (U : unitaryGroup n ℂ ⧸ (detCircle : unitaryGroup n ℂ →* Circle).ker) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))
  (congrArg _ (quotientKerDetCircleDiffeomorph_mk U).symm).trans
    (Diffeomorph.symm_apply_apply _ _)

/-- **The dimension of `SU(n)`.** The Lie algebra of the kernel `SU(n)` of the determinant has
dimension `n² - 1`: the determinant `U(n) → U(1)` is a submersion whose fibres are the orbits of
`SU(n)`, so `dim U(n) = dim U(1) + dim SU(n)`, and `U(n)` has dimension `n²`. -/
theorem finrank_lieSubalgebraOfSubgroup_ker_detCircle_add_one :
    Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix n n ℂ))
      (detCircle : unitaryGroup n ℂ →* Circle).ker).toSubmodule + 1 =
        Fintype.card n * Fintype.card n := by
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := Unitary.model (Matrix n n ℂ))
    (isClosed_ker_detCircle (n := n))
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (I'' := Unitary.model (Matrix n n ℂ)) (M := unitaryGroup n ℂ)
  have : IsClosed ((detCircle : unitaryGroup n ℂ →* Circle).ker : Set (unitaryGroup n ℂ)) :=
    isClosed_ker_detCircle
  have h := ProperSMul.finrank_eq_add_of_isSubmersion
    (I := 𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix n n ℂ))
      (detCircle : unitaryGroup n ℂ →* Circle).ker).toSubmodule))
    isSubmersion_detCircle
    (detCircle : unitaryGroup n ℂ →* Circle).apply_eq_apply_iff_exists_smul_eq
  rw [finrank_euclideanSpace_fin] at h
  -- `GroupLieAlgebra I G` is by definition the tangent space `TangentSpace I 1`, which is the
  -- model space of `I`: for `U(n)`, the Lie algebra `𝔲(n)`, of dimension `n²`.
  have hU : Module.finrank ℝ (LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix n n ℂ)) (unitarySubgroup (Matrix n n ℂ)ˣ))) =
        Fintype.card n * Fintype.card n :=
    TauCeti.finrank_groupLieAlgebra_unitaryGroup (ι := n) (IU := Unitary.model (Matrix n n ℂ))
  omega

/-- **The differential of the determinant at the identity is surjective**, onto the Lie algebra
`𝔲(1)` of the circle: the determinant is a submersion. -/
theorem surjective_groupLieAlgebraMap_detCircle :
    Surjective ((detCircle : unitaryGroup n ℂ →* Circle).groupLieAlgebraMap
      (Unitary.model (Matrix n n ℂ)) (𝓡 1)) := fun v ↦
  (isSubmersion_detCircle.surjective_mfderiv (by simp) 1 v).imp fun _ h ↦ by
    rwa [MonoidHom.groupLieAlgebraMap_apply]

/-- **The Lie algebra sequence `0 → 𝔰𝔲(n) → 𝔲(n) → 𝔲(1) → 0` is exact in the middle.** The image
of the differential of the inclusion of `SU(n)`, the kernel of the determinant with its
closed-subgroup structure, is the kernel of the differential of the determinant at the identity.
This is the case of the determinant in
`Subgroup.ker_groupLieAlgebraMap_eq_range_groupLieAlgebraMap_subtype`, as the determinant is onto
with surjective Lie map. -/
theorem range_groupLieAlgebraMap_subtype_ker_detCircle :
    letI := (TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := Unitary.model (Matrix n n ℂ))
      (isClosed_ker_detCircle (n := n))).chartedSpace
    LinearMap.range (((detCircle : unitaryGroup n ℂ →* Circle).ker.subtype).groupLieAlgebraMap
        𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix n n ℂ))
          (detCircle : unitaryGroup n ℂ →* Circle).ker).toSubmodule)
        (Unitary.model (Matrix n n ℂ))).toLinearMap =
      LinearMap.ker ((detCircle : unitaryGroup n ℂ →* Circle).groupLieAlgebraMap
        (Unitary.model (Matrix n n ℂ)) (𝓡 1)).toLinearMap :=
  (Subgroup.ker_groupLieAlgebraMap_eq_range_groupLieAlgebraMap_subtype detCircleSmoothHom rfl
    detCircle_surjective surjective_lieMap_detCircleSmoothHom _).symm

end Quotient

/-! ### The differential of the determinant -/

/-- **The differential of the determinant of `U(n)` at the identity is the trace.** Under the
identification `TauCeti.unitaryLieAlgebraEquiv` of the Lie algebra of `U(n)` with the
skew-Hermitian matrices `𝔲(n)`, the differential at `1` of `U ↦ det U ∈ ℂ` sends `X` to
`trace X`. -/
theorem mfderiv_coe_detCircle_one
    (ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))) :
    mfderiv (Unitary.model (Matrix n n ℂ)) 𝓘(ℝ, ℂ) (fun U : unitaryGroup n ℂ ↦ (detCircle U : ℂ)) 1
        ξ = trace (TauCeti.unitaryLieAlgebraEquiv n ξ : Matrix n n ℂ) := by
  -- Jacobi's formula `d det_1 = trace`, proved for the operator norm. Derivatives only see the
  -- topology of the matrices, which the `ℓ²` operator norm shares, so it transfers unchanged.
  have hdet : HasFDerivAt (det : Matrix n n ℂ → ℂ) ((traceCLM n ℂ ℂ).restrictScalars ℝ) 1 :=
    .of_isLittleOTVS ((hasFDerivAt_det_one (n := n) (𝕜 := ℂ)).restrictScalars ℝ).isLittleOTVS
  have hcomp : (fun U : unitaryGroup n ℂ ↦ (detCircle U : ℂ)) =
      (det : Matrix n n ℂ → ℂ) ∘ Subtype.val := funext coe_detCircle
  have hdet' : MDifferentiableAt 𝓘(ℝ, Matrix n n ℂ) 𝓘(ℝ, ℂ) (det : Matrix n n ℂ → ℂ)
      ((1 : unitary (Matrix n n ℂ)) : Matrix n n ℂ) :=
    hdet.differentiableAt.mdifferentiableAt
  rw [hcomp, mfderiv_comp _ hdet' ((Unitary.contMDiff_val (R := Matrix n n ℂ)).mdifferentiableAt
      (by simp)),
    TauCeti.coe_unitaryLieAlgebraEquiv_apply, mfderiv_eq_fderiv]
  simp only [OneMemClass.coe_one, hdet.fderiv]
  -- The tangent spaces of the matrices are the matrices: both sides are the trace of the same
  -- matrix, up to the identity casts `NormedSpace.fromTangentSpace` and `tangentSpaceCastModel`.
  exact traceCLM_apply (n := n) (A := ℂ) ℂ _

/-- **The real weight of the determinant is the imaginary part of the trace.** Under the
identification `TauCeti.unitaryLieAlgebraEquiv` of the Lie algebra of `U(n)` with the
skew-Hermitian matrices `𝔲(n)`, the real weight `ξ ↦ Im (ι_* (d det ξ))` of the determinant
`U(n) → U(1)` (`ContinuousMonoidHom.groupLieAlgebraWeight`) sends `X` to `Im (trace X)`. As
`trace X` is imaginary, this is the trace read as a real number. -/
@[simp]
theorem groupLieAlgebraWeight_ofClass_detCircleSmoothHom
    (ξ : GroupLieAlgebra (Unitary.model (Matrix n n ℂ)) (unitary (Matrix n n ℂ))) :
    (ContinuousMonoidHom.ofClass (detCircleSmoothHom (n := n))).groupLieAlgebraWeight
        (Unitary.model (Matrix n n ℂ)) ξ =
      (trace (TauCeti.unitaryLieAlgebraEquiv n ξ : Matrix n n ℂ)).im := by
  -- The circle-valued determinant read in `ℂ` is the inclusion `Circle → ℂ` after `detCircle`.
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) 1 :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hdet : MDifferentiableAt (Unitary.model (Matrix n n ℂ)) (𝓡 1)
      (detCircle : unitaryGroup n ℂ → Circle) 1 :=
    contMDiff_detCircle.mdifferentiableAt (by simp)
  have hχ : ((ContinuousMonoidHom.ofClass (detCircleSmoothHom (n := n)) :
      unitaryGroup n ℂ →ₜ* Circle) : unitaryGroup n ℂ →* Circle) = detCircle :=
    MonoidHom.ext fun _ ↦ by simp
  rw [ContinuousMonoidHom.groupLieAlgebraWeight_apply, TauCeti.imCircleLieAlgebra_apply,
    MonoidHom.groupLieAlgebraMap_apply, hχ,
    ← mvfderiv_comp_apply_of_eq (1 : unitaryGroup n ℂ) hcoe hdet (map_one _),
    ← mfderiv_coe_detCircle_one]
  -- `mvfderiv` of a map into `ℂ` is its `mfderiv`, read through the identity cast
  -- `NormedSpace.fromTangentSpace`; the composite is `U ↦ (detCircle U : ℂ)`.
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    Function.comp_def]

end Matrix.UnitaryGroup
