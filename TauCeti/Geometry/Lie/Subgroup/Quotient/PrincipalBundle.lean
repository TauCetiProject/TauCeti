/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Quotient.RightTranslation
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient
public import TauCeti.Geometry.Manifold.FiberBundle.Pullback.Basic
/-!
# The principal bundle of a homogeneous space

For a closed subgroup `K` of a finite-dimensional real Lie group `G`, the projection
`G → G ⧸ K` is a smooth principal `K`-bundle. The fibres are the orbits of the free proper
action `k • g = g k⁻¹`, using `ProperSMul.orbitRelFiberBundle`.

* `Subgroup.orbitRelQuotientDiffeomorphRightTranslation` identifies the base with `G ⧸ K`
  with its canonical charts `Subgroup.quotientChartedSpaceOfIsClosed`.
* `Subgroup.principalBundle_rightTranslationFiber` and
  `Subgroup.contMDiffFiberBundle_rightTranslationFiber` give the principal and smooth bundle
  structures for `Subgroup.rightTranslationFiberBundle`.
* `Subgroup.rightTranslationFiberDiffeomorph` identifies the total space with `G` over the
  coset projection, carrying the principal action to right multiplication.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Theorem 21.17
  (the smooth structure on the homogeneous space).
-/

public section

noncomputable section

open Bundle Function Manifold TauCeti
open scoped ContDiff Manifold

namespace Subgroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] (K : Subgroup G) (I : ModelWithCorners ℝ E H) [I.Boundaryless] [LieGroup I ∞ G]

local notation "IK" => 𝓘(ℝ, LieSubalgebra.toSubmodule (Lie.lieSubalgebraOfSubgroup (I := I) K))
local notation "IQ" => 𝓘(ℝ, K.QuotientModelSpace I)
local notation "Q" => MulAction.orbitRel.Quotient K K.RightTranslation
local notation "F" => orbitRelFiber K K.RightTranslation

variable (hK : IsClosed (K : Set G))

local notation "cosetCharts" => quotientChartedSpaceOfIsClosed I hK
local notation "subgroupData" => Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK

/-- Supplies the ambient Hausdorff and topological group instances, the closedness witness, and
the embedded Lie subgroup charts, Lie group structure and smooth left action on `G`. -/
private abbrev withClosedSubgroup {α : Sort*}
    (f : [T2Space G] → [IsTopologicalGroup G] → [IsClosed (K : Set G)] →
      letI := (subgroupData).chartedSpace
      [LieGroup IK ∞ K] → [ContMDiffSMul IK I ∞ K G] → α) : α :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  letI : IsClosed (K : Set G) := hK
  @f _ _ hK (subgroupData).lieGroup ((subgroupData).contMDiffSMul (I'' := I) (M := G))

local notation "orbitCharts" => K.orbitRelQuotientChartedSpaceRightTranslation I hK

/-- The bundle of right-translation orbits for the closed-subgroup manifold structure on `K`. -/
@[instance_reducible]
def rightTranslationFiberBundle : FiberBundle K F := withClosedSubgroup K I hK (by
  intros
  letI := (subgroupData).chartedSpace
  exact ProperSMul.orbitRelFiberBundle IK K I K.RightTranslation)

/-- The right-translation orbit bundle is principal for the right action of `K`. -/
theorem principalBundle_rightTranslationFiber :
    letI := K.rightTranslationFiberBundle I hK
    PrincipalBundle K F := withClosedSubgroup K I hK (by
  intros
  let _ := (subgroupData).chartedSpace
  exact ProperSMul.principalBundle_orbitRelFiber)

/-- The right-translation orbit bundle has smooth transition maps for the quotient charts. -/
theorem contMDiffFiberBundle_rightTranslationFiber :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (subgroupData).chartedSpace
    letI := orbitCharts
    letI := K.rightTranslationFiberBundle I hK
    ContMDiffFiberBundle ∞ K F IQ IK := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : IsClosed (K : Set G) := hK
  let _ := (subgroupData).chartedSpace
  let _ := (subgroupData).lieGroup
  let _ := (subgroupData).contMDiffSMul (I'' := I) (M := G)
  let _ := orbitCharts
  let _ := K.rightTranslationFiberBundle I hK
  exact ProperSMul.contMDiffFiberBundle_orbitRelFiber
    (I := IK) (G := K) (I' := I) (M := K.RightTranslation)

/-- The total space of the right-translation orbit bundle is diffeomorphic to `G`. -/
def rightTranslationFiberDiffeomorph :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (subgroupData).chartedSpace
    letI := orbitCharts
    letI := K.rightTranslationFiberBundle I hK
    ManifoldTotalSpace K F ≃ₘ^∞⟮ModelWithCorners.prod IQ IK, I⟯ G := by
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  letI : IsClosed (K : Set G) := hK
  letI := (subgroupData).chartedSpace
  letI := (subgroupData).lieGroup
  letI := (subgroupData).contMDiffSMul (I'' := I) (M := G)
  letI := orbitCharts
  letI := K.rightTranslationFiberBundle I hK
  exact (ProperSMul.orbitRelFiberDiffeomorph IK K I K.RightTranslation).trans
    (RightTranslation.toAmbientDiffeomorph (I := I) K ∞)

private theorem rightTranslationFiberDiffeomorph_apply_orbit (x : ManifoldTotalSpace K F) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    letI : IsClosed (K : Set G) := hK
    letI := (subgroupData).chartedSpace
    letI := (subgroupData).lieGroup
    letI := (subgroupData).contMDiffSMul (I'' := I) (M := G)
    K.rightTranslationFiberDiffeomorph I hK x =
      K.toRightTranslation.symm
        (ProperSMul.orbitRelFiberDiffeomorph IK K I K.RightTranslation x) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : IsClosed (K : Set G) := hK
  let _ := (subgroupData).chartedSpace
  let _ := (subgroupData).lieGroup
  let _ := (subgroupData).contMDiffSMul (I'' := I) (M := G)
  let _ := orbitCharts
  let _ := K.rightTranslationFiberBundle I hK
  rw [rightTranslationFiberDiffeomorph, Diffeomorph.coe_trans, comp_apply,
    RightTranslation.coe_toAmbientDiffeomorph]

/-- The total-space diffeomorphism sends an orbit fibre point to its underlying element of `G`. -/
@[simp]
theorem rightTranslationFiberDiffeomorph_apply
    (x : ManifoldTotalSpace K F) :
    K.rightTranslationFiberDiffeomorph I hK x = K.toRightTranslation.symm
      ((LeftToRightAction.equiv K K.RightTranslation).symm
        ((ManifoldTotalSpace.homeomorph K F).symm x).snd.val) := withClosedSubgroup K I hK (by
  intros
  let _ := (subgroupData).chartedSpace
  let _ := orbitCharts
  let _ := K.rightTranslationFiberBundle I hK
  rw [rightTranslationFiberDiffeomorph_apply_orbit, ProperSMul.orbitRelFiberDiffeomorph_apply])

/-- Passing to the coset of the total-space image agrees with the bundle projection. -/
theorem quotientMk_rightTranslationFiberDiffeomorph
    (x : ManifoldTotalSpace K F) :
    (K.rightTranslationFiberDiffeomorph I hK x : G ⧸ K) =
      K.orbitRelQuotientDiffeomorphRightTranslation I hK
        ((ManifoldTotalSpace.homeomorph K F).symm x).proj := withClosedSubgroup K I hK (by
  intros
  let _ := (subgroupData).chartedSpace
  let _ := orbitCharts
  let _ := K.rightTranslationFiberBundle I hK
  let _ := cosetCharts
  rw [← ProperSMul.quotientMk_orbitRelFiberDiffeomorph (I := IK) (I' := I) x,
    orbitRelQuotientDiffeomorphRightTranslation_mk, rightTranslationFiberDiffeomorph_apply_orbit])

/-- Under the total-space diffeomorphism the principal action is right multiplication. -/
theorem rightTranslationFiberDiffeomorph_op_smul
    (k : K) (x : ManifoldTotalSpace K F) :
    K.rightTranslationFiberDiffeomorph I hK (MulOpposite.op k • x) =
      K.rightTranslationFiberDiffeomorph I hK x * k := withClosedSubgroup K I hK (by
  intros
  let _ := (subgroupData).chartedSpace
  let _ := orbitCharts
  let _ := K.rightTranslationFiberBundle I hK
  rw [rightTranslationFiberDiffeomorph_apply_orbit, rightTranslationFiberDiffeomorph_apply_orbit,
    ProperSMul.orbitRelFiberDiffeomorph_op_smul, RightTranslation.toRightTranslation_symm_smul]
  simp)

/-- The inverse total-space diffeomorphism regards `g` as a point of its right-translation orbit. -/
@[simp]
theorem rightTranslationFiberDiffeomorph_symm_apply (g : G) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (subgroupData).chartedSpace
    letI := orbitCharts
    letI := K.rightTranslationFiberBundle I hK
    (K.rightTranslationFiberDiffeomorph I hK).symm g =
      ManifoldTotalSpace.homeomorph K F
        ⟨Quotient.mk _ (K.toRightTranslation g),
          ⟨LeftToRightAction.equiv K K.RightTranslation (K.toRightTranslation g),
            orbitRelFiber.proj_equiv (K.toRightTranslation g)⟩⟩ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : IsClosed (K : Set G) := hK
  let _ := (subgroupData).chartedSpace
  let _ := (subgroupData).lieGroup
  let _ := (subgroupData).contMDiffSMul (I'' := I) (M := G)
  let _ := orbitCharts
  let _ := K.rightTranslationFiberBundle I hK
  rw [rightTranslationFiberDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans,
    comp_apply, RightTranslation.coe_toAmbientDiffeomorph_symm,
    ProperSMul.orbitRelFiberDiffeomorph_symm_apply]

local notation "baseComparison" => K.orbitRelQuotientDiffeomorphRightTranslation I hK
local notation "baseMap" => Diffeomorph.toContMDiffMap (Diffeomorph.symm baseComparison)

/-- The right-translation orbit fibres pulled back to the canonical coset space. -/
abbrev rightTranslationCosetFiber : G ⧸ K → Type _ :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI := orbitCharts
  letI := cosetCharts
  (baseMap : G ⧸ K → Q) *ᵖ F

local notation "CF" => K.rightTranslationCosetFiber I hK
private instance orbitFiberNonempty (q : Q) : Nonempty (F q) :=
  Quotient.inductionOn q fun x ↦
    ⟨⟨LeftToRightAction.equiv K K.RightTranslation x, orbitRelFiber.proj_equiv x⟩⟩

/-- The canonical coset bundle is the pullback of the right-translation orbit bundle. -/
@[instance_reducible]
def rightTranslationCosetFiberBundle : FiberBundle K CF :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI := orbitCharts
  letI := cosetCharts
  letI := K.rightTranslationFiberBundle I hK
  FiberBundle.pullback (E := F) baseMap

local notation "cosetBundle" => K.rightTranslationCosetFiberBundle I hK

/-- Over the canonical coset space, the pullback of the orbit bundle is principal. -/
theorem principalBundle_rightTranslationCosetFiber :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitCharts
    letI := cosetCharts
    letI := K.rightTranslationFiberBundle I hK
    letI := cosetBundle
    PrincipalBundle K CF := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (subgroupData).chartedSpace
  let _ := orbitCharts
  let _ := cosetCharts
  let _ := K.rightTranslationFiberBundle I hK
  let _ := principalBundle_rightTranslationFiber K I hK
  exact PrincipalBundle.pullback baseMap

/-- Over the canonical coset space, the pullback of the orbit bundle has smooth transition maps. -/
theorem contMDiffFiberBundle_rightTranslationCosetFiber :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (subgroupData).chartedSpace
    letI := orbitCharts
    letI := cosetCharts
    letI := K.rightTranslationFiberBundle I hK
    letI := cosetBundle
    ContMDiffFiberBundle ∞ K CF IQ IK := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (subgroupData).chartedSpace
  let _ := orbitCharts
  let _ := cosetCharts
  let _ := K.rightTranslationFiberBundle I hK
  let _ := contMDiffFiberBundle_rightTranslationFiber K I hK
  exact ContMDiffFiberBundle.pullback ∞ IQ IK baseMap

/-- The canonical lift of the inverse base comparison identifies the two total spaces. -/
private def rightTranslationCosetFiberLift :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (subgroupData).chartedSpace
    letI := orbitCharts
    letI := cosetCharts
    letI := K.rightTranslationFiberBundle I hK
    letI := cosetBundle
    ManifoldTotalSpace K CF ≃ₘ^∞⟮ModelWithCorners.prod IQ IK, ModelWithCorners.prod IQ IK⟯
      ManifoldTotalSpace K F := by
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI := (subgroupData).chartedSpace
  letI := orbitCharts
  letI := cosetCharts
  letI := K.rightTranslationFiberBundle I hK
  letI := cosetBundle
  letI := contMDiffFiberBundle_rightTranslationFiber K I hK
  let p := ManifoldTotalSpace.homeomorph K CF
  let q := ManifoldTotalSpace.homeomorph K F
  let lift : TotalSpace K CF → TotalSpace K F := Bundle.Pullback.lift baseMap
  have hb : Bijective lift := by
    constructor
    · rintro ⟨a, x⟩ ⟨b, y⟩ h
      have hab : a = b := (baseComparison).symm.injective (congrArg TotalSpace.proj h)
      subst b
      have hlift : TotalSpace.mk' K (baseMap a) x = TotalSpace.mk' K (baseMap a) y := h
      have hxy := TotalSpace.mk_inj.mp hlift
      exact TotalSpace.mk_inj.mpr hxy
    · rintro ⟨b, y⟩
      obtain ⟨a, rfl⟩ := (baseComparison).symm.surjective b
      exact ⟨⟨a, y⟩, rfl⟩
  let e := (p.symm.toEquiv.trans (Equiv.ofBijective lift hb)).trans q.toEquiv
  have he (z : ManifoldTotalSpace K CF) : e z = q (lift (p.symm z)) := rfl
  refine ⟨e, ManifoldTotalSpace.contMDiff_pullbackLift ∞ IK baseMap
    (baseComparison).symm.contMDiff, ?_⟩
  have hl (z : ManifoldTotalSpace K F) : lift (p.symm (e.symm z)) = q.symm z := by
    apply q.injective
    rw [← he, e.apply_symm_apply, q.apply_symm_apply]
  have hp (z : ManifoldTotalSpace K F) :
      (p.symm (e.symm z)).proj = baseComparison (q.symm z).proj := by
    apply (baseComparison).symm.injective
    exact (congrArg TotalSpace.proj (hl z)).trans ((baseComparison).symm_apply_apply _).symm
  have hc : ContMDiff (ModelWithCorners.prod IQ IK) (ModelWithCorners.prod IQ IK) ∞
      (fun z ↦ p (p.symm (e.symm z))) := by
    refine (ManifoldTotalSpace.contMDiff_pullback_iff baseMap
      (baseComparison).symm.contMDiff).2 ⟨?_, ?_⟩
    · exact ((baseComparison).contMDiff.comp
        (ManifoldTotalSpace.contMDiff_proj ∞ K F IQ IK)).congr fun z ↦ hp z
    · exact contMDiff_id.congr fun z ↦ (congrArg q (hl z)).trans (q.apply_symm_apply z)
  exact hc.congr fun z ↦ (p.apply_symm_apply (e.symm z)).symm

/-- The coset total-space lift acts by the canonical pullback lift. -/
@[simp]
private theorem rightTranslationCosetFiberLift_apply (x : ManifoldTotalSpace K CF) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (subgroupData).chartedSpace
    letI := orbitCharts
    letI := cosetCharts
    letI := K.rightTranslationFiberBundle I hK
    letI := cosetBundle
    rightTranslationCosetFiberLift K I hK x =
      ManifoldTotalSpace.homeomorph K F
        (Pullback.lift baseMap
          ((ManifoldTotalSpace.homeomorph K CF).symm x)) :=
  rfl

/-- The total space of the bundle over the canonical coset space is diffeomorphic to `G`. -/
def rightTranslationCosetFiberDiffeomorph :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (subgroupData).chartedSpace
    letI := orbitCharts
    letI := cosetCharts
    letI := K.rightTranslationFiberBundle I hK
    letI := cosetBundle
    ManifoldTotalSpace K CF ≃ₘ^∞⟮ModelWithCorners.prod IQ IK, I⟯ G := by
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI := (subgroupData).chartedSpace
  letI := orbitCharts
  letI := cosetCharts
  letI := K.rightTranslationFiberBundle I hK
  letI := cosetBundle
  exact (rightTranslationCosetFiberLift K I hK).trans (K.rightTranslationFiberDiffeomorph I hK)

/-- The coset-bundle total-space diffeomorphism covers the quotient projection `G → G ⧸ K`. -/
theorem quotientMk_rightTranslationCosetFiberDiffeomorph (x : ManifoldTotalSpace K CF) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitCharts
    letI := cosetCharts
    letI := K.rightTranslationFiberBundle I hK
    letI := cosetBundle
    (K.rightTranslationCosetFiberDiffeomorph I hK x : G ⧸ K) =
      ((ManifoldTotalSpace.homeomorph K CF).symm x).proj := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (subgroupData).chartedSpace
  let _ := orbitCharts
  let _ := cosetCharts
  let _ := K.rightTranslationFiberBundle I hK
  let _ := cosetBundle
  rw [rightTranslationCosetFiberDiffeomorph, Diffeomorph.coe_trans, comp_apply,
    quotientMk_rightTranslationFiberDiffeomorph, rightTranslationCosetFiberLift_apply,
    Homeomorph.symm_apply_apply]
  exact (baseComparison).apply_symm_apply _

/-- The canonical coset-bundle diffeomorphism carries the principal right action to
right multiplication in `G`. -/
theorem rightTranslationCosetFiberDiffeomorph_op_smul
    (k : K) (x : ManifoldTotalSpace K CF) :
    K.rightTranslationCosetFiberDiffeomorph I hK (MulOpposite.op k • x) =
      K.rightTranslationCosetFiberDiffeomorph I hK x * k := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := (subgroupData).chartedSpace
  let _ := orbitCharts
  let _ := cosetCharts
  let _ := K.rightTranslationFiberBundle I hK
  let _ := cosetBundle
  simp only [rightTranslationCosetFiberDiffeomorph, Diffeomorph.coe_trans, comp_apply,
    rightTranslationCosetFiberLift_apply]
  rw [ManifoldTotalSpace.pullbackLift_smul (E := F) baseMap (MulOpposite.op k) x,
    rightTranslationFiberDiffeomorph_op_smul]

end Subgroup
