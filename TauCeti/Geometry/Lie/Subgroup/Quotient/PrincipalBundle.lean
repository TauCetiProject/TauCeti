/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Submersion.Basic

/-!
# A Lie group is a principal bundle over its homogeneous spaces

Let `K` be a closed subgroup of a finite-dimensional real Lie group `G` with boundaryless model. The
homogeneous space `G ⧸ K` is a smooth manifold for which the projection `π : G → G ⧸ K` is a
submersion (`Subgroup.isSubmersion_quotientMk`). This file proves that `π` is a smooth principal
`K`-bundle, for the right action `g · k = g k` of `K` on `G`
(`Subgroup.rightMulAction`) and the closed-subgroup structure of `K`
(`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`).

The right action is free, and its orbits are the cosets `g K`, the fibres of `π`. The orbit map
`k ↦ g k` is an immersion whose differential at `1` has image `ker dπ_g`
(`Subgroup.ker_mfderiv_quotientMk`). So the criterion
`TauCeti.PrincipalBundle.fiberBundleOfSubmersion` for a free submersion applies. As the vertical
directions are already known, no countability hypothesis on `G` or `K` is needed.

The bundle is presented by its total space `G`: the fibre over `x` is the coset `x` as a subspace of
`G`, and the charted total space is diffeomorphic to `G` by `⟨x, g⟩ ↦ g`
(`Subgroup.quotientTotalSpaceDiffeomorph`).

## Main definitions

* `Subgroup.rightMulAction`, `Subgroup.rightMulActionFiber`: the right action `g · k = g k` of a
  subgroup on the ambient group and on each coset.
* `Subgroup.quotientFiberBundle`: the cosets of `K` as a fibre bundle over `G ⧸ K` with model
  fibre `K`.
* `Subgroup.quotientTotalSpaceDiffeomorph`: the diffeomorphism from its charted total space onto
  `G`.

## Main results

* `Subgroup.principalBundle_quotient`: the cosets form a principal `K`-bundle.
* `Subgroup.contMDiffFiberBundle_quotient`: this principal bundle is smooth.
* `Subgroup.quotientTotalSpaceDiffeomorph_apply`,
  `Subgroup.quotientMk_quotientTotalSpaceDiffeomorph`,
  `Subgroup.quotientTotalSpaceDiffeomorph_op_smul`: the diffeomorphism is `⟨x, g⟩ ↦ g`, lies over
  `G ⧸ K`, and is equivariant.
* `Subgroup.coe_division_quotient`: the division map of the bundle is `(g, h) ↦ g⁻¹ h`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.5.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Theorem 21.17 (homogeneous spaces).
-/

public section

noncomputable section

open Function Manifold MulOpposite TauCeti
open scoped ContDiff Manifold

namespace Subgroup

section Algebra

variable {G : Type*} [Group G] (K : Subgroup G)

/-- The right action `g · k = g k` of a subgroup `K` on the ambient group, written as an action of
`Kᵐᵒᵖ`. It is not a global instance. -/
@[instance_reducible]
def rightMulAction : MulAction Kᵐᵒᵖ G :=
  MulAction.compHom G K.subtype.op

attribute [local instance] rightMulAction

/-- The right action of `k : K` on `G` is right multiplication by `k`. -/
@[simp]
theorem rightMulAction_op_smul (k : K) (g : G) : op k • g = g * k :=
  (rfl)

variable {K}

/-- Two elements of `G` have the same coset in `G ⧸ K` exactly when they are in one orbit of the
right action of `K`. -/
theorem quotientMk_eq_iff_exists_op_smul {g h : G} :
    (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk h ↔ ∃ k : K, op k • g = h := by
  simp only [rightMulAction_op_smul]
  rw [QuotientGroup.eq]
  exact ⟨fun hgh ↦ ⟨⟨_, hgh⟩, mul_inv_cancel_left g h⟩,
    fun ⟨k, hk⟩ ↦ by simp [← hk]⟩

/-- The right action of `K` on `G` is free. -/
theorem eq_one_of_op_smul_eq (g : G) (k : K) (h : op k • g = g) : k = 1 := by
  simpa using h

variable (K) in
/-- The right action of `K` on the cosets, the fibres of `G → G ⧸ K`. -/
@[instance_reducible]
def rightMulActionFiber (x : G ⧸ K) :
    MulAction Kᵐᵒᵖ (MapFiber (QuotientGroup.mk : G → G ⧸ K) x) :=
  MapFiber.mulAction (PrincipalBundle.apply_smul_eq_of_orbit_eq_fiber
    fun _ _ ↦ quotientMk_eq_iff_exists_op_smul) x

end Algebra

attribute [local instance] rightMulAction rightMulActionFiber

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G}

/-- The right action of a closed subgroup on `G` is smooth, for its closed-subgroup structure. -/
theorem contMDiff_op_smul_of_isClosed (hK : IsClosed (K : Set G)) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK).chartedSpace
    ContMDiff (I.prod 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)) I ∞
      fun q : G × K ↦ op q.2 • q.1 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  let _ := d.chartedSpace
  simp only [rightMulAction_op_smul]
  exact contMDiff_fst.mul (d.contMDiff_subtypeVal.comp contMDiff_snd)

/-- The orbit maps of the right action of a closed subgroup have injective differential at `1`. -/
private theorem injective_mfderiv_op_smul_one (hK : IsClosed (K : Set G)) (g : G) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK).chartedSpace
    Injective (mfderiv 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I
      (fun k : K ↦ op k • g) 1) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  let _ := d.chartedSpace
  -- The type of the differential depends on the map, so replace the map as a variable.
  suffices ∀ f : K → G, f = (fun k : K ↦ g * k) →
      Injective (mfderiv 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I f 1) from
    this _ (funext fun k ↦ rightMulAction_op_smul K k g)
  rintro _ rfl
  exact d.injective_mfderiv_mul_left_subtypeVal g 1

/-- The vertical directions of `G → G ⧸ K` are the differentials of the orbit maps of the right
action. -/
private theorem ker_mfderiv_quotientMk_le (hK : IsClosed (K : Set G)) (g : G) :
    letI := quotientChartedSpaceOfIsClosed I hK
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK).chartedSpace
    (mfderiv I 𝓘(ℝ, QuotientModelSpace I K) (QuotientGroup.mk : G → G ⧸ K) g).ker ≤
      (mfderiv 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I
        (fun k : K ↦ op k • g) 1).range :=
  -- `op k • g` is `g * k`; `TangentSpace I (g * 1)` and `TangentSpace I g` are the model space.
  (ker_mfderiv_quotientMk hK g).le

variable (I) in
/-- **The cosets of a closed subgroup as a fibre bundle** over the homogeneous space `G ⧸ K`, with
model fibre `K`. The fibre over `x` is the coset `x` with its subspace topology. -/
@[instance_reducible]
def quotientFiberBundle (hK : IsClosed (K : Set G)) :
    FiberBundle K (MapFiber (QuotientGroup.mk : G → G ⧸ K)) :=
  letI := quotientChartedSpaceOfIsClosed I hK
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  letI := d.chartedSpace
  haveI := d.lieGroup
  haveI := isManifold_quotientOfIsClosed (I := I) hK
  PrincipalBundle.fiberBundleOfSubmersion (n := ∞) (by simp) (contMDiff_op_smul_of_isClosed hK)
    (isSubmersion_quotientMk hK) QuotientGroup.mk_surjective eq_one_of_op_smul_eq
    (fun _ _ ↦ quotientMk_eq_iff_exists_op_smul)
    (injective_mfderiv_op_smul_one (I := I) hK) (ker_mfderiv_quotientMk_le hK)

/-- **`G → G ⧸ K` is a principal `K`-bundle** for the right action `g · k = g k`. -/
theorem principalBundle_quotient (hK : IsClosed (K : Set G)) :
    letI := quotientFiberBundle I hK
    PrincipalBundle K (MapFiber (QuotientGroup.mk : G → G ⧸ K)) := by
  let _ := quotientChartedSpaceOfIsClosed I hK
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  let _ := d.chartedSpace
  have := d.lieGroup
  have := isManifold_quotientOfIsClosed (I := I) hK
  exact PrincipalBundle.principalBundleOfSubmersion (n := ∞) (by simp)
    (contMDiff_op_smul_of_isClosed hK) (isSubmersion_quotientMk hK) QuotientGroup.mk_surjective
    eq_one_of_op_smul_eq (fun _ _ ↦ quotientMk_eq_iff_exists_op_smul)
    (injective_mfderiv_op_smul_one (I := I) hK) (ker_mfderiv_quotientMk_le hK)

/-- **The principal bundle `G → G ⧸ K` is smooth**, for the closed-subgroup structure of `K` and the
charts of the homogeneous space. -/
theorem contMDiffFiberBundle_quotient (hK : IsClosed (K : Set G)) :
    letI := quotientChartedSpaceOfIsClosed I hK
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK).chartedSpace
    letI := quotientFiberBundle I hK
    ContMDiffFiberBundle ∞ K (MapFiber (QuotientGroup.mk : G → G ⧸ K))
      𝓘(ℝ, QuotientModelSpace I K)
      𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) := by
  let _ := quotientChartedSpaceOfIsClosed I hK
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  let _ := d.chartedSpace
  have := d.lieGroup
  have := isManifold_quotientOfIsClosed (I := I) hK
  exact PrincipalBundle.contMDiffFiberBundleOfSubmersion (n := ∞) (by simp)
    (contMDiff_op_smul_of_isClosed hK) (isSubmersion_quotientMk hK) QuotientGroup.mk_surjective
    eq_one_of_op_smul_eq (fun _ _ ↦ quotientMk_eq_iff_exists_op_smul)
    (injective_mfderiv_op_smul_one (I := I) hK) (ker_mfderiv_quotientMk_le hK)

variable (I) in
/-- **The principal bundle `G → G ⧸ K` is presented by `G`**: its charted total space is
diffeomorphic to `G` by `⟨x, g⟩ ↦ g`. -/
def quotientTotalSpaceDiffeomorph (hK : IsClosed (K : Set G)) :
    letI := quotientChartedSpaceOfIsClosed I hK
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK).chartedSpace
    letI := quotientFiberBundle I hK
    ManifoldTotalSpace K (MapFiber (QuotientGroup.mk : G → G ⧸ K)) ≃ₘ^∞⟮
      𝓘(ℝ, QuotientModelSpace I K).prod
        𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule), I⟯ G :=
  letI := quotientChartedSpaceOfIsClosed I hK
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  letI := d.chartedSpace
  haveI := d.lieGroup
  haveI := isManifold_quotientOfIsClosed (I := I) hK
  PrincipalBundle.diffeomorphManifoldTotalSpaceOfSubmersion (n := ∞) (by simp)
    (contMDiff_op_smul_of_isClosed hK) (isSubmersion_quotientMk hK) QuotientGroup.mk_surjective
    eq_one_of_op_smul_eq (fun _ _ ↦ quotientMk_eq_iff_exists_op_smul)
    (injective_mfderiv_op_smul_one (I := I) hK) (ker_mfderiv_quotientMk_le hK)

/-- The diffeomorphism `quotientTotalSpaceDiffeomorph` sends a point of the coset `x` to itself, as
an element of `G`. -/
@[simp]
theorem quotientTotalSpaceDiffeomorph_apply (hK : IsClosed (K : Set G))
    (y : ManifoldTotalSpace K (MapFiber (QuotientGroup.mk : G → G ⧸ K))) :
    letI := quotientFiberBundle I hK
    quotientTotalSpaceDiffeomorph I hK y =
      ((ManifoldTotalSpace.homeomorph K (MapFiber (QuotientGroup.mk : G → G ⧸ K))).symm
        y).snd.val :=
  letI := quotientChartedSpaceOfIsClosed I hK
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  letI := d.chartedSpace
  haveI := d.lieGroup
  haveI := isManifold_quotientOfIsClosed (I := I) hK
  PrincipalBundle.diffeomorphManifoldTotalSpaceOfSubmersion_apply _ _ _ _ _ _ _ _ y

/-- The inverse of `quotientTotalSpaceDiffeomorph` sends `g` to itself, as a point of its coset. -/
@[simp]
theorem quotientTotalSpaceDiffeomorph_symm_apply (hK : IsClosed (K : Set G)) (g : G) :
    letI := quotientChartedSpaceOfIsClosed I hK
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK).chartedSpace
    letI := quotientFiberBundle I hK
    (quotientTotalSpaceDiffeomorph I hK).symm g =
      ManifoldTotalSpace.homeomorph K (MapFiber (QuotientGroup.mk : G → G ⧸ K))
        ⟨QuotientGroup.mk g, ⟨g, rfl⟩⟩ :=
  letI := quotientChartedSpaceOfIsClosed I hK
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  letI := d.chartedSpace
  haveI := d.lieGroup
  haveI := isManifold_quotientOfIsClosed (I := I) hK
  PrincipalBundle.diffeomorphManifoldTotalSpaceOfSubmersion_symm_apply _ _ _ _ _ _ _ _ g

/-- The diffeomorphism `quotientTotalSpaceDiffeomorph` lies over `G ⧸ K`: it carries the bundle
projection to the projection `G → G ⧸ K`. -/
theorem quotientMk_quotientTotalSpaceDiffeomorph (hK : IsClosed (K : Set G))
    (y : ManifoldTotalSpace K (MapFiber (QuotientGroup.mk : G → G ⧸ K))) :
    letI := quotientFiberBundle I hK
    (QuotientGroup.mk (quotientTotalSpaceDiffeomorph I hK y) : G ⧸ K) =
      ((ManifoldTotalSpace.homeomorph K (MapFiber (QuotientGroup.mk : G → G ⧸ K))).symm
        y).proj :=
  letI := quotientChartedSpaceOfIsClosed I hK
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  letI := d.chartedSpace
  haveI := d.lieGroup
  haveI := isManifold_quotientOfIsClosed (I := I) hK
  PrincipalBundle.proj_diffeomorphManifoldTotalSpaceOfSubmersion _ _ _ _ _ _ _ _ y

/-- The diffeomorphism `quotientTotalSpaceDiffeomorph` carries the right action of `k : K` on the
total space to right multiplication by `k`. -/
theorem quotientTotalSpaceDiffeomorph_op_smul (hK : IsClosed (K : Set G)) (k : K)
    (y : ManifoldTotalSpace K (MapFiber (QuotientGroup.mk : G → G ⧸ K))) :
    letI := quotientFiberBundle I hK
    quotientTotalSpaceDiffeomorph I hK (op k • y) = quotientTotalSpaceDiffeomorph I hK y * k :=
  letI := quotientChartedSpaceOfIsClosed I hK
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  letI := d.chartedSpace
  haveI := d.lieGroup
  haveI := isManifold_quotientOfIsClosed (I := I) hK
  (PrincipalBundle.diffeomorphManifoldTotalSpaceOfSubmersion_op_smul _ _ _ _ _ _ _ _ k y).trans
    (rightMulAction_op_smul K k _)

/-- In the principal bundle `G → G ⧸ K`, the division of `h` by `g`, for `g` and `h` in one coset,
is `g⁻¹ h`. -/
theorem coe_division_quotient (hK : IsClosed (K : Set G)) {x : G ⧸ K}
    (g h : MapFiber (QuotientGroup.mk : G → G ⧸ K) x) :
    letI := quotientFiberBundle I hK
    haveI := principalBundle_quotient (I := I) hK
    (PrincipalBundle.division K g h : G) = g.val⁻¹ * h.val := by
  let _ := quotientFiberBundle I hK
  have := principalBundle_quotient (I := I) hK
  have hgh := congrArg Subtype.val (PrincipalBundle.smul_division (G := K) g h)
  rw [MapFiber.coe_smul, rightMulAction_op_smul] at hgh
  rw [← hgh, inv_mul_cancel_left]

end Subgroup
