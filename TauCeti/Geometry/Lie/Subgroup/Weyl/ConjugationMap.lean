/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.GroupTheory.QuotientGroup.LiftPeriodic

/-!
# The conjugation map of a commutative subgroup

For a commutative subgroup `K` of a group `G`, the element `g t g⁻¹` with `t ∈ K` depends only on
`t` and on the coset `gK`. This gives the **conjugation map** `(G ⧸ K) × K → G`,
`(gK, t) ↦ g t g⁻¹`. For a maximal torus of a compact connected Lie group it is the map along which
Weyl's integration formula is a change of variables.

If `G` is a Lie group and `K` is closed, the conjugation map is smooth. Translated back to the
identity, its derivative at `(gK, t)` carries the class of `X ∈ 𝔤` in `𝔤 ⧸ 𝔨` and `Y ∈ 𝔨` to
`Ad g (Ad t⁻¹ X - X + Y)`.

## Main definitions

* `Subgroup.cosetConj`: the conjugation map `(gK, t) ↦ g t g⁻¹`.

## Main results

* `Subgroup.range_cosetConj`: the image of the conjugation map is the union of the conjugates of
  `K`.
* `Subgroup.continuous_cosetConj`, `Subgroup.contMDiff_cosetConj`: the conjugation map is continuous
  on a topological group and smooth on a Lie group.
* `TauCeti.Lie.mfderiv_mul_mul_inv`: the derivative of `(g, t) ↦ g t g⁻¹` on `G × G`.
* `Subgroup.mfderiv_cosetConj`: the derivative of the conjugation map.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter IV, §1.
-/

public section

noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold Pointwise

namespace TauCeti.Lie

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]

/-- **The derivative of conjugation in both variables.** At `(g, t)`, the map `(g, t) ↦ g t g⁻¹`
carries the pair of the left-invariant vectors of `X` and `Y` to the left-invariant vector of
`Ad g (Ad t⁻¹ X - X + Y)`. -/
theorem mfderiv_mul_mul_inv (g t : G) (X Y : GroupLieAlgebra I G) :
    mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) (g, t)
        (mulInvariantVectorField X g, mulInvariantVectorField Y t) =
      mulInvariantVectorField (adjointContinuousLinearMap (I := I) g
        (adjointContinuousLinearMap (I := I) t⁻¹ X - X + Y)) (g * t * g⁻¹) := by
  have hfst : MDifferentiableAt (I.prod I) I (Prod.fst : G × G → G) (g, t) := mdifferentiableAt_fst
  have hsnd : MDifferentiableAt (I.prod I) I (Prod.snd : G × G → G) (g, t) := mdifferentiableAt_snd
  have hmul : MDifferentiableAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (g, t) :=
    (contMDiff_mul I 1).mdifferentiableAt one_ne_zero
  have hinv : MDifferentiableAt (I.prod I) I (fun p : G × G ↦ p.1⁻¹) (g, t) :=
    ((contMDiff_inv I 1).mdifferentiableAt one_ne_zero).comp (g, t) hfst
  apply (mulRightInvariantVectorFieldEquiv I (g * t * g⁻¹)).symm.injective
  rw [GroupLieAlgebra.mulRightInvariantVectorFieldEquiv_symm_mulInvariantVectorField]
  -- The right-translated derivatives of the two coordinates.
  have hg : (mulRightInvariantVectorFieldEquiv I g).symm (mfderiv (I.prod I) I Prod.fst (g, t)
      (mulInvariantVectorField X g, mulInvariantVectorField Y t)) =
        adjointContinuousLinearMap (I := I) g X := by
    rw [mfderiv_fst]
    exact GroupLieAlgebra.mulRightInvariantVectorFieldEquiv_symm_mulInvariantVectorField X g
  have ht : (mulRightInvariantVectorFieldEquiv I t).symm (mfderiv (I.prod I) I Prod.snd (g, t)
      (mulInvariantVectorField X g, mulInvariantVectorField Y t)) =
        adjointContinuousLinearMap (I := I) t Y := by
    rw [mfderiv_snd]
    exact GroupLieAlgebra.mulRightInvariantVectorFieldEquiv_symm_mulInvariantVectorField Y t
  -- The product rule for the right-translated derivatives of the three factors.
  refine (mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul hmul hinv _).trans ?_
  refine (congrArg₂ (· + ·)
    ((mulRightInvariantVectorFieldEquiv_symm_mfderiv_mul hfst hsnd _).trans
      (congrArg₂ (· + ·) hg (congrArg _ ht)))
    (congrArg _ ((mulRightInvariantVectorFieldEquiv_symm_mfderiv_inv hfst _).trans
      (congrArg (fun Z ↦ -adjointContinuousLinearMap (I := I) g⁻¹ Z) hg)))).trans ?_
  simp only [adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply, map_add, map_sub,
    map_neg, adjointContinuousLinearMap_inv_adjointContinuousLinearMap,
    adjointContinuousLinearMap_adjointContinuousLinearMap_inv]
  abel

end TauCeti.Lie

namespace Subgroup

section Group

variable {G : Type*} [Group G] (K : Subgroup G) [IsMulCommutative K]

/-- The **conjugation map** of a commutative subgroup `K`: it sends `(gK, t)` to `g t g⁻¹`, which
does not depend on the representative `g` since `K` is commutative. -/
def cosetConj (p : (G ⧸ K) × K) : G :=
  QuotientGroup.liftPeriodic K (fun g ↦ g * p.2 * g⁻¹) (fun a v hv ↦ by
    have hcomm : v * p.2 = p.2 * v := congrArg Subtype.val (mul_comm' ⟨v, hv⟩ p.2)
    rw [mul_assoc a, hcomm]
    group) p.1

@[simp]
theorem cosetConj_mk (g : G) (t : K) : K.cosetConj (g, t) = g * t * g⁻¹ :=
  QuotientGroup.liftPeriodic_mk K _ _ g

/-- The conjugation map lifts to `(g, t) ↦ g t g⁻¹` on `G × K`. -/
private theorem cosetConj_comp_prodMap_mk :
    K.cosetConj ∘ Prod.map QuotientGroup.mk id = fun p : G × K ↦ p.1 * p.2 * p.1⁻¹ :=
  funext fun p ↦ K.cosetConj_mk p.1 p.2

/-- The conjugation map intertwines left translation of the coset with conjugation. -/
theorem cosetConj_smul (g : G) (x : G ⧸ K) (t : K) :
    K.cosetConj (g • x, t) = g * K.cosetConj (x, t) * g⁻¹ := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MulAction.Quotient.smul_coe, cosetConj_mk, cosetConj_mk, smul_eq_mul]
  group

/-- The image of the conjugation map is the union of the conjugates of `K`. -/
theorem range_cosetConj :
    range K.cosetConj = ⋃ g : G, (K.map (MulAut.conj g).toMonoidHom : Set G) := by
  ext x
  simp only [mem_range, Prod.exists, mem_iUnion, SetLike.mem_coe, mem_map, Subtype.exists,
    QuotientGroup.mk_surjective.exists, cosetConj_mk, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    exists_prop]

/-- The conjugation map of a commutative subgroup of a topological group is continuous. -/
@[fun_prop]
theorem continuous_cosetConj [TopologicalSpace G] [IsTopologicalGroup G] :
    Continuous K.cosetConj := by
  refine ((QuotientGroup.isOpenQuotientMap_mk (N := K)).prodMap
    (.id : IsOpenQuotientMap (id : K → K))).isQuotientMap.continuous_iff.2 ?_
  rw [cosetConj_comp_prodMap_mk]
  fun_prop

end Group

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} [IsMulCommutative K] (hK : IsClosed (K : Set G))
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (d : Lie.EmbeddedLieSubgroupData I K E')

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsMulCommutative K] in
private theorem contMDiff_mul_coe_mul_inv :
    letI := d.chartedSpace
    ContMDiff (I.prod 𝓘(ℝ, E')) I ∞ fun p : G × K ↦ p.1 * p.2 * p.1⁻¹ := by
  let _ := d.chartedSpace
  exact (contMDiff_fst.mul (d.contMDiff_subtypeVal.comp contMDiff_snd)).mul contMDiff_fst.inv

/-- **The conjugation map of a closed commutative subgroup of a Lie group is smooth.** -/
theorem contMDiff_cosetConj :
    letI := quotientChartedSpaceOfIsClosed I hK
    letI := d.chartedSpace
    ContMDiff (𝓘(ℝ, QuotientModelSpace I K).prod 𝓘(ℝ, E')) I ∞ K.cosetConj := by
  let _ := quotientChartedSpaceOfIsClosed I hK
  let _ := d.chartedSpace
  have := d.lieGroup
  have := isManifold_quotientOfIsClosed (I := I) hK
  refine (((isSubmersion_quotientMk hK).prodMap IsSubmersion.id).contMDiff_comp_iff
    (QuotientGroup.mk_surjective.prodMap Function.surjective_id) le_rfl).1 ?_
  rw [cosetConj_comp_prodMap_mk]
  exact contMDiff_mul_coe_mul_inv d

/-- **The derivative of the conjugation map.** At `(gK, t)`, it carries the image in `G ⧸ K` of the
left-invariant vector of `X` at `g`, paired with a vector `v` tangent to `K` at `t`, to the
left-invariant vector of `Ad g (Ad t⁻¹ X - X + t⁻¹ v)`. -/
theorem mfderiv_cosetConj (g : G) (t : K) (X : GroupLieAlgebra I G) :
    letI := quotientChartedSpaceOfIsClosed I hK
    letI := d.chartedSpace
    ∀ v : TangentSpace 𝓘(ℝ, E') t,
      mfderiv (𝓘(ℝ, QuotientModelSpace I K).prod 𝓘(ℝ, E')) I K.cosetConj (g, t)
          (mfderiv I 𝓘(ℝ, QuotientModelSpace I K) (QuotientGroup.mk : G → G ⧸ K) g
            (mulInvariantVectorField X g), v) =
        mulInvariantVectorField (Lie.adjointContinuousLinearMap (I := I) g
          (Lie.adjointContinuousLinearMap (I := I) (t : G)⁻¹ X - X +
            (mulInvariantVectorFieldEquiv I (t : G)).symm
              (mfderiv 𝓘(ℝ, E') I (fun x : K ↦ (x : G)) t v))) (g * t * g⁻¹) := by
  let _ := quotientChartedSpaceOfIsClosed I hK
  let _ := d.chartedSpace
  intro v
  have := d.lieGroup
  have hπ : MDifferentiableAt I 𝓘(ℝ, QuotientModelSpace I K) (QuotientGroup.mk : G → G ⧸ K) g :=
    (contMDiff_quotientMk hK).mdifferentiableAt (by simp)
  have hι : MDifferentiableAt 𝓘(ℝ, E') I (fun x : K ↦ (x : G)) t :=
    d.contMDiff_subtypeVal.mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓘(ℝ, QuotientModelSpace I K).prod 𝓘(ℝ, E')) I K.cosetConj
      (Prod.map (QuotientGroup.mk : G → G ⧸ K) id (g, t)) :=
    (contMDiff_cosetConj hK d).mdifferentiableAt (by simp)
  have hΦ : MDifferentiableAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹)
      (Prod.map id (fun x : K ↦ (x : G)) (g, t)) :=
    ((contMDiff_fst.mul contMDiff_snd).mul (contMDiff_fst (I := I) (J := I) (n := ∞)).inv
      ).mdifferentiableAt (by simp)
  -- The conjugation map lifts to `(g, t) ↦ g t g⁻¹` on `G × K`, the restriction of the same map on
  -- `G × G`. Compute the derivative of the lift with the chain rule in two ways.
  have h₁ := mfderiv_comp_apply (g, t) hc (hπ.prodMap mdifferentiableAt_id)
    (mulInvariantVectorField X g, v)
  have h₂ := mfderiv_comp_apply (g, t) hΦ (mdifferentiableAt_id.prodMap hι)
    (mulInvariantVectorField X g, v)
  rw [cosetConj_comp_prodMap_mk, mfderiv_prodMap hπ mdifferentiableAt_id, mfderiv_id] at h₁
  rw [mfderiv_prodMap mdifferentiableAt_id hι, mfderiv_id] at h₂
  have hv := (mulInvariantVectorFieldEquiv I (t : G)).apply_symm_apply
    (mfderiv 𝓘(ℝ, E') I (fun x : K ↦ (x : G)) t v)
  rw [mulInvariantVectorFieldEquiv_apply] at hv
  refine h₁.symm.trans (h₂.trans (Eq.trans ?_ (Lie.mfderiv_mul_mul_inv g (t : G) X _)))
  exact congrArg (fun w ↦ mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) (g, (t : G))
    (mulInvariantVectorField X g, w)) hv.symm

end LieGroup

end Subgroup
