/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Algebra.Group.Subgroup.Pointwise.Set
import TauCeti.GroupTheory.Coset.SubgroupOf
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Count.MeasurePreserving

/-!
# Measurable sets, measures and subgroups

The product of a countable subgroup and a measurable set is measurable
(`Subgroup.measurableSet_coe_mul`).

A measurable embedding carries the graph of a family of subgroups to the graph
of their images (`Subgroup.measurableSet_mem_map_of_measurableSet`). This applies
to stabilizers of measures and to other subgroups that depend on a parameter.

For subgroups `H ≤ K`, the isomorphism between `H` as a subgroup of `K` and `H` is measurable in
both directions (`Subgroup.measurable_subgroupOfEquivOfLe`,
`Subgroup.measurable_subgroupOfEquivOfLe_symm`). It carries a measure on `H` to the measure
`Subgroup.measureSubgroupOf` on `H` as a subgroup of `K`, and s-finiteness, right invariance,
invariance under inversion, finiteness on compact sets and positivity on nonempty open sets pass to
that measure.

A measure on `G` that is invariant under inversion and under left multiplication by `H` is invariant
under right multiplication by `H` (`Subgroup.smulInvariantMeasure_op_of_isInvInvariant`).

The bijection between `H` and its opposite subgroup is an isomorphism of measurable spaces
(`Subgroup.measurableEquivOp`). It turns the action of `H.op` on `G` into right multiplication by
`H` (`Subgroup.measurableEquivOp_smul`).

`Subgroup.measurable_quotientMk_out_mul` gives the measurability of `H b ↦ H (b * g)`, from the
right cosets of `H` in `K` to those in `G`.

On a measurable compact subgroup `K` of a topological group `G`, a finite left-invariant measure is
proportional to the restriction to `K` of a left-invariant measure of `G` that is finite on compact
sets (`MeasureTheory.measure_mul_lintegral_subgroup_eq`).
-/

public section

open MeasureTheory Measure

open scoped ENNReal Pointwise

namespace Subgroup

/-- The product of a countable subgroup and a measurable set is measurable. -/
@[to_additive /-- The sum of a countable additive subgroup and a measurable set is measurable. -/]
theorem measurableSet_coe_mul {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (H : Subgroup G) [Countable H] {s : Set G} (hs : MeasurableSet s) :
    MeasurableSet ((H : Set G) * s) := by
  rw [H.coe_mul_eq_iUnion_smul]
  exact .iUnion fun h ↦ hs.const_smul h

variable {G Y Ω : Type*} [Group G] [MeasurableSpace G] [Group Y] [MeasurableSpace Y]
  [MeasurableSpace Ω]

/-- The images of a family of subgroups under a measurable embedding have a measurable graph
if the original family has a measurable graph. -/
@[to_additive /-- The images of a family of additive subgroups under a measurable embedding
have a measurable graph if the original family has a measurable graph. -/]
theorem measurableSet_mem_map_of_measurableSet {H : Ω → Subgroup G}
    (hH : MeasurableSet {p : G × Ω | p.1 ∈ H p.2}) {ρ : G →* Y} (hρ : MeasurableEmbedding ρ) :
    MeasurableSet {p : Y × Ω | p.1 ∈ (H p.2).map ρ} := by
  have he : MeasurableEmbedding (Prod.map ρ (id : Ω → Ω)) :=
    hρ.prodMap MeasurableEmbedding.id
  convert he.measurableSet_image.mpr hH using 1
  ext ⟨y, x⟩
  simp [Subgroup.mem_map, Set.mem_image]

/-- For `H ≤ K`, the isomorphism from `H` as a subgroup of `K` to `H` is measurable. -/
@[to_additive /-- For `H ≤ K`, the isomorphism from `H` as an additive subgroup of `K` to `H` is
measurable. -/]
theorem measurable_subgroupOfEquivOfLe {H K : Subgroup G} (h : H ≤ K) :
    Measurable (subgroupOfEquivOfLe h) := by
  have h_eq : ⇑(subgroupOfEquivOfLe h) = fun a ↦ ⟨((a : K) : G), mem_subgroupOf.1 a.property⟩ :=
    funext fun a ↦ Subtype.ext (subgroupOfEquivOfLe_apply_coe h a)
  rw [h_eq]
  exact (measurable_subtypeVal.comp measurable_subtypeVal).subtype_mk

/-- For `H ≤ K`, the isomorphism from `H` to `H` as a subgroup of `K` is measurable. -/
@[to_additive /-- For `H ≤ K`, the isomorphism from `H` to `H` as an additive subgroup of `K` is
measurable. -/]
theorem measurable_subgroupOfEquivOfLe_symm {H K : Subgroup G} (h : H ≤ K) :
    Measurable (subgroupOfEquivOfLe h).symm := by
  have h_eq : ⇑(subgroupOfEquivOfLe h).symm =
      fun a ↦ ⟨⟨(a : G), h a.property⟩, mem_subgroupOf.2 a.property⟩ :=
    funext fun a ↦ Subtype.ext (Subtype.ext (subgroupOfEquivOfLe_symm_apply_coe_coe h a))
  rw [h_eq]
  exact (measurable_subtypeVal.subtype_mk (h := fun a : H ↦ h a.property)).subtype_mk

/-- The bijection `Subgroup.equivOp` between a subgroup `H` and its opposite, as an isomorphism of
measurable spaces. -/
@[to_additive /-- The bijection `AddSubgroup.equivOp` between an additive subgroup `H` and its
opposite, as an isomorphism of measurable spaces. -/]
def measurableEquivOp (H : Subgroup G) : H ≃ᵐ H.op where
  toEquiv := H.equivOp
  measurable_toFun := (measurable_mul_op.comp measurable_subtypeVal).subtype_mk
  measurable_invFun := (measurable_mul_unop.comp measurable_subtypeVal).subtype_mk

@[to_additive (attr := simp)]
theorem measurableEquivOp_apply (H : Subgroup G) (h : H) :
    H.measurableEquivOp h = H.equivOp h := (rfl)

@[to_additive (attr := simp)]
theorem measurableEquivOp_symm_apply (H : Subgroup G) (h : H.op) :
    H.measurableEquivOp.symm h = H.equivOp.symm h := (rfl)

/-- The element of `H.op` that corresponds to `h : H` acts on `G` as right multiplication by `h`. -/
@[to_additive /-- The element of `H.op` that corresponds to `h : H` acts on `G` as right addition of
`h`. -/]
theorem measurableEquivOp_smul (H : Subgroup G) (h : H) (g : G) :
    H.measurableEquivOp h • g = g * h := by
  rw [measurableEquivOp_apply, Subgroup.smul_def, equivOp_apply_coe, op_smul_eq_mul]

/-- For `g : G`, the map from the right cosets of `H.subgroupOf K` in `K` to the right cosets of `H`
in `G` that sends the coset of `b` to the coset of `b * g` (`Subgroup.quotientMk_out_mul`) is
measurable. -/
@[to_additive /-- For `g : G`, the map from the right cosets of `H.addSubgroupOf K` in `K` to the
right cosets of `H` in `G` that sends the coset of `b` to the coset of `b + g`
(`AddSubgroup.quotientMk_out_add`) is measurable. -/]
theorem measurable_quotientMk_out_mul {H K : Subgroup G} [MeasurableMul G] (g : G) :
    Measurable fun p : MulAction.orbitRel.Quotient (H.subgroupOf K) K ↦
      Quotient.mk (MulAction.orbitRel H G) (p.out * g) := by
  refine measurable_from_quotient.2 ?_
  simp only [Function.comp_def, Quotient.mk''_eq_mk, quotientMk_out_mul]
  exact measurable_quotient_mk''.comp (measurable_subtypeVal.mul_const g)

/-- If a measure on `G` is invariant under inversion and under left multiplication by a subgroup
`H`, then it is invariant under right multiplication by `H`. -/
@[to_additive /-- If a measure on `G` is invariant under negation and under left addition by an
additive subgroup `H`, then it is invariant under right addition by `H`. -/]
theorem smulInvariantMeasure_op_of_isInvInvariant [MeasurableMul G] [MeasurableInv G]
    (H : Subgroup G) (μ : Measure G) [SMulInvariantMeasure H G μ] [μ.IsInvInvariant] :
    SMulInvariantMeasure H.op G μ := by
  refine .of_measurePreserving fun a ↦ ?_
  -- Right multiplication by `a` is inversion, left multiplication by `a⁻¹`, and inversion.
  convert (measurePreserving_inv μ).comp ((measurePreserving_smul (H.equivOp.symm a)⁻¹ μ).comp
    (measurePreserving_inv μ)) using 1
  funext x
  simp [Subgroup.smul_def, MulOpposite.smul_eq_mul_unop]

section Transport

variable {H K : Subgroup G}

/-- A measure on `H`, viewed as a measure on `H` as a subgroup of `K`, for `H ≤ K`. -/
@[to_additive /-- A measure on `H`, viewed as a measure on `H` as an additive subgroup of `K`, for
`H ≤ K`. -/]
noncomputable def measureSubgroupOf (h : H ≤ K) (ν : Measure H) : Measure (H.subgroupOf K) :=
  ν.map (subgroupOfEquivOfLe h).symm

@[to_additive]
theorem measureSubgroupOf_def (h : H ≤ K) (ν : Measure H) :
    measureSubgroupOf h ν = ν.map (subgroupOfEquivOfLe h).symm :=
  (rfl)

/-- For `H ≤ K`, the isomorphism from `H` to `H` as a subgroup of `K` carries `ν` to
`Subgroup.measureSubgroupOf h ν`. -/
@[to_additive /-- For `H ≤ K`, the isomorphism from `H` to `H` as an additive subgroup of `K`
carries `ν` to `AddSubgroup.measureAddSubgroupOf h ν`. -/]
theorem measurePreserving_subgroupOfEquivOfLe_symm (h : H ≤ K) (ν : Measure H) :
    MeasurePreserving (subgroupOfEquivOfLe h).symm ν (measureSubgroupOf h ν) :=
  ⟨measurable_subgroupOfEquivOfLe_symm h, (measureSubgroupOf_def h ν).symm⟩

/-- For `H ≤ K`, the isomorphism from `H` as a subgroup of `K` to `H` carries
`Subgroup.measureSubgroupOf h ν` to `ν`. -/
@[to_additive /-- For `H ≤ K`, the isomorphism from `H` as an additive subgroup of `K` to `H`
carries `AddSubgroup.measureAddSubgroupOf h ν` to `ν`. -/]
theorem measurePreserving_subgroupOfEquivOfLe (h : H ≤ K) (ν : Measure H) :
    MeasurePreserving (subgroupOfEquivOfLe h) (measureSubgroupOf h ν) ν := by
  refine ⟨measurable_subgroupOfEquivOfLe h, ?_⟩
  rw [measureSubgroupOf_def, Measure.map_map (measurable_subgroupOfEquivOfLe h)
    (measurable_subgroupOfEquivOfLe_symm h)]
  simp [Function.comp_def]

@[to_additive (attr := simp)]
theorem measureSubgroupOf_zero (h : H ≤ K) : measureSubgroupOf h (0 : Measure H) = 0 := by
  rw [measureSubgroupOf_def, Measure.map_zero]

@[to_additive (attr := simp)]
theorem measureSubgroupOf_add (h : H ≤ K) (ν ν' : Measure H) :
    measureSubgroupOf h (ν + ν') = measureSubgroupOf h ν + measureSubgroupOf h ν' := by
  simp only [measureSubgroupOf_def, Measure.map_add _ _ (measurable_subgroupOfEquivOfLe_symm h)]

@[to_additive (attr := simp) (dont_translate := R) measureAddSubgroupOf_smul]
theorem measureSubgroupOf_smul {R : Type*} [SMul R ENNReal] [IsScalarTower R ENNReal ENNReal]
    (h : H ≤ K) (c : R) (ν : Measure H) :
    measureSubgroupOf h (c • ν) = c • measureSubgroupOf h ν := by
  simp only [measureSubgroupOf_def,
    Measure.map_smul _ (measurable_subgroupOfEquivOfLe_symm h).aemeasurable]

/-- Counting measure on `H` gives counting measure on `H` as a subgroup of `K`. -/
@[to_additive (attr := simp) /-- Counting measure on `H` gives counting measure on `H` as an
additive subgroup of `K`. -/]
theorem measureSubgroupOf_count (h : H ≤ K) :
    measureSubgroupOf h (count : Measure H) = count := by
  rw [measureSubgroupOf_def]
  exact (measurePreserving_count (measurable_subgroupOfEquivOfLe_symm h)
    (subgroupOfEquivOfLe h).symm.bijective).map_eq

@[to_additive]
instance sFinite_measureSubgroupOf (h : H ≤ K) (ν : Measure H) [SFinite ν] :
    SFinite (measureSubgroupOf h ν) := by
  rw [measureSubgroupOf_def]
  infer_instance

@[to_additive]
instance isMulRightInvariant_measureSubgroupOf [MeasurableMul G] (h : H ≤ K) (ν : Measure H)
    [ν.IsMulRightInvariant] : (measureSubgroupOf h ν).IsMulRightInvariant := by
  rw [measureSubgroupOf_def]
  exact isMulRightInvariant_map (subgroupOfEquivOfLe h).symm.toMulHom
    (measurable_subgroupOfEquivOfLe_symm h) (subgroupOfEquivOfLe h).symm.surjective

@[to_additive]
instance isInvInvariant_measureSubgroupOf (h : H ≤ K) (ν : Measure H) [MeasurableInv G]
    [ν.IsInvInvariant] : (measureSubgroupOf h ν).IsInvInvariant := by
  rw [measureSubgroupOf_def]
  exact isInvInvariant_map ν (measurable_subgroupOfEquivOfLe_symm h).aemeasurable

variable [TopologicalSpace G]

/-- `Subgroup.measureSubgroupOf` as the image under a homeomorphism. The homeomorphism and
`(subgroupOfEquivOfLe h).symm` are the same function by definition. -/
@[to_additive /-- `AddSubgroup.measureAddSubgroupOf` as the image under a homeomorphism. The
homeomorphism and `(addSubgroupOfEquivOfLe h).symm` are the same function by definition. -/]
theorem measureSubgroupOf_eq_map_homeomorph (h : H ≤ K) (ν : Measure H) :
    measureSubgroupOf h ν = ν.map (subgroupOfContinuousMulEquivOfLe h).symm.toHomeomorph :=
  (rfl)

variable [BorelSpace G]

@[to_additive]
instance isFiniteMeasureOnCompacts_measureSubgroupOf (h : H ≤ K) (ν : Measure H)
    [IsFiniteMeasureOnCompacts ν] : IsFiniteMeasureOnCompacts (measureSubgroupOf h ν) := by
  rw [measureSubgroupOf_eq_map_homeomorph]
  exact IsFiniteMeasureOnCompacts.map ν _

@[to_additive]
instance isOpenPosMeasure_measureSubgroupOf (h : H ≤ K) (ν : Measure H) [ν.IsOpenPosMeasure] :
    (measureSubgroupOf h ν).IsOpenPosMeasure := by
  rw [measureSubgroupOf_eq_map_homeomorph]
  exact (Homeomorph.continuous _).isOpenPosMeasure_map (Homeomorph.surjective _)

end Transport

end Subgroup

/-- **Integrals over a compact subgroup.** Let `K` be a measurable compact subgroup of `G`, let `κ`
be a finite left-invariant measure on `K`, and let `μ` be a left-invariant measure on `G` that is
finite on compact sets. Then `κ` and the restriction of `μ` to `K` are proportional:
`μ(K) ∫_K f dκ = κ(K) ∫_K f dμ`. -/
@[to_additive measure_mul_lintegral_addSubgroup_eq
/-- **Integrals over a compact additive subgroup.** Let `K` be a measurable compact additive
subgroup of `G`, let `κ` be a finite left-invariant measure on `K`, and let `μ` be a left-invariant
measure on `G` that is finite on compact sets. Then `κ` and the restriction of `μ` to `K` are
proportional: `μ(K) ∫_K f dκ = κ(K) ∫_K f dμ`. -/]
theorem MeasureTheory.measure_mul_lintegral_subgroup_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {K : Subgroup G} [CompactSpace K]
    {κ : Measure K} [κ.IsMulLeftInvariant] [IsFiniteMeasure κ] (hK : MeasurableSet (K : Set G))
    (f : G → ℝ≥0∞) : μ K * ∫⁻ k : K, f k ∂κ = κ .univ * ∫⁻ x in K, f x ∂μ := by
  have hμ : ∀ g : G → ℝ≥0∞, ∫⁻ x in K, g x ∂μ = ∫⁻ k : K, g k ∂μ.comap ((↑) : K → G) :=
    fun g ↦ (lintegral_subtype_comap hK g).symm
  have hμK : μ K = μ.comap ((↑) : K → G) .univ := by simpa using hμ 1
  have : IsFiniteMeasure (μ.comap ((↑) : K → G)) :=
    ⟨hμK ▸ (isCompact_iff_compactSpace.2 ‹_›).measure_lt_top⟩
  -- Both measures on `K` are multiples of a Haar measure on `K`.
  rw [hμ, hμK, isMulInvariant_eq_smul_of_compactSpace κ haar,
    isMulInvariant_eq_smul_of_compactSpace (μ.comap ((↑) : K → G)) haar]
  simp only [lintegral_smul_measure, smul_apply, ENNReal.smul_def, smul_eq_mul]
  ring
