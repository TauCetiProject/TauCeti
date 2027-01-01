/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.Algebra.Group.Subgroup.MulOpposite
import TauCeti.MeasureTheory.Group.FundamentalDomain.Compact
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.ModularCharacter.FiniteCovolume
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
public import TauCeti.MeasureTheory.Group.ProperlyDiscontinuous
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Lattices in locally compact groups

A *lattice* in a unimodular locally compact group `G` is a discrete subgroup `Γ` of finite
covolume: the right action of `Γ` on `G`, `g ↦ g γ`, has a measurable fundamental domain of finite
Haar measure. The quotient `G ⧸ Γ` is the space of left cosets `g Γ`. A lattice is *uniform* if
`G = K Γ` for a compact set `K`.

The theory is set in a unimodular group: the lattice condition asks that `μ` be a Haar measure
that is right invariant, so that the measure of a fundamental domain of the right action does not
depend on the choice of domain. Without this the finiteness of the measure of one fundamental
domain says nothing: a group containing a lattice is unimodular, while in the non-unimodular
`ax + b` group the discrete subgroup `{(2ⁿ, 0)}` has fundamental domains of both finite and
infinite left Haar measure.

A discrete subgroup of a second countable, locally compact Hausdorff group has a measurable
fundamental domain (`Subgroup.exists_isFundamentalDomain_op`); the lattice condition asks that it
have finite measure. Integrals over `G` unfold to integrals over `G ⧸ Γ` by Weil's
formula (`QuotientGroup.lintegral_eq_lintegral_automorphize`), and `G ⧸ Γ` is compact exactly when
`K * Γ = G` for a compact set `K` (`QuotientGroup.compactSpace_iff_exists_isCompact_mul_eq_univ`).

## Main definitions

* `Subgroup.IsLattice Γ μ`: `μ` is a right invariant Haar measure, `Γ` is discrete and the right
  action of `Γ` on `G` has a fundamental domain of finite `μ`-measure.
* `Subgroup.IsUniformLattice Γ μ`: a lattice `Γ` with `K * Γ = G` for some compact `K`.

## Main results

* `Subgroup.isLattice_iff_discreteTopology_and_covolume_lt_top`: for a right invariant Haar
  measure `μ`, `Γ` is a lattice exactly when it is discrete and `MeasureTheory.covolume Γ.op G μ`
  is finite.
* `Subgroup.IsLattice.of_isHaarMeasure`, `Subgroup.IsUniformLattice.of_isHaarMeasure`: being a
  (uniform) lattice does not depend on the Haar measure.
* `Subgroup.IsLattice.infinite`, `Subgroup.IsLattice.ne_bot`: a lattice in a noncompact group is
  infinite, so it is not trivial.
* `Subgroup.covolume_op_eq_covolume`: for an inversion invariant measure, the left and right
  actions of a countable subgroup have the same covolume.
* `Subgroup.isLattice_of_isFundamentalDomain_measure_lt_top`: for an inversion invariant Haar
  measure, a discrete subgroup whose left action has a fundamental domain of finite measure is a
  lattice.
* `Subgroup.isLattice_of_forall_exists_mul_mem`: a discrete subgroup is a lattice if a set of finite
  Haar measure meets all its orbits by left multiplication.
* `Subgroup.isLattice_iff_discreteTopology_and_exists_isFundamentalDomain_measure_lt_top`: for a
  right invariant Haar measure, `Γ` is a lattice exactly when it is discrete and its left action has
  a fundamental domain of finite measure.
* `Subgroup.IsLattice.isFiniteMeasure_quotient`: the quotient measure on `G ⧸ Γ` of a lattice is
  finite.
* `Subgroup.IsUniformLattice.compactSpace`: the quotient by a uniform lattice is compact.
* `Subgroup.isUniformLattice_iff_isLattice_and_compactSpace`: in a weakly locally compact group,
  a lattice is uniform exactly when `G ⧸ Γ` is compact.
* `Subgroup.isUniformLattice_iff_discreteTopology_and_compactSpace`: in a unimodular second
  countable group, a discrete subgroup with compact quotient has finite covolume, so it is a
  uniform lattice.
* `Subgroup.isLattice_conjAct_smul_iff`, `Subgroup.isUniformLattice_conjAct_smul_iff`,
  `Subgroup.covolume_op_conjAct_smul`: in a second countable, locally compact Hausdorff group,
  conjugate subgroups are (uniform) lattices together, and for a right invariant measure a
  discrete subgroup `Γ` and its conjugates have the same covolume `covolume Γ.op G μ`.

## References

* Frederick M. Goodman, Pierre de la Harpe, Vaughan F. R. Jones, *Coxeter Graphs and Towers of
  Algebras*, Springer, 1989, §3.3.
* Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, §4.1.
-/

public section

open MeasureTheory Set TopologicalSpace

open scoped Pointwise ENNReal

variable {G : Type*} [Group G] [MeasurableSpace G]

namespace Subgroup

/-- A subgroup `Γ` of `G` is a **lattice** with respect to the measure `μ` if `μ` is a right
invariant Haar measure, `Γ` is discrete and the right action of `Γ` on `G`, `g ↦ g γ`, has a
fundamental domain of finite `μ`-measure. The intended setting is a unimodular locally compact
group `G`; asking for a Haar measure rules out degenerate measures such as `0`, right invariance
makes the condition independent of the fundamental domain, it does not depend on the Haar measure
(`Subgroup.IsLattice.of_isHaarMeasure`), and for discrete `Γ` it says that
`MeasureTheory.covolume Γ.op G μ` is finite
(`Subgroup.isLattice_iff_discreteTopology_and_covolume_lt_top`). -/
structure IsLattice [TopologicalSpace G] (Γ : Subgroup G) (μ : Measure G) : Prop where
  /-- The covolume of a lattice is measured by a Haar measure. -/
  isHaarMeasure : μ.IsHaarMeasure
  /-- A lattice lives in a unimodular group: the measure is right invariant. -/
  isMulRightInvariant : μ.IsMulRightInvariant
  /-- A lattice is a discrete subgroup. -/
  discreteTopology : DiscreteTopology Γ
  /-- A lattice has a fundamental domain of finite measure. -/
  exists_isFundamentalDomain_measure_lt_top :
    ∃ s : Set G, IsFundamentalDomain Γ.op s μ ∧ μ s < ∞

/-- A subgroup `Γ` of `G` is a **uniform lattice** with respect to `μ` if it is a lattice and
`K * Γ = G` for some compact set `K`. When `G` is locally compact this says that `G ⧸ Γ` is
compact (`Subgroup.isUniformLattice_iff_isLattice_and_compactSpace`). -/
structure IsUniformLattice [TopologicalSpace G] (Γ : Subgroup G) (μ : Measure G) : Prop
    extends Γ.IsLattice μ where
  /-- A uniform lattice is cocompact: some compact set meets every left coset. -/
  exists_isCompact_mul_eq_univ : ∃ K : Set G, IsCompact K ∧ K * (Γ : Set G) = univ

/-- For an inversion invariant measure, inversion turns a fundamental domain of the left action of
`Γ` on `G`, `g ↦ γ g`, into a fundamental domain of its right action `g ↦ g γ`. -/
@[to_additive /-- For a negation invariant measure, negation turns an additive fundamental domain of
the left additive action of `Γ` on `G`, `g ↦ γ + g`, into an additive fundamental domain of its
right additive action `g ↦ g + γ`. -/]
theorem _root_.MeasureTheory.IsFundamentalDomain.preimage_inv_op [MeasurableInv G]
    {Γ : Subgroup G} {μ : Measure G} [μ.IsInvInvariant] {s : Set G}
    (hs : IsFundamentalDomain Γ s μ) : IsFundamentalDomain Γ.op (Inv.inv ⁻¹' s) μ := by
  refine hs.preimage_of_equiv (Measure.measurePreserving_inv μ).quasiMeasurePreserving
    (e := fun γ : Γ ↦ ⟨MulOpposite.op (γ : G)⁻¹, mem_op.mpr (inv_mem γ.property)⟩)
    ⟨fun γ δ h ↦ ?_, fun γ ↦ ?_⟩ fun γ x ↦ ?_
  · ext : 1
    simpa using congrArg (fun x : Γ.op ↦ (x : Gᵐᵒᵖ).unop⁻¹) h
  · exact ⟨⟨γ.val.unop⁻¹, inv_mem (mem_op.mp γ.property)⟩, by ext; simp⟩
  · simp [Subgroup.smul_def, mul_inv_rev]

/-- For an inversion invariant measure, inversion turns a fundamental domain of the right action of
`Γ` on `G`, `g ↦ g γ`, into a fundamental domain of its left action `g ↦ γ g`. -/
theorem _root_.MeasureTheory.IsFundamentalDomain.preimage_inv_of_op [MeasurableInv G]
    {Γ : Subgroup G} {μ : Measure G} [μ.IsInvInvariant] {s : Set G}
    (hs : IsFundamentalDomain Γ.op s μ) : IsFundamentalDomain Γ (Inv.inv ⁻¹' s) μ :=
  hs.preimage_of_equiv (Measure.measurePreserving_inv μ).quasiMeasurePreserving
    (e := fun γ : Γ.op ↦ (Γ.equivOp.symm γ)⁻¹)
    ((Equiv.inv Γ).bijective.comp Γ.equivOp.symm.bijective) fun γ x ↦ by
      simp [Subgroup.smul_def, mul_inv_rev]

/-- For an inversion invariant measure, the left and right actions of a countable subgroup with a
fundamental domain have the same covolume: inversion exchanges their fundamental domains. -/
theorem covolume_op_eq_covolume [MeasurableMul G] [MeasurableInv G] {Γ : Subgroup G}
    [Countable Γ] {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (h : HasFundamentalDomain Γ G μ) : covolume Γ.op G μ = covolume Γ G μ := by
  obtain ⟨s, hs⟩ := h.ExistsIsFundamentalDomain
  -- a left invariant measure that is invariant under inversion is right invariant
  have : μ.IsMulRightInvariant := μ.inv_eq_self ▸ inferInstance
  rw [hs.preimage_inv_op.covolume_eq_volume, Measure.measure_preimage_inv, hs.covolume_eq_volume]

variable [TopologicalSpace G] {Γ : Subgroup G} {μ : Measure G}

/-- A lattice in a hereditarily Lindelöf (for instance second countable) group is countable. -/
theorem IsLattice.countable [HereditarilyLindelofSpace G] (h : Γ.IsLattice μ) : Countable Γ :=
  have := h.discreteTopology
  countable_of_Lindelof_of_discrete

/-- A lattice has a fundamental domain for its right action. -/
theorem IsLattice.hasFundamentalDomain (h : Γ.IsLattice μ) : HasFundamentalDomain Γ.op G μ :=
  ⟨h.exists_isFundamentalDomain_measure_lt_top.imp fun _ ↦ And.left⟩

/-- The quotient of `G` by a uniform lattice is compact. -/
theorem IsUniformLattice.compactSpace (h : Γ.IsUniformLattice μ) : CompactSpace (G ⧸ Γ) :=
  have ⟨_, hK, hKΓ⟩ := h.exists_isCompact_mul_eq_univ
  QuotientGroup.compactSpace_of_isCompact_mul_eq_univ hK hKΓ

variable [IsTopologicalGroup G]

/-- Being a lattice does not depend on the choice of Haar measure. -/
theorem IsLattice.of_isHaarMeasure [BorelSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {ν : Measure G} [ν.IsHaarMeasure]
    (h : Γ.IsLattice μ) : Γ.IsLattice ν := by
  have := h.isHaarMeasure
  have := h.isMulRightInvariant
  obtain ⟨s, hs, hμs⟩ := h.exists_isFundamentalDomain_measure_lt_top
  -- `ν` is a constant multiple of `μ`, so it is right invariant as well
  have hνμ := Measure.isMulLeftInvariant_eq_smul ν μ
  have : ν.IsMulRightInvariant := by rw [hνμ]; infer_instance
  refine ⟨inferInstance, inferInstance, h.discreteTopology, s, ?_⟩
  rw [hνμ, Measure.coe_nnreal_smul_apply]
  exact ⟨hs.mono Measure.smul_absolutelyContinuous, ENNReal.mul_lt_top ENNReal.coe_lt_top hμs⟩

/-- Being a uniform lattice does not depend on the choice of Haar measure. -/
theorem IsUniformLattice.of_isHaarMeasure [BorelSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {ν : Measure G} [ν.IsHaarMeasure]
    (h : Γ.IsUniformLattice μ) : Γ.IsUniformLattice ν :=
  ⟨h.toIsLattice.of_isHaarMeasure, h.exists_isCompact_mul_eq_univ⟩

omit [IsTopologicalGroup G] in
/-- A lattice has finite covolume. -/
theorem IsLattice.covolume_lt_top [MeasurableConstSMul Gᵐᵒᵖ G] [Countable Γ] (h : Γ.IsLattice μ) :
    covolume Γ.op G μ < ∞ := by
  have := h.isMulRightInvariant
  obtain ⟨s, hs, hμs⟩ := h.exists_isFundamentalDomain_measure_lt_top
  rwa [hs.covolume_eq_volume]

/-- For a right invariant Haar measure on a second countable, locally compact Hausdorff group, a
subgroup is a lattice exactly when it is discrete and its right action has finite covolume. -/
theorem isLattice_iff_discreteTopology_and_covolume_lt_top [BorelSpace G] [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] :
    Γ.IsLattice μ ↔ DiscreteTopology Γ ∧ covolume Γ.op G μ < ∞ := by
  refine ⟨fun h ↦ ⟨h.discreteTopology, have := h.countable; h.covolume_lt_top⟩,
    fun ⟨hd, hcov⟩ ↦ ⟨inferInstance, inferInstance, hd, ?_⟩⟩
  have : Countable Γ := countable_of_Lindelof_of_discrete
  obtain ⟨s, -, hs⟩ := Γ.exists_isFundamentalDomain_op μ
  exact ⟨s, hs, hs.covolume_eq_volume μ ▸ hcov⟩

omit [IsTopologicalGroup G] in
/-- For an inversion invariant Haar measure, a discrete subgroup whose left action `g ↦ γ g` has a
fundamental domain of finite measure is a lattice: inversion turns that domain into a fundamental
domain of the right action of the same measure. -/
theorem isLattice_of_isFundamentalDomain_measure_lt_top [MeasurableMul G] [MeasurableInv G]
    [μ.IsHaarMeasure] [μ.IsInvInvariant] [DiscreteTopology Γ] {s : Set G}
    (hs : IsFundamentalDomain Γ s μ) (hμs : μ s < ∞) : Γ.IsLattice μ :=
  -- a left invariant measure that is invariant under inversion is right invariant
  ⟨inferInstance, μ.inv_eq_self ▸ inferInstance, inferInstance, _, hs.preimage_inv_op,
    by rwa [Measure.measure_preimage_inv]⟩

/-- **Lattices from reduction theory.** A discrete subgroup `Γ` is a lattice if some set of finite
Haar measure meets every orbit `Γ g`. The group is not assumed to be unimodular: this follows. -/
theorem isLattice_of_forall_exists_mul_mem [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [DiscreteTopology Γ]
    {S : Set G} (hS : μ S ≠ ∞) (hΓS : ∀ g, ∃ γ ∈ Γ, γ * g ∈ S) : Γ.IsLattice μ := by
  have : Countable Γ := countable_of_Lindelof_of_discrete
  obtain ⟨D, -, hD⟩ := Γ.exists_isFundamentalDomain_mul_left μ
  have hDS : D ⊆ ⋃ γ : Γ, γ • S := fun x _ ↦ by
    obtain ⟨γ, hγ, hγx⟩ := hΓS x
    exact mem_iUnion.2 ⟨⟨γ, hγ⟩⁻¹, by simpa [mem_smul_set_iff_inv_smul_mem, Subgroup.smul_def]⟩
  have hD_lt : μ D < ∞ := (hD.measure_le_of_subset_iUnion_smul hDS).trans_lt hS.lt_top
  have : μ.IsMulRightInvariant := hD.isMulRightInvariant_of_measure_ne_top hD_lt.ne
  have : μ.IsInvInvariant := Measure.isInvInvariant_of_isMulRightInvariant μ
  exact isLattice_of_isFundamentalDomain_measure_lt_top hD hD_lt

omit [IsTopologicalGroup G] in
/-- **Lattices by left multiplication**: for a right invariant Haar measure, a subgroup is a lattice
exactly when it is discrete and its left action `g ↦ γ g` has a fundamental domain of finite
measure. -/
theorem isLattice_iff_discreteTopology_and_exists_isFundamentalDomain_measure_lt_top
    [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    Γ.IsLattice μ ↔
      DiscreteTopology Γ ∧ ∃ s : Set G, IsFundamentalDomain Γ s μ ∧ μ s < ∞ := by
  have := Measure.isInvInvariant_of_isMulRightInvariant μ
  refine ⟨fun h ↦ ⟨h.discreteTopology, ?_⟩, fun ⟨_, _, hs, hμs⟩ ↦
    isLattice_of_isFundamentalDomain_measure_lt_top hs hμs⟩
  obtain ⟨s, hs, hμs⟩ := h.exists_isFundamentalDomain_measure_lt_top
  exact ⟨_, hs.preimage_inv_of_op, by rwa [Measure.measure_preimage_inv]⟩

omit [IsTopologicalGroup G] in
/-- The quotient measure on `G ⧸ Γ` of a lattice `Γ` is finite. -/
theorem IsLattice.isFiniteMeasure_quotient (h : Γ.IsLattice μ) (ν : Measure (G ⧸ Γ))
    [QuotientMeasureEqMeasurePreimage μ ν] : IsFiniteMeasure ν := by
  obtain ⟨s, hs, hμs⟩ := h.exists_isFundamentalDomain_measure_lt_top
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hμs.ne
  rw [hs.projection_respects_measure ν]
  infer_instance

end Subgroup

namespace Subgroup

variable [TopologicalSpace G] {Γ : Subgroup G} {μ : Measure G}

/-- **A lattice in a noncompact group is infinite**: finitely many translates of a set of finite
measure do not cover the group, which has infinite measure. -/
theorem IsLattice.infinite [IsTopologicalGroup G] [BorelSpace G] [WeaklyLocallyCompactSpace G]
    [NoncompactSpace G] (h : Γ.IsLattice μ) : Infinite Γ := by
  refine not_finite_iff_infinite.1 fun _ ↦ ?_
  have := h.isHaarMeasure
  have := h.isMulRightInvariant
  obtain ⟨s, hs, hμs⟩ := h.exists_isFundamentalDomain_measure_lt_top
  have : Finite Γ.op := .of_equiv _ Γ.equivOp
  have := Fintype.ofFinite Γ.op
  refine (measure_univ_of_isMulLeftInvariant μ).not_lt ?_
  rw [hs.measure_eq_tsum univ, tsum_fintype]
  exact ENNReal.sum_lt_top.2 fun _ _ ↦ by rwa [smul_set_univ, univ_inter]

/-- A lattice in a noncompact group is not trivial. -/
theorem IsLattice.ne_bot [IsTopologicalGroup G] [BorelSpace G] [WeaklyLocallyCompactSpace G]
    [NoncompactSpace G] (h : Γ.IsLattice μ) : Γ ≠ ⊥ := by
  rintro rfl
  have := h.infinite
  exact not_finite (⊥ : Subgroup G)

/-- In a weakly locally compact group with separately continuous multiplication, a lattice is
uniform exactly when `G ⧸ Γ` is compact. -/
theorem isUniformLattice_iff_isLattice_and_compactSpace [SeparatelyContinuousMul G]
    [WeaklyLocallyCompactSpace G] :
    Γ.IsUniformLattice μ ↔ Γ.IsLattice μ ∧ CompactSpace (G ⧸ Γ) :=
  ⟨fun h ↦ ⟨h.toIsLattice, h.compactSpace⟩,
    fun ⟨h, hc⟩ ↦ ⟨h, QuotientGroup.compactSpace_iff_exists_isCompact_mul_eq_univ.mp hc⟩⟩

/-- In a unimodular, second countable, locally compact Hausdorff group, a discrete subgroup with
compact quotient `G ⧸ Γ` has finite covolume: a fundamental domain has measure at most that of a
compact set `K` with `K * Γ = G`. So it is a uniform lattice. -/
theorem isUniformLattice_iff_discreteTopology_and_compactSpace [IsTopologicalGroup G]
    [BorelSpace G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] :
    Γ.IsUniformLattice μ ↔ DiscreteTopology Γ ∧ CompactSpace (G ⧸ Γ) := by
  refine ⟨fun h ↦ ⟨h.discreteTopology, h.compactSpace⟩, fun ⟨hd, hc⟩ ↦ ?_⟩
  obtain ⟨K, hK, hKΓ⟩ := QuotientGroup.compactSpace_iff_exists_isCompact_mul_eq_univ.mp hc
  have : Countable Γ := countable_of_Lindelof_of_discrete
  obtain ⟨s, -, hs⟩ := Γ.exists_isFundamentalDomain_op μ
  exact ⟨⟨inferInstance, inferInstance, hd, s, hs,
    hs.measure_lt_top_of_compactSpace_quotientGroup⟩, K, hK, hKΓ⟩

section Conjugate

variable [IsTopologicalGroup G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G]

/-! ### Conjugate lattices -/

/-- **Conjugate discrete subgroups have the same covolume**: for a right invariant measure, a
discrete subgroup `Γ` and its conjugate `g Γ g⁻¹` have the same covolume `covolume Γ.op G μ`. -/
@[simp]
theorem covolume_op_conjAct_smul [μ.IsMulRightInvariant] [DiscreteTopology Γ] (g : G) :
    covolume (ConjAct.toConjAct g • Γ).op G μ = covolume Γ.op G μ := by
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have := Γ.hasFundamentalDomain_op μ
  exact (congrArg (fun S : Subgroup Gᵐᵒᵖ ↦ covolume S G μ) (op_conjAct_smul g Γ)).trans
    (covolume_conjAct_smul Γ.op (MulOpposite.op g⁻¹))

/-- A conjugate of a lattice is a lattice. -/
theorem IsLattice.conjAct_smul (h : Γ.IsLattice μ) (g : G) :
    (ConjAct.toConjAct g • Γ).IsLattice μ := by
  have := h.isHaarMeasure
  have := h.isMulRightInvariant
  have := h.discreteTopology
  rw [isLattice_iff_discreteTopology_and_covolume_lt_top, covolume_op_conjAct_smul]
  exact ⟨inferInstance, (isLattice_iff_discreteTopology_and_covolume_lt_top.1 h).2⟩

/-- **Conjugate subgroups are lattices together.** -/
@[simp]
theorem isLattice_conjAct_smul_iff (g : G) :
    (ConjAct.toConjAct g • Γ).IsLattice μ ↔ Γ.IsLattice μ :=
  ⟨fun h ↦ by simpa [smul_smul, ← ConjAct.toConjAct_mul] using h.conjAct_smul g⁻¹,
    fun h ↦ h.conjAct_smul g⟩

/-- A conjugate of a uniform lattice is a uniform lattice. -/
theorem IsUniformLattice.conjAct_smul (h : Γ.IsUniformLattice μ) (g : G) :
    (ConjAct.toConjAct g • Γ).IsUniformLattice μ := by
  obtain ⟨K, hK, hKΓ⟩ := h.exists_isCompact_mul_eq_univ
  refine ⟨h.toIsLattice.conjAct_smul g, (· * g⁻¹) '' K, hK.image (continuous_mul_const _),
    eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨k, hk, γ, hγ, hx⟩ := hKΓ.ge (mem_univ (x * g))
  exact ⟨k * g⁻¹, mem_image_of_mem _ hk, ConjAct.toConjAct g • γ,
    smul_mem_pointwise_smul _ _ _ hγ, by simp [ConjAct.toConjAct_smul, ← mul_assoc, hx]⟩

/-- **Conjugate subgroups are uniform lattices together.** -/
@[simp]
theorem isUniformLattice_conjAct_smul_iff (g : G) :
    (ConjAct.toConjAct g • Γ).IsUniformLattice μ ↔ Γ.IsUniformLattice μ :=
  ⟨fun h ↦ by simpa [smul_smul, ← ConjAct.toConjAct_mul] using h.conjAct_smul g⁻¹,
    fun h ↦ h.conjAct_smul g⟩

end Conjugate

end Subgroup
