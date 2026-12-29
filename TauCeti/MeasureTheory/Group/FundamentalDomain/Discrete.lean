/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ProperlyDiscontinuous
public import TauCeti.MeasureTheory.Group.FundamentalDomain.Compact
import TauCeti.MeasureTheory.Group.FundamentalDomain.StandardBorel
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# Fundamental domains for discrete subgroups

A discrete subgroup of a second countable locally compact Hausdorff group has a measurable
fundamental domain for its left action, by
`MeasureTheory.Measure.exists_isFundamentalDomain_of_properlyDiscontinuousSMul`: translation is
free, so every point belongs to the free locus. If the orbit quotient is compact, a compact set
`K` meets every orbit, and the fundamental domain has measure at most `μ K` for any invariant
measure `μ` that is finite on compact sets.

## Main statements

* `Subgroup.exists_isFundamentalDomain_mul_left`: a measurable fundamental domain for the left
  action of a discrete subgroup, for every measure.
* `Subgroup.exists_isFundamentalDomain_subset_of_isCompact`: a measurable fundamental domain inside
  a given compact set that meets every orbit.
* `Subgroup.hasFundamentalDomain_mul_left` and `AddSubgroup.hasAddFundamentalDomain_add_left`:
  the same in the form of the class `HasFundamentalDomain Λ T μ` / `HasAddFundamentalDomain Λ T μ`.
* `MonoidHom.hasFundamentalDomain_mul_left`: the same for a group acting by left multiplication
  through an injective homomorphism with discrete image.
* `Subgroup.exists_isFundamentalDomain_measure_lt_top`: a measurable fundamental domain of finite
  measure when the quotient is compact and the invariant measure is finite on compact sets.

## Provenance

The statement of `Subgroup.exists_isFundamentalDomain_measure_lt_top` is adapted from
`New.isFiniteMeasure_quotMeasure_of_cocompact` (file `src/Lib/Adelic/QuotientMeasure/Basic.lean`)
in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
There finiteness is stated for a quotient measure built from a cutoff weight; here it is stated
for a measurable fundamental domain. The proofs are new here.

## References

* Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015,
  Proposition 4.1.18.
-/

public section

open MeasureTheory Measure Set
open scoped ENNReal Pointwise

namespace Subgroup

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
  [SecondCountableTopology T] [T2Space T] (Λ : Subgroup T) [DiscreteTopology Λ]

/-- A discrete subgroup `Λ` of a second countable locally compact Hausdorff group `T` has a
measurable fundamental domain for its left action on `T`, for every measure. -/
theorem exists_isFundamentalDomain_mul_left [MeasurableSpace T] [OpensMeasurableSpace T]
    (μ : Measure T) :
    ∃ D : Set T, MeasurableSet D ∧ IsFundamentalDomain Λ D μ := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have := Λ.properlyDiscontinuousSMul_of_tendsto_cofinite
    (Λ.tendsto_coe_cofinite_of_isDiscrete (isDiscrete_iff_discreteTopology.mpr ‹_›))
  -- Left multiplication is free, so every point lies in the free locus.
  have hfree : (TauCeti.freeLocus Λ T : Set T) = univ := by
    ext x
    simp [TauCeti.mem_freeLocus]
  obtain ⟨D, hDm, -, hD⟩ :=
    exists_isFundamentalDomain_of_properlyDiscontinuousSMul (G := Λ) μ (by simp [hfree])
  exact ⟨D, hDm, hD⟩

omit [LocallyCompactSpace T] in
/-- If a compact set `C` meets every coset `Λ x` of a discrete subgroup `Λ` of a second countable
locally compact Hausdorff group `T`, then `C` contains a measurable set that is a fundamental domain
for the left action of `Λ` on `T`, for every measure at once. -/
theorem exists_isFundamentalDomain_subset_of_isCompact [MeasurableSpace T] [BorelSpace T]
    {C : Set T} (hC : IsCompact C) (hΛC : (Λ : Set T) * C = univ) :
    ∃ D ⊆ C, MeasurableSet D ∧ ∀ μ : Measure T, IsFundamentalDomain Λ D μ := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  -- `C` meets every coset in a finite nonempty set, so it contains coset representatives.
  obtain ⟨n, hn⟩ := Λ.exists_forall_encard_smul_mem_le hC
  obtain ⟨D, hDC, hD, -, hfund⟩ := Λ.exists_measurableSet_subset_isFundamentalDomain
    hC.measurableSet (fun x ↦ by
      obtain ⟨l, hl, c, hc, rfl⟩ : x ∈ (Λ : Set T) * C := hΛC.ge (mem_univ x)
      exact ⟨⟨l⁻¹, Λ.inv_mem hl⟩, by simpa using hc⟩) fun x ↦
        Set.encard_ne_top_iff.mp ((hn x).trans_lt (ENat.natCast_lt_top n)).ne
  exact ⟨D, hDC, hD, hfund⟩

/-- A discrete subgroup `Λ` of a second countable locally compact Hausdorff group `T` has a
fundamental domain for its left action on `T`, for every measure: the class
`HasFundamentalDomain`, as `Subgroup.hasFundamentalDomain_op` gives it for the right action. -/
theorem hasFundamentalDomain_mul_left [MeasurableSpace T] [OpensMeasurableSpace T]
    (μ : Measure T) : HasFundamentalDomain Λ T μ :=
  ⟨(Λ.exists_isFundamentalDomain_mul_left μ).imp fun _ ↦ And.right⟩

/-- A discrete additive subgroup `Λ` of a second countable locally compact Hausdorff additive group
`T` has an additive fundamental domain for its left action on `T`, for every measure. -/
theorem _root_.AddSubgroup.hasAddFundamentalDomain_add_left
    {A : Type*} [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
    [SecondCountableTopology A] [T2Space A] (Λ : AddSubgroup A) [DiscreteTopology Λ]
    [MeasurableSpace A] [OpensMeasurableSpace A] (μ : Measure A) :
    HasAddFundamentalDomain Λ A μ := by
  -- Transfer `Subgroup.hasFundamentalDomain_mul_left` across `Multiplicative A`, which is
  -- definitionally `A` (and `Λ.toSubgroup` has the same carrier as `Λ`). The topological and
  -- measurable instances, the `ae` filter of `μ`, and the left action of `Λ.toSubgroup` on
  -- `Multiplicative A` all agree definitionally with those for the left additive action of `Λ` on
  -- `A`, which is what the `‹…›` casts and the final `IsAddFundamentalDomain` constructor rely on.
  let : TopologicalSpace (Multiplicative A) := ‹TopologicalSpace A›
  let : MeasurableSpace (Multiplicative A) := ‹MeasurableSpace A›
  have : T2Space (Multiplicative A) := ‹T2Space A›
  have : LocallyCompactSpace (Multiplicative A) := ‹LocallyCompactSpace A›
  have : SecondCountableTopology (Multiplicative A) := ‹SecondCountableTopology A›
  have : IsTopologicalGroup (Multiplicative A) :=
    { continuous_mul := continuous_add (M := A)
      continuous_inv := continuous_neg (G := A) }
  have : OpensMeasurableSpace (Multiplicative A) := ‹OpensMeasurableSpace A›
  have : DiscreteTopology Λ.toSubgroup := ‹DiscreteTopology Λ›
  obtain ⟨s, hs⟩ := (Λ.toSubgroup.hasFundamentalDomain_mul_left
    (μ : Measure (Multiplicative A))).ExistsIsFundamentalDomain
  exact ⟨s, hs.nullMeasurableSet, hs.ae_covers, hs.aedisjoint⟩

attribute [to_additive existing] hasFundamentalDomain_mul_left

/-- A group `H` acting on a second countable locally compact Hausdorff group `T` by
`h • x = j h * x`, through an injective homomorphism `j : H →* T` with discrete image, has a
fundamental domain for every measure on `T`: one for the image `j.range` serves. -/
theorem _root_.MonoidHom.hasFundamentalDomain_mul_left [MeasurableSpace T]
    [OpensMeasurableSpace T] {H : Type*} [Group H] [MulAction H T] (j : H →* T)
    (hj : Function.Injective j) [DiscreteTopology j.range]
    (h_smul : ∀ (h : H) (x : T), h • x = j h * x) (μ : Measure T) : HasFundamentalDomain H T μ := by
  obtain ⟨s, hs⟩ := (j.range.hasFundamentalDomain_mul_left μ).ExistsIsFundamentalDomain
  refine ⟨s, hs.preimage_of_equiv (f := id) (.id μ) (MonoidHom.ofInjective hj).symm.bijective
    fun γ x ↦ ?_⟩
  -- the element of `H` corresponding to `γ ∈ j.range` acts on `T` as `γ` does
  have hγ : j ((MonoidHom.ofInjective hj).symm γ) = γ := by
    rw [← MonoidHom.ofInjective_apply hj, MulEquiv.apply_symm_apply]
  simp only [id, h_smul, hγ, Subgroup.smul_def, smul_eq_mul]

variable [CompactSpace (MulAction.orbitRel.Quotient Λ T)]

/-- A discrete subgroup `Λ` of a second countable locally compact Hausdorff group, with compact
quotient `Λ\T`, has a measurable fundamental domain of finite measure for its left action, for
every `Λ`-invariant measure that is finite on compact sets. -/
theorem exists_isFundamentalDomain_measure_lt_top [MeasurableSpace T] [BorelSpace T]
    (μ : Measure T) [SMulInvariantMeasure Λ T μ] [IsFiniteMeasureOnCompacts μ] :
    ∃ D : Set T, MeasurableSet D ∧ IsFundamentalDomain Λ D μ ∧ μ D < ∞ := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨D, hDm, hD⟩ := Λ.exists_isFundamentalDomain_mul_left μ
  exact ⟨D, hDm, hD, hD.measure_lt_top_of_compactSpace⟩

end Subgroup
