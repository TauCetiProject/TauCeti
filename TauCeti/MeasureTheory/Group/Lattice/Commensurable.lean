/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Lattice
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import TauCeti.Topology.Algebra.GroupAction.Cocompact

/-!
# Commensurable lattices

Let `G` be a second countable, locally compact Hausdorff group with a right invariant Haar measure
`μ`. If `Γ ≤ Λ` are subgroups and `Λ` is discrete, then `Γ` is a lattice exactly when `Λ` is a
lattice and `Γ` has finite index in `Λ`, and then the covolume of `Γ` is `[Λ : Γ]` times that of
`Λ`. So a subgroup of finite index in a lattice is a lattice, every discrete subgroup containing a
lattice is a lattice, and commensurable subgroups are lattices together. Conjugate subgroups are
lattices together, with the same covolume. The same statements hold for uniform lattices.

Discreteness of `Λ` is automatic when `Γ` is discrete of finite index in `Λ`, but not in general:
`G` itself contains every lattice.

## Main results

* `Subgroup.isLattice_iff_isLattice_and_isFiniteRelIndex`: for `Γ ≤ Λ` with `Λ` discrete, `Γ` is a
  lattice exactly when `Λ` is a lattice and `Γ` has finite index in `Λ`.
* `Subgroup.covolume_op_eq_relIndex_mul_covolume_op`: `covol Γ = [Λ : Γ] · covol Λ`.
* `Subgroup.Commensurable.isLattice_iff`, `Subgroup.Commensurable.isUniformLattice_iff`:
  commensurable subgroups are (uniform) lattices together.
* `Subgroup.isLattice_conjAct_smul_iff`, `Subgroup.isUniformLattice_conjAct_smul_iff`,
  `Subgroup.covolume_op_conjAct_smul`: conjugate subgroups are (uniform) lattices together and have
  the same covolume.

## References

* Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, §4.1.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace G] [IsTopologicalGroup G]
  [BorelSpace G] {Γ Λ : Subgroup G} {μ : Measure G}

namespace Subgroup

omit [MeasurableSpace G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Passing to the opposite group preserves relative indices. -/
private theorem relIndex_op_op (Γ Λ : Subgroup G) : Γ.op.relIndex Λ.op = Γ.relIndex Λ := by
  have hΓ : Γ.op.comap (MulEquiv.inv' G).toMonoidHom = Γ := by ext; simp
  have hΛ : Λ.map (MulEquiv.inv' G).toMonoidHom = Λ.op := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨x.unop⁻¹, inv_mem hx, by simp⟩⟩
    rintro ⟨l, hl, rfl⟩
    simpa using hl
  rw [← hΛ, ← relIndex_comap, hΓ]

/-! ### Subgroups and overgroups of lattices -/

section SecondCountable

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

omit [MeasurableSpace G] [IsTopologicalGroup G] [BorelSpace G] [T2Space G]
  [LocallyCompactSpace G] in
/-- A discrete subgroup is countable, as a subgroup of the opposite group. -/
private theorem countable_op (Λ : Subgroup G) [DiscreteTopology Λ] : Countable Λ.op :=
  have : Countable Λ := countable_of_Lindelof_of_discrete
  (equivOp Λ).symm.injective.countable

/-- **The covolume of a subgroup of finite index**: if `Γ` has finite index in the discrete subgroup
`Λ`, then `covol Γ = [Λ : Γ] · covol Λ`. -/
theorem covolume_op_eq_relIndex_mul_covolume_op [μ.IsMulRightInvariant] [DiscreteTopology Λ]
    (h : Γ ≤ Λ) [Γ.IsFiniteRelIndex Λ] :
    covolume Γ.op G μ = Γ.relIndex Λ * covolume Λ.op G μ := by
  have := Λ.hasFundamentalDomain_op μ
  have := Λ.countable_op
  have : Γ.op.IsFiniteRelIndex Λ.op :=
    ⟨by rw [relIndex_op_op]; exact IsFiniteRelIndex.relIndex_ne_zero⟩
  rw [covolume_eq_index_mul_covolume (op_le_op_iff.2 h), ← relIndex, relIndex_op_op]

/-- **Lattices in a discrete subgroup**: for `Γ ≤ Λ` with `Λ` discrete, `Γ` is a lattice in `G`
exactly when `Λ` is a lattice and `Γ` has finite index in `Λ`. -/
theorem isLattice_iff_isLattice_and_isFiniteRelIndex [DiscreteTopology Λ] (h : Γ ≤ Λ) :
    Γ.IsLattice μ ↔ Λ.IsLattice μ ∧ Γ.IsFiniteRelIndex Λ := by
  have hd : DiscreteTopology Γ := DiscreteTopology.of_subset ‹DiscreteTopology Λ› h
  suffices H : ∀ [μ.IsHaarMeasure] [μ.IsMulRightInvariant],
      (Γ.IsLattice μ ↔ Λ.IsLattice μ ∧ Γ.IsFiniteRelIndex Λ) from
    ⟨fun hΓ ↦ have := hΓ.isHaarMeasure; have := hΓ.isMulRightInvariant; H.1 hΓ,
      fun hΛ ↦ have := hΛ.1.isHaarMeasure; have := hΛ.1.isMulRightInvariant; H.2 hΛ⟩
  intro _ _
  have := Λ.hasFundamentalDomain_op μ
  have := Λ.countable_op
  have hpos : covolume Λ.op G μ ≠ 0 := (covolume_pos (NeZero.ne μ)).ne'
  have key := covolume_ne_top_iff_of_le (μ := μ) (op_le_op_iff.2 h) hpos
  rw [isLattice_iff_discreteTopology_and_covolume_lt_top,
    isLattice_iff_discreteTopology_and_covolume_lt_top, lt_top_iff_ne_top, key, lt_top_iff_ne_top,
    finiteIndex_iff, ← relIndex, relIndex_op_op, isFiniteRelIndex_iff_relIndex_ne_zero]
  tauto

/-- **A subgroup of finite index in a lattice is a lattice.** -/
theorem IsLattice.of_le (hΛ : Λ.IsLattice μ) (h : Γ ≤ Λ) [Γ.IsFiniteRelIndex Λ] :
    Γ.IsLattice μ :=
  have := hΛ.discreteTopology
  (isLattice_iff_isLattice_and_isFiniteRelIndex h).2 ⟨hΛ, inferInstance⟩

/-- **A discrete subgroup containing a lattice is a lattice.** -/
theorem IsLattice.of_ge (hΓ : Γ.IsLattice μ) (h : Γ ≤ Λ) [DiscreteTopology Λ] : Λ.IsLattice μ :=
  ((isLattice_iff_isLattice_and_isFiniteRelIndex h).1 hΓ).1

/-- **A lattice has finite index in every discrete subgroup containing it.** -/
theorem IsLattice.isFiniteRelIndex (hΓ : Γ.IsLattice μ) (h : Γ ≤ Λ) [DiscreteTopology Λ] :
    Γ.IsFiniteRelIndex Λ :=
  ((isLattice_iff_isLattice_and_isFiniteRelIndex h).1 hΓ).2

/-- If `Γ` has finite index in `Λ`, then `Γ` and `Λ` are lattices together. -/
theorem isLattice_iff_of_isFiniteRelIndex (h : Γ ≤ Λ) [Γ.IsFiniteRelIndex Λ] :
    Γ.IsLattice μ ↔ Λ.IsLattice μ := by
  refine ⟨fun hΓ ↦ ?_, fun hΛ ↦ hΛ.of_le h⟩
  have := (discreteTopology_iff_of_isFiniteRelIndex h).1 hΓ.discreteTopology
  exact hΓ.of_ge h

/-- **Commensurable subgroups are lattices together.** -/
theorem Commensurable.isLattice_iff (h : Commensurable Γ Λ) : Γ.IsLattice μ ↔ Λ.IsLattice μ := by
  have : (Γ ⊓ Λ).IsFiniteRelIndex Γ := ⟨by rw [inf_relIndex_left]; exact h.right.relIndex_ne_zero⟩
  have : (Γ ⊓ Λ).IsFiniteRelIndex Λ := ⟨by rw [inf_relIndex_right]; exact h.left.relIndex_ne_zero⟩
  exact (isLattice_iff_of_isFiniteRelIndex inf_le_left).symm.trans
    (isLattice_iff_of_isFiniteRelIndex inf_le_right)

/-- **Commensurable subgroups are uniform lattices together.** -/
theorem Commensurable.isUniformLattice_iff (h : Commensurable Γ Λ) :
    Γ.IsUniformLattice μ ↔ Λ.IsUniformLattice μ := by
  rw [isUniformLattice_iff_isLattice_and_compactSpace,
    isUniformLattice_iff_isLattice_and_compactSpace, h.isLattice_iff, h.compactSpace_quotient_iff]

/-! ### Conjugate lattices -/

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsTopologicalGroup G] [TopologicalSpace G] [MeasurableSpace G] in
/-- In the opposite group, the conjugate `g Γ g⁻¹` is the conjugate of `Γ` by `op g⁻¹`. -/
private theorem op_conjAct_smul (g : G) (Γ : Subgroup G) :
    (ConjAct.toConjAct g • Γ).op = ConjAct.toConjAct (MulOpposite.op g⁻¹) • Γ.op := by
  ext x
  rw [mem_op, mem_pointwise_smul_iff_inv_smul_mem, mem_pointwise_smul_iff_inv_smul_mem, mem_op,
    ← ConjAct.toConjAct_inv, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul,
    ConjAct.toConjAct_smul]
  simp [mul_assoc]

/-- **Conjugate subgroups have the same covolume**, for a right invariant measure. -/
@[simp]
theorem covolume_op_conjAct_smul [μ.IsMulRightInvariant] [DiscreteTopology Γ] (g : G) :
    covolume (ConjAct.toConjAct g • Γ).op G μ = covolume Γ.op G μ := by
  have := Γ.countable_op
  have := (ConjAct.toConjAct g • Γ).countable_op
  obtain ⟨s, -, hs⟩ := Γ.exists_isFundamentalDomain_op μ
  rw [(hs.smul_of_eq_conjAct_pointwise_smul (measurePreserving_smul _ μ).quasiMeasurePreserving
    (op_conjAct_smul g Γ)).covolume_eq_volume, hs.covolume_eq_volume, measure_smul]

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

end SecondCountable

end Subgroup
