/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Order.CompleteLattice.ProdLex
import TauCeti.Topology.Instances.Real.Characterization
import TauCeti.Topology.Order.Compact
import TauCeti.Topology.Order.ProdLex

/-!
# Orders that are not the unit interval

A nontrivial linear order in which every set has a least upper bound and which has a countable
order-dense subset is order isomorphic to `Set.Icc (0 : ℝ) 1`
(`TauCeti.nonempty_orderIso_Icc_of_isLUB`), and a nontrivial linearly ordered space that is compact,
connected and separable is homeomorphic to the unit interval
(`TauCeti.nonempty_homeomorph_unitInterval_of_compactSpace`). The orders in this file show that
separability, the existence of suprema and order density cannot be dropped.

* *Separability.* The unit square with the lexicographic order is compact and connected for its
  order topology, but it is not separable, no countable subset of it is order-dense, and it is not
  homeomorphic to the unit interval.
* *Suprema.* The rationals of `[0, 1]` are countable and densely ordered, so they are an order-dense
  subset of themselves, but some set of them has no least upper bound. The half-open interval
  `[0, 1)` has a least element and lacks a least upper bound of the whole order, so it is isomorphic
  neither to `[0, 1]` nor to `ℝ`.
* *Order density.* In `[0, 1] ∪ [2, 3]` every set has a least upper bound, and a countable subset
  meets every nonempty open interval, but no subset is order-dense, because the interval `(1, 2)` is
  empty.

## References

* J. G. Hocking, G. S. Young, *Topology*, Addison-Wesley, 1961, Chapter 2 (the arc as an ordered
  continuum).
-/

public section

open Set TopologicalSpace unitInterval

namespace TauCeti

/-- The unit interval is uncountable. -/
private theorem uncountable_unitInterval : Uncountable I :=
  ⟨by simp [← Cardinal.mk_le_aleph0_iff, Cardinal.aleph0_lt_continuum]⟩

/-! ### The lexicographically ordered square -/

namespace LexSquare

/-- The order topology of the lexicographically ordered unit square. -/
scoped instance instTopologicalSpace : TopologicalSpace (I ×ₗ I) := Preorder.topology _

scoped instance instOrderTopology : OrderTopology (I ×ₗ I) := ⟨rfl⟩

/-- The lexicographically ordered unit square is compact for its order topology. -/
theorem compactSpace : CompactSpace (I ×ₗ I) :=
  inferInstance

/-- The lexicographically ordered unit square is connected for its order topology. -/
theorem connectedSpace : ConnectedSpace (I ×ₗ I) where
  toPreconnectedSpace := inferInstance
  toNonempty := inferInstance

/-- The lexicographically ordered unit square is not separable for its order topology. -/
theorem not_separableSpace : ¬ SeparableSpace (I ×ₗ I) := fun h ↦
  uncountable_unitInterval.not_countable (Prod.Lex.separableSpace_iff.1 h).1

/-- The lexicographically ordered unit square is not homeomorphic to the unit interval, although it
is a compact and connected linearly ordered space: separability is needed to characterise the unit
interval among ordered spaces. -/
theorem isEmpty_homeomorph_unitInterval : IsEmpty ((I ×ₗ I) ≃ₜ I) :=
  ⟨fun e ↦ not_separableSpace
    (e.symm.surjective.denseRange.separableSpace e.symm.continuous)⟩

/-- No countable subset of the lexicographically ordered unit square is order-dense. -/
theorem not_countable_of_orderDense {D : Set (I ×ₗ I)}
    (hD : ∀ a b, a < b → ∃ d ∈ D, a < d ∧ d < b) : ¬ D.Countable := fun hc ↦
  not_separableSpace ⟨D, hc, dense_of_exists_between hD⟩

end LexSquare

/-! ### The rationals of the unit interval -/

/-- The rationals of `[0, 1]` are not order isomorphic to `[0, 1]`: they are countable. -/
theorem isEmpty_orderIso_Icc_rat : IsEmpty (Icc (0 : ℚ) 1 ≃o Icc (0 : ℝ) 1) :=
  ⟨fun e ↦ uncountable_unitInterval.not_countable e.symm.injective.countable⟩

/-- Some set of rationals of `[0, 1]` has no least upper bound among them. Suprema are the only
hypothesis of Cantor's characterisation that this order lacks: it is nontrivial, countable and
densely ordered, so it is a countable order-dense subset of itself. -/
theorem exists_forall_not_isLUB_Icc_rat : ∃ s : Set (Icc (0 : ℚ) 1), ∀ a, ¬ IsLUB s a := by
  by_contra! h
  have : Nontrivial (Icc (0 : ℚ) 1) := ⟨0, 1, zero_ne_one⟩
  exact not_nonempty_iff.2 isEmpty_orderIso_Icc_rat <| nonempty_orderIso_Icc_of_isLUB h
    countable_univ fun _ _ hab ↦ (exists_between hab).imp fun _ hd ↦ ⟨mem_univ _, hd⟩

/-! ### The half-open interval -/

/-- The half-open interval `[0, 1)` has no greatest element, that is, the whole order has no least
upper bound. -/
theorem not_isLUB_univ_Ico (a : Ico (0 : ℝ) 1) : ¬ IsLUB univ a := fun h ↦
  not_isMax a (isTop_iff_isMax.1 fun b ↦ h.1 (mem_univ b))

/-- The half-open interval `[0, 1)` is not order isomorphic to `[0, 1]`: it has no greatest
element. -/
theorem isEmpty_orderIso_Ico_Icc : IsEmpty (Ico (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1) :=
  ⟨fun e ↦ not_isLUB_univ_Ico (e.symm ⊤) ⟨fun _ _ ↦ e.le_symm_apply.2 le_top, fun _ hu ↦
    hu (mem_univ _)⟩⟩

/-- The half-open interval `[0, 1)` is not order isomorphic to `ℝ`: it has a least element. -/
theorem isEmpty_orderIso_Ico_real : IsEmpty (Ico (0 : ℝ) 1 ≃o ℝ) :=
  ⟨fun e ↦ not_isMin (e ⟨0, by simp⟩) fun b _ ↦ e.le_symm_apply.1 (e.symm b).property.1⟩

/-! ### Two disjoint intervals -/

/-- Every subset of `[0, 1] ∪ [2, 3]` has a least upper bound in it. -/
theorem exists_isLUB_Icc_union_Icc (s : Set ↥(Icc (0 : ℝ) 1 ∪ Icc 2 3)) : ∃ a, IsLUB s a :=
  have : CompactSpace ↥(Icc (0 : ℝ) 1 ∪ Icc 2 3) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.union isCompact_Icc)
  have : Nonempty ↥(Icc (0 : ℝ) 1 ∪ Icc 2 3) := ⟨0, by simp⟩
  exists_isLUB_of_compactSpace

/-- Some countable subset of `[0, 1] ∪ [2, 3]` meets every nonempty open interval of it. -/
theorem exists_countable_inter_Ioo_nonempty_Icc_union_Icc :
    ∃ D : Set ↥(Icc (0 : ℝ) 1 ∪ Icc 2 3), D.Countable ∧
      ∀ a b, (Ioo a b).Nonempty → (Ioo a b ∩ D).Nonempty :=
  let ⟨D, hc, hD⟩ := exists_countable_dense ↥(Icc (0 : ℝ) 1 ∪ Icc 2 3)
  ⟨D, hc, fun _ _ h ↦ hD.inter_open_nonempty _ isOpen_Ioo h⟩

/-- No subset of `[0, 1] ∪ [2, 3]` is order-dense, because no element lies between `1` and `2`. -/
theorem not_orderDense_Icc_union_Icc (D : Set ↥(Icc (0 : ℝ) 1 ∪ Icc 2 3)) :
    ¬ ∀ a b, a < b → ∃ d ∈ D, a < d ∧ d < b := fun h ↦ by
  obtain ⟨⟨d, hd⟩, -, h1, h2⟩ := h ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ (by simp)
  rw [Subtype.mk_lt_mk] at h1 h2
  exact hd.elim (fun hd ↦ hd.2.not_gt h1) fun hd ↦ hd.1.not_gt h2

/-- The order `[0, 1] ∪ [2, 3]` is not isomorphic to `[0, 1]`, although it has all suprema and a
countable subset that meets every nonempty open interval: in Cantor's characterisation the countable
set has to meet every interval `(a, b)` with `a < b`. -/
theorem isEmpty_orderIso_Icc_union_Icc :
    IsEmpty (↥(Icc (0 : ℝ) 1 ∪ Icc 2 3) ≃o Icc (0 : ℝ) 1) :=
  ⟨fun e ↦ not_orderDense_Icc_union_Icc univ fun _ _ hab ↦
    let ⟨d, h1, h2⟩ := exists_between (e.lt_iff_lt.2 hab)
    ⟨e.symm d, mem_univ _, e.lt_symm_apply.2 h1, e.symm_apply_lt.2 h2⟩⟩

end TauCeti

end
