/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Basic

/-!
# Tents over sets

Let `X` be a pseudometric space. As in `TauCeti.MeasureTheory.Measure.Carleson.Basic`, the ambient
space for the upper half-space `X × (0, ∞)` is `X × ℝ`. The **tent** over a set `O ⊆ X` is
`T(O) = {(y, t) | 0 < t ∧ B(y, t) ⊆ O}` (`Set.tent`): the points of the upper half-space whose
ball lies in `O`. The set `O` is arbitrary; it need not be open.

Tents are the regions in the bound `ν (T(O)) ≤ C * μ O` for a Carleson measure `ν`, and in
Carleson's embedding through the inclusion `{|F| > s} ⊆ T({N F > s})`, where `N F` is the
nontangential maximal function of `F`. They are also the regions on which the atoms of tent
spaces are supported.

## Main results

* `Set.tent_iInter`, `Set.tent_inter`: tents commute with nonempty intersections.
* `Set.iUnion_tent_subset`, `Set.union_tent_subset`: a union of tents lies in the tent over the
  union.
* `Set.measurableSet_tent`: the tent over any set is measurable.
* `TauCeti.Carleson.carlesonBox_subset_tent_ball`: the Carleson box over `B(x, r)` lies in the tent
  over `B(x, 2 * r)`.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.2.
-/

public section

open Metric Set

namespace Set

variable {X : Type*} [PseudoMetricSpace X]

/-- The **tent** over a set `O ⊆ X`: `T(O) = {(y, t) | 0 < t ∧ B(y, t) ⊆ O}`. -/
def tent (O : Set X) : Set (X × ℝ) :=
  {p : X × ℝ | 0 < p.2 ∧ ball p.1 p.2 ⊆ O}

/-- Unfolding lemma for `Set.tent`. -/
theorem tent_def (O : Set X) : tent O = {p : X × ℝ | 0 < p.2 ∧ ball p.1 p.2 ⊆ O} := (rfl)

/-- Membership characterization for `Set.tent`. -/
@[simp]
theorem mem_tent {O : Set X} {p : X × ℝ} : p ∈ tent O ↔ 0 < p.2 ∧ ball p.1 p.2 ⊆ O := Iff.rfl

/-- The tent over `O` lies in the part `O × (0, ∞)` of the upper half-space above `O`. -/
theorem tent_subset_prod (O : Set X) : tent O ⊆ O ×ˢ Ioi 0 := fun _ hp =>
  have h := mem_tent.1 hp
  mem_prod.2 ⟨h.2 (mem_ball_self h.1), mem_Ioi.2 h.1⟩

/-- The tent over the empty set is empty. -/
@[simp]
theorem tent_empty : tent (∅ : Set X) = ∅ :=
  subset_empty_iff.1 <| by simpa only [empty_prod] using tent_subset_prod (∅ : Set X)

/-- The tent over the whole space is the open upper half-space `X × (0, ∞)`. -/
@[simp]
theorem tent_univ : tent (univ : Set X) = univ ×ˢ Ioi 0 := by
  ext p
  simp

/-- Tents are monotone in the base set. -/
@[gcongr]
theorem tent_mono {O₁ O₂ : Set X} (h : O₁ ⊆ O₂) : tent O₁ ⊆ tent O₂ := fun _ hp =>
  mem_tent.2 ⟨(mem_tent.1 hp).1, (mem_tent.1 hp).2.trans h⟩

/-- The tent over the intersection of a nonempty family of sets is the intersection of the tents.
For the empty family the left side is the upper half-space and the right side is all of `X × ℝ`. -/
@[simp]
theorem tent_iInter {ι : Sort*} [Nonempty ι] (O : ι → Set X) :
    tent (⋂ i, O i) = ⋂ i, tent (O i) := by
  ext p
  simp only [mem_tent, mem_iInter, subset_iInter_iff, forall_and, forall_const]

/-- The tent over the intersection of two sets is the intersection of the two tents. -/
@[simp]
theorem tent_inter (O₁ O₂ : Set X) : tent (O₁ ∩ O₂) = tent O₁ ∩ tent O₂ := by
  ext p
  simp only [mem_tent, mem_inter_iff, subset_inter_iff]
  exact and_and_left

/-- The union of the tents over a family of sets lies in the tent over the union. The inclusion can
be strict: a ball may lie in the union without lying in one member of the family. -/
theorem iUnion_tent_subset {ι : Sort*} (O : ι → Set X) : ⋃ i, tent (O i) ⊆ tent (⋃ i, O i) :=
  iUnion_subset fun i => tent_mono (subset_iUnion O i)

/-- The union of two tents lies in the tent over the union. -/
theorem union_tent_subset (O₁ O₂ : Set X) : tent O₁ ∪ tent O₂ ⊆ tent (O₁ ∪ O₂) :=
  union_subset (tent_mono subset_union_left) (tent_mono subset_union_right)

/-- The tent over any set `O`, measurable or not, is measurable: it is the intersection of the open
upper half-space with the closed set of all `(y, t)` such that `t ≤ d(z, y)` for every `z ∉ O`. -/
@[simp, measurability]
theorem measurableSet_tent [MeasurableSpace X] [OpensMeasurableSpace X] (O : Set X) :
    MeasurableSet (tent O) := by
  have key : tent O = Prod.snd ⁻¹' Ioi 0 ∩ ⋂ z ∈ Oᶜ, {p : X × ℝ | p.2 ≤ dist z p.1} := by
    ext p
    simp only [mem_tent, mem_inter_iff, mem_preimage, mem_Ioi, mem_iInter₂, mem_compl_iff,
      mem_ofPred_eq, and_congr_right_iff]
    exact fun _ => ⟨fun h z hz => not_lt.1 fun hd => hz (h (mem_ball.2 hd)),
      fun h z hz => by_contra fun hzO => (mem_ball.1 hz).not_ge (h z hzO)⟩
  rw [key]
  exact MeasurableSet.inter (measurable_snd measurableSet_Ioi) <| IsClosed.measurableSet <|
    isClosed_biInter fun z _ => isClosed_le continuous_snd (continuous_const.dist continuous_fst)

end Set

namespace TauCeti.Carleson

variable {X : Type*} [PseudoMetricSpace X]

/-- The Carleson box over `B(x, r)` lies in the tent over the doubled ball `B(x, 2 * r)`. -/
theorem carlesonBox_subset_tent_ball (x : X) (r : ℝ) :
    carlesonBox x r ⊆ (ball x (2 * r)).tent := by
  intro p hp
  obtain ⟨hdist, hpos, hlt⟩ := mem_carlesonBox.1 hp
  refine mem_tent.2 ⟨hpos, ball_subset_ball' ?_⟩
  rw [two_mul]
  exact (add_lt_add hlt hdist).le

end TauCeti.Carleson
