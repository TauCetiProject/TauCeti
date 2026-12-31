/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.Constructions.Setoid.Exchangeable
public import TauCeti.Probability.MassPartition
-- Proof-only: reading finitely many coordinates of a product measure.
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure

/-!
# Kingman's paintbox

Let `s` be a mass partition. Lay its masses end to end in `[0, 1]`: the `k`-th *box*
`TauCeti.MassPartition.box s k` is the half-open interval `[s₀ + ⋯ + s_{k-1}, s₀ + ⋯ + s_k)` of
length `s k`, and the part of `[0, 1]` outside all boxes has length the dust of `s`. Throw
independent uniform points `uᵢ` of `[0, 1]`, one for each label `i : ℕ`, and put two labels in
the same block when their points fall in the same box. A label whose point falls in no box is a
singleton. The law of the resulting random partition of `ℕ` is the *paintbox* `TauCeti.paintbox s`.

Paintboxes are the building blocks of Kingman's representation theorem, by which every
exchangeable probability law of a random partition of `ℕ` is a mixture `TauCeti.paintbox ∘ₘ ν` of
paintboxes over a probability law `ν` of mass partitions. This file constructs the paintbox
kernel, shows that paintboxes and their mixtures are exchangeable, and computes the probability of
each finite restriction of a paintbox.

## Main definitions

* `TauCeti.MassPartition.box s k`: the `k`-th box of a mass partition.
* `TauCeti.MassPartition.boxIndex s x`: the box containing `x : ℝ`, or `none` when `x` lies in
  no box.
* `TauCeti.paintboxSetoid c`: the partition of the labels by a colouring `c : ι → Option κ`, in
  which labels of the same colour `some k` form a block and each label of colour `none` is a
  singleton.
* `TauCeti.paintbox`: the paintbox, a Markov kernel from mass partitions to partitions of `ℕ`.
* `TauCeti.IsBoxAssignment p a`: `a` sends the blocks of `p` to distinct boxes, or singleton
  blocks to the dust. `TauCeti.boxAssignmentEquiv` identifies these assignments with the colourings
  whose partition by colour is `p`.

## Main statements

* `TauCeti.map_comap_paintbox`: the paintbox is invariant under restriction along every
  injection `ℕ → ℕ`; in particular it is exchangeable (`TauCeti.isPartitionExchangeable_paintbox`),
  and so is every mixture of paintboxes (`TauCeti.isPartitionExchangeable_comp_paintbox`).
* `TauCeti.paintbox_preimage_comap_val_singleton`: the probability that the paintbox restricts to
  a given partition `p` of the first `n` labels is the sum, over the colourings
  `c : Fin n → Option ℕ` inducing `p`, of `∏ₐ w (c a)`, where `w (some k) = s k` and
  `w none` is the dust of `s`.
* `TauCeti.paintbox_preimage_comap_val_singleton_eq_tsum_isBoxAssignment`: the same probability as
  a sum over the box assignments of the blocks of `p`: each block goes to its own box, or to the
  dust if it is a singleton, and contributes `s k ^ #block` for box `k` and the dust for the dust.
* `TauCeti.paintbox_zero`: the paintbox of pure dust is the partition into singletons.

## References

* J. Bertoin, *Random Fragmentation and Coagulation Processes*, Cambridge Studies in Advanced
  Mathematics **102**, Cambridge University Press, 2006, Section 2.3.2 and Lemma 2.7.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  2006, Section 2.2.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset Function
open scoped ENNReal unitInterval

namespace TauCeti

/-! ### Boxes of a mass partition -/

namespace MassPartition

/-- The `k`-th *box* of a mass partition `s`: the half-open interval
`[s₀ + ⋯ + s_{k-1}, s₀ + ⋯ + s_k)` of length `s k`. The boxes are disjoint subsets of `[0, 1]`,
listed from left to right. -/
def box (s : MassPartition) (k : ℕ) : Set ℝ :=
  Ico (∑ j ∈ range k, (s : ℕ → ℝ) j) (∑ j ∈ range (k + 1), (s : ℕ → ℝ) j)

variable {s : MassPartition}

theorem mem_box_iff {k : ℕ} {x : ℝ} :
    x ∈ s.box k ↔
      ∑ j ∈ range k, (s : ℕ → ℝ) j ≤ x ∧ x < ∑ j ∈ range (k + 1), (s : ℕ → ℝ) j :=
  Iff.rfl

theorem measurableSet_box (k : ℕ) : MeasurableSet (s.box k) :=
  measurableSet_Ico

/-- The boxes of a mass partition are pairwise disjoint. -/
theorem pairwise_disjoint_box : Pairwise (Disjoint on s.box) :=
  Monotone.pairwise_disjoint_on_Ico_succ <| monotone_nat_of_le_succ fun k => by
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (s.property.nonneg k)

/-- The boxes of a mass partition lie in `[0, 1]`. -/
theorem box_subset_Icc (k : ℕ) : s.box k ⊆ Icc 0 1 :=
  Ico_subset_Icc_self.trans <|
    Icc_subset_Icc (sum_nonneg fun j _ => s.property.nonneg j) (s.property.sum_range_le_one _)

/-- The `k`-th box of `s` has length `s k`. -/
theorem volume_box (k : ℕ) : volume (s.box k) = ENNReal.ofReal ((s : ℕ → ℝ) k) := by
  rw [box, Real.volume_Ico, sum_range_succ, add_sub_cancel_left]

open Classical in
/-- The box of the mass partition `s` containing `x`, or `none` when `x` lies in no box. -/
noncomputable def boxIndex (s : MassPartition) (x : ℝ) : Option ℕ :=
  if h : ∃ k, x ∈ s.box k then some (Nat.find h) else none

@[simp]
theorem boxIndex_eq_some_iff {x : ℝ} {k : ℕ} : s.boxIndex x = some k ↔ x ∈ s.box k := by
  classical
  unfold boxIndex
  split_ifs with h
  · rw [Option.some.injEq]
    refine ⟨fun hk => hk ▸ Nat.find_spec h, fun hk => ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (pairwise_disjoint_box hne) (Nat.find_spec h) hk
  · exact iff_of_false (by simp) fun hk => h ⟨k, hk⟩

@[simp]
theorem boxIndex_eq_none_iff {x : ℝ} : s.boxIndex x = none ↔ ∀ k, x ∉ s.box k := by
  rw [← not_iff_not, ← ne_eq, Option.ne_none_iff_exists']
  simp [boxIndex_eq_some_iff]

/-- The event that the box index of a point is `some k` is jointly measurable in the mass
partition and the point. -/
theorem measurableSet_setOf_boxIndex_eq_some (k : ℕ) :
    MeasurableSet {p : MassPartition × ℝ | p.1.boxIndex p.2 = some k} := by
  have hS (m : ℕ) : Measurable fun p : MassPartition × ℝ => ∑ j ∈ range m, (p.1 : ℕ → ℝ) j :=
    Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply j).comp (measurable_subtypeVal.comp measurable_fst)
  simp_rw [boxIndex_eq_some_iff, mem_box_iff, ofPred_and]
  exact (measurableSet_le (hS k) measurable_snd).inter
    (measurableSet_lt measurable_snd (hS (k + 1)))

/-- The event that the box index of a point is `c` is jointly measurable in the mass partition and
the point. -/
theorem measurableSet_setOf_boxIndex_eq (c : Option ℕ) :
    MeasurableSet {p : MassPartition × ℝ | p.1.boxIndex p.2 = c} := by
  cases c with
  | some k => exact measurableSet_setOf_boxIndex_eq_some k
  | none =>
    have h : {p : MassPartition × ℝ | p.1.boxIndex p.2 = none} =
        (⋃ k, {p : MassPartition × ℝ | p.1.boxIndex p.2 = some k})ᶜ := by
      ext p
      simp
    rw [h]
    exact (MeasurableSet.iUnion measurableSet_setOf_boxIndex_eq_some).compl

/-- The points of `ℝ` with a given box index form a measurable set. -/
theorem measurableSet_setOf_boxIndex_eq' (s : MassPartition) (c : Option ℕ) :
    MeasurableSet {x : ℝ | s.boxIndex x = c} :=
  measurableSet_setOf_boxIndex_eq c |>.preimage measurable_prodMk_left

/-- A uniform point of `[0, 1]` falls in the `k`-th box of `s` with probability `s k`, and in no
box with probability the dust of `s`. -/
theorem volume_setOf_boxIndex_eq (s : MassPartition) (c : Option ℕ) :
    volume {x : I | s.boxIndex x = c} = ENNReal.ofReal (c.elim s.dust (s : ℕ → ℝ)) := by
  have hpre (c : Option ℕ) :
      volume {x : I | s.boxIndex x = c} = volume ({x : ℝ | s.boxIndex x = c} ∩ Icc 0 1) := by
    rw [← Set.preimage_ofPred_eq (p := fun x : ℝ => s.boxIndex x = c) (f := Subtype.val),
      unitInterval.measurePreserving_subtypeVal.measure_preimage
        (measurableSet_setOf_boxIndex_eq' s c).nullMeasurableSet,
      Measure.restrict_apply' measurableSet_Icc]
  have hsome (k : ℕ) : volume {x : I | s.boxIndex x = some k} = ENNReal.ofReal ((s : ℕ → ℝ) k) := by
    rw [hpre, ← volume_box k]
    congr 1
    ext x
    simpa [boxIndex_eq_some_iff] using fun hx => box_subset_Icc k hx
  cases c with
  | some k => exact hsome k
  | none =>
    have hU : {x : I | s.boxIndex x = none} = (⋃ k, {x : I | s.boxIndex x = some k})ᶜ := by
      ext x
      simp
    have hm (k : ℕ) : MeasurableSet {x : I | s.boxIndex x = some k} :=
      measurableSet_setOf_boxIndex_eq' s (some k) |>.preimage measurable_subtypeVal
    have hdisj : Pairwise (Disjoint on fun k => {x : I | s.boxIndex x = some k}) :=
      fun k l hkl => Set.disjoint_left.2 fun x hk hl => hkl (Option.some.inj (hk.symm.trans hl))
    rw [hU, measure_compl (MeasurableSet.iUnion hm) (measure_ne_top _ _), measure_iUnion hdisj hm,
      measure_univ]
    simp_rw [hsome]
    rw [← ENNReal.ofReal_tsum_of_nonneg s.property.nonneg s.property.summable, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (tsum_nonneg s.property.nonneg)]
    simp [MassPartition.dust_def]

end MassPartition

/-! ### Partitions by colour -/

section paintboxSetoid

variable {ι κ : Type*}

/-- The partition of the labels `ι` by a colouring `c : ι → Option κ`: two labels are in the same
block when they are equal or have the same colour `some k`, so each label of colour `none` is a
singleton. -/
def paintboxSetoid (c : ι → Option κ) : Setoid ι :=
  Setoid.ker fun i => (c i).elim (Sum.inr i : κ ⊕ ι) Sum.inl

theorem paintboxSetoid_rel_iff {c : ι → Option κ} {i j : ι} :
    paintboxSetoid c i j ↔ i = j ∨ ∃ k, c i = some k ∧ c j = some k := by
  rw [paintboxSetoid, Setoid.ker_def]
  by_cases hij : i = j
  · simp [hij]
  · rcases c i with _ | k <;> rcases c j with _ | l <;> simp [hij, eq_comm]

/-- Restricting the partition by a colouring along an injection of labels gives the partition by
the restricted colouring. -/
theorem comap_paintboxSetoid {β : Type*} (c : ι → Option κ) {f : β → ι}
    (hf : Function.Injective f) : (paintboxSetoid c).comap f = paintboxSetoid (c ∘ f) := by
  ext i j
  simp [Setoid.comap_rel, paintboxSetoid_rel_iff, hf.eq_iff]

/-- With no colours, every label is a singleton. -/
@[simp]
theorem paintboxSetoid_none : paintboxSetoid (fun _ : ι => (none : Option κ)) = ⊥ := by
  ext i j
  simp [paintboxSetoid_rel_iff]

end paintboxSetoid

/-! ### The paintbox kernel -/

/-- Painting the labels `ℕ` by the mass partition `s` from the points `u : ℕ → [0, 1]` is jointly
measurable in `s` and `u`. -/
private theorem measurable_paintboxSetoid_boxIndex :
    Measurable fun p : MassPartition × (ℕ → I) =>
      paintboxSetoid fun i => p.1.boxIndex (p.2 i) := by
  refine Setoid.measurable_iff_rel.2 fun i j => measurableSet_setOfPred.1 ?_
  have hbox (i k : ℕ) :
      MeasurableSet {p : MassPartition × (ℕ → I) | p.1.boxIndex (p.2 i) = some k} :=
    MassPartition.measurableSet_setOf_boxIndex_eq_some k |>.preimage <|
      measurable_fst.prodMk
        (measurable_subtypeVal.comp ((measurable_pi_apply i).comp measurable_snd))
  have h : {p : MassPartition × (ℕ → I) | paintboxSetoid (fun i => p.1.boxIndex (p.2 i)) i j} =
      {_p | i = j} ∪
        ⋃ k, {p | p.1.boxIndex (p.2 i) = some k} ∩ {p | p.1.boxIndex (p.2 j) = some k} := by
    ext p
    simp [paintboxSetoid_rel_iff]
  rw [h]
  exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun k => (hbox i k).inter (hbox j k))

private theorem measurable_paintboxSetoid_boxIndex_left (s : MassPartition) :
    Measurable fun u : ℕ → I => paintboxSetoid fun i => s.boxIndex (u i) :=
  measurable_paintboxSetoid_boxIndex.comp measurable_prodMk_left

/-- **Kingman's paintbox**, the law of the random partition of `ℕ` painted by a mass partition `s`:
for independent uniform points `uᵢ` of `[0, 1]`, one for each label `i`, two labels are in the
same block when their points lie in the same box `TauCeti.MassPartition.box s k`, and a label
whose point lies in no box is a singleton. It is a Markov kernel from mass partitions to
partitions of `ℕ`. -/
noncomputable def paintbox : Kernel MassPartition (Setoid ℕ) where
  toFun s := (Measure.infinitePi fun _ : ℕ => (volume : Measure I)).map
    fun u => paintboxSetoid fun i => s.boxIndex (u i)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp_rw [Measure.map_apply (measurable_paintboxSetoid_boxIndex_left _) hA]
    exact measurable_measure_prodMk_left (measurable_paintboxSetoid_boxIndex hA)

/-- The paintbox of `s` is the image of independent uniform points under painting by `s`. -/
theorem paintbox_apply (s : MassPartition) :
    paintbox s = (Measure.infinitePi fun _ : ℕ => (volume : Measure I)).map
      fun u => paintboxSetoid fun i => s.boxIndex (u i) :=
  (rfl)

instance : IsMarkovKernel paintbox :=
  ⟨fun s => by rw [paintbox_apply]; infer_instance⟩

/-- **The paintbox is invariant under restriction along any injection `ℕ → ℕ`**: the points of
distinct labels are independent and uniform, so are those of the relabelled labels. -/
theorem map_comap_paintbox (s : MassPartition) {f : ℕ → ℕ} (hf : Function.Injective f) :
    (paintbox s).map (Setoid.comap f) = paintbox s := by
  have hp := measurable_paintboxSetoid_boxIndex_left s
  have hr : Measurable fun (u : ℕ → I) (i : ℕ) => u (f i) := by fun_prop
  have h : (Setoid.comap f ∘ fun u : ℕ → I => paintboxSetoid fun i => s.boxIndex (u i)) =
      (fun u : ℕ → I => paintboxSetoid fun i => s.boxIndex (u i)) ∘ fun u i => u (f i) := by
    funext u
    exact comap_paintboxSetoid _ hf
  rw [paintbox_apply, Measure.map_map (Setoid.measurable_comap f) hp, h,
    ← Measure.map_map hp hr, Measure.map_infinitePi_infinitePi_of_inj hf]

/-- **The paintbox is exchangeable.** -/
theorem isPartitionExchangeable_paintbox (s : MassPartition) :
    (paintbox s).IsPartitionExchangeable :=
  Measure.isPartitionExchangeable_iff.2 fun τ _ => map_comap_paintbox s τ.injective

/-- **A mixture of paintboxes is exchangeable**, whatever the mixing measure. -/
theorem isPartitionExchangeable_comp_paintbox (ν : Measure MassPartition) :
    (paintbox ∘ₘ ν).IsPartitionExchangeable := by
  refine Measure.isPartitionExchangeable_iff.2 fun τ _ => ?_
  rw [Measure.map_comp _ _ (Setoid.measurable_comap τ)]
  congr 1
  ext1 s
  rw [Kernel.map_apply _ (Setoid.measurable_comap τ), map_comap_paintbox s τ.injective]

/-- **The paintbox of pure dust is the partition into singletons.** -/
@[simp]
theorem paintbox_zero : paintbox 0 = Measure.dirac ⊥ := by
  have hnone (x : ℝ) : (0 : MassPartition).boxIndex x = none := by
    simp [MassPartition.boxIndex_eq_none_iff, MassPartition.box]
  simp_rw [paintbox_apply, hnone, paintboxSetoid_none]
  rw [Measure.map_const, measure_univ, one_smul]

/-! ### The cylinder masses of the paintbox -/

/-- **The cylinder masses of the paintbox, labelwise.** The paintbox of `s` restricts to the
partition `p` of the first `n` labels with probability the sum, over the colourings
`c : Fin n → Option ℕ` of these labels whose partition by colour is `p`, of the product of the
probabilities `s k` of each colour `some k` and the dust of `s` for each colour `none`. -/
theorem paintbox_preimage_comap_val_singleton (s : MassPartition) {n : ℕ} (p : Setoid (Fin n)) :
    paintbox s (Setoid.comap Fin.val ⁻¹' {p}) =
      ∑' c : {c : Fin n → Option ℕ // paintboxSetoid c = p},
        ∏ a, ENNReal.ofReal ((c.val a).elim s.dust (s : ℕ → ℝ)) := by
  -- Colour each of the first `n` labels by the box of its point.
  let g : (Fin n → I) → Fin n → Option ℕ := fun x a => s.boxIndex (x a)
  have hfib (c : Fin n → Option ℕ) : MeasurableSet (g ⁻¹' {c}) := by
    have h : g ⁻¹' {c} = Set.univ.pi fun a => {x : I | s.boxIndex x = c a} := by
      ext x
      simp [g, funext_iff]
    rw [h]
    exact MeasurableSet.univ_pi fun a =>
      (MassPartition.measurableSet_setOf_boxIndex_eq' s (c a)).preimage measurable_subtypeVal
  have hS : MeasurableSet (g ⁻¹' {c | paintboxSetoid c = p}) := by
    rw [← Set.biUnion_preimage_singleton]
    exact MeasurableSet.biUnion (Set.to_countable _) fun c _ => hfib c
  have hmp := measurePreserving_infinitePi_pi_comp_of_injective
    (fun _ : ℕ => (volume : Measure I)) (Fin.val_injective (n := n))
  have hpre : (fun u : ℕ → I => paintboxSetoid fun i => s.boxIndex (u i)) ⁻¹'
      (Setoid.comap Fin.val ⁻¹' {p}) =
        (fun (u : ℕ → I) (a : Fin n) => u a) ⁻¹' (g ⁻¹' {c | paintboxSetoid c = p}) := by
    ext u
    simp [comap_paintboxSetoid _ Fin.val_injective, g, Function.comp_def]
  rw [paintbox_apply, Measure.map_apply (measurable_paintboxSetoid_boxIndex_left s)
    (Setoid.measurableSet_of_mem_finCylinders (Setoid.preimage_comap_val_mem_finCylinders p)),
    hpre, hmp.measure_preimage hS.nullMeasurableSet,
    ← tsum_measure_preimage_singleton (Set.to_countable _) fun c _ => hfib c]
  refine tsum_congr fun c => ?_
  have h : g ⁻¹' {c.val} = Set.univ.pi fun a => {x : I | s.boxIndex x = c.val a} := by
    ext x
    simp [g, funext_iff]
  rw [h, Measure.pi_pi]
  exact Finset.prod_congr rfl fun a _ => MassPartition.volume_setOf_boxIndex_eq s (c.val a)

section IsBoxAssignment

variable {α κ : Type*} {p : Setoid α}

/-- A *box assignment* for the blocks of a partition `p`: a map `a` sending each block of `p` to a
box `some k` or to the dust `none`, such that distinct blocks go to distinct boxes and only
singleton blocks go to the dust. -/
structure IsBoxAssignment (p : Setoid α) (a : Quotient p → Option κ) : Prop where
  /-- Distinct blocks go to distinct boxes. -/
  eq_of_eq_some {B B' : Quotient p} {k : κ} : a B = some k → a B' = some k → B = B'
  /-- Only singleton blocks go to the dust. -/
  eq_of_rel_of_eq_none {i j : α} : p i j → a (Quotient.mk p i) = none → i = j

/-- **Box assignments of the blocks of `p` are the colourings inducing `p`.** A box assignment of
the blocks of `p` colours each label by the box of its block, and the partition by this colouring
is `p`; every colouring inducing `p` arises from exactly one box assignment. -/
def boxAssignmentEquiv (p : Setoid α) :
    {a : Quotient p → Option κ // IsBoxAssignment p a} ≃
      {c : α → Option κ // paintboxSetoid c = p} where
  toFun a := ⟨a.val ∘ Quotient.mk p, by
    ext i j
    rw [paintboxSetoid_rel_iff]
    refine ⟨?_, fun h => ?_⟩
    · rintro (rfl | ⟨k, hi, hj⟩)
      · exact p.refl' i
      · exact Quotient.exact (a.property.eq_of_eq_some hi hj)
    · rcases hi : a.val (Quotient.mk p i) with _ | k
      · exact Or.inl (a.property.eq_of_rel_of_eq_none h hi)
      · refine Or.inr ⟨k, hi, ?_⟩
        rw [Function.comp_apply, ← Quotient.sound h, hi]⟩
  invFun c := ⟨Quotient.lift c.val fun i j h => by
    have h' : paintboxSetoid c.val i j := by rw [c.property]; exact h
    rcases paintboxSetoid_rel_iff.1 h' with rfl | ⟨k, hi, hj⟩
    · rfl
    · rw [hi, hj], by
    refine ⟨fun {B B' k} => ?_, fun {i j} h hi => ?_⟩
    · induction B using Quotient.inductionOn with | h i => ?_
      induction B' using Quotient.inductionOn with | h j => ?_
      intro hi hj
      refine Quotient.sound (?_ : p i j)
      rw [← c.property]
      exact paintboxSetoid_rel_iff.2 (Or.inr ⟨k, hi, hj⟩)
    · have h' : paintboxSetoid c.val i j := by rw [c.property]; exact h
      rcases paintboxSetoid_rel_iff.1 h' with hij | ⟨k, hk, -⟩
      · exact hij
      · exact absurd (hk.symm.trans hi) (by simp)⟩
  left_inv a := Subtype.ext <| funext fun B => Quotient.inductionOn B fun _ => rfl
  right_inv c := rfl

@[simp]
theorem coe_boxAssignmentEquiv_symm_apply_mk (c : {c : α → Option κ // paintboxSetoid c = p})
    (i : α) : ((boxAssignmentEquiv p).symm c : Quotient p → Option κ) (Quotient.mk p i) = c.val i :=
  (rfl)

@[simp]
theorem coe_boxAssignmentEquiv_apply (a : {a : Quotient p → Option κ // IsBoxAssignment p a}) :
    (boxAssignmentEquiv p a : α → Option κ) = a.val ∘ Quotient.mk p :=
  (rfl)

/-- A block that a box assignment sends to the dust is a singleton. -/
theorem IsBoxAssignment.card_eq_one_of_eq_none {a : Quotient p → Option κ}
    (ha : IsBoxAssignment p a) {B : Quotient p} (hB : a B = none) :
    Nat.card {i // Quotient.mk p i = B} = 1 := by
  induction B using Quotient.inductionOn with | h i => ?_
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨i, rfl⟩, fun j => Subtype.ext ?_⟩
  exact (ha.eq_of_rel_of_eq_none (p.symm' (Quotient.exact j.property)) hB).symm

end IsBoxAssignment

open Classical in
/-- **The cylinder masses of the paintbox** (Bertoin, Lemma 2.7). The paintbox of `s` restricts to
the partition `p` of the first `n` labels with probability the sum, over the box assignments `a` of
the blocks of `p`, of the product over the blocks `B` of `s k ^ #B` when `B` goes to the box `k`,
and of the dust of `s` when `B` is a singleton going to the dust. -/
theorem paintbox_preimage_comap_val_singleton_eq_tsum_isBoxAssignment (s : MassPartition) {n : ℕ}
    (p : Setoid (Fin n)) :
    paintbox s (Setoid.comap Fin.val ⁻¹' {p}) =
      ∑' a : {a : Quotient p → Option ℕ // IsBoxAssignment p a},
        ∏ B, ENNReal.ofReal ((a.val B).elim s.dust
          fun k => (s : ℕ → ℝ) k ^ Nat.card {i // Quotient.mk p i = B}) := by
  rw [paintbox_preimage_comap_val_singleton, ← (boxAssignmentEquiv p).tsum_eq]
  refine tsum_congr fun a => ?_
  simp only [coe_boxAssignmentEquiv_apply, Function.comp_apply]
  rw [← Finset.prod_fiberwise Finset.univ (Quotient.mk p)
      fun i => ENNReal.ofReal ((a.val (Quotient.mk p i)).elim s.dust (s : ℕ → ℝ))]
  refine Finset.prod_congr rfl fun B _ => ?_
  have hconst : ∀ i ∈ ({i | Quotient.mk p i = B} : Finset (Fin n)),
      ENNReal.ofReal ((a.val (Quotient.mk p i)).elim s.dust (s : ℕ → ℝ)) =
        ENNReal.ofReal ((a.val B).elim s.dust (s : ℕ → ℝ)) := by
    intro i hi
    rw [(Finset.mem_filter.1 hi).2]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  rcases hB : a.val B with _ | k
  · rw [a.property.card_eq_one_of_eq_none hB, pow_one, Option.elim_none, Option.elim_none]
  · rw [Option.elim_some, Option.elim_some, ENNReal.ofReal_pow (s.property.nonneg k)]

end TauCeti
