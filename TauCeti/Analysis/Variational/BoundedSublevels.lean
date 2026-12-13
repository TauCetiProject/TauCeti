/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Algebra.Order.Group.Pointwise.Bounds
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Bounded sublevels of an energy

`HasBoundedSublevelsOn E S` is the boundedness condition used to obtain compactness in the
direct method: every sublevel of the ordered-valued energy `E`, relative to the admissible set `S`,
is bounded. It is stable under restriction and intersection, increasing the energy, positive
scaling, addition of an energy bounded below, and changes of variable by antilipschitz maps,
among them translations and continuous linear equivalences, which do not affect it. In a
pseudometric space it is equivalent to boundedness of every admissible sequence whose energies
are bounded above; in particular, admissible sequences with convergent energies are bounded.
The norm and its positive powers have bounded sublevels on every admissible set.
-/

public section

open Set Bornology Filter
open scoped Topology

namespace TauCeti

/-- Every sublevel of `E` relative to `S` is bounded. No lower bound on `E` is required. -/
def HasBoundedSublevelsOn {X β : Type*} [Bornology X] [LE β]
    (E : X → β) (S : Set X) : Prop :=
  ∀ b : β, IsBounded {x ∈ S | E x ≤ b}

/-- Characterization of bounded sublevels by the boundedness of each relative sublevel. -/
theorem hasBoundedSublevelsOn_iff {X β : Type*} [Bornology X] [LE β]
    {E : X → β} {S : Set X} :
    HasBoundedSublevelsOn E S ↔ ∀ b : β, IsBounded {x ∈ S | E x ≤ b} :=
  Iff.rfl

/-- Every energy has bounded sublevels on a bounded admissible set. -/
theorem _root_.Bornology.IsBounded.hasBoundedSublevelsOn {X β : Type*} [Bornology X]
    [LE β] {S : Set X} (hS : IsBounded S) (E : X → β) : HasBoundedSublevelsOn E S :=
  fun _ ↦ hS.subset fun _ hx ↦ hx.1

/-- Bounded sublevels depend only on the energy on the admissible set. -/
theorem hasBoundedSublevelsOn_congr {X β : Type*} [Bornology X] [LE β]
    {E F : X → β} {S : Set X} (h : EqOn E F S) :
    HasBoundedSublevelsOn E S ↔ HasBoundedSublevelsOn F S := by
  simp only [hasBoundedSublevelsOn_iff]
  have heq : ∀ b, {x ∈ S | E x ≤ b} = {x ∈ S | F x ≤ b} := fun b ↦
    h.inter_preimage_eq {y | y ≤ b}
  simp only [heq]

/-- Bounded sublevels express divergence to infinity along admissible points escaping
all bounded sets. -/
theorem hasBoundedSublevelsOn_iff_tendsto {X β : Type*} [Bornology X]
    [LinearOrder β] [NoMaxOrder β] {E : X → β} {S : Set X} :
    HasBoundedSublevelsOn E S ↔ Tendsto E (cobounded X ⊓ 𝓟 S) atTop := by
  cases isEmpty_or_nonempty β
  · simp [HasBoundedSublevelsOn, tendsto_atTop]
  · simp only [atTop_basis_Ioi.tendsto_right_iff, true_imp_iff, mem_Ioi,
      eventually_inf_principal]
    simp [HasBoundedSublevelsOn, isBounded_def, compl_ofPred, eventually_iff]

namespace HasBoundedSublevelsOn

variable {X β : Type*} [Bornology X] {E F : X → β} {S T : Set X}

/-- Each relative sublevel of an energy with bounded sublevels is bounded. -/
theorem isBounded_sublevel [LE β] (h : HasBoundedSublevelsOn E S) (b : β) :
    IsBounded {x ∈ S | E x ≤ b} :=
  h b

/-- Bounded sublevels are inherited by smaller admissible sets. -/
theorem mono [LE β] (h : HasBoundedSublevelsOn E S) (hTS : T ⊆ S) :
    HasBoundedSublevelsOn E T :=
  fun b ↦ (h b).subset fun _ hx ↦ ⟨hTS hx.1, hx.2⟩

/-- Increasing an energy preserves bounded sublevels. -/
theorem of_le [Preorder β] (h : HasBoundedSublevelsOn E S) (hEF : ∀ x ∈ S, E x ≤ F x) :
    HasBoundedSublevelsOn F S :=
  fun b ↦ (h b).subset fun x hx ↦ ⟨hx.1, (hEF x hx.1).trans hx.2⟩

/-- Adding an energy bounded below preserves bounded sublevels. -/
theorem add_right_of_bddBelow [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    (h : HasBoundedSublevelsOn E S) (hF : BddBelow (F '' S)) :
    HasBoundedSublevelsOn (fun x ↦ E x + F x) S := by
  obtain ⟨a, ha⟩ := hF
  intro b
  exact (h (b - a)).subset fun x hx ↦
    ⟨hx.1, le_sub_iff_add_le.2 ((add_le_add_right (ha (mem_image_of_mem F hx.1)) _).trans hx.2)⟩

/-- Positive scaling preserves bounded sublevels. -/
theorem const_mul [Semifield β] [LinearOrder β] [IsStrictOrderedRing β]
    (h : HasBoundedSublevelsOn E S) {c : β} (hc : 0 < c) :
    HasBoundedSublevelsOn (fun x ↦ c * E x) S := by
  rw [hasBoundedSublevelsOn_iff_tendsto] at h ⊢
  exact h.const_mul_atTop hc

/-- Positive right scaling preserves bounded sublevels. -/
theorem mul_const [Semifield β] [LinearOrder β] [IsStrictOrderedRing β]
    (h : HasBoundedSublevelsOn E S) {c : β} (hc : 0 < c) :
    HasBoundedSublevelsOn (fun x ↦ E x * c) S := by
  simpa only [mul_comm] using h.const_mul hc

/-- Dividing by a positive constant preserves bounded sublevels. -/
theorem div_const [Semifield β] [LinearOrder β] [IsStrictOrderedRing β]
    (h : HasBoundedSublevelsOn E S) {c : β} (hc : 0 < c) :
    HasBoundedSublevelsOn (fun x ↦ E x / c) S := by
  simpa only [div_eq_mul_inv] using h.mul_const (inv_pos.2 hc)

/-- Bounded sublevels are inherited by the intersection with any set. -/
theorem inter_of_left [LE β] (h : HasBoundedSublevelsOn E S) (T : Set X) :
    HasBoundedSublevelsOn E (S ∩ T) :=
  h.mono inter_subset_left

/-- Bounded sublevels are inherited by the intersection of any set with the admissible set. -/
theorem inter_of_right [LE β] (h : HasBoundedSublevelsOn E S) (T : Set X) :
    HasBoundedSublevelsOn E (T ∩ S) :=
  h.mono inter_subset_right

/-- Bounded sublevels on two admissible sets give bounded sublevels on their union. -/
theorem union [LE β] (hS : HasBoundedSublevelsOn E S) (hT : HasBoundedSublevelsOn E T) :
    HasBoundedSublevelsOn E (S ∪ T) := by
  intro b
  simpa only [← sep_union, mem_union] using (hS b).union (hT b)

/-- Adding a bounded-sublevel energy to a bounded-below energy preserves bounded sublevels. -/
theorem add_left_of_bddBelow [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    (h : HasBoundedSublevelsOn E S) (hF : BddBelow (F '' S)) :
    HasBoundedSublevelsOn (fun x ↦ F x + E x) S := by
  simpa only [add_comm] using h.add_right_of_bddBelow hF

/-- Subtracting an energy bounded above preserves bounded sublevels. -/
theorem sub_of_bddAbove [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    (h : HasBoundedSublevelsOn E S) (hF : BddAbove (F '' S)) :
    HasBoundedSublevelsOn (fun x ↦ E x - F x) S := by
  simpa only [sub_eq_add_neg] using
    h.add_right_of_bddBelow (by simpa only [← image_neg_eq_neg, image_image] using hF.neg)

/-- An admissible family with bounded-above energies has bounded range. -/
theorem isBounded_range [Preorder β] (h : HasBoundedSublevelsOn E S) {ι : Sort*} {u : ι → X}
    (hu : ∀ n, u n ∈ S) (hE : BddAbove (range (E ∘ u))) : IsBounded (range u) := by
  obtain ⟨b, hb⟩ := hE
  exact (h b).subset (range_subset_iff.2 fun n ↦ ⟨hu n, hb (mem_range_self n)⟩)

/-- When `E` has bounded sublevels on `S`, any admissible sequence whose energies converge has
bounded range. -/
theorem isBounded_range_of_tendsto [Preorder β] [IsDirectedOrder β] [TopologicalSpace β]
    [BoundedLENhdsClass β] (h : HasBoundedSublevelsOn E S) {u : ℕ → X} {r : β}
    (hu : ∀ n, u n ∈ S) (hE : Tendsto (fun n ↦ E (u n)) atTop (𝓝 r)) :
    IsBounded (range u) :=
  h.isBounded_range hu hE.bddAbove_range

/-- The minimizers of an energy with bounded sublevels form a bounded set. -/
theorem isBounded_minimizers [Preorder β] (h : HasBoundedSublevelsOn E S) :
    IsBounded {x ∈ S | IsMinOn E S x} := by
  by_cases hne : S.Nonempty
  · obtain ⟨u, hu⟩ := hne
    exact (h (E u)).subset fun x hx ↦ ⟨hx.1, hx.2 hu⟩
  · simp [Set.not_nonempty_iff_eq_empty.1 hne]

section ChangeOfVariables

/-- **Change of variables.** If `f` is antilipschitz and `E` has bounded sublevels on `S`, then
`E ∘ f` has bounded sublevels on `f ⁻¹' S`. -/
theorem comp_antilipschitzWith {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [LE β]
    {E : Y → β} {S : Set Y} (h : HasBoundedSublevelsOn E S) {f : X → Y} {K : NNReal}
    (hf : AntilipschitzWith K f) : HasBoundedSublevelsOn (E ∘ f) (f ⁻¹' S) :=
  fun b ↦ hf.isBounded_preimage (h b)

/-- **Affine translation.** If `E` has bounded sublevels on `S`, then `u ↦ E (u + a)` has bounded
sublevels on the translate `{u | u + a ∈ S}`. -/
theorem comp_add_right {V : Type*} [SeminormedAddCommGroup V] [LE β] {E : V → β} {S : Set V}
    (h : HasBoundedSublevelsOn E S) (a : V) :
    HasBoundedSublevelsOn (fun u ↦ E (u + a)) ((· + a) ⁻¹' S) :=
  h.comp_antilipschitzWith (isometry_add_right a).antilipschitzWith

/-- **Affine translation on the left.** If `E` has bounded sublevels on `S`, then `u ↦ E (a + u)`
has bounded sublevels on the translate `{u | a + u ∈ S}`. -/
theorem comp_add_left {V : Type*} [SeminormedAddCommGroup V] [LE β] {E : V → β} {S : Set V}
    (h : HasBoundedSublevelsOn E S) (a : V) :
    HasBoundedSublevelsOn (fun u ↦ E (a + u)) ((a + ·) ⁻¹' S) :=
  h.comp_antilipschitzWith (isometry_add_left a).antilipschitzWith

/-- **Change of variables by a continuous linear equivalence.** If `E` has bounded sublevels on
`S ⊆ W` and `L : V ≃L[𝕜] W`, then `E ∘ L` has bounded sublevels on `L ⁻¹' S`. -/
theorem comp_continuousLinearEquiv {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [LE β] {E : W → β} {S : Set W} (h : HasBoundedSublevelsOn E S) (L : V ≃L[𝕜] W) :
    HasBoundedSublevelsOn (E ∘ L) (L ⁻¹' S) :=
  h.comp_antilipschitzWith (ContinuousLinearEquiv.antilipschitzWith L)

end ChangeOfVariables

end HasBoundedSublevelsOn

section NormalForms

variable {X β : Type*} [Bornology X] {E : X → β} {S T : Set X}

/-- The empty set has bounded sublevels for every energy. -/
@[simp] theorem hasBoundedSublevelsOn_empty [LE β] : HasBoundedSublevelsOn E ∅ :=
  isBounded_empty.hasBoundedSublevelsOn E

/-- A singleton has bounded sublevels for every energy. -/
@[simp] theorem hasBoundedSublevelsOn_singleton [LE β] (x : X) : HasBoundedSublevelsOn E {x} :=
  isBounded_singleton.hasBoundedSublevelsOn E

/-- Bounded sublevels on a union are equivalent to bounded sublevels on both sets. -/
@[simp] theorem hasBoundedSublevelsOn_union [LE β] :
    HasBoundedSublevelsOn E (S ∪ T) ↔ HasBoundedSublevelsOn E S ∧ HasBoundedSublevelsOn E T :=
  ⟨fun h ↦ ⟨h.mono subset_union_left, h.mono subset_union_right⟩,
    fun h ↦ h.1.union h.2⟩

/-- Inserting one admissible point does not affect bounded sublevels. -/
@[simp] theorem hasBoundedSublevelsOn_insert [LE β] (x : X) :
    HasBoundedSublevelsOn E (insert x S) ↔ HasBoundedSublevelsOn E S := by
  rw [← singleton_union, hasBoundedSublevelsOn_union]
  simp

/-- A constant energy has bounded sublevels exactly on bounded sets. -/
@[simp] theorem hasBoundedSublevelsOn_const_iff [Preorder β] (c : β) :
    HasBoundedSublevelsOn (fun _ : X ↦ c) S ↔ IsBounded S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.hasBoundedSublevelsOn _⟩
  simpa using h.isBounded_sublevel c

/-- Adding a constant does not affect bounded sublevels. -/
@[simp] theorem hasBoundedSublevelsOn_add_const_iff
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β] (c : β) :
    HasBoundedSublevelsOn (fun x ↦ E x + c) S ↔ HasBoundedSublevelsOn E S := by
  constructor
  · intro h b
    exact (h.isBounded_sublevel (b + c)).subset fun x hx ↦
      ⟨hx.1, add_le_add_left hx.2 c⟩
  · intro h
    exact h.add_right_of_bddBelow ⟨c, by rintro _ ⟨x, _, rfl⟩; exact le_rfl⟩

/-- Adding a constant on the left does not affect bounded sublevels. -/
@[simp] theorem hasBoundedSublevelsOn_const_add_iff
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β] (c : β) :
    HasBoundedSublevelsOn (fun x ↦ c + E x) S ↔ HasBoundedSublevelsOn E S := by
  simpa only [add_comm] using hasBoundedSublevelsOn_add_const_iff (E := E) (S := S) c

/-- Subtracting a constant does not affect bounded sublevels. -/
@[simp] theorem hasBoundedSublevelsOn_sub_const_iff
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β] (c : β) :
    HasBoundedSublevelsOn (fun x ↦ E x - c) S ↔ HasBoundedSublevelsOn E S := by
  simpa only [sub_eq_add_neg] using hasBoundedSublevelsOn_add_const_iff (E := E) (S := S) (-c)

/-- Positive scaling does not affect bounded sublevels. -/
@[simp] theorem hasBoundedSublevelsOn_const_mul_iff
    [Semifield β] [LinearOrder β] [IsStrictOrderedRing β] {c : β} (hc : 0 < c) :
    HasBoundedSublevelsOn (fun x ↦ c * E x) S ↔ HasBoundedSublevelsOn E S := by
  simp only [hasBoundedSublevelsOn_iff_tendsto, tendsto_const_mul_atTop_of_pos hc]

/-- Positive right scaling does not affect bounded sublevels. -/
@[simp] theorem hasBoundedSublevelsOn_mul_const_iff
    [Semifield β] [LinearOrder β] [IsStrictOrderedRing β] {c : β} (hc : 0 < c) :
    HasBoundedSublevelsOn (fun x ↦ E x * c) S ↔ HasBoundedSublevelsOn E S := by
  simpa only [mul_comm] using hasBoundedSublevelsOn_const_mul_iff (E := E) (S := S) hc

/-- Dividing by a positive constant does not affect bounded sublevels. -/
@[simp] theorem hasBoundedSublevelsOn_div_const_iff
    [Semifield β] [LinearOrder β] [IsStrictOrderedRing β] {c : β} (hc : 0 < c) :
    HasBoundedSublevelsOn (fun x ↦ E x / c) S ↔ HasBoundedSublevelsOn E S := by
  simpa only [div_eq_mul_inv] using
    hasBoundedSublevelsOn_mul_const_iff (E := E) (S := S) (inv_pos.2 hc)

end NormalForms

section ChangeOfVariables

/-- Translating the variable does not affect bounded sublevels. -/
@[simp] theorem hasBoundedSublevelsOn_comp_add_right_iff {V β : Type*}
    [SeminormedAddCommGroup V] [LE β] {E : V → β} {S : Set V} (a : V) :
    HasBoundedSublevelsOn (fun u ↦ E (u + a)) ((· + a) ⁻¹' S) ↔ HasBoundedSublevelsOn E S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_add_right a⟩
  simpa only [neg_add_cancel_right, preimage_preimage, preimage_id'] using h.comp_add_right (-a)

/-- Translating the variable on the left does not affect bounded sublevels. -/
@[simp] theorem hasBoundedSublevelsOn_comp_add_left_iff {V β : Type*}
    [SeminormedAddCommGroup V] [LE β] {E : V → β} {S : Set V} (a : V) :
    HasBoundedSublevelsOn (fun u ↦ E (a + u)) ((a + ·) ⁻¹' S) ↔ HasBoundedSublevelsOn E S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_add_left a⟩
  simpa only [add_neg_cancel_left, preimage_preimage, preimage_id'] using h.comp_add_left (-a)

/-- Changing variables by a continuous linear equivalence does not affect bounded sublevels. -/
@[simp] theorem hasBoundedSublevelsOn_comp_continuousLinearEquiv_iff {𝕜 V W β : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [LE β] {E : W → β} {S : Set W}
    (L : V ≃L[𝕜] W) :
    HasBoundedSublevelsOn (E ∘ L) (L ⁻¹' S) ↔ HasBoundedSublevelsOn E S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_continuousLinearEquiv L⟩
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply, preimage_preimage,
    preimage_id'] using h.comp_continuousLinearEquiv L.symm

end ChangeOfVariables

section PseudoMetric

variable {V β : Type*} [PseudoMetricSpace V] [Preorder β] {E : V → β} {S : Set V}

/-- Bounded sublevels are equivalent to boundedness of every admissible sequence with
bounded-above energies. -/
theorem hasBoundedSublevelsOn_iff_seq : HasBoundedSublevelsOn E S ↔
    ∀ u : ℕ → V, (∀ n, u n ∈ S) → BddAbove (range (E ∘ u)) → IsBounded (range u) := by
  classical
  refine ⟨fun h _ hu hE ↦ h.isBounded_range hu hE, fun h b ↦ ?_⟩
  by_contra hb
  obtain ⟨v, _⟩ := nonempty_of_not_isBounded hb
  have hunbounded : ∀ R : ℝ, ∃ x, (x ∈ S ∧ E x ≤ b) ∧ R < dist x v := by
    simpa only [Metric.isBounded_iff_subset_closedBall v, subset_def,
      Metric.mem_closedBall, not_exists, not_forall, not_le, exists_prop,
      mem_ofPred_eq] using hb
  choose u hu using fun n : ℕ ↦ hunbounded n
  have hbound : IsBounded (range u) := h u (fun n ↦ (hu n).1.1)
    ⟨b, by rintro _ ⟨n, rfl⟩; exact (hu n).1.2⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall v).1 hbound
  obtain ⟨n, hn⟩ := exists_nat_gt R
  exact (not_lt_of_ge (hR (mem_range_self n))) (hn.trans (hu n).2)

end PseudoMetric

section Seminormed

variable {V β : Type*} [SeminormedAddGroup V] [LinearOrder β] [NoMaxOrder β]
    {E : V → β} {S : Set V}

/-- Bounded sublevels are equivalent to a quantitative energy lower bound outside
sufficiently large norm balls. -/
theorem hasBoundedSublevelsOn_iff_forall_exists_le_of_le_norm :
    HasBoundedSublevelsOn E S ↔
      ∀ b : β, ∃ R : ℝ, ∀ x ∈ S, R ≤ ‖x‖ → b ≤ E x := by
  have : Nonempty β := ⟨E 0⟩
  rw [hasBoundedSublevelsOn_iff_tendsto, inf_comm,
    (Filter.hasBasis_cobounded_norm.principal_inf S).tendsto_iff Filter.atTop_basis]
  simp only [true_imp_iff, true_and, mem_inter_iff, mem_ofPred_eq, mem_Ici, and_imp]

/-- The norm has bounded sublevels on every admissible set. -/
@[simp] theorem hasBoundedSublevelsOn_norm : HasBoundedSublevelsOn (fun x : V ↦ ‖x‖) S :=
  hasBoundedSublevelsOn_iff_forall_exists_le_of_le_norm.2 fun b ↦
    ⟨b, fun _ _ hx ↦ hx⟩

/-- Every positive power of the norm has bounded sublevels on every admissible set. -/
theorem hasBoundedSublevelsOn_norm_pow {n : ℕ} (hn : n ≠ 0) :
    HasBoundedSublevelsOn (fun x : V ↦ ‖x‖ ^ n) S :=
  hasBoundedSublevelsOn_iff_tendsto.2 <|
    (tendsto_pow_atTop hn).comp (hasBoundedSublevelsOn_iff_tendsto.1 hasBoundedSublevelsOn_norm)

end Seminormed

end TauCeti
