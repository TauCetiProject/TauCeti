/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# The field of a branching random walk and its path measures

A branching random walk on `ℝ` is encoded by a *field* `ω : Environment`, which assigns to every
Ulam–Harris address `u : List ℕ` a family `ω u : ℕ → Option ℝ`. Slot `i` of a family stands for
child `i + 1`: it is `none` when that child is absent and `some x` when the child is present at
displacement `x` from its parent. Families may be empty, finite or countably infinite, and several
children may share a displacement. Every address carries a family, including addresses that are
never reached; under `TauCeti.BranchingRandomWalk.fieldLaw L` the families are independent with
the common law `L`, and the coordinates inside one family may be arbitrarily dependent.

An address is *present* when each of its letters is positive and labels an occupied slot of the
family at the preceding address. The present addresses of length `n` form generation `n`. The
position of an address is the sum of the edge displacements along it, and the path of a vertex of
generation `n` records the `n + 1` positions of its ancestors, the root included.

Summing Dirac masses over the present addresses gives the path measure and the population
measure of a generation. These are countable sums, defined before any local finiteness is known:
the population measure of a compact set can be infinite.

## Main definitions

* `TauCeti.BranchingRandomWalk.fieldLaw L`: the product of copies of `L` over all addresses.
* `TauCeti.BranchingRandomWalk.IsPresent ω u`: the address `u` is a vertex of the genealogy.
* `TauCeti.BranchingRandomWalk.generation n ω`: the present addresses of length `n`.
* `TauCeti.BranchingRandomWalk.position ω u`: the sum of the displacements along `u`.
* `TauCeti.BranchingRandomWalk.pathMeasure n ω`, `TauCeti.BranchingRandomWalk.population n ω`:
  one Dirac mass per vertex of generation `n`, at its ancestral path and at its position.

## Main statements

* `TauCeti.BranchingRandomWalk.isPresent_append`, `TauCeti.BranchingRandomWalk.position_append`:
  the concatenation rules for presence and for positions.
* `TauCeti.BranchingRandomWalk.measurable_pathMeasure`,
  `TauCeti.BranchingRandomWalk.measurable_population`: measurability of the measure-valued maps.
* `TauCeti.BranchingRandomWalk.lintegral_lintegral_pathMeasure`: the expected path integral is
  a countable sum over addresses.
* `TauCeti.BranchingRandomWalk.fieldLaw_map_population_one`: the first population has the law of
  the point measure of one family.
* `TauCeti.BranchingRandomWalk.fieldLaw_map_population_one_sameSign`: when both children of the
  root share one fair random sign, the first population is `2 δ₁` or `2 δ₋₁`, each with
  probability `1 / 2`;
  `TauCeti.BranchingRandomWalk.fieldLaw_map_population_one_independentSigns` contrasts this with
  independent signs, where the population is `δ₁ + δ₋₁` with probability `1 / 2`.

## References

* B. Mallein, *Extrêmes des processus branchants spatiaux*, habilitation thesis, 2023,
  Definition 1.26 and Remark 1.27.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.BranchingRandomWalk

/-- An Ulam–Harris address: the list of child labels read from the root. The root is `[]`; in a
present address every letter is positive. -/
abbrev Address := List ℕ

/-- A family of children: slot `i` describes child `i + 1`, and is `none` when this child is absent
and `some x` when it is present at displacement `x` from its parent. -/
abbrev Family := ℕ → Option ℝ

/-- A field of families, one at every address, including addresses that are never reached. -/
abbrev Environment := Address → Family

/-! ### Families and the product law -/

/-- The number of children of a family, possibly infinite. -/
noncomputable def numChildren (f : Family) : ℕ∞ :=
  {i | f i ≠ none}.encard

/-- The number of children of a family is measurable. -/
theorem measurable_numChildren : Measurable numChildren :=
  measurable_encard.comp <| measurable_set_iff.2 fun i ↦ by
    have h : MeasurableSet {f : Family | f i ≠ none} :=
      Option.measurableSet_none.compl.preimage (measurable_pi_apply i)
    exact measurableSet_setOfPred.1 h

/-- The law of the field: for a probability law `L`, the families at all addresses are independent
with common law `L`. -/
noncomputable def fieldLaw (L : Measure Family) : Measure Environment :=
  Measure.infinitePi fun _ : Address ↦ L

/-- The field law of a probability law is a probability law. -/
instance (L : Measure Family) [IsProbabilityMeasure L] : IsProbabilityMeasure (fieldLaw L) := by
  rw [fieldLaw]
  infer_instance

/-- Under the field law, the family at each address has law `L`. -/
theorem measurePreserving_eval_fieldLaw (L : Measure Family) [IsProbabilityMeasure L]
    (u : Address) : MeasurePreserving (fun ω : Environment ↦ ω u) (fieldLaw L) L :=
  measurePreserving_eval_infinitePi _ u

/-! ### Subfields -/

/-- The field below the address `u`, which reads the family at `u ++ v` at the address `v`. -/
def subtree (ω : Environment) (u : Address) : Environment :=
  fun v ↦ ω (u ++ v)

@[simp]
theorem subtree_apply (ω : Environment) (u v : Address) : subtree ω u v = ω (u ++ v) := (rfl)

@[simp]
theorem subtree_nil (ω : Environment) : subtree ω [] = ω := (rfl)

@[simp]
theorem subtree_subtree (ω : Environment) (u v : Address) :
    subtree (subtree ω u) v = subtree ω (u ++ v) := by
  ext w : 1
  simp

/-- Passing to the field below a fixed address is measurable. -/
@[fun_prop]
theorem measurable_subtree (u : Address) : Measurable fun ω : Environment ↦ subtree ω u :=
  measurable_pi_iff.2 fun v ↦ measurable_pi_apply (u ++ v)

/-! ### Presence -/

/-- The address `u` is present in the field `ω`: each letter of `u` is positive and labels an
occupied slot of the family at the preceding address. -/
def IsPresent (ω : Environment) : Address → Prop
  | [] => True
  | i :: v => 0 < i ∧ ω [] (i - 1) ≠ none ∧ IsPresent (subtree ω [i]) v

@[simp]
theorem isPresent_nil (ω : Environment) : IsPresent ω [] := trivial

@[simp]
theorem isPresent_cons {ω : Environment} {i : ℕ} {v : Address} :
    IsPresent ω (i :: v) ↔ 0 < i ∧ ω [] (i - 1) ≠ none ∧ IsPresent (subtree ω [i]) v :=
  Iff.rfl

/-- **Concatenation rule.** The address `u ++ v` is present exactly when `u` is present and `v` is
present in the field below `u`. -/
theorem isPresent_append {ω : Environment} {u v : Address} :
    IsPresent ω (u ++ v) ↔ IsPresent ω u ∧ IsPresent (subtree ω u) v := by
  induction u generalizing ω with
  | nil => simp
  | cons i u ih =>
    rw [List.cons_append, isPresent_cons, isPresent_cons, ih, subtree_subtree]
    exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨⟨h₁, h₂, h₃⟩, h₄⟩, fun ⟨⟨h₁, h₂, h₃⟩, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- **Prefix rule.** Every prefix of a present address is present. -/
theorem IsPresent.of_append_left {ω : Environment} {u v : Address} (h : IsPresent ω (u ++ v)) :
    IsPresent ω u :=
  (isPresent_append.1 h).1

/-- Every prefix of a present address is present. -/
theorem IsPresent.of_prefix {ω : Environment} {u w : Address} (h : IsPresent ω w)
    (huw : u <+: w) : IsPresent ω u := by
  obtain ⟨v, rfl⟩ := huw
  exact h.of_append_left

/-- The truncations of a present address are present. -/
theorem IsPresent.take {ω : Environment} {u : Address} (h : IsPresent ω u) (k : ℕ) :
    IsPresent ω (u.take k) :=
  h.of_prefix (List.take_prefix k u)

/-- A child `u ++ [i]` is present exactly when its parent `u` is present, `i` is positive, and
slot `i - 1` of the family at `u` is occupied. -/
theorem isPresent_append_singleton {ω : Environment} {u : Address} {i : ℕ} :
    IsPresent ω (u ++ [i]) ↔ IsPresent ω u ∧ 0 < i ∧ ω u (i - 1) ≠ none := by
  simp [isPresent_append]

/-- The explicit form of presence: every letter `u[k]` of `u` is positive, and slot `u[k] - 1` of
the family at the prefix of length `k` is occupied. -/
theorem isPresent_iff_forall {ω : Environment} {u : Address} :
    IsPresent ω u ↔ ∀ k : Fin u.length, 0 < u[k] ∧ ω (u.take k) (u[k] - 1) ≠ none := by
  induction u generalizing ω with
  | nil => simp
  | cons i v ih =>
    have hsplit (p : Fin (i :: v).length → Prop) :
        (∀ k, p k) ↔ p 0 ∧ ∀ k : Fin v.length, p k.succ :=
      Fin.forall_fin_succ
    rw [isPresent_cons, ih, hsplit]
    simp [and_assoc]

/-- Presence of a fixed address is a measurable event. -/
theorem measurableSet_isPresent (u : Address) :
    MeasurableSet {ω : Environment | IsPresent ω u} := by
  induction u with
  | nil => simp
  | cons i v ih =>
    have hev : Measurable fun ω : Environment ↦ ω [] (i - 1) := by fun_prop
    have hocc : MeasurableSet {ω : Environment | ω [] (i - 1) ≠ none} :=
      Option.measurableSet_none.compl.preimage hev
    simp only [isPresent_cons, ofPred_and]
    exact (MeasurableSet.const _).inter (hocc.inter (measurable_subtree [i] ih))

/-! ### Generations -/

/-- Generation `n`: the present addresses of length `n`. Siblings at a common position are distinct
members. -/
def generation (n : ℕ) (ω : Environment) : Set Address :=
  {u | u.length = n ∧ IsPresent ω u}

@[simp]
theorem mem_generation {n : ℕ} {ω : Environment} {u : Address} :
    u ∈ generation n ω ↔ u.length = n ∧ IsPresent ω u :=
  Iff.rfl

/-- The root is the only member of generation zero. -/
@[simp]
theorem generation_zero (ω : Environment) : generation 0 ω = {[]} := by
  ext u
  simp only [mem_generation, List.length_eq_zero_iff, mem_singleton_iff]
  exact ⟨And.left, fun h ↦ ⟨h, h ▸ isPresent_nil ω⟩⟩

/-- Generation one is the image of the occupied slots of the root family under `i ↦ [i + 1]`. -/
theorem generation_one (ω : Environment) :
    generation 1 ω = (fun i ↦ [i + 1]) '' {i | ω [] i ≠ none} := by
  ext u
  constructor
  · rintro ⟨hu, hp⟩
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 hu
    obtain ⟨hj, hocc, -⟩ := isPresent_cons.1 hp
    exact ⟨j - 1, hocc, by simp [Nat.sub_add_cancel hj]⟩
  · rintro ⟨i, hi, rfl⟩
    simpa using hi

/-- The membership of a fixed address in generation `n` is a measurable event. -/
theorem measurableSet_mem_generation (n : ℕ) (u : Address) :
    MeasurableSet {ω : Environment | u ∈ generation n ω} :=
  (MeasurableSet.const (u.length = n)).inter (measurableSet_isPresent u)

/-- Generation `n` is a measurable set-valued function of the field. -/
theorem measurable_generation (n : ℕ) : Measurable (generation n) :=
  measurable_set_iff.2 fun u ↦ measurableSet_setOfPred.1 (measurableSet_mem_generation n u)

/-- The size of generation `n`, possibly infinite, is measurable. -/
theorem measurable_encard_generation (n : ℕ) :
    Measurable fun ω : Environment ↦ (generation n ω).encard :=
  measurable_encard.comp (measurable_generation n)

/-- The size of generation one is the number of children of the root. -/
theorem encard_generation_one (ω : Environment) :
    (generation 1 ω).encard = numChildren (ω []) := by
  rw [generation_one, numChildren]
  exact (List.singleton_injective.comp (add_left_injective 1)).encard_image _

/-! ### Positions and paths -/

/-- The position of the address `u`: the sum of the displacements along its edges, the root being
at zero. An absent slot contributes zero, so the value only matters on present addresses. -/
def position (ω : Environment) : Address → ℝ
  | [] => 0
  | i :: v => (ω [] (i - 1)).getD 0 + position (subtree ω [i]) v

@[simp]
theorem position_nil (ω : Environment) : position ω [] = 0 := (rfl)

@[simp]
theorem position_cons (ω : Environment) (i : ℕ) (v : Address) :
    position ω (i :: v) = (ω [] (i - 1)).getD 0 + position (subtree ω [i]) v := (rfl)

/-- **Addition rule.** The position of `u ++ v` is the position of `u` plus the position of `v` in
the field below `u`. -/
theorem position_append (ω : Environment) (u v : Address) :
    position ω (u ++ v) = position ω u + position (subtree ω u) v := by
  induction u generalizing ω with
  | nil => simp
  | cons i u ih => simp [ih, add_assoc]

/-- The position of a child is the position of its parent plus its displacement. -/
theorem position_append_singleton (ω : Environment) (u : Address) (i : ℕ) :
    position ω (u ++ [i]) = position ω u + (ω u (i - 1)).getD 0 := by
  simp [position_append]

/-- The explicit form of the position as a sum of edge displacements. -/
theorem position_eq_sum (ω : Environment) (u : Address) :
    position ω u = ∑ k : Fin u.length, (ω (u.take k) (u[k] - 1)).getD 0 := by
  induction u generalizing ω with
  | nil => simp
  | cons i v ih =>
    have hsplit (g : Fin (i :: v).length → ℝ) : ∑ k, g k = g 0 + ∑ k : Fin v.length, g k.succ :=
      Fin.sum_univ_succ g
    rw [position_cons, ih, hsplit]
    simp

/-- The position of a fixed address is a measurable function of the field. -/
@[fun_prop]
theorem measurable_position (u : Address) : Measurable fun ω : Environment ↦ position ω u := by
  induction u with
  | nil => simp
  | cons i v ih =>
    simp only [position_cons]
    refine Measurable.add ?_ (ih.comp (measurable_subtree [i]))
    have hget : Measurable fun o : Option ℝ ↦ o.getD 0 := Option.measurable_iff.2 measurable_id
    have hev : Measurable fun ω : Environment ↦ ω [] (i - 1) := by fun_prop
    exact hget.comp hev

/-- The ancestral path of an address of length `n`: the positions of its prefixes of lengths
`0, …, n`. -/
def path (n : ℕ) (ω : Environment) (u : Address) : Fin (n + 1) → ℝ :=
  fun k ↦ position ω (u.take k)

theorem path_apply (n : ℕ) (ω : Environment) (u : Address) (k : Fin (n + 1)) :
    path n ω u k = position ω (u.take k) := (rfl)

/-- Every path starts at zero. -/
@[simp]
theorem path_zero (n : ℕ) (ω : Environment) (u : Address) : path n ω u 0 = 0 := by
  simp [path_apply]

/-- The path of an address of length `n` ends at its position. -/
theorem path_last {n : ℕ} (ω : Environment) {u : Address} (hu : u.length = n) :
    path n ω u (Fin.last n) = position ω u := by
  simp [path_apply, ← hu]

/-- The path of a fixed address is a measurable function of the field. -/
@[fun_prop]
theorem measurable_path (n : ℕ) (u : Address) : Measurable fun ω : Environment ↦ path n ω u :=
  measurable_pi_iff.2 fun k ↦ measurable_position (u.take k)

/-! ### The path measure and the population measure -/

/-- The path measure of generation `n`: one Dirac mass at the ancestral path of each vertex of
generation `n`, counted with multiplicity. -/
noncomputable def pathMeasure (n : ℕ) (ω : Environment) : Measure (Fin (n + 1) → ℝ) :=
  Measure.sum fun u : Address ↦ (generation n ω).indicator (fun u ↦ Measure.dirac (path n ω u)) u

/-- The population measure of generation `n`: one Dirac mass at the position of each vertex of
generation `n`, counted with multiplicity. -/
noncomputable def population (n : ℕ) (ω : Environment) : Measure ℝ :=
  Measure.sum fun u : Address ↦ (generation n ω).indicator (fun u ↦ Measure.dirac (position ω u)) u

/-- Restricting to generation `n` at a fixed address is restricting to the event that this address
belongs to generation `n`. -/
private theorem indicator_generation_apply {β : Type*} [Zero β] (n : ℕ) (u : Address)
    (F : Environment → Address → β) (ω : Environment) :
    (generation n ω).indicator (F ω) u = {ω | u ∈ generation n ω}.indicator (fun ω ↦ F ω u) ω := by
  by_cases hu : u ∈ generation n ω <;> simp [-mem_generation, hu]

/-- Integration against the path measure is a countable sum over generation `n`. -/
theorem lintegral_pathMeasure (n : ℕ) (ω : Environment) (g : (Fin (n + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ x, g x ∂pathMeasure n ω = ∑' u, (generation n ω).indicator (fun u ↦ g (path n ω u)) u := by
  rw [pathMeasure, lintegral_sum_measure]
  congr 1 with u
  by_cases hu : u ∈ generation n ω <;> simp [hu, lintegral_dirac]

/-- Integration against the population measure is a countable sum over generation `n`. -/
theorem lintegral_population (n : ℕ) (ω : Environment) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂population n ω = ∑' u, (generation n ω).indicator (fun u ↦ g (position ω u)) u := by
  rw [population, lintegral_sum_measure]
  congr 1 with u
  by_cases hu : u ∈ generation n ω <;> simp [hu, lintegral_dirac]

/-- The path measure of a measurable set counts the vertices of generation `n` whose path lies in
it. -/
theorem pathMeasure_apply (n : ℕ) (ω : Environment) {s : Set (Fin (n + 1) → ℝ)}
    (hs : MeasurableSet s) :
    pathMeasure n ω s = {u | u ∈ generation n ω ∧ path n ω u ∈ s}.encard := by
  rw [← lintegral_indicator_one hs, lintegral_pathMeasure,
    (ENNReal.tsum_set_one _).symm.trans (tsum_subtype _ 1)]
  congr 1 with u
  by_cases hu : u ∈ generation n ω <;> by_cases hp : path n ω u ∈ s <;>
    simp [-mem_generation, hu, hp]

/-- The population measure of a measurable set counts the vertices of generation `n` located in
it. -/
theorem population_apply (n : ℕ) (ω : Environment) {s : Set ℝ} (hs : MeasurableSet s) :
    population n ω s = {u | u ∈ generation n ω ∧ position ω u ∈ s}.encard := by
  rw [← lintegral_indicator_one hs, lintegral_population,
    (ENNReal.tsum_set_one _).symm.trans (tsum_subtype _ 1)]
  congr 1 with u
  by_cases hu : u ∈ generation n ω <;> by_cases hp : position ω u ∈ s <;>
    simp [-mem_generation, hu, hp]

/-- The total mass of the population measure is the size of the generation. -/
theorem population_univ (n : ℕ) (ω : Environment) :
    population n ω univ = (generation n ω).encard := by
  rw [population_apply n ω MeasurableSet.univ]
  simp only [mem_univ, and_true, ofPred_mem_eq]

/-- The population measure is the image of the path measure under the last coordinate. -/
theorem pathMeasure_map_eval_last (n : ℕ) (ω : Environment) :
    (pathMeasure n ω).map (fun x ↦ x (Fin.last n)) = population n ω := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply (Fin.last n)) hs, pathMeasure_apply n ω
    (measurable_pi_apply (Fin.last n) hs), population_apply n ω hs]
  congr 2
  ext u
  simp only [mem_ofPred_eq, mem_preimage, and_congr_right_iff]
  exact fun hu ↦ by rw [path_last ω hu.1]

/-- At time zero, the path measure is the unit mass at the path of the root. -/
@[simp]
theorem pathMeasure_zero (ω : Environment) : pathMeasure 0 ω = Measure.dirac 0 := by
  have hpath : path 0 ω [] = 0 := funext fun k ↦ by simp [path_apply]
  ext s hs
  rw [pathMeasure, generation_zero, Measure.sum_apply _ hs, tsum_eq_single []]
  · rw [indicator_of_mem (mem_singleton _), hpath]
  · intro u hu
    simp [hu]

/-- At time zero, the population measure is the unit mass at zero. -/
@[simp]
theorem population_zero (ω : Environment) : population 0 ω = Measure.dirac 0 := by
  ext s hs
  rw [population, generation_zero, Measure.sum_apply _ hs, tsum_eq_single []]
  · rw [indicator_of_mem (mem_singleton _), position_nil]
  · intro u hu
    simp [hu]

/-- The measure-valued map giving the path measure of generation `n` is measurable. -/
theorem measurable_pathMeasure (n : ℕ) : Measurable (pathMeasure n) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [pathMeasure, Measure.sum_apply _ hs]
  refine Measurable.tsum fun u ↦ ?_
  have : (fun ω ↦ (generation n ω).indicator (fun u ↦ Measure.dirac (path n ω u)) u s) =
      {ω | u ∈ generation n ω}.indicator fun ω ↦ Measure.dirac (path n ω u) s := by
    ext ω
    by_cases hu : u ∈ generation n ω <;> simp [-mem_generation, hu]
  rw [this]
  exact ((Measure.measurable_coe hs).comp
    (Measure.measurable_dirac.comp (measurable_path n u))).indicator
    (measurableSet_mem_generation n u)

/-- The measure-valued map giving the population measure of generation `n` is measurable. -/
theorem measurable_population (n : ℕ) : Measurable (population n) := by
  have h : population n = fun ω ↦ (pathMeasure n ω).map fun x ↦ x (Fin.last n) :=
    funext fun ω ↦ (pathMeasure_map_eval_last n ω).symm
  rw [h]
  exact (Measure.measurable_map _ (measurable_pi_apply _)).comp (measurable_pathMeasure n)

/-- The expected integral against the path measure is a countable sum over addresses, before any
finiteness of the generations is known. -/
theorem lintegral_lintegral_pathMeasure (n : ℕ) (μ : Measure Environment)
    {g : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ x, g x ∂pathMeasure n ω ∂μ =
      ∑' u, ∫⁻ ω in {ω | u ∈ generation n ω}, g (path n ω u) ∂μ := by
  simp_rw [lintegral_pathMeasure, indicator_generation_apply n _ fun ω u ↦ g (path n ω u)]
  rw [lintegral_tsum fun u ↦
    (Measurable.indicator (by fun_prop) (measurableSet_mem_generation n u)).aemeasurable]
  congr 1 with u
  exact lintegral_indicator (measurableSet_mem_generation n u) _

/-- The expected integral against the population measure is a countable sum over addresses, before
any finiteness of the generations is known. -/
theorem lintegral_lintegral_population (n : ℕ) (μ : Measure Environment)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ x, g x ∂population n ω ∂μ =
      ∑' u, ∫⁻ ω in {ω | u ∈ generation n ω}, g (position ω u) ∂μ := by
  simp_rw [lintegral_population, indicator_generation_apply n _ fun ω u ↦ g (position ω u)]
  rw [lintegral_tsum fun u ↦
    (Measurable.indicator (by fun_prop) (measurableSet_mem_generation n u)).aemeasurable]
  congr 1 with u
  exact lintegral_indicator (measurableSet_mem_generation n u) _

/-! ### The first generation -/

/-- The point measure of a family: one Dirac mass at the displacement of each child, counted with
multiplicity. -/
noncomputable def childMeasure (f : Family) : Measure ℝ :=
  Measure.sum fun i ↦ (f i).elim 0 Measure.dirac

/-- The point measure of a family is a measurable function of the family. -/
theorem measurable_childMeasure : Measurable childMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [childMeasure, Measure.sum_apply _ hs]
  refine Measurable.tsum fun i ↦ ?_
  have h : Measurable fun o : Option ℝ ↦ o.elim (0 : Measure ℝ) Measure.dirac s :=
    Option.measurable_iff.2 ((Measure.measurable_coe hs).comp Measure.measurable_dirac)
  exact h.comp (measurable_pi_apply i)

/-- Integration against the point measure of a family is the sum over its occupied slots. -/
theorem lintegral_childMeasure (f : Family) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂childMeasure f = ∑' i, (f i).elim 0 g := by
  rw [childMeasure, lintegral_sum_measure]
  congr 1 with i
  cases f i <;> simp [lintegral_dirac]

/-- The first population is the point measure of the root family. -/
theorem population_one (ω : Environment) : population 1 ω = childMeasure (ω []) := by
  ext s hs
  have hinj : Function.Injective fun i : ℕ ↦ [i + 1] :=
    List.singleton_injective.comp (add_left_injective 1)
  have hsupp : (Function.support fun u ↦
      (generation 1 ω).indicator (fun u ↦ Measure.dirac (position ω u)) u s) ⊆
      range fun i : ℕ ↦ [i + 1] := by
    intro u hu
    have hmem : u ∈ generation 1 ω := by
      by_contra h
      exact hu (by simp [-mem_generation, h])
    rw [generation_one] at hmem
    obtain ⟨i, -, rfl⟩ := hmem
    exact ⟨i, rfl⟩
  rw [population, childMeasure, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
    ← hinj.tsum_eq hsupp]
  congr 1 with i
  cases h : ω [] i <;> simp [h]

/-- The first population has the law of the point measure of a family of law `L`. -/
theorem fieldLaw_map_population_one (L : Measure Family) [IsProbabilityMeasure L] :
    (fieldLaw L).map (population 1) = L.map childMeasure := by
  have h : population 1 = childMeasure ∘ fun ω : Environment ↦ ω [] := funext population_one
  rw [h, ← Measure.map_map measurable_childMeasure (measurable_pi_apply _),
    (measurePreserving_eval_fieldLaw L []).map_eq]

/-! ### Families of two children -/

/-- The family made of two children, the first at displacement `x` and the second at
displacement `y`. -/
def twoChildren (x y : ℝ) : Family :=
  fun i ↦ if i = 0 then some x else if i = 1 then some y else none

/-- The point measure of a family of two children is the sum of the unit masses at their
displacements. -/
theorem childMeasure_twoChildren (x y : ℝ) :
    childMeasure (twoChildren x y) = Measure.dirac x + Measure.dirac y := by
  ext s hs
  rw [childMeasure, Measure.sum_apply _ hs, tsum_eq_sum (s := Finset.range 2)]
  · simp [twoChildren, Finset.sum_range_succ]
  · intro i hi
    have h0 : i ≠ 0 := by rintro rfl; simp at hi
    have h1 : i ≠ 1 := by rintro rfl; simp at hi
    simp [twoChildren, h0, h1]

/-- **Shared fair sign.** If the two children of every parent sit together at `1` or together at
`-1`, each with probability `1 / 2`, then the first population is `2 δ₁` or `2 δ₋₁`, each with
probability `1 / 2`. The children of one parent are perfectly dependent, which the product law over
parents allows. -/
theorem fieldLaw_map_population_one_sameSign :
    (fieldLaw ((2⁻¹ : ℝ≥0∞) •
      (Measure.dirac (twoChildren 1 1) + Measure.dirac (twoChildren (-1) (-1))))).map
        (population 1) =
      (2⁻¹ : ℝ≥0∞) • (Measure.dirac (2 • Measure.dirac (1 : ℝ)) +
        Measure.dirac (2 • Measure.dirac (-1 : ℝ))) := by
  have : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) •
      (Measure.dirac (twoChildren 1 1) + Measure.dirac (twoChildren (-1) (-1)))) :=
    ⟨by simp [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  rw [fieldLaw_map_population_one, Measure.map_smul _ measurable_childMeasure.aemeasurable,
    Measure.map_add _ _ measurable_childMeasure, Measure.map_dirac' measurable_childMeasure,
    Measure.map_dirac' measurable_childMeasure, childMeasure_twoChildren, childMeasure_twoChildren,
    two_smul, two_smul]

/-- **Independent fair signs.** If the two children of every parent sit at independent fair signs,
then the first population is `δ₁ + δ₋₁` with probability `1 / 2`, and `2 δ₁` or `2 δ₋₁` with
probability `1 / 4` each. -/
theorem fieldLaw_map_population_one_independentSigns :
    (fieldLaw ((4⁻¹ : ℝ≥0∞) •
      (Measure.dirac (twoChildren 1 1) + Measure.dirac (twoChildren 1 (-1)) +
        Measure.dirac (twoChildren (-1) 1) + Measure.dirac (twoChildren (-1) (-1))))).map
        (population 1) =
      (4⁻¹ : ℝ≥0∞) • (Measure.dirac (2 • Measure.dirac (1 : ℝ)) +
        2 • Measure.dirac (Measure.dirac (1 : ℝ) + Measure.dirac (-1)) +
        Measure.dirac (2 • Measure.dirac (-1 : ℝ))) := by
  have : IsProbabilityMeasure ((4⁻¹ : ℝ≥0∞) •
      (Measure.dirac (twoChildren 1 1) + Measure.dirac (twoChildren 1 (-1)) +
        Measure.dirac (twoChildren (-1) 1) + Measure.dirac (twoChildren (-1) (-1)))) := by
    constructor
    have h4 : (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 := by norm_num
    simp only [smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [h4, ENNReal.inv_mul_cancel four_ne_zero ENNReal.ofNat_ne_top]
  rw [fieldLaw_map_population_one, Measure.map_smul _ measurable_childMeasure.aemeasurable]
  simp only [Measure.map_add _ _ measurable_childMeasure,
    Measure.map_dirac' measurable_childMeasure, childMeasure_twoChildren]
  rw [add_comm (Measure.dirac (-1 : ℝ)) (Measure.dirac 1), two_smul, two_smul, two_smul]
  abel_nf

end TauCeti.BranchingRandomWalk
