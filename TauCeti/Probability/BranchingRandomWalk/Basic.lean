/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.MeasurableSpace.Option
import TauCeti.Probability.ProductMeasure
-- Non-public: measurability of countable sums of measures is used inside proofs only.
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# The presampled field of a branching random walk

A branching random walk on the real line is driven by a family law `L` on
`Family = ℕ → Option ℝ`: slot `i` of a family is empty (`none`) or holds the displacement
of child `i + 1` from its parent. Families may be finite or infinite, their entries may be
dependent, and siblings may share a displacement.

For a probability measure `L`, we sample one family at **every** Ulam–Harris address
`u : List ℕ`, independently with law `L`, including the addresses that are never reached. This is
the field law `fieldLaw L`, a product measure on `Environment = List ℕ → Family`. An address is
present when each of its letters is positive and names an occupied slot of the family at the
preceding address; positions are sums of the displacements along the ancestral line. Keeping
the unused coordinates makes the fields rooted at different addresses of a generation independent
copies of the whole field, which is what the branching property, at a fixed generation or along a
stopping line, requires.

For each generation `n` we record the ancestral path `(V(u|₀), …, V(u|ₙ))` of every present
address and sum Dirac masses over addresses to obtain the path measure; projecting to the last
coordinate gives the population measure. These sums are countable sums of measures and need no
local finiteness: a generation may contain infinitely many particles in a bounded set.

## Main definitions

* `TauCeti.BranchingRandomWalk.fieldLaw L`: for a probability measure `L`, the product of copies
  of `L` over all addresses; the zero measure otherwise.
* `TauCeti.BranchingRandomWalk.Present ω u`: the address `u` is a particle of the realisation `ω`.
* `TauCeti.BranchingRandomWalk.generation n ω`: the present addresses of length `n`.
* `TauCeti.BranchingRandomWalk.position ω u`: the position of `u`, relative to a root at zero.
* `TauCeti.BranchingRandomWalk.path n ω u`: the positions of the ancestors of `u`, root included.
* `TauCeti.BranchingRandomWalk.pathMeasure n ω`, `TauCeti.BranchingRandomWalk.population n ω`:
  one Dirac mass per particle of generation `n`, at its path and at its position.
* `TauCeti.BranchingRandomWalk.childMeasure f`: one Dirac mass at the displacement of each child of
  the family `f`.
* `TauCeti.BranchingRandomWalk.graft w Y`: the field with values in any type, with root value `w`
  and the field `Y j` below the letter `j`. Every field is uniquely of this form
  (`TauCeti.BranchingRandomWalk.graft_eval_nil_cons`, `TauCeti.BranchingRandomWalk.graft_inj`).

## Main statements

* `TauCeti.BranchingRandomWalk.present_append`, `TauCeti.BranchingRandomWalk.position_append`:
  the concatenation rules for presence and positions through the field `subtree ω u` rooted
  at `u`.
* `TauCeti.BranchingRandomWalk.present_congr`, `TauCeti.BranchingRandomWalk.position_congr`:
  presence and position of `u` only read the families at strict prefixes of `u`.
* `TauCeti.BranchingRandomWalk.present_iff_forall`, `TauCeti.BranchingRandomWalk.position_eq_sum`:
  the explicit forms of presence and of positions, letter by letter along the address.
* `TauCeti.BranchingRandomWalk.generation_congr`, `TauCeti.BranchingRandomWalk.pathMeasure_congr`:
  generation `n` and its path measure only read the families at addresses of length less
  than `n`.
* `TauCeti.BranchingRandomWalk.generation_succ`: a member of generation `n + 1` is a child of the
  root followed by a member of generation `n` of the field rooted at that child; in particular
  generation `n + 1` is empty exactly when generation `n` of every child field is
  (`TauCeti.BranchingRandomWalk.generation_succ_eq_empty_iff`).
* `TauCeti.BranchingRandomWalk.mem_generation_add`,
  `TauCeti.BranchingRandomWalk.tsum_indicator_generation_add`: generation `m + n` consists of the
  generations `n` of the fields rooted at the members of generation `m`, and sums over it split
  accordingly.
* `TauCeti.BranchingRandomWalk.measurePreserving_subtree`: the field rooted at a fixed address
  has the field law; hence an almost sure property of the field holds almost surely in all the
  fields `subtree ω u` at once (`TauCeti.BranchingRandomWalk.ae_forall_subtree`).
* `TauCeti.BranchingRandomWalk.measurable_pathMeasure`,
  `TauCeti.BranchingRandomWalk.measurable_population`: both measure-valued maps are measurable.
* `TauCeti.BranchingRandomWalk.lintegral_pathMeasure`,
  `TauCeti.BranchingRandomWalk.lintegral_population`: integrals against them are sums over
  the generation, and `TauCeti.BranchingRandomWalk.lintegral_lintegral_pathMeasure`,
  `TauCeti.BranchingRandomWalk.lintegral_lintegral_population` compute their expectations as sums
  over addresses, as cases of `TauCeti.BranchingRandomWalk.lintegral_tsum_indicator_generation`.
* `TauCeti.BranchingRandomWalk.fieldLaw_map_population_one`: the first population has the law of
  the point measure `childMeasure` of one family.
* `TauCeti.BranchingRandomWalk.lintegral_pathMeasure_succ`: integrals against the path measure of
  generation `n + 1` are sums over the children of the members of generation `n`.

## References

* J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986), 199–207 (Ulam–Harris addresses).
* B. Mallein, *Extrêmes des processus branchants spatiaux*, habilitation (2023),
  Definition 1.26 and Remark 1.27.
-/

public section

open MeasureTheory Set

namespace TauCeti.BranchingRandomWalk

/-- An Ulam–Harris address. The root is `[]`; a present non-root address has positive letters,
the letter `i` naming child `i` of the parent, stored in slot `i - 1` of its family. -/
abbrev Address := List ℕ

/-- A family: slot `i` is empty or holds the displacement of child `i + 1` from the parent.
A present child may have displacement zero; only `none` means that the child is missing. -/
abbrev Family := ℕ → Option ℝ

/-- A realisation of the field: a family at every address, including unused ones. -/
abbrev Environment := Address → Family

/-- The number of children of a family, which may be infinite. -/
noncomputable def numChildren (f : Family) : ℕ∞ := {i | f i ≠ none}.encard

theorem numChildren_def (f : Family) : numChildren f = {i | f i ≠ none}.encard := (rfl)

/-- The event that slot `i` of a family is occupied is measurable. -/
theorem measurableSet_slot (i : ℕ) : MeasurableSet {f : Family | f i ≠ none} := by
  have h : MeasurableSet ((fun f : Family ↦ f i) ⁻¹' {none}) :=
    measurable_pi_apply i Option.measurableSet_none
  exact h.compl

/-- The displacement stored in slot `i` of a family, read as `0` on an empty slot, is a measurable
function of the family. -/
@[fun_prop]
theorem measurable_getD_slot (i : ℕ) : Measurable fun f : Family ↦ (f i).getD 0 := by
  have hg : Measurable fun o : Option ℝ ↦ o.getD 0 :=
    Option.measurable_iff.2 (by simpa using measurable_id')
  exact hg.comp (measurable_pi_apply i)

/-- The number of children is a measurable function of the family. -/
@[fun_prop]
theorem measurable_numChildren : Measurable numChildren :=
  measurable_encard.comp <| measurable_set_iff.2 fun i ↦ measurableSet_setOfPred.1
    (measurableSet_slot i)

/-- The event that a family has finitely many children is measurable. -/
theorem measurableSet_numChildren_ne_top :
    MeasurableSet {f : Family | numChildren f ≠ ⊤} :=
  (measurable_numChildren (measurableSet_singleton ⊤)).compl

/-! ### The field law and subtrees -/

/-- The field law: for a probability measure `L`, independent families of law `L` at all
addresses, used or not; the zero measure otherwise, as for `Measure.infinitePi`. -/
noncomputable def fieldLaw (L : Measure Family) : Measure Environment :=
  Measure.infinitePi fun _ : Address ↦ L

theorem fieldLaw_def (L : Measure Family) :
    fieldLaw L = Measure.infinitePi fun _ : Address ↦ L := (rfl)

instance (L : Measure Family) [IsProbabilityMeasure L] : IsProbabilityMeasure (fieldLaw L) := by
  unfold fieldLaw
  infer_instance

/-- Under the field law, the family at any fixed address has law `L`. -/
theorem fieldLaw_map_eval (L : Measure Family) [IsProbabilityMeasure L] (u : Address) :
    (fieldLaw L).map (fun ω ↦ ω u) = L :=
  Measure.infinitePi_map_eval _ u

/-- The field law is zero unless the family law is a probability measure. -/
theorem fieldLaw_eq_zero {L : Measure Family} (hL : ¬ IsProbabilityMeasure L) :
    fieldLaw L = 0 :=
  TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure fun h ↦ hL (h [])

/-- The field rooted at `u`, including the family at `u` itself: `subtree ω u v = ω (u ++ v)`. -/
def subtree (ω : Environment) (u : Address) : Environment := fun v ↦ ω (u ++ v)

@[simp] theorem subtree_apply (ω : Environment) (u v : Address) :
    subtree ω u v = ω (u ++ v) := (rfl)

@[simp] theorem subtree_nil (ω : Environment) : subtree ω [] = ω := (rfl)

@[simp] theorem subtree_subtree (ω : Environment) (u v : Address) :
    subtree (subtree ω u) v = subtree ω (u ++ v) := by
  ext w : 1
  simp

@[fun_prop]
theorem measurable_subtree (u : Address) : Measurable fun ω : Environment ↦ subtree ω u :=
  measurable_pi_iff.2 fun v ↦ measurable_pi_apply (u ++ v)

/-- Under the field law, the field rooted at any fixed address has the field law. -/
theorem measurePreserving_subtree (L : Measure Family) (u : Address) :
    MeasurePreserving (fun ω : Environment ↦ subtree ω u) (fieldLaw L) (fieldLaw L) := by
  by_cases hL : IsProbabilityMeasure L
  · exact TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ ↦ L)
      fun _ _ h ↦ List.append_cancel_left h
  · rw [fieldLaw_eq_zero hL]
    exact ⟨measurable_subtree u, Measure.map_zero _⟩

/-- A property that holds for almost every field holds, almost surely, for the fields rooted at all
addresses, used or not. -/
theorem ae_forall_subtree {L : Measure Family} {p : Environment → Prop}
    (h : ∀ᵐ ω ∂fieldLaw L, p ω) : ∀ᵐ ω ∂fieldLaw L, ∀ u, p (subtree ω u) :=
  ae_all_iff.2 fun u ↦ (measurePreserving_subtree L u).quasiMeasurePreserving.ae h

/-! ### Grafting subtrees -/

/-- The field with root value `w` and the field `Y j` below the letter `j`: the value at the address
`j :: u` is the value of `Y j` at `u`. The values may lie in any type, for instance families, as
for `subtree`, or the paths of the cells of a growth-fragmentation. -/
def graft {α : Type*} (w : α) (Y : ℕ → Address → α) : Address → α
  | [] => w
  | j :: u => Y j u

section Graft

variable {α : Type*}

/-- The value of a grafted field at the root is the root value. -/
@[simp] theorem graft_nil (w : α) (Y : ℕ → Address → α) : graft w Y [] = w := (rfl)

/-- The value of a grafted field at `j :: u` is the value of the subtree `Y j` at `u`. -/
@[simp] theorem graft_cons (w : α) (Y : ℕ → Address → α) (j : ℕ) (u : Address) :
    graft w Y (j :: u) = Y j u := (rfl)

/-- Every field is the graft of its subtrees below the letters onto its root value. -/
@[simp] theorem graft_eval_nil_cons (X : Address → α) :
    graft (X []) (fun j u ↦ X (j :: u)) = X := by
  funext u
  cases u <;> simp

/-- A grafted field determines its root value and its subtrees. -/
@[simp] theorem graft_inj {w w' : α} {Y Y' : ℕ → Address → α} :
    graft w Y = graft w' Y' ↔ w = w' ∧ Y = Y' := by
  refine ⟨fun h ↦ ⟨by simpa using congrFun h [], ?_⟩, fun ⟨hw, hY⟩ ↦ by rw [hw, hY]⟩
  funext j u
  simpa using congrFun h (j :: u)

/-- Grafting is jointly measurable in the root value and the subtrees. -/
@[fun_prop]
theorem measurable_graft [MeasurableSpace α] :
    Measurable fun p : α × (ℕ → Address → α) ↦ graft p.1 p.2 := by
  refine measurable_pi_iff.2 fun u ↦ ?_
  cases u with
  | nil => exact measurable_fst
  | cons j u => exact (measurable_pi_apply u).comp ((measurable_pi_apply j).comp measurable_snd)

/-- A grafted field lies in a box exactly when its root value lies in the side at the root, if the
root is constrained, and each subtree lies in the box of its constraints. -/
theorem graft_mem_pi_iff {w : α} {Y : ℕ → Address → α} {s : Set Address} {t : Address → Set α} :
    graft w Y ∈ s.pi t ↔
      ([] ∈ s → w ∈ t []) ∧ ∀ j, Y j ∈ {u | j :: u ∈ s}.pi fun u ↦ t (j :: u) := by
  refine ⟨fun h ↦ ⟨h [], fun j u hu ↦ h (j :: u) hu⟩, fun h u hu ↦ ?_⟩
  cases u with
  | nil => exact h.1 hu
  | cons j u => exact h.2 j u hu

end Graft

/-! ### Presence -/

/-- The address `u` is present in `ω`: following `u` from the root, each letter `i` is positive
and slot `i - 1` of the current family is occupied. The root is always present. -/
def Present : Environment → Address → Prop
  | _, [] => True
  | ω, i :: v => 0 < i ∧ ω [] (i - 1) ≠ none ∧ Present (subtree ω [i]) v

@[simp] theorem present_nil (ω : Environment) : Present ω [] := trivial

@[simp] theorem present_cons (ω : Environment) (i : ℕ) (v : Address) :
    Present ω (i :: v) ↔ 0 < i ∧ ω [] (i - 1) ≠ none ∧ Present (subtree ω [i]) v :=
  Iff.rfl

/-- Concatenation rule: `u ++ v` is present exactly when `u` is present and `v` is present in
the field rooted at `u`. -/
theorem present_append (ω : Environment) (u v : Address) :
    Present ω (u ++ v) ↔ Present ω u ∧ Present (subtree ω u) v := by
  induction u generalizing ω with
  | nil => simp
  | cons i u ih =>
    rw [List.cons_append, present_cons, present_cons, ih, subtree_subtree, List.singleton_append]
    tauto

/-- A child is present exactly when its parent is present and its slot is occupied. -/
@[simp] theorem present_append_singleton (ω : Environment) (u : Address) (i : ℕ) :
    Present ω (u ++ [i]) ↔ Present ω u ∧ 0 < i ∧ ω u (i - 1) ≠ none := by
  simp [present_append]

theorem present_singleton (ω : Environment) (i : ℕ) :
    Present ω [i] ↔ 0 < i ∧ ω [] (i - 1) ≠ none := by
  simp

/-- Prefix rule: every ancestor of a present address is present. -/
theorem Present.of_prefix {ω : Environment} {u v : Address} (h : Present ω v) (huv : u <+: v) :
    Present ω u := by
  obtain ⟨w, rfl⟩ := huv
  exact ((present_append ω u w).1 h).1

/-- The explicit form of presence: every letter `u[k]` of `u` is positive, and slot `u[k] - 1` of
the family at the prefix of length `k` is occupied. -/
theorem present_iff_forall {ω : Environment} {u : Address} :
    Present ω u ↔ ∀ k : Fin u.length, 0 < u[k] ∧ ω (u.take k) (u[k] - 1) ≠ none := by
  induction u generalizing ω with
  | nil => simp
  | cons i v ih =>
    have hsplit (p : Fin (i :: v).length → Prop) :
        (∀ k, p k) ↔ p 0 ∧ ∀ k : Fin v.length, p k.succ :=
      Fin.forall_fin_succ
    rw [present_cons, ih, hsplit]
    simp [and_assoc]

/-- If two fields agree at the strict prefixes of `i :: u`, they agree at the root and their
subtrees rooted at `[i]` agree at the strict prefixes of `u`. -/
private theorem congr_prefix_cons {ω ω' : Environment} {i : ℕ} {u : Address}
    (h : ∀ k < (i :: u).length, ω ((i :: u).take k) = ω' ((i :: u).take k)) :
    ω [] = ω' [] ∧ ∀ k < u.length, subtree ω [i] (u.take k) = subtree ω' [i] (u.take k) :=
  ⟨h 0 (Nat.succ_pos _), fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk)⟩

/-- The letters of a present address are positive. -/
theorem Present.zero_notMem {ω : Environment} {u : Address} (h : Present ω u) : 0 ∉ u := by
  intro h0
  obtain ⟨k, hk, hk0⟩ := List.mem_iff_getElem.1 h0
  exact (present_iff_forall.1 h ⟨k, hk⟩).1.ne' hk0

/-- Presence of `u` only reads the families at the strict prefixes of `u`. -/
theorem present_congr {ω ω' : Environment} {u : Address}
    (h : ∀ k < u.length, ω (u.take k) = ω' (u.take k)) : Present ω u ↔ Present ω' u := by
  induction u generalizing ω ω' with
  | nil => simp
  | cons i u ih =>
    obtain ⟨h0, hs⟩ := congr_prefix_cons h
    rw [present_cons, present_cons, h0, ih hs]

/-- Presence of a fixed address is a measurable event. -/
theorem measurableSet_present (u : Address) : MeasurableSet {ω : Environment | Present ω u} := by
  induction u with
  | nil => simp
  | cons i u ih =>
    simp only [present_cons, ofPred_and]
    exact (MeasurableSet.const _).inter (MeasurableSet.inter
      ((measurableSet_slot (i - 1)).preimage (measurable_pi_apply ([] : Address)))
      (ih.preimage (measurable_subtree [i])))

/-- The number of present children of a present address is the number of occupied slots of its
family: child `i + 1` corresponds to slot `i`. -/
theorem encard_setOf_present_append_singleton {ω : Environment} {u : Address}
    (hu : Present ω u) : {i | Present ω (u ++ [i])}.encard = numChildren (ω u) := by
  have : {i | Present ω (u ++ [i])} = (· + 1) '' {i | ω u i ≠ none} := by
    ext i
    cases i with
    | zero => simp
    | succ i => simp [hu]
  rw [this, (add_left_injective 1).encard_image, numChildren_def]

/-! ### Generations -/

/-- Generation `n`: the present addresses of length `n`. Particles are addresses, so siblings
at a common position are distinct members. -/
def generation (n : ℕ) (ω : Environment) : Set Address :=
  {u | u.length = n ∧ Present ω u}

@[simp] theorem mem_generation {n : ℕ} {ω : Environment} {u : Address} :
    u ∈ generation n ω ↔ u.length = n ∧ Present ω u := Iff.rfl

@[simp] theorem generation_zero (ω : Environment) : generation 0 ω = {[]} := by
  ext u
  simp only [mem_generation, List.length_eq_zero_iff, mem_singleton_iff]
  exact ⟨And.left, fun h ↦ ⟨h, h ▸ present_nil ω⟩⟩

theorem measurableSet_mem_generation (n : ℕ) (u : Address) :
    MeasurableSet {ω : Environment | u ∈ generation n ω} := by
  simp only [mem_generation, ofPred_and]
  exact (MeasurableSet.const _).inter (measurableSet_present u)

/-- The generation, as a random subset of the countable set of addresses, is measurable. -/
@[fun_prop]
theorem measurable_generation (n : ℕ) : Measurable (generation n) :=
  measurable_set_iff.2 fun u ↦ measurableSet_setOfPred.1 (measurableSet_mem_generation n u)

/-- The size of a generation, possibly infinite, is measurable. -/
@[fun_prop]
theorem measurable_encard_generation (n : ℕ) :
    Measurable fun ω : Environment ↦ (generation n ω).encard :=
  measurable_encard.comp (measurable_generation n)

/-- Generation `n` only reads the families at the addresses of length less than `n`. -/
theorem generation_congr {n : ℕ} {ω ω' : Environment}
    (h : ∀ u : Address, u.length < n → ω u = ω' u) : generation n ω = generation n ω' := by
  ext u
  simp only [mem_generation, and_congr_right_iff]
  intro hu
  refine present_congr fun k hk ↦ h _ ?_
  rw [List.length_take]
  omega

/-- A member of generation `n + 1` is a child `i + 1` of the root, at an occupied slot `i`,
followed by a member of generation `n` of the field rooted at that child. -/
theorem generation_succ (n : ℕ) (ω : Environment) :
    generation (n + 1) ω =
      ⋃ (i : ℕ) (_ : ω [] i ≠ none), List.cons (i + 1) '' generation n (subtree ω [i + 1]) := by
  ext u
  simp only [mem_generation, mem_iUnion, mem_image, exists_prop]
  constructor
  · rintro ⟨hl, hp⟩
    cases u with
    | nil => simp at hl
    | cons j v =>
      obtain ⟨hj, hocc, hv⟩ := (present_cons ω j v).1 hp
      refine ⟨j - 1, hocc, v, ⟨by simpa using hl, ?_⟩, ?_⟩ <;> rw [Nat.sub_add_cancel hj]
      exact hv
  · rintro ⟨i, hi, v, ⟨hl, hv⟩, rfl⟩
    exact ⟨by simp [hl], by simpa [present_cons] using ⟨hi, hv⟩⟩

/-- Generation `n + 1` is empty exactly when generation `n` of the field rooted at every child of
the root is empty. -/
theorem generation_succ_eq_empty_iff {n : ℕ} {ω : Environment} :
    generation (n + 1) ω = ∅ ↔ ∀ i, ω [] i ≠ none → generation n (subtree ω [i + 1]) = ∅ := by
  simp [generation_succ]

/-- A member of generation `m + n` is a member of generation `m` followed by a member of
generation `n` of the field rooted there. -/
theorem mem_generation_add {m n : ℕ} {ω : Environment} {w : Address} :
    w ∈ generation (m + n) ω ↔
      w.take m ∈ generation m ω ∧ w.drop m ∈ generation n (subtree ω (w.take m)) := by
  have hp := present_append ω (w.take m) (w.drop m)
  rw [List.take_append_drop] at hp
  simp only [mem_generation, hp, List.length_take, List.length_drop]
  grind

/-- **Splitting a generation.** A sum over generation `m + n` is a sum over the members `u` of
generation `m` of the sums over generation `n` of the fields rooted at the `u`. -/
theorem tsum_indicator_generation_add (m n : ℕ) (ω : Environment) (g : Address → ENNReal) :
    ∑' w, (generation (m + n) ω).indicator g w =
      ∑' u, (generation m ω).indicator
        (fun u ↦ ∑' v, (generation n (subtree ω u)).indicator (fun v ↦ g (u ++ v)) v) u := by
  have hinj : Function.Injective fun w : Address ↦ (w.take m, w.drop m) := fun w w' h ↦ by
    simp only [Prod.mk.injEq] at h
    rw [← List.take_append_drop m w, h.1, h.2, List.take_append_drop]
  -- The summand at a pair `(u, v)`; it vanishes unless `u` has length `m`.
  let F : Address × Address → ENNReal := fun p ↦ (generation m ω).indicator
    (fun u ↦ (generation n (subtree ω u)).indicator (fun v ↦ g (u ++ v)) p.2) p.1
  calc ∑' w, (generation (m + n) ω).indicator g w
      = ∑' w : Address, F (w.take m, w.drop m) := by
        refine tsum_congr fun w ↦ ?_
        by_cases h₁ : w.take m ∈ generation m ω <;>
          by_cases h₂ : w.drop m ∈ generation n (subtree ω (w.take m)) <;>
          simp [F, indicator, -mem_generation, mem_generation_add, h₁, h₂]
    _ = ∑' p, F p := hinj.tsum_eq fun p hp ↦ by
        obtain ⟨hl, -⟩ := mem_of_indicator_ne_zero hp
        exact ⟨p.1 ++ p.2, by simp [← hl]⟩
    _ = _ := by
        rw [tsum_prod']
        refine tsum_congr fun u ↦ ?_
        by_cases hu : u ∈ generation m ω <;> simp [F, -mem_generation, hu]

/-- Once a generation is empty, so are all later ones. -/
theorem generation_eq_empty_of_le {m n : ℕ} {ω : Environment} (h : generation m ω = ∅)
    (hmn : m ≤ n) : generation n ω = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
  have hm : u.take m ∈ generation m ω :=
    mem_generation.2 ⟨by simp [(mem_generation.1 hu).1, hmn],
      (mem_generation.1 hu).2.of_prefix (List.take_prefix m u)⟩
  simp [h] at hm

/-- The event that generation `n` is empty is measurable. -/
theorem measurableSet_generation_eq_empty (n : ℕ) :
    MeasurableSet {ω : Environment | generation n ω = ∅} := by
  simp_rw [Set.eq_empty_iff_forall_notMem, Set.ofPred_forall]
  exact MeasurableSet.iInter fun u ↦ (measurableSet_mem_generation n u).compl

/-! ### Positions and ancestral paths -/

/-- The position of `u`, relative to a root at zero: the sum of the displacements stored along
the way from the root to `u`. Only its values at present addresses are meaningful. -/
noncomputable def position : Environment → Address → ℝ
  | _, [] => 0
  | ω, i :: v => (ω [] (i - 1)).getD 0 + position (subtree ω [i]) v

@[simp] theorem position_nil (ω : Environment) : position ω [] = 0 := (rfl)

@[simp] theorem position_cons (ω : Environment) (i : ℕ) (v : Address) :
    position ω (i :: v) = (ω [] (i - 1)).getD 0 + position (subtree ω [i]) v := (rfl)

/-- Addition rule: the position of `u ++ v` is that of `u` plus the position of `v` in the field
rooted at `u`. -/
theorem position_append (ω : Environment) (u v : Address) :
    position ω (u ++ v) = position ω u + position (subtree ω u) v := by
  induction u generalizing ω with
  | nil => simp
  | cons i u ih =>
    rw [List.cons_append, position_cons, position_cons, ih, subtree_subtree,
      List.singleton_append, add_assoc]

/-- A child sits at its parent's position plus the displacement stored in its slot. -/
@[simp] theorem position_append_singleton (ω : Environment) (u : Address) (i : ℕ) :
    position ω (u ++ [i]) = position ω u + (ω u (i - 1)).getD 0 := by
  simp [position_append]

theorem position_singleton (ω : Environment) (i : ℕ) :
    position ω [i] = (ω [] (i - 1)).getD 0 := by
  simp

/-- The explicit form of the position: the sum of the displacements stored, for each letter
`u[k]` of `u`, in slot `u[k] - 1` of the family at the prefix of length `k`. -/
theorem position_eq_sum (ω : Environment) (u : Address) :
    position ω u = ∑ k : Fin u.length, (ω (u.take k) (u[k] - 1)).getD 0 := by
  induction u generalizing ω with
  | nil => simp
  | cons i v ih =>
    have hsplit (g : Fin (i :: v).length → ℝ) : ∑ k, g k = g 0 + ∑ k : Fin v.length, g k.succ :=
      Fin.sum_univ_succ g
    rw [position_cons, ih, hsplit]
    simp

/-- The position of `u` only reads the families at the strict prefixes of `u`. -/
theorem position_congr {ω ω' : Environment} {u : Address}
    (h : ∀ k < u.length, ω (u.take k) = ω' (u.take k)) : position ω u = position ω' u := by
  induction u generalizing ω ω' with
  | nil => simp
  | cons i u ih =>
    obtain ⟨h0, hs⟩ := congr_prefix_cons h
    rw [position_cons, position_cons, h0, ih hs]

/-- The position of a fixed address is measurable. -/
@[fun_prop]
theorem measurable_position (u : Address) : Measurable fun ω : Environment ↦ position ω u := by
  induction u with
  | nil => simp
  | cons i u ih =>
    simp only [position_cons]
    exact ((measurable_getD_slot (i - 1)).comp (measurable_pi_apply ([] : Address))).add
      (ih.comp (measurable_subtree [i]))

/-- The ancestral path of `u` through time `n`: entry `k` is the position of the length-`k`
prefix of `u`. For `u` of length `n` it runs from the root position `0` to that of `u`. -/
noncomputable def path (n : ℕ) (ω : Environment) (u : Address) : Fin (n + 1) → ℝ :=
  fun k ↦ position ω (u.take k)

theorem path_apply (n : ℕ) (ω : Environment) (u : Address) (k : Fin (n + 1)) :
    path n ω u k = position ω (u.take k) := (rfl)

@[simp] theorem path_apply_zero (n : ℕ) (ω : Environment) (u : Address) : path n ω u 0 = 0 := by
  simp [path_apply]

/-- The path of the root is the constant path at zero. -/
@[simp] theorem path_nil (n : ℕ) (ω : Environment) : path n ω [] = 0 := by
  ext k
  simp [path_apply]

@[simp] theorem path_apply_last {n : ℕ} (ω : Environment) {u : Address} (hu : u.length = n) :
    path n ω u (Fin.last n) = position ω u := by
  simp [path_apply, ← hu]

/-- The path of `u` through time `n` only involves its length-`n` prefix. -/
@[simp] theorem path_take (n : ℕ) (ω : Environment) (u : Address) :
    path n ω (u.take n) = path n ω u := by
  ext k
  simp [path_apply, List.take_take, Nat.min_eq_left (Nat.le_of_lt_succ k.isLt)]

/-- The ancestral path of a child is that of its parent followed by the position of the child. -/
@[simp] theorem path_append_singleton {n : ℕ} (ω : Environment) {u : Address} (hu : u.length = n)
    (i : ℕ) :
    path (n + 1) ω (u ++ [i]) =
      Fin.snoc (path n ω u) (position ω u + (ω u (i - 1)).getD 0) := by
  refine funext fun k ↦ Fin.lastCases ?_ (fun k ↦ ?_) k
  · rw [Fin.snoc_last, path_apply_last ω (by simp [hu]), position_append_singleton]
  · rw [Fin.snoc_castSucc, path_apply, path_apply, Fin.val_castSucc,
      List.take_append_of_le_length (by omega)]

/-- The ancestral path of `u` only reads the families at the strict prefixes of `u`. -/
theorem path_congr {ω ω' : Environment} {u : Address}
    (h : ∀ k < u.length, ω (u.take k) = ω' (u.take k)) (n : ℕ) : path n ω u = path n ω' u := by
  ext j
  refine position_congr fun k hk ↦ ?_
  rw [List.length_take] at hk
  rw [List.take_take, Nat.min_eq_left (by omega)]
  exact h k (by omega)

/-- The ancestral path of a child `w ++ [i + 1]` of an address `w` of length `n` extends the path
of `w` by the position of `w` plus the displacement stored in slot `i` of the family at `w`. -/
theorem path_succ_append_singleton {n : ℕ} (ω : Environment) {w : Address} (hw : w.length = n)
    (i : ℕ) :
    path (n + 1) ω (w ++ [i + 1]) = Fin.snoc (path n ω w) (position ω w + (ω w i).getD 0) := by
  ext k
  refine Fin.lastCases ?_ (fun k ↦ ?_) k
  · rw [Fin.snoc_last, path_apply_last ω (by simp [hw]), position_append_singleton,
      Nat.add_sub_cancel]
  · rw [Fin.snoc_castSucc, path_apply, path_apply, Fin.val_castSucc,
      List.take_append_of_le_length (by omega)]

/-- The ancestral path of a fixed address is measurable. -/
@[fun_prop]
theorem measurable_path (n : ℕ) (u : Address) :
    Measurable fun ω : Environment ↦ path n ω u :=
  measurable_pi_iff.2 fun k ↦ measurable_position (u.take k)

/-! ### Path and population measures -/

/-- The path measure of generation `n`: a unit Dirac mass at the ancestral path of each particle,
counted with multiplicity. It is a countable sum and need not be locally finite. -/
noncomputable def pathMeasure (n : ℕ) (ω : Environment) : Measure (Fin (n + 1) → ℝ) :=
  Measure.sum fun u : Address ↦ (generation n ω).indicator (fun u ↦ Measure.dirac (path n ω u)) u

theorem pathMeasure_def (n : ℕ) (ω : Environment) :
    pathMeasure n ω =
      Measure.sum fun u : Address ↦
        (generation n ω).indicator (fun u ↦ Measure.dirac (path n ω u)) u := (rfl)

/-- The population measure of generation `n`: one unit mass at the position of each particle. -/
noncomputable def population (n : ℕ) (ω : Environment) : Measure ℝ :=
  (pathMeasure n ω).map fun x ↦ x (Fin.last n)

theorem population_def (n : ℕ) (ω : Environment) :
    population n ω = (pathMeasure n ω).map fun x ↦ x (Fin.last n) := (rfl)

/-- Integration against the path measure sums over the particles of the generation. No
measurability of the integrand is needed. -/
theorem lintegral_pathMeasure (n : ℕ) (ω : Environment) (F : (Fin (n + 1) → ℝ) → ENNReal) :
    ∫⁻ x, F x ∂pathMeasure n ω =
      ∑' u : Address, (generation n ω).indicator (fun u ↦ F (path n ω u)) u := by
  rw [pathMeasure, lintegral_sum_measure]
  congr 1 with u
  by_cases hu : u ∈ generation n ω <;> simp [hu, lintegral_dirac]

/-- The value at a fixed address of a function of the ancestral path, counted when the address
belongs to generation `n`, is a measurable function of the field. -/
theorem measurable_indicator_generation {n : ℕ} {F : (Fin (n + 1) → ℝ) → ENNReal}
    (hF : Measurable F) (w : Address) :
    Measurable fun ω ↦ (generation n ω).indicator (fun v ↦ F (path n ω v)) w := by
  classical
  simp only [indicator_apply]
  exact Measurable.ite (measurableSet_mem_generation n w) (hF.comp (measurable_path n w))
    measurable_const

/-- For an address of length `n`, counting a function of its ancestral path when it belongs to
generation `n` is counting it when it is present. -/
theorem indicator_generation_eq_indicator_present {n : ℕ} (F : (Fin (n + 1) → ℝ) → ENNReal)
    (ω : Environment) {w : Address} (hw : w.length = n) :
    (generation n ω).indicator (fun v ↦ F (path n ω v)) w =
      {ω | Present ω w}.indicator (fun ω ↦ F (path n ω w)) ω := by
  by_cases hp : Present ω w <;> simp [hw, hp]

theorem pathMeasure_apply (n : ℕ) (ω : Environment) (s : Set (Fin (n + 1) → ℝ)) :
    pathMeasure n ω s =
      ∑' u : Address, (generation n ω).indicator (fun u ↦ s.indicator 1 (path n ω u)) u := by
  rw [pathMeasure, Measure.sum_apply_of_countable]
  congr 1 with u
  by_cases hu : u ∈ generation n ω <;> simp [hu, Measure.dirac_apply]

/-- The total mass of the path measure is the size of the generation. -/
theorem pathMeasure_univ (n : ℕ) (ω : Environment) :
    pathMeasure n ω univ = (generation n ω).encard := by
  rw [pathMeasure_apply, ← ENNReal.tsum_set_one, ← tsum_subtype]
  simp

/-- The population measure is the countable sum of unit masses at the particles' positions. -/
theorem population_eq_sum (n : ℕ) (ω : Environment) :
    population n ω =
      Measure.sum fun u : Address ↦
        (generation n ω).indicator (fun u ↦ Measure.dirac (position ω u)) u := by
  rw [population_def, pathMeasure, Measure.map_sum (measurable_pi_apply _).aemeasurable]
  congr 1 with u : 1
  by_cases hu : u ∈ generation n ω
  · obtain rfl := (mem_generation.1 hu).1
    simp [hu]
  · simp [hu]

/-- Integration against the population measure sums over the particles of the generation. -/
theorem lintegral_population (n : ℕ) (ω : Environment) (g : ℝ → ENNReal) :
    ∫⁻ x, g x ∂population n ω =
      ∑' u : Address, (generation n ω).indicator (fun u ↦ g (position ω u)) u := by
  rw [population_eq_sum, lintegral_sum_measure]
  congr 1 with u
  by_cases hu : u ∈ generation n ω <;> simp [hu, lintegral_dirac]

/-- The population measure of a set, measurable or not, counts the particles of the generation
located in it. -/
theorem population_apply (n : ℕ) (ω : Environment) (s : Set ℝ) :
    population n ω s = {u | u ∈ generation n ω ∧ position ω u ∈ s}.encard := by
  rw [population_eq_sum, Measure.sum_apply_of_countable, ← ENNReal.tsum_set_one,
    tsum_subtype _ fun _ ↦ (1 : ENNReal)]
  congr 1 with u
  by_cases hu : u ∈ generation n ω <;> by_cases hs : position ω u ∈ s <;>
    simp [-mem_generation, hu, hs]

/-- The total mass of the population measure is the size of the generation. -/
theorem population_univ (n : ℕ) (ω : Environment) :
    population n ω univ = (generation n ω).encard := by
  rw [population_def, Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ, preimage_univ,
    pathMeasure_univ]

/-- Integration against the population measure is integration of a function of the last position
against the path measure. No measurability of the integrand is needed. -/
theorem lintegral_population_eq_lintegral_pathMeasure (n : ℕ) (ω : Environment)
    (g : ℝ → ENNReal) :
    ∫⁻ x, g x ∂population n ω = ∫⁻ x, g (x (Fin.last n)) ∂pathMeasure n ω := by
  rw [lintegral_population, lintegral_pathMeasure]
  refine tsum_congr fun u ↦ ?_
  by_cases hu : u ∈ generation n ω
  · rw [indicator_of_mem hu, indicator_of_mem hu, path_apply_last ω (mem_generation.1 hu).1]
  · rw [indicator_of_notMem hu, indicator_of_notMem hu]

/-- Integration against the path measure of generation `n + 1` sums over the children of the
members of generation `n`. No measurability of the integrand is needed. -/
theorem lintegral_pathMeasure_succ (n : ℕ) (ω : Environment)
    (F : (Fin (n + 2) → ℝ) → ENNReal) :
    ∫⁻ x, F x ∂pathMeasure (n + 1) ω =
      ∑' u : Address, (generation n ω).indicator (fun u ↦ ∑' i, (ω u i).elim 0
        fun y ↦ F (Fin.snoc (path n ω u) (position ω u + y))) u := by
  have hinj : Function.Injective fun p : Address × ℕ ↦ p.1 ++ [p.2 + 1] := fun p q h ↦ by
    obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
    exact Prod.ext h₁ (by simpa using h₂)
  rw [lintegral_pathMeasure, ← hinj.tsum_eq,
    tsum_prod (f := fun u i ↦ (generation (n + 1) ω).indicator (fun v ↦ F (path (n + 1) ω v))
      (u ++ [i + 1]))]
  · refine tsum_congr fun u ↦ ?_
    by_cases hu : u ∈ generation n ω
    · obtain ⟨hl, hp⟩ := mem_generation.1 hu
      rw [indicator_of_mem hu]
      refine tsum_congr fun i ↦ ?_
      cases h : ω u i <;> simp [indicator, hl, hp, h]
    · have hc (i : ℕ) : u ++ [i + 1] ∉ generation (n + 1) ω := fun h ↦ by
        obtain ⟨hl, hp⟩ := mem_generation.1 h
        exact hu (mem_generation.2
          ⟨by simpa using hl, ((present_append_singleton ω u _).1 hp).1⟩)
      simp only [indicator_of_notMem hu, indicator_of_notMem (hc _), tsum_zero]
  · -- Every member of generation `n + 1` is a child, with a positive last letter.
    intro v hv
    obtain ⟨hl, hp⟩ := mem_generation.1 (mem_of_indicator_ne_zero hv)
    rcases List.eq_nil_or_concat' v with rfl | ⟨u, i, rfl⟩
    · simp at hl
    · exact ⟨(u, i - 1), by simp [Nat.sub_add_cancel ((present_append_singleton ω u i).1 hp).2.1]⟩

/-- The path measure of generation `n` only reads the families at the addresses of length less
than `n`. -/
theorem pathMeasure_congr {n : ℕ} {ω ω' : Environment}
    (h : ∀ u : Address, u.length < n → ω u = ω' u) : pathMeasure n ω = pathMeasure n ω' := by
  rw [pathMeasure_def, pathMeasure_def, generation_congr h]
  congr 1 with u : 1
  by_cases hu : u ∈ generation n ω'
  · rw [indicator_of_mem hu, indicator_of_mem hu]
    refine congrArg _ (path_congr (fun k hk ↦ h _ ?_) n)
    rw [List.length_take]
    have := (mem_generation.1 hu).1
    omega
  · rw [indicator_of_notMem hu, indicator_of_notMem hu]

/-- The path measure is a measurable function of the field. -/
@[fun_prop]
theorem measurable_pathMeasure (n : ℕ) : Measurable (pathMeasure n) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [pathMeasure_apply]
  exact Measurable.tsum fun u ↦ measurable_indicator_generation (measurable_one.indicator hs) u

/-- The population measure is a measurable function of the field. -/
@[fun_prop]
theorem measurable_population (n : ℕ) : Measurable (population n) :=
  (Measure.measurable_map _ (measurable_pi_apply _)).comp (measurable_pathMeasure n)

/-- Restricting to generation `n` at a fixed address is restricting to the event that this address
belongs to generation `n`. -/
private theorem indicator_generation_apply {β : Type*} [Zero β] (n : ℕ) (u : Address)
    (F : Environment → Address → β) (ω : Environment) :
    (generation n ω).indicator (F ω) u = {ω | u ∈ generation n ω}.indicator (fun ω ↦ F ω u) ω := by
  by_cases hu : u ∈ generation n ω <;> simp [-mem_generation, hu]

/-- The expectation of a sum over generation `n` of observables, each almost everywhere measurable
on the event that its address belongs to the generation, is the sum over addresses of their
expectations on these events. No finiteness of the generation is needed. -/
theorem lintegral_tsum_indicator_generation (n : ℕ) (μ : Measure Environment)
    {F : Environment → Address → ENNReal}
    (hF : ∀ u, AEMeasurable (fun ω ↦ F ω u) (μ.restrict {ω | u ∈ generation n ω})) :
    ∫⁻ ω, ∑' u, (generation n ω).indicator (F ω) u ∂μ =
      ∑' u, ∫⁻ ω in {ω | u ∈ generation n ω}, F ω u ∂μ := by
  simp_rw [indicator_generation_apply n _ F]
  rw [lintegral_tsum fun u ↦
    (aemeasurable_indicator_iff (measurableSet_mem_generation n u)).2 (hF u)]
  congr 1 with u
  exact lintegral_indicator (measurableSet_mem_generation n u) _

/-- Expected integrals against the path measure are sums over addresses of integrals restricted to
the presence of each address. -/
theorem lintegral_lintegral_pathMeasure (n : ℕ) (μ : Measure Environment)
    {F : (Fin (n + 1) → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ x, F x ∂pathMeasure n ω ∂μ =
      ∑' u : Address, ∫⁻ ω in {ω | u ∈ generation n ω}, F (path n ω u) ∂μ := by
  simp_rw [lintegral_pathMeasure]
  exact lintegral_tsum_indicator_generation n μ fun u ↦
    (hF.comp (measurable_path n u)).aemeasurable

/-- Expected integrals against the population measure are sums over addresses of integrals
restricted to the presence of each address. -/
theorem lintegral_lintegral_population (n : ℕ) (μ : Measure Environment)
    {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ x, g x ∂population n ω ∂μ =
      ∑' u : Address, ∫⁻ ω in {ω | u ∈ generation n ω}, g (position ω u) ∂μ := by
  simp_rw [lintegral_population]
  exact lintegral_tsum_indicator_generation n μ fun u ↦
    (hg.comp (measurable_position u)).aemeasurable

/-- At time zero the path measure is a unit mass at the one-term path from zero. -/
@[simp] theorem pathMeasure_zero (ω : Environment) : pathMeasure 0 ω = Measure.dirac 0 := by
  ext s -
  rw [pathMeasure_apply, generation_zero, Measure.dirac_apply, tsum_eq_single []]
  · simp
  · intro u hu
    simp [hu]

/-- At time zero the population measure is a unit mass at zero. -/
@[simp] theorem population_zero (ω : Environment) : population 0 ω = Measure.dirac 0 := by
  simp [population_def]

/-- The first generation consists of the children of the root. -/
theorem generation_one (ω : Environment) :
    generation 1 ω = (fun i ↦ [i]) '' {i | Present ω [i]} := by
  ext u
  simp only [mem_generation, List.length_eq_one_iff, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩
    exact ⟨i, h, rfl⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨⟨i, rfl⟩, h⟩

/-- A sum over the first generation is a sum over the occupied slots of the root family: slot `i`
holds the child `[i + 1]`. -/
theorem tsum_indicator_generation_one (ω : Environment) (g : Address → ENNReal) :
    ∑' u, (generation 1 ω).indicator g u = ∑' i, (ω [] i).elim 0 fun _ ↦ g [i + 1] := by
  refine (Function.Injective.tsum_eq (g := fun i : ℕ ↦ [i + 1]) (fun i j h ↦ by simpa using h)
    fun u hu ↦ ?_).symm.trans (tsum_congr fun i ↦ ?_)
  · obtain ⟨hl, hp⟩ := mem_of_indicator_ne_zero hu
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 hl
    exact ⟨j - 1, by simp [Nat.sub_add_cancel ((present_singleton ω j).1 hp).1]⟩
  · cases h : ω [] i <;> simp [indicator, h]

/-- The first generation has as many particles as the root family has children. -/
theorem encard_generation_one (ω : Environment) :
    (generation 1 ω).encard = numChildren (ω []) := by
  rw [generation_one, List.singleton_injective.encard_image]
  simpa using encard_setOf_present_append_singleton (present_nil ω)

/-! ### The first generation and the point measure of a family -/

/-- The point measure of a family: a unit mass at the displacement of each child, counted with
multiplicity. -/
noncomputable def childMeasure (f : Family) : Measure ℝ :=
  Measure.sum fun i ↦ (f i).elim 0 Measure.dirac

theorem childMeasure_def (f : Family) :
    childMeasure f = Measure.sum fun i ↦ (f i).elim 0 Measure.dirac := (rfl)

/-- The point measure of a family is a measurable function of the family. -/
@[fun_prop]
theorem measurable_childMeasure : Measurable childMeasure :=
  Measure.measurable_sum.comp <| Measurable.of_eval fun i ↦
    (Option.measurable_elim 0 Measure.measurable_dirac).comp (measurable_pi_apply i)

/-- Integration against the point measure of a family is the sum over its occupied slots. -/
theorem lintegral_childMeasure (f : Family) (g : ℝ → ENNReal) :
    ∫⁻ x, g x ∂childMeasure f = ∑' i, (f i).elim 0 g := by
  rw [childMeasure, lintegral_sum_measure]
  congr 1 with i
  cases f i <;> simp [lintegral_dirac]

/-- The point measure of a family gives a set, measurable or not, the number of children whose
displacement lies in it. -/
theorem childMeasure_apply (f : Family) (s : Set ℝ) :
    childMeasure f s = {i | ∃ x ∈ s, f i = some x}.encard := by
  rw [childMeasure, Measure.sum_apply_of_countable, ← ENNReal.tsum_set_one,
    tsum_subtype _ fun _ ↦ (1 : ENNReal)]
  congr 1 with i
  cases h : f i with
  | none => simp [h]
  | some x => by_cases hx : x ∈ s <;> simp [h, hx]

/-- The total mass of the point measure of a family is its number of children. -/
@[simp]
theorem childMeasure_univ (f : Family) : childMeasure f univ = numChildren f := by
  simp [childMeasure_apply, numChildren_def, Option.ne_none_iff_exists']

/-- The first population is the point measure of the root family. -/
theorem population_one (ω : Environment) : population 1 ω = childMeasure (ω []) := by
  refine Measure.ext_of_lintegral _ fun g _ ↦ ?_
  rw [lintegral_population, tsum_indicator_generation_one, lintegral_childMeasure]
  refine tsum_congr fun i ↦ ?_
  cases h : ω [] i <;> simp [h]

/-- The first population has the law of the point measure of a family of law `L`. -/
theorem fieldLaw_map_population_one (L : Measure Family) [IsProbabilityMeasure L] :
    (fieldLaw L).map (population 1) = L.map childMeasure := by
  have h : population 1 = childMeasure ∘ fun ω : Environment ↦ ω [] := funext population_one
  rw [h, ← Measure.map_map measurable_childMeasure (measurable_pi_apply _), fieldLaw_map_eval]

end TauCeti.BranchingRandomWalk
