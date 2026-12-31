/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
import Mathlib.Data.List.GetD

/-!
# Closure and quantifier contraction for arithmetical pointclasses

Both existential and universal arithmetical pointclasses are closed under finite conjunction
and disjunction, and under implication with the antecedent in the dual class. An additional
existential quantifier over `ℕ` — or over any primitive-codable type — at a positive existential
level can be contracted with the leading quantifier, using Mathlib's pairing of natural numbers;
the dual statements hold for universal levels. Bounded existential and universal number quantifiers
with oracle-computable bounds preserve every pointclass: at positive existential levels, universal
bounded quantification collects a uniform numerical upper bound on the existential witnesses.
Bounded existential and universal quantification over an oracle-computable list
(`exists_mem_list`, `forall_mem_list`) likewise preserves every pointclass.

The classes are increasing in the level, and either class at one level is contained in the
intersection class at the next. All statements retain the oracle and arbitrary primitive-codable
free parameters. No jump characterization is used. All proofs delegate to the indexed-oracle
hierarchy `TauCeti.ArithmeticalHierarchy.Uniform`.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter IV.1.
-/

public section

open TauCeti.Oracle.Single

namespace TauCeti.ArithmeticalHierarchy

variable {Z : Set ℕ} {n m : ℕ} {α : Type*} [Primcodable α] {p q : α → Prop}

/-- Existential pointclasses are closed under conjunction. -/
theorem IsSigma.and (hp : IsSigma Z n p) (hq : IsSigma Z n q) :
    IsSigma Z n (fun x => p x ∧ q x) :=
  isSigma_iff_uniform.2 <|
    Uniform.IsSigma.and (isSigma_iff_uniform.1 hp) (isSigma_iff_uniform.1 hq)

/-- Existential pointclasses are closed under disjunction. -/
theorem IsSigma.or (hp : IsSigma Z n p) (hq : IsSigma Z n q) :
    IsSigma Z n (fun x => p x ∨ q x) :=
  isSigma_iff_uniform.2 <|
    Uniform.IsSigma.or (isSigma_iff_uniform.1 hp) (isSigma_iff_uniform.1 hq)

/-- Universal pointclasses are closed under conjunction. -/
theorem IsPi.and (hp : IsPi Z n p) (hq : IsPi Z n q) :
    IsPi Z n (fun x => p x ∧ q x) :=
  isPi_iff_uniform.2 <|
    Uniform.IsPi.and (isPi_iff_uniform.1 hp) (isPi_iff_uniform.1 hq)

/-- Universal pointclasses are closed under disjunction. -/
theorem IsPi.or (hp : IsPi Z n p) (hq : IsPi Z n q) :
    IsPi Z n (fun x => p x ∨ q x) :=
  isPi_iff_uniform.2 <|
    Uniform.IsPi.or (isPi_iff_uniform.1 hp) (isPi_iff_uniform.1 hq)

/-- The intersection pointclass is closed under conjunction. -/
theorem IsDelta.and (hp : IsDelta Z n p) (hq : IsDelta Z n q) :
    IsDelta Z n (fun x => p x ∧ q x) :=
  isDelta_iff_uniform.2 <|
    Uniform.IsDelta.and (isDelta_iff_uniform.1 hp) (isDelta_iff_uniform.1 hq)

/-- The intersection pointclass is closed under disjunction. -/
theorem IsDelta.or (hp : IsDelta Z n p) (hq : IsDelta Z n q) :
    IsDelta Z n (fun x => p x ∨ q x) :=
  isDelta_iff_uniform.2 <|
    Uniform.IsDelta.or (isDelta_iff_uniform.1 hp) (isDelta_iff_uniform.1 hq)

/-- Implication from a universal antecedent to an existential consequent stays in the
existential pointclass. -/
theorem IsSigma.imp (hp : IsPi Z n p) (hq : IsSigma Z n q) :
    IsSigma Z n (fun x => p x → q x) :=
  isSigma_iff_uniform.2 <|
    Uniform.IsSigma.imp (isPi_iff_uniform.1 hp) (isSigma_iff_uniform.1 hq)

/-- Implication from an existential antecedent to a universal consequent stays in the
universal pointclass. -/
theorem IsPi.imp (hp : IsSigma Z n p) (hq : IsPi Z n q) :
    IsPi Z n (fun x => p x → q x) :=
  isPi_iff_uniform.2 <|
    Uniform.IsPi.imp (isSigma_iff_uniform.1 hp) (isPi_iff_uniform.1 hq)

/-- The intersection pointclass is closed under implication. -/
theorem IsDelta.imp (hp : IsDelta Z n p) (hq : IsDelta Z n q) :
    IsDelta Z n (fun x => p x → q x) :=
  isDelta_iff_uniform.2 <|
    Uniform.IsDelta.imp (isDelta_iff_uniform.1 hp) (isDelta_iff_uniform.1 hq)

/-- At a positive existential level, an extra existential number quantifier can be
contracted into the leading quantifier. -/
theorem IsSigma.exists_nat {r : α × ℕ → Prop} (hr : IsSigma Z (n + 1) r) :
    IsSigma Z (n + 1) (fun x => ∃ y, r (x, y)) :=
  isSigma_iff_uniform.2 <| Uniform.IsSigma.exists_nat (isSigma_iff_uniform.1 hr)

/-- At a positive universal level, an extra universal number quantifier can be
contracted into the leading quantifier. -/
theorem IsPi.forall_nat {r : α × ℕ → Prop} (hr : IsPi Z (n + 1) r) :
    IsPi Z (n + 1) (fun x => ∀ y, r (x, y)) :=
  isPi_iff_uniform.2 <| Uniform.IsPi.forall_nat (isPi_iff_uniform.1 hr)

/-- A universal predicate becomes existential at the next level by adding a dummy variable. -/
theorem IsPi.sigma_succ (hp : IsPi Z n p) : IsSigma Z (n + 1) p :=
  isSigma_iff_uniform.2 <| Uniform.IsPi.sigma_succ (isPi_iff_uniform.1 hp)

/-- An existential predicate becomes universal at the next level by adding a dummy variable. -/
theorem IsSigma.pi_succ (hp : IsSigma Z n p) : IsPi Z (n + 1) p :=
  isPi_iff_uniform.2 <| Uniform.IsSigma.pi_succ (isSigma_iff_uniform.1 hp)

/-- Existential pointclasses increase with the level. -/
theorem IsSigma.succ (hp : IsSigma Z n p) : IsSigma Z (n + 1) p :=
  isSigma_iff_uniform.2 <| Uniform.IsSigma.succ (isSigma_iff_uniform.1 hp)

/-- Universal pointclasses increase with the level. -/
theorem IsPi.succ (hp : IsPi Z n p) : IsPi Z (n + 1) p :=
  isPi_iff_uniform.2 <| Uniform.IsPi.succ (isPi_iff_uniform.1 hp)

/-- An existential predicate belongs to both pointclasses at the next level. -/
theorem IsSigma.delta_succ (hp : IsSigma Z n p) : IsDelta Z (n + 1) p :=
  isDelta_iff_uniform.2 <| Uniform.IsSigma.delta_succ (isSigma_iff_uniform.1 hp)

/-- A universal predicate belongs to both pointclasses at the next level. -/
theorem IsPi.delta_succ (hp : IsPi Z n p) : IsDelta Z (n + 1) p :=
  isDelta_iff_uniform.2 <| Uniform.IsPi.delta_succ (isPi_iff_uniform.1 hp)

/-- Existential pointclasses are monotone in the level. -/
theorem IsSigma.of_le (hp : IsSigma Z n p) (hnm : n ≤ m) : IsSigma Z m p :=
  isSigma_iff_uniform.2 <| Uniform.IsSigma.of_le (isSigma_iff_uniform.1 hp) hnm

/-- Universal pointclasses are monotone in the level. -/
theorem IsPi.of_le (hp : IsPi Z n p) (hnm : n ≤ m) : IsPi Z m p :=
  isPi_iff_uniform.2 <| Uniform.IsPi.of_le (isPi_iff_uniform.1 hp) hnm

/-- Intersection pointclasses are monotone in the level. -/
theorem IsDelta.of_le (hp : IsDelta Z n p) (hnm : n ≤ m) : IsDelta Z m p :=
  isDelta_iff_uniform.2 <| Uniform.IsDelta.of_le (isDelta_iff_uniform.1 hp) hnm

/-- Existential pointclasses are closed under finite conjunctions, including the empty family. -/
theorem IsSigma.forall_mem_finset {ι : Type*} {s : Finset ι} {p : ι → α → Prop}
    (hp : ∀ i ∈ s, IsSigma Z n (p i)) : IsSigma Z n fun x => ∀ i ∈ s, p i x :=
  isSigma_iff_uniform.2 <|
    Uniform.IsSigma.forall_mem_finset fun i hi => isSigma_iff_uniform.1 (hp i hi)

/-- Existential pointclasses are closed under finite disjunctions, including the empty family. -/
theorem IsSigma.exists_mem_finset {ι : Type*} {s : Finset ι} {p : ι → α → Prop}
    (hp : ∀ i ∈ s, IsSigma Z n (p i)) : IsSigma Z n fun x => ∃ i ∈ s, p i x :=
  isSigma_iff_uniform.2 <|
    Uniform.IsSigma.exists_mem_finset fun i hi => isSigma_iff_uniform.1 (hp i hi)

/-- Universal pointclasses are closed under finite conjunctions, including the empty family. -/
theorem IsPi.forall_mem_finset {ι : Type*} {s : Finset ι} {p : ι → α → Prop}
    (hp : ∀ i ∈ s, IsPi Z n (p i)) : IsPi Z n fun x => ∀ i ∈ s, p i x :=
  isPi_iff_uniform.2 <|
    Uniform.IsPi.forall_mem_finset fun i hi => isPi_iff_uniform.1 (hp i hi)

/-- Universal pointclasses are closed under finite disjunctions, including the empty family. -/
theorem IsPi.exists_mem_finset {ι : Type*} {s : Finset ι} {p : ι → α → Prop}
    (hp : ∀ i ∈ s, IsPi Z n (p i)) : IsPi Z n fun x => ∃ i ∈ s, p i x :=
  isPi_iff_uniform.2 <|
    Uniform.IsPi.exists_mem_finset fun i hi => isPi_iff_uniform.1 (hp i hi)

/-- Intersection pointclasses are closed under finite conjunctions, including the empty family. -/
theorem IsDelta.forall_mem_finset {ι : Type*} {s : Finset ι} {p : ι → α → Prop}
    (hp : ∀ i ∈ s, IsDelta Z n (p i)) : IsDelta Z n fun x => ∀ i ∈ s, p i x :=
  isDelta_iff_uniform.2 <|
    Uniform.IsDelta.forall_mem_finset fun i hi => isDelta_iff_uniform.1 (hp i hi)

/-- Intersection pointclasses are closed under finite disjunctions, including the empty family. -/
theorem IsDelta.exists_mem_finset {ι : Type*} {s : Finset ι} {p : ι → α → Prop}
    (hp : ∀ i ∈ s, IsDelta Z n (p i)) : IsDelta Z n fun x => ∃ i ∈ s, p i x :=
  isDelta_iff_uniform.2 <|
    Uniform.IsDelta.exists_mem_finset fun i hi => isDelta_iff_uniform.1 (hp i hi)

/-- At a positive existential level, an existential quantifier over any primitive-codable type can
be contracted into the leading quantifier. -/
theorem IsSigma.exists {β : Type*} [Primcodable β] {r : α × β → Prop} (hr : IsSigma Z (n + 1) r) :
    IsSigma Z (n + 1) (fun x => ∃ y : β, r (x, y)) :=
  isSigma_iff_uniform.2 <| Uniform.IsSigma.exists (isSigma_iff_uniform.1 hr)

/-- At a positive universal level, a universal quantifier over any primitive-codable type can be
contracted into the leading quantifier. -/
theorem IsPi.forall {β : Type*} [Primcodable β] {r : α × β → Prop} (hr : IsPi Z (n + 1) r) :
    IsPi Z (n + 1) (fun x => ∀ y : β, r (x, y)) :=
  isPi_iff_uniform.2 <| Uniform.IsPi.forall (isPi_iff_uniform.1 hr)

/-- Existential pointclasses are closed under bounded existential number quantifiers with
oracle-computable bounds. -/
theorem IsSigma.exists_lt {r : α × ℕ → Prop} (hr : IsSigma Z n r)
    {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    IsSigma Z n (fun x => ∃ y < b x, r (x, y)) :=
  isSigma_iff_uniform.2 <|
    Uniform.IsSigma.exists_lt (isSigma_iff_uniform.1 hr)
      (uniformComputable_unit_iff_computableIn.2 hb)

/-- Existential pointclasses are closed under bounded universal number quantifiers with
oracle-computable bounds. -/
theorem IsSigma.forall_lt {r : α × ℕ → Prop} (hr : IsSigma Z n r)
    {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    IsSigma Z n (fun x => ∀ y < b x, r (x, y)) :=
  isSigma_iff_uniform.2 <|
    Uniform.IsSigma.forall_lt (isSigma_iff_uniform.1 hr)
      (uniformComputable_unit_iff_computableIn.2 hb)

/-- Universal pointclasses are closed under bounded existential number quantifiers with
oracle-computable bounds. -/
theorem IsPi.exists_lt {r : α × ℕ → Prop} (hr : IsPi Z n r)
    {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    IsPi Z n (fun x => ∃ y < b x, r (x, y)) :=
  isPi_iff_uniform.2 <|
    Uniform.IsPi.exists_lt (isPi_iff_uniform.1 hr)
      (uniformComputable_unit_iff_computableIn.2 hb)

/-- Universal pointclasses are closed under bounded universal number quantifiers with
oracle-computable bounds. -/
theorem IsPi.forall_lt {r : α × ℕ → Prop} (hr : IsPi Z n r)
    {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    IsPi Z n (fun x => ∀ y < b x, r (x, y)) :=
  isPi_iff_uniform.2 <|
    Uniform.IsPi.forall_lt (isPi_iff_uniform.1 hr)
      (uniformComputable_unit_iff_computableIn.2 hb)

/-- Intersection pointclasses are closed under bounded existential number quantifiers with
oracle-computable bounds. -/
theorem IsDelta.exists_lt {r : α × ℕ → Prop} (hr : IsDelta Z n r)
    {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    IsDelta Z n (fun x => ∃ y < b x, r (x, y)) :=
  isDelta_iff_uniform.2 <|
    Uniform.IsDelta.exists_lt (isDelta_iff_uniform.1 hr)
      (uniformComputable_unit_iff_computableIn.2 hb)

/-- Intersection pointclasses are closed under bounded universal number quantifiers with
oracle-computable bounds. -/
theorem IsDelta.forall_lt {r : α × ℕ → Prop} (hr : IsDelta Z n r)
    {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    IsDelta Z n (fun x => ∀ y < b x, r (x, y)) :=
  isDelta_iff_uniform.2 <|
    Uniform.IsDelta.forall_lt (isDelta_iff_uniform.1 hr)
      (uniformComputable_unit_iff_computableIn.2 hb)

/-- Existential pointclasses are closed under inclusive bounded existential number quantifiers
with oracle-computable bounds. -/
theorem IsSigma.exists_le {r : α × ℕ → Prop} (hr : IsSigma Z n r)
    {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    IsSigma Z n (fun x => ∃ y ≤ b x, r (x, y)) :=
  isSigma_iff_uniform.2 <|
    Uniform.IsSigma.exists_le (isSigma_iff_uniform.1 hr)
      (uniformComputable_unit_iff_computableIn.2 hb)

/-- Existential pointclasses are closed under inclusive bounded universal number quantifiers
with oracle-computable bounds. -/
theorem IsSigma.forall_le {r : α × ℕ → Prop} (hr : IsSigma Z n r)
    {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    IsSigma Z n (fun x => ∀ y ≤ b x, r (x, y)) :=
  isSigma_iff_uniform.2 <|
    Uniform.IsSigma.forall_le (isSigma_iff_uniform.1 hr)
      (uniformComputable_unit_iff_computableIn.2 hb)

/-- Universal pointclasses are closed under inclusive bounded existential number quantifiers
with oracle-computable bounds. -/
theorem IsPi.exists_le {r : α × ℕ → Prop} (hr : IsPi Z n r)
    {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    IsPi Z n (fun x => ∃ y ≤ b x, r (x, y)) :=
  isPi_iff_uniform.2 <|
    Uniform.IsPi.exists_le (isPi_iff_uniform.1 hr)
      (uniformComputable_unit_iff_computableIn.2 hb)

/-- Universal pointclasses are closed under inclusive bounded universal number quantifiers
with oracle-computable bounds. -/
theorem IsPi.forall_le {r : α × ℕ → Prop} (hr : IsPi Z n r)
    {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    IsPi Z n (fun x => ∀ y ≤ b x, r (x, y)) :=
  isPi_iff_uniform.2 <|
    Uniform.IsPi.forall_le (isPi_iff_uniform.1 hr)
      (uniformComputable_unit_iff_computableIn.2 hb)

/-- Intersection pointclasses are closed under inclusive bounded existential number quantifiers
with oracle-computable bounds. -/
theorem IsDelta.exists_le {r : α × ℕ → Prop} (hr : IsDelta Z n r)
    {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    IsDelta Z n (fun x => ∃ y ≤ b x, r (x, y)) :=
  isDelta_iff_uniform.2 <|
    Uniform.IsDelta.exists_le (isDelta_iff_uniform.1 hr)
      (uniformComputable_unit_iff_computableIn.2 hb)

/-- Intersection pointclasses are closed under inclusive bounded universal number quantifiers
with oracle-computable bounds. -/
theorem IsDelta.forall_le {r : α × ℕ → Prop} (hr : IsDelta Z n r)
    {b : α → ℕ} (hb : ComputableIn {Z.oracle} b) :
    IsDelta Z n (fun x => ∀ y ≤ b x, r (x, y)) :=
  isDelta_iff_uniform.2 <|
    Uniform.IsDelta.forall_le (isDelta_iff_uniform.1 hr)
      (uniformComputable_unit_iff_computableIn.2 hb)

private theorem sigma_exists_mem_list_and_forall_mem_list {β : Type*} [Primcodable β]
    {r : α × β → Prop} (hr : IsSigma Z n r) {l : α → List β}
    (hl : ComputableIn {Z.oracle} l) :
    IsSigma Z n (fun x => ∃ y ∈ l x, r (x, y)) ∧
      IsSigma Z n (fun x => ∀ y ∈ l x, r (x, y)) := by
  by_cases hne : Nonempty β
  · obtain ⟨b₀⟩ := hne
    have hpre : IsSigma Z n fun p : α × ℕ => r (p.1, (l p.1).getD p.2 b₀) :=
      hr.preimage (ComputableIn.fst.pair
        ((Primrec.list_getD b₀).computableIn.comp
          ((hl.comp ComputableIn.fst).pair ComputableIn.snd)))
    have hlen : ComputableIn {Z.oracle} fun x => (l x).length :=
      Primrec.list_length.computableIn.comp hl
    refine ⟨(hpre.exists_lt hlen).of_eq fun x => ?_, (hpre.forall_lt hlen).of_eq fun x => ?_⟩
    · rw [List.exists_mem_iff_getElem]
      exact exists_congr fun i =>
        ⟨fun ⟨hi, h⟩ => ⟨hi, by rwa [← List.getD_eq_getElem _ b₀ hi]⟩,
         fun ⟨hi, h⟩ => ⟨hi, by rwa [List.getD_eq_getElem _ b₀ hi]⟩⟩
    · rw [List.forall_mem_iff_getElem]
      exact forall_congr' fun i => forall_congr' fun hi => by
        rw [List.getD_eq_getElem _ b₀ hi]
  · refine ⟨((isSigma_zero_iff (p := fun _ : α => False)).2
        ⟨fun _ => false, ComputableIn.const false, fun _ => by simp⟩).of_le
        (Nat.zero_le _) |>.of_eq fun _ => ⟨False.elim, fun ⟨y, _, _⟩ => hne ⟨y⟩⟩,
      ((isSigma_zero_iff (p := fun _ : α => True)).2
        ⟨fun _ => true, ComputableIn.const true, fun _ => by simp⟩).of_le
        (Nat.zero_le _) |>.of_eq fun _ => ⟨fun _ y _ => (hne ⟨y⟩).elim, fun _ => trivial⟩⟩

/-- Existential pointclasses are closed under bounded existential quantification over an
oracle-computable list. -/
theorem IsSigma.exists_mem_list {β : Type*} [Primcodable β] {r : α × β → Prop}
    (hr : IsSigma Z n r) {l : α → List β} (hl : ComputableIn {Z.oracle} l) :
    IsSigma Z n (fun x => ∃ y ∈ l x, r (x, y)) :=
  (sigma_exists_mem_list_and_forall_mem_list hr hl).1

/-- Existential pointclasses are closed under bounded universal quantification over an
oracle-computable list. -/
theorem IsSigma.forall_mem_list {β : Type*} [Primcodable β] {r : α × β → Prop}
    (hr : IsSigma Z n r) {l : α → List β} (hl : ComputableIn {Z.oracle} l) :
    IsSigma Z n (fun x => ∀ y ∈ l x, r (x, y)) :=
  (sigma_exists_mem_list_and_forall_mem_list hr hl).2

/-- Universal pointclasses are closed under bounded existential quantification over an
oracle-computable list. -/
theorem IsPi.exists_mem_list {β : Type*} [Primcodable β] {r : α × β → Prop}
    (hr : IsPi Z n r) {l : α → List β} (hl : ComputableIn {Z.oracle} l) :
    IsPi Z n (fun x => ∃ y ∈ l x, r (x, y)) :=
  isSigma_not_iff.1 (((isSigma_not_iff.2 hr).forall_mem_list hl).of_eq fun _ => by simp)

/-- Universal pointclasses are closed under bounded universal quantification over an
oracle-computable list. -/
theorem IsPi.forall_mem_list {β : Type*} [Primcodable β] {r : α × β → Prop}
    (hr : IsPi Z n r) {l : α → List β} (hl : ComputableIn {Z.oracle} l) :
    IsPi Z n (fun x => ∀ y ∈ l x, r (x, y)) := by
  classical
  exact isSigma_not_iff.1
    (((isSigma_not_iff.2 hr).exists_mem_list hl).of_eq fun _ => by simp)

/-- Intersection pointclasses are closed under bounded existential quantification over an
oracle-computable list. -/
theorem IsDelta.exists_mem_list {β : Type*} [Primcodable β] {r : α × β → Prop}
    (hr : IsDelta Z n r) {l : α → List β} (hl : ComputableIn {Z.oracle} l) :
    IsDelta Z n (fun x => ∃ y ∈ l x, r (x, y)) := by
  obtain ⟨hrS, hrP⟩ := isDelta_iff.1 hr
  exact isDelta_iff.2 ⟨hrS.exists_mem_list hl, hrP.exists_mem_list hl⟩

/-- Intersection pointclasses are closed under bounded universal quantification over an
oracle-computable list. -/
theorem IsDelta.forall_mem_list {β : Type*} [Primcodable β] {r : α × β → Prop}
    (hr : IsDelta Z n r) {l : α → List β} (hl : ComputableIn {Z.oracle} l) :
    IsDelta Z n (fun x => ∀ y ∈ l x, r (x, y)) := by
  obtain ⟨hrS, hrP⟩ := isDelta_iff.1 hr
  exact isDelta_iff.2 ⟨hrS.forall_mem_list hl, hrP.forall_mem_list hl⟩

end TauCeti.ArithmeticalHierarchy
