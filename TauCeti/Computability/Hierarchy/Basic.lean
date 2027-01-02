/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Uniform
public import TauCeti.Computability.RecursiveIn
public import TauCeti.Computability.TuringDegree

/-!
# Quantifier-defined arithmetical pointclasses

`IsSigma Z n p` means that `p` belongs to the arithmetical pointclass Σ⁰ₙ relative to `Z`.
At level zero, a total Boolean procedure relative to `Z` decides the predicate. Each successor
adds an existential number quantifier in front of the complement of a predicate at the preceding
level. `IsPi` is the complementary class, and `IsDelta` is the intersection of the two classes.
These definitions do not use the Turing jump.

The definitions instantiate the indexed-oracle hierarchy `TauCeti.ArithmeticalHierarchy.Uniform`
at the singleton oracle family `fun _ : Unit => Z.oracle`.

Parameters may range over any primitive-codable type. Adding a number variable replaces the
parameter type `α` by `α × ℕ`; successive quantifiers therefore extend it to `(α × ℕ) × ℕ`,
and so on. Mathlib's product encoding uses `Nat.pair`. This convention also makes
computable changes of parameters and downward closure under many-one and one-one reductions
available at every level.

All three pointclass families are monotone in the oracle under Turing reducibility, invariant
under Turing equivalence, and lift unrelativized membership from the empty oracle. At levels zero
and one, **relativized Post complementation** (`isDelta_one_iff_isSigma_zero`) identifies
`Δ⁰₁(Z)` with `Σ⁰₀(Z)`, characterizing sets Turing reducible to `Z` (and `ComputablePred` at the
empty oracle) without mentioning the Turing jump.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter IV.1.
-/

public section

open TauCeti.Oracle.Single

namespace TauCeti.ArithmeticalHierarchy

/-- Membership in Σ⁰ₙ relative to `Z`, defined by number quantifiers over total
oracle-computable Boolean matrices. -/
def IsSigma (Z : Set ℕ) (n : ℕ) {α : Type u} [Primcodable α] (p : α → Prop) : Prop :=
  Uniform.IsSigma (fun _ : Unit => Z.oracle) n (fun q : α × Unit => p q.1)

/-- Membership in Π⁰ₙ relative to `Z`: the complement is in Σ⁰ₙ. -/
def IsPi (Z : Set ℕ) (n : ℕ) {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  Uniform.IsPi (fun _ : Unit => Z.oracle) n (fun q : α × Unit => p q.1)

/-- Membership in Δ⁰ₙ relative to `Z`: both Σ⁰ₙ and Π⁰ₙ membership. -/
def IsDelta (Z : Set ℕ) (n : ℕ) {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  Uniform.IsDelta (fun _ : Unit => Z.oracle) n (fun q : α × Unit => p q.1)

/-- Characterization of `IsSigma` as a singleton-family `Uniform.IsSigma`. -/
theorem isSigma_iff_uniform {Z : Set ℕ} {n : ℕ} {α : Type u} [Primcodable α] {p : α → Prop} :
    IsSigma Z n p ↔ Uniform.IsSigma (fun _ : Unit => Z.oracle) n (fun q : α × Unit => p q.1) :=
  Iff.rfl

/-- Characterization of `IsPi` as a singleton-family `Uniform.IsPi`. -/
theorem isPi_iff_uniform {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {p : α → Prop} :
    IsPi Z n p ↔ Uniform.IsPi (fun _ : Unit => Z.oracle) n (fun q : α × Unit => p q.1) :=
  Iff.rfl

/-- Characterization of `IsDelta` as a singleton-family `Uniform.IsDelta`. -/
theorem isDelta_iff_uniform {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {p : α → Prop} :
    IsDelta Z n p ↔ Uniform.IsDelta (fun _ : Unit => Z.oracle) n (fun q : α × Unit => p q.1) :=
  Iff.rfl

variable {Z : Set ℕ} {n : ℕ} {α β : Type*} [Primcodable α] [Primcodable β]
  {p q : α → Prop}

/-- Δ⁰ₙ membership means simultaneous Σ⁰ₙ and Π⁰ₙ membership. -/
theorem isDelta_iff : IsDelta Z n p ↔ IsSigma Z n p ∧ IsPi Z n p := Uniform.isDelta_iff

/-- The quantifier-free class consists exactly of predicates with a total Boolean decision
procedure relative to the oracle. -/
theorem isSigma_zero_iff : IsSigma Z 0 p ↔
    ∃ b : α → Bool, ComputableIn {Z.oracle} b ∧ ∀ x, b x = true ↔ p x := by
  rw [IsSigma, Uniform.isSigma_zero_iff]
  constructor
  · rintro ⟨b, hb, heq⟩
    refine ⟨fun x => b (x, ()), ?_, fun x => heq (x, ())⟩
    exact uniformComputable_unit_iff_computableIn.1
      (hb.of_eq fun q => by cases q.2; rfl)
  · rintro ⟨b, hb, heq⟩
    exact ⟨fun q => b q.1, uniformComputable_unit_iff_computableIn.2 hb, fun q => heq q.1⟩

/-- Pointclass membership depends only on the extension of the predicate. -/
theorem IsSigma.of_eq (h : IsSigma Z n p) (hpq : ∀ x, p x ↔ q x) : IsSigma Z n q :=
  Uniform.IsSigma.of_eq h fun r => hpq r.1

/-- Π⁰ₙ membership depends only on the extension of the predicate. -/
theorem IsPi.of_eq (h : IsPi Z n p) (hpq : ∀ x, p x ↔ q x) : IsPi Z n q :=
  Uniform.IsPi.of_eq h fun r => hpq r.1

/-- Δ⁰ₙ membership depends only on the extension of the predicate. -/
theorem IsDelta.of_eq (h : IsDelta Z n p) (hpq : ∀ x, p x ↔ q x) : IsDelta Z n q :=
  Uniform.IsDelta.of_eq h fun r => hpq r.1

/-- Complementation exchanges Π⁰ₙ and Σ⁰ₙ. -/
@[simp]
theorem isPi_not_iff : IsPi Z n (fun x => ¬p x) ↔ IsSigma Z n p :=
  Uniform.isPi_not_iff

/-- Complementation exchanges Σ⁰ₙ and Π⁰ₙ. -/
@[simp]
theorem isSigma_not_iff : IsSigma Z n (fun x => ¬p x) ↔ IsPi Z n p :=
  Uniform.isSigma_not_iff

/-- Complementation preserves Δ⁰ₙ. -/
@[simp]
theorem isDelta_not_iff : IsDelta Z n (fun x => ¬p x) ↔ IsDelta Z n p :=
  Uniform.isDelta_not_iff

/-- A Σ⁰ₙ₊₁ predicate is an existential number projection of a Π⁰ₙ predicate. -/
theorem isSigma_succ_iff : IsSigma Z (n + 1) p ↔
    ∃ q : α × ℕ → Prop, IsPi Z n q ∧ ∀ x, p x ↔ ∃ y, q (x, y) := by
  rw [IsSigma, Uniform.isSigma_succ_iff]
  constructor
  · rintro ⟨R, hR, heq⟩
    exact ⟨fun a => R (a, ()),
      Uniform.IsPi.of_eq hR fun r => by cases r.2; rfl,
      fun x => heq (x, ())⟩
  · rintro ⟨q, hq, heq⟩
    exact ⟨fun r => q r.1, hq, fun r => heq r.1⟩

/-- A Π⁰ₙ₊₁ predicate is a universal number projection of a Σ⁰ₙ predicate. -/
theorem isPi_succ_iff : IsPi Z (n + 1) p ↔
    ∃ q : α × ℕ → Prop, IsSigma Z n q ∧ ∀ x, p x ↔ ∀ y, q (x, y) := by
  rw [IsPi, Uniform.isPi_succ_iff]
  constructor
  · rintro ⟨R, hR, heq⟩
    exact ⟨fun a => R (a, ()), Uniform.IsSigma.of_eq hR fun r => by cases r.2; rfl,
      fun x => heq (x, ())⟩
  · rintro ⟨q, hq, heq⟩
    exact ⟨fun r => q r.1, hq, fun r => heq r.1⟩

/-- At level zero complementation preserves computability. -/
@[simp]
theorem isPi_zero_iff : IsPi Z 0 p ↔ IsSigma Z 0 p :=
  Uniform.isPi_zero_iff

/-- The zero-level intersection is just the computable class. -/
@[simp]
theorem isDelta_zero_iff : IsDelta Z 0 p ↔ IsSigma Z 0 p :=
  Uniform.isDelta_zero_iff

/-- Every constant predicate belongs to Σ⁰ₙ at every level. -/
@[simp]
theorem isSigma_const (r : Prop) : IsSigma Z n (fun _ : α => r) :=
  Uniform.isSigma_const r

/-- Every constant predicate belongs to Π⁰ₙ at every level. -/
@[simp]
theorem isPi_const (r : Prop) : IsPi Z n (fun _ : α => r) :=
  Uniform.isPi_const r

/-- Every constant predicate belongs to Δ⁰ₙ at every level. -/
@[simp]
theorem isDelta_const (r : Prop) : IsDelta Z n (fun _ : α => r) :=
  Uniform.isDelta_const r

/-- Σ⁰ₙ is closed under oracle-computable changes of the free parameters. -/
theorem IsSigma.preimage (h : IsSigma Z n p) {f : β → α}
    (hf : ComputableIn {Z.oracle} f) : IsSigma Z n (fun x => p (f x)) :=
  Uniform.IsSigma.preimage_fst_uniform h (uniformComputable_unit_iff_computableIn.2 hf)

/-- Π⁰ₙ is closed under oracle-computable changes of the free parameters. -/
theorem IsPi.preimage (h : IsPi Z n p) {f : β → α}
    (hf : ComputableIn {Z.oracle} f) : IsPi Z n (fun x => p (f x)) :=
  Uniform.IsPi.preimage_fst_uniform h (uniformComputable_unit_iff_computableIn.2 hf)

/-- Δ⁰ₙ is closed under oracle-computable changes of the free parameters. -/
theorem IsDelta.preimage (h : IsDelta Z n p) {f : β → α}
    (hf : ComputableIn {Z.oracle} f) : IsDelta Z n (fun x => p (f x)) :=
  Uniform.IsDelta.preimage_fst_uniform h (uniformComputable_unit_iff_computableIn.2 hf)

/-- Σ⁰ₙ is closed downward under computable many-one reducibility. -/
theorem IsSigma.of_manyOneReducible {q : β → Prop} (hq : IsSigma Z n q)
    (hpq : ManyOneReducible p q) : IsSigma Z n p := by
  obtain ⟨f, hf, heq⟩ := hpq
  exact (hq.preimage hf.computableIn).of_eq fun x => (heq x).symm

/-- Π⁰ₙ is closed downward under computable many-one reducibility. -/
theorem IsPi.of_manyOneReducible {q : β → Prop} (hq : IsPi Z n q)
    (hpq : ManyOneReducible p q) : IsPi Z n p := by
  obtain ⟨f, hf, heq⟩ := hpq
  exact (hq.preimage hf.computableIn).of_eq fun x => (heq x).symm

/-- Δ⁰ₙ is closed downward under computable many-one reducibility. -/
theorem IsDelta.of_manyOneReducible {q : β → Prop} (hq : IsDelta Z n q)
    (hpq : ManyOneReducible p q) : IsDelta Z n p :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hq).1.of_manyOneReducible hpq,
    (isDelta_iff.1 hq).2.of_manyOneReducible hpq⟩

/-- Σ⁰ₙ is closed downward under computable one-one reducibility. -/
theorem IsSigma.of_oneOneReducible {q : β → Prop} (hq : IsSigma Z n q)
    (hpq : OneOneReducible p q) : IsSigma Z n p :=
  hq.of_manyOneReducible hpq.to_many_one

/-- Π⁰ₙ is closed downward under computable one-one reducibility. -/
theorem IsPi.of_oneOneReducible {q : β → Prop} (hq : IsPi Z n q)
    (hpq : OneOneReducible p q) : IsPi Z n p :=
  hq.of_manyOneReducible hpq.to_many_one

/-- Δ⁰ₙ is closed downward under computable one-one reducibility. -/
theorem IsDelta.of_oneOneReducible {q : β → Prop} (hq : IsDelta Z n q)
    (hpq : OneOneReducible p q) : IsDelta Z n p :=
  hq.of_manyOneReducible hpq.to_many_one

/-- Many-one equivalent predicates belong to the same existential pointclasses. -/
theorem isSigma_congr_manyOneEquiv {q : β → Prop} (hpq : ManyOneEquiv p q) :
    IsSigma Z n p ↔ IsSigma Z n q :=
  ⟨fun h => h.of_manyOneReducible hpq.2, fun h => h.of_manyOneReducible hpq.1⟩

/-- Many-one equivalent predicates belong to the same universal pointclasses. -/
theorem isPi_congr_manyOneEquiv {q : β → Prop} (hpq : ManyOneEquiv p q) :
    IsPi Z n p ↔ IsPi Z n q :=
  ⟨fun h => h.of_manyOneReducible hpq.2, fun h => h.of_manyOneReducible hpq.1⟩

/-- Many-one equivalent predicates belong to the same intersection pointclasses. -/
theorem isDelta_congr_manyOneEquiv {q : β → Prop} (hpq : ManyOneEquiv p q) :
    IsDelta Z n p ↔ IsDelta Z n q :=
  ⟨fun h => h.of_manyOneReducible hpq.2, fun h => h.of_manyOneReducible hpq.1⟩

/-! ### Oracle monotonicity and degree invariance -/

/-- Existential pointclasses are monotone in the oracle under Turing reducibility. -/
theorem IsSigma.mono_oracle {A B : Set ℕ} (h : IsSigma A n p)
    (hAB : TuringReducible A.oracle B.oracle) : IsSigma B n p := by
  induction n generalizing α with
  | zero =>
    obtain ⟨b, hb, heq⟩ := isSigma_zero_iff.1 h
    exact isSigma_zero_iff.2 ⟨b, hb.subst (by simpa using hAB), heq⟩
  | succ n ih =>
    obtain ⟨q, hq, heq⟩ := isSigma_succ_iff.1 h
    exact isSigma_succ_iff.2 ⟨q, isSigma_not_iff.1 (ih (isSigma_not_iff.2 hq)), heq⟩

/-- Universal pointclasses are monotone in the oracle under Turing reducibility. -/
theorem IsPi.mono_oracle {A B : Set ℕ} (h : IsPi A n p)
    (hAB : TuringReducible A.oracle B.oracle) : IsPi B n p :=
  isSigma_not_iff.1 ((isSigma_not_iff.2 h).mono_oracle hAB)

/-- Intersection pointclasses are monotone in the oracle under Turing reducibility. -/
theorem IsDelta.mono_oracle {A B : Set ℕ} (h : IsDelta A n p)
    (hAB : TuringReducible A.oracle B.oracle) : IsDelta B n p := by
  obtain ⟨hS, hP⟩ := isDelta_iff.1 h
  exact isDelta_iff.2 ⟨hS.mono_oracle hAB, hP.mono_oracle hAB⟩

/-- Turing equivalent oracles define the same existential pointclasses. -/
theorem isSigma_congr_oracle {A B : Set ℕ} (hAB : TuringEquivalent A.oracle B.oracle) :
    IsSigma A n p ↔ IsSigma B n p :=
  ⟨fun h => h.mono_oracle hAB.1, fun h => h.mono_oracle hAB.2⟩

/-- Turing equivalent oracles define the same universal pointclasses. -/
theorem isPi_congr_oracle {A B : Set ℕ} (hAB : TuringEquivalent A.oracle B.oracle) :
    IsPi A n p ↔ IsPi B n p :=
  ⟨fun h => h.mono_oracle hAB.1, fun h => h.mono_oracle hAB.2⟩

/-- Turing equivalent oracles define the same intersection pointclasses. -/
theorem isDelta_congr_oracle {A B : Set ℕ} (hAB : TuringEquivalent A.oracle B.oracle) :
    IsDelta A n p ↔ IsDelta B n p :=
  ⟨fun h => h.mono_oracle hAB.1, fun h => h.mono_oracle hAB.2⟩

/-- Every unrelativized existential predicate belongs to the same level relative to any oracle. -/
theorem IsSigma.of_empty (h : IsSigma ∅ n p) : IsSigma Z n p :=
  h.mono_oracle (Set.empty_turingReducible Z.oracle)

/-- Every unrelativized universal predicate belongs to the same level relative to any oracle. -/
theorem IsPi.of_empty (h : IsPi ∅ n p) : IsPi Z n p :=
  h.mono_oracle (Set.empty_turingReducible Z.oracle)

/-- Every unrelativized intersection predicate belongs to the same level relative to any oracle. -/
theorem IsDelta.of_empty (h : IsDelta ∅ n p) : IsDelta Z n p :=
  h.mono_oracle (Set.empty_turingReducible Z.oracle)

/-! ### Level zero and relativized Post complementation -/

/-- Membership in a set of natural numbers is `Σ⁰₀(Z)` exactly when the set is Turing reducible
to `Z`. -/
theorem isSigma_zero_mem_iff_turingReducible {C : Set ℕ} :
    IsSigma Z 0 (· ∈ C) ↔ TuringReducible C.oracle Z.oracle := by
  classical
  rw [C.turingReducible_iff_computableIn_decide_mem, isSigma_zero_iff]
  exact ⟨fun ⟨_, hb, h⟩ => hb.of_eq fun x => by simp [← h x], fun h => ⟨_, h, by simp⟩⟩

/-- Membership in a subset `S` of a primitive-codable type is `Σ⁰₀(Z)` exactly when its encoded
image `Encodable.encode '' S` is Turing reducible to `Z`. -/
theorem isSigma_zero_mem_iff_turingReducible_image_encode {S : Set α} :
    IsSigma Z 0 (· ∈ S) ↔ TuringReducible (Encodable.encode '' S).oracle Z.oracle := by
  constructor
  · intro hS
    obtain ⟨b, hb, hbeq⟩ := isSigma_zero_iff.1 hS
    have hmap : ComputableIn {Z.oracle} fun n : ℕ => (Encodable.decode₂ α n).map b :=
      Primrec.decode₂.computableIn.option_map (hb.comp ComputableIn.snd)
    refine isSigma_zero_mem_iff_turingReducible.1 (isSigma_zero_iff.2
      ⟨fun n => ((Encodable.decode₂ α n).map b).getD false,
        (Primrec.option_getD.comp Primrec.id (Primrec.const false)).computableIn.comp hmap,
        fun n => ?_⟩)
    simp only [Option.getD_eq_iff, Option.map_eq_some_iff, Encodable.decode₂_eq_some, hbeq,
      Set.mem_image, Option.map_eq_none_iff, Bool.false_eq_true, and_false, or_false]
    exact exists_congr fun _ => and_comm
  · intro hSc
    exact ((isSigma_zero_mem_iff_turingReducible.2 hSc).preimage
      Primrec.encode.computableIn).of_eq fun _ => Encodable.encode_injective.mem_set_image

/-- At the empty oracle, `Σ⁰₀` agrees with Mathlib's `ComputablePred`. -/
theorem isSigma_zero_empty_iff_computablePred : IsSigma ∅ 0 p ↔ ComputablePred p := by
  rw [isSigma_zero_iff]
  constructor
  · rintro ⟨b, hb, heq⟩
    exact (by simpa using hb : Computable b).computablePred.of_eq heq
  · rintro ⟨_, hp⟩
    exact ⟨fun x => decide (p x), hp.computableIn, fun _ => decide_eq_true_iff⟩

/-- At level one there is a single existential number quantifier over a total
oracle-computable Boolean matrix. -/
theorem isSigma_one_iff : IsSigma Z 1 p ↔
    ∃ b : α × ℕ → Bool, ComputableIn {Z.oracle} b ∧
      ∀ x, p x ↔ ∃ y, b (x, y) = true := by
  rw [IsSigma, Uniform.isSigma_one_iff]
  constructor
  · rintro ⟨b, hb, heq⟩
    exact ⟨fun q => b (q, ()), hb.section (), fun x => heq (x, ())⟩
  · rintro ⟨b, hb, heq⟩
    exact ⟨fun q => b q.1, uniformComputable_unit_iff_computableIn.2 hb, fun q => heq q.1⟩

/-- Quantifier-free predicates are Σ⁰₁, by adding an unused number variable. -/
theorem IsSigma.one_of_zero (h : IsSigma Z 0 p) : IsSigma Z 1 p :=
  Uniform.IsSigma.one_of_zero h

/-- **Relativized Post complementation.** A predicate is `Δ⁰₁` relative to `Z` if and only if it
is `Σ⁰₀` relative to `Z`. -/
theorem isDelta_one_iff_isSigma_zero : IsDelta Z 1 p ↔ IsSigma Z 0 p :=
  Uniform.isDelta_one_iff_isSigma_zero

/-- Membership in a set of natural numbers is `Δ⁰₁(Z)` exactly when the set is Turing reducible
to `Z`. -/
theorem isDelta_one_mem_iff_turingReducible {C : Set ℕ} :
    IsDelta Z 1 (· ∈ C) ↔ TuringReducible C.oracle Z.oracle :=
  isDelta_one_iff_isSigma_zero.trans isSigma_zero_mem_iff_turingReducible

/-- A `Σ⁰₁(X)` forcing predicate separating `C.indicator 1 k` from `1 - C.indicator 1 k`
computes `C` from `X`. -/
theorem turingReducible_of_isSigma_one_indicator {X C : Set ℕ} {R : ℕ → ℕ → Prop}
    (h1 : IsSigma X 1 fun k => R k 1) (h0 : IsSigma X 1 fun k => R k 0)
    (htrue : ∀ k, R k (C.indicator 1 k)) (hfalse : ∀ k, ¬ R k (1 - C.indicator 1 k)) :
    TuringReducible C.oracle X.oracle := by
  have hS : IsSigma X 1 (· ∈ C) := h1.of_eq fun k => by
    by_cases hk : k ∈ C
    · simp only [hk, iff_true]; simpa [hk] using htrue k
    · simp only [hk, iff_false]; simpa [hk] using hfalse k
  have hP : IsPi X 1 (· ∈ C) := isSigma_not_iff.1 <| h0.of_eq fun k => by
    by_cases hk : k ∈ C
    · simp only [hk, not_true_eq_false, iff_false]; simpa [hk] using hfalse k
    · simp only [hk, not_false_eq_true, iff_true]; simpa [hk] using htrue k
  exact isDelta_one_mem_iff_turingReducible.1 (isDelta_iff.2 ⟨hS, hP⟩)

/-- At the empty oracle, `Δ⁰₁` agrees with Mathlib's `ComputablePred`. -/
theorem isDelta_one_empty_iff_computablePred : IsDelta ∅ 1 p ↔ ComputablePred p :=
  isDelta_one_iff_isSigma_zero.trans isSigma_zero_empty_iff_computablePred

end TauCeti.ArithmeticalHierarchy
