/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Uniform
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.Data.PFun.Basic

/-!
# Uniform arithmetical hierarchy over indexed oracle families

This file defines the quantifier-based arithmetical pointclasses `IsSigma O n`, `IsPi O n`, and
`IsDelta O n` parameterized by an arbitrary indexed family of partial oracles `O : ι → ℕ →. ℕ`:

* At level `0`, a predicate `P : α × ι → Prop` is decided by a single oracle program computing a
  total Boolean function uniformly across `O` (`TauCeti.Oracle.Single.UniformComputable O`).
* Each successor level adds an existential number quantifier in front of the complement of a
  predicate at the preceding level.
* `IsPi` is the complementary class and `IsDelta` is the intersection.

All standard basic properties, substitution closure (both same-oracle discrete substitution and
oracle-substituting changes of oracle family, for arbitrary indexed families of partial oracles),
sectioning at a fixed oracle index, Post complementation (`isDelta_one_iff_isSigma_zero`),
conjunction, disjunction, and finite union/intersection closure for all three classes, implication
closure with a dual-class antecedent (`Π → Σ` is `Σ`, `Σ → Π` is `Π`, `Δ → Δ` is `Δ`), positive-
level unbounded quantifier contraction (existential for `Σ⁰ₙ₊₁` and universal for `Π⁰ₙ₊₁`, over
`ℕ` or any `Primcodable` type), monotonicity across levels, constant predicate lemmas, bounded
number quantifier closure, and level-one halting characterizations (`isSigma_one_iff_exists_code`
and `isPi_one_iff_exists_code` for total oracle families, with the forward direction
`IsSigma.exists_code` for arbitrary partial oracles) are proved once here. Both
`TauCeti.ArithmeticalHierarchy` (instantiating `ι = Unit`) and `TauCeti.ArithmeticalPointset`
(instantiating `ι = ℕ → ℕ`) delegate to this development.

This formalization adapts `TauCeti.Computability.Hierarchy.Basic` and
`TauCeti.Computability.Hierarchy.Closure` to indexed oracle families.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter IV.1.
* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd edition, AMS, 2009, Chapter 3C.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace TauCeti.ArithmeticalHierarchy.Uniform

universe u v w x

/-- Lightface `Σ⁰ₙ` predicates over an indexed oracle family `O : ι → ℕ →. ℕ`: quantifier-free
predicates are decided by a uniformly computable Boolean program, and each successor adds an
existential number quantifier in front of the complement of a predicate at the preceding level. -/
def IsSigma {ι : Type v} (O : ι → ℕ →. ℕ) :
    (n : ℕ) → {α : Type u} → [Primcodable α] → (α × ι → Prop) → Prop
  | 0, α, _, P => ∃ b : α × ι → Bool, UniformComputable O b ∧ ∀ p, b p = true ↔ P p
  | n + 1, α, _, P => ∃ Q : (α × ℕ) × ι → Prop,
      IsSigma O n (fun q => ¬ Q q) ∧ ∀ p, P p ↔ ∃ y : ℕ, Q ((p.1, y), p.2)

/-- Lightface `Π⁰ₙ` predicates over `O`: the complement is `Σ⁰ₙ`. -/
def IsPi {ι : Type v} (O : ι → ℕ →. ℕ) (n : ℕ) {α : Type u} [Primcodable α]
    (P : α × ι → Prop) : Prop :=
  IsSigma O n (fun p => ¬ P p)

/-- Lightface `Δ⁰ₙ` predicates over `O`: both `Σ⁰ₙ` and `Π⁰ₙ`. -/
def IsDelta {ι : Type v} (O : ι → ℕ →. ℕ) (n : ℕ) {α : Type u} [Primcodable α]
    (P : α × ι → Prop) : Prop :=
  IsSigma O n P ∧ IsPi O n P

variable {ι : Type v} {ι' : Type x} {O : ι → ℕ →. ℕ} {O' : ι' → ℕ →. ℕ}
  {n m : ℕ} {α : Type u} {β : Type w} [Primcodable α] [Primcodable β]
  {P Q : α × ι → Prop}

/-! ### Basic characterization and complementation -/

/-- `Δ⁰ₙ` membership means simultaneous `Σ⁰ₙ` and `Π⁰ₙ` membership. -/
theorem isDelta_iff : IsDelta O n P ↔ IsSigma O n P ∧ IsPi O n P := Iff.rfl

/-- Level-zero `Σ⁰₀` predicates are those decided by a uniformly computable Boolean program. -/
theorem isSigma_zero_iff :
    IsSigma O 0 P ↔ ∃ b : α × ι → Bool, UniformComputable O b ∧ ∀ p, b p = true ↔ P p := by
  rw [IsSigma]

/-- `Σ⁰ₙ` membership depends only on the extension of the predicate. -/
theorem IsSigma.of_eq (h : IsSigma O n P) (hPQ : ∀ p, P p ↔ Q p) : IsSigma O n Q := by
  have : P = Q := funext fun p => propext (hPQ p)
  exact this ▸ h

/-- `Π⁰ₙ` membership depends only on the extension of the predicate. -/
theorem IsPi.of_eq (h : IsPi O n P) (hPQ : ∀ p, P p ↔ Q p) : IsPi O n Q :=
  IsSigma.of_eq h fun p => (hPQ p).not

/-- `Δ⁰ₙ` membership depends only on the extension of the predicate. -/
theorem IsDelta.of_eq (h : IsDelta O n P) (hPQ : ∀ p, P p ↔ Q p) : IsDelta O n Q :=
  ⟨h.1.of_eq hPQ, h.2.of_eq hPQ⟩

/-- Complementation exchanges `Π⁰ₙ` and `Σ⁰ₙ`. -/
@[simp]
theorem isPi_not_iff : IsPi O n (fun p => ¬ P p) ↔ IsSigma O n P := by
  simp [IsPi]

/-- Complementation exchanges `Σ⁰ₙ` and `Π⁰ₙ`. -/
@[simp]
theorem isSigma_not_iff : IsSigma O n (fun p => ¬ P p) ↔ IsPi O n P := Iff.rfl

/-- Complementation preserves `Δ⁰ₙ`. -/
@[simp]
theorem isDelta_not_iff : IsDelta O n (fun p => ¬ P p) ↔ IsDelta O n P := by
  simp [IsDelta, and_comm]

/-- A `Σ⁰ₙ₊₁` predicate is an existential number projection of a `Π⁰ₙ` predicate. -/
theorem isSigma_succ_iff : IsSigma O (n + 1) P ↔
    ∃ R : (α × ℕ) × ι → Prop, IsPi O n R ∧ ∀ p, P p ↔ ∃ y : ℕ, R ((p.1, y), p.2) := by
  rw [IsSigma]; rfl

/-- A `Π⁰ₙ₊₁` predicate is a universal number projection of a `Σ⁰ₙ` predicate. -/
theorem isPi_succ_iff : IsPi O (n + 1) P ↔
    ∃ R : (α × ℕ) × ι → Prop, IsSigma O n R ∧ ∀ p, P p ↔ ∀ y : ℕ, R ((p.1, y), p.2) := by
  classical
  rw [IsPi, isSigma_succ_iff]
  constructor
  · rintro ⟨R, hR, heq⟩
    exact ⟨fun q => ¬ R q, hR, fun p => by simpa using (heq p).not⟩
  · rintro ⟨R, hR, heq⟩
    exact ⟨fun q => ¬ R q, isPi_not_iff.2 hR, fun p => by simp [heq p]⟩

/-- At level zero complementation preserves `Σ⁰₀`. -/
@[simp]
theorem isPi_zero_iff : IsPi O 0 P ↔ IsSigma O 0 P := by
  classical
  have hnot {R : α × ι → Prop} (h : IsSigma O 0 R) : IsSigma O 0 (fun p => ¬ R p) := by
    obtain ⟨b, hb, heq⟩ := h
    exact ⟨fun p => !b p, hb.comp_computable Primrec.not.to_comp, fun p => by simp [← heq p]⟩
  exact ⟨fun h => (hnot h).of_eq (by simp), hnot⟩

/-- The level-zero intersection class coincides with `Σ⁰₀`. -/
@[simp]
theorem isDelta_zero_iff : IsDelta O 0 P ↔ IsSigma O 0 P := by
  simp [IsDelta]

/-- At level one there is a single existential number quantifier over a uniformly computable
Boolean matrix. -/
theorem isSigma_one_iff : IsSigma O 1 P ↔
    ∃ b : (α × ℕ) × ι → Bool, UniformComputable O b ∧
      ∀ p, P p ↔ ∃ y : ℕ, b ((p.1, y), p.2) = true := by
  rw [isSigma_succ_iff]
  constructor
  · rintro ⟨R, hR, heq⟩
    obtain ⟨b, hb, hdec⟩ := isPi_zero_iff.1 hR
    exact ⟨b, hb, fun p => (heq p).trans (exists_congr fun y => (hdec ((p.1, y), p.2)).symm)⟩
  · rintro ⟨b, hb, heq⟩
    exact ⟨fun q => b q = true, isPi_zero_iff.2 ⟨b, hb, fun _ => Iff.rfl⟩, heq⟩

/-! ### Substitution and sectioning -/

/-- `Σ⁰ₙ` is closed under uniformly computable substitution in both coordinates over an arbitrary
indexed family of partial oracles `O : ι → ℕ →. ℕ`, including uniformly compiled changes of the
oracle family. -/
theorem IsSigma.preimage {P : α × ι' → Prop} (h : IsSigma O' n P)
    {f : β × ι → α} {F : β × ι → ι'}
    (hf : UniformComputable O f)
    (hF : ∃ cF : Code, ∀ (b : β) (i : ι),
      Code.eval (O i) (cF.curry (encode b)) = O' (F (b, i))) :
    IsSigma O n (fun p => P (f p, F p)) := by
  induction n generalizing α β with
  | zero =>
    obtain ⟨b, hb, heq⟩ := h
    exact ⟨fun p => b (f p, F p), hb.comp hf hF, fun p => heq (f p, F p)⟩
  | succ n ih =>
    obtain ⟨R, hR, heq⟩ := h
    obtain ⟨cF, hcF⟩ := hF
    let f' : (β × ℕ) × ι → α × ℕ := fun q => (f (q.1.1, q.2), q.1.2)
    have hf' : UniformComputable O f' :=
      (hf.comp_fst (UniformComputable.of_computable Computable.fst)).pair
        (UniformComputable.of_computable Computable.snd)
    refine ⟨fun q => R (f' q, F (q.1.1, q.2)), ih hR hf'
      ⟨Code.comp cF (Code.pair (Code.comp Code.left Code.left) Code.right), fun q i => by
        funext k
        have h1 : (encode q.1) ∈ Code.eval (O i) (Code.comp Code.left Code.left)
            (Nat.pair (encode q) k) := by
          simp only [Code.eval_comp, Code.eval_left, Nat.unpair_pair, PFun.some_bind,
            Part.mem_some_iff]
          rw [encode_prod_val, Nat.unpair_pair]
        have h2 : k ∈ Code.eval (O i) Code.right (Nat.pair (encode q) k) := by simp
        rw [Code.eval_curry, Code.eval_comp_pair h1 h2, ← Code.eval_curry, hcF q.1 i]⟩,
      fun p => heq (f p, F p)⟩

/-- `Π⁰ₙ` is closed under uniformly computable substitution in both coordinates over an arbitrary
indexed family of partial oracles. -/
theorem IsPi.preimage {P : α × ι' → Prop} (h : IsPi O' n P)
    {f : β × ι → α} {F : β × ι → ι'}
    (hf : UniformComputable O f)
    (hF : ∃ cF : Code, ∀ (b : β) (i : ι),
      Code.eval (O i) (cF.curry (encode b)) = O' (F (b, i))) :
    IsPi O n (fun p => P (f p, F p)) :=
  IsSigma.preimage h hf hF

/-- `Δ⁰ₙ` is closed under uniformly computable substitution in both coordinates over an arbitrary
indexed family of partial oracles. -/
theorem IsDelta.preimage {P : α × ι' → Prop} (h : IsDelta O' n P)
    {f : β × ι → α} {F : β × ι → ι'}
    (hf : UniformComputable O f)
    (hF : ∃ cF : Code, ∀ (b : β) (i : ι),
      Code.eval (O i) (cF.curry (encode b)) = O' (F (b, i))) :
    IsDelta O n (fun p => P (f p, F p)) :=
  ⟨h.1.preimage hf hF, h.2.preimage hf hF⟩

/-- `Σ⁰ₙ` is closed under uniformly computable changes of the discrete coordinate keeping the
same oracle. -/
theorem IsSigma.preimage_fst_uniform (h : IsSigma O n P) {f : β × ι → α}
    (hf : UniformComputable O f) : IsSigma O n (fun p => P (f p, p.2)) :=
  h.preimage hf ⟨Code.comp Code.oracle Code.right, fun _ _ => funext fun _ => by
    simp [Code.eval_curry, PFun.some_bind]⟩

/-- `Π⁰ₙ` is closed under uniformly computable changes of the discrete coordinate keeping the
same oracle. -/
theorem IsPi.preimage_fst_uniform (h : IsPi O n P) {f : β × ι → α}
    (hf : UniformComputable O f) : IsPi O n (fun p => P (f p, p.2)) :=
  IsSigma.preimage_fst_uniform h hf

/-- `Δ⁰ₙ` is closed under uniformly computable changes of the discrete coordinate keeping the
same oracle. -/
theorem IsDelta.preimage_fst_uniform (h : IsDelta O n P) {f : β × ι → α}
    (hf : UniformComputable O f) : IsDelta O n (fun p => P (f p, p.2)) :=
  ⟨h.1.preimage_fst_uniform hf, h.2.preimage_fst_uniform hf⟩

/-- `Σ⁰ₙ` is closed under computable changes of the discrete coordinate. -/
theorem IsSigma.preimage_fst (h : IsSigma O n P) {f : β → α} (hf : Computable f) :
    IsSigma O n (fun p => P (f p.1, p.2)) :=
  h.preimage_fst_uniform (UniformComputable.of_computable hf)

/-- `Π⁰ₙ` is closed under computable changes of the discrete coordinate. -/
theorem IsPi.preimage_fst (h : IsPi O n P) {f : β → α} (hf : Computable f) :
    IsPi O n (fun p => P (f p.1, p.2)) :=
  IsSigma.preimage_fst h hf

/-- `Δ⁰ₙ` is closed under computable changes of the discrete coordinate. -/
theorem IsDelta.preimage_fst (h : IsDelta O n P) {f : β → α} (hf : Computable f) :
    IsDelta O n (fun p => P (f p.1, p.2)) :=
  ⟨h.1.preimage_fst hf, h.2.preimage_fst hf⟩

/-- Fixing the oracle index sends `Σ⁰ₙ` over `O` to `Σ⁰ₙ` over the singleton family `{O i}`. -/
theorem IsSigma.section (h : IsSigma O n P) (i : ι) :
    IsSigma (fun _ : Unit => O i) n (fun q : α × Unit => P (q.1, i)) := by
  induction n generalizing α with
  | zero =>
    obtain ⟨b, hb, heq⟩ := h
    obtain ⟨cb, hcb⟩ := uniformComputable_iff.1 hb
    exact ⟨fun q => b (q.1, i), uniformComputable_iff.2 ⟨cb, fun a _ => hcb a i⟩,
      fun q => heq (q.1, i)⟩
  | succ n ih =>
    obtain ⟨R, hR, heq⟩ := h
    exact ⟨fun q => R (q.1, i), ih hR, fun q => heq (q.1, i)⟩

/-- Fixing the oracle index sends `Π⁰ₙ` over `O` to `Π⁰ₙ` over the singleton family `{O i}`. -/
theorem IsPi.section (h : IsPi O n P) (i : ι) :
    IsPi (fun _ : Unit => O i) n (fun q : α × Unit => P (q.1, i)) :=
  IsSigma.section h i

/-- Fixing the oracle index sends `Δ⁰ₙ` over `O` to `Δ⁰ₙ` over the singleton family `{O i}`. -/
theorem IsDelta.section (h : IsDelta O n P) (i : ι) :
    IsDelta (fun _ : Unit => O i) n (fun q : α × Unit => P (q.1, i)) :=
  ⟨h.1.section i, h.2.section i⟩

/-! ### Level shifts and constant predicates -/

/-- A `Π⁰ₙ` predicate is `Σ⁰ₙ₊₁` by adding a dummy existential quantifier. -/
theorem IsPi.sigma_succ (hP : IsPi O n P) : IsSigma O (n + 1) P :=
  isSigma_succ_iff.2 ⟨fun q => P (q.1.1, q.2), hP.preimage_fst Computable.fst, fun _ => by simp⟩

/-- A `Σ⁰ₙ` predicate is `Π⁰ₙ₊₁` by adding a dummy universal quantifier. -/
theorem IsSigma.pi_succ (hP : IsSigma O n P) : IsPi O (n + 1) P :=
  isPi_succ_iff.2 ⟨fun q => P (q.1.1, q.2), hP.preimage_fst Computable.fst, fun _ => by simp⟩

/-- Quantifier-free predicates are `Σ⁰₁` by adding a dummy number variable. -/
theorem IsSigma.one_of_zero (h : IsSigma O 0 P) : IsSigma O 1 P :=
  (isPi_zero_iff.2 h).sigma_succ

/-- `Σ⁰ₙ` is included in `Σ⁰ₙ₊₁`. -/
theorem IsSigma.succ (hP : IsSigma O n P) : IsSigma O (n + 1) P := by
  induction n generalizing α with
  | zero => exact hP.one_of_zero
  | succ n ih =>
    obtain ⟨R, hR, heq⟩ := isSigma_succ_iff.1 hP
    exact isSigma_succ_iff.2 ⟨R, isSigma_not_iff.1 (ih (isSigma_not_iff.2 hR)), heq⟩

/-- `Π⁰ₙ` is included in `Π⁰ₙ₊₁`. -/
theorem IsPi.succ (hP : IsPi O n P) : IsPi O (n + 1) P :=
  isSigma_not_iff.1 (isSigma_not_iff.2 hP).succ

/-- Every `Σ⁰ₙ` predicate is `Δ⁰ₙ₊₁`. -/
theorem IsSigma.delta_succ (hP : IsSigma O n P) : IsDelta O (n + 1) P :=
  isDelta_iff.2 ⟨hP.succ, hP.pi_succ⟩

/-- Every `Π⁰ₙ` predicate is `Δ⁰ₙ₊₁`. -/
theorem IsPi.delta_succ (hP : IsPi O n P) : IsDelta O (n + 1) P :=
  isDelta_iff.2 ⟨hP.sigma_succ, hP.succ⟩

/-- `Σ⁰ₙ` is monotone in the level. -/
theorem IsSigma.of_le (hP : IsSigma O n P) (hnm : n ≤ m) : IsSigma O m P := by
  induction hnm with
  | refl => exact hP
  | step _ ih => exact ih.succ

/-- `Π⁰ₙ` is monotone in the level. -/
theorem IsPi.of_le (hP : IsPi O n P) (hnm : n ≤ m) : IsPi O m P :=
  isSigma_not_iff.1 ((isSigma_not_iff.2 hP).of_le hnm)

/-- `Δ⁰ₙ` is monotone in the level. -/
theorem IsDelta.of_le (hP : IsDelta O n P) (hnm : n ≤ m) : IsDelta O m P :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hP).1.of_le hnm, (isDelta_iff.1 hP).2.of_le hnm⟩

/-- Every constant predicate belongs to `Σ⁰ₙ` at every level. -/
@[simp]
theorem isSigma_const (p : Prop) : IsSigma O n (fun _ : α × ι => p) := by
  classical
  have h0 : IsSigma O 0 (fun _ : α × ι => p) :=
    isSigma_zero_iff.2 ⟨fun _ => decide p, UniformComputable.const (decide p), fun _ => by simp⟩
  exact h0.of_le (Nat.zero_le _)

/-- Every constant predicate belongs to `Π⁰ₙ` at every level. -/
@[simp]
theorem isPi_const (p : Prop) : IsPi O n (fun _ : α × ι => p) :=
  isSigma_const (¬ p)

/-- Every constant predicate belongs to `Δ⁰ₙ` at every level. -/
@[simp]
theorem isDelta_const (p : Prop) : IsDelta O n (fun _ : α × ι => p) :=
  ⟨isSigma_const p, isPi_const p⟩

/-! ### Post complementation -/

/-- **Post complementation.** A `Δ⁰₁` predicate over `O` is `Σ⁰₀` over `O`. -/
theorem isDelta_one_iff_isSigma_zero : IsDelta O 1 P ↔ IsSigma O 0 P := by
  classical
  refine ⟨fun h => ?_, fun h => isDelta_iff.2
    ⟨h.one_of_zero, isSigma_not_iff.1 (isSigma_not_iff.2 (isPi_zero_iff.2 h)).one_of_zero⟩⟩
  obtain ⟨hP, hNP⟩ := isDelta_iff.1 h
  obtain ⟨b₁, hb₁, h₁⟩ := isSigma_one_iff.1 hP
  obtain ⟨b₂, hb₂, h₂⟩ := isSigma_one_iff.1 (isSigma_not_iff.2 hNP)
  obtain ⟨c₁, hc₁⟩ := uniformComputable_iff.1 hb₁
  obtain ⟨c₂, hc₂⟩ := uniformComputable_iff.1 hb₂
  have hex : ∀ p : α × ι, ∃ y, (b₁ ((p.1, y), p.2) || b₂ ((p.1, y), p.2)) = true := fun p => by
    by_cases hp : P p
    · obtain ⟨y, hy⟩ := (h₁ p).1 hp
      exact ⟨y, by simp [hy]⟩
    · obtain ⟨y, hy⟩ := (h₂ p).1 hp
      exact ⟨y, by simp [hy]⟩
  have hor : ∀ (a : α) (i : ι) (y : ℕ),
      Code.eval (O i) (Code.boolOr c₁ c₂) (Nat.pair (encode a) y) =
        Part.some (encode (b₁ ((a, y), i) || b₂ ((a, y), i))) := fun a i y =>
    Code.eval_boolOr (O i) c₁ c₂ (Nat.pair (encode a) y) (b₁ ((a, y), i)) (b₂ ((a, y), i))
      (by rw [← encode_nat y, ← encode_prod_val, hc₁ (a, y) i]; exact Part.mem_some _)
      (by rw [← encode_nat y, ← encode_prod_val, hc₂ (a, y) i]; exact Part.mem_some _)
  let cSearch := Code.searchStagesIndex (Code.boolOr c₁ c₂)
  refine isSigma_zero_iff.2 ⟨fun p => b₁ ((p.1, Nat.find (hex p)), p.2),
    uniformComputable_iff.2
      ⟨Code.comp c₁ (Code.pair (Code.pair Code.left Code.right) cSearch), fun a i => ?_⟩,
    fun p => ⟨fun hb => (h₁ p).2 ⟨_, hb⟩, fun hp => ?_⟩⟩
  · have hfind : Nat.find (hex (a, i)) ∈ Code.eval (O i) cSearch (encode a) :=
      (Code.eval_searchStagesIndex_bool_eq_some (hor a i) (hex (a, i))) ▸ Part.mem_some _
    rw [Code.eval_comp_pair (Code.eval_pair_left_right (encode a) ▸ Part.mem_some _) hfind,
      ← encode_nat (Nat.find (hex (a, i))), ← encode_prod_val, hc₁ (a, Nat.find (hex (a, i))) i,
      encode_nat]
  · rcases Bool.or_eq_true_iff.1 (Nat.find_spec (hex p)) with h₁' | h₂'
    · exact h₁'
    · exact False.elim (((h₂ p).2 ⟨_, h₂'⟩) hp)

/-! ### Boolean connectives and finite unions/intersections -/

private theorem sigma_zero_and_or (hP : IsSigma O 0 P) (hQ : IsSigma O 0 Q) :
    IsSigma O 0 (fun p => P p ∧ Q p) ∧ IsSigma O 0 (fun p => P p ∨ Q p) := by
  obtain ⟨b, hb, hbeq⟩ := isSigma_zero_iff.1 hP
  obtain ⟨c, hc, hceq⟩ := isSigma_zero_iff.1 hQ
  exact ⟨isSigma_zero_iff.2 ⟨fun p => b p && c p,
      (hb.pair hc).comp_computable Primrec.and.to_comp, fun p => by simp [hbeq, hceq]⟩,
    isSigma_zero_iff.2 ⟨fun p => b p || c p,
      (hb.pair hc).comp_computable Primrec.or.to_comp, fun p => by simp [hbeq, hceq]⟩⟩

private theorem sigma_and_or (hP : IsSigma O n P) (hQ : IsSigma O n Q) :
    IsSigma O n (fun p => P p ∧ Q p) ∧ IsSigma O n (fun p => P p ∨ Q p) := by
  classical
  induction n generalizing α with
  | zero => exact sigma_zero_and_or hP hQ
  | succ n ih =>
    obtain ⟨R, hR, hReq⟩ := isSigma_succ_iff.1 hP
    obtain ⟨S, hS, hSeq⟩ := isSigma_succ_iff.1 hQ
    have hR' := (isSigma_not_iff.2 hR).preimage_fst
      (Computable.fst.pair (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
    have hS' := (isSigma_not_iff.2 hS).preimage_fst
      (Computable.fst.pair (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
    obtain ⟨hand, hor⟩ := ih hR' hS'
    constructor
    · refine isSigma_succ_iff.2
        ⟨fun q => R ((q.1.1, q.1.2.unpair.1), q.2) ∧ S ((q.1.1, q.1.2.unpair.2), q.2),
          isSigma_not_iff.1 (hor.of_eq fun _ => not_and_or.symm), fun p => ?_⟩
      simp only [hReq, hSeq]
      exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨Nat.pair i j, by simpa using ⟨hi, hj⟩⟩,
        fun ⟨_, hi, hj⟩ => ⟨⟨_, hi⟩, ⟨_, hj⟩⟩⟩
    · refine isSigma_succ_iff.2
        ⟨fun q => R ((q.1.1, q.1.2.unpair.1), q.2) ∨ S ((q.1.1, q.1.2.unpair.2), q.2),
          isSigma_not_iff.1 (hand.of_eq (by simp)), fun p => ?_⟩
      simp only [hReq, hSeq]
      exact ⟨fun h => h.elim (fun ⟨i, hi⟩ => ⟨Nat.pair i 0, by simpa using Or.inl hi⟩)
          (fun ⟨j, hj⟩ => ⟨Nat.pair 0 j, by simpa using Or.inr hj⟩),
        fun ⟨_, h⟩ => h.elim (fun hi => Or.inl ⟨_, hi⟩) (fun hj => Or.inr ⟨_, hj⟩)⟩

/-- `Σ⁰ₙ` is closed under conjunction. -/
theorem IsSigma.and (hP : IsSigma O n P) (hQ : IsSigma O n Q) :
    IsSigma O n (fun p => P p ∧ Q p) :=
  (sigma_and_or hP hQ).1

/-- `Σ⁰ₙ` is closed under disjunction. -/
theorem IsSigma.or (hP : IsSigma O n P) (hQ : IsSigma O n Q) :
    IsSigma O n (fun p => P p ∨ Q p) :=
  (sigma_and_or hP hQ).2

/-- `Π⁰ₙ` is closed under conjunction. -/
theorem IsPi.and (hP : IsPi O n P) (hQ : IsPi O n Q) :
    IsPi O n (fun p => P p ∧ Q p) := by
  classical
  exact isSigma_not_iff.1
    (((isSigma_not_iff.2 hP).or (isSigma_not_iff.2 hQ)).of_eq fun _ => not_and_or.symm)

/-- `Π⁰ₙ` is closed under disjunction. -/
theorem IsPi.or (hP : IsPi O n P) (hQ : IsPi O n Q) :
    IsPi O n (fun p => P p ∨ Q p) :=
  isSigma_not_iff.1 (((isSigma_not_iff.2 hP).and (isSigma_not_iff.2 hQ)).of_eq (by simp))

/-- `Δ⁰ₙ` is closed under conjunction. -/
theorem IsDelta.and (hP : IsDelta O n P) (hQ : IsDelta O n Q) :
    IsDelta O n (fun p => P p ∧ Q p) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hP).1.and (isDelta_iff.1 hQ).1,
    (isDelta_iff.1 hP).2.and (isDelta_iff.1 hQ).2⟩

/-- `Δ⁰ₙ` is closed under disjunction. -/
theorem IsDelta.or (hP : IsDelta O n P) (hQ : IsDelta O n Q) :
    IsDelta O n (fun p => P p ∨ Q p) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hP).1.or (isDelta_iff.1 hQ).1,
    (isDelta_iff.1 hP).2.or (isDelta_iff.1 hQ).2⟩

/-- Implication from a `Π⁰ₙ` antecedent to a `Σ⁰ₙ` consequent is `Σ⁰ₙ`. -/
theorem IsSigma.imp (hP : IsPi O n P) (hQ : IsSigma O n Q) :
    IsSigma O n (fun p => P p → Q p) := by
  classical
  exact ((isSigma_not_iff.2 hP).or hQ).of_eq fun _ => imp_iff_not_or.symm

/-- Implication from a `Σ⁰ₙ` antecedent to a `Π⁰ₙ` consequent is `Π⁰ₙ`. -/
theorem IsPi.imp (hP : IsSigma O n P) (hQ : IsPi O n Q) :
    IsPi O n (fun p => P p → Q p) := by
  classical
  exact isSigma_not_iff.1 ((hP.and (isSigma_not_iff.2 hQ)).of_eq fun _ => not_imp.symm)

/-- `Δ⁰ₙ` is closed under implication. -/
theorem IsDelta.imp (hP : IsDelta O n P) (hQ : IsDelta O n Q) :
    IsDelta O n (fun p => P p → Q p) :=
  isDelta_iff.2 ⟨IsSigma.imp (isDelta_iff.1 hP).2 (isDelta_iff.1 hQ).1,
    IsPi.imp (isDelta_iff.1 hP).1 (isDelta_iff.1 hQ).2⟩

/-- `Σ⁰ₙ` is closed under finite conjunctions, including the empty family. -/
theorem IsSigma.forall_mem_finset {κ : Type*} {s : Finset κ} {R : κ → α × ι → Prop}
    (hR : ∀ k ∈ s, IsSigma O n (R k)) : IsSigma O n (fun p => ∀ k ∈ s, R k p) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (isSigma_const True).of_eq fun _ => by simp
  | @insert k s _ ih =>
    exact ((hR k (Finset.mem_insert_self k s)).and
      (ih fun j hj => hR j (Finset.mem_insert_of_mem hj))).of_eq fun _ => by simp

/-- `Σ⁰ₙ` is closed under finite disjunctions, including the empty family. -/
theorem IsSigma.exists_mem_finset {κ : Type*} {s : Finset κ} {R : κ → α × ι → Prop}
    (hR : ∀ k ∈ s, IsSigma O n (R k)) : IsSigma O n (fun p => ∃ k ∈ s, R k p) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (isSigma_const False).of_eq fun _ => by simp
  | @insert k s _ ih =>
    exact ((hR k (Finset.mem_insert_self k s)).or
      (ih fun j hj => hR j (Finset.mem_insert_of_mem hj))).of_eq fun _ => by simp

/-- `Π⁰ₙ` is closed under finite conjunctions, including the empty family. -/
theorem IsPi.forall_mem_finset {κ : Type*} {s : Finset κ} {R : κ → α × ι → Prop}
    (hR : ∀ k ∈ s, IsPi O n (R k)) : IsPi O n (fun p => ∀ k ∈ s, R k p) := by
  classical
  exact isSigma_not_iff.1
    ((IsSigma.exists_mem_finset fun k hk => isSigma_not_iff.2 (hR k hk)).of_eq fun _ => by simp)

/-- `Π⁰ₙ` is closed under finite disjunctions, including the empty family. -/
theorem IsPi.exists_mem_finset {κ : Type*} {s : Finset κ} {R : κ → α × ι → Prop}
    (hR : ∀ k ∈ s, IsPi O n (R k)) : IsPi O n (fun p => ∃ k ∈ s, R k p) :=
  isSigma_not_iff.1
    ((IsSigma.forall_mem_finset fun k hk => isSigma_not_iff.2 (hR k hk)).of_eq fun _ => by simp)

/-- `Δ⁰ₙ` is closed under finite conjunctions, including the empty family. -/
theorem IsDelta.forall_mem_finset {κ : Type*} {s : Finset κ} {R : κ → α × ι → Prop}
    (hR : ∀ k ∈ s, IsDelta O n (R k)) : IsDelta O n (fun p => ∀ k ∈ s, R k p) :=
  isDelta_iff.2 ⟨IsSigma.forall_mem_finset fun k hk => (isDelta_iff.1 (hR k hk)).1,
    IsPi.forall_mem_finset fun k hk => (isDelta_iff.1 (hR k hk)).2⟩

/-- `Δ⁰ₙ` is closed under finite disjunctions, including the empty family. -/
theorem IsDelta.exists_mem_finset {κ : Type*} {s : Finset κ} {R : κ → α × ι → Prop}
    (hR : ∀ k ∈ s, IsDelta O n (R k)) : IsDelta O n (fun p => ∃ k ∈ s, R k p) :=
  isDelta_iff.2 ⟨IsSigma.exists_mem_finset fun k hk => (isDelta_iff.1 (hR k hk)).1,
    IsPi.exists_mem_finset fun k hk => (isDelta_iff.1 (hR k hk)).2⟩

/-! ### Unbounded quantifier contraction -/

/-- At a positive `Σ⁰ₙ₊₁` level, an extra existential number quantifier contracts into the leading
quantifier. -/
theorem IsSigma.exists_nat {R : (α × ℕ) × ι → Prop} (hR : IsSigma O (n + 1) R) :
    IsSigma O (n + 1) (fun p => ∃ y : ℕ, R ((p.1, y), p.2)) := by
  obtain ⟨S, hS, heq⟩ := isSigma_succ_iff.1 hR
  refine isSigma_succ_iff.2 ⟨fun q => S (((q.1.1, q.1.2.unpair.1), q.1.2.unpair.2), q.2),
    hS.preimage_fst ((Computable.fst.pair
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))).pair
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))), fun p => ?_⟩
  simp only [heq]
  exact ⟨fun ⟨i, j, hij⟩ => ⟨Nat.pair i j, by simpa using hij⟩, fun ⟨_, hk⟩ => ⟨_, _, hk⟩⟩

/-- At a positive `Π⁰ₙ₊₁` level, an extra universal number quantifier contracts into the leading
quantifier. -/
theorem IsPi.forall_nat {R : (α × ℕ) × ι → Prop} (hR : IsPi O (n + 1) R) :
    IsPi O (n + 1) (fun p => ∀ y : ℕ, R ((p.1, y), p.2)) := by
  classical
  exact isSigma_not_iff.1 ((isSigma_not_iff.2 hR).exists_nat.of_eq (by simp))

/-- At a positive `Σ⁰ₙ₊₁` level, an existential quantifier over any `Primcodable` type contracts
into the leading quantifier. -/
theorem IsSigma.exists {R : (α × β) × ι → Prop} (hR : IsSigma O (n + 1) R) :
    IsSigma O (n + 1) (fun p => ∃ y : β, R ((p.1, y), p.2)) := by
  by_cases hne : Nonempty β
  · obtain ⟨b⟩ := hne
    let d : ℕ → β := fun k => (Encodable.decode k).getD b
    have hd : Computable d := Computable.decode.option_getD (Computable.const b)
    have hpre : IsSigma O (n + 1) fun q : (α × ℕ) × ι => R ((q.1.1, d q.1.2), q.2) :=
      hR.preimage_fst (Computable.fst.pair (hd.comp Computable.snd))
    exact hpre.exists_nat.of_eq fun p =>
      ⟨fun ⟨k, hk⟩ => ⟨d k, hk⟩, fun ⟨y, hy⟩ =>
        let ⟨k, hk⟩ := Encodable.surjective_decode_getD β b y
        ⟨k, by simpa [d, hk] using hy⟩⟩
  · exact (isSigma_const False).of_eq fun _ => ⟨False.elim, fun ⟨y, _⟩ => hne ⟨y⟩⟩

/-- At a positive `Π⁰ₙ₊₁` level, a universal quantifier over any `Primcodable` type contracts into
the leading quantifier. -/
theorem IsPi.forall {R : (α × β) × ι → Prop} (hR : IsPi O (n + 1) R) :
    IsPi O (n + 1) (fun p => ∀ y : β, R ((p.1, y), p.2)) := by
  classical
  exact isSigma_not_iff.1 ((isSigma_not_iff.2 hR).exists.of_eq (by simp))

/-! ### Bounded number quantification -/

private theorem isSigma_zero_exists_lt {R : (α × ℕ) × ι → Prop} (hR : IsSigma O 0 R)
    {b : α × ι → ℕ} (hb : UniformComputable O b) :
    IsSigma O 0 (fun p => ∃ y < b p, R ((p.1, y), p.2)) := by
  obtain ⟨d, hd, hdeq⟩ := isSigma_zero_iff.1 hR
  obtain ⟨cd, hcd⟩ := uniformComputable_iff.1 hd
  obtain ⟨cb, hcb⟩ := uniformComputable_iff.1 hb
  refine isSigma_zero_iff.2 ⟨fun p => (List.range (b p)).any fun y => d ((p.1, y), p.2),
    uniformComputable_iff.2
      ⟨Code.comp (Code.boundedOr cd) (Code.pair (Code.pair Code.left Code.right) cb),
        fun a i => ?_⟩,
    fun p => by simp [← hdeq]⟩
  have hstep : ∀ y < b (a, i),
      encode (d ((a, y), i)) ∈ Code.eval (O i) cd (Nat.pair (encode a) y) := fun y _ => by
    rw [← encode_nat y, ← encode_prod_val, hcd (a, y) i]
    exact Part.mem_some _
  rw [Code.eval_comp_pair (Code.eval_pair_left_right (encode a) ▸ Part.mem_some _)
    (by rw [hcb a i, encode_nat]; exact Part.mem_some _)]
  exact Code.eval_boundedOr hstep (b (a, i)) le_rfl

private theorem sigma_exists_lt_and_forall_lt {R : (α × ℕ) × ι → Prop} (hR : IsSigma O n R)
    {b : α × ι → ℕ} (hb : UniformComputable O b) :
    IsSigma O n (fun p => ∃ y < b p, R ((p.1, y), p.2)) ∧
      IsSigma O n (fun p => ∀ y < b p, R ((p.1, y), p.2)) := by
  classical
  induction n generalizing α with
  | zero =>
    have hnot : IsSigma O 0 (fun q => ¬ R q) := isSigma_not_iff.2 (isPi_zero_iff.2 hR)
    exact ⟨isSigma_zero_exists_lt hR hb,
      (isSigma_not_iff.2 (isPi_zero_iff.2 (isSigma_zero_exists_lt hnot hb))).of_eq fun _ => by simp⟩
  | succ n ih =>
    have hb' : UniformComputable O (fun q : (α × ℕ) × ι => b (q.1.1, q.2)) :=
      hb.comp_fst (UniformComputable.of_computable Computable.fst)
    constructor
    · have hlt : IsSigma O (n + 1) (fun q : (α × ℕ) × ι => q.1.2 < b (q.1.1, q.2)) :=
        (isSigma_zero_iff.2 ⟨fun q : (α × ℕ) × ι => decide (q.1.2 < b (q.1.1, q.2)),
          ((UniformComputable.of_computable Computable.snd).pair hb').comp_computable
            Primrec.nat_lt.decide.to_comp,
          fun _ => decide_eq_true_iff⟩).of_le (Nat.zero_le _)
      exact (hlt.and hR).exists_nat.of_eq fun _ => by simp
    · obtain ⟨S, hS, hSeq⟩ := isSigma_succ_iff.1 hR
      have hS' : IsSigma O n (fun q : (((α × ℕ) × ℕ) × ℕ) × ι =>
          ¬ S (((q.1.1.1.1, q.1.1.2), q.1.2), q.2)) :=
        (isSigma_not_iff.2 hS).preimage_fst <|
          ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
            (Computable.snd.comp Computable.fst)).pair Computable.snd
      have h₁ : IsSigma O n (fun v : ((α × ℕ) × ℕ) × ι =>
          ∀ w < v.1.1.2, ¬ S (((v.1.1.1, v.1.2), w), v.2)) :=
        (ih hS' (UniformComputable.of_computable (Computable.snd.comp Computable.fst))).2
      have h₂ : IsPi O n (fun q : (α × ℕ) × ι =>
          ∀ y < b (q.1.1, q.2), ∃ w < q.1.2, S (((q.1.1, y), w), q.2)) :=
        isSigma_not_iff.1 ((ih h₁ hb').1.of_eq fun _ => by simp)
      refine isSigma_succ_iff.2
        ⟨fun q => ∀ y < b (q.1.1, q.2), ∃ w < q.1.2, S (((q.1.1, y), w), q.2), h₂, fun p => ?_⟩
      simp only [hSeq]
      refine ⟨fun hm => ?_, fun ⟨_, hB⟩ y hy => let ⟨w, _, hw⟩ := hB y hy; ⟨w, hw⟩⟩
      let w (y : ℕ) : ℕ := if h : y < b p then (hm y h).choose else 0
      exact ⟨(Finset.range (b p)).sup w + 1, fun y hy =>
        ⟨w y, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.2 hy)), by
          simp only [w, dite_eq_left hy]
          exact (hm y hy).choose_spec⟩⟩

/-- `Σ⁰ₙ` is closed under bounded existential number quantifiers with uniformly computable
bounds. -/
theorem IsSigma.exists_lt {R : (α × ℕ) × ι → Prop} (hR : IsSigma O n R)
    {b : α × ι → ℕ} (hb : UniformComputable O b) :
    IsSigma O n (fun p => ∃ y < b p, R ((p.1, y), p.2)) :=
  (sigma_exists_lt_and_forall_lt hR hb).1

/-- `Σ⁰ₙ` is closed under bounded universal number quantifiers with uniformly computable bounds. -/
theorem IsSigma.forall_lt {R : (α × ℕ) × ι → Prop} (hR : IsSigma O n R)
    {b : α × ι → ℕ} (hb : UniformComputable O b) :
    IsSigma O n (fun p => ∀ y < b p, R ((p.1, y), p.2)) :=
  (sigma_exists_lt_and_forall_lt hR hb).2

/-- `Π⁰ₙ` is closed under bounded existential number quantifiers with uniformly computable
bounds. -/
theorem IsPi.exists_lt {R : (α × ℕ) × ι → Prop} (hR : IsPi O n R)
    {b : α × ι → ℕ} (hb : UniformComputable O b) :
    IsPi O n (fun p => ∃ y < b p, R ((p.1, y), p.2)) :=
  isSigma_not_iff.1 (((isSigma_not_iff.2 hR).forall_lt hb).of_eq fun _ => by simp)

/-- `Π⁰ₙ` is closed under bounded universal number quantifiers with uniformly computable bounds. -/
theorem IsPi.forall_lt {R : (α × ℕ) × ι → Prop} (hR : IsPi O n R)
    {b : α × ι → ℕ} (hb : UniformComputable O b) :
    IsPi O n (fun p => ∀ y < b p, R ((p.1, y), p.2)) := by
  classical
  exact isSigma_not_iff.1 (((isSigma_not_iff.2 hR).exists_lt hb).of_eq fun _ => by simp)

/-- `Δ⁰ₙ` is closed under bounded existential number quantifiers with uniformly computable
bounds. -/
theorem IsDelta.exists_lt {R : (α × ℕ) × ι → Prop} (hR : IsDelta O n R)
    {b : α × ι → ℕ} (hb : UniformComputable O b) :
    IsDelta O n (fun p => ∃ y < b p, R ((p.1, y), p.2)) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hR).1.exists_lt hb, (isDelta_iff.1 hR).2.exists_lt hb⟩

/-- `Δ⁰ₙ` is closed under bounded universal number quantifiers with uniformly computable bounds. -/
theorem IsDelta.forall_lt {R : (α × ℕ) × ι → Prop} (hR : IsDelta O n R)
    {b : α × ι → ℕ} (hb : UniformComputable O b) :
    IsDelta O n (fun p => ∀ y < b p, R ((p.1, y), p.2)) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hR).1.forall_lt hb, (isDelta_iff.1 hR).2.forall_lt hb⟩

/-- `Σ⁰ₙ` is closed under inclusive bounded existential number quantifiers with uniformly
computable bounds. -/
theorem IsSigma.exists_le {R : (α × ℕ) × ι → Prop} (hR : IsSigma O n R)
    {b : α × ι → ℕ} (hb : UniformComputable O b) :
    IsSigma O n (fun p => ∃ y ≤ b p, R ((p.1, y), p.2)) :=
  (hR.exists_lt (hb.comp_computable Primrec.succ.to_comp)).of_eq fun _ => by simp

/-- `Σ⁰ₙ` is closed under inclusive bounded universal number quantifiers with uniformly computable
bounds. -/
theorem IsSigma.forall_le {R : (α × ℕ) × ι → Prop} (hR : IsSigma O n R)
    {b : α × ι → ℕ} (hb : UniformComputable O b) :
    IsSigma O n (fun p => ∀ y ≤ b p, R ((p.1, y), p.2)) :=
  (hR.forall_lt (hb.comp_computable Primrec.succ.to_comp)).of_eq fun _ => by simp

/-- `Π⁰ₙ` is closed under inclusive bounded existential number quantifiers with uniformly
computable bounds. -/
theorem IsPi.exists_le {R : (α × ℕ) × ι → Prop} (hR : IsPi O n R)
    {b : α × ι → ℕ} (hb : UniformComputable O b) :
    IsPi O n (fun p => ∃ y ≤ b p, R ((p.1, y), p.2)) :=
  (hR.exists_lt (hb.comp_computable Primrec.succ.to_comp)).of_eq fun _ => by simp

/-- `Π⁰ₙ` is closed under inclusive bounded universal number quantifiers with uniformly computable
bounds. -/
theorem IsPi.forall_le {R : (α × ℕ) × ι → Prop} (hR : IsPi O n R)
    {b : α × ι → ℕ} (hb : UniformComputable O b) :
    IsPi O n (fun p => ∀ y ≤ b p, R ((p.1, y), p.2)) :=
  (hR.forall_lt (hb.comp_computable Primrec.succ.to_comp)).of_eq fun _ => by simp

/-- `Δ⁰ₙ` is closed under inclusive bounded existential number quantifiers with uniformly
computable bounds. -/
theorem IsDelta.exists_le {R : (α × ℕ) × ι → Prop} (hR : IsDelta O n R)
    {b : α × ι → ℕ} (hb : UniformComputable O b) :
    IsDelta O n (fun p => ∃ y ≤ b p, R ((p.1, y), p.2)) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hR).1.exists_le hb, (isDelta_iff.1 hR).2.exists_le hb⟩

/-- `Δ⁰ₙ` is closed under inclusive bounded universal number quantifiers with uniformly computable
bounds. -/
theorem IsDelta.forall_le {R : (α × ℕ) × ι → Prop} (hR : IsDelta O n R)
    {b : α × ι → ℕ} (hb : UniformComputable O b) :
    IsDelta O n (fun p => ∀ y ≤ b p, R ((p.1, y), p.2)) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hR).1.forall_le hb, (isDelta_iff.1 hR).2.forall_le hb⟩

/-! ### Level-one halting characterizations -/

/-- Every `Σ⁰₁` predicate over an arbitrary indexed family of partial oracles is the halting set
of a single oracle program on encoded discrete inputs. -/
theorem IsSigma.exists_code (h : IsSigma O 1 P) :
    ∃ c : Code, ∀ (a : α) (i : ι),
      P (a, i) ↔ (Code.eval (O i) c (encode a)).Dom := by
  obtain ⟨b, hb, heq⟩ := isSigma_one_iff.1 h
  obtain ⟨cb, hcb⟩ := uniformComputable_iff.1 hb
  refine ⟨Code.searchStagesIndex cb, fun a i => ?_⟩
  have hcb' : ∀ y : ℕ, Code.eval (O i) cb (Nat.pair (encode a) y) =
      Part.some (encode (b ((a, y), i))) := fun y => by
    rw [← encode_nat y, ← encode_prod_val, hcb (a, y) i, encode_nat]
  exact (heq (a, i)).trans (Code.dom_eval_searchStagesIndex_bool_iff hcb').symm

private theorem isSigma_one_of_exists_code {O : ι → ℕ → ℕ} {P : α × ι → Prop}
    (h : ∃ c : Code, ∀ (a : α) (i : ι),
      P (a, i) ↔ (Code.eval (O i : ℕ →. ℕ) c (encode a)).Dom) :
    IsSigma (fun i => (O i : ℕ →. ℕ)) 1 P := by
  obtain ⟨c, hc⟩ := h
  have hg : Primrec fun q : ℕ × ℕ × List ℕ =>
      encode (Code.evaln (fun z => q.2.2[z]?) q.2.1 c q.1).isSome :=
    Primrec.encode.comp <| Primrec.option_isSome.comp <|
      Code.primrec_evaln_list.comp <|
        (Primrec.snd.comp Primrec.snd).pair <|
          (Primrec.fst.comp Primrec.snd).pair <| (Primrec.const c).pair Primrec.fst
  obtain ⟨t, ht⟩ := Code.exists_code_answers_apply hg
  let b : (α × ℕ) × ι → Bool := fun q =>
    (Code.evaln (fun z => ((List.range q.1.2).map (O q.2))[z]?) q.1.2 c (encode q.1.1)).isSome
  refine isSigma_one_iff.2 ⟨b, uniformComputable_iff.2 ⟨t, fun p i => ?_⟩, fun p => ?_⟩
  · rw [encode_prod_val, encode_nat]
    exact ht (O i) (encode p.1) p.2
  · rw [hc p.1 p.2, Code.dom_eval_iff_exists_evaln_range_map]

/-- Over a family of total oracles `O : ι → ℕ → ℕ`, a predicate is `Σ⁰₁` if and only if it is the
halting set of a single oracle program on encoded discrete inputs. -/
theorem isSigma_one_iff_exists_code {O : ι → ℕ → ℕ} {P : α × ι → Prop} :
    IsSigma (fun i => (O i : ℕ →. ℕ)) 1 P ↔
      ∃ c : Code, ∀ (a : α) (i : ι),
        P (a, i) ↔ (Code.eval (O i : ℕ →. ℕ) c (encode a)).Dom :=
  ⟨IsSigma.exists_code, isSigma_one_of_exists_code⟩

/-- Over a family of total oracles `O : ι → ℕ → ℕ`, a predicate is `Π⁰₁` if and only if it is the
non-halting set of a single oracle program on encoded discrete inputs. -/
theorem isPi_one_iff_exists_code {O : ι → ℕ → ℕ} {P : α × ι → Prop} :
    IsPi (fun i => (O i : ℕ →. ℕ)) 1 P ↔
      ∃ c : Code, ∀ (a : α) (i : ι),
        P (a, i) ↔ ¬ (Code.eval (O i : ℕ →. ℕ) c (encode a)).Dom := by
  rw [← isSigma_not_iff, isSigma_one_iff_exists_code]
  exact exists_congr fun _ => forall₂_congr fun _ _ => not_iff_comm.trans (by tauto)

end TauCeti.ArithmeticalHierarchy.Uniform
