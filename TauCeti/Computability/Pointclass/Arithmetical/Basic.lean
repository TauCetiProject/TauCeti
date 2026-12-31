/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.TypeTwo.Join.Fin
public import TauCeti.Computability.TypeTwo.Uniform
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Data.PFun.Basic

/-!
# Lightface arithmetical pointsets over Baire space

This file defines the lightface arithmetical pointclasses `IsSigma n`, `IsPi n`, and `IsDelta n`
on product spaces `α × (ℕ → ℕ)` where `α` is any `Primcodable` type (coding finite tuples of
natural numbers via `Nat.pair`) and `ℕ → ℕ` is Baire space (coding finite tuples of reals via
`TauCeti.TypeTwo.joinFin`).

They instantiate the indexed-oracle hierarchy `TauCeti.ArithmeticalHierarchy.Uniform` at the
Baire-space oracle family `fun x : ℕ → ℕ => (x : ℕ →. ℕ)`. This development adapts
`TauCeti.Computability.Hierarchy.Basic` via `TauCeti.Computability.Hierarchy.Uniform`.

## Main definitions

* `TauCeti.ArithmeticalPointset.IsSigma`, `TauCeti.ArithmeticalPointset.IsPi`,
  `TauCeti.ArithmeticalPointset.IsDelta`: the lightface arithmetical pointclasses.

## Main results

* `TauCeti.ArithmeticalPointset.IsSigma.preimage`, `IsPi.preimage`, `IsDelta.preimage`: closure
  under uniformly computable substitution, with specializations to Type-2 computable maps and
  computable discrete maps.
* `TauCeti.ArithmeticalPointset.isSigma_one_iff_exists_code` and
  `TauCeti.ArithmeticalPointset.isPi_one_iff_exists_code`: level-one pointsets are exactly the
  halting sets and non-halting sets of single oracle programs.
* `TauCeti.ArithmeticalPointset.isSigma_one_unjoinFin_iff_exists_code` and
  `TauCeti.ArithmeticalPointset.isPi_one_unjoinFin_iff_exists_code`: multi-real forms via
  `TauCeti.TypeTwo.joinFin` and `TauCeti.TypeTwo.unjoinFin`.
* `TauCeti.ArithmeticalPointset.IsSigma.section_indicator`,
  `TauCeti.ArithmeticalPointset.isSigma_const_real_iff`,
  `TauCeti.ArithmeticalPointset.isPi_const_real_iff`,
  `TauCeti.ArithmeticalPointset.isDelta_const_real_iff`: agreement with
  `TauCeti.ArithmeticalHierarchy` on discrete predicates.

For the computable-prefix and descriptive-tree characterizations of `Σ⁰₁` and `Π⁰₁`, see
`TauCeti.Computability.Pointclass.Arithmetical.Tree`.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter IV.1.
* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd edition, AMS, 2009, Chapter 3C.
-/

public section

open Encodable TauCeti.Oracle.Single TauCeti.TypeTwo

namespace TauCeti.ArithmeticalPointset

/-! ### Arithmetical pointclasses -/

/-- Lightface `Σ⁰ₙ` pointsets on `α × (ℕ → ℕ)`: quantifier-free pointsets are decided by a
uniformly computable Boolean program, and each successor adds an existential number quantifier in
front of the complement of a predicate at the preceding level. -/
def IsSigma (n : ℕ) {α : Type*} [Primcodable α] (P : α × (ℕ → ℕ) → Prop) : Prop :=
  ArithmeticalHierarchy.Uniform.IsSigma (fun x : ℕ → ℕ => (x : ℕ →. ℕ)) n P

/-- Lightface `Π⁰ₙ` pointsets: the complement is `Σ⁰ₙ`. -/
def IsPi (n : ℕ) {α : Type*} [Primcodable α] (P : α × (ℕ → ℕ) → Prop) : Prop :=
  ArithmeticalHierarchy.Uniform.IsPi (fun x : ℕ → ℕ => (x : ℕ →. ℕ)) n P

/-- Lightface `Δ⁰ₙ` pointsets: both `Σ⁰ₙ` and `Π⁰ₙ`. -/
def IsDelta (n : ℕ) {α : Type*} [Primcodable α] (P : α × (ℕ → ℕ) → Prop) : Prop :=
  ArithmeticalHierarchy.Uniform.IsDelta (fun x : ℕ → ℕ => (x : ℕ →. ℕ)) n P

/-- Characterization of `IsSigma` as a Baire-space `Uniform.IsSigma`. -/
theorem isSigma_iff_uniform {n : ℕ} {α : Type*} [Primcodable α] {P : α × (ℕ → ℕ) → Prop} :
    IsSigma n P ↔ ArithmeticalHierarchy.Uniform.IsSigma (fun x : ℕ → ℕ => (x : ℕ →. ℕ)) n P :=
  Iff.rfl

/-- Characterization of `IsPi` as a Baire-space `Uniform.IsPi`. -/
theorem isPi_iff_uniform {n : ℕ} {α : Type*} [Primcodable α] {P : α × (ℕ → ℕ) → Prop} :
    IsPi n P ↔ ArithmeticalHierarchy.Uniform.IsPi (fun x : ℕ → ℕ => (x : ℕ →. ℕ)) n P :=
  Iff.rfl

/-- Characterization of `IsDelta` as a Baire-space `Uniform.IsDelta`. -/
theorem isDelta_iff_uniform {n : ℕ} {α : Type*} [Primcodable α] {P : α × (ℕ → ℕ) → Prop} :
    IsDelta n P ↔ ArithmeticalHierarchy.Uniform.IsDelta (fun x : ℕ → ℕ => (x : ℕ →. ℕ)) n P :=
  Iff.rfl

variable {n : ℕ} {α β : Type*} [Primcodable α] [Primcodable β]
  {P Q : α × (ℕ → ℕ) → Prop}

/-- `Δ⁰ₙ` membership means simultaneous `Σ⁰ₙ` and `Π⁰ₙ` membership. -/
theorem isDelta_iff : IsDelta n P ↔ IsSigma n P ∧ IsPi n P :=
  ArithmeticalHierarchy.Uniform.isDelta_iff

/-- Level-zero `Σ⁰₀` pointsets are those decided by a uniformly computable Boolean program. -/
theorem isSigma_zero_iff :
    IsSigma 0 P ↔ ∃ b : α × (ℕ → ℕ) → Bool, TypeTwo.UniformComputable b ∧ ∀ p, b p = true ↔ P p :=
  ArithmeticalHierarchy.Uniform.isSigma_zero_iff

/-- `Σ⁰ₙ` membership depends only on the extension of the predicate. -/
theorem IsSigma.of_eq (h : IsSigma n P) (hPQ : ∀ p, P p ↔ Q p) : IsSigma n Q :=
  ArithmeticalHierarchy.Uniform.IsSigma.of_eq h hPQ

/-- `Π⁰ₙ` membership depends only on the extension of the predicate. -/
theorem IsPi.of_eq (h : IsPi n P) (hPQ : ∀ p, P p ↔ Q p) : IsPi n Q :=
  ArithmeticalHierarchy.Uniform.IsPi.of_eq h hPQ

/-- `Δ⁰ₙ` membership depends only on the extension of the predicate. -/
theorem IsDelta.of_eq (h : IsDelta n P) (hPQ : ∀ p, P p ↔ Q p) : IsDelta n Q :=
  ArithmeticalHierarchy.Uniform.IsDelta.of_eq h hPQ

/-- Complementation exchanges `Π⁰ₙ` and `Σ⁰ₙ`. -/
@[simp]
theorem isPi_not_iff : IsPi n (fun p => ¬ P p) ↔ IsSigma n P :=
  ArithmeticalHierarchy.Uniform.isPi_not_iff

/-- Complementation exchanges `Σ⁰ₙ` and `Π⁰ₙ`. -/
@[simp]
theorem isSigma_not_iff : IsSigma n (fun p => ¬ P p) ↔ IsPi n P :=
  ArithmeticalHierarchy.Uniform.isSigma_not_iff

/-- Complementation preserves `Δ⁰ₙ`. -/
@[simp]
theorem isDelta_not_iff : IsDelta n (fun p => ¬ P p) ↔ IsDelta n P :=
  ArithmeticalHierarchy.Uniform.isDelta_not_iff

/-- A `Σ⁰ₙ₊₁` pointset is an existential number projection of a `Π⁰ₙ` pointset. -/
theorem isSigma_succ_iff : IsSigma (n + 1) P ↔
    ∃ R : (α × ℕ) × (ℕ → ℕ) → Prop, IsPi n R ∧ ∀ p, P p ↔ ∃ y : ℕ, R ((p.1, y), p.2) :=
  ArithmeticalHierarchy.Uniform.isSigma_succ_iff

/-- A `Π⁰ₙ₊₁` pointset is a universal number projection of a `Σ⁰ₙ` pointset. -/
theorem isPi_succ_iff : IsPi (n + 1) P ↔
    ∃ R : (α × ℕ) × (ℕ → ℕ) → Prop, IsSigma n R ∧ ∀ p, P p ↔ ∀ y : ℕ, R ((p.1, y), p.2) :=
  ArithmeticalHierarchy.Uniform.isPi_succ_iff

/-- At level zero complementation preserves `Σ⁰₀`. -/
@[simp]
theorem isPi_zero_iff : IsPi 0 P ↔ IsSigma 0 P :=
  ArithmeticalHierarchy.Uniform.isPi_zero_iff

/-- The level-zero intersection class coincides with `Σ⁰₀`. -/
@[simp]
theorem isDelta_zero_iff : IsDelta 0 P ↔ IsSigma 0 P :=
  ArithmeticalHierarchy.Uniform.isDelta_zero_iff

/-- Every constant pointset belongs to `Σ⁰ₙ` at every level. -/
@[simp]
theorem isSigma_const (p : Prop) : IsSigma n (fun _ : α × (ℕ → ℕ) => p) :=
  ArithmeticalHierarchy.Uniform.isSigma_const p

/-- Every constant pointset belongs to `Π⁰ₙ` at every level. -/
@[simp]
theorem isPi_const (p : Prop) : IsPi n (fun _ : α × (ℕ → ℕ) => p) :=
  ArithmeticalHierarchy.Uniform.isPi_const p

/-- Every constant pointset belongs to `Δ⁰ₙ` at every level. -/
@[simp]
theorem isDelta_const (p : Prop) : IsDelta n (fun _ : α × (ℕ → ℕ) => p) :=
  ArithmeticalHierarchy.Uniform.isDelta_const p

/-- At level one there is a single existential number quantifier over a uniformly computable
Boolean matrix. -/
theorem isSigma_one_iff : IsSigma 1 P ↔
    ∃ b : (α × ℕ) × (ℕ → ℕ) → Bool, TypeTwo.UniformComputable b ∧
      ∀ p, P p ↔ ∃ y : ℕ, b ((p.1, y), p.2) = true :=
  ArithmeticalHierarchy.Uniform.isSigma_one_iff

/-! ### Closure under uniformly computable substitution -/

/-- `Σ⁰ₙ` is closed under uniformly computable substitution in both coordinates. -/
theorem IsSigma.preimage (h : IsSigma n P) {f : β × (ℕ → ℕ) → α} {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : TypeTwo.UniformComputable f)
    (hF : TypeTwo.UniformComputable (fun p : (β × ℕ) × (ℕ → ℕ) => F (p.1.1, p.2) p.1.2)) :
    IsSigma n (fun p => P (f p, F p)) := by
  obtain ⟨cF, hcF⟩ := uniformComputable_iff.1 hF
  refine ArithmeticalHierarchy.Uniform.IsSigma.preimage (O := id) h hf
    ⟨cF, fun b x => funext fun k => ?_⟩
  dsimp only [id]
  rw [Code.eval_curry, ← encode_nat k, ← encode_prod_val, hcF (b, k) x, encode_nat, encode_nat,
    PFun.coe_val]

/-- `Π⁰ₙ` is closed under uniformly computable substitution in both coordinates. -/
theorem IsPi.preimage (h : IsPi n P) {f : β × (ℕ → ℕ) → α} {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : TypeTwo.UniformComputable f)
    (hF : TypeTwo.UniformComputable (fun p : (β × ℕ) × (ℕ → ℕ) => F (p.1.1, p.2) p.1.2)) :
    IsPi n (fun p => P (f p, F p)) :=
  isSigma_not_iff.1 ((isSigma_not_iff.2 h).preimage hf hF)

/-- `Δ⁰ₙ` is closed under uniformly computable substitution in both coordinates. -/
theorem IsDelta.preimage (h : IsDelta n P) {f : β × (ℕ → ℕ) → α} {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : TypeTwo.UniformComputable f)
    (hF : TypeTwo.UniformComputable (fun p : (β × ℕ) × (ℕ → ℕ) => F (p.1.1, p.2) p.1.2)) :
    IsDelta n (fun p => P (f p, F p)) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 h).1.preimage hf hF, (isDelta_iff.1 h).2.preimage hf hF⟩

/-- `Σ⁰ₙ` is closed under substitution by a computable discrete map and a Type-2 computable map. -/
theorem IsSigma.preimage_computable_type2 (h : IsSigma n P) {f : β → α}
    {F : (ℕ → ℕ) → ℕ → ℕ} (hf : Computable f) (hF : Type2Computable F) :
    IsSigma n (fun p => P (f p.1, F p.2)) := by
  have hFu : TypeTwo.UniformComputable (fun p : (β × ℕ) × (ℕ → ℕ) => F p.2 p.1.2) :=
    (uniformComputable_iff_type2Computable.2 hF).comp_fst
      (UniformComputable.of_computable Computable.snd)
  exact h.preimage (UniformComputable.of_computable hf) hFu

/-- `Π⁰ₙ` is closed under substitution by a computable discrete map and a Type-2 computable map. -/
theorem IsPi.preimage_computable_type2 (h : IsPi n P) {f : β → α}
    {F : (ℕ → ℕ) → ℕ → ℕ} (hf : Computable f) (hF : Type2Computable F) :
    IsPi n (fun p => P (f p.1, F p.2)) :=
  isSigma_not_iff.1 ((isSigma_not_iff.2 h).preimage_computable_type2 hf hF)

/-- `Δ⁰ₙ` is closed under substitution by a computable discrete map and a Type-2 computable map. -/
theorem IsDelta.preimage_computable_type2 (h : IsDelta n P) {f : β → α}
    {F : (ℕ → ℕ) → ℕ → ℕ} (hf : Computable f) (hF : Type2Computable F) :
    IsDelta n (fun p => P (f p.1, F p.2)) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 h).1.preimage_computable_type2 hf hF,
    (isDelta_iff.1 h).2.preimage_computable_type2 hf hF⟩

/-- `Σ⁰ₙ` is closed under computable changes of the discrete coordinate. -/
theorem IsSigma.preimage_fst (h : IsSigma n P) {f : β → α} (hf : Computable f) :
    IsSigma n (fun p => P (f p.1, p.2)) :=
  ArithmeticalHierarchy.Uniform.IsSigma.preimage_fst h hf

/-- `Π⁰ₙ` is closed under computable changes of the discrete coordinate. -/
theorem IsPi.preimage_fst (h : IsPi n P) {f : β → α} (hf : Computable f) :
    IsPi n (fun p => P (f p.1, p.2)) :=
  ArithmeticalHierarchy.Uniform.IsPi.preimage_fst h hf

/-- `Δ⁰ₙ` is closed under computable changes of the discrete coordinate. -/
theorem IsDelta.preimage_fst (h : IsDelta n P) {f : β → α} (hf : Computable f) :
    IsDelta n (fun p => P (f p.1, p.2)) :=
  ArithmeticalHierarchy.Uniform.IsDelta.preimage_fst h hf

/-- `Σ⁰ₙ` is closed under Type-2 computable changes of the real coordinate. -/
theorem IsSigma.preimage_snd (h : IsSigma n P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2Computable F) : IsSigma n (fun p => P (p.1, F p.2)) :=
  h.preimage_computable_type2 Computable.id hF

/-- `Π⁰ₙ` is closed under Type-2 computable changes of the real coordinate. -/
theorem IsPi.preimage_snd (h : IsPi n P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2Computable F) : IsPi n (fun p => P (p.1, F p.2)) :=
  isSigma_not_iff.1 ((isSigma_not_iff.2 h).preimage_snd hF)

/-- `Δ⁰ₙ` is closed under Type-2 computable changes of the real coordinate. -/
theorem IsDelta.preimage_snd (h : IsDelta n P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2Computable F) : IsDelta n (fun p => P (p.1, F p.2)) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 h).1.preimage_snd hF, (isDelta_iff.1 h).2.preimage_snd hF⟩

/-- A `Π⁰ₙ` pointset is `Σ⁰ₙ₊₁` by adding a dummy existential quantifier. -/
theorem IsPi.sigma_succ (hP : IsPi n P) : IsSigma (n + 1) P :=
  isSigma_succ_iff.2 ⟨fun q => P (q.1.1, q.2), hP.preimage_fst Computable.fst, fun _ => by simp⟩

/-- A `Σ⁰ₙ` pointset is `Π⁰ₙ₊₁` by adding a dummy universal quantifier. -/
theorem IsSigma.pi_succ (hP : IsSigma n P) : IsPi (n + 1) P :=
  isPi_succ_iff.2 ⟨fun q => P (q.1.1, q.2), hP.preimage_fst Computable.fst, fun _ => by simp⟩

/-- Quantifier-free pointsets are `Σ⁰₁` by adding a dummy number variable. -/
theorem IsSigma.one_of_zero (h : IsSigma 0 P) : IsSigma 1 P :=
  (isPi_zero_iff.2 h).sigma_succ

/-! ### Level-one halting characterizations -/

private theorem exists_code_of_isSigma_one (h : IsSigma 1 P) :
    ∃ c : Code, ∀ (a : α) (x : ℕ → ℕ),
      P (a, x) ↔ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom := by
  obtain ⟨b, hb, heq⟩ := isSigma_one_iff.1 h
  obtain ⟨cb, hcb⟩ := uniformComputable_iff.1 hb
  refine ⟨Code.boolSearch cb, fun a x => ?_⟩
  have hcb' : ∀ y : ℕ, Code.eval (x : ℕ →. ℕ) cb (Nat.pair (encode a) y) =
      Part.some (encode (b ((a, y), x))) := fun y => by
    rw [← encode_nat y, ← encode_prod_val, hcb (a, y) x, encode_nat]
  exact (heq (a, x)).trans (Code.dom_eval_boolSearch_iff hcb').symm

private theorem isSigma_one_of_exists_code
    (h : ∃ c : Code, ∀ (a : α) (x : ℕ → ℕ),
      P (a, x) ↔ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom) : IsSigma 1 P := by
  obtain ⟨c, hc⟩ := h
  have hg : Primrec fun q : ℕ × ℕ × List ℕ =>
      encode (Code.evaln (fun z => q.2.2[z]?) q.2.1 c q.1).isSome :=
    Primrec.encode.comp <| Primrec.option_isSome.comp <|
      Code.primrec_evaln_list.comp <|
        (Primrec.snd.comp Primrec.snd).pair <|
          (Primrec.fst.comp Primrec.snd).pair <| (Primrec.const c).pair Primrec.fst
  obtain ⟨t, ht⟩ := Code.exists_code_answers_apply hg
  let b : (α × ℕ) × (ℕ → ℕ) → Bool := fun q =>
    (Code.evaln (fun z => ((List.range q.1.2).map q.2)[z]?) q.1.2 c (encode q.1.1)).isSome
  refine isSigma_one_iff.2 ⟨b, uniformComputable_iff.2 ⟨t, fun p x => ?_⟩, fun p => ?_⟩
  · rw [encode_prod_val, encode_nat]
    exact ht x (encode p.1) p.2
  · rw [hc p.1 p.2, Code.dom_eval_iff_exists_evaln_range_map]

/-- A pointset is `Σ⁰₁` if and only if it is the halting set of a single oracle program on
encoded discrete inputs against the real oracle. -/
theorem isSigma_one_iff_exists_code : IsSigma 1 P ↔
    ∃ c : Code, ∀ (a : α) (x : ℕ → ℕ),
      P (a, x) ↔ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom :=
  ⟨exists_code_of_isSigma_one, isSigma_one_of_exists_code⟩

/-- A pointset is `Π⁰₁` if and only if it is the non-halting set of a single oracle program on
encoded discrete inputs against the real oracle. -/
theorem isPi_one_iff_exists_code : IsPi 1 P ↔
    ∃ c : Code, ∀ (a : α) (x : ℕ → ℕ),
      P (a, x) ↔ ¬ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom := by
  rw [← isSigma_not_iff, isSigma_one_iff_exists_code]
  exact exists_congr fun c => forall₂_congr fun _ _ => not_iff_comm.trans (by tauto)

/-- Multi-real form of `isSigma_one_iff_exists_code`, joining `m` reals via
`TauCeti.TypeTwo.joinFin`. -/
theorem isSigma_one_unjoinFin_iff_exists_code {m : ℕ} {R : α × (Fin m → ℕ → ℕ) → Prop} :
    IsSigma 1 (fun q : α × (ℕ → ℕ) => R (q.1, unjoinFin m q.2)) ↔
      ∃ c : Code, ∀ (a : α) (xs : Fin m → ℕ → ℕ),
        R (a, xs) ↔ (Code.eval (joinFin xs : ℕ →. ℕ) c (encode a)).Dom := by
  rw [isSigma_one_iff_exists_code]
  cases m with
  | zero =>
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, fun a xs => ?_⟩
      have hsub : xs = Fin.elim0 := Subsingleton.elim _ _
      simpa [hsub] using hc a (fun _ => 0)
    · rintro ⟨c, hc⟩
      refine ⟨c.subst Code.zero, fun a x => ?_⟩
      have hz : Code.eval (x : ℕ →. ℕ) Code.zero = ((fun _ => 0 : ℕ → ℕ) : ℕ →. ℕ) :=
        funext fun _ => by simp [PFun.coe_val]
      rw [Code.eval_subst, hz, unjoinFin_zero]
      simpa [joinFin_zero] using hc a Fin.elim0
  | succ m =>
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, fun a xs => by simpa using hc a (joinFin xs)⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, fun a x => by
        simpa [joinFin_unjoinFin (Nat.succ_pos m)] using hc a (unjoinFin (m + 1) x)⟩

/-- Multi-real form of `isPi_one_iff_exists_code`, joining `m` reals via
`TauCeti.TypeTwo.joinFin`. -/
theorem isPi_one_unjoinFin_iff_exists_code {m : ℕ} {R : α × (Fin m → ℕ → ℕ) → Prop} :
    IsPi 1 (fun q : α × (ℕ → ℕ) => R (q.1, unjoinFin m q.2)) ↔
      ∃ c : Code, ∀ (a : α) (xs : Fin m → ℕ → ℕ),
        R (a, xs) ↔ ¬ (Code.eval (joinFin xs : ℕ →. ℕ) c (encode a)).Dom := by
  rw [← isSigma_not_iff, isSigma_one_unjoinFin_iff_exists_code (R := fun p => ¬ R p)]
  exact exists_congr fun _ => forall₂_congr fun _ _ => not_iff_comm.trans (by tauto)

/-! ### Agreement with `TauCeti.ArithmeticalHierarchy` -/

/-- Fixing the real argument to the indicator of `Z` sends `Σ⁰ₙ` pointsets to
`TauCeti.ArithmeticalHierarchy.IsSigma Z n`. -/
theorem IsSigma.section_indicator (h : IsSigma n P) (Z : Set ℕ) :
    TauCeti.ArithmeticalHierarchy.IsSigma Z n (fun a => P (a, Z.indicator 1)) :=
  ArithmeticalHierarchy.isSigma_iff_uniform.2 <| by
    simpa only [Z.oracle_eq_indicator] using
      ArithmeticalHierarchy.Uniform.IsSigma.section h (Z.indicator 1)

/-- Fixing the real argument to the indicator of `Z` sends `Π⁰ₙ` pointsets to
`TauCeti.ArithmeticalHierarchy.IsPi Z n`. -/
theorem IsPi.section_indicator (h : IsPi n P) (Z : Set ℕ) :
    TauCeti.ArithmeticalHierarchy.IsPi Z n (fun a => P (a, Z.indicator 1)) :=
  TauCeti.ArithmeticalHierarchy.isSigma_not_iff.1
    ((isSigma_not_iff.2 h).section_indicator Z)

/-- Fixing the real argument to the indicator of `Z` sends `Δ⁰ₙ` pointsets to
`TauCeti.ArithmeticalHierarchy.IsDelta Z n`. -/
theorem IsDelta.section_indicator (h : IsDelta n P) (Z : Set ℕ) :
    TauCeti.ArithmeticalHierarchy.IsDelta Z n (fun a => P (a, Z.indicator 1)) :=
  TauCeti.ArithmeticalHierarchy.isDelta_iff.2
    ⟨(isDelta_iff.1 h).1.section_indicator Z, (isDelta_iff.1 h).2.section_indicator Z⟩

/-- On predicates ignoring the real coordinate, `Σ⁰ₙ` agrees with
`TauCeti.ArithmeticalHierarchy.IsSigma ∅ n`. -/
theorem isSigma_const_real_iff {p : α → Prop} :
    IsSigma n (fun q : α × (ℕ → ℕ) => p q.1) ↔
      TauCeti.ArithmeticalHierarchy.IsSigma ∅ n p := by
  constructor
  · intro h
    exact h.section_indicator ∅
  · induction n generalizing α with
    | zero =>
      intro h
      obtain ⟨b, hb, heq⟩ := ComputablePred.computable_iff.1
        (TauCeti.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.1 h)
      exact isSigma_zero_iff.2
        ⟨fun q => b q.1, UniformComputable.of_computable hb, fun q => by
          rw [congrFun heq q.1]⟩
    | succ n ih =>
      intro h
      obtain ⟨r, hr, heq⟩ := TauCeti.ArithmeticalHierarchy.isSigma_succ_iff.1 h
      refine isSigma_succ_iff.2 ⟨fun q => r q.1, ?_, fun q => heq q.1⟩
      exact isSigma_not_iff.1 (ih (TauCeti.ArithmeticalHierarchy.isSigma_not_iff.2 hr))

/-- On predicates ignoring the real coordinate, `Π⁰ₙ` agrees with
`TauCeti.ArithmeticalHierarchy.IsPi ∅ n`. -/
theorem isPi_const_real_iff {p : α → Prop} :
    IsPi n (fun q : α × (ℕ → ℕ) => p q.1) ↔
      TauCeti.ArithmeticalHierarchy.IsPi ∅ n p :=
  isSigma_not_iff.symm.trans <|
    (isSigma_const_real_iff (p := fun a => ¬ p a)).trans
      TauCeti.ArithmeticalHierarchy.isSigma_not_iff

/-- On predicates ignoring the real coordinate, `Δ⁰ₙ` agrees with
`TauCeti.ArithmeticalHierarchy.IsDelta ∅ n`. -/
theorem isDelta_const_real_iff {p : α → Prop} :
    IsDelta n (fun q : α × (ℕ → ℕ) => p q.1) ↔
      TauCeti.ArithmeticalHierarchy.IsDelta ∅ n p :=
  (isDelta_iff (P := fun q : α × (ℕ → ℕ) => p q.1)).trans <|
    (and_congr isSigma_const_real_iff isPi_const_real_iff).trans
      TauCeti.ArithmeticalHierarchy.isDelta_iff.symm

/-- On zero-real pointsets, `Σ⁰ₙ` agrees with `TauCeti.ArithmeticalHierarchy.IsSigma ∅ n`. -/
theorem isSigma_unjoinFin_zero_iff {R : α × (Fin 0 → ℕ → ℕ) → Prop} :
    IsSigma n (fun q : α × (ℕ → ℕ) => R (q.1, unjoinFin 0 q.2)) ↔
      TauCeti.ArithmeticalHierarchy.IsSigma ∅ n (fun a => R (a, Fin.elim0)) := by
  simpa only [unjoinFin_zero] using
    (isSigma_const_real_iff (n := n) (p := fun a => R (a, Fin.elim0)))

/-- On zero-real pointsets, `Π⁰ₙ` agrees with `TauCeti.ArithmeticalHierarchy.IsPi ∅ n`. -/
theorem isPi_unjoinFin_zero_iff {R : α × (Fin 0 → ℕ → ℕ) → Prop} :
    IsPi n (fun q : α × (ℕ → ℕ) => R (q.1, unjoinFin 0 q.2)) ↔
      TauCeti.ArithmeticalHierarchy.IsPi ∅ n (fun a => R (a, Fin.elim0)) := by
  simpa only [unjoinFin_zero] using
    (isPi_const_real_iff (n := n) (p := fun a => R (a, Fin.elim0)))

end TauCeti.ArithmeticalPointset
