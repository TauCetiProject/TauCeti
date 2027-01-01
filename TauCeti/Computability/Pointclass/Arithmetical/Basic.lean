/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.TypeTwo.Join.Fin
public import TauCeti.Computability.TypeTwo.Uniform

/-!
# Lightface arithmetical pointsets over Baire space

This file defines the lightface arithmetical pointclasses `IsSigma n`, `IsPi n`, and `IsDelta n`
on product spaces `α × (ℕ → ℕ)` where `α` is any `Primcodable` type (coding finite tuples of
natural numbers via `Nat.pair`) and `ℕ → ℕ` is Baire space (coding finite tuples of reals via
`TauCeti.TypeTwo.joinFin`).

They are abbreviations for the indexed-oracle hierarchy `TauCeti.ArithmeticalHierarchy.Uniform` at
the Baire-space oracle family `fun x : ℕ → ℕ => (x : ℕ →. ℕ)`, so all general basic,
complementation, closure, quantifier-contraction, monotonicity, and bounded-quantifier results from
`TauCeti.Computability.Hierarchy.Uniform` apply directly. This development adapts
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
  `TauCeti.ArithmeticalPointset.isSigma_comp_fst_iff`,
  `TauCeti.ArithmeticalPointset.isPi_comp_fst_iff`,
  `TauCeti.ArithmeticalPointset.isDelta_comp_fst_iff`: agreement with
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
abbrev IsSigma (n : ℕ) {α : Type*} [Primcodable α] (P : α × (ℕ → ℕ) → Prop) : Prop :=
  ArithmeticalHierarchy.Uniform.IsSigma (fun x : ℕ → ℕ => (x : ℕ →. ℕ)) n P

/-- Lightface `Π⁰ₙ` pointsets: the complement is `Σ⁰ₙ`. -/
abbrev IsPi (n : ℕ) {α : Type*} [Primcodable α] (P : α × (ℕ → ℕ) → Prop) : Prop :=
  ArithmeticalHierarchy.Uniform.IsPi (fun x : ℕ → ℕ => (x : ℕ →. ℕ)) n P

/-- Lightface `Δ⁰ₙ` pointsets: both `Σ⁰ₙ` and `Π⁰ₙ`. -/
abbrev IsDelta (n : ℕ) {α : Type*} [Primcodable α] (P : α × (ℕ → ℕ) → Prop) : Prop :=
  ArithmeticalHierarchy.Uniform.IsDelta (fun x : ℕ → ℕ => (x : ℕ →. ℕ)) n P

variable {n : ℕ} {α β : Type*} [Primcodable α] [Primcodable β]
  {P : α × (ℕ → ℕ) → Prop}

/-! ### Closure under uniformly computable substitution -/

/-- `Σ⁰ₙ` is closed under uniformly computable substitution in both coordinates. -/
theorem IsSigma.preimage (h : IsSigma n P) {f : β × (ℕ → ℕ) → α} {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : TypeTwo.UniformComputable f)
    (hF : TypeTwo.UniformComputable (fun p : (β × ℕ) × (ℕ → ℕ) => F (p.1.1, p.2) p.1.2)) :
    IsSigma n (fun p => P (f p, F p)) :=
  let ⟨cF, hcF⟩ := hF.exists_code_curry
  ArithmeticalHierarchy.Uniform.IsSigma.preimage h hf ⟨cF, fun b x _ _ hy => by rwa [hcF b x]⟩

/-- `Π⁰ₙ` is closed under uniformly computable substitution in both coordinates. -/
theorem IsPi.preimage (h : IsPi n P) {f : β × (ℕ → ℕ) → α} {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : TypeTwo.UniformComputable f)
    (hF : TypeTwo.UniformComputable (fun p : (β × ℕ) × (ℕ → ℕ) => F (p.1.1, p.2) p.1.2)) :
    IsPi n (fun p => P (f p, F p)) :=
  ArithmeticalHierarchy.Uniform.isSigma_not_iff.1
    (IsSigma.preimage (ArithmeticalHierarchy.Uniform.isSigma_not_iff.2 h) hf hF)

/-- `Δ⁰ₙ` is closed under uniformly computable substitution in both coordinates. -/
theorem IsDelta.preimage (h : IsDelta n P) {f : β × (ℕ → ℕ) → α} {F : β × (ℕ → ℕ) → ℕ → ℕ}
    (hf : TypeTwo.UniformComputable f)
    (hF : TypeTwo.UniformComputable (fun p : (β × ℕ) × (ℕ → ℕ) => F (p.1.1, p.2) p.1.2)) :
    IsDelta n (fun p => P (f p, F p)) :=
  ArithmeticalHierarchy.Uniform.isDelta_iff.2
    ⟨IsSigma.preimage (ArithmeticalHierarchy.Uniform.isDelta_iff.1 h).1 hf hF,
      IsPi.preimage (ArithmeticalHierarchy.Uniform.isDelta_iff.1 h).2 hf hF⟩

/-- `Σ⁰ₙ` is closed under substitution by a computable discrete map and a Type-2 computable map. -/
theorem IsSigma.preimage_computable_type2 (h : IsSigma n P) {f : β → α}
    {F : (ℕ → ℕ) → ℕ → ℕ} (hf : Computable f) (hF : Type2Computable F) :
    IsSigma n (fun p => P (f p.1, F p.2)) := by
  have hFu : TypeTwo.UniformComputable (fun p : (β × ℕ) × (ℕ → ℕ) => F p.2 p.1.2) :=
    (uniformComputable_iff_type2Computable.2 hF).comp_fst Computable.snd.uniformComputable
  exact h.preimage hf.uniformComputable hFu

/-- `Π⁰ₙ` is closed under substitution by a computable discrete map and a Type-2 computable map. -/
theorem IsPi.preimage_computable_type2 (h : IsPi n P) {f : β → α}
    {F : (ℕ → ℕ) → ℕ → ℕ} (hf : Computable f) (hF : Type2Computable F) :
    IsPi n (fun p => P (f p.1, F p.2)) :=
  ArithmeticalHierarchy.Uniform.isSigma_not_iff.1
    (IsSigma.preimage_computable_type2 (ArithmeticalHierarchy.Uniform.isSigma_not_iff.2 h) hf hF)

/-- `Δ⁰ₙ` is closed under substitution by a computable discrete map and a Type-2 computable map. -/
theorem IsDelta.preimage_computable_type2 (h : IsDelta n P) {f : β → α}
    {F : (ℕ → ℕ) → ℕ → ℕ} (hf : Computable f) (hF : Type2Computable F) :
    IsDelta n (fun p => P (f p.1, F p.2)) :=
  ArithmeticalHierarchy.Uniform.isDelta_iff.2
    ⟨IsSigma.preimage_computable_type2 (ArithmeticalHierarchy.Uniform.isDelta_iff.1 h).1 hf hF,
      IsPi.preimage_computable_type2 (ArithmeticalHierarchy.Uniform.isDelta_iff.1 h).2 hf hF⟩

/-- `Σ⁰ₙ` is closed under Type-2 computable changes of the real coordinate. -/
theorem IsSigma.preimage_snd (h : IsSigma n P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2Computable F) : IsSigma n (fun p => P (p.1, F p.2)) :=
  h.preimage_computable_type2 Computable.id hF

/-- `Π⁰ₙ` is closed under Type-2 computable changes of the real coordinate. -/
theorem IsPi.preimage_snd (h : IsPi n P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2Computable F) : IsPi n (fun p => P (p.1, F p.2)) :=
  ArithmeticalHierarchy.Uniform.isSigma_not_iff.1
    (IsSigma.preimage_snd (ArithmeticalHierarchy.Uniform.isSigma_not_iff.2 h) hF)

/-- `Δ⁰ₙ` is closed under Type-2 computable changes of the real coordinate. -/
theorem IsDelta.preimage_snd (h : IsDelta n P) {F : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2Computable F) : IsDelta n (fun p => P (p.1, F p.2)) :=
  ArithmeticalHierarchy.Uniform.isDelta_iff.2
    ⟨IsSigma.preimage_snd (ArithmeticalHierarchy.Uniform.isDelta_iff.1 h).1 hF,
      IsPi.preimage_snd (ArithmeticalHierarchy.Uniform.isDelta_iff.1 h).2 hF⟩

/-! ### Level-one halting characterizations -/

/-- A pointset is `Σ⁰₁` if and only if it is the halting set of a single oracle program on
encoded discrete inputs against the real oracle. -/
theorem isSigma_one_iff_exists_code : IsSigma 1 P ↔
    ∃ c : Code, ∀ (a : α) (x : ℕ → ℕ),
      P (a, x) ↔ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom :=
  ArithmeticalHierarchy.Uniform.isSigma_one_iff_exists_code (O := id)

/-- A pointset is `Π⁰₁` if and only if it is the non-halting set of a single oracle program on
encoded discrete inputs against the real oracle. -/
theorem isPi_one_iff_exists_code : IsPi 1 P ↔
    ∃ c : Code, ∀ (a : α) (x : ℕ → ℕ),
      P (a, x) ↔ ¬ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom :=
  ArithmeticalHierarchy.Uniform.isPi_one_iff_exists_code (O := id)

/-- Multi-real form of `isSigma_one_iff_exists_code`, joining `m` reals via
`TauCeti.TypeTwo.joinFin`. -/
theorem isSigma_one_unjoinFin_iff_exists_code {m : ℕ} {R : α × (Fin m → ℕ → ℕ) → Prop} :
    IsSigma 1 (fun q : α × (ℕ → ℕ) => R (q.1, unjoinFin m q.2)) ↔
      ∃ c : Code, ∀ (a : α) (xs : Fin m → ℕ → ℕ),
        R (a, xs) ↔ (Code.eval (joinFin xs : ℕ →. ℕ) c (encode a)).Dom := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := isSigma_one_iff_exists_code.1 h
    exact ⟨c, fun a xs => by simpa only [unjoinFin_joinFin] using hc a (joinFin xs)⟩
  · rintro ⟨c, hc⟩
    have hH : IsSigma 1 (fun q : α × (ℕ → ℕ) => (Code.eval (q.2 : ℕ →. ℕ) c (encode q.1)).Dom) :=
      isSigma_one_iff_exists_code.2 ⟨c, fun _ _ => Iff.rfl⟩
    have hF : Type2Computable (fun x => joinFin (unjoinFin m x)) :=
      type2Computable_joinFin (fun i => type2Computable_unjoinFin_apply m i)
    exact (hH.preimage_snd hF).of_eq fun q => (hc q.1 (unjoinFin m q.2)).symm

/-- Multi-real form of `isPi_one_iff_exists_code`, joining `m` reals via
`TauCeti.TypeTwo.joinFin`. -/
theorem isPi_one_unjoinFin_iff_exists_code {m : ℕ} {R : α × (Fin m → ℕ → ℕ) → Prop} :
    IsPi 1 (fun q : α × (ℕ → ℕ) => R (q.1, unjoinFin m q.2)) ↔
      ∃ c : Code, ∀ (a : α) (xs : Fin m → ℕ → ℕ),
        R (a, xs) ↔ ¬ (Code.eval (joinFin xs : ℕ →. ℕ) c (encode a)).Dom :=
  ArithmeticalHierarchy.Uniform.isSigma_not_iff.symm.trans <|
    (isSigma_one_unjoinFin_iff_exists_code (R := fun p => ¬ R p)).trans <|
      exists_congr fun _ => forall₂_congr fun _ _ => not_iff_comm.trans (by tauto)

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
    (IsSigma.section_indicator (ArithmeticalHierarchy.Uniform.isSigma_not_iff.2 h) Z)

/-- Fixing the real argument to the indicator of `Z` sends `Δ⁰ₙ` pointsets to
`TauCeti.ArithmeticalHierarchy.IsDelta Z n`. -/
theorem IsDelta.section_indicator (h : IsDelta n P) (Z : Set ℕ) :
    TauCeti.ArithmeticalHierarchy.IsDelta Z n (fun a => P (a, Z.indicator 1)) :=
  TauCeti.ArithmeticalHierarchy.isDelta_iff.2
    ⟨IsSigma.section_indicator (ArithmeticalHierarchy.Uniform.isDelta_iff.1 h).1 Z,
      IsPi.section_indicator (ArithmeticalHierarchy.Uniform.isDelta_iff.1 h).2 Z⟩

/-- On predicates ignoring the real coordinate, `Σ⁰ₙ` agrees with
`TauCeti.ArithmeticalHierarchy.IsSigma ∅ n`. -/
@[simp]
theorem isSigma_comp_fst_iff {p : α → Prop} :
    IsSigma n (fun q : α × (ℕ → ℕ) => p q.1) ↔
      TauCeti.ArithmeticalHierarchy.IsSigma ∅ n p :=
  ⟨fun h => h.section_indicator ∅, fun h =>
    ArithmeticalHierarchy.Uniform.IsSigma.preimage
      (O := fun x : ℕ → ℕ => (x : ℕ →. ℕ))
      (ArithmeticalHierarchy.isSigma_iff_uniform.1 h)
      (f := Prod.fst) (F := fun _ => ())
      UniformComputable.fst
      ⟨Code.zero, fun _ _ _ _ hy => by simpa [Code.eval_curry] using hy⟩⟩

/-- On predicates ignoring the real coordinate, `Π⁰ₙ` agrees with
`TauCeti.ArithmeticalHierarchy.IsPi ∅ n`. -/
@[simp]
theorem isPi_comp_fst_iff {p : α → Prop} :
    IsPi n (fun q : α × (ℕ → ℕ) => p q.1) ↔
      TauCeti.ArithmeticalHierarchy.IsPi ∅ n p :=
  ArithmeticalHierarchy.Uniform.isSigma_not_iff.symm.trans <|
    (isSigma_comp_fst_iff (p := fun a => ¬ p a)).trans
      TauCeti.ArithmeticalHierarchy.isSigma_not_iff

/-- On predicates ignoring the real coordinate, `Δ⁰ₙ` agrees with
`TauCeti.ArithmeticalHierarchy.IsDelta ∅ n`. -/
@[simp]
theorem isDelta_comp_fst_iff {p : α → Prop} :
    IsDelta n (fun q : α × (ℕ → ℕ) => p q.1) ↔
      TauCeti.ArithmeticalHierarchy.IsDelta ∅ n p :=
  (ArithmeticalHierarchy.Uniform.isDelta_iff (P := fun q : α × (ℕ → ℕ) => p q.1)).trans <|
    (and_congr isSigma_comp_fst_iff isPi_comp_fst_iff).trans
      TauCeti.ArithmeticalHierarchy.isDelta_iff.symm

end TauCeti.ArithmeticalPointset
