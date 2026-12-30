/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.TypeTwo.Basic
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.TypeTwo.Join

/-!
# Lightface and relativized analytical pointclasses

This file defines the lightface pointclasses `Σ¹₁`, `Π¹₁`, and `Δ¹₁` and their relativizations
to an oracle stream `z : ℕ → ℕ`, both for discrete predicates on any primitive-codable type `α`
and for pointsets on `α × (ℕ → ℕ)`.

A predicate is `Σ¹₁` in Kleene normal form when it is an existential quantifier over Baire space
`ℕ → ℕ` in front of the divergence of a single oracle program run against the witness stream:
`p a ↔ ∃ x : ℕ → ℕ, ¬ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom`.
For pointsets on `α × (ℕ → ℕ)` the program runs against `join y x`, and relativizing to `z`
replaces `x` by `join z x` (for discrete predicates) or `y` by `join z y` (for pointsets).
`Π¹₁` is the complementary class and `Δ¹₁` is the intersection of the two.

## Main definitions

* `TauCeti.IsSigma11`, `TauCeti.IsPi11`, `TauCeti.IsDelta11`: lightface analytical classes on
  primitive-codable types.
* `TauCeti.IsSigma11In`, `TauCeti.IsPi11In`, `TauCeti.IsDelta11In`: relativized analytical classes
  on primitive-codable types.
* `TauCeti.AnalyticalPointset.IsSigma11`, `TauCeti.AnalyticalPointset.IsPi11`,
  `TauCeti.AnalyticalPointset.IsDelta11`: lightface analytical pointsets on `α × (ℕ → ℕ)`.
* `TauCeti.AnalyticalPointset.IsSigma11In`, `TauCeti.AnalyticalPointset.IsPi11In`,
  `TauCeti.AnalyticalPointset.IsDelta11In`: relativized analytical pointsets on `α × (ℕ → ℕ)`.

## Main results

* `TauCeti.isPi11_iff`, `TauCeti.isPi11In_iff`, `TauCeti.AnalyticalPointset.isPi11_iff`,
  `TauCeti.AnalyticalPointset.isPi11In_iff`: universal-halting normal forms for `Π¹₁` and `Π¹₁(z)`.
* `TauCeti.IsSigma11In.mono_oracle`, `TauCeti.AnalyticalPointset.IsSigma11In.mono_oracle`:
  monotonicity in the oracle under Turing reducibility.
* `Computable.isSigma11In_iff`, `Computable.analyticalPointset_isSigma11In_iff` (and `Π¹₁`,
  `Δ¹₁` variants): computable oracles do not enlarge `Σ¹₁`, `Π¹₁`, or `Δ¹₁`.
* `TauCeti.AnalyticalPointset.isSigma11In_iff_exists_isSigma11`: relativized pointsets are
  sections of lightface pointsets at `join z y`.
* `TauCeti.AnalyticalPointset.isSigma11In_iff_join_right`: equivalence between
  `join (join z y) x` and `join z (join y x)` in the relativized normal form.
* `TauCeti.AnalyticalPointset.isSigma11_comp_fst_iff`,
  `TauCeti.AnalyticalPointset.isSigma11In_comp_fst_iff`,
  `TauCeti.AnalyticalPointset.IsSigma11.section_baire`,
  `TauCeti.AnalyticalPointset.IsSigma11In.section_baire`,
  `TauCeti.isSigma11In_iff_exists_pointset`: bridges between discrete predicates and pointsets.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd ed., AMS, 2009, Chapters 3E and 4A.
* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Chapter IV.
-/

public section

open Encodable TauCeti.Oracle.Single TauCeti.TypeTwo

namespace TauCeti

/-! ### Discrete lightface and relativized analytical classes -/

/-- Lightface `Σ¹₁` predicates on a primitive-codable type, in Kleene normal form over Baire
space: one oracle program whose divergence against a witness stream `x : ℕ → ℕ` defines `p`. -/
def IsSigma11 {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  ∃ c : Code, ∀ a, p a ↔ ∃ x : ℕ → ℕ, ¬ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom

/-- Lightface `Π¹₁` predicates: the complement is `Σ¹₁`. -/
def IsPi11 {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  IsSigma11 fun a => ¬ p a

/-- Lightface `Δ¹₁` predicates: both `Σ¹₁` and `Π¹₁`. -/
def IsDelta11 {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  IsSigma11 p ∧ IsPi11 p

/-- Relativized `Σ¹₁(z)` predicates on a primitive-codable type: the program runs against the
joined oracle `join z x`. -/
def IsSigma11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (p : α → Prop) : Prop :=
  ∃ c : Code, ∀ a, p a ↔ ∃ x : ℕ → ℕ, ¬ (Code.eval (join z x : ℕ →. ℕ) c (encode a)).Dom

/-- Relativized `Π¹₁(z)` predicates: the complement is `Σ¹₁(z)`. -/
def IsPi11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (p : α → Prop) : Prop :=
  IsSigma11In z fun a => ¬ p a

/-- Relativized `Δ¹₁(z)` predicates: both `Σ¹₁(z)` and `Π¹₁(z)`. -/
def IsDelta11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (p : α → Prop) : Prop :=
  IsSigma11In z p ∧ IsPi11In z p

section DiscreteAPI

variable {α : Type*} [Primcodable α] {z z₁ z₂ : ℕ → ℕ} {p q : α → Prop}

/-- Defining characterization of `TauCeti.IsSigma11`. -/
theorem isSigma11_iff : IsSigma11 p ↔
    ∃ c : Code, ∀ a, p a ↔ ∃ x : ℕ → ℕ, ¬ (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom :=
  Iff.rfl

/-- Defining characterization of `TauCeti.IsPi11` in universal-halting normal form. -/
theorem isPi11_iff : IsPi11 p ↔
    ∃ c : Code, ∀ a, p a ↔ ∀ x : ℕ → ℕ, (Code.eval (x : ℕ →. ℕ) c (encode a)).Dom := by
  change IsSigma11 (fun a => ¬ p a) ↔ _
  rw [isSigma11_iff]
  exact exists_congr fun c => forall_congr' fun a => by
    rw [← not_forall, not_iff_not]

/-- Defining characterization of `TauCeti.IsDelta11`. -/
theorem isDelta11_iff : IsDelta11 p ↔ IsSigma11 p ∧ IsPi11 p := Iff.rfl

/-- Defining characterization of `TauCeti.IsSigma11In`. -/
theorem isSigma11In_iff : IsSigma11In z p ↔
    ∃ c : Code, ∀ a, p a ↔ ∃ x : ℕ → ℕ, ¬ (Code.eval (join z x : ℕ →. ℕ) c (encode a)).Dom :=
  Iff.rfl

/-- Defining characterization of `TauCeti.IsPi11In` in universal-halting normal form. -/
theorem isPi11In_iff : IsPi11In z p ↔
    ∃ c : Code, ∀ a, p a ↔ ∀ x : ℕ → ℕ, (Code.eval (join z x : ℕ →. ℕ) c (encode a)).Dom := by
  change IsSigma11In z (fun a => ¬ p a) ↔ _
  rw [isSigma11In_iff]
  exact exists_congr fun c => forall_congr' fun a => by
    rw [← not_forall, not_iff_not]

/-- Defining characterization of `TauCeti.IsDelta11In`. -/
theorem isDelta11In_iff : IsDelta11In z p ↔ IsSigma11In z p ∧ IsPi11In z p := Iff.rfl

/-- `IsSigma11` depends only on the extension of the predicate. -/
theorem IsSigma11.of_eq (h : IsSigma11 p) (hpq : ∀ a, p a ↔ q a) : IsSigma11 q := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun a => (hpq a).symm.trans (hc a)⟩

/-- `IsPi11` depends only on the extension of the predicate. -/
theorem IsPi11.of_eq (h : IsPi11 p) (hpq : ∀ a, p a ↔ q a) : IsPi11 q :=
  IsSigma11.of_eq h fun a => (hpq a).not

/-- `IsDelta11` depends only on the extension of the predicate. -/
theorem IsDelta11.of_eq (h : IsDelta11 p) (hpq : ∀ a, p a ↔ q a) : IsDelta11 q :=
  ⟨h.1.of_eq hpq, h.2.of_eq hpq⟩

/-- `IsSigma11In` depends only on the extension of the predicate. -/
theorem IsSigma11In.of_eq (h : IsSigma11In z p) (hpq : ∀ a, p a ↔ q a) : IsSigma11In z q := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun a => (hpq a).symm.trans (hc a)⟩

/-- `IsPi11In` depends only on the extension of the predicate. -/
theorem IsPi11In.of_eq (h : IsPi11In z p) (hpq : ∀ a, p a ↔ q a) : IsPi11In z q :=
  IsSigma11In.of_eq h fun a => (hpq a).not

/-- `IsDelta11In` depends only on the extension of the predicate. -/
theorem IsDelta11In.of_eq (h : IsDelta11In z p) (hpq : ∀ a, p a ↔ q a) : IsDelta11In z q :=
  ⟨h.1.of_eq hpq, h.2.of_eq hpq⟩

/-- Complementation exchanges `Π¹₁` and `Σ¹₁`. -/
@[simp]
theorem isPi11_not_iff : IsPi11 (fun a => ¬ p a) ↔ IsSigma11 p := by
  simp [IsPi11]

/-- Complementation exchanges `Σ¹₁` and `Π¹₁`. -/
@[simp]
theorem isSigma11_not_iff : IsSigma11 (fun a => ¬ p a) ↔ IsPi11 p := Iff.rfl

/-- Complementation preserves `Δ¹₁`. -/
@[simp]
theorem isDelta11_not_iff : IsDelta11 (fun a => ¬ p a) ↔ IsDelta11 p := by
  simp [IsDelta11, and_comm]

/-- Complementation exchanges `Π¹₁(z)` and `Σ¹₁(z)`. -/
@[simp]
theorem isPi11In_not_iff : IsPi11In z (fun a => ¬ p a) ↔ IsSigma11In z p := by
  simp [IsPi11In]

/-- Complementation exchanges `Σ¹₁(z)` and `Π¹₁(z)`. -/
@[simp]
theorem isSigma11In_not_iff : IsSigma11In z (fun a => ¬ p a) ↔ IsPi11In z p := Iff.rfl

/-- Complementation preserves `Δ¹₁(z)`. -/
@[simp]
theorem isDelta11In_not_iff : IsDelta11In z (fun a => ¬ p a) ↔ IsDelta11In z p := by
  simp [IsDelta11In, and_comm]

/-- Every lightface `Σ¹₁` predicate is `Σ¹₁(z)` for every oracle `z`. -/
theorem IsSigma11.isSigma11In (h : IsSigma11 p) (z : ℕ → ℕ) : IsSigma11In z p := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  exact ⟨c.subst oddQ, fun a => (hc a).trans (exists_congr fun x => by
    rw [Code.eval_subst, hodd])⟩

/-- Every lightface `Π¹₁` predicate is `Π¹₁(z)` for every oracle `z`. -/
theorem IsPi11.isPi11In (h : IsPi11 p) (z : ℕ → ℕ) : IsPi11In z p :=
  IsSigma11.isSigma11In h z

/-- Every lightface `Δ¹₁` predicate is `Δ¹₁(z)` for every oracle `z`. -/
theorem IsDelta11.isDelta11In (h : IsDelta11 p) (z : ℕ → ℕ) : IsDelta11In z p :=
  ⟨h.1.isSigma11In z, h.2.isPi11In z⟩

/-- `Σ¹₁(z)` is monotone in the oracle under Turing reducibility. -/
theorem IsSigma11In.mono_oracle (h : IsSigma11In z₁ p)
    (hz : TuringReducible (z₁ : ℕ →. ℕ) (z₂ : ℕ →. ℕ)) : IsSigma11In z₂ p := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨Q, hQ⟩ := hz.exists_code_map_join_left
  exact ⟨c.subst Q, fun a => (hc a).trans (exists_congr fun x => by rw [Code.eval_subst, hQ x])⟩

/-- `Π¹₁(z)` is monotone in the oracle under Turing reducibility. -/
theorem IsPi11In.mono_oracle (h : IsPi11In z₁ p)
    (hz : TuringReducible (z₁ : ℕ →. ℕ) (z₂ : ℕ →. ℕ)) : IsPi11In z₂ p :=
  IsSigma11In.mono_oracle h hz

/-- `Δ¹₁(z)` is monotone in the oracle under Turing reducibility. -/
theorem IsDelta11In.mono_oracle (h : IsDelta11In z₁ p)
    (hz : TuringReducible (z₁ : ℕ →. ℕ) (z₂ : ℕ →. ℕ)) : IsDelta11In z₂ p :=
  ⟨h.1.mono_oracle hz, h.2.mono_oracle hz⟩

end DiscreteAPI

/-! ### Analytical pointsets over Baire space -/

namespace AnalyticalPointset

/-- Lightface `Σ¹₁` pointsets on `α × (ℕ → ℕ)` in Kleene normal form. -/
def IsSigma11 {α : Type*} [Primcodable α] (P : α × (ℕ → ℕ) → Prop) : Prop :=
  ∃ c : Code, ∀ a y, P (a, y) ↔
    ∃ x : ℕ → ℕ, ¬ (Code.eval (join y x : ℕ →. ℕ) c (encode a)).Dom

/-- Lightface `Π¹₁` pointsets on `α × (ℕ → ℕ)`: the complement is `Σ¹₁`. -/
def IsPi11 {α : Type*} [Primcodable α] (P : α × (ℕ → ℕ) → Prop) : Prop :=
  IsSigma11 fun q => ¬ P q

/-- Lightface `Δ¹₁` pointsets on `α × (ℕ → ℕ)`: both `Σ¹₁` and `Π¹₁`. -/
def IsDelta11 {α : Type*} [Primcodable α] (P : α × (ℕ → ℕ) → Prop) : Prop :=
  IsSigma11 P ∧ IsPi11 P

/-- Relativized `Σ¹₁(z)` pointsets on `α × (ℕ → ℕ)`. -/
def IsSigma11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (P : α × (ℕ → ℕ) → Prop) : Prop :=
  ∃ c : Code, ∀ a y, P (a, y) ↔
    ∃ x : ℕ → ℕ, ¬ (Code.eval (join (join z y) x : ℕ →. ℕ) c (encode a)).Dom

/-- Relativized `Π¹₁(z)` pointsets on `α × (ℕ → ℕ)`: the complement is `Σ¹₁(z)`. -/
def IsPi11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (P : α × (ℕ → ℕ) → Prop) : Prop :=
  IsSigma11In z fun q => ¬ P q

/-- Relativized `Δ¹₁(z)` pointsets on `α × (ℕ → ℕ)`: both `Σ¹₁(z)` and `Π¹₁(z)`. -/
def IsDelta11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (P : α × (ℕ → ℕ) → Prop) : Prop :=
  IsSigma11In z P ∧ IsPi11In z P

variable {α : Type*} [Primcodable α] {z z₁ z₂ : ℕ → ℕ} {P Q : α × (ℕ → ℕ) → Prop}

/-- Defining characterization of `TauCeti.AnalyticalPointset.IsSigma11`. -/
theorem isSigma11_iff : IsSigma11 P ↔
    ∃ c : Code, ∀ a y, P (a, y) ↔
      ∃ x : ℕ → ℕ, ¬ (Code.eval (join y x : ℕ →. ℕ) c (encode a)).Dom :=
  Iff.rfl

/-- Defining characterization of `TauCeti.AnalyticalPointset.IsPi11` in universal-halting normal
form. -/
theorem isPi11_iff : IsPi11 P ↔
    ∃ c : Code, ∀ a y, P (a, y) ↔
      ∀ x : ℕ → ℕ, (Code.eval (join y x : ℕ →. ℕ) c (encode a)).Dom := by
  change IsSigma11 (fun q => ¬ P q) ↔ _
  rw [isSigma11_iff]
  exact exists_congr fun c => forall_congr' fun a => forall_congr' fun y => by
    rw [← not_forall, not_iff_not]

/-- Defining characterization of `TauCeti.AnalyticalPointset.IsDelta11`. -/
theorem isDelta11_iff : IsDelta11 P ↔ IsSigma11 P ∧ IsPi11 P := Iff.rfl

/-- Defining characterization of `TauCeti.AnalyticalPointset.IsSigma11In`. -/
theorem isSigma11In_iff : IsSigma11In z P ↔
    ∃ c : Code, ∀ a y, P (a, y) ↔
      ∃ x : ℕ → ℕ, ¬ (Code.eval (join (join z y) x : ℕ →. ℕ) c (encode a)).Dom :=
  Iff.rfl

/-- Defining characterization of `TauCeti.AnalyticalPointset.IsPi11In` in universal-halting normal
form. -/
theorem isPi11In_iff : IsPi11In z P ↔
    ∃ c : Code, ∀ a y, P (a, y) ↔
      ∀ x : ℕ → ℕ, (Code.eval (join (join z y) x : ℕ →. ℕ) c (encode a)).Dom := by
  change IsSigma11In z (fun q => ¬ P q) ↔ _
  rw [isSigma11In_iff]
  exact exists_congr fun c => forall_congr' fun a => forall_congr' fun y => by
    rw [← not_forall, not_iff_not]

/-- Defining characterization of `TauCeti.AnalyticalPointset.IsDelta11In`. -/
theorem isDelta11In_iff : IsDelta11In z P ↔ IsSigma11In z P ∧ IsPi11In z P := Iff.rfl

/-- `IsSigma11` depends only on the extension of the pointset. -/
theorem IsSigma11.of_eq (h : IsSigma11 P) (hPQ : ∀ q, P q ↔ Q q) : IsSigma11 Q := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun a y => (hPQ (a, y)).symm.trans (hc a y)⟩

/-- `IsPi11` depends only on the extension of the pointset. -/
theorem IsPi11.of_eq (h : IsPi11 P) (hPQ : ∀ q, P q ↔ Q q) : IsPi11 Q :=
  IsSigma11.of_eq h fun q => (hPQ q).not

/-- `IsDelta11` depends only on the extension of the pointset. -/
theorem IsDelta11.of_eq (h : IsDelta11 P) (hPQ : ∀ q, P q ↔ Q q) : IsDelta11 Q :=
  ⟨h.1.of_eq hPQ, h.2.of_eq hPQ⟩

/-- `IsSigma11In` depends only on the extension of the pointset. -/
theorem IsSigma11In.of_eq (h : IsSigma11In z P) (hPQ : ∀ q, P q ↔ Q q) : IsSigma11In z Q := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun a y => (hPQ (a, y)).symm.trans (hc a y)⟩

/-- `IsPi11In` depends only on the extension of the pointset. -/
theorem IsPi11In.of_eq (h : IsPi11In z P) (hPQ : ∀ q, P q ↔ Q q) : IsPi11In z Q :=
  IsSigma11In.of_eq h fun q => (hPQ q).not

/-- `IsDelta11In` depends only on the extension of the pointset. -/
theorem IsDelta11In.of_eq (h : IsDelta11In z P) (hPQ : ∀ q, P q ↔ Q q) : IsDelta11In z Q :=
  ⟨h.1.of_eq hPQ, h.2.of_eq hPQ⟩

/-- Complementation exchanges `Π¹₁` and `Σ¹₁` for pointsets. -/
@[simp]
theorem isPi11_not_iff : IsPi11 (fun q => ¬ P q) ↔ IsSigma11 P := by
  simp [IsPi11]

/-- Complementation exchanges `Σ¹₁` and `Π¹₁` for pointsets. -/
@[simp]
theorem isSigma11_not_iff : IsSigma11 (fun q => ¬ P q) ↔ IsPi11 P := Iff.rfl

/-- Complementation preserves `Δ¹₁` for pointsets. -/
@[simp]
theorem isDelta11_not_iff : IsDelta11 (fun q => ¬ P q) ↔ IsDelta11 P := by
  simp [IsDelta11, and_comm]

/-- Complementation exchanges `Π¹₁(z)` and `Σ¹₁(z)` for pointsets. -/
@[simp]
theorem isPi11In_not_iff : IsPi11In z (fun q => ¬ P q) ↔ IsSigma11In z P := by
  simp [IsPi11In]

/-- Complementation exchanges `Σ¹₁(z)` and `Π¹₁(z)` for pointsets. -/
@[simp]
theorem isSigma11In_not_iff : IsSigma11In z (fun q => ¬ P q) ↔ IsPi11In z P := Iff.rfl

/-- Complementation preserves `Δ¹₁(z)` for pointsets. -/
@[simp]
theorem isDelta11In_not_iff : IsDelta11In z (fun q => ¬ P q) ↔ IsDelta11In z P := by
  simp [IsDelta11In, and_comm]

/-- A pointset is `Σ¹₁(z)` exactly when it is the section of a lightface `Σ¹₁` pointset along
`y ↦ join z y`. -/
theorem isSigma11In_iff_exists_isSigma11 :
    IsSigma11In z P ↔
      ∃ Q : α × (ℕ → ℕ) → Prop, IsSigma11 Q ∧ ∀ a y, P (a, y) ↔ Q (a, join z y) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun q => ∃ x : ℕ → ℕ, ¬ (Code.eval (join q.2 x : ℕ →. ℕ) c (encode q.1)).Dom,
      ⟨c, fun _ _ => Iff.rfl⟩, hc⟩
  · rintro ⟨Q, ⟨c, hc⟩, hPQ⟩
    exact ⟨c, fun a y => (hPQ a y).trans (hc a (join z y))⟩

/-- A pointset is `Π¹₁(z)` exactly when it is the section of a lightface `Π¹₁` pointset along
`y ↦ join z y`. -/
theorem isPi11In_iff_exists_isPi11 :
    IsPi11In z P ↔ ∃ Q : α × (ℕ → ℕ) → Prop, IsPi11 Q ∧ ∀ a y, P (a, y) ↔ Q (a, join z y) := by
  rw [← isSigma11In_not_iff, isSigma11In_iff_exists_isSigma11]
  constructor
  · rintro ⟨Q, hQ, hPQ⟩
    exact ⟨fun q => ¬ Q q, by simpa using hQ, fun a y => by simpa using (hPQ a y).not⟩
  · rintro ⟨Q, hQ, hPQ⟩
    exact ⟨fun q => ¬ Q q, hQ, fun a y => (hPQ a y).not⟩

/-- A pointset is `Σ¹₁(z)` equivalently when the oracle is grouped as `join z (join y x)`. -/
theorem isSigma11In_iff_join_right :
    IsSigma11In z P ↔
      ∃ c : Code, ∀ a y, P (a, y) ↔
        ∃ x : ℕ → ℕ, ¬ (Code.eval (join z (join y x) : ℕ →. ℕ) c (encode a)).Dom := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨L, hL⟩ := exists_code_eval_join_assoc_left
    exact ⟨c.subst L, fun a y => (hc a y).trans (exists_congr fun x => by
      rw [Code.eval_subst, hL z y x])⟩
  · rintro ⟨c, hc⟩
    obtain ⟨R, hR⟩ := exists_code_eval_join_assoc_right
    exact ⟨c.subst R, fun a y => (hc a y).trans (exists_congr fun x => by
      rw [Code.eval_subst, hR z y x])⟩

/-- Every lightface `Σ¹₁` pointset is `Σ¹₁(z)` for every oracle `z`. -/
theorem IsSigma11.isSigma11In (h : IsSigma11 P) (z : ℕ → ℕ) : IsSigma11In z P := by
  rw [isSigma11In_iff_join_right]
  obtain ⟨c, hc⟩ := h
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  exact ⟨c.subst oddQ, fun a y => (hc a y).trans (exists_congr fun x => by
    rw [Code.eval_subst, hodd])⟩

/-- Every lightface `Π¹₁` pointset is `Π¹₁(z)` for every oracle `z`. -/
theorem IsPi11.isPi11In (h : IsPi11 P) (z : ℕ → ℕ) : IsPi11In z P :=
  IsSigma11.isSigma11In h z

/-- Every lightface `Δ¹₁` pointset is `Δ¹₁(z)` for every oracle `z`. -/
theorem IsDelta11.isDelta11In (h : IsDelta11 P) (z : ℕ → ℕ) : IsDelta11In z P :=
  ⟨h.1.isSigma11In z, h.2.isPi11In z⟩

/-- `Σ¹₁(z)` for pointsets is monotone in the oracle under Turing reducibility. -/
theorem IsSigma11In.mono_oracle (h : IsSigma11In z₁ P)
    (hz : TuringReducible (z₁ : ℕ →. ℕ) (z₂ : ℕ →. ℕ)) : IsSigma11In z₂ P := by
  rw [isSigma11In_iff_join_right] at h ⊢
  obtain ⟨c, hc⟩ := h
  obtain ⟨Q, hQ⟩ := hz.exists_code_map_join_left
  exact ⟨c.subst Q, fun a y => (hc a y).trans (exists_congr fun x => by
    rw [Code.eval_subst, hQ (join y x)])⟩

/-- `Π¹₁(z)` for pointsets is monotone in the oracle under Turing reducibility. -/
theorem IsPi11In.mono_oracle (h : IsPi11In z₁ P)
    (hz : TuringReducible (z₁ : ℕ →. ℕ) (z₂ : ℕ →. ℕ)) : IsPi11In z₂ P :=
  IsSigma11In.mono_oracle h hz

/-- `Δ¹₁(z)` for pointsets is monotone in the oracle under Turing reducibility. -/
theorem IsDelta11In.mono_oracle (h : IsDelta11In z₁ P)
    (hz : TuringReducible (z₁ : ℕ →. ℕ) (z₂ : ℕ →. ℕ)) : IsDelta11In z₂ P :=
  ⟨h.1.mono_oracle hz, h.2.mono_oracle hz⟩

/-! ### Bridges between discrete predicates and pointsets -/

/-- A pointset ignoring its Baire-space coordinate is `Σ¹₁` exactly when its discrete base is. -/
@[simp]
theorem isSigma11_comp_fst_iff {p : α → Prop} :
    IsSigma11 (fun q : α × (ℕ → ℕ) => p q.1) ↔ TauCeti.IsSigma11 p := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨Q, hQ⟩ := (Computable.const 0).exists_code_join_left
    exact ⟨c.subst Q, fun a => (hc a (fun _ => 0)).trans (exists_congr fun x => by
      rw [Code.eval_subst, hQ x])⟩
  · rintro ⟨c, hc⟩
    obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
    exact ⟨c.subst oddQ, fun a y => (hc a).trans (exists_congr fun x => by
      rw [Code.eval_subst, hodd])⟩

/-- A pointset ignoring its Baire-space coordinate is `Π¹₁` exactly when its discrete base is. -/
@[simp]
theorem isPi11_comp_fst_iff {p : α → Prop} :
    IsPi11 (fun q : α × (ℕ → ℕ) => p q.1) ↔ TauCeti.IsPi11 p :=
  isSigma11_comp_fst_iff (p := fun a => ¬ p a)

/-- A pointset ignoring its Baire-space coordinate is `Δ¹₁` exactly when its discrete base is. -/
@[simp]
theorem isDelta11_comp_fst_iff {p : α → Prop} :
    IsDelta11 (fun q : α × (ℕ → ℕ) => p q.1) ↔ TauCeti.IsDelta11 p :=
  and_congr isSigma11_comp_fst_iff isPi11_comp_fst_iff

/-- A pointset ignoring its Baire-space coordinate is `Σ¹₁(z)` exactly when its discrete base is. -/
@[simp]
theorem isSigma11In_comp_fst_iff {p : α → Prop} :
    IsSigma11In z (fun q : α × (ℕ → ℕ) => p q.1) ↔ TauCeti.IsSigma11In z p := by
  obtain ⟨evenQ, heven⟩ := exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  obtain ⟨J, -, hJ⟩ := exists_parityJoin_join
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨cz, hcz⟩ := Code.exists_code_of_computable (Computable.const 0)
    have hcz' : ∀ x, Code.eval (join z x : ℕ →. ℕ) cz = ((fun _ => 0 : ℕ → ℕ) : ℕ →. ℕ) :=
      fun x => funext fun k => (hcz _ k).trans (PFun.coe_val (fun _ => 0) k).symm
    refine ⟨c.subst (J (J evenQ cz) oddQ),
      fun a => (hc a (fun _ => 0)).trans (exists_congr fun x => ?_)⟩
    rw [Code.eval_subst, hJ (hJ (heven z x) (hcz' x)) (hodd z x)]
  · rintro ⟨c, hc⟩
    rw [isSigma11In_iff_join_right]
    refine ⟨c.subst (J evenQ (oddQ.subst oddQ)), fun a y => (hc a).trans (exists_congr fun x => ?_)⟩
    have h2 : Code.eval (join z (join y x) : ℕ →. ℕ) (oddQ.subst oddQ) = (x : ℕ →. ℕ) := by
      rw [Code.eval_subst, hodd, hodd]
    rw [Code.eval_subst, hJ (heven z (join y x)) h2]

/-- A pointset ignoring its Baire-space coordinate is `Π¹₁(z)` exactly when its discrete base is. -/
@[simp]
theorem isPi11In_comp_fst_iff {p : α → Prop} :
    IsPi11In z (fun q : α × (ℕ → ℕ) => p q.1) ↔ TauCeti.IsPi11In z p :=
  isSigma11In_comp_fst_iff (p := fun a => ¬ p a)

/-- A pointset ignoring its Baire-space coordinate is `Δ¹₁(z)` exactly when its discrete base is. -/
@[simp]
theorem isDelta11In_comp_fst_iff {p : α → Prop} :
    IsDelta11In z (fun q : α × (ℕ → ℕ) => p q.1) ↔ TauCeti.IsDelta11In z p :=
  and_congr isSigma11In_comp_fst_iff isPi11In_comp_fst_iff

/-- Fixing the Baire-space coordinate of a `Σ¹₁` pointset to `z` yields a `Σ¹₁(z)` predicate. -/
theorem IsSigma11.section_baire (hP : IsSigma11 P) (z : ℕ → ℕ) :
    TauCeti.IsSigma11In z fun a => P (a, z) := by
  obtain ⟨c, hc⟩ := hP
  exact ⟨c, fun a => hc a z⟩

/-- Fixing the Baire-space coordinate of a `Π¹₁` pointset to `z` yields a `Π¹₁(z)` predicate. -/
theorem IsPi11.section_baire (hP : IsPi11 P) (z : ℕ → ℕ) :
    TauCeti.IsPi11In z fun a => P (a, z) :=
  IsSigma11.section_baire hP z

/-- Fixing the Baire-space coordinate of a `Δ¹₁` pointset to `z` yields a `Δ¹₁(z)` predicate. -/
theorem IsDelta11.section_baire (hP : IsDelta11 P) (z : ℕ → ℕ) :
    TauCeti.IsDelta11In z fun a => P (a, z) :=
  ⟨hP.1.section_baire z, hP.2.section_baire z⟩

/-- Fixing the Baire-space coordinate of a `Σ¹₁(z)` pointset to `y` yields a `Σ¹₁(join z y)`
predicate. -/
theorem IsSigma11In.section_baire (hP : IsSigma11In z P) (y : ℕ → ℕ) :
    TauCeti.IsSigma11In (join z y) fun a => P (a, y) := by
  obtain ⟨c, hc⟩ := hP
  exact ⟨c, fun a => hc a y⟩

/-- Fixing the Baire-space coordinate of a `Π¹₁(z)` pointset to `y` yields a `Π¹₁(join z y)`
predicate. -/
theorem IsPi11In.section_baire (hP : IsPi11In z P) (y : ℕ → ℕ) :
    TauCeti.IsPi11In (join z y) fun a => P (a, y) :=
  IsSigma11In.section_baire hP y

/-- Fixing the Baire-space coordinate of a `Δ¹₁(z)` pointset to `y` yields a `Δ¹₁(join z y)`
predicate. -/
theorem IsDelta11In.section_baire (hP : IsDelta11In z P) (y : ℕ → ℕ) :
    TauCeti.IsDelta11In (join z y) fun a => P (a, y) :=
  ⟨hP.1.section_baire y, hP.2.section_baire y⟩

end AnalyticalPointset

/-- A discrete predicate is `Σ¹₁(z)` exactly when it is the `z`-section of a lightface `Σ¹₁`
pointset. -/
theorem isSigma11In_iff_exists_pointset {α : Type*} [Primcodable α] {z : ℕ → ℕ} {p : α → Prop} :
    IsSigma11In z p ↔
      ∃ P : α × (ℕ → ℕ) → Prop, AnalyticalPointset.IsSigma11 P ∧ ∀ a, p a ↔ P (a, z) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun q => ∃ x : ℕ → ℕ, ¬ (Code.eval (join q.2 x : ℕ →. ℕ) c (encode q.1)).Dom,
      ⟨c, fun _ _ => Iff.rfl⟩, hc⟩
  · rintro ⟨P, hP, hp⟩
    exact (hP.section_baire z).of_eq fun a => (hp a).symm

/-- A discrete predicate is `Π¹₁(z)` exactly when it is the `z`-section of a lightface `Π¹₁`
pointset. -/
theorem isPi11In_iff_exists_pointset {α : Type*} [Primcodable α] {z : ℕ → ℕ} {p : α → Prop} :
    IsPi11In z p ↔
      ∃ P : α × (ℕ → ℕ) → Prop, AnalyticalPointset.IsPi11 P ∧ ∀ a, p a ↔ P (a, z) := by
  rw [← isSigma11In_not_iff, isSigma11In_iff_exists_pointset]
  constructor
  · rintro ⟨P, hP, hp⟩
    exact ⟨fun q => ¬ P q, by simpa using hP, fun a => by simpa using (hp a).not⟩
  · rintro ⟨P, hP, hp⟩
    exact ⟨fun q => ¬ P q, hP, fun a => (hp a).not⟩

end TauCeti

/-! ### Collapse for computable oracles -/

namespace Computable

open TauCeti

variable {α : Type*} [Primcodable α] {z : ℕ → ℕ} {p : α → Prop} {P : α × (ℕ → ℕ) → Prop}

/-- Relativizing `Σ¹₁` to a computable stream yields the lightface class `Σ¹₁`. -/
theorem isSigma11In_iff (hz : Computable z) : IsSigma11In z p ↔ IsSigma11 p := by
  refine ⟨?_, fun h => h.isSigma11In z⟩
  rintro ⟨c, hc⟩
  obtain ⟨Q, hQ⟩ := hz.exists_code_join_left
  exact ⟨c.subst Q, fun a => (hc a).trans (exists_congr fun x => by rw [Code.eval_subst, hQ x])⟩

/-- Relativizing `Π¹₁` to a computable stream yields the lightface class `Π¹₁`. -/
theorem isPi11In_iff (hz : Computable z) : IsPi11In z p ↔ IsPi11 p :=
  hz.isSigma11In_iff

/-- Relativizing `Δ¹₁` to a computable stream yields the lightface class `Δ¹₁`. -/
theorem isDelta11In_iff (hz : Computable z) : IsDelta11In z p ↔ IsDelta11 p :=
  and_congr hz.isSigma11In_iff hz.isPi11In_iff

/-- Relativizing `Σ¹₁` pointsets to a computable stream yields the lightface class `Σ¹₁`. -/
theorem analyticalPointset_isSigma11In_iff (hz : Computable z) :
    AnalyticalPointset.IsSigma11In z P ↔ AnalyticalPointset.IsSigma11 P := by
  refine ⟨fun h => ?_, fun h => h.isSigma11In z⟩
  rw [AnalyticalPointset.isSigma11In_iff_join_right] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨Q, hQ⟩ := hz.exists_code_join_left
  exact ⟨c.subst Q, fun a y => (hc a y).trans (exists_congr fun x => by
    rw [Code.eval_subst, hQ (join y x)])⟩

/-- Relativizing `Π¹₁` pointsets to a computable stream yields the lightface class `Π¹₁`. -/
theorem analyticalPointset_isPi11In_iff (hz : Computable z) :
    AnalyticalPointset.IsPi11In z P ↔ AnalyticalPointset.IsPi11 P :=
  hz.analyticalPointset_isSigma11In_iff

/-- Relativizing `Δ¹₁` pointsets to a computable stream yields the lightface class `Δ¹₁`. -/
theorem analyticalPointset_isDelta11In_iff (hz : Computable z) :
    AnalyticalPointset.IsDelta11In z P ↔ AnalyticalPointset.IsDelta11 P :=
  and_congr hz.analyticalPointset_isSigma11In_iff hz.analyticalPointset_isPi11In_iff

end Computable
