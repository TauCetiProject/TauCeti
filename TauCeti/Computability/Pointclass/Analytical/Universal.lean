/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Pointclass.Analytical.Basic
import TauCeti.Computability.Pointclass.Analytical.Closure
import TauCeti.Computability.Pointclass.Analytical.Discrete
import TauCeti.Computability.SingleOracle.Universal

/-!
# Universal `Σ¹₁` sets and the `Σ¹₁`–`Π¹₁` separation

This file constructs universal `Σ¹₁` sets for both discrete predicates and pointsets over Baire
space using the universal oracle program `TauCeti.Oracle.Single.Code.universal`, and derives the
diagonal separation showing that `Σ¹₁` is strictly different from `Π¹₁`.

## Main definitions

* `TauCeti.universalSigma11`: universal lightface `Σ¹₁` subset of `ℕ × α`.
* `TauCeti.AnalyticalPointset.universalSigma11`: universal lightface `Σ¹₁` pointset on
  `(ℕ × α) × (ℕ → ℕ)`.
* `TauCeti.AnalyticalPointset.universalSigma11In`: universal relativized `Σ¹₁(z)` pointset.
* `TauCeti.AnalyticalPointset.universalSigma11Baire`: universal lightface `Σ¹₁` subset of
  `ℕ × (ℕ → ℕ)`.
* `TauCeti.universalSigma11In`: universal relativized `Σ¹₁(z)` subset of `ℕ × α`.

## Main results

* `TauCeti.universalSigma11_iff`, `TauCeti.isSigma11_universalSigma11`,
  `TauCeti.isSigma11_iff_exists_section_universalSigma11`: characterization and universality for
  discrete `Σ¹₁` predicates.
* `TauCeti.isPi11_diag_not_universalSigma11`,
  `TauCeti.not_isSigma11_diag_not_universalSigma11`: diagonal separation of `Π¹₁` from `Σ¹₁`.
* `TauCeti.isPi11In_diag_not_universalSigma11In`,
  `TauCeti.not_isSigma11In_diag_not_universalSigma11In`: relativized diagonal separation of
  `Π¹₁(z)` from `Σ¹₁(z)`.
* `TauCeti.AnalyticalPointset.universalSigma11_iff`,
  `TauCeti.AnalyticalPointset.isSigma11_universalSigma11`,
  `TauCeti.AnalyticalPointset.isSigma11_iff_exists_section_universalSigma11` (and relativized
  and Baire-space forms): characterization and universality for `Σ¹₁` pointsets.
* `Set.isSigma11_unit_iff_exists_section_universalSigma11Baire`: universality for `Σ¹₁` subsets of
  Baire space.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd ed., AMS, 2009, Chapter 4A.
* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Chapter IV.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single TauCeti.TypeTwo

namespace TauCeti

/-- The universal lightface `Σ¹₁` subset of `ℕ × α`: its `e`-th section is the `Σ¹₁` predicate
defined by program `ofNat Code e`. -/
def universalSigma11 {α : Type*} [Primcodable α] (p : ℕ × α) : Prop :=
  ∃ x : ℕ → ℕ, ¬ (Code.eval (x : ℕ →. ℕ) (ofNat Code p.1) (encode p.2)).Dom

/-- Membership characterization of `TauCeti.universalSigma11`. -/
theorem universalSigma11_iff {α : Type*} [Primcodable α] {e : ℕ} {a : α} :
    universalSigma11 (e, a) ↔
      ∃ x : ℕ → ℕ, ¬ (Code.eval (x : ℕ →. ℕ) (ofNat Code e) (encode a)).Dom :=
  Iff.rfl

/-- The universal `Σ¹₁` subset of `ℕ × α` is itself `Σ¹₁`. -/
theorem isSigma11_universalSigma11 {α : Type*} [Primcodable α] :
    IsSigma11 (universalSigma11 (α := α)) :=
  isSigma11_iff.2 ⟨Code.universal, fun p => exists_congr fun x => by
    rw [Encodable.encode_prod_val, encode_nat, Code.eval_universal]⟩

/-- A predicate on `α` is `Σ¹₁` exactly when it is a section of `universalSigma11`. -/
theorem isSigma11_iff_exists_section_universalSigma11 {α : Type*} [Primcodable α] (p : α → Prop) :
    IsSigma11 p ↔ ∃ e : ℕ, ∀ a, p a ↔ universalSigma11 (e, a) := by
  rw [isSigma11_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨encode c, fun a => by simpa [universalSigma11] using hc a⟩,
    fun ⟨e, he⟩ => ⟨ofNat Code e, he⟩⟩

/-- Shared Cantor diagonalization step for any universal `ℕ × ℕ` predicate of a class `C`. -/
private theorem not_mem_of_universal {U : ℕ × ℕ → Prop} {C : (ℕ → Prop) → Prop}
    (hU : ∀ p : ℕ → Prop, C p → ∃ e : ℕ, ∀ n, p n ↔ U (e, n)) :
    ¬ C fun n => ¬ U (n, n) := fun h => by
  obtain ⟨e, he⟩ := hU _ h
  exact iff_not_self (he e).symm

/-- The diagonal complement of `universalSigma11` on `ℕ` is `Π¹₁`. -/
theorem isPi11_diag_not_universalSigma11 :
    IsPi11 fun n : ℕ => ¬ universalSigma11 (n, n) :=
  isPi11_not_iff.2 (isSigma11_universalSigma11.preimage (Computable.id.pair Computable.id))

/-- The diagonal complement of `universalSigma11` on `ℕ` is not `Σ¹₁`, separating `Σ¹₁` from
`Π¹₁`. -/
theorem not_isSigma11_diag_not_universalSigma11 :
    ¬ IsSigma11 fun n : ℕ => ¬ universalSigma11 (n, n) :=
  not_mem_of_universal fun p => (isSigma11_iff_exists_section_universalSigma11 p).1

namespace AnalyticalPointset

/-- The universal lightface `Σ¹₁` pointset on `(ℕ × α) × (ℕ → ℕ)`. -/
def universalSigma11 {α : Type*} [Primcodable α] (q : (ℕ × α) × (ℕ → ℕ)) : Prop :=
  ∃ x : ℕ → ℕ, ¬ (Code.eval (join q.2 x : ℕ →. ℕ) (ofNat Code q.1.1) (encode q.1.2)).Dom

/-- Membership characterization of `TauCeti.AnalyticalPointset.universalSigma11`. -/
theorem universalSigma11_iff {α : Type*} [Primcodable α] {e : ℕ} {a : α} {y : ℕ → ℕ} :
    universalSigma11 ((e, a), y) ↔
      ∃ x : ℕ → ℕ, ¬ (Code.eval (join y x : ℕ →. ℕ) (ofNat Code e) (encode a)).Dom :=
  Iff.rfl

/-- `AnalyticalPointset.universalSigma11` is itself `Σ¹₁`. -/
theorem isSigma11_universalSigma11 {α : Type*} [Primcodable α] :
    IsSigma11 (universalSigma11 (α := α)) :=
  isSigma11_iff.2 ⟨Code.universal, fun p y => exists_congr fun x => by
    rw [Encodable.encode_prod_val, encode_nat, Code.eval_universal]⟩

/-- A pointset on `α × (ℕ → ℕ)` is `Σ¹₁` exactly when it is a section of `universalSigma11`. -/
theorem isSigma11_iff_exists_section_universalSigma11 {α : Type*} [Primcodable α]
    (P : α × (ℕ → ℕ) → Prop) :
    IsSigma11 P ↔ ∃ e : ℕ, ∀ a y, P (a, y) ↔ universalSigma11 ((e, a), y) := by
  rw [isSigma11_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨encode c, fun a y => by simpa [universalSigma11] using hc a y⟩,
    fun ⟨e, he⟩ => ⟨ofNat Code e, he⟩⟩

/-- The universal relativized `Σ¹₁(z)` pointset on `(ℕ × α) × (ℕ → ℕ)`. -/
def universalSigma11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (q : (ℕ × α) × (ℕ → ℕ)) : Prop :=
  universalSigma11 (q.1, join z q.2)

/-- Section characterization of `TauCeti.AnalyticalPointset.universalSigma11In`. -/
theorem universalSigma11In_iff {α : Type*} [Primcodable α] {z : ℕ → ℕ} {e : ℕ} {a : α}
    {y : ℕ → ℕ} :
    universalSigma11In z ((e, a), y) ↔ universalSigma11 ((e, a), join z y) :=
  Iff.rfl

/-- `AnalyticalPointset.universalSigma11In z` is itself `Σ¹₁(z)`. -/
theorem isSigma11In_universalSigma11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) :
    IsSigma11In z (universalSigma11In (α := α) z) :=
  isSigma11In_iff_exists_isSigma11.2
    ⟨universalSigma11, isSigma11_universalSigma11, fun _ _ => Iff.rfl⟩

/-- A pointset on `α × (ℕ → ℕ)` is `Σ¹₁(z)` exactly when it is a section of
`universalSigma11In z`. -/
theorem isSigma11In_iff_exists_section_universalSigma11In {α : Type*} [Primcodable α]
    (z : ℕ → ℕ) (P : α × (ℕ → ℕ) → Prop) :
    IsSigma11In z P ↔ ∃ e : ℕ, ∀ a y, P (a, y) ↔ universalSigma11In z ((e, a), y) := by
  rw [isSigma11In_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨encode c, fun a y => by
      simpa [universalSigma11In, universalSigma11] using hc a y⟩,
    fun ⟨e, he⟩ => ⟨ofNat Code e, he⟩⟩

/-- The universal lightface `Σ¹₁` subset of `ℕ × (ℕ → ℕ)`. -/
def universalSigma11Baire (q : ℕ × (ℕ → ℕ)) : Prop :=
  universalSigma11 ((q.1, ()), q.2)

/-- Section characterization of `TauCeti.AnalyticalPointset.universalSigma11Baire`. -/
theorem universalSigma11Baire_iff {e : ℕ} {y : ℕ → ℕ} :
    universalSigma11Baire (e, y) ↔ universalSigma11 ((e, ()), y) :=
  Iff.rfl

/-- `AnalyticalPointset.universalSigma11Baire` is itself `Σ¹₁`. -/
theorem isSigma11_universalSigma11Baire : IsSigma11 universalSigma11Baire :=
  isSigma11_universalSigma11.preimage_fst (Computable.id.pair (Computable.const ()))

end AnalyticalPointset

/-- The universal relativized `Σ¹₁(z)` subset of `ℕ × α`. -/
def universalSigma11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (p : ℕ × α) : Prop :=
  AnalyticalPointset.universalSigma11 (p, z)

/-- Section characterization of `TauCeti.universalSigma11In`. -/
theorem universalSigma11In_iff {α : Type*} [Primcodable α] {z : ℕ → ℕ} {e : ℕ} {a : α} :
    universalSigma11In z (e, a) ↔ AnalyticalPointset.universalSigma11 ((e, a), z) :=
  Iff.rfl

/-- `universalSigma11In z` is itself `Σ¹₁(z)`. -/
theorem isSigma11In_universalSigma11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) :
    IsSigma11In z (universalSigma11In (α := α) z) :=
  AnalyticalPointset.isSigma11_universalSigma11.section_baire z

/-- A predicate on `α` is `Σ¹₁(z)` exactly when it is a section of `universalSigma11In z`. -/
theorem isSigma11In_iff_exists_section_universalSigma11In {α : Type*} [Primcodable α]
    (z : ℕ → ℕ) (p : α → Prop) :
    IsSigma11In z p ↔ ∃ e : ℕ, ∀ a, p a ↔ universalSigma11In z (e, a) := by
  rw [isSigma11In_iff_exists_pointset]
  constructor
  · rintro ⟨P, hP, hp⟩
    obtain ⟨e, he⟩ := (AnalyticalPointset.isSigma11_iff_exists_section_universalSigma11 P).1 hP
    exact ⟨e, fun a => (hp a).trans (he a z)⟩
  · rintro ⟨e, he⟩
    exact ⟨fun q => AnalyticalPointset.universalSigma11 ((e, q.1), q.2),
      (AnalyticalPointset.isSigma11_iff_exists_section_universalSigma11 _).2
        ⟨e, fun _ _ => Iff.rfl⟩, he⟩

/-- The diagonal complement of `universalSigma11In z` on `ℕ` is `Π¹₁(z)`. -/
theorem isPi11In_diag_not_universalSigma11In (z : ℕ → ℕ) :
    IsPi11In z fun n : ℕ => ¬ universalSigma11In z (n, n) :=
  isPi11In_not_iff.2
    ((isSigma11In_universalSigma11In z).preimage (Computable.id.pair Computable.id).computableIn)

/-- The diagonal complement of `universalSigma11In z` on `ℕ` is not `Σ¹₁(z)`, separating
`Σ¹₁(z)` from `Π¹₁(z)`. -/
theorem not_isSigma11In_diag_not_universalSigma11In (z : ℕ → ℕ) :
    ¬ IsSigma11In z fun n : ℕ => ¬ universalSigma11In z (n, n) :=
  not_mem_of_universal fun p => (isSigma11In_iff_exists_section_universalSigma11In z p).1

end TauCeti

namespace Set

/-- A subset of Baire space is lightface `Σ¹₁` exactly when it is a section of
`TauCeti.AnalyticalPointset.universalSigma11Baire`. -/
theorem isSigma11_unit_iff_exists_section_universalSigma11Baire (A : Set (ℕ → ℕ)) :
    TauCeti.AnalyticalPointset.IsSigma11 (fun q : Unit × (ℕ → ℕ) => q.2 ∈ A) ↔
      ∃ e : ℕ, ∀ y, y ∈ A ↔ TauCeti.AnalyticalPointset.universalSigma11Baire (e, y) := by
  simpa [TauCeti.AnalyticalPointset.universalSigma11Baire, Unique.forall_iff] using
    TauCeti.AnalyticalPointset.isSigma11_iff_exists_section_universalSigma11
      (fun q : Unit × (ℕ → ℕ) => q.2 ∈ A)

end Set
