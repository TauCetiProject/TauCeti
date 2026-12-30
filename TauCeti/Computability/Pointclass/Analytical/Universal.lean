/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Pointclass.Analytical.Basic
import TauCeti.Computability.Pointclass.Analytical.Discrete
import TauCeti.Computability.SingleOracle.Universal

/-!
# Universal `Σ¹₁` sets and the `Σ¹₁`–`Π¹₁` separation

This file constructs universal `Σ¹₁` sets for both discrete predicates and pointsets over Baire
space using the universal oracle program `TauCeti.Oracle.Single.Code.universal`, and derives the
diagonal separation showing that `Σ¹₁` is strictly different from `Π¹₁`.

## Main definitions

* `TauCeti.universalSigma11Nat`: universal lightface `Σ¹₁` subset of `ℕ × ℕ`.
* `TauCeti.universalSigma11In`: universal relativized `Σ¹₁(z)` subset of `ℕ × α`.
* `TauCeti.AnalyticalPointset.universalSigma11`: universal lightface `Σ¹₁` pointset on
  `(ℕ × α) × (ℕ → ℕ)`.
* `TauCeti.AnalyticalPointset.universalSigma11In`: universal relativized `Σ¹₁(z)` pointset.
* `TauCeti.AnalyticalPointset.universalSigma11Baire`: universal lightface `Σ¹₁` subset of
  `ℕ × (ℕ → ℕ)`.

## Main results

* `TauCeti.isSigma11_universalSigma11Nat`,
  `TauCeti.isSigma11_iff_exists_section_universalSigma11Nat`: universality for `Σ¹₁` subsets of
  `ℕ`.
* `TauCeti.isPi11_diag_not_universalSigma11Nat`,
  `TauCeti.not_isSigma11_diag_not_universalSigma11Nat`: diagonal separation of `Π¹₁` from `Σ¹₁`.
* `TauCeti.AnalyticalPointset.isSigma11_universalSigma11`,
  `TauCeti.AnalyticalPointset.isSigma11_iff_exists_section_universalSigma11` (and relativized
  and Baire-space forms): universality for `Σ¹₁` pointsets.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd ed., AMS, 2009, Chapter 4A.
* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Chapter IV.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single TauCeti.TypeTwo

namespace TauCeti

/-- The universal lightface `Σ¹₁` subset of `ℕ × ℕ`: its `e`-th section is the `Σ¹₁` set
defined by program `ofNat Code e`. -/
def universalSigma11Nat (p : ℕ × ℕ) : Prop :=
  ∃ x : ℕ → ℕ, ¬ (Code.eval (x : ℕ →. ℕ) (ofNat Code p.1) p.2).Dom

/-- The universal `Σ¹₁` subset of `ℕ × ℕ` is itself `Σ¹₁`. -/
theorem isSigma11_universalSigma11Nat : IsSigma11 universalSigma11Nat :=
  isSigma11_iff.2 ⟨Code.universal, fun p => exists_congr fun x => by
    rw [Encodable.encode_prod_val, encode_nat, encode_nat, Code.eval_universal]⟩

/-- A predicate on `ℕ` is `Σ¹₁` exactly when it is a section of `universalSigma11Nat`. -/
theorem isSigma11_iff_exists_section_universalSigma11Nat (p : ℕ → Prop) :
    IsSigma11 p ↔ ∃ e : ℕ, ∀ n, p n ↔ universalSigma11Nat (e, n) := by
  rw [isSigma11_nat_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨encode c, fun n => by simpa [universalSigma11Nat] using hc n⟩,
    fun ⟨e, he⟩ => ⟨ofNat Code e, he⟩⟩

/-- The diagonal complement of `universalSigma11Nat` is `Π¹₁`. -/
theorem isPi11_diag_not_universalSigma11Nat :
    IsPi11 fun n => ¬ universalSigma11Nat (n, n) :=
  isPi11_not_iff.2 (isSigma11_universalSigma11Nat.preimage (Computable.id.pair Computable.id))

/-- The diagonal complement of `universalSigma11Nat` is not `Σ¹₁`, separating `Σ¹₁` from
`Π¹₁`. -/
theorem not_isSigma11_diag_not_universalSigma11Nat :
    ¬ IsSigma11 fun n => ¬ universalSigma11Nat (n, n) := by
  intro h
  obtain ⟨e, he⟩ := (isSigma11_iff_exists_section_universalSigma11Nat _).1 h
  exact iff_not_self (he e).symm

/-- The universal relativized `Σ¹₁(z)` subset of `ℕ × α`. -/
def universalSigma11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) (p : ℕ × α) : Prop :=
  ∃ x : ℕ → ℕ, ¬ (Code.eval (join z x : ℕ →. ℕ) (ofNat Code p.1) (encode p.2)).Dom

/-- `universalSigma11In z` is itself `Σ¹₁(z)`. -/
theorem isSigma11In_universalSigma11In {α : Type*} [Primcodable α] (z : ℕ → ℕ) :
    IsSigma11In z (universalSigma11In (α := α) z) :=
  isSigma11In_iff.2 ⟨Code.universal, fun p => exists_congr fun x => by
    rw [Encodable.encode_prod_val, encode_nat, Code.eval_universal]⟩

/-- A predicate on `α` is `Σ¹₁(z)` exactly when it is a section of `universalSigma11In z`. -/
theorem isSigma11In_iff_exists_section_universalSigma11In {α : Type*} [Primcodable α]
    (z : ℕ → ℕ) (p : α → Prop) :
    IsSigma11In z p ↔ ∃ e : ℕ, ∀ a, p a ↔ universalSigma11In z (e, a) := by
  rw [isSigma11In_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨encode c, fun a => by simpa [universalSigma11In] using hc a⟩,
    fun ⟨e, he⟩ => ⟨ofNat Code e, he⟩⟩

namespace AnalyticalPointset

/-- The universal lightface `Σ¹₁` pointset on `(ℕ × α) × (ℕ → ℕ)`. -/
def universalSigma11 {α : Type*} [Primcodable α] (q : (ℕ × α) × (ℕ → ℕ)) : Prop :=
  ∃ x : ℕ → ℕ, ¬ (Code.eval (join q.2 x : ℕ →. ℕ) (ofNat Code q.1.1) (encode q.1.2)).Dom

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
  ∃ x : ℕ → ℕ, ¬ (Code.eval (join q.2 x : ℕ →. ℕ) (ofNat Code q.1) 0).Dom

/-- `AnalyticalPointset.universalSigma11Baire` is itself `Σ¹₁`. -/
theorem isSigma11_universalSigma11Baire : IsSigma11 universalSigma11Baire :=
  isSigma11_iff.2 ⟨Code.comp Code.universal (Code.pair (Code.pair .left .right) .zero), fun e y =>
    exists_congr fun x => by
      rw [Code.eval_comp_pair (a := e) (b := 0) (by simp) (by simp), Code.eval_universal]⟩

/-- A subset of Baire space is lightface `Σ¹₁` exactly when it is a section of
`universalSigma11Baire`. -/
theorem isSigma11_unit_iff_exists_section_universalSigma11Baire (A : Set (ℕ → ℕ)) :
    IsSigma11 (fun q : Unit × (ℕ → ℕ) => q.2 ∈ A) ↔
      ∃ e : ℕ, ∀ y, y ∈ A ↔ universalSigma11Baire (e, y) := by
  rw [isSigma11_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨encode c, fun y => by
      simpa [universalSigma11Baire] using hc () y⟩,
    fun ⟨e, he⟩ => ⟨ofNat Code e, fun () y => by
      simpa [universalSigma11Baire] using he y⟩⟩

end AnalyticalPointset

end TauCeti
