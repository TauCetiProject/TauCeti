/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Pointclass.Analytical.Basic
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Pointclass.Analytical.Closure
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.TypeTwo.Join

/-!
# Closure of discrete analytical predicates and arithmetical inclusion

This file derives closure properties of the discrete analytical pointclasses `TauCeti.IsSigma11`,
`TauCeti.IsPi11`, `TauCeti.IsDelta11`, and their relativizations `IsSigma11In`, `IsPi11In`, and
`IsDelta11In` from the pointset closure theorems in
`TauCeti.Computability.Pointclass.Analytical.Closure`, and shows that every arithmetical
predicate (`TauCeti.ArithmeticalHierarchy.IsSigma` and `IsPi`) belongs to `Δ¹₁` (and to
`Δ¹₁(Z.indicator 1)` relative to an oracle `Z`).

## Main results

* `TauCeti.IsSigma11.preimage`, `TauCeti.IsSigma11.and`, `TauCeti.IsSigma11.or`,
  `TauCeti.IsSigma11.exists_primcodable`, `TauCeti.IsSigma11.forall_primcodable`,
  `TauCeti.IsSigma11.exists_nat`, `TauCeti.IsSigma11.forall_nat` (and `Π¹₁`, `Δ¹₁`, and
  relativized `In` variants): closure of discrete analytical classes.
* `TauCeti.ArithmeticalHierarchy.IsSigma.isDelta11In`,
  `TauCeti.ArithmeticalHierarchy.IsPi.isDelta11In`: `Z`-arithmetical predicates are
  `Δ¹₁(Z.indicator 1)`.
* `TauCeti.ArithmeticalHierarchy.IsSigma.isDelta11`,
  `TauCeti.ArithmeticalHierarchy.IsPi.isDelta11`: lightface arithmetical predicates are `Δ¹₁`.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd ed., AMS, 2009, Chapters 3E and 4A.
* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Chapter IV.
-/

public section

open Encodable TauCeti.Oracle.Single TauCeti.TypeTwo

namespace TauCeti

/-! ### Closure of discrete analytical predicates -/

section DiscreteClosure

variable {α β : Type*} [Primcodable α] [Primcodable β] {z : ℕ → ℕ} {p q : α → Prop}

/-- `Σ¹₁` predicates are closed under computable substitution. -/
theorem IsSigma11.preimage (hp : IsSigma11 p) {f : β → α} (hf : Computable f) :
    IsSigma11 fun b => p (f b) :=
  AnalyticalPointset.isSigma11_const_real_iff.1
    ((AnalyticalPointset.isSigma11_const_real_iff.2 hp).preimage_fst hf)

/-- `Π¹₁` predicates are closed under computable substitution. -/
theorem IsPi11.preimage (hp : IsPi11 p) {f : β → α} (hf : Computable f) :
    IsPi11 fun b => p (f b) :=
  isSigma11_not_iff.1 (IsSigma11.preimage (isSigma11_not_iff.2 hp) hf)

/-- `Δ¹₁` predicates are closed under computable substitution. -/
theorem IsDelta11.preimage (hp : IsDelta11 p) {f : β → α} (hf : Computable f) :
    IsDelta11 fun b => p (f b) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hp).1.preimage hf, (isDelta11_iff.1 hp).2.preimage hf⟩

/-- `Σ¹₁(z)` predicates are closed under `z`-computable substitution. -/
theorem IsSigma11In.preimage (hp : IsSigma11In z p) {f : β → α}
    (hf : ComputableIn {(z : ℕ →. ℕ)} f) :
    IsSigma11In z fun b => p (f b) :=
  AnalyticalPointset.isSigma11In_const_real_iff.1
    ((AnalyticalPointset.isSigma11In_const_real_iff.2 hp).preimage_fst hf)

/-- `Π¹₁(z)` predicates are closed under `z`-computable substitution. -/
theorem IsPi11In.preimage (hp : IsPi11In z p) {f : β → α}
    (hf : ComputableIn {(z : ℕ →. ℕ)} f) :
    IsPi11In z fun b => p (f b) :=
  isSigma11In_not_iff.1 (IsSigma11In.preimage (isSigma11In_not_iff.2 hp) hf)

/-- `Δ¹₁(z)` predicates are closed under `z`-computable substitution. -/
theorem IsDelta11In.preimage (hp : IsDelta11In z p) {f : β → α}
    (hf : ComputableIn {(z : ℕ →. ℕ)} f) :
    IsDelta11In z fun b => p (f b) :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hp).1.preimage hf, (isDelta11In_iff.1 hp).2.preimage hf⟩

/-- `Σ¹₁` predicates are closed under finite conjunction. -/
theorem IsSigma11.and (hp : IsSigma11 p) (hq : IsSigma11 q) : IsSigma11 fun a => p a ∧ q a :=
  AnalyticalPointset.isSigma11_const_real_iff.1
    ((AnalyticalPointset.isSigma11_const_real_iff.2 hp).and
      (AnalyticalPointset.isSigma11_const_real_iff.2 hq))

/-- `Σ¹₁` predicates are closed under finite disjunction. -/
theorem IsSigma11.or (hp : IsSigma11 p) (hq : IsSigma11 q) : IsSigma11 fun a => p a ∨ q a :=
  AnalyticalPointset.isSigma11_const_real_iff.1
    ((AnalyticalPointset.isSigma11_const_real_iff.2 hp).or
      (AnalyticalPointset.isSigma11_const_real_iff.2 hq))

/-- `Π¹₁` predicates are closed under finite conjunction. -/
theorem IsPi11.and (hp : IsPi11 p) (hq : IsPi11 q) : IsPi11 fun a => p a ∧ q a :=
  isSigma11_not_iff.1
    ((IsSigma11.or (isSigma11_not_iff.2 hp) (isSigma11_not_iff.2 hq)).of_eq
      fun _ => not_and_or.symm)

/-- `Π¹₁` predicates are closed under finite disjunction. -/
theorem IsPi11.or (hp : IsPi11 p) (hq : IsPi11 q) : IsPi11 fun a => p a ∨ q a :=
  isSigma11_not_iff.1
    ((IsSigma11.and (isSigma11_not_iff.2 hp) (isSigma11_not_iff.2 hq)).of_eq
      fun _ => not_or.symm)

/-- `Δ¹₁` predicates are closed under finite conjunction. -/
theorem IsDelta11.and (hp : IsDelta11 p) (hq : IsDelta11 q) : IsDelta11 fun a => p a ∧ q a :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hp).1.and (isDelta11_iff.1 hq).1,
    (isDelta11_iff.1 hp).2.and (isDelta11_iff.1 hq).2⟩

/-- `Δ¹₁` predicates are closed under finite disjunction. -/
theorem IsDelta11.or (hp : IsDelta11 p) (hq : IsDelta11 q) : IsDelta11 fun a => p a ∨ q a :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hp).1.or (isDelta11_iff.1 hq).1,
    (isDelta11_iff.1 hp).2.or (isDelta11_iff.1 hq).2⟩

/-- `Σ¹₁(z)` predicates are closed under finite conjunction. -/
theorem IsSigma11In.and (hp : IsSigma11In z p) (hq : IsSigma11In z q) :
    IsSigma11In z fun a => p a ∧ q a :=
  AnalyticalPointset.isSigma11In_const_real_iff.1
    ((AnalyticalPointset.isSigma11In_const_real_iff.2 hp).and
      (AnalyticalPointset.isSigma11In_const_real_iff.2 hq))

/-- `Σ¹₁(z)` predicates are closed under finite disjunction. -/
theorem IsSigma11In.or (hp : IsSigma11In z p) (hq : IsSigma11In z q) :
    IsSigma11In z fun a => p a ∨ q a :=
  AnalyticalPointset.isSigma11In_const_real_iff.1
    ((AnalyticalPointset.isSigma11In_const_real_iff.2 hp).or
      (AnalyticalPointset.isSigma11In_const_real_iff.2 hq))

/-- `Π¹₁(z)` predicates are closed under finite conjunction. -/
theorem IsPi11In.and (hp : IsPi11In z p) (hq : IsPi11In z q) : IsPi11In z fun a => p a ∧ q a :=
  isSigma11In_not_iff.1
    ((IsSigma11In.or (isSigma11In_not_iff.2 hp) (isSigma11In_not_iff.2 hq)).of_eq
      fun _ => not_and_or.symm)

/-- `Π¹₁(z)` predicates are closed under finite disjunction. -/
theorem IsPi11In.or (hp : IsPi11In z p) (hq : IsPi11In z q) : IsPi11In z fun a => p a ∨ q a :=
  isSigma11In_not_iff.1
    ((IsSigma11In.and (isSigma11In_not_iff.2 hp) (isSigma11In_not_iff.2 hq)).of_eq
      fun _ => not_or.symm)

/-- `Δ¹₁(z)` predicates are closed under finite conjunction. -/
theorem IsDelta11In.and (hp : IsDelta11In z p) (hq : IsDelta11In z q) :
    IsDelta11In z fun a => p a ∧ q a :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hp).1.and (isDelta11In_iff.1 hq).1,
    (isDelta11In_iff.1 hp).2.and (isDelta11In_iff.1 hq).2⟩

/-- `Δ¹₁(z)` predicates are closed under finite disjunction. -/
theorem IsDelta11In.or (hp : IsDelta11In z p) (hq : IsDelta11In z q) :
    IsDelta11In z fun a => p a ∨ q a :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hp).1.or (isDelta11In_iff.1 hq).1,
    (isDelta11In_iff.1 hp).2.or (isDelta11In_iff.1 hq).2⟩

/-- `Σ¹₁` predicates are closed under existential quantification over any `Primcodable` type. -/
theorem IsSigma11.exists_primcodable {r : α × β → Prop} (hr : IsSigma11 r) :
    IsSigma11 fun a => ∃ b : β, r (a, b) :=
  AnalyticalPointset.isSigma11_const_real_iff.1
    (AnalyticalPointset.isSigma11_const_real_iff.2 hr).exists_primcodable

/-- `Σ¹₁` predicates are closed under universal quantification over any `Primcodable` type. -/
theorem IsSigma11.forall_primcodable {r : α × β → Prop} (hr : IsSigma11 r) :
    IsSigma11 fun a => ∀ b : β, r (a, b) :=
  AnalyticalPointset.isSigma11_const_real_iff.1
    (AnalyticalPointset.isSigma11_const_real_iff.2 hr).forall_primcodable

/-- `Π¹₁` predicates are closed under existential quantification over any `Primcodable` type. -/
theorem IsPi11.exists_primcodable {r : α × β → Prop} (hr : IsPi11 r) :
    IsPi11 fun a => ∃ b : β, r (a, b) :=
  isSigma11_not_iff.1
    ((IsSigma11.forall_primcodable (isSigma11_not_iff.2 hr)).of_eq fun _ => by simp)

/-- `Π¹₁` predicates are closed under universal quantification over any `Primcodable` type. -/
theorem IsPi11.forall_primcodable {r : α × β → Prop} (hr : IsPi11 r) :
    IsPi11 fun a => ∀ b : β, r (a, b) :=
  isSigma11_not_iff.1
    ((IsSigma11.exists_primcodable (isSigma11_not_iff.2 hr)).of_eq fun _ => by simp)

/-- `Δ¹₁` predicates are closed under existential quantification over any `Primcodable` type. -/
theorem IsDelta11.exists_primcodable {r : α × β → Prop} (hr : IsDelta11 r) :
    IsDelta11 fun a => ∃ b : β, r (a, b) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hr).1.exists_primcodable,
    (isDelta11_iff.1 hr).2.exists_primcodable⟩

/-- `Δ¹₁` predicates are closed under universal quantification over any `Primcodable` type. -/
theorem IsDelta11.forall_primcodable {r : α × β → Prop} (hr : IsDelta11 r) :
    IsDelta11 fun a => ∀ b : β, r (a, b) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hr).1.forall_primcodable,
    (isDelta11_iff.1 hr).2.forall_primcodable⟩

/-- `Σ¹₁(z)` predicates are closed under existential quantification over any `Primcodable` type. -/
theorem IsSigma11In.exists_primcodable {r : α × β → Prop} (hr : IsSigma11In z r) :
    IsSigma11In z fun a => ∃ b : β, r (a, b) :=
  AnalyticalPointset.isSigma11In_const_real_iff.1
    (AnalyticalPointset.isSigma11In_const_real_iff.2 hr).exists_primcodable

/-- `Σ¹₁(z)` predicates are closed under universal quantification over any `Primcodable` type. -/
theorem IsSigma11In.forall_primcodable {r : α × β → Prop} (hr : IsSigma11In z r) :
    IsSigma11In z fun a => ∀ b : β, r (a, b) :=
  AnalyticalPointset.isSigma11In_const_real_iff.1
    (AnalyticalPointset.isSigma11In_const_real_iff.2 hr).forall_primcodable

/-- `Π¹₁(z)` predicates are closed under existential quantification over any `Primcodable` type. -/
theorem IsPi11In.exists_primcodable {r : α × β → Prop} (hr : IsPi11In z r) :
    IsPi11In z fun a => ∃ b : β, r (a, b) :=
  isSigma11In_not_iff.1
    ((IsSigma11In.forall_primcodable (isSigma11In_not_iff.2 hr)).of_eq fun _ => by simp)

/-- `Π¹₁(z)` predicates are closed under universal quantification over any `Primcodable` type. -/
theorem IsPi11In.forall_primcodable {r : α × β → Prop} (hr : IsPi11In z r) :
    IsPi11In z fun a => ∀ b : β, r (a, b) :=
  isSigma11In_not_iff.1
    ((IsSigma11In.exists_primcodable (isSigma11In_not_iff.2 hr)).of_eq fun _ => by simp)

/-- `Δ¹₁(z)` predicates are closed under existential quantification over any `Primcodable` type. -/
theorem IsDelta11In.exists_primcodable {r : α × β → Prop} (hr : IsDelta11In z r) :
    IsDelta11In z fun a => ∃ b : β, r (a, b) :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hr).1.exists_primcodable,
    (isDelta11In_iff.1 hr).2.exists_primcodable⟩

/-- `Δ¹₁(z)` predicates are closed under universal quantification over any `Primcodable` type. -/
theorem IsDelta11In.forall_primcodable {r : α × β → Prop} (hr : IsDelta11In z r) :
    IsDelta11In z fun a => ∀ b : β, r (a, b) :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hr).1.forall_primcodable,
    (isDelta11In_iff.1 hr).2.forall_primcodable⟩

/-- `Σ¹₁` predicates are closed under existential quantification over `ℕ`. -/
theorem IsSigma11.exists_nat {r : α × ℕ → Prop} (hr : IsSigma11 r) :
    IsSigma11 fun a => ∃ k : ℕ, r (a, k) :=
  hr.exists_primcodable

/-- `Σ¹₁` predicates are closed under universal quantification over `ℕ`. -/
theorem IsSigma11.forall_nat {r : α × ℕ → Prop} (hr : IsSigma11 r) :
    IsSigma11 fun a => ∀ k : ℕ, r (a, k) :=
  hr.forall_primcodable

/-- `Π¹₁` predicates are closed under existential quantification over `ℕ`. -/
theorem IsPi11.exists_nat {r : α × ℕ → Prop} (hr : IsPi11 r) :
    IsPi11 fun a => ∃ k : ℕ, r (a, k) :=
  hr.exists_primcodable

/-- `Π¹₁` predicates are closed under universal quantification over `ℕ`. -/
theorem IsPi11.forall_nat {r : α × ℕ → Prop} (hr : IsPi11 r) :
    IsPi11 fun a => ∀ k : ℕ, r (a, k) :=
  hr.forall_primcodable

/-- `Δ¹₁` predicates are closed under existential quantification over `ℕ`. -/
theorem IsDelta11.exists_nat {r : α × ℕ → Prop} (hr : IsDelta11 r) :
    IsDelta11 fun a => ∃ k : ℕ, r (a, k) :=
  hr.exists_primcodable

/-- `Δ¹₁` predicates are closed under universal quantification over `ℕ`. -/
theorem IsDelta11.forall_nat {r : α × ℕ → Prop} (hr : IsDelta11 r) :
    IsDelta11 fun a => ∀ k : ℕ, r (a, k) :=
  hr.forall_primcodable

/-- `Σ¹₁(z)` predicates are closed under existential quantification over `ℕ`. -/
theorem IsSigma11In.exists_nat {r : α × ℕ → Prop} (hr : IsSigma11In z r) :
    IsSigma11In z fun a => ∃ k : ℕ, r (a, k) :=
  hr.exists_primcodable

/-- `Σ¹₁(z)` predicates are closed under universal quantification over `ℕ`. -/
theorem IsSigma11In.forall_nat {r : α × ℕ → Prop} (hr : IsSigma11In z r) :
    IsSigma11In z fun a => ∀ k : ℕ, r (a, k) :=
  hr.forall_primcodable

/-- `Π¹₁(z)` predicates are closed under existential quantification over `ℕ`. -/
theorem IsPi11In.exists_nat {r : α × ℕ → Prop} (hr : IsPi11In z r) :
    IsPi11In z fun a => ∃ k : ℕ, r (a, k) :=
  hr.exists_primcodable

/-- `Π¹₁(z)` predicates are closed under universal quantification over `ℕ`. -/
theorem IsPi11In.forall_nat {r : α × ℕ → Prop} (hr : IsPi11In z r) :
    IsPi11In z fun a => ∀ k : ℕ, r (a, k) :=
  hr.forall_primcodable

/-- `Δ¹₁(z)` predicates are closed under existential quantification over `ℕ`. -/
theorem IsDelta11In.exists_nat {r : α × ℕ → Prop} (hr : IsDelta11In z r) :
    IsDelta11In z fun a => ∃ k : ℕ, r (a, k) :=
  hr.exists_primcodable

/-- `Δ¹₁(z)` predicates are closed under universal quantification over `ℕ`. -/
theorem IsDelta11In.forall_nat {r : α × ℕ → Prop} (hr : IsDelta11In z r) :
    IsDelta11In z fun a => ∀ k : ℕ, r (a, k) :=
  hr.forall_primcodable

end DiscreteClosure

/-! ### Arithmetical predicates are `Δ¹₁` -/

section Arithmetical

/-- Every `Σ⁰₀(Z)` predicate is `Σ¹₁` relative to the indicator of `Z`. -/
private theorem isSigma11In_of_isSigma_zero {Z : Set ℕ} {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : ArithmeticalHierarchy.IsSigma Z 0 p) : IsSigma11In (Z.indicator 1) p := by
  obtain ⟨c, hc⟩ := ArithmeticalHierarchy.isSigma_one_iff_exists_code.1
    (ArithmeticalHierarchy.isSigma_not_iff.2 (ArithmeticalHierarchy.isPi_zero_iff.2 hp)).one_of_zero
  obtain ⟨evenQ, heven⟩ := exists_code_eval_join_left
  refine isSigma11In_iff.2 ⟨c.subst evenQ, fun a => ?_⟩
  have heval : ∀ x : ℕ → ℕ,
      Code.eval (join (Z.indicator 1) x : ℕ →. ℕ) (c.subst evenQ) (encode a) =
        Code.eval Z.oracle c (encode a) := fun x => by
    rw [Code.eval_subst, heven, ← Z.oracle_eq_indicator]
  simp only [heval, exists_const, ← hc a, not_not]

/-- Every `Σ⁰ₙ(Z)` predicate is `Δ¹₁` relative to the indicator of `Z`. -/
theorem ArithmeticalHierarchy.IsSigma.isDelta11In {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]
    {p : α → Prop} (hp : ArithmeticalHierarchy.IsSigma Z n p) :
    IsDelta11In (Z.indicator 1) p := by
  induction n generalizing α with
  | zero =>
    exact isDelta11In_iff.2 ⟨isSigma11In_of_isSigma_zero hp,
      isSigma11In_not_iff.1 (isSigma11In_of_isSigma_zero
        (ArithmeticalHierarchy.isSigma_not_iff.2 (ArithmeticalHierarchy.isPi_zero_iff.2 hp)))⟩
  | succ n ih =>
    obtain ⟨q, hq, hpq⟩ := ArithmeticalHierarchy.isSigma_succ_iff.1 hp
    exact ((isDelta11In_not_iff.1 (ih (ArithmeticalHierarchy.isSigma_not_iff.2 hq))).exists_nat)
      |>.of_eq fun a => (hpq a).symm

/-- Every `Π⁰ₙ(Z)` predicate is `Δ¹₁` relative to the indicator of `Z`. -/
theorem ArithmeticalHierarchy.IsPi.isDelta11In {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]
    {p : α → Prop} (hp : ArithmeticalHierarchy.IsPi Z n p) :
    IsDelta11In (Z.indicator 1) p :=
  isDelta11In_not_iff.1
    (ArithmeticalHierarchy.IsSigma.isDelta11In (ArithmeticalHierarchy.isSigma_not_iff.2 hp))

/-- Every lightface arithmetical `Σ⁰ₙ` predicate is `Δ¹₁`. -/
theorem ArithmeticalHierarchy.IsSigma.isDelta11 {n : ℕ} {α : Type*} [Primcodable α]
    {p : α → Prop} (hp : ArithmeticalHierarchy.IsSigma ∅ n p) : IsDelta11 p := by
  have hcomp : Computable ((∅ : Set ℕ).indicator (1 : ℕ → ℕ)) :=
    (Computable.const 0).of_eq fun n => by simp
  exact hcomp.isDelta11In_iff.1 hp.isDelta11In

/-- Every lightface arithmetical `Π⁰ₙ` predicate is `Δ¹₁`. -/
theorem ArithmeticalHierarchy.IsPi.isDelta11 {n : ℕ} {α : Type*} [Primcodable α]
    {p : α → Prop} (hp : ArithmeticalHierarchy.IsPi ∅ n p) : IsDelta11 p :=
  isDelta11_not_iff.1
    (ArithmeticalHierarchy.IsSigma.isDelta11 (ArithmeticalHierarchy.isSigma_not_iff.2 hp))

end Arithmetical

end TauCeti
