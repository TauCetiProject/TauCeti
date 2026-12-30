/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Pointclass.Analytical.Basic
import TauCeti.Computability.Pointclass.Analytical.Closure
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Data.PFun.Basic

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
  isPi11_iff.2 (IsSigma11.preimage (isPi11_iff.1 hp) hf)

/-- `Δ¹₁` predicates are closed under computable substitution. -/
theorem IsDelta11.preimage (hp : IsDelta11 p) {f : β → α} (hf : Computable f) :
    IsDelta11 fun b => p (f b) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hp).1.preimage hf, (isDelta11_iff.1 hp).2.preimage hf⟩

/-- `Σ¹₁(z)` predicates are closed under computable substitution. -/
theorem IsSigma11In.preimage (hp : IsSigma11In z p) {f : β → α} (hf : Computable f) :
    IsSigma11In z fun b => p (f b) :=
  AnalyticalPointset.isSigma11In_const_real_iff.1
    ((AnalyticalPointset.isSigma11In_const_real_iff.2 hp).preimage_fst hf)

/-- `Π¹₁(z)` predicates are closed under computable substitution. -/
theorem IsPi11In.preimage (hp : IsPi11In z p) {f : β → α} (hf : Computable f) :
    IsPi11In z fun b => p (f b) :=
  isPi11In_iff.2 (IsSigma11In.preimage (isPi11In_iff.1 hp) hf)

/-- `Δ¹₁(z)` predicates are closed under computable substitution. -/
theorem IsDelta11In.preimage (hp : IsDelta11In z p) {f : β → α} (hf : Computable f) :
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
  isPi11_iff.2 ((IsSigma11.or (isPi11_iff.1 hp) (isPi11_iff.1 hq)).of_eq fun _ => not_and_or.symm)

/-- `Π¹₁` predicates are closed under finite disjunction. -/
theorem IsPi11.or (hp : IsPi11 p) (hq : IsPi11 q) : IsPi11 fun a => p a ∨ q a :=
  isPi11_iff.2 ((IsSigma11.and (isPi11_iff.1 hp) (isPi11_iff.1 hq)).of_eq fun _ => not_or.symm)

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
  isPi11In_iff.2 ((IsSigma11In.or (isPi11In_iff.1 hp) (isPi11In_iff.1 hq)).of_eq
    fun _ => not_and_or.symm)

/-- `Π¹₁(z)` predicates are closed under finite disjunction. -/
theorem IsPi11In.or (hp : IsPi11In z p) (hq : IsPi11In z q) : IsPi11In z fun a => p a ∨ q a :=
  isPi11In_iff.2 ((IsSigma11In.and (isPi11In_iff.1 hp) (isPi11In_iff.1 hq)).of_eq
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

/-- `Σ¹₁` predicates are closed under existential quantification over `ℕ`. -/
theorem IsSigma11.exists_nat {r : α × ℕ → Prop} (hr : IsSigma11 r) :
    IsSigma11 fun a => ∃ k : ℕ, r (a, k) :=
  AnalyticalPointset.isSigma11_const_real_iff.1
    (AnalyticalPointset.isSigma11_const_real_iff.2 hr).exists_nat

/-- `Σ¹₁` predicates are closed under universal quantification over `ℕ`. -/
theorem IsSigma11.forall_nat {r : α × ℕ → Prop} (hr : IsSigma11 r) :
    IsSigma11 fun a => ∀ k : ℕ, r (a, k) :=
  AnalyticalPointset.isSigma11_const_real_iff.1
    (AnalyticalPointset.isSigma11_const_real_iff.2 hr).forall_nat

/-- `Π¹₁` predicates are closed under existential quantification over `ℕ`. -/
theorem IsPi11.exists_nat {r : α × ℕ → Prop} (hr : IsPi11 r) :
    IsPi11 fun a => ∃ k : ℕ, r (a, k) :=
  isPi11_iff.2 ((IsSigma11.forall_nat (isPi11_iff.1 hr)).of_eq fun _ => by simp)

/-- `Π¹₁` predicates are closed under universal quantification over `ℕ`. -/
theorem IsPi11.forall_nat {r : α × ℕ → Prop} (hr : IsPi11 r) :
    IsPi11 fun a => ∀ k : ℕ, r (a, k) :=
  isPi11_iff.2 ((IsSigma11.exists_nat (isPi11_iff.1 hr)).of_eq fun _ => by simp)

/-- `Δ¹₁` predicates are closed under existential quantification over `ℕ`. -/
theorem IsDelta11.exists_nat {r : α × ℕ → Prop} (hr : IsDelta11 r) :
    IsDelta11 fun a => ∃ k : ℕ, r (a, k) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hr).1.exists_nat, (isDelta11_iff.1 hr).2.exists_nat⟩

/-- `Δ¹₁` predicates are closed under universal quantification over `ℕ`. -/
theorem IsDelta11.forall_nat {r : α × ℕ → Prop} (hr : IsDelta11 r) :
    IsDelta11 fun a => ∀ k : ℕ, r (a, k) :=
  isDelta11_iff.2 ⟨(isDelta11_iff.1 hr).1.forall_nat, (isDelta11_iff.1 hr).2.forall_nat⟩

/-- `Σ¹₁(z)` predicates are closed under existential quantification over `ℕ`. -/
theorem IsSigma11In.exists_nat {r : α × ℕ → Prop} (hr : IsSigma11In z r) :
    IsSigma11In z fun a => ∃ k : ℕ, r (a, k) :=
  AnalyticalPointset.isSigma11In_const_real_iff.1
    (AnalyticalPointset.isSigma11In_const_real_iff.2 hr).exists_nat

/-- `Σ¹₁(z)` predicates are closed under universal quantification over `ℕ`. -/
theorem IsSigma11In.forall_nat {r : α × ℕ → Prop} (hr : IsSigma11In z r) :
    IsSigma11In z fun a => ∀ k : ℕ, r (a, k) :=
  AnalyticalPointset.isSigma11In_const_real_iff.1
    (AnalyticalPointset.isSigma11In_const_real_iff.2 hr).forall_nat

/-- `Π¹₁(z)` predicates are closed under existential quantification over `ℕ`. -/
theorem IsPi11In.exists_nat {r : α × ℕ → Prop} (hr : IsPi11In z r) :
    IsPi11In z fun a => ∃ k : ℕ, r (a, k) :=
  isPi11In_iff.2 ((IsSigma11In.forall_nat (isPi11In_iff.1 hr)).of_eq fun _ => by simp)

/-- `Π¹₁(z)` predicates are closed under universal quantification over `ℕ`. -/
theorem IsPi11In.forall_nat {r : α × ℕ → Prop} (hr : IsPi11In z r) :
    IsPi11In z fun a => ∀ k : ℕ, r (a, k) :=
  isPi11In_iff.2 ((IsSigma11In.exists_nat (isPi11In_iff.1 hr)).of_eq fun _ => by simp)

/-- `Δ¹₁(z)` predicates are closed under existential quantification over `ℕ`. -/
theorem IsDelta11In.exists_nat {r : α × ℕ → Prop} (hr : IsDelta11In z r) :
    IsDelta11In z fun a => ∃ k : ℕ, r (a, k) :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hr).1.exists_nat, (isDelta11In_iff.1 hr).2.exists_nat⟩

/-- `Δ¹₁(z)` predicates are closed under universal quantification over `ℕ`. -/
theorem IsDelta11In.forall_nat {r : α × ℕ → Prop} (hr : IsDelta11In z r) :
    IsDelta11In z fun a => ∀ k : ℕ, r (a, k) :=
  isDelta11In_iff.2 ⟨(isDelta11In_iff.1 hr).1.forall_nat, (isDelta11In_iff.1 hr).2.forall_nat⟩

end DiscreteClosure

/-! ### Arithmetical predicates are `Δ¹₁` -/

section Arithmetical

/-- A program halting on `0` and diverging on every positive input. -/
private def haltOnZeroCode : Code :=
  Code.comp (Code.rfind' Code.left) (Code.pair (Code.pair .left .right) .zero)

private theorem not_dom_eval_haltOnZeroCode_iff (O : ℕ →. ℕ) (b : Bool) :
    ¬ (Code.eval O haltOnZeroCode (encode b)).Dom ↔ b = true := by
  cases b
  · simp only [encode_false, Bool.false_eq_true, iff_false, not_not]
    refine Part.dom_iff_mem.2 ⟨0, ?_⟩
    rw [haltOnZeroCode, Code.eval_comp, Code.eval_pair_left_right_zero, PFun.some_bind,
      Code.mem_eval_rfind']
    exact ⟨0, by simp, Or.inl ⟨rfl, rfl⟩⟩
  · simp only [encode_true, iff_true]
    intro hdom
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
    rw [haltOnZeroCode, Code.eval_comp, Code.eval_pair_left_right_zero, PFun.some_bind,
      Code.eval_rfind', Part.mem_map_iff] at hy
    obtain ⟨j, hj, -⟩ := hy
    have hspec := Nat.rfind_spec hj
    simp at hspec

/-- Every `Σ⁰₀(Z)` predicate is `Σ¹₁` relative to the indicator of `Z`. -/
private theorem isSigma11In_of_isSigma_zero {Z : Set ℕ} {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : ArithmeticalHierarchy.IsSigma Z 0 p) : IsSigma11In (Z.indicator 1) p := by
  obtain ⟨b, hb, hbp⟩ := ArithmeticalHierarchy.isSigma_zero_iff.1 hp
  have hb' : ComputableIn {Z.oracle}
      (fun n : ℕ => ((decode (α := α) n).map (fun a => encode (b a))).getD 0) :=
    Primrec.option_getD.computableIn.comp
      ((Primrec.decode.computableIn.option_map
        (Primrec.encode.computableIn.comp (hb.comp ComputableIn.snd))).pair (ComputableIn.const 0))
  obtain ⟨cb, hcb⟩ := Code.exists_code.1 hb'.recursiveIn
  obtain ⟨ce, hce⟩ := Code.exists_code_of_computable Primrec.nat_double.to_comp
  let evenQ : Code := .comp .oracle ce
  refine isSigma11In_iff.2 ⟨Code.comp haltOnZeroCode (cb.subst evenQ), fun a => ?_⟩
  have heval : ∀ x : ℕ → ℕ,
      Code.eval (join (Z.indicator 1) x : ℕ →. ℕ) (cb.subst evenQ) (encode a) =
        Part.some (encode (b a)) := fun x => by
    have heven : Code.eval (join (Z.indicator 1) x : ℕ →. ℕ) evenQ =
        ((Z.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) := funext fun k => by
      rw [Code.eval_comp_oracle (hce _ k), PFun.coe_val, PFun.coe_val, join_two_mul]
    rw [Code.eval_subst, heven, ← Z.oracle_eq_indicator, hcb]
    simp [encodek]
  constructor
  · intro ha
    refine ⟨fun _ => 0, ?_⟩
    rw [Code.eval_comp, heval, PFun.some_bind, not_dom_eval_haltOnZeroCode_iff]
    exact (hbp a).2 ha
  · rintro ⟨x, hx⟩
    rw [Code.eval_comp, heval, PFun.some_bind, not_dom_eval_haltOnZeroCode_iff] at hx
    exact (hbp a).1 hx

/-- Every `Σ⁰ₙ(Z)` predicate is `Δ¹₁` relative to the indicator of `Z`. -/
theorem ArithmeticalHierarchy.IsSigma.isDelta11In {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α]
    {p : α → Prop} (hp : ArithmeticalHierarchy.IsSigma Z n p) :
    IsDelta11In (Z.indicator 1) p := by
  induction n generalizing α with
  | zero =>
    exact isDelta11In_iff.2 ⟨isSigma11In_of_isSigma_zero hp,
      isPi11In_iff.2 (isSigma11In_of_isSigma_zero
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
  exact (isDelta11In_iff_isDelta11_of_computable hcomp).1 hp.isDelta11In

/-- Every lightface arithmetical `Π⁰ₙ` predicate is `Δ¹₁`. -/
theorem ArithmeticalHierarchy.IsPi.isDelta11 {n : ℕ} {α : Type*} [Primcodable α]
    {p : α → Prop} (hp : ArithmeticalHierarchy.IsPi ∅ n p) : IsDelta11 p :=
  isDelta11_not_iff.1
    (ArithmeticalHierarchy.IsSigma.isDelta11 (ArithmeticalHierarchy.isSigma_not_iff.2 hp))

end Arithmetical

end TauCeti
