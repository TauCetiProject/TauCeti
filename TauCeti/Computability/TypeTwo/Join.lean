/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TypeTwo.Computable
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.SingleOracle.Substitution.Basic

/-!
# Program-level join projections, parity joins, and address reindexings

This file collects reusable oracle-program combinators and address-reindexing maps for manipulating
joined Baire-space streams `TauCeti.TypeTwo.join`:

* `TauCeti.TypeTwo.exists_parityJoin_join`: stream-level total evaluation law for the parity-join
  combinator from `TauCeti.Oracle.Single.Code.exists_parityJoin`.
* `TauCeti.TypeTwo.exists_code_eval_join_left`, `TauCeti.TypeTwo.exists_code_eval_join_right`:
  uniform programs projecting the left and right components of a join.
* `TauCeti.TypeTwo.rightAddr`: lifts an index map `f : ℕ → ℕ` to the right coordinate of a join,
  together with `join_comp_rightAddr` and computability/primitive-recursiveness lemmas.
* `TauCeti.TypeTwo.reassocRightAddr`, `TauCeti.TypeTwo.reassocLeftAddr`: primitive-recursive
  address maps reassociating `join (join z y) x` and `join z (join y x)`.
* `Computable.exists_code_join_left`, `TuringReducible.exists_code_map_join_left`: programs
  joining a computable stream on the left or mapping the left coordinate along a Turing reduction.
-/

public section

open TauCeti.Oracle.Single

namespace TauCeti.TypeTwo

/-- A primitive recursive combinator `J` forming the parity join of two total stream programs:
whenever `c₁` computes `a` and `c₂` computes `b` relative to `O`, `J c₁ c₂` computes `join a b`. -/
theorem exists_parityJoin_join :
    ∃ J : Code → Code → Code, Primrec₂ J ∧
      ∀ {O : ℕ →. ℕ} {c₁ c₂ : Code} {a b : ℕ → ℕ},
        Code.eval O c₁ = (a : ℕ →. ℕ) → Code.eval O c₂ = (b : ℕ →. ℕ) →
          Code.eval O (J c₁ c₂) = (join a b : ℕ →. ℕ) := by
  obtain ⟨J, hJpr, hJ⟩ := Code.exists_parityJoin
  refine ⟨J, hJpr, fun {O c₁ c₂ a b} h₁ h₂ => funext fun n => ?_⟩
  have ha : Code.eval O c₁ (n / 2) = Part.some (a (n / 2)) :=
    (congrFun h₁ (n / 2)).trans (PFun.coe_val a (n / 2))
  have hb : Code.eval O c₂ (n / 2) = Part.some (b (n / 2)) :=
    (congrFun h₂ (n / 2)).trans (PFun.coe_val b (n / 2))
  rw [hJ n ha hb, PFun.coe_val, join_apply]

/-- One program projects the left stream `a` out of every join `join a x`. -/
theorem exists_code_eval_join_left :
    ∃ e : Code, ∀ a x : ℕ → ℕ, Code.eval (join a x : ℕ →. ℕ) e = (a : ℕ →. ℕ) := by
  obtain ⟨e, he⟩ := exists_forall_computesIn_const
  exact ⟨e, fun a x => funext fun n => (computesIn_iff.1 (he a) x n).trans (PFun.coe_val a n).symm⟩

/-- One program projects the right stream `x` out of every join `join p x`. -/
theorem exists_code_eval_join_right :
    ∃ e : Code, ∀ p x : ℕ → ℕ, Code.eval (join p x : ℕ →. ℕ) e = (x : ℕ →. ℕ) := by
  obtain ⟨e, he⟩ := exists_forall_computesIn_id
  exact ⟨e, fun p x => funext fun n => (computesIn_iff.1 (he p) x n).trans (PFun.coe_val x n).symm⟩

/-- Lift an index map `f : ℕ → ℕ` to act on the right coordinate of `join y x`, fixing even
addresses. -/
def rightAddr (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then n else 2 * f (n / 2) + 1

/-- Unfolding equation for `rightAddr`. -/
theorem rightAddr_def (f : ℕ → ℕ) (n : ℕ) :
    rightAddr f n = if n % 2 = 0 then n else 2 * f (n / 2) + 1 :=
  (rfl)

/-- `rightAddr` fixes even addresses. -/
@[simp]
theorem rightAddr_two_mul (f : ℕ → ℕ) (k : ℕ) : rightAddr f (2 * k) = 2 * k := by
  simp [rightAddr]

/-- On odd addresses, `rightAddr f` applies `f` to the right-coordinate index. -/
@[simp]
theorem rightAddr_two_mul_add_one (f : ℕ → ℕ) (k : ℕ) :
    rightAddr f (2 * k + 1) = 2 * f k + 1 := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [rightAddr, hdiv]

/-- Pulling back `join y x` along `rightAddr f` yields `join y (x ∘ f)`. -/
theorem join_comp_rightAddr (y x f : ℕ → ℕ) :
    join y x ∘ rightAddr f = join y (x ∘ f) := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp

/-- Reassociate addresses from `join (join z y) x` to `join z (join y x)`. -/
def reassocRightAddr (n : ℕ) : ℕ :=
  if n % 2 = 0 then
    if (n / 2) % 2 = 0 then 2 * (n / 4) else 2 * (2 * (n / 4)) + 1
  else 2 * (2 * (n / 2) + 1) + 1

/-- Pulling back `join z (join y x)` along `reassocRightAddr` yields `join (join z y) x`. -/
theorem join_comp_reassocRightAddr (z y x : ℕ → ℕ) :
    join z (join y x) ∘ reassocRightAddr = join (join z y) x := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · have h1 : (2 * (2 * m)) % 2 = 0 := by omega
      have h3 : 2 * (2 * m) / 4 = m := by omega
      simp [reassocRightAddr, h1, h3]
    · have h1 : (2 * (2 * m + 1)) % 2 = 0 := by omega
      have h3 : 2 * (2 * m + 1) / 4 = m := by omega
      simp [reassocRightAddr, h1, h3]
  · have h2 : (2 * k + 1) / 2 = k := by omega
    simp [reassocRightAddr, h2]

/-- `reassocRightAddr` is primitive recursive. -/
theorem primrec_reassocRightAddr : Primrec reassocRightAddr := by
  open Primrec in
  exact ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0))
    (ite (Primrec.eq.comp (nat_mod.comp (nat_div.comp .id (const 2)) (const 2)) (const 0))
      (nat_mul.comp (const 2) (nat_div.comp .id (const 4)))
      (nat_add.comp (nat_mul.comp (const 2)
        (nat_mul.comp (const 2) (nat_div.comp .id (const 4)))) (const 1)))
    (nat_add.comp (nat_mul.comp (const 2)
      (nat_add.comp (nat_mul.comp (const 2) (nat_div.comp .id (const 2))) (const 1))) (const 1))

/-- Reassociate addresses from `join z (join y x)` to `join (join z y) x`. -/
def reassocLeftAddr (n : ℕ) : ℕ :=
  if n % 2 = 0 then 4 * (n / 2)
  else if (n / 2) % 2 = 0 then 4 * (n / 4) + 2 else 2 * (n / 4) + 1

/-- Pulling back `join (join z y) x` along `reassocLeftAddr` yields `join z (join y x)`. -/
theorem join_comp_reassocLeftAddr (z y x : ℕ → ℕ) :
    join (join z y) x ∘ reassocLeftAddr = join z (join y x) := by
  funext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 : (2 * k) % 2 = 0 := by omega
    have h4 : 4 * (2 * k / 2) = 2 * (2 * k) := by omega
    rw [Function.comp_apply, reassocLeftAddr, ite_eq_left h1, h4, join_two_mul, join_two_mul,
      join_two_mul]
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · have h2 : ((2 * (2 * m) + 1) / 2) % 2 = 0 := by omega
      have h3 : (2 * (2 * m) + 1) / 4 = m := by omega
      have h4 : 4 * m + 2 = 2 * (2 * m + 1) := by omega
      simp [reassocLeftAddr, h2, h3, h4]
    · have h2 : ((2 * (2 * m + 1) + 1) / 2) % 2 ≠ 0 := by omega
      have h3 : (2 * (2 * m + 1) + 1) / 4 = m := by omega
      simp [reassocLeftAddr, h2, h3]

/-- `reassocLeftAddr` is primitive recursive. -/
theorem primrec_reassocLeftAddr : Primrec reassocLeftAddr := by
  open Primrec in
  exact ite (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0))
    (nat_mul.comp (const 4) (nat_div.comp .id (const 2)))
    (ite (Primrec.eq.comp (nat_mod.comp (nat_div.comp .id (const 2)) (const 2)) (const 0))
      (nat_add.comp (nat_mul.comp (const 4) (nat_div.comp .id (const 4))) (const 2))
      (nat_add.comp (nat_mul.comp (const 2) (nat_div.comp .id (const 4))) (const 1)))

end TauCeti.TypeTwo

namespace Primrec₂

/-- Parameterized right-coordinate address lifting preserves binary primitive recursiveness. -/
theorem rightAddr {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun a n => TauCeti.TypeTwo.rightAddr (f a) n := by
  open Primrec in
  exact (ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0)) snd
    (nat_add.comp (nat_mul.comp (const 2)
      (hf.comp fst (nat_div.comp snd (const 2)))) (const 1))).to₂

end Primrec₂

namespace Primrec

/-- Right-coordinate address lifting preserves primitive recursiveness. -/
theorem rightAddr {f : ℕ → ℕ} (hf : Primrec f) : Primrec (TauCeti.TypeTwo.rightAddr f) := by
  have h : Primrec₂ fun (_ : Unit) n => f n := hf.comp snd
  exact h.rightAddr.comp (const ()) .id

end Primrec

namespace Computable

/-- Right-coordinate address lifting preserves computability. -/
theorem rightAddr {f : ℕ → ℕ} (hf : Computable f) : Computable (TauCeti.TypeTwo.rightAddr f) := by
  have hpred : Computable fun n : ℕ => decide (n % 2 = 0) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 0)).decide.to_comp
  have hodd : Computable fun n : ℕ => 2 * f (n / 2) + 1 :=
    Computable.succ.comp (Primrec.nat_mul.to_comp.comp (.const 2)
      (hf.comp (Primrec.nat_div.to_comp.comp .id (.const 2))))
  exact (Computable.cond hpred .id hodd).of_eq fun n => by
    by_cases h : n % 2 = 0 <;> simp [TauCeti.TypeTwo.rightAddr, h]

/-- A program computing `join z x` from `x` when `z` is computable. -/
theorem exists_code_join_left {z : ℕ → ℕ} (hz : Computable z) :
    ∃ Q : Code, ∀ x : ℕ → ℕ, Code.eval (x : ℕ →. ℕ) Q = (TauCeti.TypeTwo.join z x : ℕ →. ℕ) := by
  obtain ⟨cz, hcz⟩ := Code.exists_code_of_computable hz
  obtain ⟨J, -, hJ⟩ := TauCeti.TypeTwo.exists_parityJoin_join
  refine ⟨J cz .oracle, fun x => hJ ?_ Code.eval_oracle⟩
  exact funext fun k => (hcz (x : ℕ →. ℕ) k).trans (PFun.coe_val z k).symm

end Computable

namespace TuringReducible

/-- From a Turing reduction `z₁ ≤ᵀ z₂`, build a program turning `join z₂ w` into `join z₁ w`
for every stream `w`. -/
theorem exists_code_map_join_left {z₁ z₂ : ℕ → ℕ}
    (h : TuringReducible (z₁ : ℕ →. ℕ) (z₂ : ℕ →. ℕ)) :
    ∃ Q : Code, ∀ w : ℕ → ℕ,
      Code.eval (TauCeti.TypeTwo.join z₂ w : ℕ →. ℕ) Q = (TauCeti.TypeTwo.join z₁ w : ℕ →. ℕ) := by
  obtain ⟨dz, hdz⟩ := Code.turingReducible_iff_exists_code.1 h
  obtain ⟨evenQ, heven⟩ := TauCeti.TypeTwo.exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := TauCeti.TypeTwo.exists_code_eval_join_right
  obtain ⟨J, -, hJ⟩ := TauCeti.TypeTwo.exists_parityJoin_join
  refine ⟨J (dz.subst evenQ) oddQ, fun w => hJ ?_ (hodd z₂ w)⟩
  rw [Code.eval_subst, heven, hdz]

end TuringReducible
