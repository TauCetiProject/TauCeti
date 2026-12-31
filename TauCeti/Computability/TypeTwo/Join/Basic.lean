/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TypeTwo.Computable
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.TypeTwo.Uniform
import TauCeti.Data.PFun.Basic

/-!
# Program-level parity joins and reassociations

This file collects reusable oracle-program combinators for building and rearranging joined
Baire-space streams `TauCeti.TypeTwo.join`:

* `TauCeti.TypeTwo.exists_parityJoin_join`: stream-level total evaluation law for the parity-join
  combinator from `TauCeti.Oracle.Single.Code.exists_parityJoin`.
* `TauCeti.TypeTwo.exists_code_map_join_right`: uniform lift of a program `d` to the right
  coordinate of a join.
* `TauCeti.TypeTwo.exists_code_eval_join_assoc_left`: uniform program turning
  `join z (join y x)` into `join (join z y) x`.
* `TauCeti.TypeTwo.exists_code_eval_join_assoc_right`: uniform program turning
  `join (join z y) x` into `join z (join y x)`.
* `TauCeti.TypeTwo.type2Computable_join`, `TauCeti.TypeTwo.type2Computable_pair_even_odd`,
  `TauCeti.TypeTwo.type2Computable_join_unpair`: Type-2 computability of binary joins and the
  coordinatewise `Nat.pair`/unpair conversions.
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

/-- Lifting a program `d` to the right coordinate of a join: if `d` transforms `x` into `x'`,
then the lifted program transforms `join y x` into `join y x'` for every `y`. -/
theorem exists_code_map_join_right (d : Code) :
    ∃ Q : Code, ∀ {x x' : ℕ → ℕ},
      Code.eval (x : ℕ →. ℕ) d = (x' : ℕ →. ℕ) →
        ∀ y : ℕ → ℕ, Code.eval (join y x : ℕ →. ℕ) Q = (join y x' : ℕ →. ℕ) := by
  obtain ⟨evenQ, heven⟩ := exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  obtain ⟨J, -, hJ⟩ := exists_parityJoin_join
  refine ⟨J evenQ (d.subst oddQ), fun {x x'} hd y => hJ (heven y x) ?_⟩
  rw [Code.eval_subst, hodd, hd]

/-- One program reassociates `join z (join y x)` to `join (join z y) x`. -/
theorem exists_code_eval_join_assoc_left :
    ∃ e : Code, ∀ z y x : ℕ → ℕ,
      Code.eval (join z (join y x) : ℕ →. ℕ) e = (join (join z y) x : ℕ →. ℕ) := by
  obtain ⟨evenQ, heven⟩ := exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  obtain ⟨J, -, hJ⟩ := exists_parityJoin_join
  refine ⟨J (J evenQ (evenQ.subst oddQ)) (oddQ.subst oddQ), fun z y x => ?_⟩
  have hy : Code.eval (join z (join y x) : ℕ →. ℕ) (evenQ.subst oddQ) = (y : ℕ →. ℕ) := by
    rw [Code.eval_subst, hodd, heven]
  have hx : Code.eval (join z (join y x) : ℕ →. ℕ) (oddQ.subst oddQ) = (x : ℕ →. ℕ) := by
    rw [Code.eval_subst, hodd, hodd]
  exact hJ (hJ (heven z (join y x)) hy) hx

/-- One program reassociates `join (join z y) x` to `join z (join y x)`. -/
theorem exists_code_eval_join_assoc_right :
    ∃ e : Code, ∀ z y x : ℕ → ℕ,
      Code.eval (join (join z y) x : ℕ →. ℕ) e = (join z (join y x) : ℕ →. ℕ) := by
  obtain ⟨evenQ, heven⟩ := exists_code_eval_join_left
  obtain ⟨oddQ, hodd⟩ := exists_code_eval_join_right
  obtain ⟨J, -, hJ⟩ := exists_parityJoin_join
  refine ⟨J (evenQ.subst evenQ) (J (oddQ.subst evenQ) oddQ), fun z y x => ?_⟩
  have hz : Code.eval (join (join z y) x : ℕ →. ℕ) (evenQ.subst evenQ) = (z : ℕ →. ℕ) := by
    rw [Code.eval_subst, heven, heven]
  have hy : Code.eval (join (join z y) x : ℕ →. ℕ) (oddQ.subst evenQ) = (y : ℕ →. ℕ) := by
    rw [Code.eval_subst, heven, hodd]
  exact hJ hz (hJ hy (hodd (join z y) x))

/-- The pointwise join of two Type-2 computable maps is Type-2 computable. -/
theorem type2Computable_join {F G : (ℕ → ℕ) → ℕ → ℕ}
    (hF : Type2Computable F) (hG : Type2Computable G) :
    Type2Computable (fun x => join (F x) (G x)) := by
  obtain ⟨eF, hF⟩ := type2Computable_iff.1 hF
  obtain ⟨eG, hG⟩ := type2Computable_iff.1 hG
  obtain ⟨J, -, hJ⟩ := exists_parityJoin_join
  exact type2Computable_iff.2 ⟨J eF eG, fun x n => by
    have heF : Code.eval (x : ℕ →. ℕ) eF = (F x : ℕ →. ℕ) :=
      funext fun k => (hF x k).trans (PFun.coe_val _ k).symm
    have heG : Code.eval (x : ℕ →. ℕ) eG = (G x : ℕ →. ℕ) :=
      funext fun k => (hG x k).trans (PFun.coe_val _ k).symm
    rw [hJ heF heG, PFun.coe_val]⟩

/-- Pairing the even and odd addresses coordinatewise via `Nat.pair` is Type-2 computable. -/
theorem type2Computable_pair_even_odd :
    Type2Computable (fun z i => Nat.pair (z (2 * i)) (z (2 * i + 1))) :=
  uniformComputable_iff_type2Computable.1 <|
    ((uniformComputable_iff_type2Computable.2 type2Computable_even).pair
      (uniformComputable_iff_type2Computable.2 type2Computable_odd)).comp_computable
      Primrec₂.natPair.to_comp

/-- Unpairing a stream coordinatewise via `Nat.unpair` and joining the two components is Type-2
computable. -/
theorem type2Computable_join_unpair :
    Type2Computable (fun w => join (fun i => (w i).unpair.1) (fun i => (w i).unpair.2)) :=
  type2Computable_join
    (uniformComputable_iff_type2Computable.1 <|
      (uniformComputable_iff_type2Computable.2 type2Computable_id).comp_computable
        (g := fun n : ℕ => n.unpair.1) (Computable.fst.comp Computable.unpair))
    (uniformComputable_iff_type2Computable.1 <|
      (uniformComputable_iff_type2Computable.2 type2Computable_id).comp_computable
        (g := fun n : ℕ => n.unpair.2) (Computable.snd.comp Computable.unpair))

end TauCeti.TypeTwo

namespace Computable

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
