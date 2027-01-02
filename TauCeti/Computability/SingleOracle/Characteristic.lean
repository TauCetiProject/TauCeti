/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Join
public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.SingleOracle.Combinators
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.Logic.Encodable.Basic

/-!
# Characteristic-oracle computation

This file defines `TauCeti.Oracle.Single.ComputesCharFun O Φ Y`, stating that the single-oracle
program `Φ` computes the characteristic oracle `Y.oracle` relative to the partial oracle `O`. It
provides the basic combinators for constructing and composing such computations: the identity
instruction `Code.oracle`, query substitution, uniform preimages under computable functions,
projection from and construction of parity joins, and uniform bounded-use decision compilers for
encoded subsets of `Primcodable` types.

## Main definitions

* `TauCeti.Oracle.Single.ComputesCharFun`: a single-oracle program computes a set's characteristic
  oracle relative to an oracle.

## Main results

* `TauCeti.Oracle.Single.computesCharFun_oracle`: `Code.oracle` computes any set relative to its
  own oracle.
* `TauCeti.Oracle.Single.ComputesCharFun.subst`: composition via query substitution.
* `TauCeti.Oracle.Single.ComputesCharFun.turingReducible`: sets computed by a program reduce to
  the oracle.
* `TauCeti.Oracle.Single.ComputesCharFun.unique`: a program relative to a fixed oracle computes at
  most one set.
* `TauCeti.Oracle.Single.ComputesCharFun.mem_iff_one_mem_eval`,
  `TauCeti.Oracle.Single.ComputesCharFun.mem_iff_exists_evaln_setAnswers`: membership in a computed
  set characterized via output `1` of evaluation and bounded runs against `Code.setAnswers`.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_preimage`: uniform computation of computable
  preimages.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_join_left`,
  `TauCeti.Oracle.Single.exists_code_computesCharFun_join_right`,
  `TauCeti.Oracle.Single.exists_code_computesCharFun_join`: uniform projections from and
  construction of parity joins.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_image_encode`: uniform computation of
  encoded subsets decided by a computable test with a computable oracle-use bound.
-/

public section

namespace TauCeti.Oracle.Single

/-- The single-oracle program `Φ` computes the characteristic oracle of `Y` relative to `O`. -/
def ComputesCharFun (O : ℕ →. ℕ) (Φ : Code) (Y : Set ℕ) : Prop :=
  Code.eval O Φ = Y.oracle

/-- Unfolding characterization of `ComputesCharFun`. -/
theorem computesCharFun_iff {O : ℕ →. ℕ} {Φ : Code} {Y : Set ℕ} :
    ComputesCharFun O Φ Y ↔ Code.eval O Φ = Y.oracle :=
  Iff.rfl

/-- The `oracle` instruction computes any set relative to its own oracle. -/
@[simp]
theorem computesCharFun_oracle (X : Set ℕ) : ComputesCharFun X.oracle Code.oracle X :=
  Code.eval_oracle

/-- Composition of characteristic-oracle computations via query substitution. -/
theorem ComputesCharFun.subst {O : ℕ →. ℕ} {Φ Ψ : Code} {X Y : Set ℕ}
    (hΦ : ComputesCharFun O Φ X) (hΨ : ComputesCharFun X.oracle Ψ Y) :
    ComputesCharFun O (Ψ.subst Φ) Y := by
  rw [computesCharFun_iff, Code.eval_subst, hΦ, hΨ]

/-- A set computed by a single-oracle program relative to `O` is Turing reducible to `O`. -/
theorem ComputesCharFun.turingReducible {O : ℕ →. ℕ} {Φ : Code} {Y : Set ℕ}
    (h : ComputesCharFun O Φ Y) : TuringReducible Y.oracle O :=
  Code.turingReducible_iff_exists_code.2 ⟨Φ, h⟩

/-- A program relative to a fixed oracle computes at most one set. -/
theorem ComputesCharFun.unique {O : ℕ →. ℕ} {Φ : Code} {X Y : Set ℕ}
    (hX : ComputesCharFun O Φ X) (hY : ComputesCharFun O Φ Y) : X = Y :=
  Set.oracle_injective (hX.symm.trans hY)

/-- When `Φ` computes the characteristic oracle of `X` relative to `O`, membership `n ∈ X` is
equivalent to `1` being the value of `Φ` on `n` relative to `O`. -/
theorem ComputesCharFun.mem_iff_one_mem_eval {O : ℕ →. ℕ} {Φ : Code} {X : Set ℕ} {n : ℕ}
    (h : ComputesCharFun O Φ X) : n ∈ X ↔ 1 ∈ Code.eval O Φ n := by
  rw [computesCharFun_iff.1 h, Set.oracle_apply, Part.mem_some_iff]
  by_cases hn : n ∈ X <;> simp [hn]

/-- When `Φ` computes the characteristic oracle of `X` relative to a set oracle `A`, membership
`n ∈ X` is equivalent to the existence of a bounded run of `Φ` against `Code.setAnswers A` on
`n` outputting `1`. -/
theorem ComputesCharFun.mem_iff_exists_evaln_setAnswers {A X : Set ℕ} {Φ : Code} {n : ℕ}
    (h : ComputesCharFun A.oracle Φ X) :
    n ∈ X ↔ ∃ k d, Code.evaln (Code.setAnswers A) k Φ n = some d ∧ d.output = 1 := by
  rw [h.mem_iff_one_mem_eval,
    Code.mem_eval_iff_exists_evaln (O := A.oracle) (σ := Code.setAnswers A)
      (by simp [eq_comm])]

/-- For any computable function `f : ℕ → ℕ`, there is a single program uniformly computing the
preimage `f ⁻¹' A` relative to any set oracle `A`. -/
theorem exists_code_computesCharFun_preimage {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Code, ∀ A : Set ℕ, ComputesCharFun A.oracle c (f ⁻¹' A) := by
  obtain ⟨d, hd⟩ := Code.exists_code_of_computable hf
  refine ⟨.comp .oracle d, fun A => funext fun n => ?_⟩
  rw [Code.eval_comp_oracle (hd _ n), Set.oracle_apply, Set.oracle_apply,
    ← Set.indicator_comp_right, Pi.one_comp]

/-- There is a single program extracting the left component from any parity join `A ⊕ B`. -/
theorem exists_code_computesCharFun_join_left :
    ∃ c : Code, ∀ A B : Set ℕ, ComputesCharFun (A.join B).oracle c A := by
  obtain ⟨c, hc⟩ := exists_code_computesCharFun_preimage Primrec.nat_double.to_comp
  refine ⟨c, fun A B => ?_⟩
  have h := hc (A.join B)
  rwa [show (fun n => 2 * n) ⁻¹' (A.join B) = A from Set.ext fun _ => Set.two_mul_mem_join] at h

/-- There is a single program extracting the right component from any parity join `A ⊕ B`. -/
theorem exists_code_computesCharFun_join_right :
    ∃ c : Code, ∀ A B : Set ℕ, ComputesCharFun (A.join B).oracle c B := by
  obtain ⟨c, hc⟩ := exists_code_computesCharFun_preimage Primrec.nat_double_succ.to_comp
  refine ⟨c, fun A B => ?_⟩
  have h := hc (A.join B)
  rwa [show (fun n => 2 * n + 1) ⁻¹' (A.join B) = B from
    Set.ext fun _ => Set.two_mul_add_one_mem_join] at h

/-- There is a uniform program combinator computing the parity join `A ⊕ B` from programs
computing `A` and `B` relative to the same oracle. -/
theorem exists_code_computesCharFun_join :
    ∃ f : Code → Code → Code,
      ∀ (O : ℕ →. ℕ) (c₁ c₂ : Code) (A B : Set ℕ),
        ComputesCharFun O c₁ A → ComputesCharFun O c₂ B →
          ComputesCharFun O (f c₁ c₂) (A.join B) := by
  obtain ⟨J, -, hJ⟩ := Code.exists_parityJoin
  classical
  refine ⟨J, fun O c₁ c₂ A B h₁ h₂ => funext fun n => ?_⟩
  have he₁ : Code.eval O c₁ (n / 2) = Part.some (A.indicator 1 (n / 2)) := by
    rw [h₁, Set.oracle_apply]
  have he₂ : Code.eval O c₂ (n / 2) = Part.some (B.indicator 1 (n / 2)) := by
    rw [h₂, Set.oracle_apply]
  rw [hJ n he₁ he₂, Set.oracle_apply, Part.some_inj]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    simp [hn, Set.indicator_apply, Set.mem_join]

/-- If membership in `S A : Set α` is decided by a computable test `t` inspecting only the first
`b x` values of `A.indicator 1`, for a computable bound `b`, then a single oracle program
uniformly computes the characteristic function of `Encodable.encode '' S A` from `A.oracle`. -/
theorem exists_code_computesCharFun_image_encode {α : Type*} [Primcodable α]
    {S : Set ℕ → Set α} {b : α → ℕ} {t : α → List ℕ → Bool}
    (hb : Computable b) (ht : Computable₂ t)
    (hiff : ∀ (A : Set ℕ) (x : α),
      t x ((List.range (b x)).map (A.indicator 1)) = true ↔ x ∈ S A) :
    ∃ Φ : Code, ∀ A : Set ℕ,
      ComputesCharFun A.oracle Φ (Encodable.encode '' S A) := by
  let bn : ℕ → ℕ := fun n => (Encodable.decode₂ α n).elim 0 b
  let g : ℕ → List ℕ → ℕ := fun n l =>
    ((Encodable.decode₂ α n).elim false fun x => t x l).toNat
  have hbn : Computable bn :=
    (Computable.option_casesOn Primrec.decode₂.to_comp (Computable.const 0)
      (hb.comp Computable.snd).to₂).of_eq fun n => by
      cases hd : Encodable.decode₂ α n <;> simp [bn, hd]
  have hg : Computable₂ g :=
    (Primrec.bool_toNat.to_comp.comp <|
      Computable.option_casesOn (Primrec.decode₂.to_comp.comp Computable.fst)
        (Computable.const false)
        (ht.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂).of_eq fun ⟨n, l⟩ => by
      cases hd : Encodable.decode₂ α n <;> simp [g, hd]
  obtain ⟨Φ, hΦ⟩ := Code.exists_code_answers_apply_bound hbn hg
  refine ⟨Φ, fun A => computesCharFun_iff.2 (funext fun n => ?_)⟩
  classical
  have hΦn : Code.eval ((A.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) Φ n =
      Part.some (g n ((List.range (bn n)).map (A.indicator 1))) := by
    have := hΦ ((A.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) (A.indicator 1) n fun _ _ => by simp
    rwa [Encodable.encode_nat, Encodable.encode_nat] at this
  have hval : ((Encodable.decode₂ α n).elim false fun x =>
      t x ((List.range (bn n)).map (A.indicator 1))) =
      ((Encodable.decode₂ α n).map fun x =>
        t x ((List.range (b x)).map (A.indicator 1))).getD false := by
    cases hd : Encodable.decode₂ α n <;> simp [bn, hd]
  have hmem : ((Encodable.decode₂ α n).map fun x =>
      t x ((List.range (b x)).map (A.indicator 1))).getD false = true ↔
      n ∈ Encodable.encode '' S A := by
    simp only [Encodable.getD_map_decode₂_eq_iff (by decide : true ≠ false), hiff A,
      Set.mem_image]
  rw [Set.oracle_eq_indicator A, hΦn, Set.oracle_apply, Set.indicator_apply, Part.some_inj]
  simp only [g, hval]
  cases hc : ((Encodable.decode₂ α n).map fun x =>
      t x ((List.range (b x)).map (A.indicator 1))).getD false <;> simp [← hmem, hc]

end TauCeti.Oracle.Single
