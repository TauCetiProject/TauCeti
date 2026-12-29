/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Join
public import TauCeti.Computability.Jump.Basic
public import TauCeti.Computability.SingleOracle.Combinators
public import TauCeti.Computability.SingleOracle.Substitution.Basic
import TauCeti.Computability.Partrec.Search
import TauCeti.Computability.Primrec.Basic
import TauCeti.Computability.SingleOracle.Staged.Search
import TauCeti.Data.PFun.Basic

/-!
# Characteristic-oracle computation

This file defines `TauCeti.Oracle.Single.ComputesCharFun O Φ Y`, stating that the single-oracle
program `Φ` computes the characteristic oracle `Y.oracle` relative to the partial oracle `O`. It
provides the basic combinators for constructing and composing such computations: the identity
instruction `Code.oracle`, query substitution, uniform preimages under computable functions, and
projection from and construction of parity joins.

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
* `TauCeti.Oracle.Single.ComputesCharFun.compl`: complementation via `Code.boolNot`.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_const`: an oracle-independent program for any
  computable set.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_answers_pred`: uniform computation of a
  bounded primitive-recursive predicate on the oracle prefix.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_rfindOpt_answers`: uniform computation via
  least-stage search over primitive-recursive optional Boolean tables on oracle prefixes.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_jump_exists_answers`: uniform computation from
  `A.jump` of an existential primitive-recursive predicate on prefixes of `A`.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_preimage`: uniform computation of computable
  preimages.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_join_left`,
  `TauCeti.Oracle.Single.exists_code_computesCharFun_join_right`,
  `TauCeti.Oracle.Single.exists_code_computesCharFun_join`: uniform projections from and
  construction of parity joins.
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

/-- Negating a program that computes `Y` with `Code.boolNot` computes the complement `Yᶜ`. -/
theorem ComputesCharFun.compl {O : ℕ →. ℕ} {Φ : Code} {Y : Set ℕ}
    (h : ComputesCharFun O Φ Y) : ComputesCharFun O Φ.boolNot Yᶜ := by
  classical
  funext n
  have hmem : Encodable.encode (decide (n ∈ Y)) ∈ Code.eval O Φ n := by
    rw [h, Set.oracle_apply]
    by_cases hn : n ∈ Y <;> simp [hn]
  rw [Code.eval_boolNot O Φ n (decide (n ∈ Y)) hmem, Set.oracle_apply]
  by_cases hn : n ∈ Y <;> simp [hn]

/-- Every computable set is computed by a single program relative to every partial oracle. -/
theorem exists_code_computesCharFun_const {A : Set ℕ} (hA : ComputablePred (· ∈ A)) :
    ∃ c : Code, ∀ O : ℕ →. ℕ, ComputesCharFun O c A := by
  classical
  obtain ⟨c, hc⟩ := Code.exists_code_of_computable
    (g := fun n : ℕ => bif decide (n ∈ A) then 1 else 0)
    (Computable.cond hA.decide (Computable.const 1) (Computable.const 0))
  refine ⟨c, fun O => funext fun n => ?_⟩
  rw [hc O n, Set.oracle_apply]
  by_cases hn : n ∈ A <;> simp [hn]

/-- Uniform characteristic-oracle computation of a primitive-recursive predicate depending on the
input `n` and a primitive-recursively bounded prefix of the set oracle. -/
theorem exists_code_computesCharFun_answers_pred {b : ℕ → ℕ} (hb : Primrec b)
    {p : ℕ × List ℕ → Bool} (hp : Primrec p) :
    ∃ c : Code, ∀ A : Set ℕ,
      ComputesCharFun A.oracle c {n | p (n, (List.range (b n)).map (A.indicator 1)) = true} := by
  classical
  obtain ⟨ca, hca⟩ := Code.exists_code_answers_apply
    (g := fun q : ℕ × ℕ × List ℕ => (p (q.1, q.2.2)).toNat)
    (Primrec.bool_toNat.comp (hp.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))))
  obtain ⟨cb, hcb⟩ := Code.exists_code_of_computable (g := fun n => Nat.pair n (b n))
    (Primrec₂.natPair.comp Primrec.id hb).to_comp
  refine ⟨.comp ca cb, fun A => funext fun n => ?_⟩
  rw [Set.oracle_eq_indicator A, Code.eval_comp, hcb, PFun.some_bind, hca, Set.oracle_apply]
  cases hpval : p (n, (List.range (b n)).map (A.indicator 1)) <;>
    simp [hpval]

/-- Uniform characteristic-oracle computation via least-stage search over a primitive-recursive
table of optional Booleans depending on `(n, k)` and the oracle prefix of length `k`. -/
theorem exists_code_computesCharFun_rfindOpt_answers {g : ℕ × ℕ × List ℕ → Option Bool}
    (hg : Primrec g) :
    ∃ c : Code, ∀ (A Y : Set ℕ),
      (∀ n, (∃ k b, g (n, k, (List.range k).map (A.indicator 1)) = some b) ∧
        ∀ k b, g (n, k, (List.range k).map (A.indicator 1)) = some b → (b = true ↔ n ∈ Y)) →
      ComputesCharFun A.oracle c Y := by
  classical
  obtain ⟨c, hc⟩ := Code.exists_code_rfindOpt_answers (g := fun q => (g q).map Bool.toNat)
    (Primrec.option_map hg (Primrec.bool_toNat.comp Primrec.snd))
  refine ⟨c, fun A Y hY => funext fun n => ?_⟩
  rw [Set.oracle_eq_indicator A, hc, Set.oracle_apply]
  obtain ⟨⟨k₀, b₀, hk₀⟩, hsound⟩ := hY n
  have hex : ∃ k, (g (n, k, (List.range k).map (A.indicator 1))).isSome :=
    ⟨k₀, by simp [hk₀]⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
  have hmem : Y.indicator 1 n ∈
      Nat.rfindOpt fun m => (g (n, m, (List.range m).map (A.indicator 1))).map Bool.toNat := by
    refine Nat.mem_rfindOpt_iff.2 ⟨Nat.find hex, ?_, fun m hm => ?_⟩
    · rw [hb, Option.map_some]
      congr 1
      have hiff := hsound (Nat.find hex) b hb
      by_cases hn : n ∈ Y <;> cases b <;> simp_all
    · have hfalse := Nat.find_min hex hm
      cases hgm : g (n, m, (List.range m).map (A.indicator 1)) <;> simp_all
  exact Part.eq_some_iff.2 hmem

/-- For any computable function `f : ℕ → ℕ`, there is a single program uniformly computing the
preimage `f ⁻¹' A` relative to any set oracle `A`. -/
theorem exists_code_computesCharFun_preimage {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Code, ∀ A : Set ℕ, ComputesCharFun A.oracle c (f ⁻¹' A) := by
  obtain ⟨d, hd⟩ := Code.exists_code_of_computable hf
  refine ⟨.comp .oracle d, fun A => funext fun n => ?_⟩
  rw [Code.eval_comp_oracle (hd _ n), Set.oracle_apply, Set.oracle_apply,
    ← Set.indicator_comp_right, Pi.one_comp]

/-- Uniform computation from the Turing jump `A.jump` of any set defined by an existential
primitive-recursive predicate over finite prefixes of `A`. -/
theorem exists_code_computesCharFun_jump_exists_answers {p : ℕ × ℕ × List ℕ → Bool}
    (hp : Primrec p) :
    ∃ c : Code, ∀ A : Set ℕ,
      ComputesCharFun A.jump.oracle c
        {n | ∃ k, p (n, k, (List.range k).map (A.indicator 1)) = true} := by
  classical
  obtain ⟨c₀, hc₀⟩ := Code.exists_code_dom_iff_exists_answers hp
  obtain ⟨d, hd⟩ := exists_code_computesCharFun_preimage (f := c₀.haltingIndex)
    (Code.primrec₂_haltingIndex.comp (Primrec.const c₀) Primrec.id).to_comp
  refine ⟨d, fun A => ?_⟩
  have hpre : c₀.haltingIndex ⁻¹' A.jump =
      {n | ∃ k, p (n, k, (List.range k).map (A.indicator 1)) = true} := by
    ext n
    simp only [Set.mem_preimage, Set.mem_jump, Code.ofNat_haltingIndex, Code.eval_fixInput,
      Set.mem_ofPred_eq, Set.oracle_eq_indicator A, hc₀]
  simpa only [hpre] using hd A.jump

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

end TauCeti.Oracle.Single
