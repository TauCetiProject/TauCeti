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
import Mathlib.Algebra.GroupWithZero.Indicator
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
  computably bounded primitive-recursive predicate on the oracle prefix.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_of_total_sound_answers`: uniform computation
  from a total, sound primitive-recursive optional Boolean stage table on oracle prefixes.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_jump_exists_answers`: uniform computation from
  `A.jump` of an existential primitive-recursive predicate on prefixes of `A`.
* `TauCeti.Oracle.Single.getElem?_map_range_indicator_eq_some_one_iff`,
  `TauCeti.Oracle.Single.find?_range_map_indicator_eq_some_iff`: membership and unique-entry search
  characterizations for finite oracle indicator prefixes.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_preimage`: uniform computation of computable
  preimages.
* `TauCeti.Oracle.Single.exists_code_computesCharFun_join_left`,
  `TauCeti.Oracle.Single.exists_code_computesCharFun_join_right`,
  `TauCeti.Oracle.Single.exists_code_computesCharFun_join`,
  `TauCeti.Oracle.Single.exists_code_computesCharFun_join_map`,
  `TauCeti.Oracle.Single.exists_code_computesCharFun_join_assoc`,
  `TauCeti.Oracle.Single.exists_code_computesCharFun_join_assoc_symm`: uniform projections,
  construction, componentwise mapping, and reassociation of parity joins.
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
    ∃ c : Code, ∀ O : ℕ →. ℕ, ComputesCharFun O c A :=
  Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.1 ((Set.partrec_oracle_iff A).2 hA))

/-- Uniform characteristic-oracle computation of a primitive-recursive predicate depending on the
input `n` and a computably bounded prefix of the set oracle. -/
theorem exists_code_computesCharFun_answers_pred {b : ℕ → ℕ} (hb : Computable b)
    {p : ℕ × List ℕ → Bool} (hp : Primrec p) :
    ∃ c : Code, ∀ A : Set ℕ,
      ComputesCharFun A.oracle c {n | p (n, (List.range (b n)).map (A.indicator 1)) = true} := by
  classical
  obtain ⟨ca, hca⟩ := Code.exists_code_answers_apply
    (g := fun q : ℕ × ℕ × List ℕ => (p (q.1, q.2.2)).toNat)
    (Primrec.bool_toNat.comp (hp.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))))
  obtain ⟨cb, hcb⟩ := Code.exists_code_of_computable (g := fun n => Nat.pair n (b n))
    (Primrec₂.natPair.to_comp.comp Computable.id hb)
  refine ⟨.comp ca cb, fun A => funext fun n => ?_⟩
  rw [Set.oracle_eq_indicator A, Code.eval_comp, hcb, PFun.some_bind, hca, Set.oracle_apply]
  cases hpval : p (n, (List.range (b n)).map (A.indicator 1)) <;>
    simp [hpval]

/-- Uniform characteristic-oracle computation from a primitive-recursive optional Boolean stage
table that, for every input `n`, produces a value at some stage and agrees with `Y` at every stage
where it produces a value. -/
theorem exists_code_computesCharFun_of_total_sound_answers {g : ℕ × ℕ × List ℕ → Option Bool}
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

/-- Entry `m` of the length-`k` indicator prefix of `A` equals `some 1` exactly when `m < k` and
`m ∈ A`. -/
theorem getElem?_map_range_indicator_eq_some_one_iff {A : Set ℕ} {k m : ℕ} :
    ((List.range k).map (A.indicator 1))[m]? = some 1 ↔ m < k ∧ m ∈ A := by
  classical
  by_cases hm : m < k
  · simp [hm, Set.indicator_eq_one_iff_mem ℕ]
  · rw [List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; omega)]
    simp [hm]

/-- Bounded search over `List.range m` for an address `a j` belonging to `A` returns `some v`
exactly when `v` equals the unique positive witness `t`, with `a t < k` and `t < m`. -/
theorem find?_range_map_indicator_eq_some_iff {A : Set ℕ} {a : ℕ → ℕ} {t m k v : ℕ}
    (ha : ∀ j, a j ∈ A ↔ j = t) :
    ((List.range m).find? fun j =>
        decide (((List.range k).map (A.indicator 1))[a j]? = some 1)) = some v ↔
      v = t ∧ a t < k ∧ t < m := by
  classical
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hsat, idx, hidx, hget, -⟩
    have hv : idx = v := by simpa [List.getElem_range] using hget
    rw [List.length_range] at hidx
    simp only [decide_eq_true_eq, getElem?_map_range_indicator_eq_some_one_iff, ha] at hsat
    obtain ⟨hlt, rfl⟩ := hsat
    exact ⟨rfl, hlt, hv ▸ hidx⟩
  · rintro ⟨rfl, hat, htm⟩
    refine ⟨?_, v, by simp [htm], by simp, fun j hj => ?_⟩
    · simp [ha, hat]
    · simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not,
        getElem?_map_range_indicator_eq_some_one_iff, ha]
      omega

/-- There is a uniform program combinator applying two oracle programs componentwise to a parity
join: given programs computing `A'` from `A` and `B'` from `B`, it computes `A' ⊕ B'` from
`A ⊕ B`. -/
theorem exists_code_computesCharFun_join_map :
    ∃ f : Code → Code → Code,
      ∀ (c₁ c₂ : Code) (A B A' B' : Set ℕ),
        ComputesCharFun A.oracle c₁ A' → ComputesCharFun B.oracle c₂ B' →
          ComputesCharFun (A.join B).oracle (f c₁ c₂) (A'.join B') := by
  obtain ⟨cL, hcL⟩ := exists_code_computesCharFun_join_left
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  obtain ⟨j, hj⟩ := exists_code_computesCharFun_join
  exact ⟨fun c₁ c₂ => j (c₁.subst cL) (c₂.subst cR),
    fun c₁ c₂ A B A' B' h₁ h₂ => hj _ _ _ _ _ ((hcL A B).subst h₁) ((hcR A B).subst h₂)⟩

/-- There is a single program reassociating `(A ⊕ B) ⊕ C` to `A ⊕ (B ⊕ C)`. -/
theorem exists_code_computesCharFun_join_assoc :
    ∃ c : Code, ∀ A B C : Set ℕ,
      ComputesCharFun ((A.join B).join C).oracle c (A.join (B.join C)) := by
  obtain ⟨cL, hcL⟩ := exists_code_computesCharFun_join_left
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  obtain ⟨j, hj⟩ := exists_code_computesCharFun_join
  refine ⟨j (cL.subst cL) (j (cR.subst cL) cR), fun A B C => ?_⟩
  exact hj _ _ _ _ _ ((hcL _ C).subst (hcL A B))
    (hj _ _ _ _ _ ((hcL _ C).subst (hcR A B)) (hcR _ C))

/-- There is a single program reassociating `A ⊕ (B ⊕ C)` to `(A ⊕ B) ⊕ C`. -/
theorem exists_code_computesCharFun_join_assoc_symm :
    ∃ c : Code, ∀ A B C : Set ℕ,
      ComputesCharFun (A.join (B.join C)).oracle c ((A.join B).join C) := by
  obtain ⟨cL, hcL⟩ := exists_code_computesCharFun_join_left
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  obtain ⟨j, hj⟩ := exists_code_computesCharFun_join
  refine ⟨j (j cL (cL.subst cR)) (cR.subst cR), fun A B C => ?_⟩
  exact hj _ _ _ _ _ (hj _ _ _ _ _ (hcL A _) ((hcR A _).subst (hcL B C)))
    ((hcR A _).subst (hcR B C))

end TauCeti.Oracle.Single
