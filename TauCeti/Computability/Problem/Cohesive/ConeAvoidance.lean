/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Problem.Reducibility
import Mathlib.Order.Ideal
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.SecondOrderArithmetic.OmegaModels.ConeAvoidance

/-!
# Cone avoidance for cohesiveness

This file proves simultaneous countable cone avoidance for the cohesiveness problem `COH`: given
an oracle `A : Set ℕ`, a countable family `C : ι → Set ℕ` of sets not Turing reducible to `A`, and
a sequence of sets `R : ℕ → Set ℕ` uniformly decidable in `A` (`IsSigma A 0`), there exists a set
`G` cohesive for `R` such that no `C i` is Turing reducible to `G ⊕ A`
(`Set.exists_isCohesive_forall_not_turingReducible_join`).

The proof forces over conditions `(F, m, σ)` consisting of a finite initial part `F ⊆ {0, …, m-1}`
of the cohesive set and a finite binary commitment `σ` whose cylinder reservoir
`{x | ∀ i < σ.length, x ∈ R i ↔ σ[i] = true}` is infinite. At each forcing step against a program
`e` and a cone `C ≰_T A`, either some finite extension in the reservoir forces `e` to disagree
with `C.indicator 1 k` at some input `k`, or else `e` cannot force the correct bit at some `k`
(otherwise the forcing predicate gives a `Δ⁰₁(A)` definition of `C`). Iterating via
`Order.sequenceOfCofinals` yields an infinite cohesive set avoiding all cones simultaneously.

As consequences for `Problem.coh`, `COH` admits cone avoidance (`Problem.coh_admitsConeAvoidance`),
every pair `A, C` with `C ≰_T A` yields a countable Turing ideal containing `A`, omitting `C`, and
satisfying `COH` (`exists_isTuringIdeal_modelsProblem_coh_not_mem`), and the Turing jump problem
neither `ω`-model reduces nor computably reduces to `COH` (`not_tj_omegaModelReducible_coh`,
`not_tj_computableReducible_coh`).

## Main results

* `Set.exists_isCohesive_forall_not_turingReducible_join`: simultaneous countable cone avoidance
  for `A`-computable sequences of sets.
* `Set.exists_isCohesive_not_turingReducible_join`: single-cone corollary.
* `TauCeti.ReverseMathematics.Problem.coh_admitsConeAvoidance`: `Problem.coh` admits cone
  avoidance.
* `TauCeti.ReverseMathematics.exists_isTuringIdeal_modelsProblem_coh_not_mem`: existence of a
  countable Turing ideal containing `A`, omitting `C`, and modelling `COH` whenever `C ≰_T A`.
* `TauCeti.ReverseMathematics.not_tj_omegaModelReducible_coh`,
  `TauCeti.ReverseMathematics.not_tj_computableReducible_coh`: `TJ ≰_ω COH` and `TJ ≰_c COH`.

## References

* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Section 4.6 and Lemma 8.5.6.
-/

public section

open TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy TauCeti.SecondOrderArithmetic

/-! ### Binary code prefixes and cohesive reservoirs -/

/-- The length-`n` binary prefix encoding the membership bits of `Finset.equivBitIndices d`. -/
private def codeBits (d n : ℕ) : List Bool :=
  (List.range n).map d.testBit

private theorem primrec₂_codeBits : Primrec₂ codeBits :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (Primrec.nat_testBit.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

@[simp]
private theorem length_codeBits (d n : ℕ) : (codeBits d n).length = n := by
  simp [codeBits]

private theorem extendsBits_codeBits_iff {G : Set ℕ} {d n : ℕ} :
    G.ExtendsBits (codeBits d n) ↔ ∀ x < n, x ∈ G ↔ x ∈ Finset.equivBitIndices d := by
  rw [Set.extendsBits_iff_getElem]
  simp [codeBits]

private theorem mem_equivBitIndices_lt_self {d x : ℕ} (hx : x ∈ Finset.equivBitIndices d) :
    x < d :=
  x.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit (by simpa using hx))

/-- Elements agreeing with the finite binary commitment `σ` on the first `σ.length` sets of `R`. -/
private def cohReservoir (R : ℕ → Set ℕ) (σ : List Bool) : Set ℕ :=
  {x | ∀ (i : ℕ) (hi : i < σ.length), x ∈ R i ↔ σ[i] = true}

private theorem mem_cohReservoir {R : ℕ → Set ℕ} {σ : List Bool} {x : ℕ} :
    x ∈ cohReservoir R σ ↔ ∀ (i : ℕ) (hi : i < σ.length), x ∈ R i ↔ σ[i] = true :=
  Iff.rfl

private theorem cohReservoir_nil (R : ℕ → Set ℕ) : cohReservoir R [] = Set.univ := by
  ext x; simp [cohReservoir]

private theorem cohReservoir_append_singleton (R : ℕ → Set ℕ) (σ : List Bool) (b : Bool) :
    cohReservoir R (σ ++ [b]) = {x ∈ cohReservoir R σ | x ∈ R σ.length ↔ b = true} := by
  ext x
  simp only [mem_cohReservoir, List.length_append, List.length_singleton, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, by simpa using h σ.length (by omega)⟩
    simpa [List.getElem_append_left hi] using h i (by omega)
  · rintro ⟨hσ, hb⟩ i hi
    by_cases hlt : i < σ.length
    · simpa [List.getElem_append_left hlt] using hσ i hlt
    · have : i = σ.length := by omega
      subst this
      simpa using hb

private theorem cohReservoir_anti_prefix {R : ℕ → Set ℕ} {σ τ : List Bool} (h : σ <+: τ) :
    cohReservoir R τ ⊆ cohReservoir R σ := fun _ hx i hi => by
  have hget : τ[i]'(hi.trans_le h.length_le) = σ[i] := by
    have := List.prefix_iff_getElem?.1 h i hi
    rw [List.getElem?_eq_getElem (hi.trans_le h.length_le), Option.some.injEq] at this
    exact this
  exact hget ▸ hx i (hi.trans_le h.length_le)

private theorem isSigma_zero_cohReservoir {A : Set ℕ} {R : ℕ → Set ℕ}
    (hR : IsSigma A 0 fun p : ℕ × ℕ => p.2 ∈ R p.1) (σ : List Bool) :
    IsSigma A 0 (· ∈ cohReservoir R σ) := by
  induction σ using List.reverseRecOn with
  | nil =>
    have htrue : IsSigma A 0 (fun _ : ℕ => True) :=
      isSigma_zero_iff.2 ⟨fun _ => true, ComputableIn.const true, fun _ => by simp⟩
    exact htrue.of_eq fun _ => by simp [cohReservoir_nil]
  | append_singleton σ b ih =>
    have hbit : IsSigma A 0 (fun x : ℕ => x ∈ R σ.length ↔ b = true) := by
      cases b with
      | true =>
        exact (hR.preimage ((ComputableIn.const σ.length).pair ComputableIn.id)).of_eq
          fun _ => by simp
      | false =>
        exact (isPi_zero_iff.1 (isPi_not_iff.2
          (hR.preimage ((ComputableIn.const σ.length).pair ComputableIn.id)))).of_eq
          fun _ => by simp
    exact (ih.and hbit).of_eq fun _ => by
      simp [cohReservoir_append_singleton]

private theorem exists_bool_infinite_cohReservoir_append {R : ℕ → Set ℕ} {σ : List Bool}
    (hinf : (cohReservoir R σ).Infinite) :
    ∃ b : Bool, (cohReservoir R (σ ++ [b])).Infinite := by
  by_contra h
  push Not at h
  have hcov : cohReservoir R σ ⊆
      cohReservoir R (σ ++ [true]) ∪ cohReservoir R (σ ++ [false]) := fun x hx => by
    simp only [Set.mem_union, cohReservoir_append_singleton, Set.mem_ofPred_eq]
    by_cases hmem : x ∈ R σ.length
    · exact Or.inl ⟨hx, by simp [hmem]⟩
    · exact Or.inr ⟨hx, by simp [hmem]⟩
  exact hinf ((h true).union (h false) |>.subset hcov)

private theorem exists_prefix_infinite_cohReservoir {R : ℕ → Set ℕ} {σ : List Bool}
    (hinf : (cohReservoir R σ).Infinite) (i : ℕ) :
    ∃ τ : List Bool, σ <+: τ ∧ i < τ.length ∧ (cohReservoir R τ).Infinite := by
  induction i with
  | zero =>
    obtain ⟨b, hb⟩ := exists_bool_infinite_cohReservoir_append hinf
    exact ⟨σ ++ [b], List.prefix_append σ [b], by simp, hb⟩
  | succ i ih =>
    obtain ⟨τ, hτ, hi, hτinf⟩ := ih
    obtain ⟨b, hb⟩ := exists_bool_infinite_cohReservoir_append hτinf
    exact ⟨τ ++ [b], hτ.trans (List.prefix_append τ [b]), by simp; omega, hb⟩

/-! ### Mathias-style forcing conditions for cohesiveness -/

/-- A forcing condition for building a set cohesive for `R`: a finite initial segment `F ⊆ [0, m)`
together with a finite commitment `σ` whose reservoir is infinite. -/
private structure CohCond (R : ℕ → Set ℕ) where
  F : Finset ℕ
  m : ℕ
  σ : List Bool
  hF_lt : ∀ x ∈ F, x < m
  hinf : (cohReservoir R σ).Infinite

private def CohCond.Consistent {R : ℕ → Set ℕ} (c : CohCond R) (G : Set ℕ) : Prop :=
  (c.F : Set ℕ) ⊆ G ∧ G ⊆ (c.F : Set ℕ) ∪ (cohReservoir R c.σ ∩ Set.Ici c.m)

private theorem CohCond.extendsBits_of_consistent {R : ℕ → Set ℕ} {c : CohCond R} {G : Set ℕ}
    (hG : c.Consistent G) : G.ExtendsBits (codeBits (Finset.equivBitIndices.symm c.F) c.m) := by
  rw [extendsBits_codeBits_iff]
  intro x hx
  simp only [Equiv.apply_symm_apply]
  refine ⟨fun hxG => ?_, fun hxF => hG.1 hxF⟩
  rcases hG.2 hxG with h | ⟨-, hge⟩
  · exact h
  · exact absurd (hx.trans_le hge) (lt_irrefl x)

private instance {R : ℕ → Set ℕ} : Preorder (CohCond R) where
  le c₁ c₂ := c₁.F ⊆ c₂.F ∧ c₁.m ≤ c₂.m ∧ c₁.σ <+: c₂.σ ∧
    ∀ x ∈ c₂.F, x ∉ c₁.F → c₁.m ≤ x ∧ x ∈ cohReservoir R c₁.σ
  le_refl c := ⟨Finset.Subset.rfl, le_rfl, List.prefix_rfl, fun _ hx hnx => absurd hx hnx⟩
  le_trans c₁ c₂ c₃ h₁₂ h₂₃ :=
    ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, h₁₂.2.2.1.trans h₂₃.2.2.1, fun x hx₃ hnx₁ => by
      by_cases hx₂ : x ∈ c₂.F
      · exact h₁₂.2.2.2 x hx₂ hnx₁
      · obtain ⟨hm₂, hres₂⟩ := h₂₃.2.2.2 x hx₃ hx₂
        exact ⟨h₁₂.2.1.trans hm₂, cohReservoir_anti_prefix h₁₂.2.2.1 hres₂⟩⟩

private theorem CohCond.consistent_iUnion {R : ℕ → Set ℕ} {seq : ℕ → CohCond R}
    (hmono : Monotone seq) (s : ℕ) :
    (seq s).Consistent (⋃ t, ((seq t).F : Set ℕ)) := by
  refine ⟨fun x hx => Set.mem_iUnion.2 ⟨s, hx⟩, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hx
  by_cases hs : x ∈ (seq s).F
  · exact Or.inl hs
  · right
    rcases le_total s t with hst | hts
    · obtain ⟨hm, hres⟩ := (hmono hst).2.2.2 x ht hs
      exact ⟨hres, hm⟩
    · exact absurd ((hmono hts).1 ht) hs

/-! ### Diagonalization step -/

/-- Condition `c` forces program `e` to output `v` on input `k` via some valid finite extension
of `c.F` inside `c.σ`'s reservoir. -/
private def ForcesVal {R : ℕ → Set ℕ} (A : Set ℕ) (c : CohCond R) (e : Code) (k v : ℕ) : Prop :=
  ∃ M : ℕ, c.m ≤ M ∧ ∃ d : ℕ,
    (∀ x ∈ Finset.equivBitIndices d, c.m ≤ x ∧ x < M ∧ x ∈ cohReservoir R c.σ) ∧
    Code.AgreesAt
      (Code.bitAnswers (A.joinBits (codeBits (Finset.equivBitIndices.symm c.F ||| d) M)))
      M e (fun _ => v) k

private theorem isSigma_one_forcesVal {A : Set ℕ} {R : ℕ → Set ℕ}
    (hR : IsSigma A 0 fun p : ℕ × ℕ => p.2 ∈ R p.1) (c : CohCond R) (e : Code) (v : ℕ) :
    IsSigma A 1 fun k => ForcesVal A c e k v := by
  let cF := Finset.equivBitIndices.symm c.F
  have hge : IsSigma A 0 fun p : (ℕ × ℕ) × ℕ => c.m ≤ p.1.2 :=
    (isSigma_zero_empty_iff_computablePred.2
      (Primrec.nat_le.comp (Primrec.const c.m)
        (Primrec.snd.comp Primrec.fst)).computablePred).of_empty
  have hmemD : IsSigma A 0 fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 ∈ Finset.equivBitIndices q.1.2 :=
    (isSigma_zero_empty_iff_computablePred.2
      (Primrec.mem_equivBitIndices.comp
        (Primrec.snd.comp Primrec.fst) Primrec.snd).computablePred).of_empty
  have hbounds : IsSigma A 0 fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      c.m ≤ q.2 ∧ q.2 < q.1.1.2 ∧ q.2 ∈ cohReservoir R c.σ := by
    have h1 : IsSigma A 0 fun q : ((ℕ × ℕ) × ℕ) × ℕ => c.m ≤ q.2 :=
      (isSigma_zero_empty_iff_computablePred.2
        (Primrec.nat_le.comp (Primrec.const c.m) Primrec.snd).computablePred).of_empty
    have h2 : IsSigma A 0 fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 < q.1.1.2 :=
      (isSigma_zero_empty_iff_computablePred.2
        (Primrec.nat_lt.comp Primrec.snd
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).computablePred).of_empty
    exact (h1.and h2).and ((isSigma_zero_cohReservoir hR c.σ).preimage ComputableIn.snd)
      |>.of_eq fun _ => by tauto
  have hvalid : IsSigma A 0 fun p : (ℕ × ℕ) × ℕ =>
      ∀ x < p.2, x ∈ Finset.equivBitIndices p.2 →
        c.m ≤ x ∧ x < p.1.2 ∧ x ∈ cohReservoir R c.σ :=
    (IsSigma.imp (isPi_zero_iff.2 hmemD) hbounds).forall_lt ComputableIn.snd
  have hbits : ComputableIn {A.oracle} fun p : (ℕ × ℕ) × ℕ =>
      (codeBits (cF ||| p.2) p.1.2, p.1.2, p.1.1, v) := by
    have hlor : Primrec fun p : (ℕ × ℕ) × ℕ => cF ||| p.2 :=
      (Primrec.nat_lor.comp (Primrec.const cF) Primrec.snd).of_eq fun _ => by rw [Nat.lor_eq]
    have hcb : Primrec fun p : (ℕ × ℕ) × ℕ => codeBits (cF ||| p.2) p.1.2 :=
      primrec₂_codeBits.comp hlor (Primrec.snd.comp Primrec.fst)
    exact (hcb.pair ((Primrec.snd.comp Primrec.fst).pair
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.const v)))).computableIn
  have hag : IsSigma A 0 fun p : (ℕ × ℕ) × ℕ =>
      Code.AgreesAt (Code.bitAnswers (A.joinBits (codeBits (cF ||| p.2) p.1.2)))
        p.1.2 e (fun _ => v) p.1.1 :=
    (isSigma_zero_agreesAt_joinBits A e).preimage hbits
  have hbody := ((hge.and hvalid).and hag).succ
  refine (hbody.exists_nat.exists_nat).of_eq fun k => exists_congr fun M => ?_
  constructor
  · rintro ⟨d, ⟨hM, hvalid⟩, hag⟩
    exact ⟨hM, d, fun x hx => hvalid x (mem_equivBitIndices_lt_self hx) hx, hag⟩
  · rintro ⟨hM, d, hvalid, hag⟩
    exact ⟨d, ⟨hM, fun x _ hx => hvalid x hx⟩, hag⟩

private theorem not_mem_eval_of_forcesVal_compl {R : ℕ → Set ℕ} {A C : Set ℕ} {c : CohCond R}
    {e : Code} {k : ℕ} (hF : ForcesVal A c e k (1 - C.indicator 1 k)) :
    ∃ c' : CohCond R, c ≤ c' ∧
      ∀ G, c'.Consistent G → C.indicator 1 k ∉ Code.eval (G.join A).oracle e k := by
  obtain ⟨M, hM, d, hd, hag⟩ := hF
  let D := Finset.equivBitIndices d
  let c' : CohCond R :=
    { F := c.F ∪ D
      m := M
      σ := c.σ
      hF_lt := fun x hx => (Finset.mem_union.1 hx).elim (fun h => (c.hF_lt x h).trans_le hM)
        (fun h => (hd x h).2.1)
      hinf := c.hinf }
  refine ⟨c', ⟨Finset.subset_union_left, hM, List.prefix_rfl, fun x hx hnx => ?_⟩, ?_⟩
  · have hD : x ∈ D := (Finset.mem_union.1 hx).resolve_left hnx
    exact ⟨(hd x hD).1, (hd x hD).2.2⟩
  · intro G hG hmem
    have heq : Finset.equivBitIndices.symm c'.F = Finset.equivBitIndices.symm c.F ||| d :=
      Finset.equivBitIndices.injective (by
        rw [Equiv.apply_symm_apply, Finset.equivBitIndices_lor, Equiv.apply_symm_apply])
    have hbits : G.ExtendsBits (codeBits (Finset.equivBitIndices.symm c.F ||| d) M) :=
      heq ▸ CohCond.extendsBits_of_consistent hG
    obtain ⟨dH, hdH, hout⟩ := Code.agreesAt_iff.1 hag
    have hwrong : 1 - C.indicator 1 k ∈ Code.eval (G.join A).oracle e k :=
      hout ▸ Code.mem_eval_oracle_of_evaln_bitAnswers hbits.join_joinBits hdH
    have heq_val := Part.mem_unique hwrong hmem
    by_cases hk : k ∈ C <;> simp [hk] at heq_val

private theorem forcesVal_of_mem_eval {R : ℕ → Set ℕ} {A : Set ℕ} {c : CohCond R} {G : Set ℕ}
    {e : Code} {k v : ℕ} (hG : c.Consistent G) (hmem : v ∈ Code.eval (G.join A).oracle e k) :
    ForcesVal A c e k v := by
  classical
  obtain ⟨δ, fuel, dH, hδ, hdH, hout⟩ :=
    Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle (Set.extendsBits_nil _) hmem
  rw [List.nil_append] at hδ hdH
  let M := max (max c.m fuel) δ.length
  let E := (Finset.range M).filter fun x => c.m ≤ x ∧ x ∈ G
  let d := Finset.equivBitIndices.symm E
  refine ⟨M, (le_max_left c.m fuel).trans (le_max_left _ _), d, fun x hx => ?_, ?_⟩
  · rw [Equiv.apply_symm_apply, Finset.mem_filter, Finset.mem_range] at hx
    refine ⟨hx.2.1, hx.1, ?_⟩
    rcases hG.2 hx.2.2 with hF | ⟨hres, -⟩
    · exact absurd (c.hF_lt x hF) (not_lt_of_ge hx.2.1)
    · exact hres
  · have hbits : G.ExtendsBits (codeBits (Finset.equivBitIndices.symm c.F ||| d) M) := by
      rw [extendsBits_codeBits_iff]
      intro x hx
      rw [Finset.equivBitIndices_lor, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hxG
        by_cases hlt : x < c.m
        · exact Or.inl ((hG.2 hxG).resolve_right fun h => not_lt_of_ge h.2 hlt)
        · exact Or.inr ⟨hx, Nat.le_of_not_lt hlt, hxG⟩
      · rintro (hxF | ⟨-, -, hxG⟩)
        · exact hG.1 hxF
        · exact hxG
    have hpre : δ <+: A.joinBits (codeBits (Finset.equivBitIndices.symm c.F ||| d) M) :=
      hδ.prefix_of_length_le hbits.join_joinBits (by simp [M]; omega)
    exact Code.agreesAt_bitAnswers_of_prefix_of_le hpre
      ((le_max_right c.m fuel).trans (le_max_left _ _))
      ((Code.agreesAt_iff_of_evaln_eq_some hdH).2 hout)

private theorem exists_cohCond_avoiding_code {R : ℕ → Set ℕ} {A C : Set ℕ}
    (hCA : ¬ TuringReducible C.oracle A.oracle)
    (hR : IsSigma A 0 fun p : ℕ × ℕ => p.2 ∈ R p.1) (c : CohCond R) (e : Code) :
    ∃ c' : CohCond R, c ≤ c' ∧
      ∃ k : ℕ, ∀ G, c'.Consistent G → C.indicator 1 k ∉ Code.eval (G.join A).oracle e k := by
  by_cases h1 : ∃ k : ℕ, ForcesVal A c e k (1 - C.indicator 1 k)
  · obtain ⟨k, hk⟩ := h1
    obtain ⟨c', hle, hav⟩ := not_mem_eval_of_forcesVal_compl hk
    exact ⟨c', hle, k, hav⟩
  · push Not at h1
    by_cases h2 : ∃ k : ℕ, ¬ ForcesVal A c e k (C.indicator 1 k)
    · obtain ⟨k, hk⟩ := h2
      exact ⟨c, le_rfl, k, fun G hG hmem => hk (forcesVal_of_mem_eval hG hmem)⟩
    · push Not at h2
      exfalso
      have hS : IsSigma A 1 (· ∈ C) := (isSigma_one_forcesVal hR c e 1).of_eq fun k => by
        by_cases hk : k ∈ C
        · simp [hk]; simpa [hk] using h2 k
        · simp [hk]; simpa [hk] using h1 k
      have hP : IsPi A 1 (· ∈ C) := isSigma_not_iff.1 <|
        (isSigma_one_forcesVal hR c e 0).of_eq fun k => by
        by_cases hk : k ∈ C
        · simp [hk]; simpa [hk] using h1 k
        · simp [hk]; simpa [hk] using h2 k
      exact hCA (isDelta_one_mem_iff_turingReducible.1 (isDelta_iff.2 ⟨hS, hP⟩))

/-! ### Main cone-avoidance theorems -/

private theorem exists_cohCond_grow {R : ℕ → Set ℕ} (c : CohCond R) (n : ℕ) :
    ∃ c' : CohCond R, c ≤ c' ∧ ∃ x ∈ c'.F, n ≤ x := by
  obtain ⟨x, hxres, hxmax⟩ := (c.hinf.sdiff (Set.finite_Iio (max c.m n))).nonempty
  have hle : max c.m n ≤ x := Nat.le_of_not_lt hxmax
  let c' : CohCond R :=
    { F := insert x c.F
      m := x + 1
      σ := c.σ
      hF_lt := fun y hy => (Finset.mem_insert.1 hy).elim (fun h => h ▸ Nat.lt_succ_self x)
        (fun h => (c.hF_lt y h).trans_le ((le_max_left c.m n).trans (hle.trans (Nat.le_succ x))))
      hinf := c.hinf }
  refine ⟨c', ⟨Finset.subset_insert _ _, (le_max_left c.m n).trans (hle.trans (Nat.le_succ x)),
    List.prefix_rfl, fun y hy hny => ?_⟩, x, Finset.mem_insert_self _ _,
    (le_max_right c.m n).trans hle⟩
  have hyx : y = x := (Finset.mem_insert.1 hy).resolve_right hny
  subst hyx
  exact ⟨(le_max_left c.m n).trans hle, hxres⟩

private theorem isCohesive_of_consistent {R : ℕ → Set ℕ} {seq : ℕ → CohCond R} {G : Set ℕ}
    (hcons : ∀ s, (seq s).Consistent G) (hgrow : ∀ n, ∃ s, ∃ x ∈ (seq s).F, n ≤ x)
    (hGsub : ∀ s x, x ∈ (seq s).F → x ∈ G) (hcov : ∀ i, ∃ s, i < (seq s).σ.length) :
    G.IsCohesive R := by
  refine Set.isCohesive_iff.2 ⟨Set.infinite_of_forall_exists_gt fun n => ?_, fun i => ?_⟩
  · obtain ⟨s, x, hxF, hnx⟩ := hgrow (n + 1)
    exact ⟨x, hGsub s x hxF, Nat.lt_of_succ_le hnx⟩
  · obtain ⟨s, hi⟩ := hcov i
    cases hb : (seq s).σ[i] with
    | true =>
      refine Or.inr ((seq s).F.finite_toSet.subset fun x hx => ?_)
      refine ((hcons s).2 hx.1).resolve_right fun hr => ?_
      exact hx.2 ((hr.1 i hi).2 hb)
    | false =>
      refine Or.inl ((seq s).F.finite_toSet.subset fun x hx => ?_)
      refine ((hcons s).2 hx.1).resolve_right fun hr => ?_
      have := (hr.1 i hi).1 hx.2; rw [hb] at this; cases this

/-- **Simultaneous countable cone avoidance for cohesiveness** (Dzhafarov–Mummert, Lemma 8.5.6):
for any oracle `A`, any countable family `C : ι → Set ℕ` with `∀ i, ¬ (C i ≤_T A)`, and any
sequence `R : ℕ → Set ℕ` uniformly decidable in `A`, there exists a set `G` cohesive for `R` such
that no `C i` is Turing reducible to `G ⊕ A`. -/
theorem Set.exists_isCohesive_forall_not_turingReducible_join {ι : Type*} [Countable ι]
    {A : Set ℕ} {C : ι → Set ℕ} (hCA : ∀ i : ι, ¬ TuringReducible (C i).oracle A.oracle)
    {R : ℕ → Set ℕ} (hR : IsSigma A 0 fun p : ℕ × ℕ => p.2 ∈ R p.1) :
    ∃ G : Set ℕ, G.IsCohesive R ∧ ∀ i : ι, ¬ TuringReducible (C i).oracle (G.join A).oracle := by
  let c₀ : CohCond R :=
    ⟨∅, 0, [], fun _ h => by simp at h, by simpa [cohReservoir_nil] using Set.infinite_univ⟩
  let _ : Encodable ((ℕ ⊕ ℕ) ⊕ (ι × Code)) := Encodable.ofCountable _
  let 𝒟 : (ℕ ⊕ ℕ) ⊕ (ι × Code) → Order.Cofinal (CohCond R) := fun idx =>
    match idx with
    | Sum.inl (Sum.inl n) =>
      { carrier := {c | ∃ x ∈ c.F, n ≤ x}
        isCofinal := fun c =>
          let ⟨c', hle, hw⟩ := exists_cohCond_grow c n
          ⟨c', hw, hle⟩ }
    | Sum.inl (Sum.inr i) =>
      { carrier := {c | i < c.σ.length}
        isCofinal := fun c => by
          obtain ⟨τ, hτ, hi, hτinf⟩ := exists_prefix_infinite_cohReservoir c.hinf i
          refine ⟨⟨c.F, c.m, τ, c.hF_lt, hτinf⟩, hi,
            ⟨Finset.Subset.rfl, le_rfl, hτ, fun _ hx hnx => absurd hx hnx⟩⟩ }
    | Sum.inr (i, e) =>
      { carrier := {c | ∃ k, ∀ G, c.Consistent G →
          (C i).indicator 1 k ∉ Code.eval (G.join A).oracle e k}
        isCofinal := fun c =>
          let ⟨c', hle, hw⟩ := exists_cohCond_avoiding_code (hCA i) hR c e
          ⟨c', hw, hle⟩ }
  let seq : ℕ → CohCond R := Order.sequenceOfCofinals c₀ 𝒟
  let G : Set ℕ := ⋃ t, ((seq t).F : Set ℕ)
  have hcons : ∀ t, (seq t).Consistent G :=
    CohCond.consistent_iUnion (Order.sequenceOfCofinals.monotone c₀ 𝒟)
  refine ⟨G, isCohesive_of_consistent hcons
    (fun n => ⟨_, Order.sequenceOfCofinals.encode_mem c₀ 𝒟 (Sum.inl (Sum.inl n))⟩)
    (fun s _ hx => Set.mem_iUnion.2 ⟨s, hx⟩)
    (fun i => ⟨_, Order.sequenceOfCofinals.encode_mem c₀ 𝒟 (Sum.inl (Sum.inr i))⟩),
    fun i hred => ?_⟩
  obtain ⟨e, he⟩ := Code.turingReducible_iff_exists_code.1 hred
  obtain ⟨k, hk⟩ := Order.sequenceOfCofinals.encode_mem c₀ 𝒟 (Sum.inr (i, e))
  refine hk G (hcons _) ?_
  rw [he, Set.oracle_apply]; exact Part.mem_some _

/-- **Single-cone avoidance for cohesiveness** (Dzhafarov–Mummert, Lemma 8.5.6): for any sets
`A, C` with `¬ (C ≤_T A)` and any sequence `R : ℕ → Set ℕ` uniformly decidable in `A`, there is a
set `G` cohesive for `R` such that `¬ (C ≤_T G ⊕ A)`. -/
theorem Set.exists_isCohesive_not_turingReducible_join {A C : Set ℕ}
    (hCA : ¬ TuringReducible C.oracle A.oracle)
    {R : ℕ → Set ℕ} (hR : IsSigma A 0 fun p : ℕ × ℕ => p.2 ∈ R p.1) :
    ∃ G : Set ℕ, G.IsCohesive R ∧ ¬ TuringReducible C.oracle (G.join A).oracle := by
  obtain ⟨G, hG, hav⟩ := Set.exists_isCohesive_forall_not_turingReducible_join
    (C := fun _ : Unit => C) (fun _ => hCA) hR
  exact ⟨G, hG, hav ()⟩

namespace TauCeti.ReverseMathematics

/-- **The cohesiveness problem `COH` admits cone avoidance** (Dzhafarov–Mummert, Lemma 8.5.6). -/
theorem Problem.coh_admitsConeAvoidance : Problem.coh.AdmitsConeAvoidance := by
  rw [Problem.admitsConeAvoidance_iff]
  intro A C R hCA _ hRA
  let R' : ℕ → Set ℕ := fun i => {x | Nat.pair i x ∈ R}
  have hR : IsSigma A 0 fun p : ℕ × ℕ => p.2 ∈ R' p.1 :=
    (isSigma_zero_mem_iff_turingReducible.2 hRA).preimage Primrec₂.natPair.computableIn
  obtain ⟨G, hG, hav⟩ := Set.exists_isCohesive_not_turingReducible_join (R := R') hCA hR
  exact ⟨G, Problem.mem_solutions_coh.2 hG, hav⟩

/-- Whenever `C` is not Turing reducible to `A`, there is a countable Turing ideal containing `A`,
omitting `C`, and satisfying `COH`. -/
theorem exists_isTuringIdeal_modelsProblem_coh_not_mem {A C : Set ℕ}
    (hCA : ¬ TuringReducible C.oracle A.oracle) :
    ∃ S : Set (Set ℕ), IsTuringIdeal S ∧ S.Countable ∧ A ∈ S ∧ C ∉ S ∧
      ModelsProblem S Problem.coh := by
  obtain ⟨S, hS, hcnt, hAS, hsub, hcoh⟩ :=
    exists_isTuringIdeal_mem_subset (C := {X : Set ℕ | ¬ TuringReducible C.oracle X.oracle})
      (P := Problem.coh) (A₀ := A) hCA (fun _ _ hY hXY h => hY (h.trans hXY))
      fun B R hB hR hRB =>
        Problem.admitsConeAvoidance_iff.1 Problem.coh_admitsConeAvoidance B C R hB hR hRB
  exact ⟨S, hS, hcnt, hAS, fun hCS => hsub hCS (TuringReducible.refl _), hcoh⟩

/-- The Turing jump problem does not `ω`-model reduce to `COH`. -/
theorem not_tj_omegaModelReducible_coh : ¬ Problem.tj ≤_ω Problem.coh := by
  intro h
  obtain ⟨S, hS, -, -, hnot, hcoh⟩ :=
    exists_isTuringIdeal_modelsProblem_coh_not_mem (Set.not_jump_turingReducible ∅)
  exact hnot (modelsProblem_tj_iff.1 (omegaModelReducible_iff.1 h S hS hcoh) ∅ hS.empty_mem)

/-- The Turing jump problem does not computably reduce to `COH`. -/
theorem not_tj_computableReducible_coh : ¬ Problem.tj ≤_c Problem.coh :=
  fun h => not_tj_omegaModelReducible_coh h.omegaModelReducible

end TauCeti.ReverseMathematics
