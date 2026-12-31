/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.SingleOracle.BitString
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import TauCeti.Computability.Primrec.Tree

/-!
# Finite stems and bounded agreement against join prefixes

In Mathias-style and Ramsey forcing arguments over a base oracle `A`, a condition specifies a
finite stem `F : Finset ℕ` together with a length cutoff `m`. Representing `F` by its binary code
`d = Finset.equivBitIndices.symm F` yields the length-`n` initial segment
`Descriptive.Tree.initialSegment d.testBit n`. This file packages the extension and
`Σ⁰₀`-agreement lemmas for these initial segments, together with finite-witness extraction from a
convergent computation relative to `G ⊕ A`.

## Main results

* `Set.extendsBits_initialSegment_iff`, `Set.extendsBits_initialSegment_of_subset_union_Ici`:
  extending `Descriptive.Tree.initialSegment f n` and its finite-stem specialization.
* `Set.isSigma_zero_agreesAt_joinBits`,
  `Set.isSigma_zero_agreesAt_joinBits_initialSegment_lor`: `Σ⁰₀` certificates for bounded
  agreement against `A.joinBits`.
* `TauCeti.Oracle.Single.Code.exists_agreesAt_joinBits_initialSegment_of_mem_eval`: extracting a
  finite-stem witness code from a convergent run relative to `G ⊕ A`.
-/

public section

open TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy

namespace Set

/-- Extending `Descriptive.Tree.initialSegment f n` means agreeing with `f` below `n`. -/
theorem extendsBits_initialSegment_iff {G : Set ℕ} {f : ℕ → Bool} {n : ℕ} :
    G.ExtendsBits (Descriptive.Tree.initialSegment f n) ↔ ∀ x < n, x ∈ G ↔ f x = true := by
  rw [Set.extendsBits_iff_getElem]
  simp [Descriptive.Tree.getElem_initialSegment]

/-- If `F ⊆ G ⊆ F ∪ [m, ∞)`, then `G` extends the length-`m` bit prefix coding `F`. -/
theorem extendsBits_initialSegment_of_subset_union_Ici {F : Finset ℕ} {G : Set ℕ} {m : ℕ}
    (hsub₁ : (F : Set ℕ) ⊆ G) (hsub₂ : G ⊆ (F : Set ℕ) ∪ Set.Ici m) :
    G.ExtendsBits
      (Descriptive.Tree.initialSegment (Finset.equivBitIndices.symm F).testBit m) := by
  rw [extendsBits_initialSegment_iff]
  intro x hx
  simp only [Finset.equivBitIndices_symm_apply, Nat.testBit_sum_two_pow, decide_eq_true_eq]
  refine ⟨fun hxG => ?_, fun hxF => hsub₁ hxF⟩
  rcases hsub₂ hxG with h | hge
  · exact h
  · exact absurd (hx.trans_le hge) (lt_irrefl x)

/-- Bounded agreement of an oracle program against the interleaved join prefix `X.joinBits w`
is `Σ⁰₀` relative to `X`, uniformly in the prefix, fuel, program code, input, and target
output. -/
theorem isSigma_zero_agreesAt_joinBits (X : Set ℕ) :
    IsSigma X 0 (fun p : List Bool × ℕ × Code × ℕ × ℕ =>
      Code.AgreesAt (Code.bitAnswers (X.joinBits p.1)) p.2.1 p.2.2.1
        (fun _ => p.2.2.2.2) p.2.2.2.1) := by
  have hprim : PrimrecPred fun q : ((List Bool × ℕ) × ℕ × Code) × ℕ =>
      Code.AgreesAt (Code.bitAnswers q.1.1.1) q.1.2.1 q.1.2.2 (fun _ => q.1.1.2) q.2 :=
    Code.primrecPred_agreesAt (Code.primrec₂_bitAnswers.comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd).to₂ (Primrec.snd.comp Primrec.fst).to₂
  have hdec := hprim.decide
  have hargs : ComputableIn {X.oracle}
      (fun p : List Bool × ℕ × Code × ℕ × ℕ =>
        (((X.joinBits p.1, p.2.2.2.2), p.2.1, p.2.2.1), p.2.2.2.1)) :=
    (((X.computableIn_joinBits.comp ComputableIn.fst).pair
      (ComputableIn.snd.comp (ComputableIn.snd.comp (ComputableIn.snd.comp ComputableIn.snd)))).pair
        ((ComputableIn.fst.comp ComputableIn.snd).pair
          (ComputableIn.fst.comp (ComputableIn.snd.comp ComputableIn.snd)))).pair
      (ComputableIn.fst.comp (ComputableIn.snd.comp (ComputableIn.snd.comp ComputableIn.snd)))
  exact isSigma_zero_iff.2 ⟨_, hdec.computableIn.comp hargs, fun _ => decide_eq_true_iff⟩

/-- Bounded agreement of `e` against
`A.joinBits (Descriptive.Tree.initialSegment (c₀ ||| d).testBit M)` with fuel `M` and constant
target `v` on input `k` is `Σ⁰₀` relative to `A` in `((k, M), d)`. -/
theorem isSigma_zero_agreesAt_joinBits_initialSegment_lor (A : Set ℕ) (c₀ : ℕ) (e : Code)
    (v : ℕ) :
    IsSigma A 0 fun p : (ℕ × ℕ) × ℕ =>
      Code.AgreesAt
        (Code.bitAnswers (A.joinBits (Descriptive.Tree.initialSegment (c₀ ||| p.2).testBit p.1.2)))
        p.1.2 e (fun _ => v) p.1.1 := by
  have hlor : Primrec fun p : (ℕ × ℕ) × ℕ => c₀ ||| p.2 :=
    (Primrec.nat_lor.comp (Primrec.const c₀) Primrec.snd).of_eq fun _ => by rw [Nat.lor_eq]
  have hbits : Primrec fun p : (ℕ × ℕ) × ℕ =>
      (Descriptive.Tree.initialSegment (c₀ ||| p.2).testBit p.1.2, p.1.2, e, p.1.1, v) :=
    (Primrec.nat_testBit.initialSegment.comp hlor (Primrec.snd.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair
        ((Primrec.const e).pair ((Primrec.fst.comp Primrec.fst).pair (Primrec.const v))))
  exact A.isSigma_zero_agreesAt_joinBits.preimage hbits.computableIn

end Set

namespace TauCeti.Oracle.Single.Code

/-- Extract a finite oracle witness from a convergent run of `e` on `G ⊕ A`, where `F ⊆ G` and
every new element `x ∈ G \ F` lies in `L ∩ [m, ∞)`. -/
theorem exists_agreesAt_joinBits_initialSegment_of_mem_eval {A L G : Set ℕ} {F : Finset ℕ}
    {e : Code} {k v m : ℕ}
    (hsub₁ : (F : Set ℕ) ⊆ G) (hsub₂ : G ⊆ (F : Set ℕ) ∪ (L ∩ Set.Ici m))
    (hmem : v ∈ Code.eval (G.join A).oracle e k) :
    ∃ M : ℕ, m ≤ M ∧ ∃ d < 2 ^ M,
      (∀ x ∈ Finset.equivBitIndices d, m ≤ x ∧ x < M ∧ x ∈ L) ∧
      Code.AgreesAt
        (Code.bitAnswers
          (A.joinBits
            (Descriptive.Tree.initialSegment (Finset.equivBitIndices.symm F ||| d).testBit M)))
        M e (fun _ => v) k := by
  classical
  obtain ⟨M, hM, hag⟩ := exists_le_forall_agreesAt_joinBits_of_mem_eval hmem m
  let E := (Finset.range M).filter fun x => x ∈ G ∧ x ∉ F
  let d := Finset.equivBitIndices.symm E
  refine ⟨M, hM, d, ?_, fun x hx => ?_, ?_⟩
  · simpa [d, Finset.equivBitIndices_symm_apply] using
      Nat.geomSum_lt (m := 2) le_rfl (s := E) fun x hx =>
        Finset.mem_range.1 (Finset.mem_filter.1 hx).1
  · rw [Equiv.apply_symm_apply, Finset.mem_filter, Finset.mem_range] at hx
    have ⟨hxL, hxm⟩ := (hsub₂ hx.2.1).resolve_left hx.2.2
    exact ⟨hxm, hx.1, hxL⟩
  · have hbits : G.ExtendsBits
        (Descriptive.Tree.initialSegment (Finset.equivBitIndices.symm F ||| d).testBit M) := by
      rw [Set.extendsBits_initialSegment_iff]
      intro x hx
      simp only [Nat.testBit_lor, Bool.or_eq_true, d, E, Finset.equivBitIndices_symm_apply,
        Nat.testBit_sum_two_pow, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hxG => by
          by_cases hxF : x ∈ F
          · exact Or.inl hxF
          · exact Or.inr ⟨hx, hxG, hxF⟩,
        fun h => h.elim (fun hxF => hsub₁ hxF) (fun hE => hE.2.1)⟩
    exact hag _ (Descriptive.Tree.length_initialSegment _ _) hbits

end TauCeti.Oracle.Single.Code
