/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Colex
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.SingleOracle.BitString
import Mathlib.Algebra.Order.Ring.GeomSum
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Data.Nat.Bit.Indices.Basic

/-!
# Finite stems, bit-prefix codes, and bounded agreement against join prefixes

In Mathias-style and Ramsey forcing arguments over a base oracle `A`, a condition specifies a
finite stem `F : Finset ℕ` together with a length cutoff `m`. Representing `F` by its binary code
`d = Finset.equivBitIndices.symm F` yields a length-`n` binary prefix `d.codeBits n` whose entries
record `d.testBit i`. This file packages the basic coordinate, prefix, extension, and
`Σ⁰₀`-agreement lemmas for `Nat.codeBits`, together with finite-witness extraction from a
convergent computation relative to `G ⊕ A`.

## Main definitions

* `Nat.codeBits`: the length-`n` binary prefix encoding the membership bits of
  `Finset.equivBitIndices d`.

## Main results

* `Nat.getElem_codeBits`, `Nat.codeBits_prefix_codeBits`, `Primrec.nat_codeBits`: indexing,
  prefix monotonicity, and primitive recursiveness of `Nat.codeBits`.
* `Set.extendsBits_codeBits_iff`, `Set.extendsBits_codeBits_of_subset_union_Ici`: extending
  `d.codeBits n` and its finite-stem specialization.
* `Set.isSigma_zero_agreesAt_joinBits`, `Set.isSigma_zero_agreesAt_joinBits_codeBits_lor`:
  `Σ⁰₀` certificates for bounded agreement against `A.joinBits`.
* `Set.ExtendsBits.not_mem_eval_indicator_of_agreesAt_compl`: a finite witness agreeing with
  `1 - C.indicator 1 k` rules out computing `C.indicator 1 k`.
* `TauCeti.Oracle.Single.Code.exists_le_forall_agreesAt_joinBits_of_mem_eval`,
  `TauCeti.Oracle.Single.Code.exists_agreesAt_joinBits_codeBits_of_mem_eval`: extracting a uniform
  prefix-agreement bound and a finite-stem witness code from a convergent run relative to `G ⊕ A`.
-/

public section

open TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy

namespace Nat

/-- The length-`n` binary prefix encoding the membership bits of `Finset.equivBitIndices d`. -/
def codeBits (d n : ℕ) : List Bool :=
  (List.range n).map d.testBit

/-- Unfolding `Nat.codeBits`. -/
theorem codeBits_def (d n : ℕ) : d.codeBits n = (List.range n).map d.testBit :=
  (rfl)

/-- The length of `d.codeBits n` is `n`. -/
@[simp]
theorem length_codeBits (d n : ℕ) : (d.codeBits n).length = n := by
  simp [codeBits]

/-- The `i`-th entry of `d.codeBits n` is `d.testBit i`. -/
@[simp]
theorem getElem_codeBits (d n i : ℕ) (hi : i < (d.codeBits n).length) :
    (d.codeBits n)[i] = d.testBit i := by
  simp [codeBits]

/-- `Nat.codeBits` is monotone in the prefix length under the list prefix order. -/
theorem codeBits_prefix_codeBits {d m n : ℕ} (h : m ≤ n) :
    d.codeBits m <+: d.codeBits n :=
  List.prefix_iff_eq_take.2 (by
    simp [codeBits, ← List.map_take, List.take_range, min_eq_left h])

end Nat

namespace Primrec

/-- `Nat.codeBits` is primitive recursive in the finite-set code and prefix length. -/
theorem nat_codeBits : Primrec₂ Nat.codeBits :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (Primrec.nat_testBit.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

end Primrec

namespace Set

/-- Extending `d.codeBits n` means agreeing with `Finset.equivBitIndices d` below `n`. -/
theorem extendsBits_codeBits_iff {G : Set ℕ} {d n : ℕ} :
    G.ExtendsBits (d.codeBits n) ↔ ∀ x < n, x ∈ G ↔ x ∈ Finset.equivBitIndices d := by
  rw [Set.extendsBits_iff_getElem]
  simp

/-- If `F ⊆ G ⊆ F ∪ [m, ∞)`, then `G` extends the length-`m` bit prefix coding `F`. -/
theorem extendsBits_codeBits_of_subset_union_Ici {F : Finset ℕ} {G : Set ℕ} {m : ℕ}
    (hsub₁ : (F : Set ℕ) ⊆ G) (hsub₂ : G ⊆ (F : Set ℕ) ∪ Set.Ici m) :
    G.ExtendsBits ((Finset.equivBitIndices.symm F).codeBits m) := by
  rw [extendsBits_codeBits_iff]
  intro x hx
  simp only [Equiv.apply_symm_apply]
  refine ⟨fun hxG => ?_, fun hxF => hsub₁ hxF⟩
  rcases hsub₂ hxG with h | hge
  · exact h
  · exact absurd (hx.trans_le hge) (lt_irrefl x)

/-- Bounded agreement of an oracle program `e` against the interleaved join prefix `X.joinBits w`
is `Σ⁰₀` relative to `X`. -/
theorem isSigma_zero_agreesAt_joinBits (X : Set ℕ) (e : Code) :
    IsSigma X 0 (fun p : List Bool × ℕ × ℕ × ℕ =>
      Code.AgreesAt (Code.bitAnswers (X.joinBits p.1)) p.2.1 e (fun _ => p.2.2.2) p.2.2.1) := by
  have hprim : PrimrecPred fun q : ((List Bool × ℕ) × ℕ × Code) × ℕ =>
      Code.AgreesAt (Code.bitAnswers q.1.1.1) q.1.2.1 q.1.2.2 (fun _ => q.1.1.2) q.2 :=
    Code.primrecPred_agreesAt (Code.primrec₂_bitAnswers.comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd).to₂ (Primrec.snd.comp Primrec.fst).to₂
  have hdec := hprim.decide
  have hargs : ComputableIn {X.oracle}
      (fun p : List Bool × ℕ × ℕ × ℕ =>
        (((X.joinBits p.1, p.2.2.2), p.2.1, e), p.2.2.1)) :=
    (((X.computableIn_joinBits.comp ComputableIn.fst).pair
      (ComputableIn.snd.comp (ComputableIn.snd.comp ComputableIn.snd))).pair
        ((ComputableIn.fst.comp ComputableIn.snd).pair (ComputableIn.const e))).pair
      (ComputableIn.fst.comp (ComputableIn.snd.comp ComputableIn.snd))
  exact isSigma_zero_iff.2 ⟨_, hdec.computableIn.comp hargs, fun _ => decide_eq_true_iff⟩

/-- Bounded agreement of `e` against `A.joinBits ((c₀ ||| d).codeBits M)` with fuel `M` and
constant target `v` on input `k` is `Σ⁰₀` relative to `A` in `((k, M), d)`. -/
theorem isSigma_zero_agreesAt_joinBits_codeBits_lor (A : Set ℕ) (c₀ : ℕ) (e : Code) (v : ℕ) :
    IsSigma A 0 fun p : (ℕ × ℕ) × ℕ =>
      Code.AgreesAt (Code.bitAnswers (A.joinBits ((c₀ ||| p.2).codeBits p.1.2)))
        p.1.2 e (fun _ => v) p.1.1 := by
  have hlor : Primrec fun p : (ℕ × ℕ) × ℕ => c₀ ||| p.2 :=
    (Primrec.nat_lor.comp (Primrec.const c₀) Primrec.snd).of_eq fun _ => by rw [Nat.lor_eq]
  have hbits : Primrec fun p : (ℕ × ℕ) × ℕ =>
      ((c₀ ||| p.2).codeBits p.1.2, p.1.2, p.1.1, v) :=
    (Primrec.nat_codeBits.comp hlor (Primrec.snd.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair ((Primrec.fst.comp Primrec.fst).pair (Primrec.const v)))
  exact (A.isSigma_zero_agreesAt_joinBits e).preimage hbits.computableIn

/-- If `e` agrees with `1 - C.indicator 1 k` on `k` against `A.joinBits w`, then it cannot output
`C.indicator 1 k` on `k` relative to `G ⊕ A` for any `G` extending `w`. -/
theorem ExtendsBits.not_mem_eval_indicator_of_agreesAt_compl {A C G : Set ℕ} {w : List Bool}
    {e : Code} {k fuel : ℕ} (hbits : G.ExtendsBits w)
    (hag : Code.AgreesAt (Code.bitAnswers (A.joinBits w)) fuel e
      (fun _ => 1 - C.indicator 1 k) k) :
    C.indicator 1 k ∉ Code.eval (G.join A).oracle e k := by
  intro hmem
  obtain ⟨dH, hdH, hout⟩ := Code.agreesAt_iff.1 hag
  have hwrong : 1 - C.indicator 1 k ∈ Code.eval (G.join A).oracle e k :=
    hout ▸ Code.mem_eval_oracle_of_evaln_bitAnswers hbits.join_joinBits hdH
  have heq := Part.mem_unique hwrong hmem
  by_cases hk : k ∈ C <;> simp [hk] at heq

end Set

namespace TauCeti.Oracle.Single.Code

/-- From a convergent run of `e` on `G ⊕ A` outputting `v` at `k`, extract a length bound `M ≥ m`
such that every length-`M` prefix `w` extended by `G` witnesses agreement against `A.joinBits w`
with fuel `M`. -/
theorem exists_le_forall_agreesAt_joinBits_of_mem_eval {A G : Set ℕ} {e : Code} {k v : ℕ}
    (hmem : v ∈ Code.eval (G.join A).oracle e k) (m : ℕ) :
    ∃ M ≥ m, ∀ w : List Bool, w.length = M → G.ExtendsBits w →
      Code.AgreesAt (Code.bitAnswers (A.joinBits w)) M e (fun _ => v) k := by
  obtain ⟨δ, fuel, dH, hδ, hdH, hout⟩ :=
    Code.exists_append_evaln_bitAnswers_of_mem_eval_oracle (Set.extendsBits_nil _) hmem
  rw [List.nil_append] at hδ hdH
  refine ⟨max (max m fuel) δ.length, (le_max_left m fuel).trans (le_max_left _ _),
    fun w hlen hbits => ?_⟩
  have hpre : δ <+: A.joinBits w :=
    hδ.prefix_of_length_le hbits.join_joinBits (by simp [hlen]; omega)
  exact Code.agreesAt_bitAnswers_of_prefix_of_le hpre
    ((le_max_right m fuel).trans (le_max_left _ _))
    ((Code.agreesAt_iff_of_evaln_eq_some hdH).2 hout)

/-- Extract a finite oracle witness from a convergent run of `e` on `G ⊕ A`, where `F ⊆ G` and
every new element `x ∈ G \ F` lies in `L ∩ [m, ∞)`. -/
theorem exists_agreesAt_joinBits_codeBits_of_mem_eval {A L G : Set ℕ} {F : Finset ℕ}
    {e : Code} {k v m : ℕ}
    (hsub₁ : (F : Set ℕ) ⊆ G) (hsub₂ : G ⊆ (F : Set ℕ) ∪ (L ∩ Set.Ici m))
    (hmem : v ∈ Code.eval (G.join A).oracle e k) :
    ∃ M : ℕ, m ≤ M ∧ ∃ d < 2 ^ M,
      (∀ x ∈ Finset.equivBitIndices d, m ≤ x ∧ x < M ∧ x ∈ L) ∧
      Code.AgreesAt
        (Code.bitAnswers (A.joinBits ((Finset.equivBitIndices.symm F ||| d).codeBits M)))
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
  · have hbits : G.ExtendsBits ((Finset.equivBitIndices.symm F ||| d).codeBits M) := by
      rw [Set.extendsBits_codeBits_iff]
      intro x hx
      rw [Finset.equivBitIndices_lor, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hxG => by
          by_cases hxF : x ∈ F
          · exact Or.inl hxF
          · exact Or.inr ⟨hx, hxG, hxF⟩,
        fun h => h.elim (fun hxF => hsub₁ hxF) (fun hE => hE.2.1)⟩
    exact hag _ (Nat.length_codeBits _ _) hbits

end TauCeti.Oracle.Single.Code
