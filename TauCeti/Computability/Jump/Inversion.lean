/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.OneGeneric.Basic
public import TauCeti.Computability.SetDegree
import TauCeti.Computability.Approximation.Jump
import TauCeti.Computability.Enumeration.Relative.Basic
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.Jump.Decide
import TauCeti.Computability.OneGeneric.Existence
import TauCeti.Computability.OneGeneric.Jump
import TauCeti.Computability.OneGeneric.Relative
import TauCeti.Computability.Partrec.FiniteSet
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE

/-!
# Friedberg and Shoenfield jump inversion

The jump of every degree lies above `0′`. **Friedberg's theorem** is the converse: every degree
above `0′` is a jump. More precisely, each `d ≥ 0′` is the jump of a degree `b` with `b ⊔ 0′ = d`,
so the jump of `b` is as low as the join of `b` with `0′` allows. The range of the jump on the
degrees is therefore exactly the cone above `0′`.

The degree `b` can be taken to contain a `1`-generic set `G`. Such a set satisfies `G′ ≡ᵀ G ⊕ ∅′`,
so it suffices to code a set of degree `d` into `G` so that `G ⊕ ∅′` recovers it.

**Shoenfield's theorem** characterizes the jumps of the degrees *below* `0′`: a degree `d ≥ 0′` is
the jump of a degree `b ≤ 0′` if and only if `d` contains a `Σ⁰₂` set (equivalently, a set c.e. in
`∅′`). Relativized to any oracle `Z`, every degree `d ≥ Z′` containing a `Σ⁰₂(Z)` set is the jump
of a degree `b ≤ Z′`. The construction runs computably in
`∅′` along a monotone `∅′`-computable enumeration `J_s` of `J`: column `i` of `B` follows `i ∈ J_s`
on the coordinates added past the settling time of the earlier requirements, while each stage tries
to force the least unsatisfied jump condition `e ∈ B′` using an extension that respects the columns
below `e`. Because `J_s` is monotone, `J` computes a settling time for each initial segment of
`J_s`, which lets `J` decide `B′`; conversely, column `i` of `B` is eventually constant with value
`i ∈ J`, so the Limit Lemma recovers `J` from `B′`.

Both hypotheses of Shoenfield's theorem are sharp. Every jump lies above `0′`
(`TauCeti.SetDegree.zeroJump_le_jump`), so `0 = of ∅` is `Σ⁰₂` yet not a jump. Moreover, `Σ⁰₂`
cannot be weakened to `Δ⁰₃`: a `Z′`-computable set `1`-generic relative to `Z` yields a
`Σ⁰₁(Z)`-avoiding degree strictly between `Z` and `Z′` that contains no `Σ⁰₁(Z)` set; taking
`Z = ∅′` produces a `Δ⁰₃` degree strictly between `0′` and `0′′` containing no `Σ⁰₂` set and hence
outside `jump '' Set.Iic zeroJump`.

## Main results

* `Set.exists_isOneGeneric_jump_turingEquivalent`: every set computing `∅′` is Turing equivalent to
  the jump of a `1`-generic set.
* `TauCeti.SetDegree.exists_jump_eq_and_sup_zeroJump_eq`: every degree `d ≥ 0′` is the jump of a
  degree `b` with `b ⊔ 0′ = d`.
* `TauCeti.SetDegree.range_jump`: the range of the jump is the cone above `0′`.
* `Set.exists_turingReducible_jump_jump_turingEquivalent`: relativized Shoenfield jump inversion
  for sets (specializing at `Z = ∅` to the unrelativized statement).
* `TauCeti.SetDegree.exists_le_jump_jump_eq`,
  `TauCeti.SetDegree.exists_le_zeroJump_jump_eq`,
  `TauCeti.SetDegree.image_jump_Iic_zeroJump`: Shoenfield jump inversion for set degrees and the
  characterization of `jump '' Set.Iic zeroJump`.
* `TauCeti.SetDegree.exists_isDelta_three_notMem_image_jump_Iic_zeroJump`: a `Δ⁰₃` degree between
  `0′` and `0′′` outside `jump '' Set.Iic zeroJump`.

## References

* R. M. Friedberg, *A criterion for completeness of degrees of unsolvability*, J. Symbolic Logic 22
  (1957), 159–160.
* J. R. Shoenfield, *On degrees of unsolvability*, Ann. of Math. 69 (1959), 644–653.
* R. A. Shore, *The Turing Degrees: Global and Local Structure*, draft, 2015, Theorems 5.3.1 and
  5.3.5 and Exercise 5.3.4.
-/

public section

namespace Set

/-- **Friedberg jump inversion for sets.** Every set `D` that computes the jump of the empty set is
Turing equivalent to the jump of a `1`-generic set. -/
theorem exists_isOneGeneric_jump_turingEquivalent {D : Set ℕ}
    (hD : TuringReducible (∅ : Set ℕ).jump.oracle D.oracle) :
    ∃ G : Set ℕ, G.IsOneGeneric ∧ TuringEquivalent G.jump.oracle D.oracle := by
  obtain ⟨G, hG, hGD⟩ := exists_isOneGeneric_turingJoin_jump_empty_turingEquivalent hD
  exact ⟨G, hG, AntisymmRel.trans hG.jump_turingEquivalent hGD⟩

end Set

namespace TauCeti.SetDegree

/-- **Friedberg jump inversion.** Every degree `d ≥ 0′` is the jump of a degree `b` whose join
with `0′` is also `d`. -/
theorem exists_jump_eq_and_sup_zeroJump_eq {d : SetDegree} (hd : zeroJump ≤ d) :
    ∃ b, jump b = d ∧ b ⊔ zeroJump = d := by
  induction d using ind with | h D
  obtain ⟨G, hG, hGD⟩ := Set.exists_isOneGeneric_jump_turingEquivalent
    (of_le_of.1 (of_jump_empty.trans_le hd))
  have hjump : jump (of G) = of D := (jump_of G).trans (of_eq_of.2 hGD)
  exact ⟨of G, hjump, hG.jump_setDegreeOf_eq_sup.symm.trans hjump⟩

/-- The range of the jump is the cone of degrees `d ≥ 0′`. -/
@[simp]
theorem range_jump : Set.range jump = Set.Ici zeroJump := by
  refine Set.Subset.antisymm ?_ fun d hd => ?_
  · rintro _ ⟨b, rfl⟩
    exact zeroJump_le_jump b
  · obtain ⟨b, hb, -⟩ := exists_jump_eq_and_sup_zeroJump_eq hd
    exact ⟨b, hb⟩

end TauCeti.SetDegree

/-! ### Shoenfield jump inversion -/

namespace Set

section Shoenfield

open Encodable Denumerable TauCeti.Oracle.Single

/-- `τ` extends `σ` and, on all newly added coordinates whose column is below `k`, agrees with the
finite set coded by `F`. -/
private def Respects (σ : List Bool) (F k : ℕ) (τ : List Bool) : Prop :=
  σ <+: τ ∧ ∀ z, σ.length ≤ z → z < τ.length → z.unpair.1 < k →
    τ[z]? = some (decide (z.unpair.1 ∈ Finset.equivBitIndices F))

private theorem primrecPred_respects :
    PrimrecPred fun p : ((ℕ × List Bool) × ℕ) × List Bool =>
      Respects p.1.1.2 p.1.2 p.1.1.1 p.2 := by
  open Primrec in
  let Q := ((ℕ × List Bool) × ℕ) × List Bool
  have hpre : PrimrecPred fun p : Q => p.1.1.2 <+: p.2 :=
    List.primrecRel_isPrefix.comp (snd.comp (fst.comp fst)) snd
  have hle : PrimrecRel fun (z : ℕ) (p : Q) => p.1.1.2.length ≤ z :=
    nat_le.comp (list_length.comp (snd.comp (fst.comp (fst.comp snd)))) fst
  have hcol : Primrec fun q : ℕ × Q => q.1.unpair.1 :=
    fst.comp (unpair.comp fst)
  have hlt : PrimrecRel fun (z : ℕ) (p : Q) => z.unpair.1 < p.1.1.1 :=
    nat_lt.comp hcol (fst.comp (fst.comp (fst.comp snd)))
  have hmem : Primrec fun q : ℕ × Q =>
      decide (q.1.unpair.1 ∈ Finset.equivBitIndices q.2.1.2) :=
    mem_equivBitIndices.decide.comp (snd.comp (fst.comp snd)) hcol
  have heq : PrimrecRel fun (z : ℕ) (p : Q) =>
      p.2[z]? = some (decide (z.unpair.1 ∈ Finset.equivBitIndices p.1.2)) :=
    Primrec.eq.comp (list_getElem?.comp (snd.comp snd) fst) (option_some.comp hmem)
  have hbody : PrimrecRel fun (z : ℕ) (p : Q) =>
      p.1.1.2.length ≤ z → z.unpair.1 < p.1.1.1 →
        p.2[z]? = some (decide (z.unpair.1 ∈ Finset.equivBitIndices p.1.2)) :=
    (PrimrecPred.or hle.not (PrimrecPred.or hlt.not heq)).of_eq fun _ => by
      simp only [imp_iff_not_or]
  have hall : PrimrecPred fun p : Q =>
      ∀ z ∈ List.range p.2.length, p.1.1.2.length ≤ z → z.unpair.1 < p.1.1.1 →
        p.2[z]? = some (decide (z.unpair.1 ∈ Finset.equivBitIndices p.1.2)) :=
    hbody.forall_mem_list.comp (list_range.comp (list_length.comp snd)) Primrec.id
  exact (hpre.and hall).of_eq fun p => by
    simp only [Respects, List.mem_range]
    exact and_congr_right fun _ => forall_congr' fun z =>
      ⟨fun h hlo hhi hcol => h hhi hlo hcol, fun h hhi hlo hcol => h hlo hhi hcol⟩

private theorem Respects.refl (σ : List Bool) (F k : ℕ) : Respects σ F k σ :=
  ⟨List.prefix_refl σ, fun _ h₁ h₂ _ => by omega⟩

private theorem Respects.mono_k {σ τ : List Bool} {F k k' : ℕ} (h : Respects σ F k' τ)
    (hk : k ≤ k') : Respects σ F k τ :=
  ⟨h.1, fun z h₁ h₂ hc => h.2 z h₁ h₂ (lt_of_lt_of_le hc hk)⟩

private theorem Respects.trans {σ τ₁ τ₂ : List Bool} {F F' k k' : ℕ}
    (h₁ : Respects σ F k τ₁) (h₂ : Respects τ₁ F' k' τ₂) (hk : k ≤ k')
    (hF : ∀ i < k, i ∈ Finset.equivBitIndices F ↔ i ∈ Finset.equivBitIndices F') :
    Respects σ F k τ₂ := by
  refine ⟨h₁.1.trans h₂.1, fun z hlo hhi hcol => ?_⟩
  by_cases hz : z < τ₁.length
  · obtain ⟨δ, rfl⟩ := h₂.1
    rw [List.getElem?_append_left hz]
    exact h₁.2 z hlo hz hcol
  · rw [h₂.2 z (not_lt.1 hz) hhi (lt_of_lt_of_le hcol hk)]
    exact congrArg some (decide_eq_decide.2 (hF _ hcol).symm)

private theorem Respects.concat_decide (σ : List Bool) (F k : ℕ) :
    Respects σ F k (σ ++ [decide (σ.length.unpair.1 ∈ Finset.equivBitIndices F)]) := by
  refine ⟨List.prefix_append _ _, fun z hlo hhi _ => ?_⟩
  have hz : z = σ.length := by simp at hhi; omega
  subst hz
  simp

/-- Relation selecting a column-respecting extension `τ` on which `e` converges at `e` in some
fuel. -/
private theorem rePred_extRel :
    REPred fun p : ((ℕ × List Bool) × ℕ) × List Bool =>
      Respects p.1.1.2 p.1.2 p.1.1.1 p.2 ∧
        ∃ fuel, (Code.evaln (Code.bitAnswers p.2) fuel
          (ofNat Code p.1.1.1) p.1.1.1).isSome :=
  REPred.and primrecPred_respects.computablePred.to_re <|
    Code.rePred_exists_isSome_evaln_bitAnswers.comp <|
      (((Primrec.ofNat Code).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair <|
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd).to_comp

private noncomputable def findExt (e : ℕ) (σ : List Bool) (F : ℕ) : Part (List Bool) :=
  rePred_extRel.exists_partrec_choice.choose ((e, σ), F)

open Classical in
private noncomputable def tryForce (e : ℕ) (σ : List Bool) (F : ℕ) : Option (List Bool) :=
  (findExt e σ F).toOption

private theorem partrec_findExt :
    Partrec fun q : (ℕ × List Bool) × ℕ => findExt q.1.1 q.1.2 q.2 :=
  rePred_extRel.exists_partrec_choice.choose_spec.1

private theorem computableIn_tryForce (Z : Set ℕ) :
    ComputableIn {Z.jump.oracle} fun q : (ℕ × List Bool) × ℕ => tryForce q.1.1 q.1.2 q.2 := by
  classical
  exact partrec_findExt.computableIn_jump_toOption Z

private theorem respects_and_exists_evaln_of_tryForce_eq_some {e : ℕ} {σ τ : List Bool} {F : ℕ}
    (h : tryForce e σ F = some τ) :
    Respects σ F e τ ∧
      ∃ fuel d, Code.evaln (Code.bitAnswers τ) fuel (ofNat Code e) e = some d := by
  classical
  have hτ : τ ∈ findExt e σ F := Part.toOption_eq_some_iff.1 (by simpa [tryForce] using h)
  obtain ⟨hr, fuel, hs⟩ :=
    rePred_extRel.exists_partrec_choice.choose_spec.2.2 ((e, σ), F) τ hτ
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨hr, fuel, d, hd⟩

private theorem respects_and_mem_jump_of_tryForce_eq_some {e : ℕ} {σ τ : List Bool} {F : ℕ}
    (h : tryForce e σ F = some τ) :
    Respects σ F e τ ∧ ∀ B : Set ℕ, B.ExtendsBits τ → e ∈ B.jump := by
  obtain ⟨hresp, _fuel, d, hd⟩ := respects_and_exists_evaln_of_tryForce_eq_some h
  exact ⟨hresp, fun B hB => mem_jump.2 <|
    Part.dom_iff_mem.2 ⟨d.output, Code.mem_eval_oracle_of_evaln_bitAnswers hB hd⟩⟩

private theorem evaln_eq_none_of_tryForce_eq_none {e : ℕ} {σ : List Bool} {F : ℕ}
    (h : tryForce e σ F = none) {τ : List Bool} (hτ : Respects σ F e τ) (fuel : ℕ) :
    Code.evaln (Code.bitAnswers τ) fuel (ofNat Code e) e = none := by
  classical
  by_contra hne
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hne
  have hdom : (findExt e σ F).Dom :=
    (rePred_extRel.exists_partrec_choice.choose_spec.2.1 ((e, σ), F)).2
      ⟨τ, hτ, fuel, by simp [hd]⟩
  exact Part.toOption_eq_none_iff.1 (by simpa [tryForce] using h) hdom

private theorem primrecRel_mem_list : PrimrecRel fun (l : List ℕ) (x : ℕ) => x ∈ l :=
  Primrec.eq.exists_mem_list.of_eq fun _ _ => by simp

/-- Search for the least unsatisfied `e < k` for which `tryForce e σ F` succeeds. -/
private noncomputable def findReq (σ : List Bool) (sat : List ℕ) (F k : ℕ) :
    Option (ℕ × List Bool) :=
  ((List.range k).find? fun e => !decide (e ∈ sat) && (tryForce e σ F).isSome).bind fun e =>
    (tryForce e σ F).map (e, ·)

private theorem computableIn_findReq (Z : Set ℕ) :
    ComputableIn {Z.jump.oracle} fun p : ((List Bool × List ℕ) × ℕ) × ℕ =>
      findReq p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  let A := (List Bool × List ℕ) × ℕ
  let elig (a : A) (e : ℕ) : Bool := !decide (e ∈ a.1.2) && (tryForce e a.1.1 a.2).isSome
  have helig : ComputableIn₂ {Z.jump.oracle} elig := by
    have hnotmem : ComputableIn {Z.jump.oracle} fun q : A × ℕ => !decide (q.2 ∈ q.1.1.2) :=
      (Primrec.not.comp <| primrecRel_mem_list.decide.comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).computableIn
    have htryArgs : ComputableIn {Z.jump.oracle} fun q : A × ℕ => ((q.2, q.1.1.1), q.1.2) :=
      (ComputableIn.snd.pair (ComputableIn.fst.comp (ComputableIn.fst.comp ComputableIn.fst))).pair
        (ComputableIn.snd.comp ComputableIn.fst)
    have htf : ComputableIn {Z.jump.oracle} fun q : A × ℕ => tryForce q.2 q.1.1.1 q.1.2 :=
      RecursiveIn.of_eq ((computableIn_tryForce Z).comp htryArgs) fun _ => rfl
    have htry : ComputableIn {Z.jump.oracle} fun q : A × ℕ => (tryForce q.2 q.1.1.1 q.1.2).isSome :=
      (Primrec.option_isSome (α := List Bool)).computableIn.comp htf
    exact RecursiveIn.of_eq (Primrec.and.computableIn.comp (hnotmem.pair htry))
      fun q => congrArg Part.some <| by cases (!decide (q.2 ∈ q.1.1.2)) <;> rfl
  have hbind : ComputableIn₂ {Z.jump.oracle} fun (p : A × ℕ) (e : ℕ) =>
      (tryForce e p.1.1.1 p.1.2).map (e, ·) := by
    have hargs : ComputableIn {Z.jump.oracle} fun r : (A × ℕ) × ℕ =>
        ((r.2, r.1.1.1.1), r.1.1.2) :=
      (ComputableIn.snd.pair
        (ComputableIn.fst.comp
          (ComputableIn.fst.comp (ComputableIn.fst.comp ComputableIn.fst)))).pair
        (ComputableIn.snd.comp (ComputableIn.fst.comp ComputableIn.fst))
    exact ((computableIn_tryForce Z).comp hargs).option_map
      (ComputableIn.snd.comp ComputableIn.fst |>.pair ComputableIn.snd)
  exact helig.list_range_find?.option_bind hbind

private theorem mem_or_tryForce_eq_none_of_findReq_eq_none {σ : List Bool} {sat : List ℕ} {F k : ℕ}
    (h : findReq σ sat F k = none) {e : ℕ} (he : e < k) :
    e ∈ sat ∨ tryForce e σ F = none := by
  by_contra h'
  push Not at h'
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 h'.2
  have his : ((List.range k).find? fun i => !decide (i ∈ sat) && (tryForce i σ F).isSome).isSome :=
    List.find?_isSome.2 ⟨e, List.mem_range.2 he, by simp [h'.1, hτ]⟩
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 his
  have hcond := (List.find?_range_eq_some.1 he').1
  rw [Bool.and_eq_true, Option.isSome_iff_exists] at hcond
  obtain ⟨τ', hτ'⟩ := hcond.2
  simp [findReq, he', hτ'] at h

private theorem spec_of_findReq_eq_some {σ : List Bool} {sat : List ℕ} {F k e : ℕ} {τ : List Bool}
    (h : findReq σ sat F k = some (e, τ)) :
    e < k ∧ e ∉ sat ∧ tryForce e σ F = some τ ∧
      ∀ e' < e, e' ∈ sat ∨ tryForce e' σ F = none := by
  simp only [findReq, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨w, hfind, τ', htry, heq1, heq2⟩ := h
  subst heq1 heq2
  obtain ⟨hcond, he, hmin⟩ := List.find?_range_eq_some.1 hfind
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
  refine ⟨List.mem_range.1 he, hcond.1, htry, fun e' he' => ?_⟩
  have hm := hmin e' he'
  rw [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_iff] at hm
  exact hm.imp_right fun hnone => by simpa using hnone

/-- One step of the Shoenfield construction: try to satisfy the least eligible jump requirement
`e ≤ s`, then append the column bit from the current approximation `F s`. -/
private noncomputable def shoenfieldStep (F : ℕ → ℕ) (s : ℕ) (st : List Bool × List ℕ) :
    List Bool × List ℕ :=
  match findReq st.1 st.2 (F s) (s + 1) with
  | some (e, τ) => (τ ++ [decide (τ.length.unpair.1 ∈ Finset.equivBitIndices (F s))], e :: st.2)
  | none => (st.1 ++ [decide (st.1.length.unpair.1 ∈ Finset.equivBitIndices (F s))], st.2)

private noncomputable def shoenfieldState (F : ℕ → ℕ) (s : ℕ) : List Bool × List ℕ :=
  Nat.rec ([], []) (shoenfieldStep F) s

private theorem shoenfieldState_succ (F : ℕ → ℕ) (s : ℕ) :
    shoenfieldState F (s + 1) = shoenfieldStep F s (shoenfieldState F s) := rfl

private theorem computableIn_shoenfieldState {Z : Set ℕ} {F : ℕ → ℕ}
    (hF : ComputableIn {Z.jump.oracle} F) :
    ComputableIn {Z.jump.oracle} (shoenfieldState F) := by
  have hcolbit : Primrec fun p : ℕ × List Bool =>
      p.2 ++ [decide (p.2.length.unpair.1 ∈ Finset.equivBitIndices p.1)] :=
    Primrec.list_concat.comp Primrec.snd (Primrec.mem_equivBitIndices.decide.comp
      Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp
        (Primrec.list_length.comp Primrec.snd))))
  have hstep_comb : Primrec fun p : (ℕ × (List Bool × List ℕ)) × Option (ℕ × List Bool) =>
      match p.2 with
      | some (e, τ) =>
        (τ ++ [decide (τ.length.unpair.1 ∈ Finset.equivBitIndices p.1.1)], e :: p.1.2.2)
      | none =>
        (p.1.2.1 ++ [decide (p.1.2.1.length.unpair.1 ∈ Finset.equivBitIndices p.1.1)],
          p.1.2.2) := by
    have hnone : Primrec
        fun p : (ℕ × (List Bool × List ℕ)) × Option (ℕ × List Bool) =>
          (p.1.2.1 ++ [decide (p.1.2.1.length.unpair.1 ∈ Finset.equivBitIndices p.1.1)],
            p.1.2.2) :=
      (hcolbit.comp ((Primrec.fst.comp Primrec.fst).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).pair
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hsome : Primrec₂
        fun (p : (ℕ × (List Bool × List ℕ)) × Option (ℕ × List Bool)) (r : ℕ × List Bool) =>
          (r.2 ++ [decide (r.2.length.unpair.1 ∈ Finset.equivBitIndices p.1.1)],
            r.1 :: p.1.2.2) :=
      ((hcolbit.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.comp Primrec.snd))).pair
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))).to₂
    exact (Primrec.option_casesOn Primrec.snd hnone hsome).of_eq fun p => by
      cases p.2 <;> rfl
  have hfst_snd : Primrec fun p : ℕ × (ℕ × (List Bool × List ℕ)) => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hsnd_snd : Primrec fun p : ℕ × (ℕ × (List Bool × List ℕ)) => p.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hsucc : Primrec fun p : ℕ × (ℕ × (List Bool × List ℕ)) => p.2.1 + 1 :=
    Primrec.succ.comp hfst_snd
  have hFp := ComputableIn.comp hF hfst_snd.computableIn
  have hreqArgs :=
    ComputableIn.pair (ComputableIn.pair hsnd_snd.computableIn hFp) hsucc.computableIn
  have hreq := ComputableIn.comp (computableIn_findReq Z) hreqArgs
  have hcombArgs := ComputableIn.pair (ComputableIn.pair hFp hsnd_snd.computableIn) hreq
  have hstep := ComputableIn.comp hstep_comb.computableIn hcombArgs
  unfold shoenfieldState
  refine ComputableIn.nat_rec ComputableIn.id (ComputableIn.const ([], []))
    (h := fun (_ : ℕ) (q : ℕ × (List Bool × List ℕ)) => shoenfieldStep F q.1 q.2) ?_
  exact hstep

private def actsAt (F : ℕ → ℕ) (s e : ℕ) : Prop :=
  ∃ τ, findReq (shoenfieldState F s).1 (shoenfieldState F s).2 (F s) (s + 1) = some (e, τ)

private theorem respects_of_forall_not_actsAt {F : ℕ → ℕ} {s k : ℕ}
    (h : ∀ e < k, ¬actsAt F s e) :
    Respects (shoenfieldState F s).1 (F s) k (shoenfieldState F (s + 1)).1 := by
  rw [shoenfieldState_succ]
  unfold shoenfieldStep
  cases hr : findReq (shoenfieldState F s).1 (shoenfieldState F s).2 (F s) (s + 1) with
  | none => exact Respects.concat_decide _ _ _
  | some p =>
    have hke : k ≤ p.1 := not_lt.1 fun hlt => h p.1 hlt ⟨p.2, hr⟩
    have h₁ :=
      (respects_and_mem_jump_of_tryForce_eq_some (spec_of_findReq_eq_some hr).2.2.1).1.mono_k hke
    have h₂ := Respects.concat_decide p.2 (F s) k
    exact h₁.trans h₂ le_rfl (fun _ _ => Iff.rfl)

private theorem shoenfield_prefix (F : ℕ → ℕ) (s : ℕ) :
    (shoenfieldState F s).1 <+: (shoenfieldState F (s + 1)).1 :=
  (respects_of_forall_not_actsAt (F := F) (s := s) (k := 0)
    fun _ h => absurd h (Nat.not_lt_zero _)).1

private theorem shoenfield_length_lt (F : ℕ → ℕ) (s : ℕ) :
    (shoenfieldState F s).1.length < (shoenfieldState F (s + 1)).1.length := by
  rw [shoenfieldState_succ]
  unfold shoenfieldStep
  cases h : findReq (shoenfieldState F s).1 (shoenfieldState F s).2 (F s) (s + 1) with
  | none => simp
  | some p =>
    have hle :=
      (respects_and_mem_jump_of_tryForce_eq_some (spec_of_findReq_eq_some h).2.2.1).1.1.length_le
    simp; omega

private theorem shoenfield_le_length (F : ℕ → ℕ) (s : ℕ) :
    s ≤ (shoenfieldState F s).1.length :=
  (strictMono_nat_of_lt_succ (shoenfield_length_lt F)).id_le s

private theorem shoenfield_sat_subset (F : ℕ → ℕ) (s : ℕ) :
    (shoenfieldState F s).2 ⊆ (shoenfieldState F (s + 1)).2 := by
  rw [shoenfieldState_succ]
  unfold shoenfieldStep
  cases findReq (shoenfieldState F s).1 (shoenfieldState F s).2 (F s) (s + 1) with
  | none => exact fun _ h => h
  | some p => exact fun _ h => List.mem_cons_of_mem _ h

private theorem shoenfield_sat_mono (F : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    (shoenfieldState F s).2 ⊆ (shoenfieldState F t).2 := by
  induction hst with
  | refl => exact fun _ h => h
  | step _ ih => exact ih.trans (shoenfield_sat_subset F _)

private theorem shoenfield_sat_sound (F : ℕ → ℕ) (s e : ℕ)
    (he : e ∈ (shoenfieldState F s).2) :
    e ∈ (TauCeti.bitLimit fun t => (shoenfieldState F t).1).jump := by
  induction s with
  | zero => simp [shoenfieldState] at he
  | succ s ih =>
    rw [shoenfieldState_succ] at he
    unfold shoenfieldStep at he
    cases h : findReq (shoenfieldState F s).1 (shoenfieldState F s).2 (F s) (s + 1) with
    | none => exact ih (by simpa [h] using he)
    | some p =>
      simp only [h, List.mem_cons] at he
      rcases he with rfl | he'
      · have hτ :=
          (respects_and_mem_jump_of_tryForce_eq_some (spec_of_findReq_eq_some h).2.2.1).2
        have hB := TauCeti.extendsBits_bitLimit (shoenfield_prefix F) (s + 1)
        have hstep : (shoenfieldState F (s + 1)).1 =
            p.2 ++ [decide (p.2.length.unpair.1 ∈ Finset.equivBitIndices (F s))] := by
          rw [shoenfieldState_succ]; simp [shoenfieldStep, h]
        rw [hstep] at hB
        exact hτ _ (hB.of_prefix (List.prefix_append _ _))
      · exact ih he'

/-- If `n` is not satisfied at stage `s₁ + 1`, with `n ≤ s₁` and no requirement below `n` acting
at `s₁`, then `tryForce n` fails at stage `s₁`. -/
private theorem tryForce_eq_none_of_not_sat {F : ℕ → ℕ} {n s₁ : ℕ}
    (hn : n ≤ s₁) (hno : ∀ e < n, ¬actsAt F s₁ e)
    (hsat : n ∉ (shoenfieldState F (s₁ + 1)).2) :
    tryForce n (shoenfieldState F s₁).1 (F s₁) = none := by
  by_contra hne
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 hne
  cases hr : findReq (shoenfieldState F s₁).1 (shoenfieldState F s₁).2 (F s₁) (s₁ + 1) with
  | none =>
    rcases mem_or_tryForce_eq_none_of_findReq_eq_none hr (e := n) (by omega) with hm | hno'
    · exact hsat (shoenfield_sat_subset F s₁ hm)
    · simp [hτ] at hno'
  | some p =>
    rcases lt_trichotomy p.1 n with hlt | heq | hgt
    · exact hno p.1 hlt ⟨p.2, hr⟩
    · refine hsat ?_
      rw [shoenfieldState_succ]
      simp [shoenfieldStep, hr, heq]
    · rcases (spec_of_findReq_eq_some hr).2.2.2 n hgt with hm | hno'
      · exact hsat (shoenfield_sat_subset F s₁ hm)
      · simp [hτ] at hno'

/-- If `n ≤ s₁`, no requirement below `n` acts from stage `s₁` onward, the enumeration below `n`
has settled by `s₁`, and `n` is not satisfied at `s₁ + 1`, then `n` never acts and every later
stage respects `(σ s₁, F s₁, n)`. -/
private theorem shoenfield_unsat_persist {F : ℕ → ℕ} {n s₁ : ℕ}
    (hn : n ≤ s₁) (hno : ∀ t ≥ s₁, ∀ e < n, ¬actsAt F t e)
    (hF : ∀ t ≥ s₁, ∀ i < n, i ∈ Finset.equivBitIndices (F t) ↔ i ∈ Finset.equivBitIndices (F s₁))
    (hsat : n ∉ (shoenfieldState F (s₁ + 1)).2) :
    tryForce n (shoenfieldState F s₁).1 (F s₁) = none ∧
      ∀ t ≥ s₁, Respects (shoenfieldState F s₁).1 (F s₁) n (shoenfieldState F t).1 ∧
        n ∉ (shoenfieldState F t).2 ∧ ¬actsAt F t n := by
  have hnone := tryForce_eq_none_of_not_sat hn (hno s₁ le_rfl) hsat
  refine ⟨hnone, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨Respects.refl _ _ _, fun h => hsat (shoenfield_sat_subset F s₁ h), ?_⟩
    rintro ⟨τ, hr⟩
    refine hsat ?_
    rw [shoenfieldState_succ]
    simp [shoenfieldStep, hr]
  | succ t ht iht =>
    have hstep := respects_of_forall_not_actsAt (F := F) (s := t) (k := n) (hno t ht)
    have hresp' : Respects (shoenfieldState F s₁).1 (F s₁) n (shoenfieldState F (t + 1)).1 :=
      iht.1.trans hstep le_rfl fun i hi => (hF t ht i hi).symm
    have hna' : ¬actsAt F (t + 1) n := by
      rintro ⟨τ, hr⟩
      obtain ⟨hτ, fuel, d, hd⟩ :=
        respects_and_exists_evaln_of_tryForce_eq_some (spec_of_findReq_eq_some hr).2.2.1
      have hτ' : Respects (shoenfieldState F s₁).1 (F s₁) n τ :=
        hresp'.trans hτ le_rfl fun i hi => (hF (t + 1) (by omega) i hi).symm
      simp [evaln_eq_none_of_tryForce_eq_none hnone hτ' fuel] at hd
    have hns' : n ∉ (shoenfieldState F (t + 1)).2 := by
      rw [shoenfieldState_succ]
      unfold shoenfieldStep
      cases hr : findReq (shoenfieldState F t).1 (shoenfieldState F t).2 (F t) (t + 1) with
      | none => exact iht.2.1
      | some p =>
        simp only [List.mem_cons, not_or]
        exact ⟨fun heq => iht.2.2 ⟨p.2, heq ▸ hr⟩, iht.2.1⟩
    exact ⟨hresp', hns', hna'⟩

/-- Settling clock built from a finite-prefix stabilization modulus `f`. -/
private def shoenfieldSettle (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun n m => max (max m n) (f n) + 1)

private theorem shoenfieldSettle_succ (f : ℕ → ℕ) (n : ℕ) :
    shoenfieldSettle f (n + 1) = max (max (shoenfieldSettle f n) n) (f n) + 1 := rfl

private theorem shoenfield_settle_unsat_persist {J : Set ℕ} {J_s : ℕ → Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ n s, f n ≤ s → ∀ x < n, x ∈ J_s s ↔ x ∈ J) {n : ℕ}
    (hno : ∀ t ≥ max (max (shoenfieldSettle f n) n) (f n),
      ∀ e < n, ¬actsAt (fun s => Finset.equivBitIndices.symm (J_s s)) t e)
    (hnsat : n ∉ (shoenfieldState (fun s => Finset.equivBitIndices.symm (J_s s))
      (shoenfieldSettle f (n + 1))).2) :
    let F : ℕ → ℕ := fun s => Finset.equivBitIndices.symm (J_s s)
    let s₁ := max (max (shoenfieldSettle f n) n) (f n)
    tryForce n (shoenfieldState F s₁).1 (F s₁) = none ∧
      ∀ t ≥ s₁, Respects (shoenfieldState F s₁).1 (F s₁) n (shoenfieldState F t).1 ∧
        n ∉ (shoenfieldState F t).2 ∧ ¬actsAt F t n := by
  intro F s₁
  rw [shoenfieldSettle_succ] at hnsat
  have hF : ∀ t ≥ s₁, ∀ i < n,
      i ∈ Finset.equivBitIndices (F t) ↔ i ∈ Finset.equivBitIndices (F s₁) :=
    fun t ht i hi => by
      simp only [F, Equiv.apply_symm_apply]
      exact (hf n t (by omega) i hi).trans (hf n s₁ (by omega) i hi).symm
  exact shoenfield_unsat_persist (F := F) (n := n) (s₁ := s₁) (by omega) hno hF hnsat

private theorem shoenfield_settle_no_actsAt {J : Set ℕ} {J_s : ℕ → Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ n s, f n ≤ s → ∀ x < n, x ∈ J_s s ↔ x ∈ J) :
    let F : ℕ → ℕ := fun s => Finset.equivBitIndices.symm (J_s s)
    ∀ n s, shoenfieldSettle f n ≤ s → ∀ e < n, ¬actsAt F s e := by
  intro F n
  induction n with
  | zero => intro _ _ _ he; exact absurd he (Nat.not_lt_zero _)
  | succ n ih =>
    by_cases hsat : n ∈ (shoenfieldState F (shoenfieldSettle f (n + 1))).2
    · intro s hs e he
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
      · rw [shoenfieldSettle_succ] at hs
        exact ih s (by omega) e he
      · exact fun ⟨_, hr⟩ => (spec_of_findReq_eq_some hr).2.1
          (shoenfield_sat_mono F hs hsat)
    · have hpers := (shoenfield_settle_unsat_persist hf
        (fun t ht => ih t (by omega)) hsat).2
      intro s hs e he
      rw [shoenfieldSettle_succ] at hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
      · exact ih s (by omega) e he
      · exact (hpers s (by omega)).2.2

private theorem shoenfield_mem_jump_iff {J : Set ℕ} {J_s : ℕ → Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ n s, f n ≤ s → ∀ x < n, x ∈ J_s s ↔ x ∈ J) (n : ℕ) :
    let F : ℕ → ℕ := fun s => Finset.equivBitIndices.symm (J_s s)
    n ∈ (TauCeti.bitLimit fun t => (shoenfieldState F t).1).jump ↔
      n ∈ (shoenfieldState F (shoenfieldSettle f (n + 1))).2 := by
  intro F
  refine ⟨fun hmem => ?_, shoenfield_sat_sound F _ n⟩
  by_contra hnsat
  set s₁ := max (max (shoenfieldSettle f n) n) (f n)
  obtain ⟨hnone, hpers⟩ := shoenfield_settle_unsat_persist hf
    (fun t ht => shoenfield_settle_no_actsAt hf n t (by omega)) hnsat
  obtain ⟨_, hy⟩ := Part.dom_iff_mem.1 (mem_jump.1 hmem)
  obtain ⟨k, d, -, hrun⟩ := Code.exists_evaln_bitAnswers_of_mem_eval_oracle hy
  set s := max s₁ k
  have hbit : Code.evaln (Code.bitAnswers (shoenfieldState F s).1) k (ofNat Code n) n = some d :=
    hrun (TauCeti.extendsBits_bitLimit (shoenfield_prefix F) s)
      ((le_max_right s₁ k).trans (shoenfield_le_length F s))
  have hno_run := evaln_eq_none_of_tryForce_eq_none hnone (hpers s (le_max_left s₁ k)).1 k
  exact Option.some_ne_none d (hbit.symm.trans hno_run)

private theorem shoenfield_computableIn_settle {J : Set ℕ} {f : ℕ → ℕ}
    (hf : ComputableIn {J.oracle} f) :
    ComputableIn {J.oracle} (shoenfieldSettle f) := by
  have hstep : ComputableIn₂ {J.oracle} fun (_ : ℕ) (p : ℕ × ℕ) =>
      max (max p.2 p.1) (f p.1) + 1 :=
    Primrec.succ.computableIn.comp <| Primrec.nat_max.computableIn.comp <|
      (Primrec.nat_max.computableIn.comp
        ((ComputableIn.snd.comp ComputableIn.snd).pair
          (ComputableIn.fst.comp ComputableIn.snd))).pair
        (hf.comp (ComputableIn.fst.comp ComputableIn.snd))
  exact (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const 0) hstep).of_eq fun _ => rfl

private theorem shoenfield_jump_turingReducible {Z J : Set ℕ}
    {J_s : ℕ → Finset ℕ} {f : ℕ → ℕ}
    (hF : ComputableIn {Z.jump.oracle} fun s => Finset.equivBitIndices.symm (J_s s))
    (hf_comp : ComputableIn {J.oracle} f)
    (hf : ∀ n s, f n ≤ s → ∀ x < n, x ∈ J_s s ↔ x ∈ J)
    (hJ' : TuringReducible Z.jump.oracle J.oracle) :
    let F : ℕ → ℕ := fun s => Finset.equivBitIndices.symm (J_s s)
    TuringReducible (TauCeti.bitLimit fun s => (shoenfieldState F s).1).jump.oracle J.oracle := by
  classical
  intro F
  set B := TauCeti.bitLimit fun s => (shoenfieldState F s).1
  refine (B.jump.turingReducible_iff_computableIn_decide_mem J.oracle).2 ?_
  have hstJ : ComputableIn {J.oracle} (shoenfieldState F) :=
    (computableIn_shoenfieldState hF).subst fun _ h => (Set.mem_singleton_iff.1 h) ▸ hJ'
  have hsettle := shoenfield_computableIn_settle hf_comp
  have hdec : ComputableIn {J.oracle} fun n =>
      decide (n ∈ (shoenfieldState F (shoenfieldSettle f (n + 1))).2) :=
    primrecRel_mem_list.decide.computableIn.comp <|
      (ComputableIn.snd.comp (hstJ.comp (hsettle.comp Primrec.succ.computableIn))).pair
        ComputableIn.id
  exact hdec.of_eq fun n => congrArg Part.some <| Bool.eq_iff_iff.2 <| by
    have hiff : n ∈ B.jump ↔ n ∈ (shoenfieldState F (shoenfieldSettle f (n + 1))).2 :=
      shoenfield_mem_jump_iff hf n
    dsimp only
    rw [decide_eq_true_eq, decide_eq_true_eq, hiff]

private theorem shoenfield_turingReducible_jump {J : Set ℕ}
    {J_s : ℕ → Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ n s, f n ≤ s → ∀ x < n, x ∈ J_s s ↔ x ∈ J) :
    let F : ℕ → ℕ := fun s => Finset.equivBitIndices.symm (J_s s)
    TuringReducible J.oracle (TauCeti.bitLimit fun s => (shoenfieldState F s).1).jump.oracle := by
  classical
  intro F
  set B := TauCeti.bitLimit fun s => (shoenfieldState F s).1
  set settle := shoenfieldSettle f
  refine TauCeti.Approximation.turingReducible_jump_iff_exists_converges.2
    ⟨fun y i => B.indicator 1 (Nat.pair i y),
      B.computableIn_indicator.comp (Primrec₂.natPair.comp Primrec.snd Primrec.fst).computableIn,
      TauCeti.Approximation.converges_iff_eventually.2 fun i =>
        Filter.eventually_atTop.2 ⟨(shoenfieldState F (settle (i + 2))).1.length, fun y hy => ?_⟩⟩
  set s₀ := settle (i + 2)
  set z := Nat.pair i y
  have hz_ge : (shoenfieldState F s₀).1.length ≤ z := hy.trans (Nat.right_le_pair i y)
  obtain ⟨s, hs₀_le, hs_lo, hs_hi⟩ :=
    (strictMono_nat_of_lt_succ (shoenfield_length_lt F)).tendsto_atTop.exists_le_lt_succ hz_ge
  have hresp := respects_of_forall_not_actsAt (F := F) (s := s) (k := i + 1)
    fun e he => shoenfield_settle_no_actsAt hf (i + 2) s hs₀_le e (by omega)
  have hget : (shoenfieldState F (s + 1)).1[z]? = some (decide (i ∈ J_s s)) := by
    simpa [z, F] using hresp.2 z hs_lo hs_hi (by simp [z])
  have hJeq : i ∈ J_s s ↔ i ∈ J := by
    have hf_le : f (i + 1) ≤ s := by
      have : f (i + 1) < s₀ := by
        rw [show s₀ = _ from shoenfieldSettle_succ f (i + 1)]; omega
      omega
    exact hf (i + 1) s hf_le i (Nat.lt_succ_self i)
  have hmemB : z ∈ B ↔ i ∈ J :=
    ((TauCeti.extendsBits_bitLimit (shoenfield_prefix F) (s + 1)).mem_iff hget).trans
      (by simp [hJeq])
  by_cases hiJ : i ∈ J <;> simp [hiJ, hmemB.2, hmemB]

/-- **Relativized Shoenfield jump inversion.** For every oracle `Z` and every `Σ⁰₂(Z)` set `J`
computing `Z′`, there is a set `B ≤ᵀ Z′` with `B′ ≡ᵀ J`. -/
theorem exists_turingReducible_jump_jump_turingEquivalent {Z J : Set ℕ}
    (hJ : TauCeti.ArithmeticalHierarchy.IsSigma Z 2 (· ∈ J))
    (hJ' : TuringReducible Z.jump.oracle J.oracle) :
    ∃ B : Set ℕ, TuringReducible B.oracle Z.jump.oracle ∧
      TuringEquivalent B.jump.oracle J.oracle := by
  classical
  have hJ1 : TauCeti.ArithmeticalHierarchy.IsSigma Z.jump 1 (· ∈ J) :=
    TauCeti.ArithmeticalHierarchy.isSigma_two_iff_isSigma_one_jump.1 hJ
  obtain ⟨J_s, hmono, -, hF, hlim⟩ := TauCeti.Enumeration.isSigma_one_iff_exists_stages.1 hJ1
  have hFJ : ComputableIn {J.oracle} fun s => Finset.equivBitIndices.symm (J_s s) :=
    hF.subst fun _ h => (Set.mem_singleton_iff.1 h) ▸ hJ'
  obtain ⟨f, hf_comp, hf⟩ := TauCeti.Enumeration.exists_computableIn_stabilizes hmono
    (TauCeti.computableIn_mem_of_computableIn_equivBitIndices hFJ) hlim
  let F : ℕ → ℕ := fun s => Finset.equivBitIndices.symm (J_s s)
  refine ⟨TauCeti.bitLimit fun s => (shoenfieldState F s).1, ?_,
    shoenfield_jump_turingReducible hF hf_comp hf hJ',
    shoenfield_turingReducible_jump hf⟩
  exact TauCeti.turingReducible_bitLimit_of_computableIn (shoenfield_prefix F)
    (TauCeti.exists_lt_length_of_lt_succ (shoenfield_length_lt F))
    (Primrec.fst.computableIn.comp (computableIn_shoenfieldState hF))

end Shoenfield

end Set

namespace TauCeti.SetDegree

/-- **Relativized Shoenfield jump inversion.** For every oracle `Z` and every `Σ⁰₂(Z)` set `J` with
`jump (of Z) ≤ of J`, there is a degree `b ≤ jump (of Z)` with `jump b = of J`. -/
theorem exists_le_jump_jump_eq {Z J : Set ℕ}
    (hJ : ArithmeticalHierarchy.IsSigma Z 2 (· ∈ J)) (hJ' : jump (of Z) ≤ of J) :
    ∃ b ≤ jump (of Z), jump b = of J := by
  obtain ⟨B, hB, hBJ⟩ := Set.exists_turingReducible_jump_jump_turingEquivalent hJ
    (of_le_of.1 ((jump_of Z).symm.trans_le hJ'))
  exact ⟨of B, (of_le_of.2 hB).trans_eq (jump_of Z).symm, (jump_of B).trans (of_eq_of.2 hBJ)⟩

/-- **Shoenfield jump inversion.** Every `Σ⁰₂` set `J` with `0′ ≤ of J` has the same degree as the
jump of some degree `b ≤ 0′`. -/
theorem exists_le_zeroJump_jump_eq {J : Set ℕ}
    (hJ : ArithmeticalHierarchy.IsSigma ∅ 2 (· ∈ J)) (hJ' : zeroJump ≤ of J) :
    ∃ b ≤ zeroJump, jump b = of J := by
  have := exists_le_jump_jump_eq (Z := ∅) hJ (by rwa [of_empty, jump_bot])
  rwa [of_empty, jump_bot] at this

/-- **The jumps of the degrees below `0′`** are exactly the degrees `d ≥ 0′` containing a `Σ⁰₂`
set. -/
theorem image_jump_Iic_zeroJump :
    jump '' Set.Iic zeroJump =
      {d | zeroJump ≤ d ∧ ∃ J : Set ℕ, ArithmeticalHierarchy.IsSigma ∅ 2 (· ∈ J) ∧ of J = d} := by
  ext d
  constructor
  · rintro ⟨b, hb, rfl⟩
    induction b using ind with | h B
    refine ⟨zeroJump_le_jump (of B), B.jump,
      ArithmeticalHierarchy.isSigma_two_jump_of_turingReducible_jump
        (of_le_of.1 (hb.trans_eq of_jump_empty.symm)),
      (jump_of B).symm⟩
  · rintro ⟨hd, J, hJ, rfl⟩
    obtain ⟨b, hb, hjb⟩ := exists_le_zeroJump_jump_eq hJ hd
    exact ⟨b, hb, hjb⟩

/-- **`Σ⁰₂` cannot be weakened to `Δ⁰₃` in Shoenfield jump inversion.** There is a `Δ⁰₃` set `D`
with `0′ < of D ≤ 0′′` such that no `Σ⁰₂` set has degree `of D`, so `of D ∉ jump '' Set.Iic 0′`. -/
theorem exists_isDelta_three_notMem_image_jump_Iic_zeroJump :
    ∃ D : Set ℕ, ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ D) ∧
      zeroJump < of D ∧ of D ≤ jump zeroJump ∧
      (∀ W : Set ℕ, ArithmeticalHierarchy.IsSigma ∅ 2 (· ∈ W) → of W ≠ of D) ∧
      of D ∉ jump '' Set.Iic zeroJump := by
  set Z : Set ℕ := (∅ : Set ℕ).jump
  obtain ⟨D, hZD, hDZ', hnot, hS1⟩ :=
    Set.exists_turingReducible_jump_forall_isSigma_one_turingReducible Z
  have hD_delta3 : ArithmeticalHierarchy.IsDelta ∅ 3 (· ∈ D) :=
    ArithmeticalHierarchy.isDelta_succ_mem_iff_turingReducible_iterate_jump (Z := ∅) (n := 2) |>.2
      (by simpa [Z, Function.iterate_succ_apply] using hDZ')
  have hlt : zeroJump < of D :=
    lt_of_le_of_ne (of_jump_empty ▸ of_le_of.2 hZD) fun h =>
      hnot (of_le_of.1 (h.symm.le.trans_eq of_jump_empty.symm))
  have hle : of D ≤ jump zeroJump := by
    rw [← of_jump_empty, jump_of]
    exact of_le_of.2 hDZ'
  have hnoS2 : ∀ W : Set ℕ, ArithmeticalHierarchy.IsSigma ∅ 2 (· ∈ W) → of W ≠ of D := by
    intro W hW heq
    have hW1 : ArithmeticalHierarchy.IsSigma Z 1 (· ∈ W) :=
      ArithmeticalHierarchy.isSigma_two_iff_isSigma_one_jump.1 hW
    have hWZ : TuringReducible W.oracle Z.oracle := hS1 W hW1 (of_le_of.1 heq.le)
    exact hnot ((of_le_of.1 heq.ge).trans hWZ)
  refine ⟨D, hD_delta3, hlt, hle, hnoS2, fun hmem => ?_⟩
  rw [image_jump_Iic_zeroJump] at hmem
  obtain ⟨-, J, hJ, hJD⟩ := hmem
  exact hnoS2 J hJ hJD

end TauCeti.SetDegree
