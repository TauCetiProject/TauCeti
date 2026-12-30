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
import TauCeti.Computability.Partrec.Search
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.BitString
import TauCeti.Computability.SingleOracle.Relative

/-!
# Friedberg and Shoenfield jump inversion

The jump of every degree lies above `0′`. **Friedberg's theorem** is the converse: every degree
above `0′` is a jump. More precisely, each `d ≥ 0′` is the jump of a degree `b` with `b ⊔ 0′ = d`,
so the jump of `b` is as low as the join of `b` with `0′` allows. The range of the jump on the
degrees is therefore exactly the cone above `0′`.

The degree `b` can be taken to contain a `1`-generic set `G`. Such a set satisfies `G′ ≡ᵀ G ⊕ ∅′`,
so it suffices to code a set of degree `d` into `G` so that `G ⊕ ∅′` recovers it.

**Shoenfield's theorem** characterizes the jumps of the degrees *below* `0′` (and, relativized,
below `Z′` for any oracle `Z`): a degree `d ≥ 0′` is the jump of a degree `b ≤ 0′` if and only if
`d` contains a `Σ⁰₂` set (equivalently, a set c.e. in `∅′`). The construction runs computably in
`∅′` along a monotone `∅′`-computable enumeration `J_s` of `J`: column `i` of `B` follows `i ∈ J_s`
on the coordinates added past the settling time of the earlier requirements, while each stage tries
to force the least unsatisfied jump condition `e ∈ B′` using an extension that respects the columns
below `e`. Because `J_s` is monotone, `J` computes a settling time for each initial segment of
`J_s`, which lets `J` decide `B′`; conversely, column `i` of `B` is eventually constant with value
`i ∈ J`, so the Limit Lemma recovers `J` from `B′`.

Both hypotheses of Shoenfield's theorem are sharp. Every jump lies above `0′`
(`TauCeti.SetDegree.zeroJump_le_jump`), so `0 = of ∅` is `Σ⁰₂` yet not a jump
(`TauCeti.SetDegree.jump_ne_bot`). Moreover, `Σ⁰₂` cannot be weakened to `Δ⁰₃`: a `Z′`-computable
set `1`-generic relative to `Z` yields a `Z`-avoiding degree strictly between `Z` and `Z′` that
contains no `Σ⁰₁(Z)` set; taking `Z = ∅′` produces a `Δ⁰₃` degree strictly between `0′` and `0′′`
containing no `Σ⁰₂` set and hence outside `jump '' Set.Iic zeroJump`.

## Main results

* `Set.exists_isOneGeneric_jump_turingEquivalent`: every set computing `∅′` is Turing equivalent to
  the jump of a `1`-generic set.
* `TauCeti.SetDegree.exists_jump_eq_and_sup_zeroJump_eq`: every degree `d ≥ 0′` is the jump of a
  degree `b` with `b ⊔ 0′ = d`.
* `TauCeti.SetDegree.range_jump`: the range of the jump is the cone above `0′`.
* `Set.isSigma_two_jump_of_turingReducible_jump`: the jump of a set computable from `Z′` is
  `Σ⁰₂(Z)`.
* `Set.exists_turingReducible_jump_jump_turingEquivalent`: relativized Shoenfield jump inversion
  for sets (specializing at `Z = ∅` to the unrelativized statement).
* `TauCeti.SetDegree.exists_le_jump_jump_eq`,
  `TauCeti.SetDegree.exists_le_zeroJump_jump_eq`,
  `TauCeti.SetDegree.image_jump_Iic_zeroJump`: Shoenfield jump inversion for set degrees and the
  characterization of `jump '' Set.Iic zeroJump`.
* `Set.exists_turingReducible_jump_forall_isSigma_one_turingReducible`,
  `TauCeti.SetDegree.exists_isDelta_three_not_mem_image_jump_Iic_zeroJump`: relativized existence
  of a degree between `Z` and `Z′` containing no `Σ⁰₁(Z)` set, and the resulting `Δ⁰₃` degree
  between `0′` and `0′′` outside `jump '' Set.Iic zeroJump`.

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

/-- Boolean check that every coordinate of the suffix `δ` placed at offset `n` whose column
`Nat.unpair.1` is below `k` agrees with the finite set coded by `F`. -/
private def respectsSuffixBool (n F k : ℕ) (δ : List Bool) : Bool :=
  (List.range δ.length).all fun i =>
    !(decide ((n + i).unpair.1 < k)) ||
      (δ[i]? == some (decide ((n + i).unpair.1 ∈ Finset.equivBitIndices F)))

/-- `τ` extends `σ` and, on all newly added coordinates whose column is below `k`, agrees with the
finite set coded by `F`. -/
private def Respects (σ : List Bool) (F k : ℕ) (τ : List Bool) : Prop :=
  σ <+: τ ∧ ∀ z, σ.length ≤ z → z < τ.length → z.unpair.1 < k →
    τ[z]? = some (decide (z.unpair.1 ∈ Finset.equivBitIndices F))

private theorem respectsSuffixBool_eq_true_iff {σ δ : List Bool} {F k : ℕ} :
    respectsSuffixBool σ.length F k δ = true ↔ Respects σ F k (σ ++ δ) := by
  simp only [respectsSuffixBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq, Respects, List.prefix_append, true_and]
  constructor
  · intro h z hlo hhi hcol
    have hi : z - σ.length < δ.length := by simp at hhi; omega
    have hadd : σ.length + (z - σ.length) = z := by omega
    rcases h (z - σ.length) hi with hge | heq
    · exact absurd (by simpa [hadd] using hcol) hge
    · rw [List.getElem?_append_right hlo]; simpa [hadd] using heq
  · intro h i hi
    by_cases hcol : (σ.length + i).unpair.1 < k
    · right
      have hres := h (σ.length + i) (by omega) (by simp; omega) hcol
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hres
      exact hres
    · exact Or.inl hcol

private theorem primrec_respectsSuffixBool :
    Primrec fun p : ((ℕ × ℕ) × ℕ) × List Bool =>
      respectsSuffixBool p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  open Primrec in
  let Q := (((ℕ × ℕ) × ℕ) × List Bool) × ℕ
  have hcol : Primrec fun q : Q => (q.1.1.1.1 + q.2).unpair.1 :=
    fst.comp (unpair.comp (nat_add.comp (fst.comp (fst.comp (fst.comp fst))) snd))
  have hlt : Primrec fun q : Q => decide ((q.1.1.1.1 + q.2).unpair.1 < q.1.1.2) :=
    nat_lt.decide.comp hcol (snd.comp (fst.comp fst))
  have hmem : Primrec fun q : Q =>
      decide ((q.1.1.1.1 + q.2).unpair.1 ∈ Finset.equivBitIndices q.1.1.1.2) :=
    mem_equivBitIndices.decide.comp (snd.comp (fst.comp (fst.comp fst))) hcol
  have heq : Primrec fun q : Q =>
      q.1.2[q.2]? ==
        some (decide ((q.1.1.1.1 + q.2).unpair.1 ∈ Finset.equivBitIndices q.1.1.1.2)) :=
    (Primrec.eq.decide.comp (list_getElem?.comp (snd.comp fst) snd) (option_some.comp hmem)).of_eq
      fun q => by
        show decide (q.1.2[q.2]? = some _) = (q.1.2[q.2]? == some _)
        cases q.1.2[q.2]? with
        | none => rfl
        | some b =>
          cases b <;> cases (decide ((q.1.1.1.1 + q.2).unpair.1 ∈ Finset.equivBitIndices q.1.1.1.2))
            <;> rfl
  have hbody : Primrec fun q : Q =>
      !(decide ((q.1.1.1.1 + q.2).unpair.1 < q.1.1.2)) ||
        (q.1.2[q.2]? ==
          some (decide ((q.1.1.1.1 + q.2).unpair.1 ∈ Finset.equivBitIndices q.1.1.1.2))) :=
    Primrec.or.comp (Primrec.not.comp hlt) heq
  exact list_all (list_range.comp (list_length.comp snd)) hbody.to₂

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

/-- Test whether decoded `(δ, fuel)` gives a column-respecting convergent extension for `e ∈ B′`. -/
private def extTest (e : ℕ) (σ : List Bool) (F n : ℕ) : Option (List Bool) :=
  (decode (α := List Bool × ℕ) n).bind fun p =>
    if respectsSuffixBool σ.length F e p.1 &&
        (Code.evaln (Code.bitAnswers (σ ++ p.1)) p.2 (ofNat Code e) e).isSome then
      some (σ ++ p.1)
    else none

private def findExt (e : ℕ) (σ : List Bool) (F : ℕ) : Part (List Bool) :=
  Nat.rfindOpt (extTest e σ F)

open Classical in
private noncomputable def tryForce (e : ℕ) (σ : List Bool) (F : ℕ) : Option (List Bool) :=
  (findExt e σ F).toOption

private theorem partrec_findExt :
    Partrec fun q : (ℕ × List Bool) × ℕ => findExt q.1.1 q.1.2 q.2 := by
  open Primrec in
  let A := (ℕ × List Bool) × ℕ
  have hdec : Primrec₂ fun (_ : A) (n : ℕ) => decode (α := List Bool × ℕ) n :=
    (Primrec.decode.comp snd).to₂
  have hresp : Primrec fun r : A × (List Bool × ℕ) =>
      respectsSuffixBool r.1.1.2.length r.1.2 r.1.1.1 r.2.1 :=
    primrec_respectsSuffixBool.comp <|
      (((list_length.comp (snd.comp (fst.comp fst))).pair (snd.comp fst)).pair
        (fst.comp (fst.comp fst))).pair (fst.comp snd)
  have happ : Primrec fun r : A × (List Bool × ℕ) => r.1.1.2 ++ r.2.1 :=
    list_append.comp (snd.comp (fst.comp fst)) (fst.comp snd)
  have hrun : Primrec fun r : A × (List Bool × ℕ) =>
      (Code.evaln (Code.bitAnswers (r.1.1.2 ++ r.2.1)) r.2.2 (ofNat Code r.1.1.1) r.1.1.1).isSome :=
    option_isSome.comp <| Code.primrec_evaln_bitAnswers.comp <|
      happ.pair <| (snd.comp snd).pair <|
        ((Primrec.ofNat Code).comp (fst.comp (fst.comp fst))).pair (fst.comp (fst.comp fst))
  have hbody : Primrec₂ fun (q : A) (p : List Bool × ℕ) =>
      if respectsSuffixBool q.1.2.length q.2 q.1.1 p.1 &&
          (Code.evaln (Code.bitAnswers (q.1.2 ++ p.1)) p.2 (ofNat Code q.1.1) q.1.1).isSome then
        some (q.1.2 ++ p.1)
      else none :=
    Primrec₂.of_eq
      ((Primrec.cond (Primrec.and.comp hresp hrun) (option_some.comp happ) (const none)).to₂)
      fun q p => by
        dsimp only
        cases respectsSuffixBool q.1.2.length q.2 q.1.1 p.1 &&
          (Code.evaln (Code.bitAnswers (q.1.2 ++ p.1)) p.2 (ofNat Code q.1.1) q.1.1).isSome
          <;> rfl
  have htest : Computable₂ fun (q : A) (n : ℕ) => extTest q.1.1 q.1.2 q.2 n :=
    (option_bind hdec (hbody.comp (fst.comp fst) snd).to₂).to_comp
  exact Partrec.rfindOpt htest

private theorem computableIn_tryForce (Z : Set ℕ) :
    ComputableIn {Z.jump.oracle} fun q : (ℕ × List Bool) × ℕ => tryForce q.1.1 q.1.2 q.2 := by
  classical
  exact partrec_findExt.computableIn_jump_toOption Z

private theorem tryForce_eq_some {e : ℕ} {σ τ : List Bool} {F : ℕ}
    (h : tryForce e σ F = some τ) :
    Respects σ F e τ ∧ ∀ B : Set ℕ, B.ExtendsBits τ → e ∈ B.jump := by
  classical
  have hm : τ ∈ Nat.rfindOpt (extTest e σ F) := by
    change τ ∈ findExt e σ F
    exact Part.toOption_eq_some_iff.1 (by simpa [tryForce] using h)
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hm
  simp only [extTest, Option.mem_def, Option.bind_eq_some_iff] at hn
  obtain ⟨⟨δ, fuel⟩, -, hcond⟩ := hn
  split_ifs at hcond with hc
  · obtain ⟨rfl⟩ := Option.some.inj hcond
    rw [Bool.and_eq_true, Option.isSome_iff_exists] at hc
    obtain ⟨d, hd⟩ := hc.2
    refine ⟨respectsSuffixBool_eq_true_iff.1 hc.1, fun B hB => mem_jump.2 ?_⟩
    exact Part.dom_iff_mem.2 ⟨d.output, Code.mem_eval_oracle_of_evaln_bitAnswers hB hd⟩

private theorem tryForce_eq_none {e : ℕ} {σ : List Bool} {F : ℕ}
    (h : tryForce e σ F = none) {τ : List Bool} (hτ : Respects σ F e τ) (fuel : ℕ) :
    Code.evaln (Code.bitAnswers τ) fuel (ofNat Code e) e = none := by
  classical
  by_contra hne
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨δ, rfl⟩ := hτ.1
  have hdom : (findExt e σ F).Dom := by
    rw [findExt, Nat.rfindOpt_dom]
    refine ⟨encode (δ, fuel), σ ++ δ, ?_⟩
    simp [extTest, encodek, respectsSuffixBool_eq_true_iff.2 hτ, hd]
  have hn : (findExt e σ F).toOption = none := by simpa [tryForce] using h
  exact Part.toOption_eq_none_iff.1 hn hdom

/-- Search for the least unsatisfied `e < k` for which `tryForce e σ F` succeeds. -/
private noncomputable def findReq (σ : List Bool) (sat : List ℕ) (F : ℕ) :
    ℕ → Option (ℕ × List Bool)
  | 0 => none
  | k + 1 =>
    (findReq σ sat F k).or (if sat.any (· == k) then none else (tryForce k σ F).map (k, ·))

private theorem computableIn_findReq (Z : Set ℕ) :
    ComputableIn {Z.jump.oracle} fun p : ((List Bool × List ℕ) × ℕ) × ℕ =>
      findReq p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  let A := ((List Bool × List ℕ) × ℕ) × ℕ
  let B := ℕ × Option (ℕ × List Bool)
  have hproj : Primrec fun q : A × B => ((q.2.1, q.1.1.1.1), q.1.1.2) :=
    ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hany : Primrec fun q : A × B => q.1.1.1.2.any (· == q.2.1) :=
    Primrec.list_any (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.beq.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to₂
  have hcomb : Primrec fun x : ((Option (ℕ × List Bool) × Bool) × ℕ) × Option (List Bool) =>
      x.1.1.1.or (if x.1.1.2 then none else x.2.map (x.1.2, ·)) := by
    have hmap : Primrec fun x : ((Option (ℕ × List Bool) × Bool) × ℕ) × Option (List Bool) =>
        x.2.map (x.1.2, ·) :=
      Primrec.option_map Primrec.snd
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd).to₂
    have hif : Primrec fun x : ((Option (ℕ × List Bool) × Bool) × ℕ) × Option (List Bool) =>
        if x.1.1.2 then none else x.2.map (x.1.2, ·) :=
      (Primrec.cond (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.const none) hmap).of_eq
        fun x => by cases x.1.1.2 <;> simp
    exact (Primrec.option_casesOn (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) hif
      (Primrec.option_some.comp Primrec.snd).to₂).of_eq fun x => by cases x.1.1.1 <;> rfl
  have hpre : Primrec fun q : A × B => ((q.2.2, q.1.1.1.2.any (· == q.2.1)), q.2.1) :=
    ((Primrec.snd.comp Primrec.snd).pair hany).pair (Primrec.fst.comp Primrec.snd)
  have htry := ComputableIn.comp (computableIn_tryForce Z) hproj.computableIn
  have hraw := ComputableIn.pair hpre.computableIn htry
  have hstep' := ComputableIn.comp hcomb.computableIn hraw
  have hrec := ComputableIn.nat_rec (α := A) (β := Option (ℕ × List Bool))
    (f := fun p => p.2) (g := fun _ => none)
    (h := fun p r => r.2.or (if p.1.1.2.any (· == r.1) then none
      else (tryForce r.1 p.1.1.1 p.1.2).map (r.1, ·)))
    ComputableIn.snd (ComputableIn.const none) hstep'
  have heq : (fun p : A => Nat.rec (motive := fun _ => Option (ℕ × List Bool)) none
      (fun k r => r.or (if p.1.1.2.any (· == k) then none
        else (tryForce k p.1.1.1 p.1.2).map (k, ·))) p.2) =
      fun p : A => findReq p.1.1.1 p.1.1.2 p.1.2 p.2 := funext fun p => by
    induction p.2 with
    | zero => rfl
    | succ k ih => dsimp only [findReq]; rw [ih]
  exact Eq.mp (congrArg (ComputableIn {Z.jump.oracle}) heq) hrec

private theorem findReq_eq_none {σ : List Bool} {sat : List ℕ} {F k : ℕ}
    (h : findReq σ sat F k = none) {e : ℕ} (he : e < k) :
    e ∈ sat ∨ tryForce e σ F = none := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [findReq, Option.or_eq_none_iff] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
    · exact ih h.1 he
    · by_cases hm : e ∈ sat
      · exact Or.inl hm
      · have hno : sat.any (· == e) = false := List.any_eq_false.2 fun x hx => by
          intro hxe
          exact hm ((beq_iff_eq.1 hxe) ▸ hx)
        exact Or.inr (by simpa [hno] using h.2)

private theorem findReq_eq_some {σ : List Bool} {sat : List ℕ} {F k e : ℕ} {τ : List Bool}
    (h : findReq σ sat F k = some (e, τ)) :
    e < k ∧ e ∉ sat ∧ tryForce e σ F = some τ ∧
      ∀ e' < e, e' ∈ sat ∨ tryForce e' σ F = none := by
  induction k with
  | zero => simp [findReq] at h
  | succ k ih =>
    simp only [findReq] at h
    cases hk : findReq σ sat F k with
    | some p =>
      rw [hk] at h
      have hpe : p = (e, τ) := by simpa [Option.some_or] using h
      subst hpe
      obtain ⟨hlt, hns, ht, hmin⟩ := ih hk
      exact ⟨by omega, hns, ht, hmin⟩
    | none =>
      rw [hk] at h
      have h' : (if sat.any (· == k) = true then none
          else (tryForce k σ F).map (k, ·)) = some (e, τ) := by
        simpa [Option.none_or] using h
      split_ifs at h' with hsat
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h'
      rcases h' with ⟨τ', ht, rfl, rfl⟩
      have hns : k ∉ sat := fun hm => hsat (List.any_eq_true.2 ⟨k, hm, by simp⟩)
      exact ⟨Nat.lt_succ_self k, hns, ht, fun e' he' => findReq_eq_none hk he'⟩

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

private theorem shoenfield_prefix (F : ℕ → ℕ) (s : ℕ) :
    (shoenfieldState F s).1 <+: (shoenfieldState F (s + 1)).1 := by
  rw [shoenfieldState_succ]
  unfold shoenfieldStep
  cases h : findReq (shoenfieldState F s).1 (shoenfieldState F s).2 (F s) (s + 1) with
  | none => exact List.prefix_append _ _
  | some p => exact (tryForce_eq_some (findReq_eq_some h).2.2.1).1.1.trans (List.prefix_append _ _)

private theorem shoenfield_length_lt (F : ℕ → ℕ) (s : ℕ) :
    (shoenfieldState F s).1.length < (shoenfieldState F (s + 1)).1.length := by
  rw [shoenfieldState_succ]
  unfold shoenfieldStep
  cases h : findReq (shoenfieldState F s).1 (shoenfieldState F s).2 (F s) (s + 1) with
  | none => simp
  | some p =>
    have hle := (tryForce_eq_some (findReq_eq_some h).2.2.1).1.1.length_le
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
      · have hτ := (tryForce_eq_some (findReq_eq_some h).2.2.1).2
        have hB := TauCeti.extendsBits_bitLimit (shoenfield_prefix F) (s + 1)
        have hstep : (shoenfieldState F (s + 1)).1 =
            p.2 ++ [decide (p.2.length.unpair.1 ∈ Finset.equivBitIndices (F s))] := by
          rw [shoenfieldState_succ]; simp [shoenfieldStep, h]
        rw [hstep] at hB
        exact hτ _ (hB.of_prefix (List.prefix_append _ _))
      · exact ih he'

/-- Check whether every element of `J` below `n` has entered `J_s s`. -/
private def allEntered (J : Set ℕ) [DecidablePred (· ∈ J)] (J_s : ℕ → Finset ℕ) (s : ℕ) :
    ℕ → Bool
  | 0 => true
  | n + 1 => allEntered J J_s s n && (!decide (n ∈ J) || decide (n ∈ J_s s))

private theorem allEntered_eq_true_iff {J : Set ℕ} [DecidablePred (· ∈ J)]
    {J_s : ℕ → Finset ℕ} {s n : ℕ} :
    allEntered J J_s s n = true ↔ ∀ i < n, i ∈ J → i ∈ J_s s := by
  induction n with
  | zero => simp [allEntered]
  | succ n ih =>
    simp only [allEntered, Bool.and_eq_true, ih, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi hiJ
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h1 i hi hiJ
      · exact h2.resolve_left (not_not.2 hiJ)
    · intro h
      refine ⟨fun i hi hiJ => h i (by omega) hiJ, ?_⟩
      by_cases hn : n ∈ J
      · exact Or.inr (h n (Nat.lt_succ_self n) hn)
      · exact Or.inl hn

private theorem computableIn₂_allEntered {Z J : Set ℕ} [DecidablePred (· ∈ J)]
    {J_s : ℕ → Finset ℕ}
    (hF : ComputableIn {Z.jump.oracle} fun s => Finset.equivBitIndices.symm (J_s s))
    (hJ' : TuringReducible Z.jump.oracle J.oracle) :
    ComputableIn₂ {J.oracle} (allEntered J J_s) := by
  have hFJ : ComputableIn {J.oracle} fun s => Finset.equivBitIndices.symm (J_s s) :=
    hF.subst fun _ h => (Set.mem_singleton_iff.1 h) ▸ hJ'
  have hmemJ : ComputableIn {J.oracle} fun p : (ℕ × ℕ) × (ℕ × Bool) => decide (p.2.1 ∈ J) :=
    ((J.turingReducible_iff_computableIn_decide_mem J.oracle).1 .rfl).comp
      (ComputableIn.fst.comp ComputableIn.snd)
  have hmemJs : ComputableIn {J.oracle} fun p : (ℕ × ℕ) × (ℕ × Bool) =>
      decide (p.2.1 ∈ J_s p.1.1) :=
    (Primrec.mem_equivBitIndices.decide.computableIn.comp
      ((hFJ.comp (ComputableIn.fst.comp ComputableIn.fst)).pair
        (ComputableIn.fst.comp ComputableIn.snd))).of_eq fun p => by simp
  have hcomb : Primrec fun q : (Bool × Bool) × Bool => q.1.1 && (!q.1.2 || q.2) :=
    Primrec.and.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.or.comp (Primrec.not.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hstep : ComputableIn₂ {J.oracle} fun (p : ℕ × ℕ) (r : ℕ × Bool) =>
      r.2 && (!decide (r.1 ∈ J) || decide (r.1 ∈ J_s p.1)) :=
    hcomb.computableIn.comp
      (((ComputableIn.snd.comp ComputableIn.snd).pair hmemJ).pair hmemJs)
  exact (ComputableIn.nat_rec ComputableIn.snd (ComputableIn.const true) hstep).of_eq fun p => by
    simp only [Part.some_inj]
    induction p.2 with
    | zero => rfl
    | succ n ih => simp [allEntered, ih]

private theorem exists_settled {J : Set ℕ} [DecidablePred (· ∈ J)] {J_s : ℕ → Finset ℕ}
    (hmono : Monotone J_s) (hlim : TauCeti.Enumeration.stageLimit J_s = J) (m n : ℕ) :
    ∃ s, max m n ≤ s ∧ allEntered J J_s s n = true := by
  induction n with
  | zero => exact ⟨m, by simp, by simp [allEntered]⟩
  | succ n ih =>
    obtain ⟨s₁, hs₁, he₁⟩ := ih
    by_cases hn : n ∈ J
    · obtain ⟨s₂, hs₂⟩ := (TauCeti.Enumeration.mem_stageLimit (A := J_s)).1 (hlim.symm ▸ hn)
      refine ⟨max (max s₁ s₂) (n + 1), by omega, allEntered_eq_true_iff.2 fun i hi hiJ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hmono (by omega) (allEntered_eq_true_iff.1 he₁ i hi hiJ)
      · exact hmono (by omega) hs₂
    · refine ⟨max s₁ (n + 1), by omega, allEntered_eq_true_iff.2 fun i hi hiJ => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hmono (by omega) (allEntered_eq_true_iff.1 he₁ i hi hiJ)
      · exact absurd hiJ hn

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
    have h₁ := (tryForce_eq_some (findReq_eq_some hr).2.2.1).1.mono_k hke
    have h₂ := Respects.concat_decide p.2 (F s) k
    exact h₁.trans h₂ le_rfl (fun _ _ => Iff.rfl)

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
    rcases findReq_eq_none hr (e := n) (by omega) with hm | hno'
    · exact hsat (shoenfield_sat_subset F s₁ hm)
    · simp [hτ] at hno'
  | some p =>
    rcases lt_trichotomy p.1 n with hlt | heq | hgt
    · exact hno p.1 hlt ⟨p.2, hr⟩
    · refine hsat ?_
      rw [shoenfieldState_succ]
      simp [shoenfieldStep, hr, heq]
    · rcases (findReq_eq_some hr).2.2.2 n hgt with hm | hno'
      · exact hsat (shoenfield_sat_subset F s₁ hm)
      · simp [hτ] at hno'

/-- If `n` is not satisfied at `s₁ + 1` and the enumeration below `n` has settled by `s₁`,
then `n` never acts and every later stage respects `(σ s₁, F s₁, n)`. -/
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
      have hτ := (tryForce_eq_some (findReq_eq_some hr).2.2.1).1
      have hτ' : Respects (shoenfieldState F s₁).1 (F s₁) n τ :=
        hresp'.trans hτ le_rfl fun i hi => (hF (t + 1) (by omega) i hi).symm
      have hnone' := tryForce_eq_none hnone hτ'
      have hm : τ ∈ Nat.rfindOpt (extTest n (shoenfieldState F (t + 1)).1 (F (t + 1))) := by
        classical
        change τ ∈ findExt n (shoenfieldState F (t + 1)).1 (F (t + 1))
        exact Part.toOption_eq_some_iff.1 (by simpa [tryForce] using (findReq_eq_some hr).2.2.1)
      obtain ⟨_, hm⟩ := Nat.rfindOpt_spec hm
      simp only [extTest, Option.mem_def, Option.bind_eq_some_iff] at hm
      obtain ⟨⟨δ, fuel⟩, -, hcond⟩ := hm
      split_ifs at hcond with hc
      · obtain ⟨rfl⟩ := Option.some.inj hcond
        rw [Bool.and_eq_true, Option.isSome_iff_exists] at hc
        obtain ⟨_, hd⟩ := hc.2
        simp [hnone' fuel] at hd
    have hns' : n ∉ (shoenfieldState F (t + 1)).2 := by
      rw [shoenfieldState_succ]
      unfold shoenfieldStep
      cases hr : findReq (shoenfieldState F t).1 (shoenfieldState F t).2 (F t) (t + 1) with
      | none => exact iht.2.1
      | some p =>
        simp only [List.mem_cons, not_or]
        exact ⟨fun heq => iht.2.2 ⟨p.2, heq ▸ hr⟩, iht.2.1⟩
    exact ⟨hresp', hns', hna'⟩

/-- Settling times for the initial segments of a monotone enumeration `J_s` of `J`. -/
private noncomputable def shoenfieldSettle {J : Set ℕ} [DecidablePred (· ∈ J)]
    {J_s : ℕ → Finset ℕ} (hmono : Monotone J_s)
    (hlim : TauCeti.Enumeration.stageLimit J_s = J) : ℕ → ℕ :=
  Nat.rec 0 (fun n m => Nat.find (exists_settled hmono hlim m n) + 1)

private theorem shoenfieldSettle_succ {J : Set ℕ} [DecidablePred (· ∈ J)]
    {J_s : ℕ → Finset ℕ} (hmono : Monotone J_s)
    (hlim : TauCeti.Enumeration.stageLimit J_s = J) (n : ℕ) :
    shoenfieldSettle hmono hlim (n + 1) =
      Nat.find (exists_settled hmono hlim (shoenfieldSettle hmono hlim n) n) + 1 := rfl

private theorem shoenfield_F_stable {J : Set ℕ} [DecidablePred (· ∈ J)]
    {J_s : ℕ → Finset ℕ} (hmono : Monotone J_s)
    (hlim : TauCeti.Enumeration.stageLimit J_s = J) (n m : ℕ) :
    let s₁ := Nat.find (exists_settled hmono hlim m n)
    ∀ t ≥ s₁, ∀ i < n, i ∈ Finset.equivBitIndices (Finset.equivBitIndices.symm (J_s t)) ↔
      i ∈ Finset.equivBitIndices (Finset.equivBitIndices.symm (J_s s₁)) := by
  intro s₁ t ht i hi
  have hspec := (Nat.find_spec (exists_settled hmono hlim m n)).2
  simp only [Equiv.apply_symm_apply]
  refine ⟨fun hm => ?_, fun hm => hmono ht hm⟩
  exact allEntered_eq_true_iff.1 hspec i hi (hlim ▸ TauCeti.Enumeration.mem_stageLimit.2 ⟨t, hm⟩)

private theorem shoenfield_settle_no_actsAt {J : Set ℕ} [DecidablePred (· ∈ J)]
    {J_s : ℕ → Finset ℕ} (hmono : Monotone J_s)
    (hlim : TauCeti.Enumeration.stageLimit J_s = J) :
    let F : ℕ → ℕ := fun s => Finset.equivBitIndices.symm (J_s s)
    ∀ n s, shoenfieldSettle hmono hlim n ≤ s → ∀ e < n, ¬actsAt F s e := by
  intro F n
  induction n with
  | zero => intro _ _ _ he; exact absurd he (Nat.not_lt_zero _)
  | succ n ih =>
    set s₁ := Nat.find (exists_settled hmono hlim (shoenfieldSettle hmono hlim n) n)
    have hs₁_spec := Nat.find_spec (exists_settled hmono hlim (shoenfieldSettle hmono hlim n) n)
    by_cases hsat : n ∈ (shoenfieldState F (s₁ + 1)).2
    · intro s hs e he
      rw [shoenfieldSettle_succ] at hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
      · exact ih s (by omega) e he
      · exact fun ⟨_, hr⟩ => (findReq_eq_some hr).2.1
          (shoenfield_sat_mono F (by omega) hsat)
    · have hpers := (shoenfield_unsat_persist (F := F) (n := n) (s₁ := s₁) (by omega)
        (fun t ht => ih t (by omega))
        (shoenfield_F_stable hmono hlim n (shoenfieldSettle hmono hlim n)) hsat).2
      intro s hs e he
      rw [shoenfieldSettle_succ] at hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
      · exact ih s (by omega) e he
      · exact (hpers s (by omega)).2.2

private theorem shoenfield_mem_jump_iff {J : Set ℕ} [DecidablePred (· ∈ J)]
    {J_s : ℕ → Finset ℕ} (hmono : Monotone J_s)
    (hlim : TauCeti.Enumeration.stageLimit J_s = J) (n : ℕ) :
    let F : ℕ → ℕ := fun s => Finset.equivBitIndices.symm (J_s s)
    n ∈ (TauCeti.bitLimit fun t => (shoenfieldState F t).1).jump ↔
      n ∈ (shoenfieldState F (shoenfieldSettle hmono hlim (n + 1))).2 := by
  intro F
  refine ⟨fun hmem => ?_, shoenfield_sat_sound F _ n⟩
  by_contra hnsat
  set s₁ := Nat.find (exists_settled hmono hlim (shoenfieldSettle hmono hlim n) n)
  have hs₁_spec := Nat.find_spec (exists_settled hmono hlim (shoenfieldSettle hmono hlim n) n)
  obtain ⟨hnone, hpers⟩ := shoenfield_unsat_persist (F := F) (n := n) (s₁ := s₁) (by omega)
    (fun t ht => shoenfield_settle_no_actsAt hmono hlim n t (by omega))
    (shoenfield_F_stable hmono hlim n (shoenfieldSettle hmono hlim n)) hnsat
  obtain ⟨_, hy⟩ := Part.dom_iff_mem.1 (mem_jump.1 hmem)
  obtain ⟨k, d, hd, -⟩ := Code.exists_evaln_eq_some_of_mem_eval
    (σ := Code.setAnswers (TauCeti.bitLimit fun t => (shoenfieldState F t).1)) (by simp) hy
  set s := max s₁ k
  have hbit : Code.evaln (Code.bitAnswers (shoenfieldState F s).1) k (ofNat Code n) n = some d := by
    refine Code.evaln_eq_some_of_eqOn hd fun z hz => ?_
    have hzlen : z < (shoenfieldState F s).1.length :=
      lt_of_lt_of_le (Set.mem_Iio.1 hz)
        ((Code.evaln_use_le hd).trans ((le_max_right s₁ k).trans (shoenfield_le_length F s)))
    exact Code.setAnswers_eq_bitAnswers_of_extendsBits
      (TauCeti.extendsBits_bitLimit (shoenfield_prefix F) s) hzlen
  simp [tryForce_eq_none hnone (hpers s (le_max_left s₁ k)).1 k] at hbit

private theorem shoenfield_computableIn_settle {Z J : Set ℕ} [DecidablePred (· ∈ J)]
    {J_s : ℕ → Finset ℕ} (hmono : Monotone J_s)
    (hF : ComputableIn {Z.jump.oracle} fun s => Finset.equivBitIndices.symm (J_s s))
    (hlim : TauCeti.Enumeration.stageLimit J_s = J)
    (hJ' : TuringReducible Z.jump.oracle J.oracle) :
    ComputableIn {J.oracle} (shoenfieldSettle hmono hlim) := by
  have hnext_comp : ComputableIn {J.oracle} fun p : ℕ × ℕ =>
      Nat.find (exists_settled hmono hlim p.2 p.1) + 1 := by
    refine Primrec.succ.computableIn.comp (ComputableIn.find (P := fun (p : ℕ × ℕ) s =>
      max p.2 p.1 ≤ s ∧ allEntered J J_s s p.1 = true) ?_
      (fun p => exists_settled hmono hlim p.2 p.1))
    have hle : ComputableIn {J.oracle} fun q : (ℕ × ℕ) × ℕ =>
        decide (max q.1.2 q.1.1 ≤ q.2) :=
      (Primrec.nat_le.decide.comp
        (Primrec.nat_max.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
        Primrec.snd).computableIn
    have hent : ComputableIn {J.oracle} fun q : (ℕ × ℕ) × ℕ =>
        allEntered J J_s q.2 q.1.1 :=
      (computableIn₂_allEntered hF hJ').comp
        (ComputableIn.snd.pair (ComputableIn.fst.comp ComputableIn.fst))
    exact Primrec.and.computableIn.comp (hle.pair hent) |>.of_eq fun q => by simp
  have hstep : ComputableIn₂ {J.oracle} fun (_ : ℕ) (p : ℕ × ℕ) =>
      Nat.find (exists_settled hmono hlim p.2 p.1) + 1 :=
    hnext_comp.comp ComputableIn.snd
  exact (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const 0) hstep).of_eq fun _ => rfl

private theorem shoenfield_jump_turingReducible {Z J : Set ℕ}
    {J_s : ℕ → Finset ℕ} (hmono : Monotone J_s)
    (hF : ComputableIn {Z.jump.oracle} fun s => Finset.equivBitIndices.symm (J_s s))
    (hlim : TauCeti.Enumeration.stageLimit J_s = J)
    (hJ' : TuringReducible Z.jump.oracle J.oracle) :
    let F : ℕ → ℕ := fun s => Finset.equivBitIndices.symm (J_s s)
    TuringReducible (TauCeti.bitLimit fun s => (shoenfieldState F s).1).jump.oracle J.oracle := by
  classical
  intro F
  set B := TauCeti.bitLimit fun s => (shoenfieldState F s).1
  refine (B.jump.turingReducible_iff_computableIn_decide_mem J.oracle).2 ?_
  have hstJ : ComputableIn {J.oracle} (shoenfieldState F) :=
    (computableIn_shoenfieldState hF).subst fun _ h => (Set.mem_singleton_iff.1 h) ▸ hJ'
  have hsettle := shoenfield_computableIn_settle hmono hF hlim hJ'
  have hdec : ComputableIn {J.oracle} fun n =>
      (shoenfieldState F (shoenfieldSettle hmono hlim (n + 1))).2.any (· == n) :=
    (Primrec.list_any Primrec.fst (Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
      ).computableIn.comp <|
        (ComputableIn.snd.comp (hstJ.comp (hsettle.comp Primrec.succ.computableIn))).pair
          ComputableIn.id
  exact hdec.of_eq fun n => congrArg Part.some <| Bool.eq_iff_iff.2 <| by
    have hiff : n ∈ (TauCeti.bitLimit fun t => (shoenfieldState F t).1).jump ↔
        n ∈ (shoenfieldState F (shoenfieldSettle hmono hlim (n + 1))).2 :=
      shoenfield_mem_jump_iff hmono hlim n
    dsimp only
    rw [decide_eq_true_eq, hiff, List.any_eq_true]
    exact ⟨fun ⟨x, hx, hxn⟩ => (beq_iff_eq.1 hxn) ▸ hx, fun hn => ⟨n, hn, by simp⟩⟩

private theorem shoenfield_turingReducible_jump {J : Set ℕ}
    {J_s : ℕ → Finset ℕ} (hmono : Monotone J_s)
    (hlim : TauCeti.Enumeration.stageLimit J_s = J) :
    let F : ℕ → ℕ := fun s => Finset.equivBitIndices.symm (J_s s)
    TuringReducible J.oracle (TauCeti.bitLimit fun s => (shoenfieldState F s).1).jump.oracle := by
  classical
  intro F
  set B := TauCeti.bitLimit fun s => (shoenfieldState F s).1
  set settle := shoenfieldSettle hmono hlim
  refine TauCeti.Approximation.turingReducible_jump_iff_exists_converges.2
    ⟨fun y i => B.indicator 1 (Nat.pair i y),
      B.computableIn_indicator.comp (Primrec₂.natPair.comp Primrec.snd Primrec.fst).computableIn,
      TauCeti.Approximation.converges_iff_eventually.2 fun i =>
        Filter.eventually_atTop.2 ⟨(shoenfieldState F (settle (i + 2))).1.length, fun y hy => ?_⟩⟩
  set s₀ := settle (i + 2)
  set z := Nat.pair i y
  have hz_ge : (shoenfieldState F s₀).1.length ≤ z := hy.trans (Nat.right_le_pair i y)
  have hex : ∃ s, z < (shoenfieldState F (s + 1)).1.length :=
    ⟨z, lt_of_lt_of_le (Nat.lt_succ_self z) (shoenfield_le_length F (z + 1))⟩
  set s := Nat.find hex
  have hs_hi : z < (shoenfieldState F (s + 1)).1.length := Nat.find_spec hex
  have hs_lo : (shoenfieldState F s).1.length ≤ z := by
    cases hs : s with
    | zero => simp [shoenfieldState]
    | succ t => exact not_lt.1 (Nat.find_min hex (by omega))
  have hs₀_le : s₀ ≤ s := by
    by_contra hlt
    have hpref : ∀ a b, a ≤ b → (shoenfieldState F a).1 <+: (shoenfieldState F b).1 := by
      intro a b hab
      induction hab with
      | refl => exact List.prefix_refl _
      | step _ ih => exact ih.trans (shoenfield_prefix F _)
    exact absurd (lt_of_lt_of_le hs_hi ((hpref (s + 1) s₀ (by omega)).length_le.trans hz_ge))
      (lt_irrefl _)
  have hresp := respects_of_forall_not_actsAt (F := F) (s := s) (k := i + 1)
    fun e he => shoenfield_settle_no_actsAt hmono hlim (i + 2) s hs₀_le e (by omega)
  have hget : (shoenfieldState F (s + 1)).1[z]? = some (decide (i ∈ J_s s)) := by
    simpa [z, F] using hresp.2 z hs_lo hs_hi (by simp [z])
  have hJeq : i ∈ J_s s ↔ i ∈ J := by
    have hspec := (Nat.find_spec (exists_settled hmono hlim (settle (i + 1)) (i + 1))).2
    have hlt : Nat.find (exists_settled hmono hlim (settle (i + 1)) (i + 1)) < s₀ := by
      rw [show s₀ = _ from shoenfieldSettle_succ hmono hlim (i + 1)]; omega
    exact ⟨fun hm => hlim ▸ TauCeti.Enumeration.mem_stageLimit.2 ⟨s, hm⟩,
      fun hm => hmono (by omega) (allEntered_eq_true_iff.1 hspec i (Nat.lt_succ_self i) hm)⟩
  have hmemB : z ∈ B ↔ i ∈ J :=
    ((TauCeti.extendsBits_bitLimit (shoenfield_prefix F) (s + 1)).mem_iff hget).trans
      (by simp [hJeq])
  by_cases hiJ : i ∈ J <;> simp [hiJ, hmemB.2, hmemB]

/-- The jump of a set computable from `Z′` is `Σ⁰₂` relative to `Z`. -/
theorem isSigma_two_jump_of_turingReducible_jump {Z B : Set ℕ}
    (hB : TuringReducible B.oracle Z.jump.oracle) :
    TauCeti.ArithmeticalHierarchy.IsSigma Z 2 (· ∈ B.jump) :=
  TauCeti.ArithmeticalHierarchy.isSigma_two_iff_isSigma_one_jump.2
    (TauCeti.ArithmeticalHierarchy.isSigma_one_jump.mono_oracle hB)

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
  let F : ℕ → ℕ := fun s => Finset.equivBitIndices.symm (J_s s)
  refine ⟨TauCeti.bitLimit fun s => (shoenfieldState F s).1, ?_,
    shoenfield_jump_turingReducible hmono hF hlim hJ',
    shoenfield_turingReducible_jump hmono hlim⟩
  exact TauCeti.turingReducible_bitLimit_of_computableIn (shoenfield_prefix F)
    (fun x => ⟨x + 1, lt_of_lt_of_le (Nat.lt_succ_self x) (shoenfield_le_length F (x + 1))⟩)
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
      Set.isSigma_two_jump_of_turingReducible_jump (of_le_of.1 (hb.trans_eq of_jump_empty.symm)),
      (jump_of B).symm⟩
  · rintro ⟨hd, J, hJ, rfl⟩
    obtain ⟨b, hb, hjb⟩ := exists_le_zeroJump_jump_eq hJ hd
    exact ⟨b, hb, hjb⟩

end TauCeti.SetDegree

/-! ### Relative `1`-genericity and sharpness of `Σ⁰₂` in Shoenfield jump inversion -/

namespace Set

section RelOneGeneric

open Encodable Denumerable TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy

private noncomputable def findInDomTest (Z : Set ℕ) (c : Code) (σ : List Bool)
    (p : List Bool × ℕ) : Option (List Bool) :=
  cond (Code.evaln (Code.setAnswers Z) p.2 c (encode (σ ++ p.1))).isSome
    (some (σ ++ p.1)) none

private noncomputable def findInDom (Z : Set ℕ) (c : Code) (σ : List Bool) : Part (List Bool) :=
  Nat.rfindOpt fun n => findInDomTest Z c σ ((decode n).getD ([], 0))

private theorem recursiveIn_findInDom (Z : Set ℕ) :
    RecursiveIn {Z.oracle} fun q : Code × List Bool => findInDom Z q.1 q.2 := by
  have hrun : ComputableIn {Z.oracle}
      fun r : (Code × List Bool) × (List Bool × ℕ) =>
        (Code.evaln (Code.setAnswers Z) r.2.2 r.1.1 (encode (r.1.2 ++ r.2.1))).isSome := by
    have hans : ComputableIn₂ {Z.oracle} fun (_ : ℕ) z => Z.indicator 1 z :=
      Z.computableIn_indicator.comp ComputableIn.snd
    have happ : Primrec fun r : (Code × List Bool) × (List Bool × ℕ) => r.1.2 ++ r.2.1 :=
      Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
    have hargs : Primrec fun r : (Code × List Bool) × (List Bool × ℕ) =>
        (0, r.2.2, r.1.1, encode (r.1.2 ++ r.2.1)) :=
      (Primrec.const 0).pair ((Primrec.snd.comp Primrec.snd).pair
        ((Primrec.fst.comp Primrec.fst).pair (Primrec.encode.comp happ)))
    have h0 := Primrec.option_isSome.computableIn.comp
      ((Code.computableIn_evaln hans).comp hargs.computableIn)
    have heq : (fun r : (Code × List Bool) × (List Bool × ℕ) =>
        (Code.evaln (fun z => some (Z.indicator 1 z)) r.2.2 r.1.1
          (encode (r.1.2 ++ r.2.1))).isSome) =
        fun r => (Code.evaln (Code.setAnswers Z) r.2.2 r.1.1
          (encode (r.1.2 ++ r.2.1))).isSome := funext fun r => by
      have h : (fun z => some (Z.indicator 1 z)) = Code.setAnswers Z :=
        funext fun z => (Code.setAnswers_apply Z z).symm
      rw [h]
    exact heq ▸ h0
  have happ : Primrec fun r : (Code × List Bool) × (List Bool × ℕ) => r.1.2 ++ r.2.1 :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hbody : ComputableIn {Z.oracle} fun r : (Code × List Bool) × (List Bool × ℕ) =>
      findInDomTest Z r.1.1 r.1.2 r.2 :=
    ComputableIn.comp
      (Primrec.cond Primrec.fst (Primrec.option_some.comp Primrec.snd)
        (Primrec.const none)).computableIn
      (ComputableIn.pair hrun happ.computableIn)
  let cand (n : ℕ) : List Bool × ℕ := (decode n).getD ([], 0)
  have hcan : Primrec cand := Primrec.option_getD.comp Primrec.decode (Primrec.const ([], 0))
  have hargs : Primrec fun p : (Code × List Bool) × ℕ => (p.1, cand p.2) :=
    Primrec.fst.pair (hcan.comp Primrec.snd)
  unfold findInDom
  refine RecursiveIn.rfindOpt
    (f := fun (q : Code × List Bool) n => findInDomTest Z q.1 q.2 (cand n)) ?_
  have hcheck := ComputableIn.comp hbody hargs.computableIn
  exact hcheck

open Classical in
private noncomputable def meetRel (Z : Set ℕ) (s : ℕ) (σ : List Bool) : List Bool :=
  (findInDom Z (ofNat Code s) σ).toOption.getD σ

private theorem computableIn₂_meetRel (Z : Set ℕ) :
    ComputableIn₂ {Z.jump.oracle} (meetRel Z) := by
  classical
  have hargs : Primrec fun p : ℕ × List Bool => (ofNat Code p.1, p.2) :=
    ((Primrec.ofNat Code).comp Primrec.fst).pair Primrec.snd
  have hto := ComputableIn.comp (recursiveIn_findInDom Z).computableIn_jump_toOption
    hargs.computableIn
  exact ComputableIn.comp Primrec.option_getD.computableIn (ComputableIn.pair hto ComputableIn.snd)

private theorem meetRel_prefix (Z : Set ℕ) (s : ℕ) (σ : List Bool) :
    σ <+: meetRel Z s σ := by
  classical
  by_cases h : (findInDom Z (ofNat Code s) σ).Dom
  · obtain ⟨τ, hτ⟩ := Part.dom_iff_mem.1 h
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hτ
    generalize (decode (α := List Bool × ℕ) n).getD ([], 0) = p at hn
    obtain ⟨δ, fuel⟩ := p
    cases hc : (Code.evaln (Code.setAnswers Z) fuel (ofNat Code s) (encode (σ ++ δ))).isSome <;>
      simp only [findInDomTest, Option.mem_def, hc, Bool.cond_false, Bool.cond_true,
        Option.some.injEq, reduceCtorEq] at hn
    rw [meetRel, Part.toOption_eq_some_iff.2 hτ, ← hn]
    exact List.prefix_append _ _
  · simp [meetRel, Part.toOption_eq_none_iff.2 h]

private theorem meetRel_spec (Z : Set ℕ) {W : Set (List Bool)} (hW : IsSigma Z 1 (· ∈ W)) :
    ∃ s, ∀ σ, meetRel Z s σ ∈ W ∨ ∀ τ ∈ W, ¬σ <+: τ := by
  classical
  obtain ⟨c, hc⟩ := isSigma_one_iff_exists_code.1 hW
  refine ⟨encode c, fun σ => ?_⟩
  by_cases h : (findInDom Z c σ).Dom
  · obtain ⟨τ, hτ⟩ := Part.dom_iff_mem.1 h
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hτ
    generalize (decode (α := List Bool × ℕ) n).getD ([], 0) = p at hn
    obtain ⟨δ, fuel⟩ := p
    cases hc' : (Code.evaln (Code.setAnswers Z) fuel c (encode (σ ++ δ))).isSome <;>
      simp only [findInDomTest, Option.mem_def, hc', Bool.cond_false, Bool.cond_true,
        Option.some.injEq, reduceCtorEq] at hn
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hc'
    have hdom : (Code.eval Z.oracle c (encode (σ ++ δ))).Dom :=
      Part.dom_iff_mem.2 ⟨d.output, Code.evaln_sound hd (by simp)⟩
    exact Or.inl (by
      have hmem := (hc (σ ++ δ)).2 hdom
      rw [meetRel, Denumerable.ofNat_encode, Part.toOption_eq_some_iff.2 hτ, ← hn]
      exact hmem)
  · refine Or.inr fun τ hτ hpre => h ?_
    obtain ⟨δ, rfl⟩ := hpre
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 ((hc (σ ++ δ)).1 hτ)
    obtain ⟨fuel, d, hd, -⟩ := Code.exists_evaln_eq_some_of_mem_eval (σ := Code.setAnswers Z)
      (by simp) hy
    rw [findInDom, Nat.rfindOpt_dom]
    exact ⟨encode (δ, fuel), σ ++ δ, by simp [findInDomTest, encodek, hd]⟩

private noncomputable def stageRel (Z : Set ℕ) (s : ℕ) : List Bool :=
  Nat.rec (motive := fun _ => List Bool) [] (fun s σ => meetRel Z s σ ++ [false]) s

private theorem stageRel_prefix (Z : Set ℕ) (s : ℕ) : stageRel Z s <+: stageRel Z (s + 1) :=
  (meetRel_prefix Z s _).trans (List.prefix_append _ _)

private theorem stageRel_covers (Z : Set ℕ) (x : ℕ) : ∃ s, x < (stageRel Z s).length := by
  have hlt : ∀ s, (stageRel Z s).length < (stageRel Z (s + 1)).length := fun s =>
    (meetRel_prefix Z s _).length_le.trans_lt (by simp [stageRel])
  exact ⟨x + 1, lt_of_lt_of_le (Nat.lt_succ_self x) ((strictMono_nat_of_lt_succ hlt).id_le (x + 1))⟩

private theorem isSigma_one_disagree_evaln (Z : Set ℕ) (c : Code) (W : Set ℕ)
    (hW : IsSigma Z 1 (· ∈ W)) :
    IsSigma Z 1 (fun σ : List Bool => ∃ y k d, y ∈ W ∧
      Code.evaln (Code.prefixJoinAnswers Z σ) k c y = some d ∧ d.output = 0) := by
  have hchk : Primrec fun o : Option Code.Halt =>
      decide (o.map Code.Halt.output = some 0) :=
    Primrec.eq.decide.comp (Primrec.option_map Primrec.id
      (Code.Halt.primrec_output.comp Primrec.snd).to₂) (Primrec.const (some 0))
  have hrun : ComputableIn {Z.oracle} fun p : List Bool × (ℕ × ℕ) =>
      decide ((Code.evaln (Code.prefixJoinAnswers Z p.1) p.2.2 c p.2.1).map Code.Halt.output =
        some 0) :=
    hchk.computableIn.comp <|
      (Code.computableIn_evaln_option (Code.computableIn₂_prefixJoinAnswers Z)).comp <|
        ComputableIn.fst.pair ((ComputableIn.snd.comp ComputableIn.snd).pair
          ((ComputableIn.const c).pair (ComputableIn.fst.comp ComputableIn.snd)))
  have heq : IsSigma Z 1 fun p : List Bool × (ℕ × ℕ) =>
      ∃ d, Code.evaln (Code.prefixJoinAnswers Z p.1) p.2.2 c p.2.1 = some d ∧ d.output = 0 :=
    (isSigma_zero_iff.2 ⟨_, hrun, fun p => by
      cases Code.evaln (Code.prefixJoinAnswers Z p.1) p.2.2 c p.2.1 <;> simp⟩).of_le
      (Nat.zero_le 1)
  have hmemW : IsSigma Z 1 fun p : List Bool × (ℕ × ℕ) => p.2.1 ∈ W :=
    hW.preimage (ComputableIn.fst.comp ComputableIn.snd)
  have hand : IsSigma Z 1 fun q : (List Bool × ℕ) × ℕ =>
      q.1.2 ∈ W ∧ ∃ d, Code.evaln (Code.prefixJoinAnswers Z q.1.1) q.2 c q.1.2 = some d ∧
        d.output = 0 :=
    (hmemW.and heq).preimage
      ((ComputableIn.fst.comp ComputableIn.fst).pair
        ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd))
  exact (hand.exists_nat.exists_nat).of_eq fun σ => by
    constructor
    · rintro ⟨y, k, hW', d, hd, ho⟩; exact ⟨y, k, d, hW', hd, ho⟩
    · rintro ⟨y, k, d, hW', hd, ho⟩; exact ⟨y, k, hW', d, hd, ho⟩

private theorem isSigma_one_zero_output_above (Z : Set ℕ) (c : Code) (τ : List Bool) :
    IsSigma Z 1 (fun y : ℕ => ∃ σ k d, τ <+: σ ∧
      Code.evaln (Code.prefixJoinAnswers Z σ) k c y = some d ∧ d.output = 0) := by
  have hpre : ComputableIn {Z.oracle} fun p : (ℕ × List Bool) × ℕ => decide (τ <+: p.1.2) :=
    (List.primrecRel_isPrefix.decide.comp (Primrec.const τ)
      (Primrec.snd.comp Primrec.fst)).computableIn
  have hchk : Primrec fun o : Option Code.Halt =>
      decide (o.map Code.Halt.output = some 0) :=
    Primrec.eq.decide.comp (Primrec.option_map Primrec.id
      (Code.Halt.primrec_output.comp Primrec.snd).to₂) (Primrec.const (some 0))
  have hrun : ComputableIn {Z.oracle} fun p : (ℕ × List Bool) × ℕ =>
      decide ((Code.evaln (Code.prefixJoinAnswers Z p.1.2) p.2 c p.1.1).map Code.Halt.output =
        some 0) :=
    hchk.computableIn.comp <|
      (Code.computableIn_evaln_option (Code.computableIn₂_prefixJoinAnswers Z)).comp <|
        (ComputableIn.snd.comp ComputableIn.fst).pair (ComputableIn.snd.pair
          ((ComputableIn.const c).pair (ComputableIn.fst.comp ComputableIn.fst)))
  have hmat : IsSigma Z 0 fun p : (ℕ × List Bool) × ℕ =>
      τ <+: p.1.2 ∧ ∃ d, Code.evaln (Code.prefixJoinAnswers Z p.1.2) p.2 c p.1.1 = some d ∧
        d.output = 0 :=
    isSigma_zero_iff.2 ⟨_, Primrec.and.computableIn.comp (hpre.pair hrun), fun p => by
      cases Code.evaln (Code.prefixJoinAnswers Z p.1.2) p.2 c p.1.1 <;> simp⟩
  have h1 : IsSigma Z 1 fun q : ℕ × List Bool =>
      ∃ k, τ <+: q.2 ∧ ∃ d, Code.evaln (Code.prefixJoinAnswers Z q.2) k c q.1 = some d ∧
        d.output = 0 :=
    (hmat.of_le (Nat.zero_le 1)).exists_nat
  have h2 : IsSigma Z 1 fun p : ℕ × ℕ =>
      ∃ σ : List Bool, decode (α := List Bool) p.2 = some σ ∧
        ∃ k, τ <+: σ ∧ ∃ d, Code.evaln (Code.prefixJoinAnswers Z σ) k c p.1 = some d ∧
          d.output = 0 := by
    let d0 := fun n : ℕ => (decode (α := List Bool) n).getD []
    have hd0 : Primrec d0 := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
    have hdec : IsSigma Z 0 fun p : ℕ × ℕ => (decode (α := List Bool) p.2).isSome :=
      isSigma_zero_iff.2 ⟨_,
        (Primrec.option_isSome.comp (Primrec.decode.comp Primrec.snd)).computableIn,
        fun _ => Iff.rfl⟩
    have hsub := h1.preimage (ComputableIn.fst.pair (hd0.computableIn.comp ComputableIn.snd))
    exact ((hdec.of_le (Nat.zero_le 1)).and hsub).of_eq fun p => by
      cases h : decode (α := List Bool) p.2 <;> simp [d0, h]
  exact h2.exists_nat.of_eq fun y => by
    constructor
    · rintro ⟨n, σ, -, k, hpre, d, hd, ho⟩; exact ⟨σ, k, d, hpre, hd, ho⟩
    · rintro ⟨σ, k, d, hpre, hd, ho⟩; exact ⟨encode σ, σ, encodek σ, k, hpre, d, hd, ho⟩

private theorem relOneGeneric_not_turingReducible {Z G : Set ℕ}
    (hgen : ∀ W : Set (List Bool), IsSigma Z 1 (· ∈ W) →
      ∃ σ, G.ExtendsBits σ ∧ (σ ∈ W ∨ ∀ τ ∈ W, ¬σ <+: τ)) :
    ¬TuringReducible G.oracle Z.oracle := by
  classical
  intro hle
  have hW : IsSigma Z 1 (· ∈ {σ : List Bool | ∃ x, σ[x]? = some (!decide (x ∈ G))}) := by
    have hGdec : ComputableIn {Z.oracle} fun p : List Bool × ℕ => !decide (p.2 ∈ G) :=
      Primrec.not.computableIn.comp
        (((G.turingReducible_iff_computableIn_decide_mem Z.oracle).1 hle).comp ComputableIn.snd)
    have hmat : IsSigma Z 0 fun p : List Bool × ℕ => p.1[p.2]? = some (!decide (p.2 ∈ G)) :=
      isSigma_zero_iff.2 ⟨_,
        Primrec.beq.computableIn.comp
          ((Primrec.list_getElem?.computableIn).pair (Primrec.option_some.computableIn.comp hGdec)),
        fun _ => by simp⟩
    exact (hmat.of_le (Nat.zero_le 1)).exists_nat
  obtain ⟨σ, hσ, hmem | hno⟩ := hgen _ hW
  · obtain ⟨x, hx⟩ := hmem
    have := hσ.mem_iff hx
    by_cases hxG : x ∈ G <;> simp [hxG] at this
  · exact hno (σ ++ [!decide (σ.length ∈ G)]) ⟨σ.length, by simp⟩ (List.prefix_append _ _)

private theorem relOneGeneric_isSigma_one_turingReducible {Z G W : Set ℕ}
    (hgen : ∀ S : Set (List Bool), IsSigma Z 1 (· ∈ S) →
      ∃ σ, G.ExtendsBits σ ∧ (σ ∈ S ∨ ∀ τ ∈ S, ¬σ <+: τ))
    (hW : IsSigma Z 1 (· ∈ W)) (hWD : TuringReducible W.oracle (G.join Z).oracle) :
    TuringReducible W.oracle Z.oracle := by
  classical
  obtain ⟨c, hc⟩ := Code.exists_code.1 (RecursiveIn.iff_nat.1 hWD)
  set S : Set (List Bool) := {σ | ∃ y k d, y ∈ W ∧
    Code.evaln (Code.prefixJoinAnswers Z σ) k c y = some d ∧ d.output = 0}
  have hno_G : ∀ σ, G.ExtendsBits σ → σ ∉ S := by
    rintro σ hσ ⟨y, k, d, hyW, hd, ho⟩
    have hsound : d.output ∈ Code.eval (G.join Z).oracle c y :=
      Code.evaln_sound hd fun z _ v hv => by
        rw [Code.prefixJoinAnswers_def] at hv
        split_ifs at hv with he
        · obtain ⟨b, hb, rfl⟩ := Code.bitAnswers_eq_some_iff.1 hv
          have hz : z ∈ G.join Z ↔ b = true := by
            rw [Set.mem_join]; simpa [he] using hσ.mem_iff hb
          cases b <;> simp [Set.oracle_apply, hz]
        · have hodd : z % 2 = 1 := by omega
          rw [Code.setAnswers_apply, Option.some.injEq] at hv
          subst hv
          by_cases hZ : z / 2 ∈ Z <;> simp [Set.oracle_apply, Set.mem_join, hodd, hZ]
    have hval : d.output = W.indicator 1 y :=
      Part.mem_some_iff.1 (by simpa [hc, Set.oracle_apply] using hsound)
    simp [ho, hyW] at hval
  obtain ⟨τ, hτ, hτS⟩ := hgen S (isSigma_one_disagree_evaln Z c W hW)
  have hcompl : IsSigma Z 1 (fun y => y ∉ W) := by
    refine (isSigma_one_zero_output_above Z c τ).of_eq fun y => ⟨?_, fun hyW => ?_⟩
    · rintro ⟨σ, k, d, hpre, hd, ho⟩ hyW
      exact hτS.resolve_left (hno_G τ hτ) σ ⟨y, k, d, hyW, hd, ho⟩ hpre
    · have hy : 0 ∈ Code.eval (G.join Z).oracle c y := by rw [hc]; simp [Set.oracle_apply, hyW]
      obtain ⟨k, d, hd, ho⟩ := Code.exists_evaln_eq_some_of_mem_eval
        (σ := Code.setAnswers (G.join Z)) (by simp) hy
      set m := max τ.length k
      refine ⟨(List.range m).map fun z => decide (z ∈ G), k, d,
        hτ.prefix_map_range (le_max_left _ _), Code.evaln_eq_some_of_eqOn hd fun z hz => ?_, ho⟩
      exact Code.setAnswers_join_eq_prefixJoinAnswers_of_extendsBits (Set.extendsBits_map_range G m)
        (by simp only [List.length_map, List.length_range]
            have := Code.evaln_use_le hd; have := Set.mem_Iio.1 hz; omega)
  exact isSigma_zero_mem_iff_turingReducible.1
    (isDelta_one_iff_isSigma_zero.1 (isDelta_iff.2 ⟨hW, isSigma_not_iff.1 hcompl⟩))

/-- **Existence of a `Σ⁰₁(Z)`-avoiding degree strictly between `Z` and `Z′`** (relativized Shore
Exercise 5.3.4). -/
theorem exists_turingReducible_jump_forall_isSigma_one_turingReducible (Z : Set ℕ) :
    ∃ D : Set ℕ, TuringReducible Z.oracle D.oracle ∧
      TuringReducible D.oracle Z.jump.oracle ∧ ¬TuringReducible D.oracle Z.oracle ∧
      ∀ W : Set ℕ, IsSigma Z 1 (· ∈ W) → TuringReducible W.oracle D.oracle →
        TuringReducible W.oracle Z.oracle := by
  classical
  set G := TauCeti.bitLimit (stageRel Z)
  have hstep : ComputableIn₂ {Z.jump.oracle} fun (_ : ℕ) (q : ℕ × List Bool) =>
      meetRel Z q.1 q.2 ++ [false] :=
    (Primrec.list_concat.comp Primrec.id (Primrec.const false)).computableIn.comp
      ((computableIn₂_meetRel Z).comp ComputableIn.snd)
  have hG_le : TuringReducible G.oracle Z.jump.oracle :=
    TauCeti.turingReducible_bitLimit_of_computableIn (stageRel_prefix Z) (stageRel_covers Z)
      (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hstep)
  have hgen : ∀ W : Set (List Bool), IsSigma Z 1 (· ∈ W) →
      ∃ σ, G.ExtendsBits σ ∧ (σ ∈ W ∨ ∀ τ ∈ W, ¬σ <+: τ) := by
    intro W hW
    obtain ⟨s, hs⟩ := meetRel_spec Z hW
    rcases hs (stageRel Z s) with h | h
    · exact ⟨_, (TauCeti.extendsBits_bitLimit (stageRel_prefix Z) (s + 1)).of_prefix
        (List.prefix_append _ _), Or.inl h⟩
    · exact ⟨_, TauCeti.extendsBits_bitLimit (stageRel_prefix Z) s, Or.inr h⟩
  exact ⟨G.join Z, Set.turingReducible_join_right,
    Set.join_turingReducible hG_le Z.turingReducible_jump,
    fun h => relOneGeneric_not_turingReducible hgen (Set.turingReducible_join_left.trans h),
    fun _ hW hWD => relOneGeneric_isSigma_one_turingReducible hgen hW hWD⟩

end RelOneGeneric

end Set

namespace TauCeti.SetDegree

/-- **`Σ⁰₂` cannot be weakened to `Δ⁰₃` in Shoenfield jump inversion.** There is a `Δ⁰₃` set `D`
with `0′ < of D ≤ 0′′` such that no `Σ⁰₂` set has degree `of D`, so `of D ∉ jump '' Set.Iic 0′`. -/
theorem exists_isDelta_three_not_mem_image_jump_Iic_zeroJump :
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
