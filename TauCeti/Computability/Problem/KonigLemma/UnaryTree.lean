/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.CompProd
public import TauCeti.Computability.Problem.KonigLemma.Basic
import Mathlib.Data.List.GetD
import Mathlib.Order.SuccPred.Archimedean
import TauCeti.Computability.Primrec.List

/-!
# Unary block encoding of finitely branching trees

This file proves the upper bound `Problem.kl ≤_sW Problem.wkl * Problem.tj` via unary block
encoding of finite sequences of natural numbers into finite binary strings:

* `unaryBlock a = 1^a 0` encodes a single natural number `a : ℕ`;
* `unaryEncode σ` concatenates the blocks of the entries of `σ : List ℕ`;
* `unaryBinaryTree T` is the binary prefix closure `{w | ∃ σ ∈ T, w <+: unaryEncode σ}`.

For any infinite finitely branching tree `T ⊆ ℕ^{<ω}`, `unaryBinaryTree T` is an infinite
binary tree whose code is uniformly computable from the Turing jump of `encodeNatTree T`.
Conversely, every infinite path through `unaryBinaryTree T` contains infinitely many `0`s (since
`T` is finitely branching), so scanning the path with `decodeUnary` uniformly recovers an infinite
path through `T`.

## Main results

* `TauCeti.ReverseMathematics.kl_strongWeihrauchReducible_wkl_compProd_tj`:
  `Problem.kl ≤_sW Problem.wkl * Problem.tj`.

## References

* V. Brattka and T. Rakotoniaina, *On the uniform computational content of Ramsey's theorem*,
  J. Symbolic Logic 82 (2017), no. 4, 1278–1316.
* V. Brattka, G. Gherardi, and A. Pauly, *Weihrauch complexity in computable analysis*, in
  Handbook of Computability and Complexity in Analysis, Springer, 2021, 367–417.
-/

public section

open TauCeti.Oracle.Single TauCeti.SecondOrderArithmetic

namespace TauCeti.ReverseMathematics

section UnaryEncoding

private def unaryBlock (a : ℕ) : List Bool :=
  List.replicate a true ++ [false]

private def unaryEncode (σ : List ℕ) : List Bool :=
  σ.flatMap unaryBlock

private theorem unaryBlock_append_eq {a b : ℕ} {u v : List Bool}
    (h : unaryBlock a ++ u = unaryBlock b ++ v) : a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa [unaryBlock] using h
    | succ b => simp [unaryBlock, List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [unaryBlock, List.replicate_succ] at h
    | succ b =>
      simp only [unaryBlock, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

private theorem isPrefix_of_unaryEncode_isPrefix {σ τ : List ℕ}
    (h : unaryEncode σ <+: unaryEncode τ) : σ <+: τ := by
  induction σ generalizing τ with
  | nil => exact List.nil_prefix
  | cons a σ ih =>
    cases τ with
    | nil => simp [unaryEncode, unaryBlock] at h
    | cons b τ =>
      obtain ⟨t, ht⟩ := h
      simp only [unaryEncode, List.flatMap_cons, List.append_assoc] at ht
      obtain ⟨rfl, hrest⟩ := unaryBlock_append_eq ht
      obtain ⟨u, hu⟩ := ih ⟨t, hrest⟩
      exact ⟨u, by simp [hu]⟩

private theorem exists_eq_append_cons_of_unaryEncode_replicate_isPrefix {σ τ : List ℕ} {k : ℕ}
    (h : unaryEncode σ ++ List.replicate (k + 1) true <+: unaryEncode τ) :
    ∃ a τ', τ = σ ++ a :: τ' ∧ k + 1 ≤ a := by
  induction σ generalizing τ with
  | nil =>
    cases τ with
    | nil => simp [unaryEncode] at h
    | cons a τ' =>
      refine ⟨a, τ', rfl, ?_⟩
      by_contra hlt
      have ha : a < k + 1 := Nat.lt_of_not_le hlt
      obtain ⟨t, ht⟩ := h
      have hget := congrArg (fun l => l[a]?) ht
      have hleft : (unaryEncode [] ++ List.replicate (k + 1) true ++ t)[a]? = some true := by
        simp only [unaryEncode, List.flatMap_nil, List.nil_append]
        rw [List.getElem?_append_left (by simp [ha]), List.getElem?_replicate_of_lt ha]
      have hright : (unaryEncode (a :: τ'))[a]? = some false := by
        simp only [unaryEncode, List.flatMap_cons, unaryBlock, List.append_assoc]
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [hleft, hright] at hget
      simp at hget
  | cons b σ ih =>
    cases τ with
    | nil => simp [unaryEncode, unaryBlock] at h
    | cons c τ =>
      obtain ⟨t, ht⟩ := h
      simp only [unaryEncode, List.flatMap_cons, List.append_assoc] at ht
      obtain ⟨rfl, hrest⟩ := unaryBlock_append_eq ht
      have hsub : unaryEncode σ ++ List.replicate (k + 1) true <+: unaryEncode τ :=
        ⟨t, by simpa [unaryEncode, List.append_assoc] using hrest⟩
      obtain ⟨a, τ', rfl, ha⟩ := ih hsub
      exact ⟨a, τ', rfl, ha⟩

private def decodeUnaryStep (p : List ℕ × ℕ) (b : Bool) : List ℕ × ℕ :=
  if b then (p.1, p.2 + 1) else (p.1 ++ [p.2], 0)

private def decodeUnary (bs : List Bool) : List ℕ × ℕ :=
  bs.foldl decodeUnaryStep ([], 0)

private theorem eq_unaryEncode_decodeUnary (bs : List Bool) :
    bs = unaryEncode (decodeUnary bs).1 ++ List.replicate (decodeUnary bs).2 true := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    simp only [decodeUnary, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases b with
    | true =>
      simp only [decodeUnaryStep, ↓reduceIte]
      conv_lhs => rw [ih]
      simp [decodeUnary, List.replicate_succ', List.append_assoc]
    | false =>
      simp only [decodeUnaryStep, Bool.false_eq_true, ↓reduceIte, List.replicate_zero,
        List.append_nil, unaryEncode, List.flatMap_append, List.flatMap_singleton, unaryBlock]
      conv_lhs => rw [ih]
      simp [decodeUnary, unaryEncode, List.append_assoc]

private theorem decodeUnary_fst_prefix_append (bs cs : List Bool) :
    (decodeUnary bs).1 <+: (decodeUnary (bs ++ cs)).1 := by
  induction cs using List.reverseRecOn with
  | nil => simp
  | append_singleton cs b ih =>
    rw [← List.append_assoc]
    refine ih.trans ?_
    simp only [decodeUnary, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases b <;> simp [decodeUnaryStep]

private theorem primrec_unaryEncode : Primrec unaryEncode :=
  Primrec.list_flatMap Primrec.id
    (Primrec.list_append.comp (Primrec.list_replicate.comp Primrec.snd (Primrec.const true))
      (Primrec.const [false])).to₂

private theorem primrec_decodeUnary : Primrec decodeUnary := by
  have hstep : Primrec₂ fun (_ : List Bool) (q : (List ℕ × ℕ) × Bool) =>
      decodeUnaryStep q.1 q.2 :=
    (Primrec.cond (Primrec.snd.comp Primrec.snd)
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      ((Primrec.list_append.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
            (Primrec.const []))).pair (Primrec.const 0))).to₂.of_eq
      fun _ ⟨⟨l, n⟩, b⟩ => by cases b <;> rfl
  exact Primrec.list_foldl Primrec.id (Primrec.const ([], 0)) hstep

private theorem unaryEncode_injective : Function.Injective unaryEncode := fun σ τ h => by
  have h₁ : σ <+: τ := isPrefix_of_unaryEncode_isPrefix (by rw [h])
  have h₂ : τ <+: σ := isPrefix_of_unaryEncode_isPrefix (by rw [h])
  exact h₁.eq_of_length (le_antisymm h₁.length_le h₂.length_le)

private def unaryBinaryTree (T : Set (List ℕ)) : Set (List Bool) :=
  {w | ∃ σ ∈ T, w <+: unaryEncode σ}

private theorem isInfiniteBinaryTree_unaryBinaryTree {T : Set (List ℕ)} (hT : T.Infinite) :
    IsInfiniteBinaryTree (unaryBinaryTree T) :=
  isInfiniteTree_iff.2 ⟨isTree_iff.2 fun w a ⟨σ, hσ, hw⟩ =>
    ⟨σ, hσ, (List.prefix_append w [a]).trans hw⟩,
    (hT.image unaryEncode_injective.injOn).mono (by
      rintro _ ⟨σ, hσ, rfl⟩; exact ⟨σ, hσ, List.prefix_rfl⟩)⟩

private theorem decodeUnary_initialSegment_mono (g : ℕ → Bool) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    (decodeUnary (Descriptive.Tree.initialSegment g m₁)).1 <+:
      (decodeUnary (Descriptive.Tree.initialSegment g m₂)).1 := by
  obtain ⟨cs, hcs⟩ := Descriptive.Tree.initialSegment_prefix_initialSegment g hle
  exact hcs ▸ decodeUnary_fst_prefix_append _ cs

private theorem exists_stabilized_decodeUnary_length (g : ℕ → Bool) {N : ℕ}
    (hbdd : ∀ m, (decodeUnary (Descriptive.Tree.initialSegment g m)).1.length < N) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (decodeUnary (Descriptive.Tree.initialSegment g m)).1 =
        (decodeUnary (Descriptive.Tree.initialSegment g m₀)).1 := by
  obtain ⟨_, ⟨m₀, rfl⟩, hmax⟩ :=
    BddAbove.exists_isGreatest_of_nonempty
      (S := Set.range fun m => (decodeUnary (Descriptive.Tree.initialSegment g m)).1.length)
      ⟨N, by rintro _ ⟨m, rfl⟩; exact (hbdd m).le⟩
      (Set.range_nonempty _)
  refine ⟨m₀, fun m hm => ?_⟩
  have hpref := decodeUnary_initialSegment_mono g hm
  exact (hpref.eq_of_length (le_antisymm hpref.length_le (hmax ⟨m, rfl⟩))).symm

private theorem decodeUnary_length_unbounded {T : Set (List ℕ)} (hT : IsTree T)
    (hfin : IsFinitelyBranching T) {g : ℕ → Bool}
    (hg : IsPath g (unaryBinaryTree T)) (N : ℕ) :
    ∃ m : ℕ, N ≤ (decodeUnary (Descriptive.Tree.initialSegment g m)).1.length := by
  by_contra hbdd
  push Not at hbdd
  obtain ⟨m₀, hm₀⟩ := exists_stabilized_decodeUnary_length g hbdd
  let σ := (decodeUnary (Descriptive.Tree.initialSegment g m₀)).1
  have hσT : σ ∈ T := by
    obtain ⟨τ, hτ, hpre⟩ := isPath_iff.1 hg m₀
    exact hT.mem_of_prefix (isPrefix_of_unaryEncode_isPrefix
      ((List.prefix_append _ _).trans
        (eq_unaryEncode_decodeUnary (Descriptive.Tree.initialSegment g m₀) ▸ hpre))) hτ
  have hall_ext : ∀ k : ℕ, ∃ a ≥ k + 1, σ ++ [a] ∈ T := fun k => by
    let m := m₀ + (k + 1)
    obtain ⟨τ, hτ, hpre⟩ := isPath_iff.1 hg m
    have henc := eq_unaryEncode_decodeUnary (Descriptive.Tree.initialSegment g m)
    rw [hm₀ m (by omega)] at henc
    have hr_ge : k + 1 ≤ (decodeUnary (Descriptive.Tree.initialSegment g m)).2 := by
      have hlen := congrArg List.length henc
      have hlen₀ := congrArg List.length
        (eq_unaryEncode_decodeUnary (Descriptive.Tree.initialSegment g m₀))
      simp only [List.length_append, List.length_replicate,
        Descriptive.Tree.length_initialSegment] at hlen hlen₀
      omega
    have hrep : List.replicate (k + 1) true <+:
        List.replicate (decodeUnary (Descriptive.Tree.initialSegment g m)).2 true :=
      ⟨List.replicate ((decodeUnary (Descriptive.Tree.initialSegment g m)).2 - (k + 1)) true,
        by rw [← List.replicate_add]; congr 1; omega⟩
    have hrep_pre : unaryEncode σ ++ List.replicate (k + 1) true <+: unaryEncode τ :=
      ((List.prefix_append_right_inj _).2 hrep).trans (henc ▸ hpre)
    obtain ⟨a, τ', rfl, ha⟩ := exists_eq_append_cons_of_unaryEncode_replicate_isPrefix hrep_pre
    exact ⟨a, ha, hT.mem_of_prefix ⟨τ', by simp⟩ hτ⟩
  obtain ⟨M, hM⟩ := (isFinitelyBranching_iff.1 hfin σ hσT).bddAbove
  obtain ⟨a, ha, haT⟩ := hall_ext M
  have := hM haT
  omega

private theorem exists_isNatPath_of_isPath_unaryBinaryTree {T : Set (List ℕ)}
    (hT : IsTree T) (hfin : IsFinitelyBranching T) {g : ℕ → Bool}
    (hg : IsPath g (unaryBinaryTree T)) :
    ∃ f : ℕ → ℕ, IsNatPath f T ∧
      ∀ i m, i < (decodeUnary (Descriptive.Tree.initialSegment g m)).1.length →
        (decodeUnary (Descriptive.Tree.initialSegment g m)).1.getD i 0 = f i := by
  have hunb := decodeUnary_length_unbounded hT hfin hg
  have hagree : ∀ i m₁ m₂,
      i < (decodeUnary (Descriptive.Tree.initialSegment g m₁)).1.length →
      i < (decodeUnary (Descriptive.Tree.initialSegment g m₂)).1.length →
      (decodeUnary (Descriptive.Tree.initialSegment g m₁)).1.getD i 0 =
        (decodeUnary (Descriptive.Tree.initialSegment g m₂)).1.getD i 0 := by
    intro i m₁ m₂ h₁ h₂
    wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
    · exact (this m₂ m₁ h₂ h₁ (Nat.le_of_not_le hle)).symm
    obtain ⟨u, hu⟩ := decodeUnary_initialSegment_mono g hle
    rw [← hu, List.getD_append _ _ _ _ h₁]
  let f : ℕ → ℕ := fun i =>
    (decodeUnary (Descriptive.Tree.initialSegment g (hunb (i + 1)).choose)).1.getD i 0
  have hval : ∀ i m, i < (decodeUnary (Descriptive.Tree.initialSegment g m)).1.length →
      (decodeUnary (Descriptive.Tree.initialSegment g m)).1.getD i 0 = f i :=
    fun i m hi => hagree i m _ hi (by have := (hunb (i + 1)).choose_spec; omega)
  refine ⟨f, isPath_iff.2 fun N => ?_, hval⟩
  obtain ⟨m, hm⟩ := hunb N
  obtain ⟨τ, hτ, hpre⟩ := isPath_iff.1 hg m
  have hσT : (decodeUnary (Descriptive.Tree.initialSegment g m)).1 ∈ T :=
    hT.mem_of_prefix (isPrefix_of_unaryEncode_isPrefix
      ((List.prefix_append _ _).trans
        (eq_unaryEncode_decodeUnary (Descriptive.Tree.initialSegment g m) ▸ hpre))) hτ
  have hinit_pref : Descriptive.Tree.initialSegment f N <+:
      (decodeUnary (Descriptive.Tree.initialSegment g m)).1 := by
    refine List.prefix_iff_getElem?.2 fun i hi => ?_
    rw [Descriptive.Tree.length_initialSegment] at hi
    have hget := hval i m (by omega)
    have hlt_σ : i < (decodeUnary (Descriptive.Tree.initialSegment g m)).1.length := by omega
    rw [List.getElem?_eq_getElem hlt_σ, Option.some.injEq]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_σ, Option.getD_some] at hget
    refine hget.trans ?_
    simp [Descriptive.Tree.initialSegment_def]
  exact hT.mem_of_prefix hinit_pref hσT

private def unaryBinaryPred (q : ℕ × ℕ × List ℕ) : Bool :=
  match Encodable.decode₂ (List Bool) q.1, Encodable.decode₂ (List ℕ) (q.2.1 - 1) with
  | some w, some σ =>
    decide (q.2.1 ≠ 0) && decide (q.2.2[q.2.1 - 1]? = some 1) && decide (w <+: unaryEncode σ)
  | _, _ => false

private theorem primrec_unaryBinaryPred : Primrec unaryBinaryPred := by
  have hbody : Primrec₂ fun (p : (ℕ × ℕ × List ℕ) × List Bool) (σ : List ℕ) =>
      decide (p.1.2.1 ≠ 0) && decide (p.1.2.2[p.1.2.1 - 1]? = some 1) &&
        decide (p.2 <+: unaryEncode σ) :=
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.not.comp ((Primrec.eq.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.const 0)).decide))
        ((Primrec.eq.comp
          (Primrec.list_getElem?.comp
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.pred.comp
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
          (Primrec.const (some 1))).decide))
      (List.primrecRel_isPrefix.comp (Primrec.snd.comp Primrec.fst)
        (primrec_unaryEncode.comp Primrec.snd)).decide).to₂.of_eq
      fun ⟨⟨_, _, _⟩, _⟩ _ => by simp
  refine (Primrec.option_casesOn ((Primrec.decode₂ (α := List Bool)).comp Primrec.fst)
    (Primrec.const false)
    (Primrec.option_casesOn
      ((Primrec.decode₂ (α := List ℕ)).comp
        (Primrec.pred.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.const false) hbody).to₂).of_eq fun ⟨n, k, l⟩ => ?_
  unfold unaryBinaryPred
  cases Encodable.decode₂ (List Bool) n <;> simp only
  cases Encodable.decode₂ (List ℕ) (k - 1) <;> simp

private theorem setOf_exists_unaryBinaryPred (T : Set (List ℕ)) :
    {n | ∃ k, unaryBinaryPred (n, k, (List.range k).map ((encodeNatTree T).indicator 1)) = true} =
      encodeTree (unaryBinaryTree T) := by
  classical
  ext n
  simp only [Set.mem_ofPred_eq, unaryBinaryPred, mem_encodeTree_iff_decode₂]
  cases hdw : Encodable.decode₂ (List Bool) n with
  | none => simp
  | some w =>
    constructor
    · rintro ⟨k, hk⟩
      cases hdσ : Encodable.decode₂ (List ℕ) (k - 1) with
      | none => simp [hdσ] at hk
      | some σ =>
        simp only [hdσ, Bool.and_eq_true, decide_eq_true_eq,
          getElem?_map_range_indicator_eq_some_one_iff] at hk
        obtain ⟨⟨-, -, hσmem⟩, hpre⟩ := hk
        rw [← Encodable.decode₂_eq_some.1 hdσ, encode_mem_encodeTree_iff] at hσmem
        exact ⟨σ, hσmem, hpre⟩
    · rintro ⟨σ, hσT, hpre⟩
      refine ⟨Encodable.encode σ + 1, ?_⟩
      simp [Encodable.decode₂_eq_some.2 rfl, hσT, hpre]

private def decodeUnaryStepOpt (q : ℕ × ℕ × List ℕ) : Option Bool :=
  let σ := (decodeUnary (q.2.2.map fun x => decide (x = 1))).1
  if q.1.unpair.1 < σ.length then
    some (decide (σ.getD q.1.unpair.1 0 = q.1.unpair.2))
  else none

private theorem primrec_decodeUnaryStepOpt : Primrec decodeUnaryStepOpt := by
  have hσ : Primrec fun q : ℕ × ℕ × List ℕ =>
      (decodeUnary (q.2.2.map fun x => decide (x = 1))).1 :=
    Primrec.fst.comp (primrec_decodeUnary.comp
      (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        ((Primrec.eq.comp Primrec.snd (Primrec.const 1)).decide).to₂))
  exact Primrec.ite
    (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
      (Primrec.list_length.comp hσ))
    (Primrec.option_some.comp
      ((Primrec.eq.comp
        ((Primrec.list_getD 0).comp hσ (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))).decide))
    (Primrec.const none)

private theorem computesCharFun_decodeUnary_of_isPath {T : Set (List ℕ)} (hT : IsTree T)
    (hfin : IsFinitelyBranching T) {g : ℕ → Bool} (hg : IsPath g (unaryBinaryTree T))
    {cdec : Code}
    (hcdec : ∀ (A Y : Set ℕ),
      (∀ n, (∃ k b, decodeUnaryStepOpt (n, k, (List.range k).map (A.indicator 1)) = some b) ∧
        ∀ k b, decodeUnaryStepOpt (n, k, (List.range k).map (A.indicator 1)) = some b →
          (b = true ↔ n ∈ Y)) →
      ComputesCharFun A.oracle cdec Y) :
    ∃ f : ℕ → ℕ, IsNatPath f T ∧ ComputesCharFun (pathSet g).oracle cdec (encodeNatPath f) := by
  obtain ⟨f, hf, hval⟩ := exists_isNatPath_of_isPath_unaryBinaryTree hT hfin hg
  refine ⟨f, hf, hcdec (pathSet g) (encodeNatPath f) fun n => ⟨?_, fun k b hb => ?_⟩⟩
  · obtain ⟨k, hk⟩ := decodeUnary_length_unbounded hT hfin hg (n.unpair.1 + 1)
    refine ⟨k,
      decide ((decodeUnary (Descriptive.Tree.initialSegment g k)).1.getD n.unpair.1 0 = n.unpair.2),
      ?_⟩
    dsimp only [decodeUnaryStepOpt]
    rw [map_range_pathSet_indicator, ite_eq_left (by omega)]
  · dsimp only [decodeUnaryStepOpt] at hb
    rw [map_range_pathSet_indicator] at hb
    split_ifs at hb with hlt
    · simp only [Option.some.injEq] at hb
      subst hb
      rw [hval n.unpair.1 k hlt, decide_eq_true_eq, mem_encodeNatPath_iff]

/-- König's lemma strongly Weihrauch-reduces to `WKL * TJ`. -/
theorem kl_strongWeihrauchReducible_wkl_compProd_tj :
    Problem.kl ≤_sW Problem.wkl * Problem.tj := by
  classical
  obtain ⟨cj, hcj⟩ := exists_code_computesCharFun_jump_exists_answers primrec_unaryBinaryPred
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  obtain ⟨j, hj⟩ := exists_code_computesCharFun_join
  let e_bin : Code := cj.subst cR
  obtain ⟨c0, hc0⟩ := exists_code_computesCharFun_const (A := (∅ : Set ℕ))
    ⟨inferInstance, Computable.const false⟩
  obtain ⟨cs, hcs⟩ := exists_code_computesCharFun_const (A := {e_bin.encodeCode})
    (Primrec.eq.comp Primrec.id (Primrec.const e_bin.encodeCode)).computablePred
  obtain ⟨cdec, hcdec⟩ :=
    exists_code_computesCharFun_of_total_sound_answers primrec_decodeUnaryStepOpt
  refine strongWeihrauchReducible_iff.2
    ⟨j (j c0 .oracle) cs, cdec.subst cR, fun X hX => ?_⟩
  obtain ⟨T, hT, hfin, rfl⟩ := Problem.mem_instances_kl.1 hX
  have he_bin : ComputesCharFun (((∅ : Set ℕ).join (encodeNatTree T)).join
      (encodeNatTree T).jump).oracle e_bin (encodeTree (unaryBinaryTree T)) :=
    (hcR _ _).subst (by simpa only [setOf_exists_unaryBinaryPred T] using hcj (encodeNatTree T))
  have hall : ∀ Y ∈ Problem.tj.solutions (encodeNatTree T),
      ∃ W ∈ Problem.wkl.instances,
        ComputesCharFun (((∅ : Set ℕ).join (encodeNatTree T)).join Y).oracle e_bin W := by
    intro Y hY
    rw [Problem.mem_solutions_tj.1 hY]
    exact ⟨encodeTree (unaryBinaryTree T),
      Problem.encodeTree_mem_instances_wkl.2 (isInfiniteBinaryTree_unaryBinaryTree hT.infinite),
      he_bin⟩
  refine ⟨encodeCompProdInst ∅ (encodeNatTree T) e_bin,
    Problem.encodeCompProdInst_mem_instances_compProd.2 ⟨by simp, hall⟩,
    by
      rw [encodeCompProdInst_def]
      exact hj _ _ _ _ _ (hj _ _ _ _ _ (hc0 _) (computesCharFun_oracle _)) (hcs _),
    fun YV hYV => ?_⟩
  obtain ⟨Z', U', e', heq, -, Y, hY, W, -, he', V, hV, rfl⟩ := Problem.mem_solutions_compProd.1 hYV
  obtain ⟨rfl, rfl, rfl⟩ := encodeCompProdInst_inj.1 heq
  rw [Problem.mem_solutions_tj.1 hY] at he' ⊢
  obtain rfl : W = encodeTree (unaryBinaryTree T) := he'.unique he_bin
  obtain ⟨T', -, hT'eq, g, hg, rfl⟩ := Problem.mem_solutions_wkl.1 hV
  obtain rfl := encodeTree_injective hT'eq
  obtain ⟨f, hf, hfcomp⟩ := computesCharFun_decodeUnary_of_isPath hT.isTree hfin hg hcdec
  exact ⟨encodeNatPath f, Problem.encodeNatPath_mem_solutions_kl.2 ⟨hT, hfin, hf⟩,
    (hcR _ _).subst hfcomp⟩

end UnaryEncoding

end TauCeti.ReverseMathematics
