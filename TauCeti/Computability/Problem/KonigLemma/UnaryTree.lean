/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Problem.CompProd
public import TauCeti.Computability.Problem.KonigLemma.Basic
import Mathlib.Data.List.GetD
import TauCeti.Computability.Primrec.BitString
import TauCeti.Data.List.Infix
import TauCeti.Data.List.Range

/-!
# Unary block encoding of finitely branching trees

This file proves the upper bound `Problem.kl ≤_sW Problem.wkl * Problem.tj` via the unary block
encoding from `TauCeti.Computability.BitString.Unary`:

* `TauCeti.BitString.unaryBlock a = 1^a 0` encodes a single natural number `a : ℕ`;
* `TauCeti.BitString.unaryEncode σ` concatenates the blocks of the entries of `σ : List ℕ`;
* `unaryBinaryTree T` is the binary prefix closure `{w | ∃ σ ∈ T, w <+: BitString.unaryEncode σ}`.

For any infinite finitely branching tree `T ⊆ ℕ^{<ω}`, `unaryBinaryTree T` is an infinite
binary tree whose code is uniformly computable from the Turing jump of `encodeNatTree T`.
Conversely, every infinite path through `unaryBinaryTree T` contains infinitely many `0`s (since
`T` is finitely branching), so scanning the path with `TauCeti.BitString.decodeUnary` uniformly
recovers an infinite path through `T`.

## Main results

* `TauCeti.ReverseMathematics.Problem.encodeCompProdInst_mem_instances_wkl_compProd_tj`,
  `TauCeti.ReverseMathematics.Problem.mem_solutions_wkl_compProd_tj`: characterization of
  instances and solutions of `WKL * TJ` for a fixed second-stage binary tree.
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

private def unaryBinaryTree (T : Set (List ℕ)) : Set (List Bool) :=
  {w | ∃ σ ∈ T, w <+: BitString.unaryEncode σ}

private theorem isInfiniteBinaryTree_unaryBinaryTree {T : Set (List ℕ)} (hT : T.Infinite) :
    IsInfiniteBinaryTree (unaryBinaryTree T) :=
  isInfiniteTree_iff.2 ⟨isTree_iff.2 fun w a ⟨σ, hσ, hw⟩ =>
    ⟨σ, hσ, (List.prefix_append w [a]).trans hw⟩,
    (hT.image BitString.unaryEncode_injective.injOn).mono (by
      rintro _ ⟨σ, hσ, rfl⟩; exact ⟨σ, hσ, List.prefix_rfl⟩)⟩

private theorem decodeUnary_fst_mem_of_mem_unaryBinaryTree {T : Set (List ℕ)} (hT : IsTree T)
    {w : List Bool} (hw : w ∈ unaryBinaryTree T) : (BitString.decodeUnary w).1 ∈ T := by
  obtain ⟨τ, hτ, hpre⟩ := hw
  exact hT.mem_of_prefix (BitString.unaryEncode_prefix_iff.1
    ((List.prefix_append _ _).trans (BitString.eq_unaryEncode_decodeUnary w ▸ hpre))) hτ

private theorem decodeUnary_length_unbounded {T : Set (List ℕ)} (hT : IsTree T)
    (hfin : IsFinitelyBranching T) {g : ℕ → Bool}
    (hg : IsPath g (unaryBinaryTree T)) (N : ℕ) :
    ∃ m : ℕ, N ≤ (BitString.decodeUnary (Descriptive.Tree.initialSegment g m)).1.length := by
  by_contra hbdd
  push Not at hbdd
  obtain ⟨m₀, hm₀⟩ := List.exists_eq_of_forall_prefix_succ_of_length_le
    (fun m => BitString.decodeUnary_fst_prefix_of_prefix
      (Descriptive.Tree.initialSegment_prefix_initialSegment g m.le_succ))
    (fun m => (hbdd m).le)
  let σ := (BitString.decodeUnary (Descriptive.Tree.initialSegment g m₀)).1
  have hσT : σ ∈ T := decodeUnary_fst_mem_of_mem_unaryBinaryTree hT (isPath_iff.1 hg m₀)
  have hall_ext : ∀ k : ℕ, ∃ a ≥ k + 1, σ ++ [a] ∈ T := fun k => by
    let m := m₀ + (k + 1)
    obtain ⟨τ, hτ, hpre⟩ := isPath_iff.1 hg m
    have henc := BitString.eq_unaryEncode_decodeUnary (Descriptive.Tree.initialSegment g m)
    rw [hm₀ m (by omega)] at henc
    have hr_ge : k + 1 ≤ (BitString.decodeUnary (Descriptive.Tree.initialSegment g m)).2 := by
      have hlen := congrArg List.length henc
      have hlen₀ := congrArg List.length
        (BitString.eq_unaryEncode_decodeUnary (Descriptive.Tree.initialSegment g m₀))
      simp only [List.length_append, List.length_replicate,
        Descriptive.Tree.length_initialSegment] at hlen hlen₀
      omega
    have hrep : List.replicate (k + 1) true <+:
        List.replicate (BitString.decodeUnary (Descriptive.Tree.initialSegment g m)).2 true :=
      ⟨List.replicate
          ((BitString.decodeUnary (Descriptive.Tree.initialSegment g m)).2 - (k + 1)) true,
        by rw [← List.replicate_add]; congr 1; omega⟩
    have hrep_pre : BitString.unaryEncode σ ++ List.replicate (k + 1) true <+:
        BitString.unaryEncode τ :=
      ((List.prefix_append_right_inj _).2 hrep).trans (henc ▸ hpre)
    obtain ⟨a, τ', rfl, ha⟩ :=
      BitString.exists_eq_append_cons_of_unaryEncode_replicate_isPrefix hrep_pre
    exact ⟨a, ha, hT.mem_of_prefix ⟨τ', by simp⟩ hτ⟩
  obtain ⟨M, hM⟩ := (isFinitelyBranching_iff.1 hfin σ hσT).bddAbove
  obtain ⟨a, ha, haT⟩ := hall_ext M
  have := hM haT
  omega

private theorem exists_isNatPath_of_isPath_unaryBinaryTree {T : Set (List ℕ)}
    (hT : IsTree T) (hfin : IsFinitelyBranching T) {g : ℕ → Bool}
    (hg : IsPath g (unaryBinaryTree T)) :
    ∃ f : ℕ → ℕ, IsNatPath f T ∧
      ∀ i m, i < (BitString.decodeUnary (Descriptive.Tree.initialSegment g m)).1.length →
        (BitString.decodeUnary (Descriptive.Tree.initialSegment g m)).1.getD i 0 = f i := by
  have hunb := decodeUnary_length_unbounded hT hfin hg
  have hagree : ∀ i m₁ m₂,
      i < (BitString.decodeUnary (Descriptive.Tree.initialSegment g m₁)).1.length →
      i < (BitString.decodeUnary (Descriptive.Tree.initialSegment g m₂)).1.length →
      (BitString.decodeUnary (Descriptive.Tree.initialSegment g m₁)).1.getD i 0 =
        (BitString.decodeUnary (Descriptive.Tree.initialSegment g m₂)).1.getD i 0 := by
    intro i m₁ m₂ h₁ h₂
    rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂]
    exact List.eq_of_forall_prefix_succ_of_getElem?_eq_some
      (fun m => BitString.decodeUnary_fst_prefix_of_prefix
        (Descriptive.Tree.initialSegment_prefix_initialSegment g m.le_succ))
      (List.getElem?_eq_getElem h₁) (List.getElem?_eq_getElem h₂)
  let f : ℕ → ℕ := fun i =>
    (BitString.decodeUnary (Descriptive.Tree.initialSegment g (hunb (i + 1)).choose)).1.getD i 0
  have hval : ∀ i m, i < (BitString.decodeUnary (Descriptive.Tree.initialSegment g m)).1.length →
      (BitString.decodeUnary (Descriptive.Tree.initialSegment g m)).1.getD i 0 = f i :=
    fun i m hi => hagree i m _ hi (by have := (hunb (i + 1)).choose_spec; omega)
  refine ⟨f, isPath_iff.2 fun N => ?_, hval⟩
  obtain ⟨m, hm⟩ := hunb N
  have hσT : (BitString.decodeUnary (Descriptive.Tree.initialSegment g m)).1 ∈ T :=
    decodeUnary_fst_mem_of_mem_unaryBinaryTree hT (isPath_iff.1 hg m)
  have hinit_pref : Descriptive.Tree.initialSegment f N <+:
      (BitString.decodeUnary (Descriptive.Tree.initialSegment g m)).1 := by
    refine List.prefix_iff_getElem?.2 fun i hi => ?_
    rw [Descriptive.Tree.length_initialSegment] at hi
    have hget := hval i m (by omega)
    have hlt_σ : i < (BitString.decodeUnary (Descriptive.Tree.initialSegment g m)).1.length := by
      omega
    rw [List.getElem?_eq_getElem hlt_σ, Option.some.injEq]
    rw [List.getD_eq_getElem _ _ hlt_σ] at hget
    refine hget.trans ?_
    simp [Descriptive.Tree.initialSegment_def]
  exact hT.mem_of_prefix hinit_pref hσT

private def unaryBinaryPred (q : ℕ × ℕ × List ℕ) : Bool :=
  match Encodable.decode₂ (List Bool) q.1, Encodable.decode₂ (List ℕ) (q.2.1 - 1) with
  | some w, some σ =>
    decide (q.2.1 ≠ 0) && decide (q.2.2[q.2.1 - 1]? = some 1) &&
      decide (w <+: BitString.unaryEncode σ)
  | _, _ => false

private theorem primrec_unaryBinaryPred : Primrec unaryBinaryPred := by
  have hbody : Primrec₂ fun (p : (ℕ × ℕ × List ℕ) × List Bool) (σ : List ℕ) =>
      decide (p.1.2.1 ≠ 0) && decide (p.1.2.2[p.1.2.1 - 1]? = some 1) &&
        decide (p.2 <+: BitString.unaryEncode σ) :=
    (Primrec.and.comp
      (Primrec.and.comp
        ((Primrec.eq.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.const 0)).not.decide)
        ((Primrec.eq.comp
          (Primrec.list_getElem?.comp
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.pred.comp
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
          (Primrec.const (some 1))).decide))
      (List.primrecRel_isPrefix.comp (Primrec.snd.comp Primrec.fst)
        (BitString.primrec_unaryEncode.comp Primrec.snd)).decide).to₂.of_eq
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
          List.getElem?_map_range_indicator_eq_some_one_iff] at hk
        obtain ⟨⟨-, -, hσmem⟩, hpre⟩ := hk
        rw [← Encodable.decode₂_eq_some.1 hdσ, encode_mem_encodeTree_iff] at hσmem
        exact ⟨σ, hσmem, hpre⟩
    · rintro ⟨σ, hσT, hpre⟩
      refine ⟨Encodable.encode σ + 1, ?_⟩
      simp [Encodable.decode₂_eq_some.2 rfl, hσT, hpre]

private def decodeUnaryStepOpt (q : ℕ × ℕ × List ℕ) : Option Bool :=
  let σ := (BitString.decodeUnary (q.2.2.map fun x => decide (x = 1))).1
  if q.1.unpair.1 < σ.length then
    some (decide (σ.getD q.1.unpair.1 0 = q.1.unpair.2))
  else none

private theorem primrec_decodeUnaryStepOpt : Primrec decodeUnaryStepOpt := by
  have hσ : Primrec fun q : ℕ × ℕ × List ℕ =>
      (BitString.decodeUnary (q.2.2.map fun x => decide (x = 1))).1 :=
    Primrec.fst.comp (BitString.primrec_decodeUnary.comp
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
      decide ((BitString.decodeUnary (Descriptive.Tree.initialSegment g k)).1.getD n.unpair.1 0 =
        n.unpair.2),
      ?_⟩
    dsimp only [decodeUnaryStepOpt]
    rw [map_range_pathSet_indicator, ite_eq_left (by omega)]
  · dsimp only [decodeUnaryStepOpt] at hb
    rw [map_range_pathSet_indicator] at hb
    split_ifs at hb with hlt
    · simp only [Option.some.injEq] at hb
      subst hb
      rw [hval n.unpair.1 k hlt, decide_eq_true_eq, mem_encodeNatPath_iff]

/-- When `e` computes `encodeTree T` from `(Z ⊕ U) ⊕ U'`, `encodeCompProdInst Z U e` is an
instance of `WKL * TJ` if and only if `T` is an infinite binary tree. -/
theorem Problem.encodeCompProdInst_mem_instances_wkl_compProd_tj {Z U : Set ℕ} {e : Code}
    {T : Set (List Bool)}
    (he : ComputesCharFun ((Z.join U).join U.jump).oracle e (encodeTree T)) :
    encodeCompProdInst Z U e ∈ (Problem.wkl * Problem.tj).instances ↔
      IsInfiniteBinaryTree T := by
  rw [Problem.encodeCompProdInst_mem_instances_compProd]
  constructor
  · rintro ⟨-, hall⟩
    obtain ⟨W, hW, he'⟩ := hall U.jump (Problem.mem_solutions_tj.2 rfl)
    rwa [he'.unique he, Problem.encodeTree_mem_instances_wkl] at hW
  · intro hT
    refine ⟨by simp, fun Y hY => ?_⟩
    rw [Problem.mem_solutions_tj.1 hY]
    exact ⟨encodeTree T, Problem.encodeTree_mem_instances_wkl.2 hT, he⟩

/-- When `e` computes `encodeTree T` from `(Z ⊕ U) ⊕ U'`, the solutions of
`encodeCompProdInst Z U e` in `WKL * TJ` are precisely the joins `U' ⊕ pathSet g` for infinite
paths `g` through `T` (with `T` an infinite binary tree). -/
theorem Problem.mem_solutions_wkl_compProd_tj {Z U S : Set ℕ} {e : Code}
    {T : Set (List Bool)}
    (he : ComputesCharFun ((Z.join U).join U.jump).oracle e (encodeTree T)) :
    S ∈ (Problem.wkl * Problem.tj).solutions (encodeCompProdInst Z U e) ↔
      IsInfiniteBinaryTree T ∧ ∃ g : ℕ → Bool, IsPath g T ∧ U.jump.join (pathSet g) = S := by
  constructor
  · intro hS
    obtain ⟨Z', U', e', heq, -, Y, hY, W, -, he', V, hV, rfl⟩ :=
      Problem.mem_solutions_compProd.1 hS
    obtain ⟨rfl, rfl, rfl⟩ := encodeCompProdInst_inj.1 heq
    rw [Problem.mem_solutions_tj.1 hY] at he' ⊢
    obtain rfl : W = encodeTree T := he'.unique he
    obtain ⟨T', hT', hT'eq, g, hg, rfl⟩ := Problem.mem_solutions_wkl.1 hV
    obtain rfl := encodeTree_injective hT'eq
    exact ⟨hT', g, hg, rfl⟩
  · rintro ⟨hT, g, hg, rfl⟩
    refine Problem.join_mem_solutions_compProd.2
      ⟨(Problem.encodeCompProdInst_mem_instances_compProd.1
          ((Problem.encodeCompProdInst_mem_instances_wkl_compProd_tj he).2 hT)).2,
        Problem.mem_solutions_tj.2 rfl, encodeTree T,
        Problem.encodeTree_mem_instances_wkl.2 hT, he,
        Problem.pathSet_mem_solutions_wkl.2 ⟨hT, hg⟩⟩

/-- König's lemma strongly Weihrauch-reduces to `WKL * TJ`. -/
theorem kl_strongWeihrauchReducible_wkl_compProd_tj :
    Problem.kl ≤_sW Problem.wkl * Problem.tj := by
  classical
  obtain ⟨cj, hcj⟩ :=
    exists_code_computesCharFun_jump_exists_answers primrec_unaryBinaryPred.to_comp
  obtain ⟨cR, hcR⟩ := exists_code_computesCharFun_join_right
  obtain ⟨j, hj⟩ := exists_code_computesCharFun_join
  let e_bin : Code := cj.subst cR
  obtain ⟨c0, hc0⟩ := exists_code_computesCharFun_const (A := (∅ : Set ℕ))
    ⟨inferInstance, Computable.const false⟩
  obtain ⟨cs, hcs⟩ := exists_code_computesCharFun_const (A := {e_bin.encodeCode})
    (Primrec.eq.comp Primrec.id (Primrec.const e_bin.encodeCode)).computablePred
  obtain ⟨cdec, hcdec⟩ :=
    exists_code_computesCharFun_of_total_sound_answers primrec_decodeUnaryStepOpt.to_comp
  refine strongWeihrauchReducible_iff.2
    ⟨j (j c0 .oracle) cs, cdec.subst cR, fun X hX => ?_⟩
  obtain ⟨T, hT, hfin, rfl⟩ := Problem.mem_instances_kl.1 hX
  have he_bin : ComputesCharFun (((∅ : Set ℕ).join (encodeNatTree T)).join
      (encodeNatTree T).jump).oracle e_bin (encodeTree (unaryBinaryTree T)) :=
    (hcR _ _).subst (by simpa only [setOf_exists_unaryBinaryPred T] using hcj (encodeNatTree T))
  refine ⟨encodeCompProdInst ∅ (encodeNatTree T) e_bin,
    (Problem.encodeCompProdInst_mem_instances_wkl_compProd_tj he_bin).2
      (isInfiniteBinaryTree_unaryBinaryTree hT.infinite),
    by
      rw [encodeCompProdInst_def]
      exact hj _ _ _ _ _ (hj _ _ _ _ _ (hc0 _) (computesCharFun_oracle _)) (hcs _),
    fun YV hYV => ?_⟩
  obtain ⟨-, g, hg, rfl⟩ := (Problem.mem_solutions_wkl_compProd_tj he_bin).1 hYV
  obtain ⟨f, hf, hfcomp⟩ := computesCharFun_decodeUnary_of_isPath hT.isTree hfin hg hcdec
  exact ⟨encodeNatPath f, Problem.encodeNatPath_mem_solutions_kl.2 ⟨hT, hfin, hf⟩,
    (hcR _ _).subst hfcomp⟩

end UnaryEncoding

end TauCeti.ReverseMathematics
