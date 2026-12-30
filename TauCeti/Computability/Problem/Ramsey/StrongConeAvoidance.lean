/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Join
public import TauCeti.Computability.TuringDegree
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Ideal
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.List
import TauCeti.Data.Set.Infinite
import TauCeti.SecondOrderArithmetic.OmegaModels.ConeAvoidance
import TauCeti.SecondOrderArithmetic.OmegaModels.Tree
import TauCeti.SecondOrderArithmetic.OmegaModels.TuringIdeal

/-!
# Strong cone avoidance for `RT¹`

This file proves **strong cone avoidance** for the infinitary pigeonhole principle (`RT¹`): given
any sets `A, C : Set ℕ` with `¬ (C ≤_T A)` and any (not necessarily computable!) finite coloring
`c : ℕ → α`, there exist a color `a : α` and an infinite `c`-homogeneous set `H` such that
`¬ (C ≤_T H ⊕ A)` (`Set.exists_infinite_monochromatic_not_turingReducible_join`). More generally,
any infinite `A`-computable reservoir `S` contains such a homogeneous set
(`Set.Infinite.exists_infinite_subset_monochromatic_not_turingReducible_join`).

The two-color case argues by contradiction using forcing conditions `(F₀, F₁, m, L, P)` over a
fixed pair of sets `B₀, B₁` covering `ℕ`: `F₀ ⊆ B₀` and `F₁ ⊆ B₁` are finite initial parts below
`m`, `L` is an infinite `P`-computable reservoir above `m`, and `P ≥_T A` avoids `C`. To diagonalize
against a pair of oracle programs `(e₀, e₁)`, we form the `P`-computable binary tree
`avoidColorTree` of strings avoiding forcing witnesses for `e₀` (on color `0`) and `e₁` (on color
`1`). Either some `k` makes the tree for `1 - C(k)` finite—allowing a finite extension along the
characteristic string of `B₁` that forces a wrong output on one side—or else some `k` makes the
tree for `C(k)` infinite, in which case the relativized cone avoidance basis theorem
(`TauCeti.SecondOrderArithmetic.exists_path_not_turingReducible_join`) yields a path splitting
`L` into two `P'`-computable halves (with `C ≰_T P'`), at least one infinite and forcing `eᵢ` to
fail at `k`. Finite colorings follow by induction on the number of colors via `Nat.nth`.

## Main results

* `Set.exists_infinite_monochromatic_not_turingReducible_join`: strong cone avoidance for any
  finite coloring `c : ℕ → α`.
* `Set.Infinite.exists_infinite_subset_monochromatic_not_turingReducible_join`: strong cone
  avoidance inside any infinite `A`-computable set `S`.

## References

* D. D. Dzhafarov and C. G. Jockusch, *Ramsey's theorem and cone avoidance*, J. Symbolic Logic
  74 (2009), no. 2, 557–578, Theorem 2.1.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Lemma 8.5.7.
-/

public section

open TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy TauCeti.SecondOrderArithmetic

/-! ### Bit-prefix and `Nat.nth` helpers -/

private theorem mem_equivBitIndices_lt_of_lt_two_pow {d n x : ℕ} (hd : d < 2 ^ n)
    (hx : x ∈ Finset.equivBitIndices d) : x < n :=
  (Nat.pow_lt_pow_iff_right one_lt_two).1
    ((Nat.ge_two_pow_of_testBit (by simpa using hx)).trans_lt hd)

private theorem computableIn_count_mem {S : Set ℕ} [DecidablePred (· ∈ S)] :
    ComputableIn {S.oracle} fun n : ℕ => Nat.count (· ∈ S) n := by
  have hind : ComputableIn₂ {S.oracle} fun (_ : ℕ) (i : ℕ) => S.indicator (1 : ℕ → ℕ) i :=
    S.computableIn_indicator.comp ComputableIn.snd
  have hsum : ComputableIn {S.oracle} fun n : ℕ => ((List.range n).map (S.indicator 1)).sum :=
    (Primrec.list_sum Primrec.id).computableIn.comp (hind.list_range_map.comp
      (ComputableIn.id.pair ComputableIn.id))
  refine hsum.of_eq fun n => congrArg Part.some ?_
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Nat.count_succ]
    by_cases hn : n ∈ S <;> simp [hn]

private theorem turingReducible_image_nth_join {S A H : Set ℕ} (hS : S.Infinite)
    (hSA : TuringReducible S.oracle A.oracle) :
    TuringReducible (Nat.nth (· ∈ S) '' H).oracle (H.join A).oracle := by
  classical
  have hcount : ComputableIn {(H.join A).oracle} fun x : ℕ => Nat.count (· ∈ S) x :=
    (computableIn_count_mem (S := S)).subst
      (by simpa using hSA.trans Set.turingReducible_join_right)
  have hmemS : IsSigma (H.join A) 0 (· ∈ S) :=
    isSigma_zero_mem_iff_turingReducible.2 (hSA.trans Set.turingReducible_join_right)
  have hmemH : IsSigma (H.join A) 0 (fun x : ℕ => Nat.count (· ∈ S) x ∈ H) :=
    (isSigma_zero_mem_iff_turingReducible.2 Set.turingReducible_join_left).preimage hcount
  refine isSigma_zero_mem_iff_turingReducible.1 ((hmemS.and hmemH).of_eq fun x => ?_)
  constructor
  · rintro ⟨hxS, hxH⟩
    exact ⟨Nat.count (· ∈ S) x, hxH, Nat.nth_count hxS⟩
  · rintro ⟨n, hnH, rfl⟩
    exact ⟨Nat.nth_mem_of_infinite hS n, by rwa [Nat.count_nth_of_infinite (p := (· ∈ S)) hS n]⟩

/-! ### The two-sided avoidance binary tree -/

/-- A finite string `σ` witnesses a forcing extension of `F` inside `L` along the `b`-side of
`σ` making program `e` output `v` on input `k`. -/
private def SideWitnesses (A L : Set ℕ) (F : Finset ℕ) (e : Code) (k v : ℕ)
    (b : Bool) (σ : List Bool) : Prop :=
  ∃ d < 2 ^ σ.length,
    (∀ x < σ.length, x ∈ Finset.equivBitIndices d → x ∈ L ∧ σ.getD x (!b) = b) ∧
    Code.AgreesAt
      (Code.bitAnswers (A.joinBits (codeBits (Finset.equivBitIndices.symm F ||| d) σ.length)))
      σ.length e (fun _ => v) k

private theorem sideWitnesses_of_prefix {A L : Set ℕ} {F : Finset ℕ} {e : Code} {k v : ℕ}
    {b : Bool} {σ τ : List Bool} (hστ : σ <+: τ) (h : SideWitnesses A L F e k v b σ) :
    SideWitnesses A L F e k v b τ := by
  obtain ⟨d, hd, hvalid, hag⟩ := h
  refine ⟨d, hd.trans_le (Nat.pow_le_pow_right (by omega) hστ.length_le), ?_, ?_⟩
  · intro x _ hxD
    have hxσ : x < σ.length := mem_equivBitIndices_lt_of_lt_two_pow hd hxD
    obtain ⟨hxL, hbit⟩ := hvalid x hxσ hxD
    refine ⟨hxL, ?_⟩
    have hget : τ[x]? = σ[x]? := by
      rw [List.prefix_iff_getElem?.1 hστ x hxσ, List.getElem?_eq_getElem hxσ]
    simpa [List.getD_eq_getElem?_getD, hget] using hbit
  · have hpre : codeBits (Finset.equivBitIndices.symm F ||| d) σ.length <+:
        codeBits (Finset.equivBitIndices.symm F ||| d) τ.length :=
      List.prefix_iff_eq_take.2 (by
        simp [codeBits_def, ← List.map_take, List.take_range, min_eq_left hστ.length_le])
    exact Code.agreesAt_bitAnswers_of_prefix_of_le
      (Set.joinBits_prefix_joinBits hpre) hστ.length_le hag

private noncomputable def avoidColorTree (A L : Set ℕ) (F₀ F₁ : Finset ℕ) (e₀ e₁ : Code)
    (k v : ℕ) : Descriptive.tree Bool :=
  ⟨{σ | ¬ SideWitnesses A L F₀ e₀ k v false σ ∧ ¬ SideWitnesses A L F₁ e₁ k v true σ},
    fun σ a ⟨h0, h1⟩ =>
      ⟨fun h => h0 (sideWitnesses_of_prefix (List.prefix_append σ [a]) h),
       fun h => h1 (sideWitnesses_of_prefix (List.prefix_append σ [a]) h)⟩⟩

private theorem mem_avoidColorTree {A L : Set ℕ} {F₀ F₁ : Finset ℕ} {e₀ e₁ : Code} {k v : ℕ}
    {σ : List Bool} :
    σ ∈ avoidColorTree A L F₀ F₁ e₀ e₁ k v ↔
      ¬ SideWitnesses A L F₀ e₀ k v false σ ∧ ¬ SideWitnesses A L F₁ e₁ k v true σ :=
  Iff.rfl

private theorem isSigma_zero_sideWitnesses {P A L : Set ℕ}
    (hAP : TuringReducible A.oracle P.oracle) (hLP : TuringReducible L.oracle P.oracle)
    (F : Finset ℕ) (e : Code) (v : ℕ) (b : Bool) :
    IsSigma P 0 fun p : ℕ × List Bool => SideWitnesses A L F e p.1 v b p.2 := by
  let cF := Finset.equivBitIndices.symm F
  have hmemD : IsSigma P 0 fun r : ((ℕ × List Bool) × ℕ) × ℕ =>
      r.2 ∈ Finset.equivBitIndices r.1.2 :=
    (isSigma_zero_empty_iff_computablePred.2
      (Primrec.mem_equivBitIndices.comp
        (Primrec.snd.comp Primrec.fst) Primrec.snd).computablePred).of_empty
  have hbit : IsSigma P 0 fun r : ((ℕ × List Bool) × ℕ) × ℕ =>
      r.1.1.2.getD r.2 (!b) = b :=
    (isSigma_zero_empty_iff_computablePred.2
      (Primrec.eq.comp
        ((Primrec.list_getD (!b)).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          Primrec.snd)
        (Primrec.const b)).computablePred).of_empty
  have hmemL : IsSigma P 0 fun r : ((ℕ × List Bool) × ℕ) × ℕ => r.2 ∈ L :=
    (isSigma_zero_mem_iff_turingReducible.2 hLP).preimage ComputableIn.snd
  have hvalid : IsSigma P 0 fun q : (ℕ × List Bool) × ℕ =>
      ∀ x < q.1.2.length, x ∈ Finset.equivBitIndices q.2 →
        x ∈ L ∧ q.1.2.getD x (!b) = b :=
    (IsSigma.imp (isPi_zero_iff.2 hmemD) (hmemL.and hbit)).forall_lt
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)).computableIn
  have hbits : Primrec fun q : (ℕ × List Bool) × ℕ =>
      (codeBits (cF ||| q.2) q.1.2.length, q.1.2.length, q.1.1, v) := by
    have hlor : Primrec fun q : (ℕ × List Bool) × ℕ => cF ||| q.2 :=
      (Primrec.nat_lor.comp (Primrec.const cF) Primrec.snd).of_eq fun _ => by rw [Nat.lor_eq]
    have hlist : Primrec fun q : (ℕ × List Bool) × ℕ => codeBits (cF ||| q.2) q.1.2.length :=
      primrec₂_codeBits.comp hlor (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
    exact hlist.pair ((Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)).pair
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.const v)))
  have hag : IsSigma P 0 fun q : (ℕ × List Bool) × ℕ =>
      Code.AgreesAt (Code.bitAnswers (A.joinBits (codeBits (cF ||| q.2) q.1.2.length)))
        q.1.2.length e (fun _ => v) q.1.1 :=
    ((isSigma_zero_agreesAt_joinBits A e).mono_oracle hAP).preimage hbits.computableIn
  have hbound : ComputableIn {P.oracle} fun p : ℕ × List Bool => 2 ^ p.2.length :=
    (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.list_length.comp Primrec.snd)).computableIn
  exact (hvalid.and hag).exists_lt hbound

private theorem turingReducible_encode_avoidColorTree {P A L : Set ℕ}
    (hAP : TuringReducible A.oracle P.oracle) (hLP : TuringReducible L.oracle P.oracle)
    (F₀ F₁ : Finset ℕ) (e₀ e₁ : Code) (k v : ℕ) :
    TuringReducible
      (Encodable.encode '' (avoidColorTree A L F₀ F₁ e₀ e₁ k v : Set (List Bool))).oracle
      P.oracle := by
  have h0 : IsSigma P 0 fun σ : List Bool => ¬ SideWitnesses A L F₀ e₀ k v false σ :=
    isPi_zero_iff.1 (isPi_not_iff.2
      ((isSigma_zero_sideWitnesses hAP hLP F₀ e₀ v false).preimage
        ((ComputableIn.const k).pair ComputableIn.id)))
  have h1 : IsSigma P 0 fun σ : List Bool => ¬ SideWitnesses A L F₁ e₁ k v true σ :=
    isPi_zero_iff.1 (isPi_not_iff.2
      ((isSigma_zero_sideWitnesses hAP hLP F₁ e₁ v true).preimage
        ((ComputableIn.const k).pair ComputableIn.id)))
  exact isSigma_zero_mem_iff_turingReducible_image_encode.1
    ((h0.and h1).of_eq fun _ => mem_avoidColorTree.symm)

private theorem isSigma_one_finite_avoidColorTree {P A L : Set ℕ}
    (hAP : TuringReducible A.oracle P.oracle) (hLP : TuringReducible L.oracle P.oracle)
    (F₀ F₁ : Finset ℕ) (e₀ e₁ : Code) (v : ℕ) :
    IsSigma P 1 fun k : ℕ =>
      (avoidColorTree A L F₀ F₁ e₀ e₁ k v : Set (List Bool)).Finite :=
  isSigma_one_finite_tree (fun k => avoidColorTree A L F₀ F₁ e₀ e₁ k v) <|
    ((isSigma_zero_sideWitnesses hAP hLP F₀ e₀ v false).or
      (isSigma_zero_sideWitnesses hAP hLP F₁ e₁ v true)).of_eq fun _ => by
      simp only [mem_avoidColorTree]; tauto

private theorem not_mem_eval_of_no_sideWitnesses {A L H : Set ℕ} {F : Finset ℕ}
    {e : Code} {k v m₀ : ℕ} {b : Bool} {f : ℕ → Bool}
    (hno : ∀ m, ¬ SideWitnesses A L F e k v b (Descriptive.Tree.initialSegment f m))
    (hF_lt : ∀ x ∈ F, x < m₀) (hL_ge : ∀ x ∈ L, m₀ ≤ x)
    (hsub₁ : (F : Set ℕ) ⊆ H) (hsub₂ : H ⊆ (F : Set ℕ) ∪ {x ∈ L | f x = b}) :
    v ∉ Code.eval (H.join A).oracle e k := by
  intro hv
  obtain ⟨M, -, d, hd_lt, hd, hag⟩ :=
    exists_agreesAt_joinBits_codeBits_of_mem_eval (L := {x ∈ L | f x = b})
      hF_lt (fun _ h => hL_ge _ h.1) hsub₁ hsub₂ hv
  refine hno M ⟨d, by simpa [Descriptive.Tree.length_initialSegment] using hd_lt, ?_, ?_⟩
  · intro x hx hxD
    have ⟨_, _, hxL, hfx⟩ := hd x hxD
    rw [Descriptive.Tree.length_initialSegment] at hx
    exact ⟨hxL, by
      simp [Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD, hx, hfx]⟩
  · simpa [Descriptive.Tree.length_initialSegment] using hag

/-! ### Two-color forcing -/

private structure RT1Cond (A C B₀ B₁ : Set ℕ) where
  F₀ : Finset ℕ
  F₁ : Finset ℕ
  m : ℕ
  L : Set ℕ
  P : Set ℕ
  hF₀_sub : (F₀ : Set ℕ) ⊆ B₀
  hF₁_sub : (F₁ : Set ℕ) ⊆ B₁
  hF₀_lt : ∀ x ∈ F₀, x < m
  hF₁_lt : ∀ x ∈ F₁, x < m
  hL_inf : L.Infinite
  hL_ge : ∀ x ∈ L, m ≤ x
  hAP : TuringReducible A.oracle P.oracle
  hCP : ¬ TuringReducible C.oracle P.oracle
  hLP : TuringReducible L.oracle P.oracle

private instance {A C B₀ B₁ : Set ℕ} : Preorder (RT1Cond A C B₀ B₁) where
  le c₁ c₂ := c₁.F₀ ⊆ c₂.F₀ ∧ c₁.F₁ ⊆ c₂.F₁ ∧ c₁.m ≤ c₂.m ∧ c₂.L ⊆ c₁.L ∧
    TuringReducible c₁.P.oracle c₂.P.oracle ∧
    (∀ x ∈ c₂.F₀, x ∉ c₁.F₀ → x ∈ c₁.L) ∧
    (∀ x ∈ c₂.F₁, x ∉ c₁.F₁ → x ∈ c₁.L)
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl, le_rfl, Set.Subset.rfl,
    TuringReducible.refl _, fun _ h hn => absurd h hn, fun _ h hn => absurd h hn⟩
  le_trans c₁ c₂ c₃ h₁₂ h₂₃ :=
    ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, h₁₂.2.2.1.trans h₂₃.2.2.1,
     h₂₃.2.2.2.1.trans h₁₂.2.2.2.1, h₁₂.2.2.2.2.1.trans h₂₃.2.2.2.2.1,
     fun x hx₃ hnx₁ => by
       by_cases hx₂ : x ∈ c₂.F₀
       · exact h₁₂.2.2.2.2.2.1 x hx₂ hnx₁
       · exact h₁₂.2.2.2.1 (h₂₃.2.2.2.2.2.1 x hx₃ hx₂),
     fun x hx₃ hnx₁ => by
       by_cases hx₂ : x ∈ c₂.F₁
       · exact h₁₂.2.2.2.2.2.2 x hx₂ hnx₁
       · exact h₁₂.2.2.2.1 (h₂₃.2.2.2.2.2.2 x hx₃ hx₂)⟩

private theorem turingReducible_inter_Ici {L P : Set ℕ} (hLP : TuringReducible L.oracle P.oracle)
    (M : ℕ) : TuringReducible (L ∩ Set.Ici M).oracle P.oracle := by
  rw [← Set.compl_Iio, ← Set.sdiff_eq]
  exact (isTuringIdeal_setOf_turingReducible P.oracle).diff_mem hLP
    ((isTuringIdeal_setOf_turingReducible P.oracle).mem_of_finite (Set.finite_Iio M))

private theorem infinite_inter_Ici {L : Set ℕ} (hL : L.Infinite) (M : ℕ) :
    (L ∩ Set.Ici M).Infinite := by
  rw [← Set.compl_Iio, ← Set.sdiff_eq]
  exact hL.sdiff (Set.finite_Iio M)

private theorem infinite_inter_left_of_no_cone_avoiding {A C B₀ B₁ : Set ℕ}
    (hcov : B₀ ∪ B₁ = Set.univ)
    (hnone : ∀ H : Set ℕ, H.Infinite → (H ⊆ B₀ ∨ H ⊆ B₁) →
      TuringReducible C.oracle (H.join A).oracle)
    (c : RT1Cond A C B₀ B₁) : (c.L ∩ B₀).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let H := c.L \ (c.L ∩ B₀)
  have hHsub : H ⊆ B₁ := fun x ⟨hxL, hnot0⟩ =>
    (Set.eq_univ_iff_forall.1 hcov x).resolve_left fun hx0 => hnot0 ⟨hxL, hx0⟩
  have hred := hnone H (c.hL_inf.sdiff hfin) (Or.inr hHsub)
  have hHP : TuringReducible H.oracle c.P.oracle :=
    (isTuringIdeal_setOf_turingReducible c.P.oracle).diff_mem c.hLP
      ((isTuringIdeal_setOf_turingReducible c.P.oracle).mem_of_finite hfin)
  exact c.hCP (hred.trans (Set.join_turingReducible hHP c.hAP))

private def RT1Cond.swap {A C B₀ B₁ : Set ℕ} (c : RT1Cond A C B₀ B₁) : RT1Cond A C B₁ B₀ :=
  ⟨c.F₁, c.F₀, c.m, c.L, c.P, c.hF₁_sub, c.hF₀_sub, c.hF₁_lt, c.hF₀_lt,
   c.hL_inf, c.hL_ge, c.hAP, c.hCP, c.hLP⟩

private theorem RT1Cond.swap_le_swap {A C B₀ B₁ : Set ℕ} {c₁ c₂ : RT1Cond A C B₀ B₁}
    (h : c₁ ≤ c₂) : c₁.swap ≤ c₂.swap :=
  ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2, h.2.2.2.2.2.1⟩

private theorem exists_rt1Cond_extend_F₀ {A C B₀ B₁ : Set ℕ} (c : RT1Cond A C B₀ B₁)
    {e : Code} {k M d : ℕ} (hM : c.m ≤ M)
    (hD : ∀ x ∈ Finset.equivBitIndices d, x < M ∧ x ∈ c.L ∧ x ∈ B₀)
    (hag : Code.AgreesAt
      (Code.bitAnswers (A.joinBits (codeBits (Finset.equivBitIndices.symm c.F₀ ||| d) M)))
      M e (fun _ => 1 - C.indicator 1 k) k) :
    ∃ c' : RT1Cond A C B₀ B₁, c ≤ c' ∧
      ∀ H₀, (c'.F₀ : Set ℕ) ⊆ H₀ → H₀ ⊆ (c'.F₀ : Set ℕ) ∪ c'.L →
        C.indicator 1 k ∉ Code.eval (H₀.join A).oracle e k := by
  let D := Finset.equivBitIndices d
  let c' : RT1Cond A C B₀ B₁ :=
    { F₀ := c.F₀ ∪ D, F₁ := c.F₁, m := M, L := c.L ∩ Set.Ici M, P := c.P
      hF₀_sub := fun x hx => (Finset.mem_union.1 hx).elim
        (fun h => c.hF₀_sub h) (fun h => (hD x h).2.2)
      hF₁_sub := c.hF₁_sub
      hF₀_lt := fun x hx => (Finset.mem_union.1 hx).elim
        (fun h => (c.hF₀_lt x h).trans_le hM) (fun h => (hD x h).1)
      hF₁_lt := fun x hx => (c.hF₁_lt x hx).trans_le hM
      hL_inf := infinite_inter_Ici c.hL_inf M
      hL_ge := fun _ h => h.2
      hAP := c.hAP, hCP := c.hCP
      hLP := turingReducible_inter_Ici c.hLP M }
  refine ⟨c', ⟨Finset.subset_union_left, Finset.Subset.rfl, hM,
    Set.inter_subset_left, TuringReducible.refl _,
    fun x hx hnx => (hD x ((Finset.mem_union.1 hx).resolve_left hnx)).2.1,
    fun _ h hn => absurd h hn⟩, fun H₀ h1 h2 => ?_⟩
  have heq : Finset.equivBitIndices.symm (c.F₀ ∪ D) = Finset.equivBitIndices.symm c.F₀ ||| d :=
    Finset.equivBitIndices.injective (by
      rw [Equiv.apply_symm_apply, Finset.equivBitIndices_lor, Equiv.apply_symm_apply])
  have hbits : H₀.ExtendsBits (codeBits (Finset.equivBitIndices.symm c.F₀ ||| d) M) :=
    heq ▸ extendsBits_codeBits_of_subset_union_Ici h1
      (h2.trans (Set.union_subset_union_right _ Set.inter_subset_right))
  exact not_mem_eval_indicator_of_agreesAt_compl hbits hag

private theorem exists_rt1Cond_of_finite_tree {A C B₀ B₁ : Set ℕ} (hcov : B₀ ∪ B₁ = Set.univ)
    (c : RT1Cond A C B₀ B₁) (e₀ e₁ : Code) (k : ℕ)
    (hfin : (avoidColorTree A c.L c.F₀ c.F₁ e₀ e₁ k (1 - C.indicator 1 k) :
      Set (List Bool)).Finite) :
    ∃ c' : RT1Cond A C B₀ B₁, c ≤ c' ∧
      ((∀ H₀, (c'.F₀ : Set ℕ) ⊆ H₀ → H₀ ⊆ (c'.F₀ : Set ℕ) ∪ c'.L →
          C.indicator 1 k ∉ Code.eval (H₀.join A).oracle e₀ k) ∨
       (∀ H₁, (c'.F₁ : Set ℕ) ⊆ H₁ → H₁ ⊆ (c'.F₁ : Set ℕ) ∪ c'.L →
          C.indicator 1 k ∉ Code.eval (H₁.join A).oracle e₁ k)) := by
  classical
  obtain ⟨n, hn⟩ := (Descriptive.Tree.finite_iff_exists_forall_length_notMem _).1 hfin
  let M := max c.m n
  let σ := (List.range M).map fun x => decide (x ∈ B₁)
  have hσlen : σ.length = M := by simp [σ]
  have hnotmem : σ ∉ avoidColorTree A c.L c.F₀ c.F₁ e₀ e₁ k (1 - C.indicator 1 k) := fun h =>
    hn (σ.take n) (by simp [σ, M]) (Descriptive.Tree.mem_of_prefix (σ.take_prefix n) h)
  rw [mem_avoidColorTree, not_and_or, not_not, not_not] at hnotmem
  rcases hnotmem with ⟨d, hd, hvalid, hag⟩ | ⟨d, hd, hvalid, hag⟩
  · have hD : ∀ x ∈ Finset.equivBitIndices d, x < M ∧ x ∈ c.L ∧ x ∈ B₀ := fun x hx => by
      have hlt : x < M := hσlen ▸ mem_equivBitIndices_lt_of_lt_two_pow hd hx
      obtain ⟨hxL, hbit⟩ := hvalid x (hσlen.symm ▸ hlt) hx
      have hnotB1 : x ∉ B₁ := by simpa [σ, List.getD_eq_getElem?_getD, hlt] using hbit
      exact ⟨hlt, hxL, (Set.eq_univ_iff_forall.1 hcov x).resolve_right hnotB1⟩
    rw [hσlen] at hag
    obtain ⟨c', hle, hav⟩ := exists_rt1Cond_extend_F₀ c (le_max_left c.m n) hD hag
    exact ⟨c', hle, Or.inl hav⟩
  · have hD : ∀ x ∈ Finset.equivBitIndices d, x < M ∧ x ∈ c.L ∧ x ∈ B₁ := fun x hx => by
      have hlt : x < M := hσlen ▸ mem_equivBitIndices_lt_of_lt_two_pow hd hx
      obtain ⟨hxL, hbit⟩ := hvalid x (hσlen.symm ▸ hlt) hx
      exact ⟨hlt, hxL, by simpa [σ, List.getD_eq_getElem?_getD, hlt] using hbit⟩
    rw [hσlen] at hag
    obtain ⟨c', hle, hav⟩ := exists_rt1Cond_extend_F₀ c.swap (le_max_left c.m n) hD hag
    exact ⟨c'.swap, RT1Cond.swap_le_swap hle, Or.inr hav⟩

private theorem exists_rt1Cond_of_infinite_tree {A C B₀ B₁ : Set ℕ}
    (c : RT1Cond A C B₀ B₁) (e₀ e₁ : Code) (k : ℕ)
    (hk : (avoidColorTree A c.L c.F₀ c.F₁ e₀ e₁ k (C.indicator 1 k) : Set (List Bool)).Infinite) :
    ∃ c' : RT1Cond A C B₀ B₁, c ≤ c' ∧
      ((∀ H₀, (c'.F₀ : Set ℕ) ⊆ H₀ → H₀ ⊆ (c'.F₀ : Set ℕ) ∪ c'.L →
          C.indicator 1 k ∉ Code.eval (H₀.join A).oracle e₀ k) ∨
       (∀ H₁, (c'.F₁ : Set ℕ) ⊆ H₁ → H₁ ⊆ (c'.F₁ : Set ℕ) ∪ c'.L →
          C.indicator 1 k ∉ Code.eval (H₁.join A).oracle e₁ k)) := by
  obtain ⟨f, hf, havP⟩ := exists_path_not_turingReducible_join c.hCP
    (avoidColorTree A c.L c.F₀ c.F₁ e₀ e₁ k (C.indicator 1 k)) hk
    (turingReducible_encode_avoidColorTree c.hAP c.hLP c.F₀ c.F₁ e₀ e₁ k (C.indicator 1 k))
  let P' := ({x : ℕ | f x = true} : Set ℕ).join c.P
  let F : Set ℕ := {x : ℕ | f x = true}
  have hS₀P : TuringReducible (c.L ∩ Fᶜ).oracle P'.oracle :=
    (c.hLP.trans Set.turingReducible_join_right).inter_oracle
      (Set.oracle_compl_turingReducible_iff.2 Set.turingReducible_join_left)
  have hS₁P : TuringReducible (c.L ∩ F).oracle P'.oracle :=
    (c.hLP.trans Set.turingReducible_join_right).inter_oracle Set.turingReducible_join_left
  obtain ⟨b, -, hbinf⟩ :=
    c.hL_inf.exists_infinite_fiber_of_mapsTo (f := f) (Set.mapsTo_univ _ _) Set.finite_univ
  cases b with
  | false =>
    have hS₀_eq : c.L ∩ Fᶜ = {x ∈ c.L | f x = false} := by ext x; simp [F]
    refine ⟨⟨c.F₀, c.F₁, c.m, c.L ∩ Fᶜ, P', c.hF₀_sub, c.hF₁_sub, c.hF₀_lt, c.hF₁_lt,
      hS₀_eq ▸ hbinf, fun _ h => c.hL_ge _ h.1, c.hAP.trans Set.turingReducible_join_right,
      havP, hS₀P⟩,
      ⟨Finset.Subset.rfl, Finset.Subset.rfl, le_rfl, Set.inter_subset_left,
        Set.turingReducible_join_right, fun _ h hn => absurd h hn, fun _ h hn => absurd h hn⟩,
      Or.inl fun H₀ h1 h2 => not_mem_eval_of_no_sideWitnesses (b := false) (f := f)
        (fun m => (mem_avoidColorTree.1 (Descriptive.Tree.mem_body.1 hf m)).1)
        c.hF₀_lt c.hL_ge h1 (hS₀_eq ▸ h2)⟩
  | true =>
    refine ⟨⟨c.F₀, c.F₁, c.m, c.L ∩ F, P', c.hF₀_sub, c.hF₁_sub, c.hF₀_lt, c.hF₁_lt,
      hbinf, fun _ h => c.hL_ge _ h.1, c.hAP.trans Set.turingReducible_join_right,
      havP, hS₁P⟩,
      ⟨Finset.Subset.rfl, Finset.Subset.rfl, le_rfl, Set.inter_subset_left,
        Set.turingReducible_join_right, fun _ h hn => absurd h hn, fun _ h hn => absurd h hn⟩,
      Or.inr fun H₁ h1 h2 => not_mem_eval_of_no_sideWitnesses (b := true) (f := f)
        (fun m => (mem_avoidColorTree.1 (Descriptive.Tree.mem_body.1 hf m)).2)
        c.hF₁_lt c.hL_ge h1 h2⟩

private theorem exists_rt1Cond_avoiding_pair {A C B₀ B₁ : Set ℕ} (hcov : B₀ ∪ B₁ = Set.univ)
    (c : RT1Cond A C B₀ B₁) (e₀ e₁ : Code) :
    ∃ c' : RT1Cond A C B₀ B₁, c ≤ c' ∧ ∃ k : ℕ,
      ((∀ H₀, (c'.F₀ : Set ℕ) ⊆ H₀ → H₀ ⊆ (c'.F₀ : Set ℕ) ∪ c'.L →
          C.indicator 1 k ∉ Code.eval (H₀.join A).oracle e₀ k) ∨
       (∀ H₁, (c'.F₁ : Set ℕ) ⊆ H₁ → H₁ ⊆ (c'.F₁ : Set ℕ) ∪ c'.L →
          C.indicator 1 k ∉ Code.eval (H₁.join A).oracle e₁ k)) := by
  by_cases h1 : ∃ k : ℕ,
      (avoidColorTree A c.L c.F₀ c.F₁ e₀ e₁ k (1 - C.indicator 1 k) : Set (List Bool)).Finite
  · obtain ⟨k, hk⟩ := h1
    obtain ⟨c', hle, hav⟩ := exists_rt1Cond_of_finite_tree hcov c e₀ e₁ k hk
    exact ⟨c', hle, k, hav⟩
  · push Not at h1
    have h2 : ∃ k : ℕ,
        (avoidColorTree A c.L c.F₀ c.F₁ e₀ e₁ k (C.indicator 1 k) : Set (List Bool)).Infinite := by
      by_contra hall
      push Not at hall
      exact c.hCP (turingReducible_of_isSigma_one_indicator
        (R := fun k v => (avoidColorTree A c.L c.F₀ c.F₁ e₀ e₁ k v : Set (List Bool)).Finite)
        (isSigma_one_finite_avoidColorTree c.hAP c.hLP c.F₀ c.F₁ e₀ e₁ 1)
        (isSigma_one_finite_avoidColorTree c.hAP c.hLP c.F₀ c.F₁ e₀ e₁ 0) hall h1)
    obtain ⟨k, hk⟩ := h2
    obtain ⟨c', hle, hav⟩ := exists_rt1Cond_of_infinite_tree c e₀ e₁ k hk
    exact ⟨c', hle, k, hav⟩

private theorem exists_rt1Cond_grow_F₀ {A C B₀ B₁ : Set ℕ} (hcov : B₀ ∪ B₁ = Set.univ)
    (hnone : ∀ H : Set ℕ, H.Infinite → (H ⊆ B₀ ∨ H ⊆ B₁) →
      TuringReducible C.oracle (H.join A).oracle)
    (c : RT1Cond A C B₀ B₁) (n : ℕ) :
    ∃ c' : RT1Cond A C B₀ B₁, (∃ x ∈ c'.F₀, n ≤ x) ∧ c ≤ c' := by
  have hinf0 := infinite_inter_left_of_no_cone_avoiding hcov hnone c
  obtain ⟨x, ⟨hxL, hxB0⟩, hxn⟩ := (hinf0.sdiff (Set.finite_Iio n)).nonempty
  refine ⟨⟨insert x c.F₀, c.F₁, max c.m (x + 1), c.L ∩ Set.Ici (max c.m (x + 1)), c.P,
    fun y hy => (Finset.mem_insert.1 hy).elim (fun h => h ▸ hxB0) (fun h => c.hF₀_sub h),
    c.hF₁_sub,
    fun y hy => (Finset.mem_insert.1 hy).elim
      (fun h => by subst h; exact (Nat.lt_succ_self _).trans_le (le_max_right _ _))
      (fun h => (c.hF₀_lt y h).trans_le (le_max_left _ _)),
    fun y hy => (c.hF₁_lt y hy).trans_le (le_max_left _ _),
    infinite_inter_Ici c.hL_inf _, fun _ h => h.2, c.hAP, c.hCP,
    turingReducible_inter_Ici c.hLP _⟩,
    ⟨x, Finset.mem_insert_self _ _, Nat.le_of_not_lt hxn⟩,
    ⟨Finset.subset_insert _ _, Finset.Subset.rfl, le_max_left _ _, Set.inter_subset_left,
     TuringReducible.refl _,
     fun y hy hny => ((Finset.mem_insert.1 hy).resolve_right hny) ▸ hxL,
     fun _ h hn => absurd h hn⟩⟩

private theorem RT1Cond.consistent_F₀_iUnion {A C B₀ B₁ : Set ℕ} {seq : ℕ → RT1Cond A C B₀ B₁}
    (hmono : Monotone seq) (s : ℕ) :
    let H₀ : Set ℕ := ⋃ t, ((seq t).F₀ : Set ℕ)
    ((seq s).F₀ : Set ℕ) ⊆ H₀ ∧ H₀ ⊆ ((seq s).F₀ : Set ℕ) ∪ (seq s).L :=
  subset_iUnion_and_iUnion_subset_union
    (F := fun t => ((seq t).F₀ : Set ℕ)) (R := fun s => (seq s).L)
    (fun _ _ h => Finset.coe_subset.2 (hmono h).1)
    (fun _ _ hst x ht hs => (hmono hst).2.2.2.2.2.1 x ht hs) s

private noncomputable def rt1Cofinals {A C B₀ B₁ : Set ℕ} (hcov : B₀ ∪ B₁ = Set.univ)
    (hnone : ∀ H : Set ℕ, H.Infinite → (H ⊆ B₀ ∨ H ⊆ B₁) →
      TuringReducible C.oracle (H.join A).oracle) :
    (ℕ ⊕ ℕ) ⊕ (Code × Code) → Order.Cofinal (RT1Cond A C B₀ B₁)
  | Sum.inl (Sum.inl n) =>
    { carrier := {c | ∃ x ∈ c.F₀, n ≤ x}
      isCofinal := fun c => exists_rt1Cond_grow_F₀ hcov hnone c n }
  | Sum.inl (Sum.inr n) =>
    { carrier := {c | ∃ x ∈ c.F₁, n ≤ x}
      isCofinal := fun c =>
        let ⟨c', hw, hle⟩ := exists_rt1Cond_grow_F₀ (B₀ := B₁) (B₁ := B₀)
          (Set.union_comm B₀ B₁ ▸ hcov) (fun H hH hor => hnone H hH hor.symm) c.swap n
        ⟨c'.swap, hw, RT1Cond.swap_le_swap hle⟩ }
  | Sum.inr (e₀, e₁) =>
    { carrier := {c | ∃ k : ℕ,
        ((∀ H₀, (c.F₀ : Set ℕ) ⊆ H₀ → H₀ ⊆ (c.F₀ : Set ℕ) ∪ c.L →
            C.indicator 1 k ∉ Code.eval (H₀.join A).oracle e₀ k) ∨
         (∀ H₁, (c.F₁ : Set ℕ) ⊆ H₁ → H₁ ⊆ (c.F₁ : Set ℕ) ∪ c.L →
            C.indicator 1 k ∉ Code.eval (H₁.join A).oracle e₁ k))}
      isCofinal := fun c =>
        let ⟨c', hle, hw⟩ := exists_rt1Cond_avoiding_pair hcov c e₀ e₁
        ⟨c', hw, hle⟩ }

private theorem exists_infinite_subset_or_not_turingReducible_join {A C B₀ B₁ : Set ℕ}
    (hCA : ¬ TuringReducible C.oracle A.oracle) (hcov : B₀ ∪ B₁ = Set.univ) :
    ∃ H : Set ℕ, H.Infinite ∧ (H ⊆ B₀ ∨ H ⊆ B₁) ∧
      ¬ TuringReducible C.oracle (H.join A).oracle := by
  by_contra hnone
  push Not at hnone
  let c₀ : RT1Cond A C B₀ B₁ :=
    ⟨∅, ∅, 0, Set.univ, A, by simp, by simp, by simp, by simp, Set.infinite_univ,
     fun _ _ => Nat.zero_le _, TuringReducible.refl _, hCA,
     (isTuringIdeal_setOf_turingReducible A.oracle).univ_mem⟩
  let _ : Encodable ((ℕ ⊕ ℕ) ⊕ (Code × Code)) := Encodable.ofCountable _
  let 𝒟 := rt1Cofinals hcov hnone
  let seq : ℕ → RT1Cond A C B₀ B₁ := Order.sequenceOfCofinals c₀ 𝒟
  have hmono : Monotone seq := Order.sequenceOfCofinals.monotone c₀ 𝒟
  let H₀ : Set ℕ := ⋃ s, ((seq s).F₀ : Set ℕ)
  let H₁ : Set ℕ := ⋃ s, ((seq s).F₁ : Set ℕ)
  have hH₀_inf : H₀.Infinite := Set.infinite_of_forall_exists_gt fun n =>
    let ⟨x, hxF, hnx⟩ := Order.sequenceOfCofinals.encode_mem c₀ 𝒟 (Sum.inl (Sum.inl (n + 1)))
    ⟨x, Set.mem_iUnion.2 ⟨_, hxF⟩, Nat.lt_of_succ_le hnx⟩
  have hH₁_inf : H₁.Infinite := Set.infinite_of_forall_exists_gt fun n =>
    let ⟨x, hxF, hnx⟩ := Order.sequenceOfCofinals.encode_mem c₀ 𝒟 (Sum.inl (Sum.inr (n + 1)))
    ⟨x, Set.mem_iUnion.2 ⟨_, hxF⟩, Nat.lt_of_succ_le hnx⟩
  obtain ⟨e₀, he₀⟩ := Code.turingReducible_iff_exists_code.1
    (hnone H₀ hH₀_inf (Or.inl (Set.iUnion_subset fun s => (seq s).hF₀_sub)))
  obtain ⟨e₁, he₁⟩ := Code.turingReducible_iff_exists_code.1
    (hnone H₁ hH₁_inf (Or.inr (Set.iUnion_subset fun s => (seq s).hF₁_sub)))
  let s := Encodable.encode (Sum.inr (e₀, e₁) : (ℕ ⊕ ℕ) ⊕ (Code × Code)) + 1
  have hcons₀ := RT1Cond.consistent_F₀_iUnion hmono s
  have hcons₁ := RT1Cond.consistent_F₀_iUnion (seq := fun t => (seq t).swap)
    (fun _ _ h => RT1Cond.swap_le_swap (hmono h)) s
  obtain ⟨k, hk⟩ := Order.sequenceOfCofinals.encode_mem c₀ 𝒟 (Sum.inr (e₀, e₁))
  rcases hk with h0 | h1
  · exact h0 H₀ hcons₀.1 hcons₀.2 (by rw [he₀, Set.oracle_apply]; exact Part.mem_some _)
  · exact h1 H₁ hcons₁.1 hcons₁.2 (by rw [he₁, Set.oracle_apply]; exact Part.mem_some _)

/-! ### Main strong cone-avoidance theorems -/

private theorem exists_infinite_monochromatic_fin_not_turingReducible_join :
    ∀ {k : ℕ} {A C : Set ℕ}, ¬ TuringReducible C.oracle A.oracle → ∀ c : ℕ → Fin k,
      ∃ a : Fin k, ∃ H : Set ℕ, H.Infinite ∧ (∀ x ∈ H, c x = a) ∧
        ¬ TuringReducible C.oracle (H.join A).oracle
  | 0, _, _, _, c => Fin.elim0 (c 0)
  | 1, A, C, hCA, c =>
    ⟨0, Set.univ, Set.infinite_univ, fun x _ => Fin.eq_zero (c x), fun h =>
      hCA (h.trans (Set.join_turingReducible
        (isTuringIdeal_setOf_turingReducible A.oracle).univ_mem (TuringReducible.refl _)))⟩
  | k + 2, A, C, hCA, c => by
    let B₀ := {x : ℕ | c x = 0}
    let B₁ := {x : ℕ | c x ≠ 0}
    have hcov : B₀ ∪ B₁ = Set.univ := Set.eq_univ_iff_forall.2 fun x => by
      by_cases h : c x = 0 <;> simp [B₀, B₁, h]
    obtain ⟨H, hHinf, hHsub, hHavoid⟩ :=
      exists_infinite_subset_or_not_turingReducible_join hCA hcov
    rcases hHsub with h0 | h1
    · exact ⟨0, H, hHinf, fun x hx => h0 hx, hHavoid⟩
    · let c' : ℕ → Fin (k + 1) := fun n =>
        (c (Nat.nth (· ∈ H) n)).pred (h1 (Nat.nth_mem_of_infinite hHinf n))
      obtain ⟨a, K, hKinf, hKhom, hKavoid⟩ :=
        exists_infinite_monochromatic_fin_not_turingReducible_join hHavoid c'
      refine ⟨a.succ, Nat.nth (· ∈ H) '' K,
        hKinf.image (Nat.nth_strictMono hHinf).injective.injOn, ?_, ?_⟩
      · rintro _ ⟨n, hn, rfl⟩
        have := congrArg Fin.succ (hKhom n hn)
        simpa [c', Fin.succ_pred] using this
      · intro hred
        have himg := turingReducible_image_nth_join (H := K) hHinf
          (Set.turingReducible_join_left (A := H) (B := A))
        have hjoin : TuringReducible ((Nat.nth (· ∈ H) '' K).join A).oracle
            (K.join (H.join A)).oracle :=
          Set.join_turingReducible himg
            (Set.turingReducible_join_right.trans Set.turingReducible_join_right)
        exact hKavoid (hred.trans hjoin)

/-- **Strong cone avoidance for `RT¹`** (Dzhafarov–Jockusch, Theorem 2.1; Dzhafarov–Mummert,
Lemma 8.5.7): for any sets `A, C` with `¬ (C ≤_T A)` and any (not necessarily computable) finite
coloring `c : ℕ → α`, there exist a color `a` and an infinite `c`-homogeneous set `H` such that
`¬ (C ≤_T H ⊕ A)`. -/
theorem Set.exists_infinite_monochromatic_not_turingReducible_join {α : Type*} [Finite α]
    {A C : Set ℕ} (hCA : ¬ TuringReducible C.oracle A.oracle) (c : ℕ → α) :
    ∃ a : α, ∃ H : Set ℕ, H.Infinite ∧ (∀ x ∈ H, c x = a) ∧
      ¬ TuringReducible C.oracle (H.join A).oracle := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨a, H, hHinf, hHhom, hHavoid⟩ :=
    exists_infinite_monochromatic_fin_not_turingReducible_join hCA (fun x => e (c x))
  exact ⟨e.symm a, H, hHinf, fun x hx => by simpa using congrArg e.symm (hHhom x hx), hHavoid⟩

/-- **Strong cone avoidance for `RT¹` inside an infinite `A`-computable set:** if `S` is infinite
and `A`-computable, `¬ (C ≤_T A)`, and `c : ℕ → α` is any finite coloring, then `S` contains an
infinite `c`-homogeneous subset `H` such that `¬ (C ≤_T H ⊕ A)`. -/
theorem Set.Infinite.exists_infinite_subset_monochromatic_not_turingReducible_join
    {α : Type*} [Finite α] {S A C : Set ℕ} (hS : S.Infinite)
    (hSA : TuringReducible S.oracle A.oracle) (hCA : ¬ TuringReducible C.oracle A.oracle)
    (c : ℕ → α) :
    ∃ a : α, ∃ H ⊆ S, H.Infinite ∧ (∀ x ∈ H, c x = a) ∧
      ¬ TuringReducible C.oracle (H.join A).oracle := by
  obtain ⟨a, K, hKinf, hKhom, hKavoid⟩ :=
    Set.exists_infinite_monochromatic_not_turingReducible_join hCA (fun n => c (Nat.nth (· ∈ S) n))
  refine ⟨a, Nat.nth (· ∈ S) '' K, ?_, hKinf.image (Nat.nth_strictMono hS).injective.injOn, ?_, ?_⟩
  · rintro _ ⟨n, -, rfl⟩
    exact Nat.nth_mem_of_infinite hS n
  · rintro _ ⟨n, hn, rfl⟩
    exact hKhom n hn
  · intro hred
    have himg := turingReducible_image_nth_join hS hSA (H := K)
    exact hKavoid (hred.trans (Set.join_turingReducible himg Set.turingReducible_join_right))
