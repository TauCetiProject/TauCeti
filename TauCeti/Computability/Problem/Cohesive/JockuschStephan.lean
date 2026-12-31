/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Approximation.Jump
public import TauCeti.Computability.SingleOracle.Agreement
public import TauCeti.SecondOrderArithmetic.OmegaModels.PA
import Mathlib.Data.List.GetD
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Cofinite
import TauCeti.Computability.Enumeration.Relative.Range
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.SingleOracle.BitString

/-!
# The Jockusch–Stephan characterization of cohesiveness

The Jockusch–Stephan theorem classifies the Turing degrees that compute solutions to every
`A`-computable instance of the cohesiveness problem `COH`: for sets `A` and `X` with `A ≤ᵀ X`,
the jump `X'` has PA degree over `A'` (`IsPAOver X.jump A.jump`) if and only if `X` computes a
cohesive set for every `A`-computable sequence of sets of naturals.

For the forward direction, given an `A`-computable sequence `R i = {x | ⟨i, x⟩ ∈ R}`, deciding
whether a finite binary guess `σ` leaves infinitely many elements in the corresponding Boolean
combination of slices is a `Π⁰₁(A')` property. Since `X'` is PA over `A'`, it computes an infinite
consistent sequence `f : ℕ → Bool`. By the relativized Limit Lemma, `f` has an `X`-computable
approximation `g`, and searching for strictly larger numbers agreeing with `g` on growing prefixes
produces an `X`-computable cohesive set.

For the reverse direction, the **universal `COH` instance** `universalCohInst A` records in column
`e` those stages `x` at which the bounded simulation of program `e` on its own code `e` against
the `A`-computable jump approximation `A.jumpApproximation x` halts with output `0`. If `G` is
cohesive for `universalCohInst A`, `G` is `Σ⁰₁(X)`, and `A ≤ᵀ X`, then an injective
`X`-computable enumeration of `G` produces an `X`-computable Boolean approximation whose pointwise
limit is `X'`-computable and `2`-valued diagonally non-computable over `A'`.

## Main definitions

* `TauCeti.ReverseMathematics.universalCohInst`: the `A`-computable universal instance of `COH`.

## Main results

* `TauCeti.ReverseMathematics.exists_mem_solutions_coh_of_isPAOver_jump`: if `X'` is PA over `A'`,
  then `X` computes a cohesive set for every `COH` instance reducible to both `A` and `X`.
* `TauCeti.ReverseMathematics.mem_universalCohInst_iff`,
  `TauCeti.ReverseMathematics.turingReducible_universalCohInst`: membership characterization and
  `universalCohInst A ≤ᵀ A`.
* `TauCeti.ReverseMathematics.isPAOver_jump_of_mem_solutions_universalCohInst`,
  `TauCeti.ReverseMathematics.isPAOver_jump_join_of_mem_solutions_universalCohInst`: any solution
  `G` to `universalCohInst A` forces `(G ⊕ A)'` (and `X'` whenever `G` is `Σ⁰₁(X)` and `A ≤ᵀ X`)
  to be PA over `A'`.
* `TauCeti.ReverseMathematics.isPAOver_jump_iff_forall_exists_mem_solutions_coh`,
  `TauCeti.ReverseMathematics.isPAOver_jump_join_iff_forall_exists_mem_solutions_coh`: the
  relativized Jockusch–Stephan characterization of `COH`.
* `TauCeti.ReverseMathematics.exists_mem_solutions_coh_of_mem_solutions_universalCohInst`,
  `TauCeti.ReverseMathematics.exists_mem_solutions_coh_join_of_mem_solutions_universalCohInst`,
  `TauCeti.ReverseMathematics.exists_universal_coh_instance`: universal property and existence of
  universal `COH` instances relative to every set `A`.
* `TauCeti.ReverseMathematics.Problem.coh_not_admitsLowSolutions`,
  `TauCeti.ReverseMathematics.Problem.coh_not_admitsComputableSolutions`: `COH` admits neither low
  nor computable solutions.
* `TauCeti.ReverseMathematics.Problem.coh_admitsPreservation_not_isPAOver`: `COH` preserves
  avoidance of PA degrees over `∅`.
* `TauCeti.ReverseMathematics.modelsProblem_coh_iff`: characterization of Turing ideals modelling
  `COH`.

## References

* C. G. Jockusch and F. Stephan, *A cohesive set which is not high*, Math. Log. Q. 39 (1993),
  515–530.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Theorem 8.4.13, Corollary 8.4.14, and
  Proposition 8.6.3.
-/

public section

open Filter TauCeti.Approximation TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single
open TauCeti.SecondOrderArithmetic
open scoped Computability

namespace TauCeti.ReverseMathematics

/-! ### Forward direction: `X' ≫ A'` computes solutions to `A`-computable `COH` instances -/

/-- The slice determined by `σ` is unbounded (hence infinite). -/
private def InfSlice (R : Set ℕ) (σ : List Bool) : Prop :=
  ∀ m : ℕ, ∃ x, m ≤ x ∧ ({i | Nat.pair i x ∈ R} : Set ℕ).ExtendsBits σ

private theorem infSlice_nil (R : Set ℕ) : InfSlice R [] :=
  fun m => ⟨m, le_rfl, Set.extendsBits_nil _⟩

private theorem infSlice_append_or (R : Set ℕ) {σ : List Bool} (hσ : InfSlice R σ) :
    InfSlice R (σ ++ [false]) ∨ InfSlice R (σ ++ [true]) := by
  classical
  simp only [InfSlice, ← frequently_atTop, ← frequently_or_distrib] at hσ ⊢
  refine hσ.mono fun x hslice => ?_
  by_cases hmem : Nat.pair σ.length x ∈ R
  · exact Or.inr (Set.extendsBits_concat.2 ⟨hslice, by simp [hmem]⟩)
  · exact Or.inl (Set.extendsBits_concat.2 ⟨hslice, by simp [hmem]⟩)

private theorem isSigma_zero_pair_mem_iff {α : Type*} [Primcodable α] {X R : Set ℕ}
    {g : α → ℕ → Bool} (hRX : R.oracle ≤ᵀ X.oracle) (hg : ComputableIn₂ {X.oracle} g) :
    IsSigma X 0 fun q : (α × ℕ) × ℕ => Nat.pair q.2 q.1.2 ∈ R ↔ g q.1.1 q.2 = true :=
  ((isSigma_zero_mem_iff_turingReducible.2 hRX).preimage
    (Primrec₂.natPair.computableIn.comp
      (ComputableIn.snd.pair (ComputableIn.snd.comp ComputableIn.fst)))).iff
    (isSigma_zero_iff.2 ⟨_,
      hg.comp ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd),
      fun _ => Iff.rfl⟩)

private theorem isPi_one_jump_infSlice {A R : Set ℕ} (hRA : R.oracle ≤ᵀ A.oracle) :
    IsPi A.jump 1 (InfSlice R) := by
  have hmem : IsSigma A 0 fun q : (List Bool × ℕ) × ℕ =>
      Nat.pair q.2 q.1.2 ∈ R ↔ q.1.1.getD q.2 false = true :=
    isSigma_zero_pair_mem_iff (g := fun (σ : List Bool) i => σ.getD i false) hRA
      (Primrec.list_getD false).computableIn₂
  have hslice : IsSigma A 0 fun p : List Bool × ℕ =>
      ({i | Nat.pair i p.2 ∈ R} : Set ℕ).ExtendsBits p.1 :=
    (hmem.forall_lt (Primrec.list_length.computableIn.comp ComputableIn.fst)).of_eq fun p => by
      rw [Set.extendsBits_iff_getElem]
      exact forall₂_congr fun i hi => by rw [List.getD_eq_getElem _ false hi]; rfl
  have hge : IsSigma A 0 fun p : (List Bool × ℕ) × ℕ => p.1.2 ≤ p.2 :=
    isSigma_zero_iff.2 ⟨fun p => decide (p.1.2 ≤ p.2),
      Primrec.nat_le.decide.computableIn.comp
        ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd),
      fun _ => decide_eq_true_iff⟩
  have hinner : IsSigma A 1 fun p : List Bool × ℕ =>
      ∃ x, p.2 ≤ x ∧ ({i | Nat.pair i x ∈ R} : Set ℕ).ExtendsBits p.1 :=
    isSigma_succ_iff.2 ⟨_, isPi_zero_iff.2 (hge.and (hslice.preimage
      ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd))), fun _ => Iff.rfl⟩
  have hpi2 : IsPi A 2 (InfSlice R) :=
    isPi_succ_iff.2 ⟨_, hinner, fun _ => Iff.rfl⟩
  exact isPi_two_iff_isPi_one_jump.1 hpi2

private theorem exists_computableIn_jump_infSlice_path {A X R : Set ℕ}
    (hPA : IsPAOver X.jump A.jump) (hRA : R.oracle ≤ᵀ A.oracle) :
    ∃ f : ℕ → Bool, ComputableIn {X.jump.oracle} f ∧
      ∀ n, InfSlice R (Descriptive.Tree.initialSegment f n) :=
  exists_computableIn_initialSegment_of_isPi_one_selector
    (fun h₀ h₁ => hPA.exists_selector_of_isPi_one h₀ h₁)
    (isPi_one_jump_infSlice hRA) (infSlice_nil R) (fun _ => infSlice_append_or R)

/-- Search predicate for the next element of a cohesive set: `u = ⟨t, x⟩` has `t ≥ s`, `x > prev`,
and `x` agrees with the stage-`t` approximation `g t` on every column `i < s`. -/
private def CohStepProp (R : Set ℕ) (g : ℕ → ℕ → Bool) (p : ℕ × ℕ) (u : ℕ) : Prop :=
  p.1 ≤ u.unpair.1 ∧ p.2 < u.unpair.2 ∧
    ∀ i < p.1, (Nat.pair i u.unpair.2 ∈ R ↔ g u.unpair.1 i = true)

private theorem exists_cohStepProp {R : Set ℕ} {f : ℕ → Bool} {g : ℕ → ℕ → Bool}
    (hinf : ∀ n, InfSlice R (Descriptive.Tree.initialSegment f n))
    (hconv : Converges g f) (p : ℕ × ℕ) : ∃ u, CohStepProp R g p u := by
  obtain ⟨t, htge, hgt⟩ :=
    ((hconv.eventually_forall_mem (Finset.range p.1)).and (eventually_ge_atTop p.1)).exists
  obtain ⟨x, hxp, hslice⟩ := hinf p.1 (p.2 + 1)
  refine ⟨Nat.pair t x, ?_, ?_, ?_⟩
  · simpa using hgt
  · simpa using hxp
  · intro i hi
    have hs := hslice.mem_iff_getElem (by simpa using hi)
    simpa [Descriptive.Tree.initialSegment_def, htge i (Finset.mem_range.2 hi)] using hs

private theorem isSigma_zero_cohStepProp {X R : Set ℕ} {g : ℕ → ℕ → Bool}
    (hRX : R.oracle ≤ᵀ X.oracle) (hg : ComputableIn₂ {X.oracle} g) :
    IsSigma X 0 fun q : (ℕ × ℕ) × ℕ => CohStepProp R g q.1 q.2 := by
  have hmat0 : IsSigma X 0 fun a : (ℕ × ℕ) × ℕ =>
      Nat.pair a.2 a.1.2 ∈ R ↔ g a.1.1 a.2 = true :=
    isSigma_zero_pair_mem_iff hRX hg
  have hmat : IsSigma X 0 fun r : ((ℕ × ℕ) × ℕ) × ℕ =>
      Nat.pair r.2 r.1.2.unpair.2 ∈ R ↔ g r.1.2.unpair.1 r.2 = true :=
    hmat0.preimage
      (((Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd).computableIn)
  have hle : IsSigma X 0 fun q : (ℕ × ℕ) × ℕ => q.1.1 ≤ q.2.unpair.1 :=
    isSigma_zero_iff.2 ⟨_,
      (Primrec.nat_le.decide.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).computableIn,
      fun _ => decide_eq_true_iff⟩
  have hlt : IsSigma X 0 fun q : (ℕ × ℕ) × ℕ => q.1.2 < q.2.unpair.2 :=
    isSigma_zero_iff.2 ⟨_,
      (Primrec.nat_lt.decide.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).computableIn,
      fun _ => decide_eq_true_iff⟩
  exact (hle.and (hlt.and (hmat.forall_lt
    (ComputableIn.fst.comp ComputableIn.fst)))).of_eq fun _ => Iff.rfl

private theorem isCohesive_range_of_cohStep {R : Set ℕ} {f : ℕ → Bool} {g : ℕ → ℕ → Bool}
    {seq : ℕ → ℕ} (hmono : StrictMono seq) (hconv : Converges g f)
    (hstep : ∀ s, ∃ t ≥ s, ∀ i < s, Nat.pair i (seq (s + 1)) ∈ R ↔ g t i = true) :
    Set.range seq ∈ Problem.coh.solutions R := by
  refine Problem.mem_solutions_coh.2
    (Set.isCohesive_iff.2 ⟨Set.infinite_range_of_injective hmono.injective, fun i => ?_⟩)
  have hagree : ∀ᶠ k in atTop, Nat.pair i (seq k) ∈ R ↔ f i = true := by
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [eventually_gt_atTop i,
      eventually_forall_ge_atTop.2 (converges_iff_eventually.1 hconv i)] with s hs hts
    obtain ⟨t, htge, ht⟩ := hstep s
    rw [ht i hs, hts t htge]
  cases hfi : f i with
  | false =>
    refine Or.inl (Set.finite_of_finite_preimage ?_ Set.inter_subset_left)
    have hnot : ∀ᶠ k in cofinite, seq k ∉ Set.range seq ∩ {x | Nat.pair i x ∈ R} := by
      rw [Nat.cofinite_eq_atTop]
      exact hagree.mono fun k hk hmem => Bool.false_ne_true (hfi.symm.trans (hk.1 hmem.2))
    exact (Filter.eventually_cofinite.1 hnot).subset fun _ h => not_not.2 h
  | true =>
    refine Or.inr (Set.finite_of_finite_preimage ?_ Set.sdiff_subset)
    have hnot : ∀ᶠ k in cofinite, seq k ∉ Set.range seq \ {x | Nat.pair i x ∈ R} := by
      rw [Nat.cofinite_eq_atTop]
      exact hagree.mono fun k hk hmem => hmem.2 (hk.2 hfi)
    exact (Filter.eventually_cofinite.1 hnot).subset fun _ h => not_not.2 h

/-- **Forward direction of Jockusch–Stephan**: if `X'` has PA degree over `A'`, then `X` computes
a cohesive set for every `COH` instance reducible to both `A` and `X`. -/
theorem exists_mem_solutions_coh_of_isPAOver_jump {A X R : Set ℕ}
    (hPA : IsPAOver X.jump A.jump) (hRA : R.oracle ≤ᵀ A.oracle) (hRX : R.oracle ≤ᵀ X.oracle) :
    ∃ G ∈ Problem.coh.solutions R, G.oracle ≤ᵀ X.oracle := by
  classical
  obtain ⟨f, hf, hinf⟩ := exists_computableIn_jump_infSlice_path hPA hRA
  obtain ⟨g, hg, hconv⟩ := exists_computableIn_converges_of_computableIn_jump hf
  obtain ⟨dec, hdecC, hdec⟩ := isSigma_zero_iff.1 (isSigma_zero_cohStepProp hRX hg)
  have hex : ∀ p, ∃ u, CohStepProp R g p u := exists_cohStepProp hinf hconv
  have hfind : ComputableIn {X.oracle} fun p => Nat.find (hex p) :=
    ComputableIn.find (P := CohStepProp R g)
      (hdecC.of_eq fun q =>
        congrArg Part.some (Bool.eq_iff_iff.2 ((hdec q).trans decide_eq_true_iff.symm)))
      hex
  let step : ℕ × ℕ → ℕ := fun p => (Nat.find (hex p)).unpair.2
  have hstepC : ComputableIn {X.oracle} step :=
    (Primrec.snd.comp Primrec.unpair).computableIn.comp hfind
  let seq : ℕ → ℕ := Nat.rec 0 fun s prev => step (s, prev)
  have hseqC : ComputableIn {X.oracle} seq :=
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const 0)
      (hstepC.comp ComputableIn.snd)
  have hspec (p : ℕ × ℕ) : CohStepProp R g p (Nat.find (hex p)) := Nat.find_spec (hex p)
  have hmono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun s => (hspec (s, seq s)).2.1
  have hcoh : Set.range seq ∈ Problem.coh.solutions R :=
    isCohesive_range_of_cohStep hmono hconv fun s =>
      let hs := hspec (s, seq s)
      ⟨(Nat.find (hex (s, seq s))).unpair.1, hs.1, hs.2.2⟩
  exact ⟨Set.range seq, hcoh, hmono.turingReducible_range_of_computableIn hseqC⟩

/-! ### Universal `COH` instances and reverse direction -/

/-- The **universal `COH` instance** relative to `A`: column `e` contains the stages `x` at which
the bounded simulation of program `e` on its own code `e`, using `A.jumpApproximation x` as the
approximate oracle, halts with output `0`. -/
noncomputable def universalCohInst (A : Set ℕ) : Set ℕ :=
  {p | Code.AgreesAt (fun z => some (A.jumpApproximation p.unpair.2 z)) p.unpair.2
      (Code.ofNatCode p.unpair.1) (fun _ => 0) p.unpair.1}

/-- Defining equality of `universalCohInst`. -/
theorem universalCohInst_def (A : Set ℕ) :
    universalCohInst A =
      {p | Code.AgreesAt (fun z => some (A.jumpApproximation p.unpair.2 z)) p.unpair.2
          (Code.ofNatCode p.unpair.1) (fun _ => 0) p.unpair.1} :=
  (rfl)

/-- Membership in `universalCohInst A` at an arbitrary code `p`. -/
theorem mem_universalCohInst_iff {A : Set ℕ} {p : ℕ} :
    p ∈ universalCohInst A ↔
      Code.AgreesAt (fun z => some (A.jumpApproximation p.unpair.2 z)) p.unpair.2
        (Code.ofNatCode p.unpair.1) (fun _ => 0) p.unpair.1 :=
  Iff.rfl

/-- Membership in column `e` of `universalCohInst A`. -/
@[simp]
theorem pair_mem_universalCohInst_iff {A : Set ℕ} {e x : ℕ} :
    Nat.pair e x ∈ universalCohInst A ↔
      Code.AgreesAt (fun z => some (A.jumpApproximation x z)) x
        (Code.ofNatCode e) (fun _ => 0) e := by
  simp [mem_universalCohInst_iff]

/-- The universal `COH` instance `universalCohInst A` is Turing reducible to `A`. -/
theorem turingReducible_universalCohInst (A : Set ℕ) :
    (universalCohInst A).oracle ≤ᵀ A.oracle := by
  have hofNat : Primrec Code.ofNatCode := Code.ofNatCode_eq ▸ Primrec.ofNat Code
  have hargs : ComputableIn {A.oracle} fun p : ℕ =>
      (p.unpair.2, p.unpair.2, Code.ofNatCode p.unpair.1, p.unpair.1) :=
    ((Primrec.snd.comp Primrec.unpair).pair
      ((Primrec.snd.comp Primrec.unpair).pair
        ((hofNat.comp (Primrec.fst.comp Primrec.unpair)).pair
          (Primrec.fst.comp Primrec.unpair)))).computableIn
  have hrun := (Code.computableIn_evaln A.computableIn₂_jumpApproximation).comp hargs
  have hcheck : Primrec fun o : Option Code.Halt => decide (o.map Code.Halt.output = some 0) :=
    Primrec.eq.decide.comp
      (Primrec.option_map Primrec.id (Code.Halt.primrec_output.comp Primrec.snd).to₂)
      (Primrec.const (some 0))
  exact isSigma_zero_mem_iff_turingReducible.1 <|
    isSigma_zero_iff.2 ⟨_, hcheck.computableIn.comp hrun,
      fun _ => by simp [universalCohInst, Code.agreesAt_iff]⟩

/-- **Reverse direction of Jockusch–Stephan**: if `G` is cohesive for `universalCohInst A`, `G` is
c.e. in `X` (`IsSigma X 1 (· ∈ G)`), and `A ≤ᵀ X`, then `X'` has PA degree over `A'`. -/
theorem isPAOver_jump_of_mem_solutions_universalCohInst {A G X : Set ℕ}
    (hG : G ∈ Problem.coh.solutions (universalCohInst A))
    (hGX : IsSigma X 1 (· ∈ G)) (hAX : A.oracle ≤ᵀ X.oracle) :
    IsPAOver X.jump A.jump := by
  classical
  have hcoh := Problem.mem_solutions_coh.1 hG
  obtain ⟨p, hpC, hpInj, hpRange⟩ := hGX.exists_injective_computableIn_range hcoh.infinite
  have hpG : ∀ n, p n ∈ G := fun n => hpRange ▸ Set.mem_range_self n
  have hpTend : Tendsto p atTop atTop := hpInj.nat_tendsto_atTop
  let approx : ℕ → ℕ → Bool := fun n e => decide (Nat.pair e (p n) ∈ universalCohInst A)
  have happroxC : ComputableIn₂ {X.oracle} approx :=
    (((universalCohInst A).turingReducible_iff_computableIn_decide_mem X.oracle).1
      ((turingReducible_universalCohInst A).trans hAX)).comp
      (Primrec₂.natPair.computableIn.comp (ComputableIn.snd.pair (hpC.comp ComputableIn.fst)))
  obtain ⟨d, hd⟩ := hcoh.exists_eventually_decide_mem hpTend (Eventually.of_forall hpG)
  have hconv : Converges approx d :=
    converges_iff_eventually.2 fun e => (hd e).mono fun _ hn => by simpa [approx] using hn
  refine (isPAOver_iff_exists_computableIn_DNC2 X.jump A.jump).2
    ⟨d, hconv.computableIn_jump happroxC, isDNC2_iff.2 fun c hc => ?_⟩
  obtain ⟨h, hout, hevRun⟩ :=
    A.exists_eventually_evaln_jumpApproximation_eq_some_of_mem_eval (t := fun s => s)
      tendsto_id (hc ▸ Part.mem_some _)
  obtain ⟨n, hrun, hdn⟩ :=
    ((hpTend.eventually hevRun).and (converges_iff_eventually.1 hconv c.encodeCode)).exists
  have hmem : Nat.pair c.encodeCode (p n) ∈ universalCohInst A ↔ (d c.encodeCode).toNat = 0 := by
    rw [pair_mem_universalCohInst_iff, Code.ofNatCode_encodeCode,
      Code.agreesAt_iff_of_evaln_eq_some hrun, hout]
  have hself : d c.encodeCode = decide ((d c.encodeCode).toNat = 0) :=
    hdn.symm.trans (Bool.eq_iff_iff.2 (by
      dsimp only [approx]
      rw [decide_eq_true_iff, decide_eq_true_iff, hmem]))
  cases hd : d c.encodeCode <;> simp [hd] at hself

/-- If `G` is cohesive for `universalCohInst A`, then `(G ⊕ A)'` has PA degree over `A'`. -/
theorem isPAOver_jump_join_of_mem_solutions_universalCohInst {A G : Set ℕ}
    (hG : G ∈ Problem.coh.solutions (universalCohInst A)) :
    IsPAOver (G.join A).jump A.jump :=
  isPAOver_jump_of_mem_solutions_universalCohInst hG
    (isSigma_zero_mem_iff_turingReducible.2 Set.turingReducible_join_left).one_of_zero
    Set.turingReducible_join_right

/-- **Jockusch–Stephan characterization of `COH`** when `A ≤ᵀ X`: `X'` has PA degree over `A'`
if and only if `X` computes a cohesive set for every `A`-computable instance of `COH`. -/
theorem isPAOver_jump_iff_forall_exists_mem_solutions_coh {A X : Set ℕ}
    (hAX : A.oracle ≤ᵀ X.oracle) :
    IsPAOver X.jump A.jump ↔
      ∀ R : Set ℕ, R.oracle ≤ᵀ A.oracle →
        ∃ G ∈ Problem.coh.solutions R, G.oracle ≤ᵀ X.oracle :=
  ⟨fun hPA _ hRA => exists_mem_solutions_coh_of_isPAOver_jump hPA hRA (hRA.trans hAX),
   fun hall =>
      let ⟨_, hG, hGX⟩ := hall (universalCohInst A) (turingReducible_universalCohInst A)
      isPAOver_jump_of_mem_solutions_universalCohInst hG
        (isSigma_zero_mem_iff_turingReducible.2 hGX).one_of_zero hAX⟩

/-- **Jockusch–Stephan characterization of `COH`** (Dzhafarov–Mummert, Theorem 8.4.13): for any
sets `A` and `X`, `(X ⊕ A)'` has PA degree over `A'` if and only if `X ⊕ A` computes a cohesive
set for every `A`-computable instance of `COH`. -/
theorem isPAOver_jump_join_iff_forall_exists_mem_solutions_coh (A X : Set ℕ) :
    IsPAOver (X.join A).jump A.jump ↔
      ∀ R : Set ℕ, R.oracle ≤ᵀ A.oracle →
        ∃ G ∈ Problem.coh.solutions R, G.oracle ≤ᵀ (X.join A).oracle :=
  isPAOver_jump_iff_forall_exists_mem_solutions_coh Set.turingReducible_join_right

/-- **Universal property of `universalCohInst A`**: if `G` is cohesive for `universalCohInst A`,
`G` is `Σ⁰₁(X)`, and `A ≤ᵀ X`, then `X` computes a cohesive set for every `A`-computable instance
of `COH`. -/
theorem exists_mem_solutions_coh_of_mem_solutions_universalCohInst {A G X R : Set ℕ}
    (hG : G ∈ Problem.coh.solutions (universalCohInst A))
    (hGX : IsSigma X 1 (· ∈ G)) (hAX : A.oracle ≤ᵀ X.oracle) (hRA : R.oracle ≤ᵀ A.oracle) :
    ∃ G' ∈ Problem.coh.solutions R, G'.oracle ≤ᵀ X.oracle :=
  exists_mem_solutions_coh_of_isPAOver_jump
    (isPAOver_jump_of_mem_solutions_universalCohInst hG hGX hAX) hRA (hRA.trans hAX)

/-- Every solution `G` to `universalCohInst A`, joined with `A`, computes a solution to every
`A`-computable instance of `COH`. -/
theorem exists_mem_solutions_coh_join_of_mem_solutions_universalCohInst {A G R : Set ℕ}
    (hG : G ∈ Problem.coh.solutions (universalCohInst A)) (hRA : R.oracle ≤ᵀ A.oracle) :
    ∃ G' ∈ Problem.coh.solutions R, G'.oracle ≤ᵀ (G.join A).oracle :=
  exists_mem_solutions_coh_of_mem_solutions_universalCohInst hG
    (isSigma_zero_mem_iff_turingReducible.2 Set.turingReducible_join_left).one_of_zero
    Set.turingReducible_join_right hRA

/-- **Universal instances of `COH`** (Dzhafarov–Mummert, Corollary 8.4.14): relative to every set
`A`, there is an `A`-computable instance `R` of `COH` such that every solution `G` to `R`, joined
with `A`, computes a solution to every `A`-computable instance of `COH`. -/
theorem exists_universal_coh_instance (A : Set ℕ) :
    ∃ R : Set ℕ, R.oracle ≤ᵀ A.oracle ∧
      ∀ G ∈ Problem.coh.solutions R, ∀ R' : Set ℕ, R'.oracle ≤ᵀ A.oracle →
        ∃ G' ∈ Problem.coh.solutions R', G'.oracle ≤ᵀ (G.join A).oracle :=
  ⟨universalCohInst A, turingReducible_universalCohInst A, fun _ hG _ hRA =>
    exists_mem_solutions_coh_join_of_mem_solutions_universalCohInst hG hRA⟩

namespace Problem

/-- Cohesiveness does not admit low solutions: any solution to `universalCohInst ∅` satisfies
`IsPAOver (G ⊕ ∅)' ∅'`, so `(G ⊕ ∅)' ≰ᵀ ∅'`. -/
theorem coh_not_admitsLowSolutions : ¬ coh.AdmitsLowSolutions := by
  intro hlow
  obtain ⟨G, hG, hGlow⟩ := admitsLowSolutions_iff.1 hlow ∅ (universalCohInst ∅)
    (by simp [instances_coh]) (turingReducible_universalCohInst ∅)
  exact (isPAOver_jump_join_of_mem_solutions_universalCohInst hG).not_turingReducible hGlow

/-- Cohesiveness does not admit computable solutions. -/
theorem coh_not_admitsComputableSolutions : ¬ coh.AdmitsComputableSolutions :=
  fun h => coh_not_admitsLowSolutions h.admitsLowSolutions

/-- **PA avoidance of `COH`** (Dzhafarov–Mummert, Proposition 8.6.3): `COH` preserves the class of
sets that are not of PA degree over `∅`. -/
theorem coh_admitsPreservation_not_isPAOver :
    coh.AdmitsPreservation {X : Set ℕ | ¬ IsPAOver X ∅} := by
  refine admitsPreservation_iff.2 fun A hA R _ hRA => ?_
  obtain ⟨X, hPA, hnot⟩ := exists_isPAOver_jump_join_not_isPAOver hA
  obtain ⟨G, hG, hGred⟩ := exists_mem_solutions_coh_of_isPAOver_jump hPA hRA
    (hRA.trans Set.turingReducible_join_right)
  exact ⟨G, hG, fun hGPA =>
    hnot (hGPA.mono (Set.join_turingReducible hGred Set.turingReducible_join_right)
      (TuringReducible.refl _))⟩

end Problem

/-- A Turing ideal `S` models `COH` if and only if for every `A ∈ S` there is `X ∈ S` such that
`X'` has PA degree over `A'`. -/
theorem modelsProblem_coh_iff {S : Set (Set ℕ)} (hS : IsTuringIdeal S) :
    ModelsProblem S Problem.coh ↔ ∀ A ∈ S, ∃ X ∈ S, IsPAOver X.jump A.jump := by
  constructor
  · intro hcoh A hA
    obtain ⟨G, hG, hGS⟩ := modelsProblem_iff.1 hcoh (universalCohInst A)
      (by simp [Problem.instances_coh])
      (hS.mem_of_turingReducible hA (turingReducible_universalCohInst A))
    exact ⟨G.join A, hS.join_mem hGS hA, isPAOver_jump_join_of_mem_solutions_universalCohInst hG⟩
  · intro hPA
    refine modelsProblem_iff.2 fun R _ hRS => ?_
    obtain ⟨X, hXS, hXPA⟩ := hPA R hRS
    have hjoin : IsPAOver (X.join R).jump R.jump :=
      hXPA.mono (Set.turingReducible_jump_jump Set.turingReducible_join_left)
        (TuringReducible.refl _)
    obtain ⟨G, hG, hGred⟩ := exists_mem_solutions_coh_of_isPAOver_jump hjoin
      (TuringReducible.refl _) Set.turingReducible_join_right
    exact ⟨G, hG, hS.mem_of_turingReducible (hS.join_mem hXS hRS) hGred⟩

end TauCeti.ReverseMathematics
