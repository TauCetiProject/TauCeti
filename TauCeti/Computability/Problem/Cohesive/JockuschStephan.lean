/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Approximation.Jump
public import TauCeti.Computability.Problem.Basic
public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.SecondOrderArithmetic.OmegaModels.PA
import Mathlib.Data.List.GetD
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Limit
import TauCeti.Computability.SingleOracle.Relative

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
cohesive for `universalCohInst A` and both `G` and `A` reduce to `X`, then the strictly increasing
`X`-computable enumeration of `G` produces an `X`-computable Boolean approximation whose pointwise
limit is `X'`-computable and `2`-valued diagonally non-computable over `A'`.

## Main definitions

* `TauCeti.ReverseMathematics.universalCohInst`: the `A`-computable universal instance of `COH`.

## Main results

* `TauCeti.ReverseMathematics.exists_mem_solutions_coh_of_isPAOver_jump`: if `X'` is PA over `A'`,
  then `X` computes a cohesive set for every `COH` instance reducible to both `A` and `X`.
* `TauCeti.ReverseMathematics.turingReducible_universalCohInst`: `universalCohInst A ≤ᵀ A`.
* `TauCeti.ReverseMathematics.isPAOver_jump_of_mem_solutions_universalCohInst`,
  `TauCeti.ReverseMathematics.isPAOver_jump_join_of_mem_solutions_universalCohInst`: any solution
  `G` to `universalCohInst A` forces `(G ⊕ A)'` to be PA over `A'`.
* `TauCeti.ReverseMathematics.isPAOver_jump_join_iff_forall_exists_mem_solutions_coh`,
  `TauCeti.ReverseMathematics.isPAOver_jump_iff_forall_exists_mem_solutions_coh`: the relativized
  Jockusch–Stephan characterization of `COH`.
* `TauCeti.ReverseMathematics.exists_universal_coh_instance`: existence of universal `COH`
  instances relative to every set `A`.
* `TauCeti.ReverseMathematics.modelsProblem_coh_iff`: characterization of Turing ideals modelling
  `COH`.

## References

* C. G. Jockusch and F. Stephan, *A cohesive set which is not high*, Math. Log. Q. 39 (1993),
  515–530.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, Theorem 8.4.13 and Corollary 8.4.14.
-/

public section

open Filter TauCeti.Approximation TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single
open TauCeti.SecondOrderArithmetic
open scoped Computability

namespace TauCeti.ReverseMathematics

/-! ### Forward direction: `X' ≫ A'` computes solutions to `A`-computable `COH` instances -/

/-- `x` belongs to the intersection of the slices `R i` (or their complements) specified by the
finite binary string `σ`. -/
private def InSlice (R : Set ℕ) (σ : List Bool) (x : ℕ) : Prop :=
  ∀ i < σ.length, (Nat.pair i x ∈ R ↔ σ.getD i false = true)

/-- The slice determined by `σ` is unbounded (hence infinite). -/
private def InfSlice (R : Set ℕ) (σ : List Bool) : Prop :=
  ∀ m : ℕ, ∃ x, m ≤ x ∧ InSlice R σ x

private theorem infSlice_nil (R : Set ℕ) : InfSlice R [] :=
  fun m => ⟨m, le_rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

private theorem infSlice_append_or (R : Set ℕ) {σ : List Bool} (hσ : InfSlice R σ) :
    InfSlice R (σ ++ [false]) ∨ InfSlice R (σ ++ [true]) := by
  classical
  by_contra h
  simp only [InfSlice, not_or, not_forall, not_exists, not_and] at h
  obtain ⟨⟨m₀, hm₀⟩, ⟨m₁, hm₁⟩⟩ := h
  obtain ⟨x, hx, hslice⟩ := hσ (max m₀ m₁)
  have hext (b : Bool) (hb : Nat.pair σ.length x ∈ R ↔ b = true) : InSlice R (σ ++ [b]) x := by
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < σ.length
    · rw [List.getD_append σ [b] false i hlt]
      exact hslice i hlt
    · have heq : i = σ.length := by omega
      subst heq
      rw [List.getD_append_right σ [b] false σ.length le_rfl, Nat.sub_self, List.getD_cons_zero]
      exact hb
  by_cases hmem : Nat.pair σ.length x ∈ R
  · exact hm₁ x ((le_max_right m₀ m₁).trans hx) (hext true (by simp [hmem]))
  · exact hm₀ x ((le_max_left m₀ m₁).trans hx) (hext false (by simp [hmem]))

private theorem isSigma_zero_pair_mem_iff_eq_true {A R : Set ℕ} (hRA : R.oracle ≤ᵀ A.oracle)
    {α : Type*} [Primcodable α] {i x : α → ℕ} {b : α → Bool}
    (hi : ComputableIn {A.oracle} i) (hx : ComputableIn {A.oracle} x)
    (hb : ComputableIn {A.oracle} b) :
    IsSigma A 0 fun a => Nat.pair (i a) (x a) ∈ R ↔ b a = true := by
  have hR : IsSigma A 0 fun a => Nat.pair (i a) (x a) ∈ R :=
    (isSigma_zero_mem_iff_turingReducible.2 hRA).preimage
      (Primrec₂.natPair.computableIn.comp (hi.pair hx))
  have hB : IsSigma A 0 fun a => b a = true :=
    isSigma_zero_iff.2 ⟨b, hb, fun _ => Iff.rfl⟩
  exact ((IsSigma.imp (isPi_zero_iff.2 hR) hB).and (IsSigma.imp (isPi_zero_iff.2 hB) hR)).of_eq
    fun _ => Iff.symm iff_iff_implies_and_implies

private theorem isPi_one_jump_infSlice {A R : Set ℕ} (hRA : R.oracle ≤ᵀ A.oracle) :
    IsPi A.jump 1 (InfSlice R) := by
  have hmem : IsSigma A 0 fun q : (List Bool × ℕ) × ℕ =>
      Nat.pair q.2 q.1.2 ∈ R ↔ q.1.1.getD q.2 false = true :=
    isSigma_zero_pair_mem_iff_eq_true hRA ComputableIn.snd
      (ComputableIn.snd.comp ComputableIn.fst)
      (((Primrec.list_getD false).computableIn).comp
        ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd))
  have hslice : IsSigma A 0 fun p : List Bool × ℕ => InSlice R p.1 p.2 :=
    hmem.forall_lt (Primrec.list_length.computableIn.comp ComputableIn.fst)
  have hge : IsSigma A 0 fun p : (List Bool × ℕ) × ℕ => p.1.2 ≤ p.2 :=
    isSigma_zero_iff.2 ⟨fun p => decide (p.1.2 ≤ p.2),
      Primrec.nat_le.decide.computableIn.comp
        ((ComputableIn.snd.comp ComputableIn.fst).pair ComputableIn.snd),
      fun _ => decide_eq_true_iff⟩
  have hinner : IsSigma A 1 fun p : List Bool × ℕ => ∃ x, p.2 ≤ x ∧ InSlice R p.1 x :=
    isSigma_succ_iff.2 ⟨_, isPi_zero_iff.2 (hge.and (hslice.preimage
      ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd))), fun _ => Iff.rfl⟩
  have hpi2 : IsPi A 2 (InfSlice R) :=
    isPi_succ_iff.2 ⟨_, hinner, fun _ => Iff.rfl⟩
  exact isPi_two_iff_isPi_one_jump.1 hpi2

private theorem exists_computableIn_jump_infSlice_path {A X R : Set ℕ}
    (hPA : IsPAOver X.jump A.jump) (hRA : R.oracle ≤ᵀ A.oracle) :
    ∃ f : ℕ → Bool, ComputableIn {X.jump.oracle} f ∧
      ∀ n, InfSlice R (Descriptive.Tree.initialSegment f n) := by
  have hpi := isPi_one_jump_infSlice hRA
  have hchild (b : Bool) : IsPi A.jump 1 fun σ : List Bool => InfSlice R (σ ++ [b]) :=
    hpi.preimage (Primrec.list_concat.comp Primrec.id (Primrec.const b)).computableIn
  obtain ⟨nextBit, hnext, hnsel⟩ := hPA.exists_selector_of_isPi_one (hchild false) (hchild true)
  let pref : ℕ → List Bool := Nat.rec [] fun _ σ => σ ++ [nextBit σ]
  let f : ℕ → Bool := fun n => nextBit (pref n)
  have hinf : ∀ n, InfSlice R (pref n) := fun n => by
    induction n with
    | zero => exact infSlice_nil R
    | succ n ih =>
      have ⟨hs0, hs1⟩ := hnsel (pref n) (infSlice_append_or R ih)
      dsimp only [pref]
      cases hb : nextBit (pref n) with
      | false => exact hs0 hb
      | true => exact hs1 hb
  have hseg : ∀ n, pref n = Descriptive.Tree.initialSegment f n := fun n => by
    induction n with
    | zero => exact (Descriptive.Tree.initialSegment_zero f).symm
    | succ n ih => rw [Descriptive.Tree.initialSegment_succ, ← ih]
  have hpref : ComputableIn {X.jump.oracle} pref := hnext.nat_rec_append_singleton
  exact ⟨f, hnext.comp hpref, fun n => hseg n ▸ hinf n⟩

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
    have hs := hslice i (by simpa using hi)
    have hget : (Descriptive.Tree.initialSegment f p.1).getD i false = f i := by
      simp [Descriptive.Tree.initialSegment_def, List.getD_eq_getElem?_getD, hi]
    rw [hget] at hs
    simpa [htge i (Finset.mem_range.2 hi)] using hs

private def cohBounds (q : (ℕ × ℕ) × ℕ) : Bool :=
  decide (q.1.1 ≤ q.2.unpair.1) && decide (q.1.2 < q.2.unpair.2)

private def cohAll (decR : ℕ → Bool) (g : ℕ → ℕ → Bool) (tx : ℕ × ℕ) (s : ℕ) : Bool :=
  (List.range s).all fun i => decR (Nat.pair i tx.2) == g tx.1 i

/-- Boolean test for `CohStepProp`, parameterized by a characteristic function `decR` for `R`. -/
private def cohStepBool (decR : ℕ → Bool) (g : ℕ → ℕ → Bool) (p : ℕ × ℕ) (u : ℕ) : Bool :=
  cohBounds (p, u) && cohAll decR g u.unpair p.1

private theorem cohStepBool_eq_true_iff {R : Set ℕ} {decR : ℕ → Bool} {g : ℕ → ℕ → Bool}
    (hdec : ∀ z, decR z = true ↔ z ∈ R) (p : ℕ × ℕ) (u : ℕ) :
    cohStepBool decR g p u = true ↔ CohStepProp R g p u := by
  simp only [cohStepBool, cohBounds, cohAll, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, beq_iff_eq, CohStepProp, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun i _ => ?_
  cases g u.unpair.1 i <;> simp [← hdec]

private theorem primrec_cohBounds : Primrec cohBounds :=
  Primrec.and.comp
    (Primrec.nat_le.decide.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
    (Primrec.nat_lt.decide.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))

private theorem computableIn₂_cohAll {X : Set ℕ} {decR : ℕ → Bool} {g : ℕ → ℕ → Bool}
    (hR : ComputableIn {X.oracle} decR) (hg : ComputableIn₂ {X.oracle} g) :
    ComputableIn₂ {X.oracle} (cohAll decR g) := by
  have hmat : ComputableIn₂ {X.oracle} fun (tx : ℕ × ℕ) (i : ℕ) =>
      decR (Nat.pair i tx.2) == g tx.1 i :=
    ComputableIn.comp (Primrec.beq (α := Bool)).computableIn <|
      (ComputableIn.comp hR
        (Primrec₂.natPair.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).computableIn).pair
      (ComputableIn.comp hg ((Primrec.fst.comp Primrec.fst).pair Primrec.snd).computableIn)
  have hproj : Primrec fun r : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) => (r.1.1, r.2.1) :=
    (Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)
  have hnext : ComputableIn {X.oracle} fun r : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) =>
      decR (Nat.pair r.2.1 r.1.1.2) == g r.1.1.1 r.2.1 :=
    ComputableIn.comp (f := fun p : (ℕ × ℕ) × ℕ => decR (Nat.pair p.2 p.1.2) == g p.1.1 p.2)
      (g := fun r : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) => (r.1.1, r.2.1))
      hmat hproj.computableIn
  have hacc : ComputableIn {X.oracle} fun r : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) => r.2.2 :=
    (Primrec.snd.comp Primrec.snd).computableIn
  have hstep : ComputableIn₂ {X.oracle} fun (p : (ℕ × ℕ) × ℕ) (q : ℕ × Bool) =>
      q.2 && (decR (Nat.pair q.1 p.1.2) == g p.1.1 q.1) :=
    ComputableIn.comp (f := fun b : Bool × Bool => b.1 && b.2)
      (g := fun r : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) =>
        (r.2.2, decR (Nat.pair r.2.1 r.1.1.2) == g r.1.1.1 r.2.1))
      (Primrec.and : Primrec fun b : Bool × Bool => b.1 && b.2).computableIn
      (hacc.pair hnext)
  refine RecursiveIn.of_eq
    (ComputableIn.nat_rec ComputableIn.snd (ComputableIn.const true) hstep) ?_
  rintro ⟨tx, s⟩
  congr 1
  induction s with
  | zero => rfl
  | succ s ih => simp [cohAll, List.range_succ, ih]

private theorem computableIn_cohAll_comp {X : Set ℕ} {decR : ℕ → Bool} {g : ℕ → ℕ → Bool}
    (hR : ComputableIn {X.oracle} decR) (hg : ComputableIn₂ {X.oracle} g) :
    ComputableIn {X.oracle} fun q : (ℕ × ℕ) × ℕ => cohAll decR g q.2.unpair q.1.1 :=
  ComputableIn.comp (f := fun p : (ℕ × ℕ) × ℕ => cohAll decR g p.1 p.2)
    (g := fun q : (ℕ × ℕ) × ℕ => (q.2.unpair, q.1.1))
    (computableIn₂_cohAll hR hg)
    ((Primrec.unpair.comp Primrec.snd).pair (Primrec.fst.comp Primrec.fst)).computableIn

private theorem computableIn₂_cohStepBool {X : Set ℕ} {decR : ℕ → Bool} {g : ℕ → ℕ → Bool}
    (hR : ComputableIn {X.oracle} decR) (hg : ComputableIn₂ {X.oracle} g) :
    ComputableIn₂ {X.oracle} (cohStepBool decR g) :=
  ComputableIn.comp
    (f := fun p : Bool × Bool => p.1 && p.2)
    (g := fun q : (ℕ × ℕ) × ℕ => (cohBounds q, cohAll decR g q.2.unpair q.1.1))
    (Primrec.and : Primrec fun p : Bool × Bool => p.1 && p.2).computableIn
    (primrec_cohBounds.computableIn.pair (computableIn_cohAll_comp hR hg))

private theorem turingReducible_range_of_strictMono_computableIn {X : Set ℕ} {seq : ℕ → ℕ}
    (hmono : StrictMono seq) (hseq : ComputableIn {X.oracle} seq) :
    (Set.range seq).oracle ≤ᵀ X.oracle := by
  have heq : IsSigma X 0 fun p : ℕ × ℕ => seq p.2 = p.1 :=
    isSigma_zero_iff.2 ⟨_, Primrec.eq.decide.computableIn.comp
      ((hseq.comp ComputableIn.snd).pair ComputableIn.fst), fun _ => decide_eq_true_iff⟩
  have hmem : IsSigma X 0 (· ∈ Set.range seq) :=
    (heq.exists_le ComputableIn.id).of_eq fun x =>
      ⟨fun ⟨s, _, hs⟩ => ⟨s, hs⟩, fun ⟨s, hs⟩ => ⟨s, hs ▸ hmono.id_le s, hs⟩⟩
  exact isSigma_zero_mem_iff_turingReducible.1 hmem

private theorem isCohesive_range_of_cohStep {R : Set ℕ} {f : ℕ → Bool} {g : ℕ → ℕ → Bool}
    {seq : ℕ → ℕ} (hmono : StrictMono seq) (hconv : Converges g f)
    (hstep : ∀ s, ∃ t ≥ s, ∀ i < s, Nat.pair i (seq (s + 1)) ∈ R ↔ g t i = true) :
    Set.range seq ∈ Problem.coh.solutions R := by
  refine Problem.mem_solutions_coh.2
    (Set.isCohesive_iff.2 ⟨Set.infinite_range_of_injective hmono.injective, fun i => ?_⟩)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (converges_iff_eventually.1 hconv i)
  let N := max (i + 1) T + 1
  have hagree : ∀ k ≥ N, Nat.pair i (seq k) ∈ R ↔ f i = true := by
    intro k hk
    obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
    obtain ⟨t, htge, hts⟩ := hstep s
    have hsi : i < s := by omega
    have hst : T ≤ t := by omega
    simpa [hT t hst] using hts i hsi
  have hfin : (seq '' Set.Iio N).Finite := (Set.finite_Iio N).image seq
  cases hfi : f i with
  | false =>
    refine Or.inl (hfin.subset ?_)
    rintro _ ⟨⟨k, rfl⟩, hk⟩
    refine ⟨k, Set.mem_Iio.2 ?_, rfl⟩
    by_contra hle
    exact Bool.false_ne_true (hfi.symm.trans ((hagree k (not_lt.1 hle)).1 hk))
  | true =>
    refine Or.inr (hfin.subset ?_)
    rintro _ ⟨⟨k, rfl⟩, hk⟩
    refine ⟨k, Set.mem_Iio.2 ?_, rfl⟩
    by_contra hle
    exact hk ((hagree k (not_lt.1 hle)).2 hfi)

/-- **Forward direction of Jockusch–Stephan**: if `X'` has PA degree over `A'`, then `X` computes
a cohesive set for every `COH` instance reducible to both `A` and `X`. -/
theorem exists_mem_solutions_coh_of_isPAOver_jump {A X R : Set ℕ}
    (hPA : IsPAOver X.jump A.jump) (hRA : R.oracle ≤ᵀ A.oracle) (hRX : R.oracle ≤ᵀ X.oracle) :
    ∃ G ∈ Problem.coh.solutions R, G.oracle ≤ᵀ X.oracle := by
  classical
  obtain ⟨f, hf, hinf⟩ := exists_computableIn_jump_infSlice_path hPA hRA
  obtain ⟨g, hg, hconv⟩ := exists_computableIn_converges_of_computableIn_jump hf
  let decR : ℕ → Bool := fun z => decide (z ∈ R)
  have hdec : ∀ z, decR z = true ↔ z ∈ R := fun _ => decide_eq_true_iff
  have hR : ComputableIn {X.oracle} decR :=
    (R.turingReducible_iff_computableIn_decide_mem X.oracle).1 hRX
  have hex : ∀ p, ∃ u, cohStepBool decR g p u = true := fun p =>
    (exists_cohStepProp hinf hconv p).imp fun _ hu => (cohStepBool_eq_true_iff hdec p _).2 hu
  have hfind : ComputableIn {X.oracle} fun p => Nat.find (hex p) :=
    ComputableIn.find (P := fun p u => cohStepBool decR g p u = true)
      ((computableIn₂_cohStepBool hR hg).of_eq fun _ => by simp) hex
  let step : ℕ × ℕ → ℕ := fun p => (Nat.find (hex p)).unpair.2
  have hstepC : ComputableIn {X.oracle} step :=
    (Primrec.snd.comp Primrec.unpair).computableIn.comp hfind
  let seq : ℕ → ℕ := Nat.rec 0 fun s prev => step (s, prev)
  have hseqC : ComputableIn {X.oracle} seq :=
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const 0)
      (hstepC.comp ComputableIn.snd)
  have hspec (p : ℕ × ℕ) : CohStepProp R g p (Nat.find (hex p)) :=
    (cohStepBool_eq_true_iff hdec p _).1 (Nat.find_spec (hex p))
  have hmono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun s => (hspec (s, seq s)).2.1
  have hcoh : Set.range seq ∈ Problem.coh.solutions R :=
    isCohesive_range_of_cohStep hmono hconv fun s =>
      let hs := hspec (s, seq s)
      ⟨(Nat.find (hex (s, seq s))).unpair.1, hs.1, hs.2.2⟩
  exact ⟨Set.range seq, hcoh, turingReducible_range_of_strictMono_computableIn hmono hseqC⟩

/-! ### Universal `COH` instances and reverse direction -/

/-- The **universal `COH` instance** relative to `A`: column `e` contains the stages `x` at which
the bounded simulation of program `e` on its own code `e`, using `A.jumpApproximation x` as the
approximate oracle, halts with output `0`. -/
noncomputable def universalCohInst (A : Set ℕ) : Set ℕ :=
  {p | (Code.evaln (fun z => some (A.jumpApproximation p.unpair.2 z)) p.unpair.2
      (Code.ofNatCode p.unpair.1) p.unpair.1).map Code.Halt.output = some 0}

/-- Defining equality of `universalCohInst`. -/
theorem universalCohInst_def (A : Set ℕ) :
    universalCohInst A =
      {p | (Code.evaln (fun z => some (A.jumpApproximation p.unpair.2 z)) p.unpair.2
          (Code.ofNatCode p.unpair.1) p.unpair.1).map Code.Halt.output = some 0} :=
  (rfl)

/-- Membership in column `e` of `universalCohInst A`. -/
@[simp]
theorem pair_mem_universalCohInst_iff {A : Set ℕ} {e x : ℕ} :
    Nat.pair e x ∈ universalCohInst A ↔
      (Code.evaln (fun z => some (A.jumpApproximation x z)) x
        (Code.ofNatCode e) e).map Code.Halt.output = some 0 := by
  simp [universalCohInst]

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
    isSigma_zero_iff.2 ⟨_, hcheck.computableIn.comp hrun, fun _ => by simp [universalCohInst]⟩

private theorem exists_strictMono_computableIn_of_infinite {G X : Set ℕ}
    (hinf : G.Infinite) (hGX : G.oracle ≤ᵀ X.oracle) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ n, p n ∈ G) ∧ ComputableIn {X.oracle} p := by
  classical
  have hdec : ComputableIn {X.oracle} fun z => decide (z ∈ G) :=
    (G.turingReducible_iff_computableIn_decide_mem X.oracle).1 hGX
  have hpred : ComputableIn₂ {X.oracle} fun k z => decide (z ∈ G ∧ k < z) :=
    (Primrec.and.computableIn.comp
      ((hdec.comp ComputableIn.snd).pair
        (Primrec.nat_lt.decide.computableIn.comp
          (ComputableIn.fst.pair ComputableIn.snd)))).of_eq
      fun q => by simp
  have hex : ∀ k, ∃ z, z ∈ G ∧ k < z := fun k => hinf.exists_gt k
  let next : ℕ → ℕ := fun k => Nat.find (hex k)
  let p : ℕ → ℕ := Nat.rec (Nat.find hinf.nonempty) fun _ k => next k
  have hstep : ComputableIn₂ {X.oracle} fun (_ : ℕ) (q : ℕ × ℕ) => next q.2 :=
    (ComputableIn.find (P := fun k z => z ∈ G ∧ k < z) hpred hex).comp
      (ComputableIn.snd.comp ComputableIn.snd)
  have hmono : StrictMono p := strictMono_nat_of_lt_succ fun n => by
    change p n < Nat.find (hex (p n))
    exact (Nat.find_spec (hex (p n))).2
  exact ⟨p, hmono, fun n => by
    cases n with
    | zero => exact Nat.find_spec hinf.nonempty
    | succ n => exact (Nat.find_spec (hex (p n))).1,
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const _) hstep⟩

private theorem exists_converges_of_isCohesive {R : Set ℕ} {G : Set ℕ} {p : ℕ → ℕ}
    (hG : G ∈ Problem.coh.solutions R) (hmono : StrictMono p) (hmem : ∀ n, p n ∈ G) :
    ∃ d : ℕ → Bool, Converges (fun n e => open Classical in decide (Nat.pair e (p n) ∈ R)) d := by
  classical
  have hfin := (Problem.mem_solutions_coh.1 hG).finite_inter_or_finite_diff
  have hev : ∀ e, ∃ b : Bool, ∀ᶠ n in atTop, decide (Nat.pair e (p n) ∈ R) = b := by
    intro e
    rcases hfin e with h0 | h1
    · obtain ⟨M, hM⟩ := h0.bddAbove
      refine ⟨false, (eventually_gt_atTop M).mono fun n hn => ?_⟩
      simp only [decide_eq_false_iff_not]
      intro hR
      exact absurd (hM ⟨hmem n, hR⟩) (not_le_of_gt (hn.trans_le (hmono.id_le n)))
    · obtain ⟨M, hM⟩ := h1.bddAbove
      refine ⟨true, (eventually_gt_atTop M).mono fun n hn => ?_⟩
      simp only [decide_eq_true_iff]
      by_contra hR
      exact absurd (hM ⟨hmem n, hR⟩) (not_le_of_gt (hn.trans_le (hmono.id_le n)))
  exact ⟨fun e => (hev e).choose, converges_iff_eventually.2 fun e => (hev e).choose_spec⟩

/-- **Reverse direction of Jockusch–Stephan**: if `G` is cohesive for `universalCohInst A` and both
`G` and `A` are Turing reducible to `X`, then `X'` has PA degree over `A'`. -/
theorem isPAOver_jump_of_mem_solutions_universalCohInst {A G X : Set ℕ}
    (hG : G ∈ Problem.coh.solutions (universalCohInst A))
    (hGX : G.oracle ≤ᵀ X.oracle) (hAX : A.oracle ≤ᵀ X.oracle) :
    IsPAOver X.jump A.jump := by
  classical
  obtain ⟨p, hmono, hpG, hpC⟩ :=
    exists_strictMono_computableIn_of_infinite (Problem.mem_solutions_coh.1 hG).infinite hGX
  let approx : ℕ → ℕ → Bool := fun n e => decide (Nat.pair e (p n) ∈ universalCohInst A)
  have happroxC : ComputableIn₂ {X.oracle} approx :=
    (((universalCohInst A).turingReducible_iff_computableIn_decide_mem X.oracle).1
      ((turingReducible_universalCohInst A).trans hAX)).comp
      (Primrec₂.natPair.computableIn.comp (ComputableIn.snd.pair (hpC.comp ComputableIn.fst)))
  obtain ⟨d, hconv⟩ := exists_converges_of_isCohesive hG hmono hpG
  refine (isPAOver_iff_exists_computableIn_DNC2 X.jump A.jump).2
    ⟨d, hconv.computableIn_jump happroxC, isDNC2_iff.2 fun c hc => ?_⟩
  have hσ : Converges (fun s z => some (A.jumpApproximation s z)) (Code.setAnswers A.jump) :=
    converges_iff_eventually.2 fun z =>
      (converges_iff_eventually.1 A.converges_jumpApproximation z).mono
        fun _ hs => by simp [Code.setAnswers_apply, hs]
  obtain ⟨h, hout, hevRun⟩ := Code.exists_eventually_evaln_eq_some_of_mem_eval
    (t := id) (by simp) hσ tendsto_id (hc ▸ Part.mem_some _)
  obtain ⟨n, hrun, hdn⟩ :=
    ((hmono.tendsto_atTop.eventually hevRun).and
      (converges_iff_eventually.1 hconv c.encodeCode)).exists
  have hmem : Nat.pair c.encodeCode (p n) ∈ universalCohInst A ↔ (d c.encodeCode).toNat = 0 := by
    dsimp only [id_eq] at hrun
    rw [pair_mem_universalCohInst_iff, Code.ofNatCode_encodeCode, hrun, Option.map_some,
      Option.some.injEq, hout]
  have hself : d c.encodeCode = decide ((d c.encodeCode).toNat = 0) :=
    hdn.symm.trans (Bool.eq_iff_iff.2 (by simp [hmem]))
  cases hd : d c.encodeCode <;> simp [hd] at hself

/-- If `G` is cohesive for `universalCohInst A`, then `(G ⊕ A)'` has PA degree over `A'`. -/
theorem isPAOver_jump_join_of_mem_solutions_universalCohInst {A G : Set ℕ}
    (hG : G ∈ Problem.coh.solutions (universalCohInst A)) :
    IsPAOver (G.join A).jump A.jump :=
  isPAOver_jump_of_mem_solutions_universalCohInst hG
    Set.turingReducible_join_left Set.turingReducible_join_right

/-- **Jockusch–Stephan characterization of `COH`** (Dzhafarov–Mummert, Theorem 8.4.13): for any
sets `A` and `X`, `(X ⊕ A)'` has PA degree over `A'` if and only if `X ⊕ A` computes a cohesive
set for every `A`-computable instance of `COH`. -/
theorem isPAOver_jump_join_iff_forall_exists_mem_solutions_coh (A X : Set ℕ) :
    IsPAOver (X.join A).jump A.jump ↔
      ∀ R : Set ℕ, R.oracle ≤ᵀ A.oracle →
        ∃ G ∈ Problem.coh.solutions R, G.oracle ≤ᵀ (X.join A).oracle :=
  ⟨fun hPA _ hRA => exists_mem_solutions_coh_of_isPAOver_jump hPA hRA
      (hRA.trans Set.turingReducible_join_right),
   fun hall =>
      let ⟨_, hG, hGX⟩ := hall (universalCohInst A) (turingReducible_universalCohInst A)
      isPAOver_jump_of_mem_solutions_universalCohInst hG hGX Set.turingReducible_join_right⟩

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
      isPAOver_jump_of_mem_solutions_universalCohInst hG hGX hAX⟩

/-- **Universal instances of `COH`** (Dzhafarov–Mummert, Corollary 8.4.14): relative to every set
`A`, there is an `A`-computable instance `R` of `COH` such that every solution `G` to `R`, joined
with `A`, computes a solution to every `A`-computable instance of `COH`. -/
theorem exists_universal_coh_instance (A : Set ℕ) :
    ∃ R : Set ℕ, R.oracle ≤ᵀ A.oracle ∧
      ∀ G ∈ Problem.coh.solutions R, ∀ R' : Set ℕ, R'.oracle ≤ᵀ A.oracle →
        ∃ G' ∈ Problem.coh.solutions R', G'.oracle ≤ᵀ (G.join A).oracle :=
  ⟨universalCohInst A, turingReducible_universalCohInst A, fun _ hG =>
    (isPAOver_jump_join_iff_forall_exists_mem_solutions_coh A _).1
      (isPAOver_jump_join_of_mem_solutions_universalCohInst hG)⟩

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
