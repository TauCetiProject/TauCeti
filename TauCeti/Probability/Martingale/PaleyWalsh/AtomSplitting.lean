/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration
import TauCeti.MeasureTheory.Function.ConditionalExpectation.DyadicLevel
import TauCeti.MeasureTheory.Measure.Atom.Partition

/-!
# Paley–Walsh filtrations split every atom into two equal children

`TauCeti.IsPaleyWalshFiltration μ F r` describes a Paley–Walsh filtration `F` through a given
sequence `r` of independent fair bits that generates its levels up to null sets. This file
describes the same filtrations by their atoms, without mentioning bits: `F` is a Paley–Walsh
filtration for some sequence of bits exactly when `F 0` is trivial up to null sets and, for every
`n`, each atom of `F n` is the disjoint union of two atoms of `F (n + 1)` of equal measure
(`TauCeti.exists_isPaleyWalshFiltration_iff`). Atoms of a level `F j` are atoms
(`MeasureTheory.Measure.IsAtom`) of the restriction `μ.trim (F.le j)` of the measure.

In one direction, the atoms of `F j` are, up to null sets, the `2 ^ j.toNat` sets on which the
first `j.toNat` bits take a prescribed value (`TauCeti.IsPaleyWalshFiltration.isAtom_trim_iff`).
In the other direction the bits label the children: a first child is chosen for every atom of every
level, and the bit `r n` is `true` on the first children of the atoms of `F n`. The sets where the
first `n` bits take a prescribed value are then atoms of `F n` of measure `2⁻ⁿ`, which makes the
bits independent and fair.

A martingale on a cover for a Paley–Walsh filtration has integrable levels, so it is a Paley–Walsh
process: its increments are signs times functions of the earlier signs
(`TauCeti.MartingaleOnCover.exists_ae_eq_paleyWalshProcess`). By the characterization this applies
to every filtration that starts trivially and splits each atom into two equal children.

## Main results

* `TauCeti.IsPaleyWalshFiltration.isAtom_trim_iff`,
  `TauCeti.IsPaleyWalshFiltration.measure_eq_of_isAtom_trim`: the atoms of a level and their mass.
* `TauCeti.IsPaleyWalshFiltration.exists_isAtom_trim_add_one`: each atom splits into two atoms of
  the next level, of equal measure.
* `TauCeti.exists_isPaleyWalshFiltration_iff`: the characterization by atom splitting.
* `TauCeti.MartingaleOnCover.exists_ae_eq_paleyWalshProcess`: the Paley–Walsh representation of
  martingales on a cover.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, 3.1.8–3.1.10, pp. 168–170.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℤ m}

namespace IsPaleyWalshFiltration

variable {r : ℕ → Ω → Bool}

/-- The atoms of the level `F j` of a Paley–Walsh filtration are the sets of `F j` that agree almost
everywhere with a set on which the first `j.toNat` bits take a prescribed value. -/
theorem isAtom_trim_iff (hF : IsPaleyWalshFiltration μ F r) {j : ℤ} {A : Set Ω} :
    (μ.trim (F.le j)).IsAtom A ↔
      MeasurableSet[F j] A ∧ ∃ e : Fin j.toNat → Bool, A =ᵐ[μ] bitPrefix r j.toNat ⁻¹' {e} := by
  have := hF.iIndepFun.isProbabilityMeasure
  refine (Measure.isAtom_trim_iff_exists_ae_eq_preimage_singleton (F.le j)
    (X := bitPrefix r j.toNat) (fun s hs ↦ ?_)
    fun e ↦ hF.exists_ae_eq_of_comap j _ ⟨{e}, measurableSet_singleton e, rfl⟩).trans
    (and_congr_right fun _ ↦ and_iff_right_of_imp ?_)
  · obtain ⟨_, ⟨S, -, rfl⟩, hS⟩ := hF.exists_ae_eq_comap j s hs
    exact ⟨S, hS⟩
  · rintro ⟨e, he⟩
    rw [measure_congr he, (iIndepFun_and_measure_preimage_singleton_iff
      hF.measurable).1 ⟨hF.iIndepFun, hF.measure_preimage_singleton⟩]
    exact pow_ne_zero _ (by simp)

/-- Every atom of the level `F j` of a Paley–Walsh filtration has measure `2⁻¹ ^ j.toNat`. -/
theorem measure_eq_of_isAtom_trim (hF : IsPaleyWalshFiltration μ F r) {j : ℤ} {A : Set Ω}
    (hA : (μ.trim (F.le j)).IsAtom A) : μ A = 2⁻¹ ^ j.toNat := by
  obtain ⟨-, e, he⟩ := hF.isAtom_trim_iff.1 hA
  rw [measure_congr he, (iIndepFun_and_measure_preimage_singleton_iff
    hF.measurable).1 ⟨hF.iIndepFun, hF.measure_preimage_singleton⟩]

/-- Each atom of the level `F n` of a Paley–Walsh filtration is the disjoint union of two atoms of
the level `F (n + 1)` of equal measure. -/
theorem exists_isAtom_trim_add_one (hF : IsPaleyWalshFiltration μ F r) (n : ℕ) {A : Set Ω}
    (hA : (μ.trim (F.le n)).IsAtom A) :
    ∃ B ⊆ A, (μ.trim (F.le (n + 1))).IsAtom B ∧ (μ.trim (F.le (n + 1))).IsAtom (A \ B) ∧
      μ B = μ (A \ B) := by
  have hAe := hF.isAtom_trim_iff.1 hA
  have hof := hF.exists_ae_eq_of_comap (n + 1)
  have hatom (D : Set Ω) := (hF.isAtom_trim_iff (j := n + 1) (A := D)).2
  rw [Int.toNat_natCast] at hAe
  rw [Int.toNat_natCast_add_one] at hof hatom
  obtain ⟨hAm, e, he⟩ := hAe
  -- `B` is the part of `A` on which the next bit is `true`, up to a null set.
  obtain ⟨C, hC, hCe⟩ := hof (bitPrefix r (n + 1) ⁻¹' {Fin.snoc e true})
    ⟨_, measurableSet_singleton _, rfl⟩
  have hB : (A ∩ C : Set Ω) =ᵐ[μ] bitPrefix r (n + 1) ⁻¹' {Fin.snoc e true} :=
    (he.inter hCe.symm).trans <| .of_eq <| inter_eq_right.2 <| by
      rw [bitPrefix_preimage_singleton_eq_union r n e]
      exact subset_union_left
  have hB' : (A \ (A ∩ C) : Set Ω) =ᵐ[μ] bitPrefix r (n + 1) ⁻¹' {Fin.snoc e false} :=
    (he.diff hB).trans <| .of_eq <| by
      rw [bitPrefix_preimage_singleton_eq_union r n e]
      exact (disjoint_bitPrefix_preimage_snoc r n e).sup_sdiff_cancel_left
  have hAm' : MeasurableSet[F (n + 1)] A := F.mono (by omega) _ hAm
  have h₁ := hatom (A ∩ C) ⟨hAm'.inter hC, _, hB⟩
  have h₂ := hatom (A \ (A ∩ C)) ⟨hAm'.diff (hAm'.inter hC), _, hB'⟩
  exact ⟨A ∩ C, inter_subset_left, h₁, h₂,
    (hF.measure_eq_of_isAtom_trim h₁).trans (hF.measure_eq_of_isAtom_trim h₂).symm⟩

end IsPaleyWalshFiltration

section SplitBit

open Classical in
/-- The bits labelling the children of the atoms, when `c n A` is the first child of the atom `A` of
level `n`: the bit `n` of a point says whether the point lies in the first child of the set of
points with the same bits before `n`. -/
private noncomputable def splitBit (c : ℕ → Set Ω → Set Ω) (n : ℕ) (ω : Ω) : Bool :=
  decide (ω ∈ c n {x | ∀ i : Fin n, splitBit c i x = splitBit c i ω})
termination_by n
decreasing_by all_goals exact i.isLt

/-- The children of a set of points with prescribed first `n` bits are the first child and its
complement in that set. -/
private theorem bitPrefix_splitBit_preimage_snoc (c : ℕ → Set Ω → Set Ω) {n : ℕ} {e : Fin n → Bool}
    (hc : c n (bitPrefix (splitBit c) n ⁻¹' {e}) ⊆ bitPrefix (splitBit c) n ⁻¹' {e}) :
    bitPrefix (splitBit c) (n + 1) ⁻¹' {Fin.snoc e true} =
        c n (bitPrefix (splitBit c) n ⁻¹' {e}) ∧
      bitPrefix (splitBit c) (n + 1) ⁻¹' {Fin.snoc e false} =
        bitPrefix (splitBit c) n ⁻¹' {e} \ c n (bitPrefix (splitBit c) n ⁻¹' {e}) := by
  have hbit (ω : Ω) (hω : bitPrefix (splitBit c) n ω = e) :
      splitBit c n ω = true ↔ ω ∈ c n (bitPrefix (splitBit c) n ⁻¹' {e}) := by
    classical
    rw [splitBit, decide_eq_true_iff, ← hω, bitPrefix_preimage_singleton]
    simp only [bitPrefix_apply]
  have hmem (ω : Ω) (b : Bool) : ω ∈ bitPrefix (splitBit c) (n + 1) ⁻¹' {Fin.snoc e b} ↔
      bitPrefix (splitBit c) n ω = e ∧ splitBit c n ω = b := by
    rw [mem_preimage, mem_singleton_iff, bitPrefix_succ, Fin.snoc_inj]
  constructor <;> ext ω <;> rw [hmem]
  · exact ⟨fun h ↦ (hbit ω h.1).1 h.2, fun h ↦ ⟨hc h, (hbit ω (hc h)).2 h⟩⟩
  · rw [mem_sdiff, mem_preimage, mem_singleton_iff]
    exact and_congr_right fun hω ↦ by rw [← hbit ω hω, Bool.not_eq_true]

variable [IsProbabilityMeasure μ]

/-- If `F 0` is trivial and `c n A` and its complement in `A` are atoms of `F (n + 1)` of equal
measure for every atom `A` of `F n`, then the points with prescribed first `n` bits form an atom of
`F n` of measure `2⁻¹ ^ n`. -/
private theorem isAtom_trim_bitPrefix_splitBit
    (h0 : ∀ s, MeasurableSet[F 0] s → μ s = 0 ∨ μ s = 1) {c : ℕ → Set Ω → Set Ω}
    (hc : ∀ (n : ℕ) (A : Set Ω), (μ.trim (F.le n)).IsAtom A → c n A ⊆ A ∧
      (μ.trim (F.le (n + 1))).IsAtom (c n A) ∧ (μ.trim (F.le (n + 1))).IsAtom (A \ c n A) ∧
      μ (c n A) = μ (A \ c n A)) (n : ℕ) (e : Fin n → Bool) :
    (μ.trim (F.le n)).IsAtom (bitPrefix (splitBit c) n ⁻¹' {e}) ∧
      μ (bitPrefix (splitBit c) n ⁻¹' {e}) = 2⁻¹ ^ n := by
  induction n with
  | zero =>
    have huniv : bitPrefix (splitBit c) 0 ⁻¹' {e} = univ :=
      eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
    rw [huniv, Measure.isAtom_trim_iff, Nat.cast_zero, measure_univ]
    exact ⟨⟨.univ, one_pos, fun t _ ht ↦ h0 t ht⟩, (pow_zero _).symm⟩
  | succ n ih =>
    obtain ⟨hA, hμ⟩ := ih (Fin.init e)
    obtain ⟨hsub, hB, hB', heq⟩ := hc n _ hA
    have hhalf : μ (c n (bitPrefix (splitBit c) n ⁻¹' {Fin.init e})) = 2⁻¹ ^ (n + 1) := by
      have hadd := measure_inter_add_sdiff (μ := μ) (bitPrefix (splitBit c) n ⁻¹' {Fin.init e})
        (F.le _ _ hB.measurableSet)
      rw [inter_eq_right.2 hsub, ← heq, hμ, ← two_mul] at hadd
      rw [pow_succ, ← div_eq_mul_inv]
      exact (ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top).2 hadd
    obtain ⟨htrue, hfalse⟩ := bitPrefix_splitBit_preimage_snoc c hsub
    rw [← Fin.snoc_init_self e, Nat.cast_add_one]
    cases e (Fin.last n)
    · rw [hfalse]
      exact ⟨hB', heq.symm.trans hhalf⟩
    · rw [htrue]
      exact ⟨hB, hhalf⟩

/-- **Paley–Walsh filtrations split every atom into two equal children.** On a probability space, a
filtration is a Paley–Walsh filtration, for some sequence of independent fair bits, exactly when
its level at time zero is trivial up to null sets and, for every `n`, each atom of the level `F n`
is the disjoint union of two atoms of the level `F (n + 1)` of equal measure. -/
theorem exists_isPaleyWalshFiltration_iff :
    (∃ r, IsPaleyWalshFiltration μ F r) ↔
      (∀ s, MeasurableSet[F 0] s → μ s = 0 ∨ μ s = 1) ∧
        ∀ (n : ℕ) (A : Set Ω), (μ.trim (F.le n)).IsAtom A →
          ∃ B ⊆ A, (μ.trim (F.le (n + 1))).IsAtom B ∧ (μ.trim (F.le (n + 1))).IsAtom (A \ B) ∧
            μ B = μ (A \ B) := by
  constructor
  · rintro ⟨r, hF⟩
    refine ⟨fun s hs ↦ ?_, fun n A ↦ hF.exists_isAtom_trim_add_one n⟩
    have h := hF.exists_ae_eq_comap 0 s hs
    rw [Int.toNat_zero] at h
    -- There is only one empty word, so a set determined by no bits is empty or everything.
    obtain ⟨_, ⟨S, -, rfl⟩, hS⟩ := h
    rw [measure_congr hS]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · simp [Subsingleton.eq_univ_of_nonempty hne]
  · rintro ⟨h0, hsplit⟩
    choose! c hc using hsplit
    have hcell := isAtom_trim_bitPrefix_splitBit h0 hc
    have hbits (n : ℕ) : Measurable[F n] (bitPrefix (splitBit c) n) :=
      @measurable_to_countable' _ _ _ _ (F n) _ fun e ↦ (hcell n e).1.measurableSet
    have hr (i : ℕ) : Measurable (splitBit c i) := by
      simpa [Function.comp_def] using
        (measurable_pi_apply (Fin.last i)).comp ((hbits (i + 1)).mono (F.le _) le_rfl)
    obtain ⟨hind, hfair⟩ := (iIndepFun_and_measure_preimage_singleton_iff hr).2
      fun n e ↦ (hcell n e).2
    refine ⟨splitBit c, hr, hind, hfair, fun j s hs ↦ ?_, ?_⟩
    · -- The atoms of the level `F j.toNat` cover the space, so they determine its sets.
      have hs' : MeasurableSet[F j.toNat] s := F.mono (Int.self_le_toNat j) _ hs
      obtain ⟨S, hS⟩ := exists_ae_eq_preimage_of_forall_isAtom (μ := μ.trim (F.le j.toNat))
        (X := bitPrefix (splitBit c) j.toNat) (fun e _ ↦ (hcell j.toNat e).1) hs'.nullMeasurableSet
      exact ⟨_, ⟨S, .of_discrete, rfl⟩, Filter.eventuallyEqSet_iff.2 <|
        ae_of_ae_trim (F.le _) (Filter.eventuallyEqSet_iff.1 hS)⟩
    · rintro j _ ⟨S, hS, rfl⟩
      have hj : Measurable[F j] (bitPrefix (splitBit c) j.toNat) := by
        rcases le_total 0 j with hj | hj
        · have h := hbits j.toNat
          rwa [Int.toNat_of_nonneg hj] at h
        · rw [Int.toNat_of_nonpos hj]
          exact @measurable_const' _ _ _ (F j) _ fun _ _ ↦ Subsingleton.elim _ _
      exact ⟨_, hj hS, .rfl⟩

end SplitBit

/-- **Paley–Walsh representation of martingales on a cover.** Every martingale on a cover for a
Paley–Walsh filtration driven by the bits `r` is, up to null sets, a Paley–Walsh process. No
integrability is assumed: each level of the filtration is generated by finitely many atoms up to
null sets, so the levels of the martingale are integrable. -/
theorem MartingaleOnCover.exists_ae_eq_paleyWalshProcess {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {r : ℕ → Ω → Bool} {f : ℤ → Ω → E}
    (hf : MartingaleOnCover f F μ) (hF : IsPaleyWalshFiltration μ F r) :
    ∃ (x : E) (v : (n : ℕ) → (Fin n → Bool) → E), ∀ j, f j =ᵐ[μ] paleyWalshProcess r x v j :=
  have := hF.iIndepFun.isProbabilityMeasure
  hF.exists_ae_eq_paleyWalshProcess <| (martingaleOnCover_iff fun j ↦
    (hf.sigmaIntegrable le_rfl).integrable_of_dyadicLevel (hF.dyadicLevel j)).1 hf

end TauCeti
