/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Data.Finset.Basic

/-!
# The probability that independent draws all miss a set

If a set `s` has mass at least `m` under a probability measure `μ`, then `n` independent draws from
`μ` all miss `s` with probability `μ sᶜ ^ n ≤ (1 - m) ^ n ≤ exp (-(n m))`. Summed over the members
of a finite cover, this is the union bound behind covering and coupon-collector estimates for
samples. The bounds hold for every real `m`, and for the zero measure as well.

Applied to the symmetric differences of finitely many sets, the union bound gives a sample that hits
all of them, and so tells the sets apart.

## Main results

* `MeasureTheory.measure_compl_pow_le_exp_neg`: `μ sᶜ ^ n ≤ exp (-(n m))`.
* `MeasureTheory.measure_pi_univ_pi_compl_le_exp_neg`: the same bound for the event that all
  coordinates of a point of the product space `Measure.pi fun _ ↦ μ` lie outside `s`.
* `MeasureTheory.exists_forall_ne_exists_mem_symmDiff`: `N` sets whose symmetric differences have
  mass at least `ε > 0` are told apart by some sample of `n > 2 * log N / ε` points.
-/

public section

open scoped symmDiff Finset

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {s : Set Ω}
  {m : ℝ}

/-- If a null-measurable set `s` has mass at least `m` under a probability (or zero) measure `μ`,
then the `n`-th power of the mass of its complement is at most `exp (-(n m))`. -/
theorem measure_compl_pow_le_exp_neg (hs : NullMeasurableSet s μ) (h : ENNReal.ofReal m ≤ μ s)
    (n : ℕ) : μ sᶜ ^ n ≤ ENNReal.ofReal (Real.exp (-(n * m))) := by
  have hle : μ sᶜ ≤ ENNReal.ofReal (Real.exp (-m)) := by
    rw [measure_compl₀ hs (measure_ne_top μ s), tsub_le_iff_right]
    calc μ Set.univ ≤ ENNReal.ofReal 1 := by simpa using prob_le_one
      _ ≤ ENNReal.ofReal (Real.exp (-m) + m) :=
        ENNReal.ofReal_le_ofReal (by linarith [Real.one_sub_le_exp_neg m])
      _ ≤ ENNReal.ofReal (Real.exp (-m)) + μ s := ENNReal.ofReal_add_le.trans (by gcongr)
  calc μ sᶜ ^ n ≤ ENNReal.ofReal (Real.exp (-m)) ^ n := pow_le_pow_left hle n
    _ = ENNReal.ofReal (Real.exp (-(n * m))) := by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul, mul_neg]

/-- **Independent draws miss a set of mass `m` with exponentially small probability.** If a
null-measurable set `s` has mass at least `m` under a probability (or zero) measure `μ`, then under
the product measure `Measure.pi fun _ : ι ↦ μ` all coordinates lie outside `s` with probability at
most `exp (-(Fintype.card ι * m))`. -/
theorem measure_pi_univ_pi_compl_le_exp_neg {ι : Type*} [Fintype ι] (hs : NullMeasurableSet s μ)
    (h : ENNReal.ofReal m ≤ μ s) :
    Measure.pi (fun _ : ι ↦ μ) (Set.univ.pi fun _ ↦ sᶜ) ≤
      ENNReal.ofReal (Real.exp (-(Fintype.card ι * m))) := by
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ]
  exact measure_compl_pow_le_exp_neg hs h _

/-- **A sample that tells sets apart.** Let `ν` be a probability measure and `G` a finite family of
sets whose pairwise symmetric differences are null-measurable, with `ν (A ∆ B) ≥ ε` for all
`A ≠ B` in `G`. If `2 * log #G < ε * n`, then there are `n` points such that every two different
members of `G` differ at one of them. -/
theorem exists_forall_ne_exists_mem_symmDiff {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {G : Finset (Set X)} {ε : ℝ}
    (hm : (G : Set (Set X)).Pairwise fun A B ↦ NullMeasurableSet (A ∆ B) ν)
    (hsep : (G : Set (Set X)).Pairwise fun A B ↦ ε ≤ ν.real (A ∆ B)) {n : ℕ}
    (hn : 2 * Real.log #G < ε * n) :
    ∃ x : Fin n → X, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → ∃ i, x i ∈ A ∆ B := by
  by_contra! hcon
  -- The samples that miss the symmetric difference of `A` and `B`.
  let bad (p : Set X × Set X) : Set (Fin n → X) := Set.univ.pi fun _ ↦ (p.1 ∆ p.2)ᶜ
  have hbad (p) (hp : p ∈ G.offDiag) :
      (Measure.pi fun _ : Fin n ↦ ν).real (bad p) ≤ Real.exp (-(ε * n)) := by
    obtain ⟨hA, hB, hAB⟩ := Finset.mem_offDiag.1 hp
    have h := measure_pi_univ_pi_compl_le_exp_neg (ι := Fin n) (hm hA hB hAB)
      (ENNReal.ofReal_le_of_le_toReal (hsep hA hB hAB))
    rw [Fintype.card_fin, mul_comm] at h
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h
  have huniv : (Set.univ : Set (Fin n → X)) ⊆ ⋃ p ∈ G.offDiag, bad p := fun x _ ↦ by
    obtain ⟨A, hA, B, hB, hAB, hx⟩ := hcon x
    exact Set.mem_biUnion (x := (A, B)) (Finset.mem_offDiag.2 ⟨hA, hB, hAB⟩) fun i _ ↦ hx i
  have h1 := ((measureReal_mono huniv (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans (Finset.sum_le_card_nsmul _ _ _ hbad)
  rw [probReal_univ, nsmul_eq_mul] at h1
  have h2 : (#G.offDiag : ℝ) ≤ (#G : ℝ) ^ 2 := by exact_mod_cast Finset.card_offDiag_le_sq G
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  have hG : (0 : ℝ) < #G := by
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 ↦ ?_)
    norm_num [h0] at h3
  rw [← Real.exp_log hG, ← Real.exp_natCast_mul, ← Real.exp_add, Real.one_le_exp_iff] at h3
  push_cast at h3
  linarith

end MeasureTheory
