/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Copula.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# The lower Fréchet-Hoeffding bound is a copula only in dimension at most two

The lower Fréchet-Hoeffding bound `W(u) = max (∑ i, u i - (d - 1)) 0` bounds the distribution
function of every copula from below on the cube `[0, 1]^d`. This file shows that `W` is itself
the distribution function of a copula exactly when `d ≤ 2`.

For `d ≤ 1` the comonotone copula does it. For `d = 2` it is the countermonotone law of two
uniform laws, the joint law of `U` and `1 - U`, carried to the index type by a bijection with
`Fin 2`. For `d ≥ 3` there is no such copula: pick three distinct coordinates and let `E k` be the
event that coordinate `k` is at most `1 / 2`. Each `E k` has probability `1 / 2`, while `W`
vanishes at the point with two coordinates `1 / 2` and the others `1`, so the events are pairwise
almost disjoint and their union would have probability `3 / 2`.

## Main statements

* `TauCeti.exists_isCopula_forall_measureReal_Iic_eq_frechetLower`: for `d ≤ 2` some copula
  has distribution function `W` on the cube;
* `TauCeti.IsCopula.exists_measureReal_Iic_ne_frechetLower`: for `d ≥ 3` the distribution
  function of every copula differs from `W` somewhere on the cube;
* `TauCeti.exists_isCopula_eq_frechetLower_iff`: the two together.

## References

* P. Embrechts, F. Lindskog and A. McNeil, *Modelling dependence with copulas and applications
  to risk management*, preprint, ETH Zürich, 10 September 2001
  (people.math.ethz.ch/~embrecht/ftp/copchapter.pdf), Ex 2.2, p. 5, for `d ≥ 3`.
* P. Embrechts, A. McNeil and D. Straumann, *Correlation and dependency in risk management:
  properties and pitfalls*, preprint, ETH Zürich, November 1998
  (people.math.ethz.ch/~embrecht/ftp/pitfalls.pdf), p. 13, for `d = 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- In dimension at most one the comonotone copula has distribution function `W` on the cube. -/
private theorem exists_isCopula_forall_measureReal_Iic_eq_frechetLower_of_card_le_one
    (hι : Fintype.card ι ≤ 1) :
    ∃ C : Measure (ι → ℝ), IsCopula C ∧
      ∀ u ∈ Icc (0 : ι → ℝ) 1, C.real (Iic u) = frechetLower u := by
  refine ⟨comonotoneLaw fun _ : ι ↦ volume.restrict (Icc (0 : ℝ) 1),
    isCopula_comonotoneLaw_uniform, fun u hu ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hι with h0 | h1
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    have hu : Iic u = univ := eq_univ_of_forall fun y i ↦ isEmptyElim i
    rw [hu, probReal_univ, frechetLower_def, h0]
    simp
  · have : Unique ι := (Fintype.card_eq_one_iff_nonempty_unique.1 h1).some
    have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        cdf (volume.restrict (Icc (0 : ℝ) 1)) (u i)) = u default := by
      simp only [Finset.univ_unique, Finset.inf'_singleton]
      exact Probability.cdf_volume_restrict_Icc_zero_one ⟨hu.1 _, hu.2 _⟩
    rw [measureReal_comonotoneLaw_Iic, hinf, frechetLower_def, h1]
    simpa using hu.1 default

/-- In dimension two the countermonotone law of two uniform laws, carried to `ι` by a bijection
with `Fin 2`, is a copula with distribution function `W` on the cube. -/
private theorem exists_isCopula_forall_measureReal_Iic_eq_frechetLower_of_card_eq_two
    (hι : Fintype.card ι = 2) :
    ∃ C : Measure (ι → ℝ), IsCopula C ∧
      ∀ u ∈ Icc (0 : ι → ℝ) 1, C.real (Iic u) = frechetLower u := by
  let e : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hι
  set U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hf : Measurable fun (y : Fin 2 → ℝ) (i : ι) ↦ y (e i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
  have hmargin : ∀ j : Fin 2, (U.countermonotoneLaw U).map (fun y ↦ y j) = U :=
    Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  refine ⟨(U.countermonotoneLaw U).map fun y i ↦ y (e i),
    isCopula_iff.2 ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance,
      fun i ↦ ?_⟩, fun u hu ↦ ?_⟩
  · rw [Measure.map_map (measurable_pi_apply i) hf, Function.comp_def]
    exact hmargin (e i)
  · have hpre : (fun (y : Fin 2 → ℝ) (i : ι) ↦ y (e i)) ⁻¹' Iic u = Iic (u ∘ e.symm) := by
      ext y
      simp only [mem_preimage, mem_Iic, Pi.le_def, Function.comp_apply]
      exact ⟨fun h j ↦ by simpa using h (e.symm j), fun h i ↦ by simpa using h (e i)⟩
    have hcdf (j : Fin 2) : cdf U (u (e.symm j)) = u (e.symm j) :=
      Probability.cdf_volume_restrict_Icc_zero_one ⟨hu.1 _, hu.2 _⟩
    rw [map_measureReal_apply hf measurableSet_Iic, hpre,
      Measure.measureReal_countermonotoneLaw_Iic, frechetLower_def, hι, ← e.symm.sum_comp,
      Fin.sum_univ_two]
    simp only [Function.comp_apply, hcdf]
    norm_num

/-- **The lower Fréchet-Hoeffding bound is a copula in dimension at most two.** If `ι` has at
most two elements, some copula `C` on `ι → ℝ` has distribution function `W` on the cube
`[0, 1]^ι`. -/
theorem exists_isCopula_forall_measureReal_Iic_eq_frechetLower (hι : Fintype.card ι ≤ 2) :
    ∃ C : Measure (ι → ℝ), IsCopula C ∧
      ∀ u ∈ Icc (0 : ι → ℝ) 1, C.real (Iic u) = frechetLower u := by
  rcases Nat.lt_or_eq_of_le hι with h | h
  · exact exists_isCopula_forall_measureReal_Iic_eq_frechetLower_of_card_le_one
      (Nat.lt_succ_iff.1 h)
  · exact exists_isCopula_forall_measureReal_Iic_eq_frechetLower_of_card_eq_two h

/-- If the distribution function of a copula `C` equals `W` on the cube, then for distinct
coordinates `i` and `j` the events that coordinates `i` and `j` are at most `1 / 2` are almost
disjoint under `C`: `W` vanishes at the point with coordinates `1 / 2` at `i` and `j` and `1`
elsewhere, and `C` is carried by the cube. -/
private theorem IsCopula.measure_eval_le_half_inter_eq_zero {C : Measure (ι → ℝ)}
    (hC : IsCopula C) {i j : ι} (hij : i ≠ j)
    (hW : ∀ u ∈ Icc (0 : ι → ℝ) 1, C.real (Iic u) = frechetLower u) :
    C ({u | u i ≤ 1 / 2} ∩ {u | u j ≤ 1 / 2}) = 0 := by
  classical
  have := hC.isProbabilityMeasure
  set p : ι → ℝ := 1 - (Pi.single i (1 / 2) + Pi.single j (1 / 2)) with hp_def
  have hp (k : ι) : p k = if k = i then 1 / 2 else if k = j then 1 / 2 else 1 := by
    rcases eq_or_ne k i with rfl | hki
    · simp [hp_def, hij]
      norm_num
    rcases eq_or_ne k j with rfl | hkj
    · simp [hp_def, hki]
      norm_num
    simp [hp_def, hki, hkj]
  have hpIcc : p ∈ Icc (0 : ι → ℝ) 1 := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> rw [hp k] <;> split_ifs <;> norm_num
  have hWp : frechetLower p = 0 := by
    simp [frechetLower_def, hp_def, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    norm_num
  have hsub : {u : ι → ℝ | u i ≤ 1 / 2} ∩ {u | u j ≤ 1 / 2} ∩ Icc 0 1 ⊆ Iic p := by
    rintro u ⟨⟨hui, huj⟩, -, hu1⟩ k
    rw [hp k]
    split_ifs with hki hkj
    · exact hki ▸ hui
    · exact hkj ▸ huj
    · exact hu1 k
  rw [← measure_inter_conull (ae_iff.1 hC.ae_mem_Icc)]
  refine measure_mono_null hsub ?_
  rw [← measureReal_eq_zero_iff, hW p hpIcc, hWp]

/-- **The lower Fréchet-Hoeffding bound is not a copula in dimension at least three.** If `ι`
has at least three elements, the distribution function of every copula `C` on `ι → ℝ` differs
from `W` at some point of the cube `[0, 1]^ι`. -/
theorem IsCopula.exists_measureReal_Iic_ne_frechetLower {C : Measure (ι → ℝ)} (hC : IsCopula C)
    (hι : 2 < Fintype.card ι) : ∃ u ∈ Icc (0 : ι → ℝ) 1, C.real (Iic u) ≠ frechetLower u := by
  by_contra! hW
  have := hC.isProbabilityMeasure
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 hι
  set E : ι → Set (ι → ℝ) := fun k ↦ {u | u k ≤ 1 / 2}
  have hE (k : ι) : C.real (E k) = 1 / 2 :=
    hC.measureReal_eval_le k ⟨by norm_num, by norm_num⟩
  have hmeas (k : ι) : NullMeasurableSet (E k) C :=
    (measurableSet_le (measurable_pi_apply k) measurable_const).nullMeasurableSet
  have hnull {k l : ι} (hkl : k ≠ l) : C (E k ∩ E l) = 0 :=
    hC.measure_eval_le_half_inter_eq_zero hkl hW
  have hunion : C.real (E a ∪ E b ∪ E c) = 1 / 2 + 1 / 2 + 1 / 2 := by
    have hdisj : AEDisjoint C (E a ∪ E b) (E c) := by
      rw [AEDisjoint, union_inter_distrib_right]
      exact measure_union_null (hnull hac) (hnull hbc)
    rw [measureReal_union₀ (hmeas c) hdisj, measureReal_union₀ (hmeas b) (hnull hab), hE, hE, hE]
  linarith [measureReal_le_one (μ := C) (s := E a ∪ E b ∪ E c)]

/-- **The lower Fréchet-Hoeffding bound is a copula exactly in dimension at most two.** Some
copula `C` on `ι → ℝ` has distribution function `W` on the cube `[0, 1]^ι` if and only if `ι` has
at most two elements. -/
theorem exists_isCopula_eq_frechetLower_iff :
    (∃ C : Measure (ι → ℝ), IsCopula C ∧
      ∀ u ∈ Icc (0 : ι → ℝ) 1, C.real (Iic u) = frechetLower u) ↔ Fintype.card ι ≤ 2 := by
  refine ⟨fun ⟨C, hC, hW⟩ ↦ not_lt.1 fun hι ↦ ?_,
    exists_isCopula_forall_measureReal_Iic_eq_frechetLower⟩
  obtain ⟨u, hu, hne⟩ := hC.exists_measureReal_Iic_ne_frechetLower hι
  exact hne (hW u hu)

end TauCeti
