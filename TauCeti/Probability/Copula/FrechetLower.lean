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
`Fin 2`. For `d ≥ 3` no measure at all, copula or not, has distribution function `W` on the cube:
pick three distinct coordinates and let `E k` be the orthant below the point with coordinate `k`
equal to `1 / 2` and the others `1`. Each `E k` has mass `W = 1 / 2`, the pairwise intersections
are orthants on which `W` vanishes, and all three lie in the orthant below `1`, of mass `1`; so
`3 / 2 ≤ 1`.

## Main statements

* `TauCeti.exists_isCopula_forall_measureReal_Iic_eq_frechetLower`: for `d ≤ 2` some copula
  has distribution function `W` on the cube;
* `MeasureTheory.Measure.exists_measureReal_Iic_ne_frechetLower`: for `d ≥ 3` the distribution
  function of every measure on `ι → ℝ` differs from `W` somewhere on the cube;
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
  have hf : Measurable fun (y : Fin 2 → ℝ) (i : ι) ↦ y (e i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
  have hC : IsCopula (U.countermonotoneLaw U) := isCopula_countermonotoneLaw_uniform
  refine ⟨(U.countermonotoneLaw U).map fun y i ↦ y (e i),
    isCopula_iff.2 ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance,
      fun i ↦ ?_⟩, fun u hu ↦ ?_⟩
  · rw [Measure.map_map (measurable_pi_apply i) hf, Function.comp_def]
    exact hC.map_eval (e i)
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

/-- **The lower Fréchet-Hoeffding bound is not a distribution function in dimension at least
three.** If `ι` has at least three elements, the distribution function of every measure `ν` on
`ι → ℝ`, copula or not, differs from `W` at some point of the cube `[0, 1]^ι`. -/
theorem _root_.MeasureTheory.Measure.exists_measureReal_Iic_ne_frechetLower
    (ν : Measure (ι → ℝ)) (hι : 2 < Fintype.card ι) :
    ∃ u ∈ Icc (0 : ι → ℝ) 1, ν.real (Iic u) ≠ frechetLower u := by
  classical
  by_contra! hW
  -- `p s` is the point of the cube with coordinates `1 / 2` on `s` and `1` elsewhere.
  set p : Finset ι → ι → ℝ := fun s k ↦ if k ∈ s then 1 / 2 else 1 with hp
  have hpIcc (s : Finset ι) : p s ∈ Icc 0 1 := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> simp only [hp] <;> split_ifs <;> norm_num
  have hWp (s : Finset ι) : ν.real (Iic (p s)) = max (1 - (s.card : ℝ) / 2) 0 := by
    rw [hW _ (hpIcc s), frechetLower_def]
    congr 1
    have h (k : ι) : p s k = 1 - if k ∈ s then 1 / 2 else 0 := by split_ifs <;> norm_num [hp, *]
    simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hinter (s t : Finset ι) : Iic (p s) ∩ Iic (p t) = Iic (p (s ∪ t)) := by
    rw [Iic_inter_Iic]
    congr 1
    ext k
    by_cases hs : k ∈ s <;> by_cases ht : k ∈ t <;> norm_num [hp, hs, ht]
  have hsub (s : Finset ι) : Iic (p s) ⊆ Iic (p ∅) :=
    Iic_subset_Iic.2 fun k ↦ by by_cases hk : k ∈ s <;> norm_num [hp, hk]
  have hfin : ν (Iic (p ∅)) ≠ ⊤ := fun h ↦ by
    simpa [measureReal_def, h] using hWp ∅
  have hfin' (s : Finset ι) : ν (Iic (p s)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (hsub s))
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 hι
  have hnull {k l : ι} (hkl : k ≠ l) : ν (Iic (p {k}) ∩ Iic (p {l})) = 0 := by
    rw [hinter, ← measureReal_eq_zero_iff (hfin' _), hWp,
      Finset.card_union_of_disjoint (Finset.disjoint_singleton.2 hkl)]
    norm_num
  have hdisj : AEDisjoint ν (Iic (p {a}) ∪ Iic (p {b})) (Iic (p {c})) := by
    rw [AEDisjoint, union_inter_distrib_right]
    exact measure_union_null (hnull hac) (hnull hbc)
  have hle := measureReal_mono (union_subset (union_subset (hsub {a}) (hsub {b})) (hsub {c})) hfin
  rw [measureReal_union₀ measurableSet_Iic.nullMeasurableSet hdisj
      (measure_union_ne_top (hfin' _) (hfin' _)) (hfin' _),
    measureReal_union₀ measurableSet_Iic.nullMeasurableSet (hnull hab) (hfin' _) (hfin' _),
    hWp, hWp, hWp, hWp] at hle
  norm_num at hle

/-- **The lower Fréchet-Hoeffding bound is a copula exactly in dimension at most two.** Some
copula `C` on `ι → ℝ` has distribution function `W` on the cube `[0, 1]^ι` if and only if `ι` has
at most two elements. -/
theorem exists_isCopula_eq_frechetLower_iff :
    (∃ C : Measure (ι → ℝ), IsCopula C ∧
      ∀ u ∈ Icc (0 : ι → ℝ) 1, C.real (Iic u) = frechetLower u) ↔ Fintype.card ι ≤ 2 := by
  refine ⟨fun ⟨C, _, hW⟩ ↦ not_lt.1 fun hι ↦ ?_,
    exists_isCopula_forall_measureReal_Iic_eq_frechetLower⟩
  obtain ⟨u, hu, hne⟩ := C.exists_measureReal_Iic_ne_frechetLower hι
  exact hne (hW u hu)

end TauCeti
