/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Quantile
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Copulas and the Fréchet-Hoeffding bounds

A random vector is a probability measure `ν` on `ι → ℝ` for a finite index type `ι`, with the
coordinatewise order, so that `Set.Iic x` is the lower orthant `{y | ∀ i, y i ≤ x i}` and
`ν.real (Set.Iic x)` is the joint distribution function. The `i`-th margin is the image law
`ν.map (fun y ↦ y i)`, with distribution function `ProbabilityTheory.cdf`.

## Main definitions

* `TauCeti.IsCopula`: a probability measure on `ι → ℝ` whose margins are all the
  uniform law on `[0, 1]`;
* `TauCeti.IsCopulaOf`: a copula of a law `ν` in the sense of Sklar's identity;
* `TauCeti.comonotoneLaw`: the joint law of the quantile functions of the laws `μ i`
  read off one uniform variable on the open unit interval;
* `TauCeti.frechetLower`: the lower Fréchet-Hoeffding bound
  `max (∑ i, u i - (d - 1)) 0` with `d = Fintype.card ι`;
* `MeasureTheory.Measure.countermonotoneLaw`: the joint law of the quantiles of `μ₁` and `μ₂` at
  `U` and at `1 - U`, for one uniform variable `U` on the open unit interval.

## Main statements

* `MeasureTheory.Measure.measureReal_Iic_le_cdf_map`,
  `MeasureTheory.Measure.frechetLower_le_measureReal_Iic` and their conjunction
  `MeasureTheory.Measure.frechetHoeffding_bounds`: the Fréchet-Hoeffding bounds
  `W(F(x)) ≤ H(x) ≤ F i (x i)` for every law on `ι → ℝ`;
* `TauCeti.IsCopula.frechetLower_le_measureReal_Iic`: the lower bound `W(u) ≤ C(u)` for a copula
  `C`, at every `u` with all coordinates at most `1`;
* `TauCeti.IsCopulaOf.isProbabilityMeasure`: every measure admitting a copula is a probability
  measure;
* `TauCeti.IsCopula.map_comp` and `MeasureTheory.Measure.measureReal_map_comp_equiv_Iic`:
  reindexing the coordinates keeps a copula a copula, and along a bijection it reindexes the
  joint distribution function;
* `TauCeti.map_eval_comonotoneLaw` and
  `TauCeti.measureReal_comonotoneLaw_Iic`: the comonotone law has joint distribution function
  `x ↦ min_i cdf (μ i) (x i)`, and its `i`-th margin is `μ i` when `μ i` is a probability measure;
* `MeasureTheory.Measure.measureReal_countermonotoneLaw_Iic`: the countermonotone law, the joint
  law of the quantiles of `U` and `1 - U`, has joint distribution function
  `max (cdf μ₁ x₀ + cdf μ₂ x₁ - 1) 0`;
* `MeasureTheory.Measure.map_eval_zero_countermonotoneLaw` and
  `MeasureTheory.Measure.map_eval_one_countermonotoneLaw`: the margins of the countermonotone law
  of probability measures `μ₁` and `μ₂` are `μ₁` and `μ₂`;
* `ProbabilityTheory.HasLaw.measureReal_le_and_le_le_comonotoneLaw` and
  `ProbabilityTheory.HasLaw.measureReal_countermonotoneLaw_le_and_le_le`: the bounds for a pair of
  random variables with laws `μ` and `ν`, whose joint distribution function lies between those of
  the countermonotone and the comonotone law;
* `TauCeti.isCopula_comonotoneLaw_uniform` and `TauCeti.isCopula_countermonotoneLaw_uniform`:
  with uniform margins on `[0, 1]`, the comonotone and countermonotone laws are copulas;
* `TauCeti.frechetHoeffding_attained`: the conjunction of the three attainment
  statements.

## References

* P. Embrechts, F. Lindskog and A. McNeil, *Modelling dependence with copulas and applications
  to risk management*, preprint, ETH Zürich, 10 September 2001
  (people.math.ethz.ch/~embrecht/ftp/copchapter.pdf); published in *Handbook of Heavy Tailed
  Distributions in Finance*, Elsevier, 2003, pp. 329-384, doi:10.1016/B978-044450896-6.50010-8.
  Thm 2.3, p. 5 (preprint), for the bounds for copulas.
* P. Embrechts, A. McNeil and D. Straumann, *Correlation and dependency in risk management:
  properties and pitfalls*, preprint, ETH Zürich, November 1998
  (people.math.ethz.ch/~embrecht/ftp/pitfalls.pdf). (12), p. 13, and Thm 4, p. 24, for the
  bounds for joint laws; Thm 2, p. 14, for the attainment in two coordinates.
* For a related formalization of the bounds for copulas and their attainment by the comonotone
  and (in two coordinates) countermonotone copulas, see R. Coelho, formal-mathfin (Lean 4,
  Apache-2.0), MathFin/Probability/Dependence/Copula.lean; nothing here is taken from it.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {ι : Type*}

/-! ### Definitions and their basic API -/

/-- A **copula**: a probability measure on `ι → ℝ` every margin of which is the uniform law on
`[0, 1]`. For nonempty `ι` the first condition follows from the second; for empty `ι` it makes
the Dirac measure at the unique point the only copula. -/
def IsCopula [_hι : Finite ι] (C : Measure (ι → ℝ)) : Prop :=
  IsProbabilityMeasure C ∧ ∀ i, C.map (fun u ↦ u i) = volume.restrict (Icc (0 : ℝ) 1)

/-- Unfolding lemma for `TauCeti.IsCopula`. -/
theorem isCopula_iff [Finite ι] {C : Measure (ι → ℝ)} :
    IsCopula C ↔
      IsProbabilityMeasure C ∧ ∀ i, C.map (fun u ↦ u i) = volume.restrict (Icc (0 : ℝ) 1) :=
  Iff.rfl

/-- A copula is a probability measure. -/
theorem IsCopula.isProbabilityMeasure [Finite ι] {C : Measure (ι → ℝ)} (hC : IsCopula C) :
    IsProbabilityMeasure C :=
  hC.1

/-- Every margin of a copula is the uniform law on `[0, 1]`. -/
theorem IsCopula.map_eval [Finite ι] {C : Measure (ι → ℝ)} (hC : IsCopula C) (i : ι) :
    C.map (fun u ↦ u i) = volume.restrict (Icc (0 : ℝ) 1) :=
  hC.2 i

/-- Every margin of a copula has the identity as its distribution function on `[0, 1]`. -/
theorem IsCopula.cdf_map_eval [Finite ι] {C : Measure (ι → ℝ)} (hC : IsCopula C) (i : ι) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : cdf (C.map fun u ↦ u i) t = t := by
  rw [hC.map_eval i]
  exact Probability.cdf_volume_restrict_Icc_zero_one ht

/-- Almost every point for a copula has all its coordinates strictly between `0` and `1`. -/
theorem IsCopula.ae_mem_Ioo [Finite ι] {C : Measure (ι → ℝ)} (hC : IsCopula C) :
    ∀ᵐ u ∂C, ∀ i, u i ∈ Ioo (0 : ℝ) 1 := by
  refine ae_all_iff.2 fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable ?_
  rw [hC.map_eval i, ← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

/-- Reindexing the coordinates of a copula along any map `f : ι → ι'` gives a copula: the `i`-th
margin of the image law is the `f i`-th margin of `C`. -/
theorem IsCopula.map_comp [Finite ι] {ι' : Type*} [Finite ι'] {C : Measure (ι' → ℝ)}
    (hC : IsCopula C) (f : ι → ι') : IsCopula (C.map fun y i ↦ y (f i)) := by
  have hf : Measurable fun (y : ι' → ℝ) (i : ι) ↦ y (f i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (f i)
  have := hC.isProbabilityMeasure
  refine isCopula_iff.2
    ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance, fun i ↦ ?_⟩
  rw [Measure.map_map (measurable_pi_apply i) hf, Function.comp_def]
  exact hC.map_eval (f i)

/-- `C` is a **copula of the law** `ν` (Sklar's identity): `C` is a copula and the joint
distribution function of `ν` at `x` is the distribution function of `C` at the vector of
marginal distribution function values `cdf (ν.map (fun y ↦ y i)) (x i)`. -/
def IsCopulaOf [Finite ι] (C ν : Measure (ι → ℝ)) : Prop :=
  IsCopula C ∧ ∀ x : ι → ℝ,
    ν.real (Iic x) = C.real (Iic fun i ↦ cdf (ν.map fun y ↦ y i) (x i))

/-- Unfolding lemma for `TauCeti.IsCopulaOf`. -/
theorem isCopulaOf_iff [Finite ι] {C ν : Measure (ι → ℝ)} :
    IsCopulaOf C ν ↔ IsCopula C ∧ ∀ x : ι → ℝ,
      ν.real (Iic x) = C.real (Iic fun i ↦ cdf (ν.map fun y ↦ y i) (x i)) :=
  Iff.rfl

/-- A copula of a law is a copula. -/
theorem IsCopulaOf.isCopula [Finite ι] {C ν : Measure (ι → ℝ)} (h : IsCopulaOf C ν) :
    IsCopula C :=
  h.1

/-- Sklar's identity for a copula of a law. -/
theorem IsCopulaOf.measureReal_Iic [Finite ι] {C ν : Measure (ι → ℝ)} (h : IsCopulaOf C ν)
    (x : ι → ℝ) :
    ν.real (Iic x) = C.real (Iic fun i ↦ cdf (ν.map fun y ↦ y i) (x i)) :=
  h.2 x

/-- The **comonotone law** of a family of laws `μ i` on `ℝ`: the joint law of the quantile
functions `(μ i).quantile` read off one uniform variable on the open unit interval. For
probability measures `μ i` its margins are the `μ i` (`map_eval_comonotoneLaw`). -/
def comonotoneLaw (μ : ι → Measure ℝ) : Measure (ι → ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map fun t i ↦ (μ i).quantile t

/-- Unfolding lemma for `TauCeti.comonotoneLaw`. -/
theorem comonotoneLaw_def (μ : ι → Measure ℝ) :
    comonotoneLaw μ = (volume.restrict (Ioo (0 : ℝ) 1)).map fun t i ↦ (μ i).quantile t :=
  (rfl)

/-- The comonotone law of any family of laws on `ℝ` is a probability measure, being a
pushforward of the uniform law on the open unit interval. -/
instance isProbabilityMeasure_comonotoneLaw (μ : ι → Measure ℝ) :
    IsProbabilityMeasure (comonotoneLaw μ) := by
  rw [comonotoneLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_eval fun i ↦ (μ i).measurable_quantile).aemeasurable).2 inferInstance

/-- The `i`-th margin of the comonotone law is `μ i`, by inverse transform sampling. -/
@[simp]
theorem map_eval_comonotoneLaw (μ : ι → Measure ℝ) (i : ι) [IsProbabilityMeasure (μ i)] :
    (comonotoneLaw μ).map (fun y ↦ y i) = μ i := by
  rw [comonotoneLaw_def, Measure.map_map (measurable_pi_apply i) (by fun_prop)]
  exact (μ i).map_quantile_volume_Ioo

/-- The comonotone law of the uniform law on `[0, 1]` in each coordinate is a copula. -/
theorem isCopula_comonotoneLaw_uniform [Finite ι] :
    IsCopula (comonotoneLaw fun _ : ι ↦ volume.restrict (Icc (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  exact ⟨inferInstance, fun i ↦ map_eval_comonotoneLaw _ i⟩

/-- The **lower Fréchet-Hoeffding bound** `W(u) = max (∑ i, u i - (d - 1)) 0` with
`d = Fintype.card ι`, computed in `ℝ`. -/
def frechetLower [Fintype ι] (u : ι → ℝ) : ℝ :=
  max (∑ i, u i - ((Fintype.card ι : ℝ) - 1)) 0

/-- Unfolding lemma for `TauCeti.frechetLower`. -/
theorem frechetLower_def [Fintype ι] (u : ι → ℝ) :
    frechetLower u = max (∑ i, u i - ((Fintype.card ι : ℝ) - 1)) 0 :=
  (rfl)

/-- The lower Fréchet-Hoeffding bound is nonnegative. -/
theorem frechetLower_nonneg [Fintype ι] (u : ι → ℝ) : 0 ≤ frechetLower u := by
  rw [frechetLower_def]
  exact le_max_right _ _

/-- The lower Fréchet-Hoeffding bound is monotone in the coordinatewise order. -/
@[gcongr]
theorem frechetLower_mono [Fintype ι] {u v : ι → ℝ} (h : u ≤ v) :
    frechetLower u ≤ frechetLower v := by
  rw [frechetLower_def, frechetLower_def]
  gcongr with i
  exact h i

/-- In two coordinates, `W(u) = max (u 0 + u 1 - 1) 0`. -/
@[simp]
theorem frechetLower_fin_two (u : Fin 2 → ℝ) : frechetLower u = max (u 0 + u 1 - 1) 0 := by
  rw [frechetLower_def, Fin.sum_univ_two, Fintype.card_fin]
  norm_num

/-! ### The Fréchet-Hoeffding bounds -/

/-- **The upper Fréchet-Hoeffding bound.** The outer mass `ν.real (Iic x)` of the orthant below
`x` is at most each marginal distribution function at `x i`. For an arbitrary index type `ι`
this orthant need not be measurable. For a finite `ι` and a probability law `ν`, the left side
is the joint distribution function of `ν` at `x`. -/
theorem _root_.MeasureTheory.Measure.measureReal_Iic_le_cdf_map (ν : Measure (ι → ℝ))
    [IsZeroOrProbabilityMeasure ν] (x : ι → ℝ) (i : ι) :
    ν.real (Iic x) ≤ cdf (ν.map fun y ↦ y i) (x i) := by
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | _
  · exact (measureReal_zero_apply _).trans_le (cdf_nonneg _ _)
  rw [Measure.cdf_map ν _ (measurable_pi_apply i).aemeasurable]
  exact measureReal_mono fun y hy ↦ hy i

/-- Reindexing a law `ν` on `ι' → ℝ` along a bijection `e : ι ≃ ι'` reindexes its joint
distribution function: the image law gives the orthant below `u` the mass that `ν` gives the
orthant below `u ∘ e.symm`. -/
theorem _root_.MeasureTheory.Measure.measureReal_map_comp_equiv_Iic {ι' : Type*}
    (ν : Measure (ι' → ℝ)) (e : ι ≃ ι') (u : ι → ℝ) :
    (ν.map fun y i ↦ y (e i)).real (Iic u) = ν.real (Iic (u ∘ e.symm)) := by
  -- The reindexing map is a measurable equivalence, so the image law needs no measurability of
  -- `Iic u` (which would need a countable `ι`).
  have hE : (fun (y : ι' → ℝ) (i : ι) ↦ y (e i)) =
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).symm := by
    ext y i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
  have hpre : (fun (y : ι' → ℝ) (i : ι) ↦ y (e i)) ⁻¹' Iic u = Iic (u ∘ e.symm) := by
    ext y
    simp only [mem_preimage, mem_Iic, Pi.le_def, Function.comp_apply]
    exact ⟨fun h j ↦ by simpa using h (e.symm j), fun h i ↦ by simpa using h (e i)⟩
  rw [measureReal_def, hE, MeasurableEquiv.map_apply, ← hE, hpre, measureReal_def]

variable [Fintype ι]

/-- **The lower Fréchet-Hoeffding bound.** The joint distribution function of a law on `ι → ℝ`
is at least `W` of the vector of its marginal distribution functions. -/
theorem _root_.MeasureTheory.Measure.frechetLower_le_measureReal_Iic (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] (x : ι → ℝ) :
    frechetLower (fun i ↦ cdf (ν.map fun y ↦ y i) (x i)) ≤ ν.real (Iic x) := by
  rw [frechetLower_def]
  refine max_le ?_ measureReal_nonneg
  have hIic : Iic x = ⋂ i, (fun y : ι → ℝ ↦ y i) ⁻¹' Iic (x i) := by
    ext y
    simp [Pi.le_def]
  simp_rw [Measure.cdf_map ν _ (measurable_pi_apply _).aemeasurable, hIic]
  simpa using ν.sum_measureReal_sub_le_measureReal_iInter fun i ↦
    (measurableSet_Iic.preimage (measurable_pi_apply i)).nullMeasurableSet

/-- **The lower Fréchet-Hoeffding bound for a copula.** The distribution function of a copula is at
least `W` at every point `u` with all coordinates at most `1`, in particular on the cube. -/
theorem IsCopula.frechetLower_le_measureReal_Iic {C : Measure (ι → ℝ)} (hC : IsCopula C)
    {u : ι → ℝ} (hu : u ≤ 1) : frechetLower u ≤ C.real (Iic u) := by
  have := hC.isProbabilityMeasure
  refine (frechetLower_mono fun i ↦ ?_).trans (C.frechetLower_le_measureReal_Iic u)
  rcases le_total 0 (u i) with h | h
  · exact (hC.cdf_map_eval i ⟨h, hu i⟩).ge
  · exact h.trans (cdf_nonneg _ _)

omit [Fintype ι] in
open Filter Topology in
/-- Every measure `ν` on `ι → ℝ` that admits a copula is a probability measure. -/
theorem IsCopulaOf.isProbabilityMeasure [Finite ι] {C ν : Measure (ι → ℝ)}
    (h : IsCopulaOf C ν) : IsProbabilityMeasure ν := by
  have := Fintype.ofFinite ι
  have := h.isCopula.isProbabilityMeasure
  let u : ℕ → ι → ℝ := fun n i ↦ cdf (ν.map fun y ↦ y i) (n : ℝ)
  have hu : ∀ i, Tendsto (fun n ↦ u n i) atTop (𝓝 1) :=
    fun i ↦ (tendsto_cdf_atTop _).comp tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n ↦ ∑ i, u n i - ((Fintype.card ι : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : (∑ _i : ι, (1 : ℝ)) - ((Fintype.card ι : ℝ) - 1) = 1 := by simp
    simpa [h1] using
      (tendsto_finsetSum Finset.univ fun i _ ↦ hu i).sub_const ((Fintype.card ι : ℝ) - 1)
  have hreal : Tendsto (fun n : ℕ ↦ ν.real (Iic (fun _ : ι ↦ (n : ℝ)))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsum tendsto_const_nhds (fun n ↦ ?_)
      (fun n ↦ ?_)
    · rw [h.measureReal_Iic]
      have hlb := h.isCopula.frechetLower_le_measureReal_Iic (u := u n) fun i ↦ cdf_le_one _ _
      rw [frechetLower_def] at hlb
      exact (le_max_left _ _).trans hlb
    · rw [h.measureReal_Iic]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (ν.real (Iic (fun _ : ι ↦ (n : ℝ)))) = ν (Iic (fun _ : ι ↦ (n : ℝ))) := by
    filter_upwards [hreal.eventually (Ioi_mem_nhds zero_lt_one)] with n hn
    exact ENNReal.ofReal_toReal fun htop ↦ by simp [measureReal_def, htop] at hn
  have hto1 : Tendsto (fun n : ℕ ↦ ν (Iic (fun _ : ι ↦ (n : ℝ)))) atTop (𝓝 1) := by
    simpa using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal).congr' hev
  have hunion : (⋃ n : ℕ, Iic (fun _ : ι ↦ (n : ℝ))) = univ := by
    refine eq_univ_of_forall fun y ↦ mem_iUnion.2 ⟨Finset.univ.sup fun i ↦ ⌈y i⌉₊, fun i ↦ ?_⟩
    exact (Nat.le_ceil (y i)).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun j ↦ ⌈y j⌉₊) (Finset.mem_univ i)))
  have hmono : Monotone (fun n : ℕ ↦ Iic (fun _ : ι ↦ (n : ℝ))) :=
    fun _ _ hmn _ hy i ↦ (hy i).trans (Nat.cast_le.2 hmn)
  have htouniv : Tendsto (fun n : ℕ ↦ ν (Iic (fun _ : ι ↦ (n : ℝ)))) atTop (𝓝 (ν univ)) := by
    simpa [Function.comp_def, hunion] using tendsto_measure_iUnion_atTop (μ := ν) hmono
  exact ⟨tendsto_nhds_unique htouniv hto1⟩

/-- **The Fréchet-Hoeffding bounds.** For every law `ν` on `ι → ℝ` with marginal distribution
functions `F i` and every `x`, `W(F(x)) ≤ H(x) ≤ F i (x i)` for each `i`. -/
theorem _root_.MeasureTheory.Measure.frechetHoeffding_bounds (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] (x : ι → ℝ) :
    frechetLower (fun i ↦ cdf (ν.map fun y ↦ y i) (x i)) ≤ ν.real (Iic x) ∧
      ∀ i, ν.real (Iic x) ≤ cdf (ν.map fun y ↦ y i) (x i) :=
  ⟨ν.frechetLower_le_measureReal_Iic x, ν.measureReal_Iic_le_cdf_map x⟩

/-! ### Attainment of the bounds -/

/-- **The comonotone law attains the upper bound.** For nonempty `ι`, the joint distribution
function of the comonotone law of the laws `μ i` is `x ↦ min_i cdf (μ i) (x i)`. Its `i`-th
coordinate has margin `μ i` when `μ i` is a probability measure (`map_eval_comonotoneLaw`). -/
theorem measureReal_comonotoneLaw_Iic [Nonempty ι] (μ : ι → Measure ℝ) (x : ι → ℝ) :
    (comonotoneLaw μ).real (Iic x)
      = Finset.univ.inf' Finset.univ_nonempty fun i ↦ cdf (μ i) (x i) := by
  set m := Finset.univ.inf' Finset.univ_nonempty fun i ↦ cdf (μ i) (x i) with hm_def
  have hm0 : 0 ≤ m := Finset.le_inf' _ _ fun i _ ↦ cdf_nonneg _ _
  have hm1 : m ≤ 1 :=
    (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary ι))).trans (cdf_le_one _ _)
  have hmeas : Measurable fun t i ↦ (μ i).quantile t := by fun_prop
  have hset : (fun t i ↦ (μ i).quantile t) ⁻¹' Iic x ∩ Ioo 0 1 = Ioc 0 m ∩ Ioo 0 1 := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Ioo, and_congr_left_iff,
      Pi.le_def]
    rintro ⟨ht0, ht1⟩
    simp only [Measure.quantile_le_iff _ ht0 ht1, ht0, true_and, hm_def, Finset.le_inf'_iff,
      Finset.mem_univ, forall_const]
  rw [measureReal_def, comonotoneLaw_def, Measure.map_apply hmeas measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage hmeas), hset,
    TauCeti.volume_Ioc_inter_Ioo_of_le_of_le le_rfl hm1, sub_zero, ENNReal.toReal_ofReal hm0]

omit [Fintype ι] in
/-- The comonotone copula with uniform margins on `[0, 1]` is a copula of its own law: on
`[0, 1]` the distribution function of the uniform law is the identity. -/
theorem isCopulaOf_comonotoneLaw_uniform [Finite ι] :
    IsCopulaOf (comonotoneLaw fun _ : ι ↦ volume.restrict (Icc (0 : ℝ) 1))
      (comonotoneLaw fun _ : ι ↦ volume.restrict (Icc (0 : ℝ) 1)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨isCopula_comonotoneLaw_uniform, fun x ↦
      congrArg _ (congrArg Iic (Subsingleton.elim _ _))⟩
  have := Fintype.ofFinite ι
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨isCopula_comonotoneLaw_uniform, fun x ↦ ?_⟩
  simp only [map_eval_comonotoneLaw, measureReal_comonotoneLaw_Iic,
    Probability.cdf_volume_restrict_Icc_zero_one ⟨cdf_nonneg _ _, cdf_le_one _ _⟩]

/-- The **countermonotone law** of two laws `μ₁` and `μ₂` on `ℝ`: the joint law of the quantile
of `μ₁` at a uniform level `t` on the open unit interval and the quantile of `μ₂` at `1 - t`. For
probability measures its margins are `μ₁` and `μ₂` (`map_eval_zero_countermonotoneLaw`,
`map_eval_one_countermonotoneLaw`). -/
def _root_.MeasureTheory.Measure.countermonotoneLaw (μ₁ μ₂ : Measure ℝ) : Measure (Fin 2 → ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map fun t ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)]

/-- Unfolding lemma for `MeasureTheory.Measure.countermonotoneLaw`. -/
theorem _root_.MeasureTheory.Measure.countermonotoneLaw_def (μ₁ μ₂ : Measure ℝ) :
    μ₁.countermonotoneLaw μ₂ =
      (volume.restrict (Ioo (0 : ℝ) 1)).map fun t ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)] :=
  (rfl)

/-- The map `t ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)]` pushing the uniform law forward to
`MeasureTheory.Measure.countermonotoneLaw` is measurable. -/
theorem _root_.MeasureTheory.Measure.measurable_countermonotoneLaw_map (μ₁ μ₂ : Measure ℝ) :
    Measurable fun t : ℝ ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)] := by
  refine Measurable.of_eval fun i ↦ ?_
  fin_cases i
  · exact μ₁.measurable_quantile
  · exact μ₂.measurable_quantile.comp (measurable_const.sub measurable_id)

/-- The countermonotone law of any two laws on `ℝ` is a probability measure, being a pushforward
of the uniform law on the open unit interval. -/
instance _root_.MeasureTheory.Measure.isProbabilityMeasure_countermonotoneLaw
    (μ₁ μ₂ : Measure ℝ) : IsProbabilityMeasure (μ₁.countermonotoneLaw μ₂) :=
  (Measure.isProbabilityMeasure_map_iff
    (μ₁.measurable_countermonotoneLaw_map μ₂).aemeasurable).2 inferInstance

/-- The first margin of the countermonotone law of `μ₁` and `μ₂` is `μ₁`, by inverse transform
sampling. -/
@[simp]
theorem _root_.MeasureTheory.Measure.map_eval_zero_countermonotoneLaw (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] : (μ₁.countermonotoneLaw μ₂).map (fun y ↦ y 0) = μ₁ := by
  rw [Measure.countermonotoneLaw_def,
    Measure.map_map (measurable_pi_apply 0) (μ₁.measurable_countermonotoneLaw_map μ₂)]
  exact μ₁.map_quantile_volume_Ioo

/-- The second margin of the countermonotone law of `μ₁` and `μ₂` is `μ₂`: the reflection
`t ↦ 1 - t` preserves the uniform law on the open unit interval. -/
@[simp]
theorem _root_.MeasureTheory.Measure.map_eval_one_countermonotoneLaw (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₂] : (μ₁.countermonotoneLaw μ₂).map (fun y ↦ y 1) = μ₂ := by
  have hrefl := volume.measurePreserving_sub_left_restrict (1 : ℝ) (s := Ioo 0 1) (t := Ioo 0 1)
    fun t ↦ by simp only [mem_Ioo, sub_pos, sub_lt_self_iff, and_comm]
  conv_rhs => rw [← μ₂.map_quantile_volume_Ioo, ← hrefl.map_eq,
    Measure.map_map μ₂.measurable_quantile hrefl.measurable]
  rw [Measure.countermonotoneLaw_def,
    Measure.map_map (measurable_pi_apply 1) (μ₁.measurable_countermonotoneLaw_map μ₂)]
  simp only [Function.comp_def, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- The countermonotone law of two uniform laws on `[0, 1]`, the joint law of `U` and `1 - U`, is
a copula. -/
theorem isCopula_countermonotoneLaw_uniform :
    IsCopula ((volume.restrict (Icc (0 : ℝ) 1)).countermonotoneLaw
      (volume.restrict (Icc (0 : ℝ) 1))) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  exact isCopula_iff.2 ⟨inferInstance, Fin.forall_fin_two.2 ⟨by simp, by simp⟩⟩

/-- **Joint distribution function of the countermonotone law.** For any measures `μ₁` and `μ₂`
on `ℝ`, the countermonotone law of `μ₁` and `μ₂`, the joint law of `μ₁.quantile U` and
`μ₂.quantile (1 - U)` for `U` uniform on the open unit interval, has joint distribution function
`max (cdf μ₁ x₀ + cdf μ₂ x₁ - 1) 0`. When `μ₁` and `μ₂` are probability measures, so that they
are its margins (`map_eval_zero_countermonotoneLaw`, `map_eval_one_countermonotoneLaw`), this is
the lower Fréchet-Hoeffding bound `frechetLower` of the two marginal distribution functions
(`frechetLower_fin_two`): the countermonotone law attains it. -/
@[simp]
theorem _root_.MeasureTheory.Measure.measureReal_countermonotoneLaw_Iic (μ₁ μ₂ : Measure ℝ)
    (x : Fin 2 → ℝ) :
    (μ₁.countermonotoneLaw μ₂).real (Iic x) = max (cdf μ₁ (x 0) + cdf μ₂ (x 1) - 1) 0 := by
  have hmeas := μ₁.measurable_countermonotoneLaw_map μ₂
  have hset : (fun t : ℝ ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)]) ⁻¹' Iic x ∩ Ioo 0 1
      = Icc (1 - cdf μ₂ (x 1)) (cdf μ₁ (x 0)) ∩ Ioo 0 1 := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_Ioo, and_congr_left_iff,
      Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro ⟨ht0, ht1⟩
    rw [Measure.quantile_le_iff _ ht0 ht1, Measure.quantile_le_iff _ (sub_pos.2 ht1) (by linarith),
      sub_le_comm, and_comm]
  have hae : Icc (1 - cdf μ₂ (x 1)) (cdf μ₁ (x 0)) ∩ Ioo 0 1
      =ᵐ[volume] Ioc (1 - cdf μ₂ (x 1)) (cdf μ₁ (x 0)) ∩ Ioo 0 1 :=
    Ioc_ae_eq_Icc.symm.inter .rfl
  rw [measureReal_def, Measure.countermonotoneLaw_def, Measure.map_apply hmeas measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage hmeas), hset, measure_congr hae,
    TauCeti.volume_Ioc_inter_Ioo_of_le_of_le (by linarith [cdf_le_one μ₂ (x 1)])
      (cdf_le_one _ _), ENNReal.toReal_ofReal']
  congr 1
  ring

section Pair

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
  {μ ν : Measure ℝ}

/-- The two Fréchet-Hoeffding bounds for a pair of random variables. -/
private theorem measureReal_le_and_le_bounds (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (x y : ℝ) :
    (μ.countermonotoneLaw ν).real {z | z 0 ≤ x ∧ z 1 ≤ y} ≤ P.real {ω | X ω ≤ x ∧ Y ω ≤ y} ∧
      P.real {ω | X ω ≤ x ∧ Y ω ≤ y} ≤ (comonotoneLaw ![μ, ν]).real {z | z 0 ≤ x ∧ z 1 ≤ y} := by
  have hIic : {z : Fin 2 → ℝ | z 0 ≤ x ∧ z 1 ≤ y} = Iic ![x, y] := by
    ext z
    simp [Pi.le_def, Fin.forall_fin_two]
  have hv : AEMeasurable (fun ω ↦ ![X ω, Y ω]) P :=
    aemeasurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨hX.aemeasurable, hY.aemeasurable⟩)
  have h₀ : (P.map fun ω ↦ ![X ω, Y ω]).map (fun z ↦ z 0) = μ :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable hv).trans hX.map_eq
  have h₁ : (P.map fun ω ↦ ![X ω, Y ω]).map (fun z ↦ z 1) = ν :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 1).aemeasurable hv).trans hY.map_eq
  have hP : (P.map fun ω ↦ ![X ω, Y ω]).real (Iic ![x, y]) = P.real {ω | X ω ≤ x ∧ Y ω ≤ y} := by
    rw [map_measureReal_apply_of_aemeasurable hv measurableSet_Iic]
    simp [preimage, Pi.le_def, Fin.forall_fin_two]
  have := (Measure.isProbabilityMeasure_map_iff hv).2 ‹_›
  have h := (P.map fun ω ↦ ![X ω, Y ω]).frechetHoeffding_bounds ![x, y]
  rw [hP, frechetLower_fin_two, Fin.forall_fin_two, h₀, h₁] at h
  rw [hIic, Measure.measureReal_countermonotoneLaw_Iic, measureReal_comonotoneLaw_Iic]
  exact ⟨h.1, by simpa [Fin.forall_fin_two] using h.2⟩

/-- **The upper Fréchet-Hoeffding bound for a pair.** The joint distribution function of random
variables with laws `μ` and `ν` is at most that of the comonotone law. -/
theorem _root_.ProbabilityTheory.HasLaw.measureReal_le_and_le_le_comonotoneLaw
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (x y : ℝ) :
    P.real {ω | X ω ≤ x ∧ Y ω ≤ y} ≤ (comonotoneLaw ![μ, ν]).real {z | z 0 ≤ x ∧ z 1 ≤ y} :=
  (measureReal_le_and_le_bounds hX hY x y).2

/-- **The lower Fréchet-Hoeffding bound for a pair.** The joint distribution function of random
variables with laws `μ` and `ν` is at least that of the countermonotone law. -/
theorem _root_.ProbabilityTheory.HasLaw.measureReal_countermonotoneLaw_le_and_le_le
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (x y : ℝ) :
    (μ.countermonotoneLaw ν).real {z | z 0 ≤ x ∧ z 1 ≤ y} ≤ P.real {ω | X ω ≤ x ∧ Y ω ≤ y} :=
  (measureReal_le_and_le_bounds hX hY x y).1

end Pair

/-- **Attainment of the Fréchet-Hoeffding bounds.** The comonotone law with margins `μ i` has
margins `μ i` and joint distribution function `min_i cdf (μ i) (x i)`; for two coordinates the
countermonotone law, the joint law of the quantiles of `U` and `1 - U`, has joint distribution
function `max (cdf μ₁ x₀ + cdf μ₂ x₁ - 1) 0`. -/
theorem frechetHoeffding_attained [Nonempty ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (μ₁ μ₂ : Measure ℝ) :
    ((∀ i, (comonotoneLaw μ).map (fun y ↦ y i) = μ i) ∧
      ∀ x : ι → ℝ, (comonotoneLaw μ).real (Iic x) =
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ cdf (μ i) (x i)) ∧
    ∀ x : Fin 2 → ℝ,
      (μ₁.countermonotoneLaw μ₂).real (Iic x) = max (cdf μ₁ (x 0) + cdf μ₂ (x 1) - 1) 0 :=
  ⟨⟨fun i ↦ map_eval_comonotoneLaw μ i, measureReal_comonotoneLaw_Iic μ⟩,
    μ₁.measureReal_countermonotoneLaw_Iic μ₂⟩

end TauCeti
