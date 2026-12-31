/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.RenyiDivergence.Approximation
import TauCeti.InformationTheory.RenyiDivergence.Limit
import TauCeti.InformationTheory.RenyiDivergence.Monotone

/-!
# Relative entropy as a limit along finer and finer observations

Let `g n : X → Y n` be measurable maps whose σ-algebras increase to the σ-algebra of `X`. For
finite measures `P` and `Q`, the relative entropies of the images converge to the relative
entropy:

`klDiv (P.map (g n)) (Q.map (g n)) → klDiv P Q`,

whether the limit is finite or not.

For probability measures, no term exceeds the limit by data processing. For the other inequality,
the relative entropy of the images is at least their Rényi divergence of any order `0 < α < 1`,
which converges to the Rényi divergence of `P` and `Q` of order `α`; and that tends to `klDiv P Q`
as `α` increases to `1`. Nonzero finite measures are multiples of probability measures, and the
masses change the relative entropies of `P`, `Q` and of their images by the same affine function.

## Main results

* `MeasureTheory.Measure.tendsto_klDiv_map_of_iSup_comap_eq`: the convergence above.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Theorem 21, p. 13, for the order `1`.

## Provenance

The statement is adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/Divergence/Renyi/ProdCountable.lean` by Rémy Degenne, declaration
`tendsto_renyiDiv_map_of_iSup_comap_eq`, at the order `1`. The proof is different.
-/

public section

open Filter InformationTheory MeasureTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

open TauCeti

variable {X : Type*} [mX : MeasurableSpace X] {Y : ℕ → Type*} [mY : ∀ n, MeasurableSpace (Y n)]
  {g : ∀ n, X → Y n}

/-- The case of probability measures of `tendsto_klDiv_map_of_iSup_comap_eq`, by data processing and
comparison with the Rényi divergences of orders `0 < α < 1`. -/
private lemma tendsto_klDiv_map_of_isProbabilityMeasure (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hg : ∀ n, Measurable (g n))
    (hmono : Monotone fun n ↦ (mY n).comap (g n)) (hsup : ⨆ n, (mY n).comap (g n) = mX) :
    Tendsto (fun n ↦ klDiv (P.map (g n)) (Q.map (g n))) atTop (𝓝 (klDiv P Q)) := by
  refine tendsto_of_le_liminf_of_limsup_le (le_of_tendsto tendsto_renyiDiv_nhdsLT_one ?_)
    (limsup_le_of_le (by isBoundedDefault) (.of_forall fun n ↦ klDiv_map_le P Q (hg n)))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
  rw [← (tendsto_renyiDiv_map_of_iSup_comap_eq hα.1 P Q hmono hsup).liminf_eq]
  exact liminf_le_liminf (.of_forall fun n ↦ renyiDiv_le_klDiv hα.1.le hα.2.le)

/-- **Relative entropy is a limit along finer and finer observations.** If the σ-algebras generated
by the maps `g n` increase to the whole σ-algebra, then for finite measures `P` and `Q` the relative
entropies of the images of `P` and `Q` by `g n` converge to that of `P` and `Q`, finite or not. -/
theorem tendsto_klDiv_map_of_iSup_comap_eq (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q]
    (hmono : Monotone fun n ↦ (mY n).comap (g n)) (hsup : ⨆ n, (mY n).comap (g n) = mX) :
    Tendsto (fun n ↦ klDiv (P.map (g n)) (Q.map (g n))) atTop (𝓝 (klDiv P Q)) := by
  -- The maps are measurable, since the σ-algebras they generate are below their supremum.
  have hg (n : ℕ) : Measurable (g n) :=
    measurable_iff_comap_le.2 ((le_iSup (fun n ↦ (mY n).comap (g n)) n).trans_eq hsup)
  rcases eq_zero_or_neZero Q with rfl | hQ
  · rcases eq_zero_or_neZero P with rfl | hP
    · simp
    have (n : ℕ) : NeZero (P.map (g n)) :=
      ⟨(Measure.map_ne_zero_iff (hg n).aemeasurable).2 hP.out⟩
    simp
  have := Q.nonempty_of_neZero
  -- Write both measures as multiples of probability measures. The relative entropy of the multiples
  -- is an affine function of that of the probability measures, with the same coefficients for the
  -- images.
  have hnorm (R : Measure X) [IsFiniteMeasure R] :
      ∃ (r : ℝ≥0) (R₁ : Measure X), IsProbabilityMeasure R₁ ∧ R = r • R₁ :=
    let R' : FiniteMeasure X := ⟨R, ‹_›⟩
    ⟨R'.mass, R'.normalize, inferInstance, congrArg FiniteMeasure.toMeasure
      R'.self_eq_mass_smul_normalize⟩
  obtain ⟨p, P₁, _, rfl⟩ := hnorm P
  obtain ⟨q, Q₁, _, rfl⟩ := hnorm Q
  have hq : q ≠ 0 := by
    rintro rfl
    exact hQ.out (zero_smul _ _)
  simp only [Measure.map_smul _ (hg _).aemeasurable, klDiv_smul_right_eq_smul_left hq, smul_smul,
    klDiv_smul_left_of_measure_univ_eq, measure_univ]
  exact ENNReal.Tendsto.const_mul ((ENNReal.Tendsto.const_mul
    (P₁.tendsto_klDiv_map_of_isProbabilityMeasure Q₁ hg hmono hsup) (.inr ENNReal.coe_ne_top)).add
    tendsto_const_nhds) (.inr ENNReal.coe_ne_top)

end MeasureTheory.Measure
