/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.RenyiDivergence.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.Hellinger.Approximation
import TauCeti.InformationTheory.RenyiDivergence.Limit
import TauCeti.InformationTheory.RenyiDivergence.Monotone
import TauCeti.MeasureTheory.Measure.Map.Basic

/-!
# The Rényi divergence as a limit along finer and finer observations

Let `g n : X → Y n` be measurable maps whose σ-algebras increase to the σ-algebra of `X`. For
all measures `P` and `Q` and every order `α > 0`, the Rényi divergences of the images
converge to the Rényi divergence:

`renyiDiv α (P.map (g n)) (Q.map (g n)) → renyiDiv α P Q`,

whether the limit is finite or not.

The proof is for probability measures. At a positive order the divergence is that of the normalized
measures, which are probability measures or `0`; normalization commutes with the maps, and if a
normalization is `0` the divergences do not depend on `n`.

At an order `α ≠ 1` the divergence is `(α - 1)⁻¹ * log H` for `H` the Hellinger integral, and with
the extended logarithm `ENNReal.log` this formula also covers the values `H = 0` and `H = ∞`
(`TauCeti.renyiDiv_eq_toENNReal_inv_mul_log`). It is continuous in `H`, so the convergence follows
from that of the Hellinger integrals. At the order `1`, where the divergence is the relative
entropy, no term exceeds the limit by data processing, and each term is at least the divergence of
any order `0 < β < 1`, which converges and tends to the relative entropy as `β` increases to `1`.

## Main results

* `MeasureTheory.Measure.tendsto_renyiDiv_map_of_iSup_comap_eq`: the convergence above.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Theorem 21, p. 13.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/Divergence/Renyi/ProdCountable.lean` by Rémy Degenne, declaration
`tendsto_renyiDiv_map_of_iSup_comap_eq`.
-/

public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

/-- The maps of an increasing family that generates the whole σ-algebra are measurable. -/
private lemma measurable_of_iSup_comap_eq {X : Type*} [mX : MeasurableSpace X] {Y : ℕ → Type*}
    [mY : ∀ n, MeasurableSpace (Y n)] {g : ∀ n, X → Y n}
    (hsup : ⨆ n, (mY n).comap (g n) = mX) (n : ℕ) : Measurable (g n) :=
  measurable_iff_comap_le.2 ((le_iSup (fun n ↦ (mY n).comap (g n)) n).trans_eq hsup)

/-- The case `α ≠ 1` of the convergence for probability measures, by convergence of the Hellinger
integrals. -/
private lemma tendsto_renyiDiv_map_of_ne_one {α : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1) {X : Type*}
    [mX : MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {Y : ℕ → Type*} [mY : ∀ n, MeasurableSpace (Y n)]
    {g : ∀ n, X → Y n} (hmono : Monotone fun n ↦ (mY n).comap (g n))
    (hsup : ⨆ n, (mY n).comap (g n) = mX) :
    Tendsto (fun n ↦ renyiDiv α (P.map (g n)) (Q.map (g n))) atTop (𝓝 (renyiDiv α P Q)) := by
  have hH := P.tendsto_hellingerIntegral_map_of_iSup_comap_eq Q α hmono hsup
  simp_rw [renyiDiv_eq_toENNReal_inv_mul_log hα hα₁]
  refine (EReal.continuous_toENNReal.tendsto _).comp ?_
  exact EReal.Tendsto.const_mul ((ENNReal.continuous_log.tendsto _).comp hH) (by simp) (by simp)

/-- The convergence for probability measures. -/
private lemma tendsto_renyiDiv_map_of_isProbabilityMeasure {α : ℝ} (hα : 0 < α) {X : Type*}
    [mX : MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {Y : ℕ → Type*} [mY : ∀ n, MeasurableSpace (Y n)]
    {g : ∀ n, X → Y n} (hmono : Monotone fun n ↦ (mY n).comap (g n))
    (hsup : ⨆ n, (mY n).comap (g n) = mX) :
    Tendsto (fun n ↦ renyiDiv α (P.map (g n)) (Q.map (g n))) atTop (𝓝 (renyiDiv α P Q)) := by
  rcases eq_or_ne α 1 with rfl | hα₁
  swap
  · exact tendsto_renyiDiv_map_of_ne_one hα hα₁ P Q hmono hsup
  -- At the order `1`, compare with the orders `0 < β < 1`: no term exceeds the limit by data
  -- processing, and the terms are at least the divergences of order `β`.
  refine tendsto_of_le_liminf_of_limsup_le
    (le_of_tendsto (P.tendsto_renyiDiv_nhdsLT_one Q) ?_)
    (limsup_le_of_le (by isBoundedDefault) (.of_forall fun n ↦ ?_))
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with β hβ
    rw [← (tendsto_renyiDiv_map_of_ne_one hβ.1 hβ.2.ne P Q hmono hsup).liminf_eq]
    exact liminf_le_liminf (.of_forall fun n ↦ by
      rw [Measure.renyiDiv_one]
      exact renyiDiv_le_klDiv hβ.1.le hβ.2.le)
  · rw [Measure.renyiDiv_one, Measure.renyiDiv_one]
    exact klDiv_map_le P Q (measurable_of_iSup_comap_eq hsup n)

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

/-- **The Rényi divergence is a limit along finer and finer observations.** If the σ-algebras
generated by the maps `g n` increase to the whole σ-algebra, then for measures `P` and `Q` and
`α > 0` the Rényi divergences of order `α` of the images of `P` and `Q` by `g n` converge to that of
`P` and `Q`, finite or not (cf. van Erven and Harremoës, Theorem 21).

At the order `1`, where the divergence of probability measures is the relative entropy, see also
`MeasureTheory.Measure.tendsto_klDiv_map_of_iSup_comap_eq`. -/
theorem tendsto_renyiDiv_map_of_iSup_comap_eq {X : Type*} [mX : MeasurableSpace X]
    (P Q : Measure X) {α : ℝ} (hα : 0 < α) {Y : ℕ → Type*} [mY : ∀ n, MeasurableSpace (Y n)]
    {g : ∀ n, X → Y n} (hmono : Monotone fun n ↦ (mY n).comap (g n))
    (hsup : ⨆ n, (mY n).comap (g n) = mX) :
    Tendsto (fun n ↦ renyiDiv α (P.map (g n)) (Q.map (g n))) atTop (𝓝 (renyiDiv α P Q)) := by
  have hg (n : ℕ) : AEMeasurable (g n) (P + Q) :=
    (measurable_of_iSup_comap_eq hsup n).aemeasurable
  have hgP (n : ℕ) : AEMeasurable (g n) P := (hg n).mono_measure (Measure.le_add_right le_rfl)
  have hgQ (n : ℕ) : AEMeasurable (g n) Q := (hg n).mono_measure (Measure.le_add_left le_rfl)
  -- Normalize. The normalizations of the images are the images of the normalizations.
  have h (n : ℕ) : renyiDiv α (P.map (g n)) (Q.map (g n)) =
      renyiDiv α (((P univ)⁻¹ • P).map (g n)) (((Q univ)⁻¹ • Q).map (g n)) := by
    rw [← renyiDiv_inv_measure_univ_smul_of_ne_zero hα.ne' (P.map (g n)),
      (hgP n).inv_measure_univ_smul_map, (hgQ n).inv_measure_univ_smul_map]
  simp only [h, ← renyiDiv_inv_measure_univ_smul_of_ne_zero hα.ne' P Q]
  -- A normalization is `0` or a probability measure.
  rcases eq_zero_or_isProbabilityMeasure ((P univ)⁻¹ • P) with hP | _
  · simp only [hP, Measure.map_zero]
    rcases eq_or_ne α 1 with rfl | hα₁
    · have h₁ (n : ℕ) : renyiDiv 1 0 (((Q univ)⁻¹ • Q).map (g n)) =
          renyiDiv 1 0 ((Q univ)⁻¹ • Q) := by
        have hgQ' := (hgQ n).smul_measure (Q univ)⁻¹
        rw [renyiDiv_one_zero_measure_left, renyiDiv_one_zero_measure_left,
          hgQ'.inv_measure_univ_smul_map, map_apply_of_aemeasurable
            (hgQ'.smul_measure _) .univ, preimage_univ]
      simp only [h₁]
      exact tendsto_const_nhds
    · simp only [renyiDiv_zero_measure_left hα₁]
      exact tendsto_const_nhds
  rcases eq_zero_or_isProbabilityMeasure ((Q univ)⁻¹ • Q) with hQ | _
  · simp only [hQ, Measure.map_zero, renyiDiv_zero_measure_right]
    exact tendsto_const_nhds
  exact tendsto_renyiDiv_map_of_isProbabilityMeasure hα _ _ hmono hsup

end MeasureTheory.Measure
