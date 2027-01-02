/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.RenyiDivergence.DataProcessing
import TauCeti.InformationTheory.RenyiDivergence.Limit
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Additivity of the Rényi divergence over products

For nonzero finite measures, the Rényi divergence is additive over products:
`renyiDiv α (P.prod P') (Q.prod Q') = renyiDiv α P Q + renyiDiv α P' Q'` and
`renyiDiv α (Measure.pi P) (Measure.pi Q) = ∑ i, renyiDiv α (P i) (Q i)`. Both identities hold for
every real order `α`. The orders `α < 0`, where the divergence is `0` or `∞`, are not used.

The binary identity is first proved for probability measures. At the order `1` it is the additivity
of the Kullback–Leibler divergence (`TauCeti.klDiv_prod_prod`), and at the order `0` the limit of
the identities at the positive orders. At the other orders, the Hellinger integral is multiplicative
over products (`TauCeti.hellingerIntegral_prod`), and the logarithm turns the product into a sum
(`TauCeti.renyiDiv_eq_add_of_hellingerIntegral_eq_mul`). An exceptional factor needs care: for
probability measures the Hellinger integral lies in `[0, 1]` when `0 ≤ α ≤ 1` and in `[1, ∞]`
otherwise, so a factor `0` makes the product `0` and a factor `∞` makes it `∞`, and the divergence
of the product is `∞` together with one of the summands.

Finite measures reduce to probability measures by scaling, and finite products follow from binary
ones by induction on the number of factors.

## Main results

* `TauCeti.renyiDiv_prod`: additivity over binary products.
* `TauCeti.renyiDiv_pi`: additivity over finite products, for dependent products.
* `TauCeti.renyiDiv_pi_const`: the divergence of the laws of independent observations.

## References

* Tim van Erven and Peter Harremoës, *Rényi divergence and Kullback-Leibler divergence*,
  arXiv:1206.2459, version 2 (2014), published in IEEE Transactions on Information Theory 60
  (2014): Theorem 28, (42), p. 15.
-/

public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal

namespace TauCeti

universe u v

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Additivity over binary products of probability measures. -/
private lemma renyiDiv_prod_of_isProbabilityMeasure (α : ℝ) (P Q : Measure X) (P' Q' : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure P']
    [IsProbabilityMeasure Q'] :
    renyiDiv α (P.prod P') (Q.prod Q') = renyiDiv α P Q + renyiDiv α P' Q' := by
  have key {β : ℝ} (hβ₀ : β ≠ 0) (hβ₁ : β ≠ 1) :
      renyiDiv β (P.prod P') (Q.prod Q') = renyiDiv β P Q + renyiDiv β P' Q' :=
    renyiDiv_eq_add_of_hellingerIntegral_eq_mul hβ₀ hβ₁ (hellingerIntegral_prod β P Q P' Q')
  rcases eq_or_ne α 0 with rfl | hα₀
  · refine tendsto_nhds_unique (Measure.tendsto_renyiDiv_nhdsGT_zero _ _)
      (((Measure.tendsto_renyiDiv_nhdsGT_zero P Q).add
        (Measure.tendsto_renyiDiv_nhdsGT_zero P' Q')).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ using (key hβ.1.ne' hβ.2.ne).symm
  rcases eq_or_ne α 1 with rfl | hα₁
  · simp only [renyiDiv_one, klDiv_prod_prod]
  · exact key hα₀ hα₁

/-- **Additivity of the Rényi divergence over binary products** of nonzero finite measures, for
every real order `α` (cf. van Erven and Harremoës, Theorem 28). -/
theorem renyiDiv_prod (α : ℝ) (P Q : Measure X) (P' Q' : Measure Y) [IsFiniteMeasure P]
    [NeZero P] [IsFiniteMeasure Q] [NeZero Q] [IsFiniteMeasure P'] [NeZero P']
    [IsFiniteMeasure Q'] [NeZero Q'] :
    renyiDiv α (P.prod P') (Q.prod Q') = renyiDiv α P Q + renyiDiv α P' Q' := by
  -- Normalize each factor.
  obtain ⟨a, ha₀, ha, hP⟩ := P.exists_inv_measure_univ_smul_eq_smul
  obtain ⟨b, hb₀, hb, hQ⟩ := Q.exists_inv_measure_univ_smul_eq_smul
  obtain ⟨a', ha'₀, ha', hP'⟩ := P'.exists_inv_measure_univ_smul_eq_smul
  obtain ⟨b', hb'₀, hb', hQ'⟩ := Q'.exists_inv_measure_univ_smul_eq_smul
  have : IsProbabilityMeasure (a • P) := hP ▸ inferInstance
  have : IsProbabilityMeasure (b • Q) := hQ ▸ inferInstance
  have : IsProbabilityMeasure (a' • P') := hP' ▸ inferInstance
  have : IsProbabilityMeasure (b' • Q') := hQ' ▸ inferInstance
  have hsmul (μ : Measure X) (ν : Measure Y) [SFinite ν] (c d : ℝ≥0∞) :
      (c * d) • μ.prod ν = (c • μ).prod (d • ν) := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [← renyiDiv_smul_smul α P Q ha₀ ha hb₀ hb, ← renyiDiv_smul_smul α P' Q' ha'₀ ha' hb'₀ hb',
    ← renyiDiv_smul_smul α (P.prod P') (Q.prod Q') (mul_ne_zero ha₀ ha'₀)
      (ENNReal.mul_ne_top ha ha') (mul_ne_zero hb₀ hb'₀) (ENNReal.mul_ne_top hb hb'),
    hsmul, hsmul]
  exact renyiDiv_prod_of_isProbabilityMeasure α _ _ _ _

/-- Additivity over finite products indexed by `Fin n`, by induction on `n`. -/
private lemma renyiDiv_pi_fin (α : ℝ) {n : ℕ} {X : Fin n → Type v} [∀ i, MeasurableSpace (X i)]
    (P Q : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (P i)] [∀ i, NeZero (P i)]
    [∀ i, IsFiniteMeasure (Q i)] [∀ i, NeZero (Q i)] :
    renyiDiv α (Measure.pi P) (Measure.pi Q) = ∑ i, renyiDiv α (P i) (Q i) := by
  have hpi {m : ℕ} {Z : Fin m → Type v} [∀ i, MeasurableSpace (Z i)] (R : ∀ i, Measure (Z i))
      [∀ i, IsFiniteMeasure (R i)] [∀ i, NeZero (R i)] : NeZero (Measure.pi R) := ⟨by
    rw [← Measure.measure_univ_ne_zero, Measure.pi_univ]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Measure.measure_univ_ne_zero.mpr (NeZero.ne _)⟩
  induction n with
  | zero =>
    rw [Measure.pi_of_empty P, Measure.pi_of_empty Q, renyiDiv_self, Fin.sum_univ_zero]
  | succ n ih =>
    have := hpi fun j ↦ P (Fin.succAbove 0 j)
    have := hpi fun j ↦ Q (Fin.succAbove 0 j)
    have hP := measurePreserving_piFinSuccAbove P 0
    have hQ := measurePreserving_piFinSuccAbove Q 0
    rw [← (MeasurableEquiv.piFinSuccAbove X 0).measurableEmbedding.renyiDiv_map, hP.map_eq,
      hQ.map_eq, renyiDiv_prod, ih, Fin.sum_univ_succAbove _ 0]

/-- **Additivity of the Rényi divergence over finite products** of nonzero finite measures, for
every real order `α` (cf. van Erven and Harremoës, Theorem 28). For an empty index type both sides
are `0`. -/
theorem renyiDiv_pi {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ i, MeasurableSpace (X i)]
    (α : ℝ) (P Q : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (P i)] [∀ i, NeZero (P i)]
    [∀ i, IsFiniteMeasure (Q i)] [∀ i, NeZero (Q i)] :
    renyiDiv α (Measure.pi P) (Measure.pi Q) = ∑ i, renyiDiv α (P i) (Q i) := by
  let e := (Fintype.equivFin ι).symm
  have hP := measurePreserving_piCongrLeft P e
  have hQ := measurePreserving_piCongrLeft Q e
  rw [← hP.map_eq, ← hQ.map_eq,
    (MeasurableEquiv.piCongrLeft X e).measurableEmbedding.renyiDiv_map, renyiDiv_pi_fin]
  exact e.sum_comp fun i ↦ renyiDiv α (P i) (Q i)

/-- The Rényi divergence of the laws of independent observations indexed by a finite type `ι`, with
common laws `P` and `Q`, is the number of observations times the divergence of `P` from `Q`, for
every real order `α` and nonzero finite measures `P` and `Q`. -/
theorem renyiDiv_pi_const (ι : Type*) [Fintype ι] (α : ℝ) (P Q : Measure X)
    [IsFiniteMeasure P] [NeZero P] [IsFiniteMeasure Q] [NeZero Q] :
    renyiDiv α (Measure.pi fun _ : ι ↦ P) (Measure.pi fun _ : ι ↦ Q) =
      Fintype.card ι * renyiDiv α P Q := by
  simp [renyiDiv_pi]

end TauCeti
