/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.Prod
import TauCeti.InformationTheory.RenyiDivergence.DataProcessing
import TauCeti.InformationTheory.RenyiDivergence.Limit
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Additivity of the Rényi divergence over products

For finite first arguments that are not zero, the Rényi divergence is additive over products:
`renyiDiv α (P.prod P') (Q.prod Q') = renyiDiv α P Q + renyiDiv α P' Q'` and
`renyiDiv α (Measure.pi P) (Measure.pi Q) = ∑ i, renyiDiv α (P i) (Q i)`. In the first, `Q` is
arbitrary and `Q'` is s-finite; in the second, each `Q i` is σ-finite. Both identities hold for
every real order `α`. The orders `α < 0`, where the divergence is `0` or `∞`, are not used.

The binary identity is first proved for probability measures. At the orders `0` and `1` it is the
limit of the identities at the orders between them. At the other orders, the Hellinger integral is
multiplicative over products (`TauCeti.hellingerIntegral_prod`), and the logarithm turns the product
into a sum (`TauCeti.renyiDiv_eq_add_of_hellingerIntegral_eq_mul`). An exceptional factor needs
care: for probability measures the Hellinger integral lies in `[0, 1]` when `0 ≤ α ≤ 1` and in
`[1, ∞]` otherwise, so a factor `0` makes the product `0` and a factor `∞` makes it `∞`, and the
divergence of the product is `∞` together with one of the summands.

If a second factor is zero or infinite, both sides are `∞`. Nonzero finite measures reduce to
probability measures by scaling, and finite products follow from binary ones by induction on the
number of factors.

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
  rcases lt_or_ge α 0 with hα | hα
  · exact key hα.ne (hα.trans zero_lt_one).ne
  -- The orders `0` and `1` are limits of the orders between them.
  exact (P.prod P').renyiDiv_eq_of_forall_ne_one (Q.prod Q')
    (f := fun β ↦ renyiDiv β P Q + renyiDiv β P' Q')
    ((P.tendsto_renyiDiv_nhdsGT_zero Q).add (P'.tendsto_renyiDiv_nhdsGT_zero Q'))
    ((P.tendsto_renyiDiv_nhdsLT_one Q).add (P'.tendsto_renyiDiv_nhdsLT_one Q'))
    (fun β hβ₀ hβ₁ ↦ key hβ₀.ne' hβ₁) hα

/-- **Additivity of the Rényi divergence over binary products**, for finite first arguments that
are not zero, an s-finite `Q'` and every real order `α` (cf. van Erven and Harremoës,
Theorem 28). -/
theorem renyiDiv_prod (α : ℝ) (P Q : Measure X) (P' Q' : Measure Y) [IsFiniteMeasure P]
    [NeZero P] [IsFiniteMeasure P'] [NeZero P'] [SFinite Q'] :
    renyiDiv α (P.prod P') (Q.prod Q') = renyiDiv α P Q + renyiDiv α P' Q' := by
  -- From a zero second factor, both sides are `∞`.
  have : NeZero (P.prod P') := ⟨Measure.measure_univ_ne_zero.1 <| by
    rw [← univ_prod_univ, Measure.prod_prod]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  rcases eq_zero_or_neZero Q with rfl | hQ
  · rw [Measure.zero_prod, renyiDiv_zero_measure_right, renyiDiv_zero_measure_right, top_add]
  rcases eq_zero_or_neZero Q' with rfl | hQ'
  · rw [Measure.prod_zero, renyiDiv_zero_measure_right, renyiDiv_zero_measure_right, add_top]
  -- From an infinite second factor, both sides are `∞`.
  by_cases hQtop : Q univ = ∞
  · rw [renyiDiv_eq_top_of_measure_univ_eq_top α P hQtop, top_add]
    refine renyiDiv_eq_top_of_measure_univ_eq_top α _ ?_
    rw [← univ_prod_univ, Measure.prod_prod, hQtop,
      ENNReal.top_mul (Measure.measure_univ_ne_zero.2 (NeZero.ne Q'))]
  by_cases hQ'top : Q' univ = ∞
  · rw [renyiDiv_eq_top_of_measure_univ_eq_top α P' hQ'top, add_top]
    refine renyiDiv_eq_top_of_measure_univ_eq_top α _ ?_
    rw [← univ_prod_univ, Measure.prod_prod, hQ'top,
      ENNReal.mul_top (Measure.measure_univ_ne_zero.2 (NeZero.ne Q))]
  have : IsFiniteMeasure Q := ⟨Ne.lt_top hQtop⟩
  have : IsFiniteMeasure Q' := ⟨Ne.lt_top hQ'top⟩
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
    [∀ i, SigmaFinite (Q i)] :
    renyiDiv α (Measure.pi P) (Measure.pi Q) = ∑ i, renyiDiv α (P i) (Q i) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty P, Measure.pi_of_empty Q, renyiDiv_self, Fin.sum_univ_zero]
  | succ n ih =>
    have hP := measurePreserving_piFinSuccAbove P 0
    have hQ := measurePreserving_piFinSuccAbove Q 0
    rw [← (MeasurableEquiv.piFinSuccAbove X 0).measurableEmbedding.renyiDiv_map, hP.map_eq,
      hQ.map_eq, renyiDiv_prod, ih, Fin.sum_univ_succAbove _ 0]

/-- **Additivity of the Rényi divergence over finite products**, for finite first arguments that
are not zero, σ-finite second arguments and every real order `α` (cf. van Erven and Harremoës,
Theorem 28). For an empty index type both sides are `0`. -/
theorem renyiDiv_pi {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ i, MeasurableSpace (X i)]
    (α : ℝ) (P Q : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (P i)] [∀ i, NeZero (P i)]
    [∀ i, SigmaFinite (Q i)] :
    renyiDiv α (Measure.pi P) (Measure.pi Q) = ∑ i, renyiDiv α (P i) (Q i) := by
  let e := (Fintype.equivFin ι).symm
  have hP := measurePreserving_piCongrLeft P e
  have hQ := measurePreserving_piCongrLeft Q e
  rw [← hP.map_eq, ← hQ.map_eq,
    (MeasurableEquiv.piCongrLeft X e).measurableEmbedding.renyiDiv_map, renyiDiv_pi_fin]
  exact e.sum_comp fun i ↦ renyiDiv α (P i) (Q i)

/-- The Rényi divergence of the laws of independent observations indexed by a finite type `ι`, with
common laws `P` and `Q`, is the number of observations times the divergence of `P` from `Q`, for
every real order `α`, a finite measure `P ≠ 0` and a σ-finite measure `Q`. -/
theorem renyiDiv_pi_const (ι : Type*) [Fintype ι] (α : ℝ) (P Q : Measure X)
    [IsFiniteMeasure P] [NeZero P] [SigmaFinite Q] :
    renyiDiv α (Measure.pi fun _ : ι ↦ P) (Measure.pi fun _ : ι ↦ Q) =
      Fintype.card ι * renyiDiv α P Q := by
  simp [renyiDiv_pi]

end TauCeti
