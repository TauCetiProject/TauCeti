/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomClosedSet.BooleanModel.Basic
public import TauCeti.Probability.RandomClosedSet.Capacity

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell.NonemptyCompacts

/-!
# Capacity functional and identifiability of the Boolean model

The closed union set of a Boolean model in `ℝ^d` is a random closed set, that is, it is measurable
for the Fell σ-algebra `TauCeti.fellMeasurableSpace`. For a model with intensity `γ` and grain law
`Q`, its capacity functional is `T(C) = 1 − exp(−γ ∫ λ_d(K − C) dQ)` on compact sets `C`.

The capacity functional determines the intensity `γ`. It does not determine `Q`, since shifting
every grain by a fixed vector does not change the law of the union set, but it does determine the
law of the centred grain `K − c(K)`, for every centre function `c`, a measurable map with
`c(K + x) = c(K) + x` (`TauCeti.IsCentreFunction`). Indeed `−log(1 − T(C))` is the mass that the
intensity measure of the translated grains, the image of `γ λ_d ⊗ Q` under the shift map
`TopologicalSpace.NonemptyCompacts.shift`, `(x, K) ↦ K + x`, gives to the grains hitting `C`. These
masses determine that measure, and the centre map `K ↦ (c(K), K − c(K))` carries it to the product
of `γ λ_d` and the law of the centred grain `TopologicalSpace.NonemptyCompacts.center c K`
(`MeasureTheory.Measure.map_center_map_prod`).

## Main results

* `TauCeti.measurable_booleanClosed`: the closed union set of a measurable enumerated germ-grain
  process is a random closed set.
* `TauCeti.IsBooleanModel.capacity_eq`: the capacity functional of a Boolean model.
* `TauCeti.IsBooleanModel.identifiable`: Boolean models with the same capacity functional have the
  same intensity and the same law of the centred grain.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7, Cambridge
  University Press, 2018: Proposition 17.6, p. 182, (17.6), p. 180, Lemma 17.9, p. 183, and
  Theorem 17.10 with (17.17), p. 184.
* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 9.1.1,
  p. 380.

The capacity functional is adapted from B. Braams, `lean-MSSS`,
`MSSS/StochasticGeometry/RandomClosedSets.lean` (<https://github.com/bjbraams/lean-MSSS>), which
also proves an identifiability theorem, for grains that are closed sets with coordinatewise
infimum `0`.
-/

public section

open MeasureTheory Set TopologicalSpace TauCeti.RandomClosedSet
open scoped ENNReal Pointwise

attribute [local instance] TauCeti.compactsMeasurableSpace TauCeti.fellMeasurableSpace

namespace TauCeti

/-- **The closed union set is a random closed set.** If the count, the germs and the nonempty
compact grains of an enumerated germ-grain process are measurable, then the closure of its union
set is measurable for the Fell σ-algebra. -/
theorem measurable_booleanClosed {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [SecondCountableTopology E] [Add E] [ContinuousAdd E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {κ : Ω → ℕ∞} {X : Ω → ℕ → E} {G : Ω → ℕ → NonemptyCompacts E}
    (hκ : Measurable κ) (hX : ∀ n, Measurable fun ω ↦ X ω n)
    (hG : ∀ n, Measurable fun ω ↦ G ω n) : Measurable (booleanClosed κ X G) := by
  refine measurable_fell_of_inter_nonempty fun U hU ↦ ?_
  have : BorelSpace (NonemptyCompacts E) := borelSpace_nonemptyCompacts E
  -- An open set hits the closure exactly when it hits one of the translated grains.
  have hhit : {ω | ((booleanClosed κ X G ω : Set E) ∩ U).Nonempty} =
      ⋃ n : ℕ, {ω | (n : ℕ∞) < κ ω} ∩ {ω | (((G ω n).map (X ω n + ·)
        (continuous_const_add (X ω n)) : Set E) ∩ U).Nonempty} := by
    ext ω
    simp only [mem_ofPred_eq, coe_booleanClosed, closure_inter_open_nonempty_iff hU, mem_iUnion,
      mem_inter_iff, booleanSet_def, iUnion_inter, nonempty_iUnion, exists_prop,
      NonemptyCompacts.coe_map, ← image_vadd, vadd_eq_add]
  rw [hhit]
  refine MeasurableSet.iUnion fun n ↦ (hκ (.of_discrete (s := Ioi _))).inter ?_
  exact ((hG n).nonemptyCompacts_map (f := fun x y ↦ x + y) (hX n) (by fun_prop))
    (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hU).measurableSet

namespace IsBooleanModel

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Ω → ℕ∞} {X : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
  {G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))} {γ : ℝ}
  {Q : Measure (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))}

/-- The closed union set of a Boolean model is a random closed set. -/
theorem measurable_booleanClosed (h : IsBooleanModel P κ X G γ Q) :
    Measurable (booleanClosed κ X G) :=
  TauCeti.measurable_booleanClosed h.measurable_count h.measurable_germ h.measurable_grain

/-- **Capacity functional of a Boolean model.** The closed union set hits a compact set `C` with
probability `T(C) = 1 - exp (-γ ∫⁻ λ_d(K - C) dQ)`. -/
theorem capacity_eq (h : IsBooleanModel P κ X G γ Q) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsCompact C) :
    capacity P (booleanClosed κ X G) C =
      1 - Real.exp
        (-(γ * (∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) - C) ∂Q).toReal)) := by
  rw [← h.measureReal_setOf_disjoint hC, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq',
    ← measureReal_setOf_inter_eq_empty_eq_one_sub_capacity
      h.measurable_booleanClosed.aemeasurable hC]
  simp only [disjoint_iff_inter_eq_empty]

/-- For a Boolean model and a compact set `C`, the intensity measure of the translated grains, the
image of `γ λ_d ⊗ Q` under `(x, K) ↦ K + x`, gives the grains that hit `C` the finite mass
`-log (1 - T(C))`. -/
theorem map_prod_setOf_inter_nonempty (h : IsBooleanModel P κ X G γ Q)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C) :
    ((ENNReal.ofReal γ • (volume : Measure (EuclideanSpace ℝ (Fin d)))).prod Q).map
        NonemptyCompacts.shift {K | ((K : Set (EuclideanSpace ℝ (Fin d))) ∩ C).Nonempty} =
      ENNReal.ofReal (-Real.log (1 - capacity P (booleanClosed κ X G) C)) := by
  have := h.isProbabilityMeasure_grain
  have : BorelSpace (NonemptyCompacts (EuclideanSpace ℝ (Fin d))) :=
    borelSpace_nonemptyCompacts _
  have hpre : NonemptyCompacts.shift (E := EuclideanSpace ℝ (Fin d)) ⁻¹'
        {K | ((K : Set (EuclideanSpace ℝ (Fin d))) ∩ C).Nonempty} =
      {p | ((p.1 +ᵥ (p.2 : Set (EuclideanSpace ℝ (Fin d)))) ∩ C).Nonempty} := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, NonemptyCompacts.coe_shift, ← image_vadd, vadd_eq_add,
      add_comm p.1]
  -- The scalar identity `-log (1 - (1 - exp (-a))) = a`.
  have hlog (a : ℝ) : -Real.log (1 - (1 - Real.exp (-a))) = a := by simp
  have hfin : ∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) - C) ∂Q ≠ ∞ := by
    simpa only [sub_eq_add_neg] using (h.meanVolume_lt_top _ hC.neg).ne
  rw [Measure.map_apply NonemptyCompacts.measurable_shift
      (NonemptyCompacts.isClosed_inter_nonempty_of_isClosed hC.isClosed).measurableSet,
    hpre, Measure.prod_smul_setOf_vadd_inter_nonempty _ _ _
      (measurableSet_setOf_vadd_inter_nonempty hC.isClosed), h.capacity_eq hC, hlog,
    ENNReal.ofReal_mul h.intensity_pos.le, ENNReal.ofReal_toReal hfin]

/-- **Identifiability of the Boolean model.** If two Boolean models have the same capacity
functional on compact sets, then they have the same intensity, and for every centre function `c`
(`TauCeti.IsCentreFunction`: measurable, with `c (K + x) = c K + x`) the laws of the centred grains
`K - c K` under their grain laws agree. -/
theorem identifiable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {κ' : Ω' → ℕ∞} {X' : Ω' → ℕ → EuclideanSpace ℝ (Fin d)}
    {G' : Ω' → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))} {γ' : ℝ}
    {Q' : Measure (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))}
    (h : IsBooleanModel P κ X G γ Q) (h' : IsBooleanModel P' κ' X' G' γ' Q')
    {c : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hc : IsCentreFunction c)
    (hT : ∀ C, IsCompact C →
      capacity P (booleanClosed κ X G) C = capacity P' (booleanClosed κ' X' G') C) :
    γ = γ' ∧ Q.map (fun K ↦ K.map (· - c K) (continuous_sub_right (c K))) =
      Q'.map (fun K ↦ K.map (· - c K) (continuous_sub_right (c K))) := by
  have := h.isProbabilityMeasure_grain
  have := h'.isProbabilityMeasure_grain
  -- The intensity measures of the translated grains agree, hence so do their centred forms.
  have hν := Measure.ext_of_nonemptyCompacts_inter_nonempty
    (ν := ((ENNReal.ofReal γ' • volume).prod Q').map NonemptyCompacts.shift)
    (fun C hC ↦ h.map_prod_setOf_inter_nonempty hC ▸ ENNReal.ofReal_ne_top)
    fun C hC ↦ by
      rw [h.map_prod_setOf_inter_nonempty hC, h'.map_prod_setOf_inter_nonempty hC, hT C hC]
  have hprod := congrArg (Measure.map fun K ↦ (c K, NonemptyCompacts.center c K)) hν
  rw [Measure.map_center_map_prod _ _ hc, Measure.map_center_map_prod _ _ hc] at hprod
  -- Evaluate both products on `B × A` with `B` the unit ball.
  have hB : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (Metric.measure_ball_pos _ _ one_pos).ne'
  have hB' : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hγ : γ = γ' := by
    have := congrArg (· (Metric.ball 0 1 ×ˢ univ)) hprod
    simp only [Measure.prod_prod, measure_univ, mul_one, smul_apply, smul_eq_mul] at this
    exact (ENNReal.ofReal_eq_ofReal_iff h.intensity_pos.le h'.intensity_pos.le).1
      ((ENNReal.mul_left_inj hB hB').1 this)
  refine ⟨hγ, ?_⟩
  simp only [← NonemptyCompacts.center_def]
  ext A -
  have := congrArg (· (Metric.ball 0 1 ×ˢ A)) hprod
  simp only [Measure.prod_prod, smul_apply, smul_eq_mul, ← hγ] at this
  exact (ENNReal.mul_right_inj
    (mul_ne_zero (ENNReal.ofReal_pos.2 h.intensity_pos).ne' hB)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB')).1 this

end IsBooleanModel

end TauCeti
