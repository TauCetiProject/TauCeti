/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomClosedSet.BooleanModel.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Covariance and contact distribution of the Boolean model

For a Boolean model `Ξ` in `ℝ^d` with intensity `γ` and grain law `Q`, write
`p = 1 − exp(−γ ∫ λ_d(K) dQ)` for its volume fraction. This file computes

* the **covariance**, the probability that two points lie in `Ξ`:
  `P(x ∈ Ξ, y ∈ Ξ) = 2p − 1 + (1 − p)² exp(γ ∫ λ_d(K ∩ (K + x − y)) dQ)`;
* the **contact distribution** for a compact structuring element `B`: for every real `r`,
  `p < 1` and `1 − P(0 ∉ Ξ + r B) / P(0 ∉ Ξ) = 1 − exp(−γ [∫ λ_d(K + r B) dQ − ∫ λ_d(K) dQ])`.

Both follow from the probability `exp(−γ ∫ λ_d(K − C) dQ)` that `Ξ` misses a compact set `C`
(`TauCeti.IsBooleanModel.measureReal_setOf_disjoint`), with `C = {x, y}` and `C = −r B`.

## Main results

* `TauCeti.IsBooleanModel.covariance`: the covariance of the Boolean model.
* `TauCeti.IsBooleanModel.contactDistribution`: the contact distribution of the Boolean model.
* `MeasureTheory.Measure.measure_sub_pair_add_measure_inter_vadd`: for a translation-invariant
  measure, `μ(K − {x, y}) + μ(K ∩ (K + x − y)) = 2 μ(K)`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS Textbooks 7, Cambridge
  University Press, 2018, Theorem 17.8 and (17.13), p. 183.
* S. N. Chiu, D. Stoyan, W. S. Kendall and J. Mecke, *Stochastic Geometry and its
  Applications*, 3rd ed., Wiley, 2013, (3.18), p. 74, and (3.28)–(3.30), pp. 77–78.
* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 9.1.1
  and (9.5), p. 380.

The covariance and the contact distribution are adapted from B. Braams, `lean-MSSS`,
`MSSS/StochasticGeometry/RandomClosedSets.lean` (<https://github.com/bjbraams/lean-MSSS>),
where the grains are closed sets with the Fell σ-algebra.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Pointwise

attribute [local instance] TauCeti.compactsMeasurableSpace

/-- For a measure `μ` invariant under translation and a measurable set `K`, the measure of
`K − {x, y} = (K − x) ∪ (K − y)` and that of the overlap `K ∩ (K + (x − y))` add up to
`2 μ(K)`: inclusion–exclusion for the two translates of `K`. -/
theorem MeasureTheory.Measure.measure_sub_pair_add_measure_inter_vadd {E : Type*}
    [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd E] (μ : Measure E)
    [μ.IsAddLeftInvariant] {K : Set E} (hK : MeasurableSet K) (x y : E) :
    μ (K - {x, y}) + μ (K ∩ ((x - y) +ᵥ K)) = 2 * μ K := by
  have hpair : K - {x, y} = (-x +ᵥ K) ∪ (-y +ᵥ K) := by
    ext z
    simp only [Set.mem_sub, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨k, hk, b, rfl | rfl, rfl⟩
      exacts [Or.inl ⟨k, hk, by abel⟩, Or.inr ⟨k, hk, by abel⟩]
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      exacts [⟨k, hk, x, Or.inl rfl, by abel⟩, ⟨k, hk, y, Or.inr rfl, by abel⟩]
  have hinter : (-x +ᵥ K) ∩ (-y +ᵥ K) = -x +ᵥ (K ∩ ((x - y) +ᵥ K)) := by
    rw [Set.vadd_set_inter, vadd_vadd, show -x + (x - y) = -y by abel]
  rw [hpair, ← measure_vadd μ (-x) (K ∩ _), ← hinter,
    measure_union_add_inter _ (hK.const_vadd _), measure_vadd, measure_vadd, two_mul]

namespace TauCeti.IsBooleanModel

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Ω → ℕ∞} {X : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
  {G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin d))} {γ : ℝ}
  {Q : Measure (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))}

/-- **Covariance of a Boolean model.** With `p = 1 − exp(−γ ∫ λ_d(K) dQ)` the volume fraction,
two points `x` and `y` both lie in the closed union set with probability
`2p − 1 + (1 − p)² exp(γ ∫ λ_d(K ∩ (K + x − y)) dQ)`. -/
theorem covariance (h : IsBooleanModel P κ X G γ Q) (x y : EuclideanSpace ℝ (Fin d)) :
    (P {ω | x ∈ (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) ∧
        y ∈ (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))}).toReal =
      2 * (1 - Real.exp (-(γ * (∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q).toReal))) -
          1 +
        Real.exp (-(γ * (∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q).toReal)) ^ 2 *
          Real.exp (γ * (∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) ∩
            ((x - y) +ᵥ (K : Set (EuclideanSpace ℝ (Fin d))))) ∂Q).toReal) := by
  have := h.isProbabilityMeasure_grain
  set A := {ω | x ∈ (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))}
  set B := {ω | y ∈ (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))}
  have hB : NullMeasurableSet B P := by
    convert (h.nullMeasurableSet_setOf_disjoint isClosed_singleton (C := {y})).compl using 1
    ext ω
    simp [B, Set.disjoint_singleton_right]
  have hAB : (A ∪ B)ᶜ =
      {ω | Disjoint (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) {x, y}} := by
    ext ω
    simp [A, B, Set.disjoint_insert_right, Set.disjoint_singleton_right]
  have hunion : P.real (A ∪ B) = 1 - Real.exp (-(γ * (∫⁻ K, volume
      ((K : Set (EuclideanSpace ℝ (Fin d))) - {x, y}) ∂Q).toReal)) := by
    have hxy : IsCompact ({x, y} : Set (EuclideanSpace ℝ (Fin d))) :=
      isCompact_singleton.insert x
    rw [← h.measureReal_setOf_disjoint hxy, ← hAB, probReal_compl_eq_one_sub₀ (by
        rw [← NullMeasurableSet.compl_iff, hAB]
        exact h.nullMeasurableSet_setOf_disjoint hxy.isClosed), sub_sub_cancel]
  have hfin := h.meanVolume_lt_top {0} isCompact_singleton
  simp only [add_singleton, add_zero, image_id'] at hfin
  have hsum := lintegral_add_left (μ := Q) (Measure.measurable_measure_coe_sub volume
    (measurableSet_setOf_vadd_inter_nonempty ((isCompact_singleton (x := y)).insert x).isClosed))
    fun K ↦ volume ((K : Set (EuclideanSpace ℝ (Fin d))) ∩
      ((x - y) +ᵥ (K : Set (EuclideanSpace ℝ (Fin d)))))
  rw [lintegral_congr fun K ↦ Measure.measure_sub_pair_add_measure_inter_vadd volume
    K.isCompact.measurableSet x y, lintegral_const_mul' _ _ (by simp)] at hsum
  have hne := (ENNReal.mul_lt_top (ENNReal.ofNat_lt_top (n := 2)) hfin).ne
  rw [hsum] at hne
  have hreal := congrArg ENNReal.toReal hsum.symm
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.1 hne).1 (ENNReal.add_ne_top.1 hne).2,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  have hsplit := measureReal_union_add_inter₀ (s := A) hB (measure_ne_top P A) (measure_ne_top P B)
  have hA' : P.real A = _ := h.volumeFraction x
  have hB' : P.real B = _ := h.volumeFraction y
  rw [hunion, hA', hB'] at hsplit
  have hexp : Real.exp (-(γ * (∫⁻ K, volume
      ((K : Set (EuclideanSpace ℝ (Fin d))) - {x, y}) ∂Q).toReal)) =
      Real.exp (-(γ * (∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q).toReal)) ^ 2 *
        Real.exp (γ * (∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) ∩
          ((x - y) +ᵥ (K : Set (EuclideanSpace ℝ (Fin d))))) ∂Q).toReal) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, eq_sub_of_add_eq hreal]
    ring_nf
  change P.real (A ∩ B) = _
  linarith

/-- **Contact distribution of a Boolean model.** For a compact set `B` and every real `r`, the
volume fraction is below `1`, and
`1 − P(0 ∉ Ξ + r B) / P(0 ∉ Ξ) = 1 − exp(−γ [∫ λ_d(K + r B) dQ − ∫ λ_d(K) dQ])`. For `B` convex
with `0 ∈ B` and `r ≥ 0` this is the contact distribution function `H_B(r)`; for `B = ∅` the left
side is not a probability. -/
theorem contactDistribution (h : IsBooleanModel P κ X G γ Q)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsCompact B) (r : ℝ) :
    (P {ω | (0 : EuclideanSpace ℝ (Fin d)) ∈
        (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))}).toReal < 1 ∧
      1 - (P {ω | (0 : EuclideanSpace ℝ (Fin d)) ∉
          (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) + r • B}).toReal /
          (P {ω | (0 : EuclideanSpace ℝ (Fin d)) ∉
            (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))}).toReal =
        1 - Real.exp (-(γ *
          ((∫⁻ K, volume ((K : Set (EuclideanSpace ℝ (Fin d))) + r • B) ∂Q).toReal -
            (∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂Q).toReal))) := by
  have hmiss0 : {ω | (0 : EuclideanSpace ℝ (Fin d)) ∉
      (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d)))} =
      {ω | Disjoint (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) {0}} := by
    ext ω
    simp [Set.disjoint_singleton_right]
  have hmissB : {ω | (0 : EuclideanSpace ℝ (Fin d)) ∉
      (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) + r • B} =
      {ω | Disjoint (booleanClosed κ X G ω : Set (EuclideanSpace ℝ (Fin d))) (-(r • B))} := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_add, Set.disjoint_left, Set.mem_neg, not_exists, not_and]
    refine forall_congr' fun u ↦ forall_congr' fun _ ↦ ⟨fun H hv ↦ H _ hv ?_, fun H v hv h0 ↦
      H ?_⟩
    · exact add_neg_cancel u
    · rwa [neg_eq_of_add_eq_zero_right h0]
  rw [h.volumeFraction 0, hmiss0, hmissB, ← measureReal_def, ← measureReal_def,
    h.measureReal_setOf_disjoint isCompact_singleton,
    h.measureReal_setOf_disjoint (hB.smul r).neg, ← Real.exp_sub]
  simp_rw [sub_neg_eq_add, sub_singleton, sub_zero, image_id']
  refine ⟨sub_lt_self _ (Real.exp_pos _), ?_⟩
  congr 3
  ring

end TauCeti.IsBooleanModel
