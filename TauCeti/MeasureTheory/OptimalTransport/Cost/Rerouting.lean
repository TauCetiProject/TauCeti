/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture

/-!
# Cost savings under finite rerouting

Take a joint sample of pairs, each with law `π`. Permuting their targets when this improves the
total cost, and retaining the original pairs otherwise, preserves the aggregate marginals.
Consequently the expected saving is at most the number of sampled pairs times the gap between
the cost of `π` and the optimal transport value. The joint law can correlate the pairs arbitrarily.

For cyclic permutations, this is the gain estimate used to bound the required subsidies in
Beiglböck and Schachermayer, *Duality for Borel measurable cost functions*, arXiv:0807.1468v1,
Lemma 3.4. Using extended nonnegative costs lets us ignore a proposed rerouting of infinite
cost directly.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {c : X × Y → ℝ≥0∞} {κ : Measure (ι → X × Y)} {π : Measure (X × Y)}
  {μ : Measure X} {ν : Measure Y}

/-- Rerouting the targets on a measurable set of tuples preserves the aggregate marginals.
Outside this set the original pairing is retained. -/
private theorem isCoupling_sum_map_restrict_add (κ : Measure (ι → X × Y))
    (σ : Equiv.Perm ι) {s : Set (ι → X × Y)} (hs : MeasurableSet s) :
    IsCoupling
      ((Measure.sum fun i ↦ (κ.restrict s).map fun w ↦ ((w i).1, (w (σ i)).2)) +
        (Measure.sum fun i ↦ (κ.restrict sᶜ).map (Function.eval i)))
      (Measure.sum fun i ↦ κ.map (Function.eval i)).fst
      (Measure.sum fun i ↦ κ.map (Function.eval i)).snd := by
  have hsplit :
      (Measure.sum fun i ↦ (κ.restrict s).map (Function.eval i)) +
        (Measure.sum fun i ↦ (κ.restrict sᶜ).map (Function.eval i)) =
          Measure.sum fun i ↦ κ.map (Function.eval i) := by
    rw [Measure.sum_add_sum]
    simp_rw [← Measure.map_add _ _ (measurable_pi_apply _), Measure.restrict_add_restrict_compl hs]
  let rest := Measure.sum fun i ↦ (κ.restrict sᶜ).map (Function.eval i)
  have hrest : IsCoupling rest rest.fst rest.snd := ⟨rfl, rfl⟩
  have h := (isCoupling_sum_map_permute (κ.restrict s) σ).add hrest
  dsimp only [rest] at h
  rwa [← Measure.fst_add, ← Measure.snd_add, hsplit] at h

variable [Fintype ι]

/-- The expected positive saving from permuting the targets of finitely many pairs drawn with
common law `π` is bounded by the sample size times the suboptimality of `π`. The joint law
`κ` may correlate the pairs. The original plan must have finite cost, but the cost function
may take the value `∞`. -/
theorem IsCoupling.lintegral_rerouting_gain_le (hπ : IsCoupling π μ ν) (hc : Measurable c)
    (hfin : (∫⁻ z, c z ∂π) ≠ ∞)
    (hκ : Measure.IsMultiCoupling κ (fun _ : ι ↦ π)) (σ : Equiv.Perm ι) :
    (∫⁻ w, (∑ i, c (w i)) - ∑ i, c ((w i).1, (w (σ i)).2) ∂κ) ≤
      (Fintype.card ι : ℝ≥0∞) * ((∫⁻ z, c z ∂π) - transportCost c μ ν) := by
  let f (i : ι) (w : ι → X × Y) := ((w i).1, (w (σ i)).2)
  have hf i : Measurable (f i) := (measurable_pi_apply i).fst.prodMk (measurable_pi_apply _).snd
  let originalCost (w : ι → X × Y) := ∑ i, c (w i)
  let permutedCost (w : ι → X × Y) := ∑ i, c (f i w)
  have hold : Measurable originalCost :=
    Finset.measurable_sum _ fun i _ ↦ hc.comp (measurable_pi_apply i)
  have hnew : Measurable permutedCost := Finset.measurable_sum _ fun i _ ↦ hc.comp (hf i)
  -- Reroute only the tuples for which the cost strictly decreases.
  let s := {w | permutedCost w < originalCost w}
  have hs : MeasurableSet s := measurableSet_lt hnew hold
  let ρ := (Measure.sum fun i ↦ (κ.restrict s).map (f i)) +
    (Measure.sum fun i ↦ (κ.restrict sᶜ).map (Function.eval i))
  have hsum : (Measure.sum fun i ↦ κ.map (Function.eval i)) =
      (Fintype.card ι : ℝ≥0∞) • π := by
    simp [Measure.sum_fintype, hκ.marginal_eq, Nat.cast_smul_eq_nsmul]
  have hscaled := hπ.smul (Fintype.card ι : ℝ≥0∞)
  have hρ : IsCoupling ρ ((Fintype.card ι : ℝ≥0∞) • μ) ((Fintype.card ι : ℝ≥0∞) • ν) := by
    simpa only [ρ, f, hsum, hscaled.fst_eq, hscaled.snd_eq] using
      isCoupling_sum_map_restrict_add κ σ hs
  have hlintegral (η : Measure (ι → X × Y)) (g : ι → (ι → X × Y) → X × Y)
      (hg : ∀ i, Measurable (g i)) :
      ∫⁻ z, c z ∂(Measure.sum fun i ↦ η.map (g i)) = ∫⁻ w, ∑ i, c (g i w) ∂η := by
    rw [Measure.sum_fintype, lintegral_finsetSum_measure]
    simp_rw [lintegral_map hc (hg _)]
    exact (lintegral_finsetSum _ fun i _ ↦ hc.comp (hg i)).symm
  have hcost : (∫⁻ z, c z ∂ρ) = ∫⁻ w, min (originalCost w) (permutedCost w) ∂κ := by
    rw [lintegral_add_measure, hlintegral _ _ hf,
      hlintegral _ _ measurable_pi_apply,
      ← lintegral_add_compl (fun w ↦ min (originalCost w) (permutedCost w)) hs]
    congr 1
    · exact lintegral_congr_ae ((ae_restrict_mem hs).mono fun w hw ↦ (min_eq_right hw.le).symm)
    · exact lintegral_congr_ae ((ae_restrict_mem hs.compl).mono fun w hw ↦
        (min_eq_left (le_of_not_gt hw)).symm)
  have holdIntegral : (∫⁻ w, originalCost w ∂κ) = (Fintype.card ι : ℝ≥0∞) * ∫⁻ z, c z ∂π := by
    rw [← hlintegral κ _ measurable_pi_apply, hsum, lintegral_smul_measure]
    rfl
  have hle := transportCost_le_lintegral hρ c
  rw [transportCost_smul (ENNReal.natCast_ne_top _), hcost] at hle
  have hmin : (∫⁻ w, min (originalCost w) (permutedCost w) ∂κ) ≠ ∞ :=
    ne_top_of_le_ne_top (holdIntegral ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
      (lintegral_mono fun _ ↦ min_le_left _ _)
  calc
    _ = ∫⁻ w, originalCost w - min (originalCost w) (permutedCost w) ∂κ :=
      lintegral_congr fun _ ↦ tsub_eq_tsub_min _ _
    _ ≤ _ := by
      rw [lintegral_sub (hold.min hnew) hmin (ae_of_all _ fun _ ↦ min_le_left _ _),
        holdIntegral, ENNReal.mul_sub (fun _ _ ↦ ENNReal.natCast_ne_top _)]
      exact tsub_le_tsub_left hle _

end TauCeti
