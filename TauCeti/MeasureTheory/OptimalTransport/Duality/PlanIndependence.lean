/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Duality.Basic
import TauCeti.Data.Real.Truncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Plan independence of split integrals

For the generalized dual objective of Beiglböck and Schachermayer, *Duality for Borel
measurable cost functions*, Theorem 2, the two potentials need not be integrable separately.
One integrates their sum against a finite-cost plan. We show why checking a finite value
on one such plan suffices for all of them.

As in the strong monotonicity argument in
`TauCeti.IsCoupling.isOptimalCoupling_of_ae_mem_dualContactSet`, truncate both potentials
symmetrically. Fatou's lemma applied to the slack under an integrable upper bound detects
integrability of the sum even when it changes sign.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {π σ : Measure (X × Y)} [IsFiniteMeasure μ]
  {φ : X → ℝ} {ψ : Y → ℝ}

private theorem truncated_split (hπ : IsCoupling π μ ν)
    (hφ : AEMeasurable φ μ) (hψ : AEMeasurable ψ ν) (n : ℕ) :
    let T := fun a : ℝ ↦ max (-(n : ℝ)) (min a n)
    Integrable (fun z ↦ T (φ z.1) + T (ψ z.2)) π ∧
      kantorovichDualValue μ ν (T ∘ φ) (T ∘ ψ) = ∫ z, T (φ z.1) + T (ψ z.2) ∂π := by
  intro T
  have : IsFiniteMeasure ν := ⟨hπ.measure_univ_eq ▸ measure_lt_top μ Set.univ⟩
  have hb (a : ℝ) : ‖T a‖ ≤ n := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_nonpos.mpr n.cast_nonneg |>.trans n.cast_nonneg)
      (min_le_right _ _)⟩
  have hf : Integrable (T ∘ φ) μ := .of_bound
    (aemeasurable_const.max (hφ.min aemeasurable_const)).aestronglyMeasurable n
    (ae_of_all _ fun x ↦ hb (φ x))
  have hg : Integrable (T ∘ ψ) ν := .of_bound
    (aemeasurable_const.max (hψ.min aemeasurable_const)).aestronglyMeasurable n
    (ae_of_all _ fun y ↦ hb (ψ y))
  exact ⟨hπ.integrable_add_split hf hg, kantorovichDualValue_eq_integral hπ hf hg⟩

/-- Symmetric truncations recover the integral of a split sum as a limit of ordinary
dual values. Only the sum needs to be integrable against the given plan. -/
theorem IsCoupling.tendsto_kantorovichDualValue_truncation (hπ : IsCoupling π μ ν)
    (hφ : AEMeasurable φ μ) (hψ : AEMeasurable ψ ν)
    (hint : Integrable (fun z ↦ φ z.1 + ψ z.2) π) :
    Tendsto (fun n : ℕ ↦ kantorovichDualValue μ ν
      (fun x ↦ max (-(n : ℝ)) (min (φ x) n)) (fun y ↦ max (-(n : ℝ)) (min (ψ y) n)))
      atTop (𝓝 (∫ z, φ z.1 + ψ z.2 ∂π)) := by
  let T (n : ℕ) (a : ℝ) := max (-(n : ℝ)) (min a n)
  let F (n : ℕ) (z : X × Y) := T n (φ z.1) + T n (ψ z.2)
  refine Tendsto.congr' (f₁ := fun n ↦ ∫ z, F n z ∂π)
    (Eventually.of_forall fun n ↦ (truncated_split hπ hφ hψ n).2.symm) ?_
  refine tendsto_integral_of_dominated_convergence _ (fun n ↦
    (truncated_split hπ hφ hψ n).1.aestronglyMeasurable) hint.abs ?_ ?_
  · intro n
    refine ae_of_all _ fun z ↦ ?_
    have odd (b : ℝ) : T n (-b) = -T n b := by
      simp only [T, max_def, min_def]
      split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Real.norm_eq_abs]
    have lip (a b : ℝ) : |T n a - T n b| ≤ |a - b| := by
      simp only [T, max_comm (-(n : ℝ))]
      exact (abs_max_sub_max_le_abs _ _ _).trans
        ((abs_min_sub_min_le_max _ _ _ _).trans (by simp))
    simpa only [odd, sub_neg_eq_add, F] using lip (φ z.1) (-ψ z.2)
  · refine ae_of_all _ fun z ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [Real.eventually_max_neg_min_eq (φ z.1),
      Real.eventually_max_neg_min_eq (ψ z.2)] with n hx hy
    simp only [F, T, hx, hy]

/-- Integrability of a split sum transfers to any other coupling on which its positive
part has finite integral. In particular this applies to every finite-cost plan for a
dual-feasible pair, even when the marginal integrals do not exist. -/
theorem IsCoupling.integrable_add_split_of_lintegral_ofReal_ne_top (hπ : IsCoupling π μ ν)
    (hφ : AEMeasurable φ μ) (hψ : AEMeasurable ψ ν)
    (hint : Integrable (fun z ↦ φ z.1 + ψ z.2) π) (hσ : IsCoupling σ μ ν)
    (hfin : (∫⁻ z, ENNReal.ofReal (φ z.1 + ψ z.2) ∂σ) ≠ ⊤) :
    Integrable (fun z ↦ φ z.1 + ψ z.2) σ := by
  let c (z : X × Y) := ENNReal.ofReal (φ z.1 + ψ z.2)
  have hc : AEMeasurable c σ := ENNReal.measurable_ofReal.comp_aemeasurable
    ((hφ.comp_quasiMeasurePreserving hσ.measurePreserving_fst.quasiMeasurePreserving).add
      (hψ.comp_quasiMeasurePreserving hσ.measurePreserving_snd.quasiMeasurePreserving))
  let T (n : ℕ) (a : ℝ) := max (-(n : ℝ)) (min a n)
  let S (z : X × Y) := (c z).toReal - (φ z.1 + ψ z.2)
  let G (n : ℕ) (z : X × Y) := (c z).toReal - (T n (φ z.1) + T n (ψ z.2))
  have hi := integrable_toReal_of_lintegral_ne_top hc hfin
  have hG (n) : Integrable (G n) σ := hi.sub (truncated_split hσ hφ hψ n).1
  have hpos (n) : 0 ≤ᵐ[σ] G n := by
    exact ae_of_all _ fun z ↦ sub_nonneg.mpr
      ((ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp
        (ENNReal.ofReal_max_neg_min_add_max_neg_min_le n.cast_nonneg _ _))
  have hlim : ∀ᵐ z ∂σ, Tendsto (fun n ↦ G n z) atTop (𝓝 (S z)) := by
    refine ae_of_all _ fun z ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [Real.eventually_max_neg_min_eq (φ z.1),
      Real.eventually_max_neg_min_eq (ψ z.2)] with n hx hy
    simp only [S, G, T, hx, hy]
  have hS : Integrable S σ := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n ↦ (hG n).aestronglyMeasurable) hlim, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hconv := (tendsto_const_nhds (x := ∫ z, (c z).toReal ∂σ)).sub
      (hπ.tendsto_kantorovichDualValue_truncation hφ hψ hint)
    have hnorm n : (∫⁻ z, ‖G n z‖ₑ ∂σ) = ENNReal.ofReal (∫ z, G n z ∂σ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hG n) (hpos n)]
      exact lintegral_congr_ae ((hpos n).mono fun z hz ↦ Real.eNorm_of_nonneg hz)
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r :=
      (∫ z, (c z).toReal ∂σ) - ∫ z, φ z.1 + ψ z.2 ∂π))
    rw [← (ENNReal.tendsto_ofReal hconv).liminf_eq]
    refine le_trans (b := liminf (fun n ↦ ∫⁻ z, ‖G n z‖ₑ ∂σ) atTop) ?_
      (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
    · exact (lintegral_congr_ae (hlim.mono fun z hz ↦ hz.eNorm.liminf_eq.symm)).le.trans
        (lintegral_liminf_le' fun n ↦ (hG n).aemeasurable.eNorm)
    · rw [hnorm]
      unfold G
      rw [integral_sub hi (truncated_split hσ hφ hψ n).1]
      exact le_of_eq (congrArg (fun r ↦ ENNReal.ofReal ((∫ z, (c z).toReal ∂σ) - r))
        (truncated_split hσ hφ hψ n).2.symm)
  refine (hi.sub hS).congr (ae_of_all _ fun z ↦ ?_)
  simp only [S, Pi.sub_apply, sub_sub_cancel]

/-- The integral of an integrable split sum depends only on the marginals, without
separate integrability assumptions on the potentials. -/
theorem IsCoupling.integral_add_split_eq (hπ : IsCoupling π μ ν)
    (hφ : AEMeasurable φ μ) (hψ : AEMeasurable ψ ν)
    (hint : Integrable (fun z ↦ φ z.1 + ψ z.2) π) (hσ : IsCoupling σ μ ν)
    (hint' : Integrable (fun z ↦ φ z.1 + ψ z.2) σ) :
    (∫ z, φ z.1 + ψ z.2 ∂π) = ∫ z, φ z.1 + ψ z.2 ∂σ :=
  tendsto_nhds_unique (hπ.tendsto_kantorovichDualValue_truncation hφ hψ hint)
    (hσ.tendsto_kantorovichDualValue_truncation hφ hψ hint')

end TauCeti
