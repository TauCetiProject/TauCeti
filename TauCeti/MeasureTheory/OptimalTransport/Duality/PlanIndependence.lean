/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Duality.Basic
import TauCeti.Algebra.Order.Group.Lattice
import TauCeti.Data.Real.Truncation
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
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

/-- Symmetric truncations recover the integral of a split sum as a limit of ordinary
dual values. Only the sum needs to be integrable against the given plan. -/
theorem IsCoupling.tendsto_kantorovichDualValue_max_neg_min (hπ : IsCoupling π μ ν)
    (hφ : AEMeasurable φ μ) (hψ : AEMeasurable ψ ν)
    (hint : Integrable (fun z ↦ φ z.1 + ψ z.2) π) :
    Tendsto (fun n : ℕ ↦ kantorovichDualValue μ ν
      (fun x ↦ max (-(n : ℝ)) (min (φ x) n)) (fun y ↦ max (-(n : ℝ)) (min (ψ y) n)))
      atTop (𝓝 (∫ z, φ z.1 + ψ z.2 ∂π)) := by
  let T (n : ℕ) (a : ℝ) := max (-(n : ℝ)) (min a n)
  let F (n : ℕ) (z : X × Y) := T n (φ z.1) + T n (ψ z.2)
  refine Tendsto.congr' (f₁ := fun n ↦ ∫ z, F n z ∂π)
    (Eventually.of_forall fun n ↦
      (hπ.kantorovichDualValue_max_neg_min_eq_integral hφ hψ n).symm) ?_
  refine tendsto_integral_of_dominated_convergence _ (fun n ↦
    (hπ.integrable_add_split_max_neg_min hφ hψ n).aestronglyMeasurable) hint.abs ?_ ?_
  · intro n
    refine ae_of_all _ fun z ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_neg_sup_inf_add_neg_sup_inf_le n.cast_nonneg _ _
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
  have hT (n : ℕ) := hσ.integrable_add_split_max_neg_min hφ hψ n
  have hG (n) : Integrable (G n) σ := hi.sub (hT n)
  have hpos (n) : 0 ≤ᵐ[σ] G n := by
    exact ae_of_all _ fun z ↦ sub_nonneg.mpr
      ((ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp
        (ENNReal.ofReal_max_neg_min_add_max_neg_min_le n.cast_nonneg _ _))
  have hlim : ∀ᵐ z ∂σ, Tendsto (fun n ↦ G n z) atTop (𝓝 (S z)) := by
    refine ae_of_all _ fun z ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [Real.eventually_max_neg_min_eq (φ z.1),
      Real.eventually_max_neg_min_eq (ψ z.2)] with n hx hy
    simp only [S, G, T, hx, hy]
  -- Convergence on π bounds the slack integrals on σ, so Fatou gives integrability.
  have hconv := (tendsto_const_nhds (x := ∫ z, (c z).toReal ∂σ)).sub
    (hπ.tendsto_kantorovichDualValue_max_neg_min hφ hψ hint)
  obtain ⟨B, hB⟩ := hconv.isBoundedUnder_le.eventually_le
  have hS : Integrable S σ := by
    refine integrable_of_tendsto_of_integral_le (D := B) (.of_forall hG) (.of_forall hpos) hlim
      (hB.frequently.mono fun n hn ↦ ?_)
    unfold G
    rw [integral_sub hi (hT n), ← hσ.kantorovichDualValue_max_neg_min_eq_integral hφ hψ]
    exact hn
  refine (hi.sub hS).congr (ae_of_all _ fun z ↦ ?_)
  simp only [S, Pi.sub_apply, sub_sub_cancel]

/-- The integral of an integrable split sum depends only on the marginals, without
separate integrability assumptions on the potentials. -/
theorem IsCoupling.integral_add_split_eq (hπ : IsCoupling π μ ν)
    (hφ : AEMeasurable φ μ) (hψ : AEMeasurable ψ ν)
    (hint : Integrable (fun z ↦ φ z.1 + ψ z.2) π) (hσ : IsCoupling σ μ ν)
    (hint' : Integrable (fun z ↦ φ z.1 + ψ z.2) σ) :
    (∫ z, φ z.1 + ψ z.2 ∂π) = ∫ z, φ z.1 + ψ z.2 ∂σ :=
  tendsto_nhds_unique (hπ.tendsto_kantorovichDualValue_max_neg_min hφ hψ hint)
    (hσ.tendsto_kantorovichDualValue_max_neg_min hφ hψ hint')

end TauCeti
