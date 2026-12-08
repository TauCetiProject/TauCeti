/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.Control
public import TauCeti.Topology.EMetricSpace.RVariation.Continuity

/-!
# The control given by variation

A continuous path of finite `p`-variation yields a control by taking the `p`-th power of its
variation on each subinterval. This is the control that lets the sewing lemma use variation
bounds on the integrator and integrand.

See Friz–Victoir, *Multidimensional Stochastic Processes as Rough Paths*, Proposition 5.8.
-/

public section

open Set
open scoped ENNReal NNReal

namespace TauCeti

/-- The powered variation of a continuous path of finite variation defines a control on the
underlying interval. -/
theorem exists_controlOn_rEVariationOn {α E : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [PseudoEMetricSpace E] {a b : α} {p : ℝ≥0} (hp : 0 < p)
    {f : α → E} (hf : ContinuousOn f (Icc a b))
    (hfin : rEVariationOn (p : ℝ≥0∞) f (Icc a b) ≠ ⊤) :
    ∃ ω : ControlOn α (Icc a b), ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      (ω.toFun s t : ℝ≥0∞) = rEVariationOn (p : ℝ≥0∞) f (Icc s t) ^ (p : ℝ) := by
  have hp' : (0 : ℝ) < p := hp
  let v (s t : α) := rEVariationOn (p : ℝ≥0∞) f (Icc s t) ^ (p : ℝ)
  have hne {s t : α} (hs : a ≤ s) (ht : t ≤ b) : v s t ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp'.le <|
      ne_top_of_le_ne_top hfin (rEVariationOn.mono _ _ (Icc_subset_Icc hs ht))
  refine ⟨{
    toFun := fun s t ↦ (v s t).toNNReal
    zero_diag := fun {s} ↦ by
      simp [v, ENNReal.zero_rpow_of_pos hp']
    superadd := ?_
    continuous := ?_ }, ?_⟩
  · intro s hs u hu t ht hsu hut
    apply ENNReal.coe_le_coe.mp
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal (hne hs.1 hu.2),
      ENNReal.coe_toNNReal (hne hu.1 ht.2), ENNReal.coe_toNNReal (hne hs.1 ht.2)]
    exact rEVariationOn.rpow_Icc_add_rpow_Icc_le hp f hsu hut
  · intro x hx
    exact (ENNReal.tendsto_toNNReal (hne hx.1.1.1 hx.1.2.2)).comp
      ((continuousOn_rEVariationOn_Icc hp hf hfin x hx).ennrpow_const (p : ℝ))
  · intro s hs t ht _
    exact ENNReal.coe_toNNReal (hne hs.1 ht.2)

end TauCeti
