/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Banach's fixed point theorem in `L∞` through pointwise estimates

Let `V` assign to each `z ∈ L∞(μ)` an essentially bounded function `V z`. If, for some `K < 1`,
`‖V z₁ - V z₂‖ ≤ K ‖z₁ - z₂‖` almost everywhere for all `z₁, z₂`, then `V` induces a contraction of
the complete space `L∞(μ)`, and its fixed point is a class `z` with `V z = z` almost everywhere and
`‖z‖ ≤ M / (1 - K)` whenever `‖V 0‖ ≤ M` almost everywhere
(`MeasureTheory.Lp.exists_ae_eq_and_norm_le_of_ae_norm_sub_le`).

The hypotheses and the conclusion are pointwise almost everywhere statements, so the theorem
applies to maps given by a construction on functions, such as a solution operator whose values
are only determined almost everywhere. This is the form in which a linear equation with a small
zeroth-order perturbation `c z` is solved: the perturbation is moved to the right-hand side, and the
solution operator of the unperturbed equation, applied to the datum minus `c z`, is a contraction
when the perturbation is small.

The translation between the norm of `L∞(μ)` and almost everywhere bounds is
`MeasureTheory.Lp.ae_norm_le_norm_top` and Mathlib's `MeasureTheory.Lp.norm_le_of_ae_bound_top`.
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory.Lp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

/-- **Banach's fixed point theorem in `L∞`, through pointwise estimates.** Let `V` assign to each
`z ∈ L∞(μ)` an essentially bounded function `V z`, such that for some `K < 1`, almost everywhere
`‖V z₁ - V z₂‖ ≤ K ‖z₁ - z₂‖`, and let `‖V 0‖ ≤ M` almost everywhere. Then some `z ∈ L∞(μ)`
satisfies `V z = z` almost everywhere, with `‖z‖ ≤ M / (1 - K)`. -/
theorem exists_ae_eq_and_norm_le_of_ae_norm_sub_le [CompleteSpace E] {V : Lp E ∞ μ → α → E}
    {K : ℝ≥0} (hK : K < 1) {M : ℝ} (hM : 0 ≤ M) (hV : ∀ z, MemLp (V z) ∞ μ)
    (hlip : ∀ z₁ z₂, ∀ᵐ x ∂μ, ‖V z₁ x - V z₂ x‖ ≤ K * ‖z₁ - z₂‖)
    (h0 : ∀ᵐ x ∂μ, ‖V 0 x‖ ≤ M) :
    ∃ z : Lp E ∞ μ, V z =ᵐ[μ] z ∧ ‖z‖ ≤ M / (1 - K) := by
  set Φ : Lp E ∞ μ → Lp E ∞ μ := fun z => (hV z).toLp _
  have hΦ : ContractingWith K Φ := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_⟩
    rw [_root_.dist_eq_norm, _root_.dist_eq_norm]
    refine Lp.norm_le_of_ae_bound_top (by positivity) ?_
    filter_upwards [Lp.coeFn_sub (Φ z₁) (Φ z₂), (hV z₁).coeFn_toLp, (hV z₂).coeFn_toLp,
      hlip z₁ z₂] with x h₁ h₂ h₃ h₄
    rwa [h₁, Pi.sub_apply, h₂, h₃]
  set z := ContractingWith.fixedPoint Φ hΦ
  have hz : Φ z = z := hΦ.fixedPoint_isFixedPt
  refine ⟨z, ?_, ?_⟩
  · have h := (hV z).coeFn_toLp
    rw [show (hV z).toLp _ = z from hz] at h
    exact h.symm
  · have hd := hΦ.dist_fixedPoint_le 0
    rw [dist_zero_left, dist_zero_left] at hd
    refine hd.trans (div_le_div_of_nonneg_right (Lp.norm_le_of_ae_bound_top hM ?_)
      (sub_nonneg.2 (by exact_mod_cast hK.le)))
    filter_upwards [(hV 0).coeFn_toLp, h0] with x h₁ h₂
    rwa [h₁]

end MeasureTheory.Lp
