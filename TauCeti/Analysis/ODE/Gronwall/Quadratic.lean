/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# A quadratic Grönwall inequality

Energy estimates for evolution equations with a forcing `G` that is only integrable in time bound
the square of a norm `φ` by an integral in which `φ` also occurs linearly:

`φ(s)² + ψ(s) ≤ X + ∫ₐˢ (K φ² + 2 G φ)`,

where `ψ ≥ 0` is the dissipation up to time `s`. This file proves that then

`φ(t)² + ψ(t) ≤ 2 e^{K (t - a)} X + 4 e^{2 K (t - a)} (∫ₐᵗ G)²`

(`TauCeti.sq_add_le_of_sq_add_le_add_integral`). Only the integral of `G` enters, not that of `G²`.
For `ψ = 0` the inequality goes back to Ou-Iang, and for `K ≠ 0` to Dafermos. They obtain a sharper
bound for `φ` by differentiating the right-hand side. The proof here bounds the linear term by the
maximum of `φ`, applies the linear Grönwall inequality and absorbs the maximum.

## References

* L. Ou-Iang, *The boundedness of solutions of linear differential equations `y'' + A(t)y = 0`*,
  Shuxue Jinzhan **3** (1957), 409–415.
* C. M. Dafermos, *The second law of thermodynamics and stability*, Arch. Rational Mech. Anal.
  **70** (1979), 167–179.
-/

public section

open MeasureTheory Set Real

namespace TauCeti

/-- **A quadratic Grönwall inequality.** Let `φ` and `ψ` be nonnegative and continuous on `[a, t]`,
let `G` be nonnegative and integrable there, and let `K ≥ 0`. If
`φ(s)² + ψ(s) ≤ X + ∫ₐˢ (K φ² + 2 G φ)` for every `s ∈ [a, t]`, then
`φ(t)² + ψ(t) ≤ 2 e^{K (t - a)} X + 4 (e^{K (t - a)} ∫ₐᵗ G)²`. -/
theorem sq_add_le_of_sq_add_le_add_integral {φ ψ G : ℝ → ℝ} {a t K X : ℝ} (hat : a ≤ t)
    (hφ : ContinuousOn φ (Icc a t)) (hψ : ContinuousOn ψ (Icc a t))
    (hφ0 : ∀ s ∈ Icc a t, 0 ≤ φ s) (hψ0 : ∀ s ∈ Icc a t, 0 ≤ ψ s)
    (hG : IntervalIntegrable G volume a t) (hG0 : ∀ s ∈ Icc a t, 0 ≤ G s) (hK : 0 ≤ K)
    (h : ∀ s ∈ Icc a t, φ s ^ 2 + ψ s ≤ X + ∫ r in a..s, (K * φ r ^ 2 + 2 * (G r * φ r))) :
    φ t ^ 2 + ψ t ≤ 2 * exp (K * (t - a)) * X +
      4 * (exp (K * (t - a)) * ∫ r in a..t, G r) ^ 2 := by
  -- Let `M` be the maximum of `φ` on `[a, t]`.
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hat) hφ
  have hM (s : ℝ) (hs : s ∈ Icc a t) : φ s ≤ φ s₀ := hmax hs
  set Γ := ∫ r in a..t, G r
  set E := exp (K * (t - a))
  have hχ : ContinuousOn (fun s ↦ φ s ^ 2 + ψ s) (Icc a t) := (hφ.pow 2).add hψ
  -- Bounding the linear term by `M` gives a linear integral inequality for `φ² + ψ`.
  have hbound : ∀ s ∈ Icc a t,
      φ s ^ 2 + ψ s ≤ (X + 2 * (φ s₀ * Γ)) + K * ∫ r in a..s, (φ r ^ 2 + ψ r) := by
    intro s hs
    have hsub : Icc a s ⊆ Icc a t := Icc_subset_Icc_right hs.2
    have hGs : IntervalIntegrable G volume a s :=
      hG.mono_set (by simpa [uIcc_of_le hs.1, uIcc_of_le hat] using hsub)
    have hχs := ((hχ.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs.1)
    have hle : ∫ r in a..s, (K * φ r ^ 2 + 2 * (G r * φ r)) ≤
        ∫ r in a..s, (K * (φ r ^ 2 + ψ r) + 2 * φ s₀ * G r) := by
      refine intervalIntegral.integral_mono_on hs.1 ?_
        ((hχs.const_mul K).add (hGs.const_mul _)) fun r hr ↦ ?_
      · exact ((((hφ.mono hsub).pow 2).intervalIntegrable_of_Icc hs.1).const_mul K).add
          ((hGs.mul_continuousOn (by simpa [uIcc_of_le hs.1] using hφ.mono hsub)).const_mul 2)
      · nlinarith [mul_nonneg hK (hψ0 r (hsub hr)),
          mul_le_mul_of_nonneg_left (hM r (hsub hr)) (hG0 r (hsub hr))]
    rw [intervalIntegral.integral_add (hχs.const_mul K) (hGs.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
    have hΓ : ∫ r in a..s, G r ≤ Γ := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦
        hG0 r (Ioc_subset_Icc_self hr))) hG
    nlinarith [h s hs, mul_le_mul_of_nonneg_left hΓ (hφ0 s₀ hs₀)]
  have hc : 0 ≤ X + 2 * (φ s₀ * Γ) := by
    have := hbound a (left_mem_Icc.2 hat)
    simp only [intervalIntegral.integral_same, mul_zero, add_zero] at this
    nlinarith [hψ0 a (left_mem_Icc.2 hat)]
  -- By the linear Grönwall inequality, `φ² + ψ ≤ E (X + 2 M Γ)` on `[a, t]`.
  have hgr (s : ℝ) (hs : s ∈ Icc a t) : φ s ^ 2 + ψ s ≤ (X + 2 * (φ s₀ * Γ)) * E := by
    refine (le_mul_exp_of_le_add_mul_integral hχ.integrableOn_Icc hK
      (ae_restrict_of_forall_mem measurableSet_Icc hbound) hs (hbound s hs)).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by gcongr; exact hs.2)) hc
  -- At the maximum this bounds `M`, because `2 E M Γ ≤ M² / 2 + 2 (E Γ)²`.
  nlinarith [hgr t (right_mem_Icc.2 hat), hgr s₀ hs₀, hψ0 s₀ hs₀,
    sq_nonneg (φ s₀ - 2 * (E * Γ))]

end TauCeti
