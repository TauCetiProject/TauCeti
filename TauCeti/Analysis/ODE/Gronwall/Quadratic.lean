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
maximum of `φ`, applies the linear Grönwall inequality and absorbs the maximum. The dissipation
`ψ` occurs only on the left, so nothing but its nonnegativity is needed.

## References

* L. Ou-Iang, *The boundedness of solutions of linear differential equations `y'' + A(t)y = 0`*,
  Shuxue Jinzhan **3** (1957), 409–415.
* C. M. Dafermos, *The second law of thermodynamics and stability*, Arch. Rational Mech. Anal.
  **70** (1979), 167–179.
-/

public section

open MeasureTheory Set Real

namespace TauCeti

/-- The linear Grönwall inequality with an additional nonnegative term `ψ` on the left, which need
not be measurable. It is the inequality for the function equal to `x + ψ` at `t` and to `x`
elsewhere. -/
private theorem add_le_mul_exp_of_add_le_add_mul_integral {x ψ : ℝ → ℝ} {a b c K t : ℝ}
    (hx : IntegrableOn x (Icc a b)) (hψ : ∀ s ∈ Icc a b, 0 ≤ ψ s) (hK : 0 ≤ K)
    (h : ∀ s ∈ Icc a b, x s + ψ s ≤ c + K * ∫ r in a..s, x r) (ht : t ∈ Icc a b) :
    x t + ψ t ≤ c * exp (K * (t - a)) := by
  have hae : Function.update x t (x t + ψ t) =ᵐ[volume] x := by
    filter_upwards [volume.ae_ne t] with r hr using Function.update_of_ne hr _ _
  have hint (s : ℝ) : ∫ r in a..s, Function.update x t (x t + ψ t) r = ∫ r in a..s, x r :=
    intervalIntegral.integral_congr_ae (hae.mono fun r hr _ ↦ hr)
  have key := le_mul_exp_of_le_add_mul_integral (φ := Function.update x t (x t + ψ t))
    (hx.congr (ae_restrict_of_ae hae.symm)) hK ?_ ht (by simpa [hint] using h t ht)
  · simpa using key
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with s hs hsI
  rw [hs, hint]
  exact (le_add_of_nonneg_right (hψ s hsI)).trans (h s hsI)

/-- **A quadratic Grönwall inequality.** Let `φ` be nonnegative and continuous on `[a, t]`, let `ψ`
be nonnegative, let `G` be nonnegative and integrable on `[a, t]`, and let `K ≥ 0`. If
`φ(s)² + ψ(s) ≤ X + ∫ₐˢ (K φ² + 2 G φ)` for every `s ∈ [a, t]`, then
`φ(t)² + ψ(t) ≤ 2 e^{K (t - a)} X + 4 (e^{K (t - a)} ∫ₐᵗ G)²`. -/
theorem sq_add_le_of_sq_add_le_add_integral {φ ψ G : ℝ → ℝ} {a t K X : ℝ} (hat : a ≤ t)
    (hφ : ContinuousOn φ (Icc a t)) (hφ0 : ∀ s ∈ Icc a t, 0 ≤ φ s)
    (hψ0 : ∀ s ∈ Icc a t, 0 ≤ ψ s)
    (hG : IntervalIntegrable G volume a t) (hG0 : ∀ s ∈ Icc a t, 0 ≤ G s) (hK : 0 ≤ K)
    (h : ∀ s ∈ Icc a t, φ s ^ 2 + ψ s ≤ X + ∫ r in a..s, (K * φ r ^ 2 + 2 * (G r * φ r))) :
    φ t ^ 2 + ψ t ≤ 2 * exp (K * (t - a)) * X +
      4 * (exp (K * (t - a)) * ∫ r in a..t, G r) ^ 2 := by
  -- Let `M` be the maximum of `φ` on `[a, t]`.
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hat) hφ
  have hM (s : ℝ) (hs : s ∈ Icc a t) : φ s ≤ φ s₀ := hmax hs
  set Γ := ∫ r in a..t, G r
  set E := exp (K * (t - a))
  have hφ2 : ContinuousOn (fun s ↦ φ s ^ 2) (Icc a t) := hφ.pow 2
  -- Bounding the linear term by `M` gives a linear integral inequality.
  have hbound : ∀ s ∈ Icc a t,
      φ s ^ 2 + ψ s ≤ (X + 2 * (φ s₀ * Γ)) + K * ∫ r in a..s, φ r ^ 2 := by
    intro s hs
    have hsub : Icc a s ⊆ Icc a t := Icc_subset_Icc_right hs.2
    have hGs : IntervalIntegrable G volume a s :=
      hG.mono_set (by simpa [uIcc_of_le hs.1, uIcc_of_le hat] using hsub)
    have hφs := ((hφ2.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs.1).const_mul K
    have hle : ∫ r in a..s, (K * φ r ^ 2 + 2 * (G r * φ r)) ≤
        ∫ r in a..s, (K * φ r ^ 2 + 2 * φ s₀ * G r) := by
      refine intervalIntegral.integral_mono_on hs.1
        (hφs.add ((hGs.mul_continuousOn
          (by simpa [uIcc_of_le hs.1] using hφ.mono hsub)).const_mul 2))
        (hφs.add (hGs.const_mul _)) fun r hr ↦ ?_
      linarith [mul_le_mul_of_nonneg_left (hM r (hsub hr)) (hG0 r (hsub hr))]
    rw [intervalIntegral.integral_add hφs (hGs.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
    have hΓ : ∫ r in a..s, G r ≤ Γ := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr ↦
        hG0 r (Ioc_subset_Icc_self hr))) hG
    linarith [h s hs, mul_le_mul_of_nonneg_left hΓ (hφ0 s₀ hs₀)]
  set c := X + 2 * (φ s₀ * Γ)
  have hc : 0 ≤ c := by
    have := hbound a (left_mem_Icc.2 hat)
    simp only [intervalIntegral.integral_same, mul_zero, add_zero] at this
    exact (add_nonneg (sq_nonneg _) (hψ0 a (left_mem_Icc.2 hat))).trans this
  -- By the linear Grönwall inequality, `φ² + ψ ≤ E (X + 2 M Γ)` on `[a, t]`.
  have hgr (s : ℝ) (hs : s ∈ Icc a t) : φ s ^ 2 + ψ s ≤ c * E :=
    (add_le_mul_exp_of_add_le_add_mul_integral hφ2.integrableOn_Icc hψ0 hK hbound hs).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by gcongr; exact hs.2)) hc)
  -- At the maximum this bounds `M`, because `2 E M Γ ≤ M² / 2 + 2 (E Γ)²`.
  nlinarith [hgr t (right_mem_Icc.2 hat), hgr s₀ hs₀, hψ0 s₀ hs₀,
    sq_nonneg (φ s₀ - 2 * (E * Γ))]

end TauCeti
