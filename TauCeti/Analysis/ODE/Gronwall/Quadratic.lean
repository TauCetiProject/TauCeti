/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Real.Sqrt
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

For `K = 0` this file also proves Ou-Iang's sharp form. Let `c ≥ 0` and let `h ≤ G φ` almost
everywhere, with `G ≥ 0` and `h` integrable. If `φ(s)² + ψ(s) ≤ c² + 2 ∫ₐˢ h` on `[a, t]`, then

`φ(t)² + ψ(t) ≤ (c + ∫ₐᵗ G)²`

(`TauCeti.sq_add_le_add_integral_sq_of_sq_add_le`), and in particular `φ(t) ≤ c + ∫ₐᵗ G`.
Here `φ` need be neither continuous nor measurable, which is the situation of a norm along a
weakly continuous solution of an evolution equation, and the forcing enters through any
integrable `h` dominated by `G φ`, such as a pairing of the forcing with the solution.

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

/-- **Ou-Iang's inequality**, with a dissipation term. Let `c ≥ 0`, let `G` be integrable and
almost everywhere nonnegative on `[a, t]`, and let `h` be integrable on `[a, t]` with `h ≤ G φ`
almost everywhere there. If `φ(s)² + ψ(s) ≤ c² + 2 ∫ₐˢ h` with `ψ(s) ≥ 0` for every `s ∈ [a, t]`,
then `φ(t)² + ψ(t) ≤ (c + ∫ₐᵗ G)²`. Neither `φ` nor `ψ` need be measurable. -/
theorem sq_add_le_add_integral_sq_of_sq_add_le {φ ψ G h : ℝ → ℝ} {a t c : ℝ} (hat : a ≤ t)
    (hc : 0 ≤ c) (hψ0 : ∀ s ∈ Icc a t, 0 ≤ ψ s) (hG : IntervalIntegrable G volume a t)
    (hG0 : ∀ᵐ r ∂volume.restrict (Ioc a t), 0 ≤ G r) (hh : IntervalIntegrable h volume a t)
    (hhG : ∀ᵐ r ∂volume.restrict (Ioc a t), h r ≤ G r * φ r)
    (H : ∀ s ∈ Icc a t, φ s ^ 2 + ψ s ≤ c ^ 2 + 2 * ∫ r in a..s, h r) :
    φ t ^ 2 + ψ t ≤ (c + ∫ r in a..t, G r) ^ 2 := by
  -- `R s = c² + 2 ∫ₐˢ h` dominates `φ s ^ 2` on `[a, t]`.
  set R : ℝ → ℝ := fun s ↦ c ^ 2 + 2 * ∫ r in a..s, h r with hRdef
  have hφR (s : ℝ) (hs : s ∈ Icc a t) : φ s ^ 2 ≤ R s := by linarith [H s hs, hψ0 s hs]
  have hR0 (s : ℝ) (hs : s ∈ Icc a t) : 0 ≤ R s := (sq_nonneg _).trans (hφR s hs)
  have huIcc : uIcc a t = Icc a t := uIcc_of_le hat
  -- For `ε > 0`, `√(R + ε)` is absolutely continuous with derivative `h / √(R + ε) ≤ G`.
  have key (ε : ℝ) (hε : 0 < ε) : √(R t + ε) ≤ √(c ^ 2 + ε) + ∫ r in a..t, G r := by
    have hP := hh.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
    have hRac : AbsolutelyContinuousOnInterval (fun s ↦ R s + ε) a t :=
      ((contDiffOn_const (c := c ^ 2)).absolutelyContinuousOnInterval.add
        (hP.const_mul 2)).add contDiffOn_const.absolutelyContinuousOnInterval
    have hFac : AbsolutelyContinuousOnInterval (fun s ↦ √(R s + ε)) a t :=
      (Real.lipschitzOnWith_sqrt_Ici hε).comp_absolutelyContinuousOnInterval
        (fun s hs ↦ by
          rw [huIcc] at hs
          simpa using hR0 s hs) hRac
    have hderiv : ∀ᵐ r ∂volume.restrict (Ioc a t), deriv (fun s ↦ √(R s + ε)) r ≤ G r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hG0, hhG,
        ae_restrict_of_ae hh.ae_hasDerivAt_integral] with r hr hGr hhr hdr
      have hrI : r ∈ Icc a t := Ioc_subset_Icc_self hr
      have hpos : 0 < R r + ε := by linarith [hR0 r hrI]
      have hd : HasDerivAt (fun s ↦ R s + ε) (2 * h r) r :=
        (((hdr (huIcc ▸ hrI) a left_mem_uIcc).const_mul 2).const_add _).add_const ε
      rw [(hd.sqrt hpos.ne').deriv, mul_div_mul_left _ _ two_ne_zero,
        div_le_iff₀ (Real.sqrt_pos.2 hpos)]
      have hφ : φ r ≤ √(R r + ε) := (le_abs_self _).trans
        (Real.abs_le_sqrt ((hφR r hrI).trans (le_add_of_nonneg_right hε.le)))
      exact hhr.trans (mul_le_mul_of_nonneg_left hφ hGr)
    have hle : ∫ r in a..t, deriv (fun s ↦ √(R s + ε)) r ≤ ∫ r in a..t, G r := by
      rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
      exact setIntegral_mono_ae_restrict hFac.intervalIntegrable_deriv.1 hG.1 hderiv
    rw [hFac.integral_deriv_eq_sub] at hle
    simp only [hRdef, intervalIntegral.integral_same, mul_zero, add_zero] at hle
    linarith
  -- Letting `ε → 0` gives `√(R t) ≤ c + ∫ₐᵗ G`.
  have hsqrt : √(R t) ≤ c + ∫ r in a..t, G r := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hk := key (δ ^ 2) (by positivity)
    have hc' : √(c ^ 2 + δ ^ 2) ≤ c + δ :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    linarith [Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ) : R t ≤ R t + δ ^ 2)]
  have htI : t ∈ Icc a t := right_mem_Icc.2 hat
  calc φ t ^ 2 + ψ t ≤ R t := H t htI
    _ = √(R t) ^ 2 := (Real.sq_sqrt (hR0 t htI)).symm
    _ ≤ (c + ∫ r in a..t, G r) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2

end TauCeti
