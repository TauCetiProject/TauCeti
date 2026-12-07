/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Interval
public import TauCeti.Dynamics.Flow.Volume
import TauCeti.Analysis.ODE.VariationalEquation
import TauCeti.Topology.Order.ProjIcc

/-!
# Two-time flows of time-dependent vector fields on an interval

Let `v : ℝ → E → E` be a time-dependent vector field on a Banach space, continuous in time and
uniformly Lipschitz in space on `[a, b]`. Its **two-time flow** `X t s x` is the value at time `t`
of the trajectory through `x` at time `s`, for `s, t ∈ [a, b]` (`TauCeti.IsTwoTimeFlowOn`). It
exists, jointly continuous in `(t, s, x)` (`TauCeti.exists_isTwoTimeFlowOn`), it is unique
(`TauCeti.IsTwoTimeFlowOn.eq`), it satisfies the composition law `X t r ∘ X r s = X t s`
(`TauCeti.IsTwoTimeFlowOn.trans`), and `X s t` is the inverse of `X t s`
(`TauCeti.IsTwoTimeFlowOn.leftInverse`). A one-parameter group law would need a stationary field.

All of this is reduced to the global theory of `ODE.nonautonomousSolution`: freezing `v` outside
`[a, b]` gives a field on the whole time axis, and on `[a, b]` every two-time flow is its global
solution map (`TauCeti.IsTwoTimeFlowOn.apply_eq_nonautonomousSolution`).

If moreover `v` is `C¹` in space with a jointly continuous derivative, the flow is jointly `C¹` in
`(t, s, x)` (`TauCeti.IsTwoTimeFlowOn.contDiffOn`, from `ODE.contDiff_one_nonautonomousSolution`):
`∂ₜX(t, s, x) = v(t, X(t, s, x))`, the spatial derivative `DₓX(t, s, x)` exists and is
jointly continuous (`TauCeti.IsTwoTimeFlowOn.continuousOn_fderiv`), and
`∂ₛX(t, s, x) = -DₓX(t, s, x) v(s, x)` (`TauCeti.IsTwoTimeFlowOn.hasDerivWithinAt_initialTime`,
from `ODE.hasDerivAt_nonautonomousSolution_initialTime`). Liouville's formula gives its Jacobian
determinant, which is `1` for a divergence-free field, and then every `X t s` preserves volume,
for `t` before or after `s`.

## Main declarations

* `TauCeti.IsTwoTimeFlowOn`: two-time flows on `[a, b]`.
* `TauCeti.exists_isTwoTimeFlowOn`, `TauCeti.IsTwoTimeFlowOn.eq`: existence and uniqueness.
* `TauCeti.IsTwoTimeFlowOn.trans`, `TauCeti.IsTwoTimeFlowOn.leftInverse`: the composition law and
  the inverse.
* `TauCeti.IsTwoTimeFlowOn.isFlowOn`: `t ↦ X t s` is a flow on `[s, b]` starting at time `s`.
* `TauCeti.IsTwoTimeFlowOn.contDiffOn`, `TauCeti.IsTwoTimeFlowOn.differentiable`,
  `TauCeti.IsTwoTimeFlowOn.continuousOn_fderiv`,
  `TauCeti.IsTwoTimeFlowOn.hasDerivWithinAt_initialTime`: joint `C¹` regularity and the partial
  derivatives.
* `TauCeti.IsTwoTimeFlowOn.det_fderiv`, `TauCeti.IsTwoTimeFlowOn.det_fderiv_eq_one`,
  `TauCeti.IsTwoTimeFlowOn.measurePreserving`: Liouville's formula and volume preservation.

## References

* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Section 1.6 (the particle-trajectory map) and Chapter 4.
* P. Hartman, *Ordinary Differential Equations*, Chapter V (differentiability of solutions with
  respect to the initial time and point).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A **two-time flow** of the time-dependent field `v` on `[a, b]`: `X t s x` is the value at
time `t` of the trajectory of `v` through `x` at time `s`, for `s, t ∈ [a, b]`. Its values outside
`[a, b]` are unrestricted. -/
structure IsTwoTimeFlowOn (v : ℝ → E → E) (X : ℝ → ℝ → E → E) (a b : ℝ) : Prop where
  /-- Each trajectory starts at its initial point. -/
  self (s : ℝ) (hs : s ∈ Icc a b) (x : E) : X s s x = x
  /-- Each trajectory solves `y' = v(t, y)` on `[a, b]`. -/
  hasDerivWithinAt (s : ℝ) (hs : s ∈ Icc a b) (x : E) (t : ℝ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (X · s x) (v t (X t s x)) (Icc a b) t

variable [CompleteSpace E] {v : ℝ → E → E} {X Y : ℝ → ℝ → E → E} {a b : ℝ} {K : ℝ≥0}

namespace IsTwoTimeFlowOn

/-- **A two-time flow is a global solution map.** On `[a, b]`, a two-time flow of `v` is the global
solution map of any field `w` on the whole time axis that agrees with `v` on `[a, b]`. -/
theorem apply_eq_nonautonomousSolution (hX : IsTwoTimeFlowOn v X a b) {w : ℝ → E → E}
    (hwc : ∀ x, Continuous (w · x)) {K' : ℝ≥0} (hw : ∀ t, LipschitzWith K' (w t))
    (hwv : EqOn w v (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E) :
    X t s x = ODE.nonautonomousSolution w hwc hw s x t := by
  have h := ODE.eqOn_nonautonomousSolution_of_hasDerivWithinAt w hwc hw ordConnected_Icc hs
    (γ := (X · s x)) (fun τ hτ ↦ by simpa only [hwv hτ] using hX.hasDerivWithinAt s hs x τ hτ) ht
  simpa only [hX.self s hs x] using h

omit [CompleteSpace E] in
/-- `t ↦ X t s` is a flow of `v` on `[s, b]` starting at time `s`. -/
theorem isFlowOn (hX : IsTwoTimeFlowOn v X a b) {s : ℝ} (hs : s ∈ Icc a b) :
    IsFlowOn v (fun t ↦ X t s) s b :=
  ⟨hX.self s hs, fun x t ht ↦ (hX.hasDerivWithinAt s hs x t ⟨hs.1.trans ht.1, ht.2⟩).mono
    (Icc_subset_Icc_left hs.1)⟩

end IsTwoTimeFlowOn

section Lipschitz

variable (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLip : ∀ s ∈ Icc a b, LipschitzWith K (v s))

omit [NormedSpace ℝ E] [CompleteSpace E] in
include hcont hLip in
/-- Freezing `v` outside `[a, b]` gives a field on the whole time axis that is continuous in time,
uniformly Lipschitz in space and equal to `v` on `[a, b]`. -/
private theorem exists_clamp (hab : a ≤ b) :
    ∃ (c : ℝ → ℝ) (_ : ∀ x, Continuous fun t ↦ v (c t) x)
      (_ : ∀ t, LipschitzWith K (v (c t))), Continuous c ∧ (∀ t, c t ∈ Icc a b) ∧
        EqOn (fun t ↦ v (c t)) v (Icc a b) := by
  obtain ⟨c, hc, hmem, hfix⟩ := exists_continuous_retraction_Icc hab
  exact ⟨c, fun x ↦ (hcont x).comp_continuous hc hmem, fun t ↦ hLip _ (hmem t), hc, hmem,
    fun t ht ↦ by simp only [hfix ht]⟩

include hcont hLip in
/-- **Existence of the two-time flow.** A field continuous in time and uniformly Lipschitz in space
on `[a, b]` has a two-time flow on `[a, b]`, jointly continuous in `(t, s, x)`. -/
theorem exists_isTwoTimeFlowOn :
    ∃ X : ℝ → ℝ → E → E, IsTwoTimeFlowOn v X a b ∧
      Continuous fun q : ℝ × ℝ × E ↦ X q.1 q.2.1 q.2.2 := by
  by_cases hab : a ≤ b
  · obtain ⟨c, hwc, hw, -, -, hwv⟩ := exists_clamp hcont hLip hab
    refine ⟨fun t s x ↦ ODE.nonautonomousSolution _ hwc hw s x t,
      ⟨fun s _ x ↦ ODE.nonautonomousSolution_self _ _ _ s x, fun s _ x t ht ↦ ?_⟩,
      (ODE.continuous_nonautonomousSolution _ hwc hw).comp
        (f := fun q : ℝ × ℝ × E ↦ (q.2.1, q.2.2, q.1)) (by fun_prop)⟩
    have h := (ODE.hasDerivAt_nonautonomousSolution _ hwc hw s x t).hasDerivWithinAt
      (s := Icc a b)
    rwa [show v (c t) = v t from hwv ht] at h
  · refine ⟨fun _ _ x ↦ x, ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩, by fun_prop⟩ <;>
      exact ((Icc_eq_empty hab).subset hs).elim

namespace IsTwoTimeFlowOn

include hcont hLip

/-- **Uniqueness of the two-time flow.** Two two-time flows of a field continuous in time and
uniformly Lipschitz in space agree on `[a, b] × [a, b]`. -/
theorem eq (hX : IsTwoTimeFlowOn v X a b) (hY : IsTwoTimeFlowOn v Y a b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E) : X t s x = Y t s x := by
  obtain ⟨c, hwc, hw, -, -, hwv⟩ := exists_clamp hcont hLip (hs.1.trans hs.2)
  rw [hX.apply_eq_nonautonomousSolution hwc hw hwv hs ht,
    hY.apply_eq_nonautonomousSolution hwc hw hwv hs ht]

/-- **The composition law** `X(t, r, X(r, s, x)) = X(t, s, x)` for `r, s, t ∈ [a, b]`. -/
theorem trans (hX : IsTwoTimeFlowOn v X a b) {r s t : ℝ} (hr : r ∈ Icc a b) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (x : E) : X t r (X r s x) = X t s x := by
  obtain ⟨c, hwc, hw, -, -, hwv⟩ := exists_clamp hcont hLip (hs.1.trans hs.2)
  rw [hX.apply_eq_nonautonomousSolution hwc hw hwv hs hr,
    hX.apply_eq_nonautonomousSolution hwc hw hwv hr ht,
    hX.apply_eq_nonautonomousSolution hwc hw hwv hs ht,
    ODE.nonautonomousSolution_trans]

/-- **The inverse of the two-time flow.** `X s t` is a left inverse of `X t s` for
`s, t ∈ [a, b]`. -/
theorem leftInverse (hX : IsTwoTimeFlowOn v X a b) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : LeftInverse (X s t) (X t s) := fun x ↦
  (hX.trans hcont hLip ht hs hs x).trans (hX.self s hs x)

/-- Each map `X t s`, `s, t ∈ [a, b]`, of a two-time flow is bijective, with inverse `X s t`. -/
theorem bijective (hX : IsTwoTimeFlowOn v X a b) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : Bijective (X t s) :=
  ⟨(hX.leftInverse hcont hLip hs ht).injective,
    (hX.leftInverse hcont hLip ht hs).surjective⟩

section Differentiable

variable (hd : ∀ s ∈ Icc a b, Differentiable ℝ (v s))
  (hdc : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (v p.1) p.2) (Icc a b ×ˢ univ))

include hd hdc

/-- On `[a, b]` a two-time flow is the global solution map of a field on the whole time axis which
is `C¹` in space and equal to `v` on `[a, b]`. -/
private theorem exists_eq (hX : IsTwoTimeFlowOn v X a b) (hab : a ≤ b) :
    ∃ (w : ℝ → E → E) (hwc : ∀ x, Continuous (w · x)) (hw : ∀ t, LipschitzWith K (w t)),
      (∀ t, Differentiable ℝ (w t)) ∧ (Continuous fun p : ℝ × E ↦ fderiv ℝ (w p.1) p.2) ∧
      (∀ t, ∃ σ ∈ Icc a b, w t = v σ) ∧ EqOn w v (Icc a b) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, X t s = fun x ↦ ODE.nonautonomousSolution w hwc hw s x t := by
  obtain ⟨c, hwc, hw, hc, hmem, hwv⟩ := exists_clamp hcont hLip hab
  exact ⟨fun t ↦ v (c t), hwc, hw, fun t ↦ hd _ (hmem t),
    hdc.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨hmem p.1, mem_univ _⟩, fun t ↦ ⟨c t, hmem t, rfl⟩, hwv,
    fun s hs t ht ↦ funext (hX.apply_eq_nonautonomousSolution hwc hw hwv hs ht)⟩

/-- Each map `X t s`, `s, t ∈ [a, b]`, of a two-time flow of a field which is `C¹` in space is
differentiable. -/
theorem differentiable (hX : IsTwoTimeFlowOn v X a b) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : Differentiable ℝ (X t s) := by
  obtain ⟨w, hwc, hw, hwd, hwdc, -, -, hXw⟩ := hX.exists_eq hcont hLip hd hdc (hs.1.trans hs.2)
  rw [hXw s hs t ht]
  exact ODE.differentiable_nonautonomousSolution hwc hw hwd hwdc s t

/-- **The spatial derivative of a two-time flow is jointly continuous** in `(t, s, x)` on
`[a, b] × [a, b] × E`. -/
theorem continuousOn_fderiv (hX : IsTwoTimeFlowOn v X a b) :
    ContinuousOn (fun q : ℝ × ℝ × E ↦ fderiv ℝ (X q.1 q.2.1) q.2.2)
      (Icc a b ×ˢ Icc a b ×ˢ univ) := by
  by_cases hab : a ≤ b
  · obtain ⟨w, hwc, hw, hwd, hwdc, -, -, hXw⟩ := hX.exists_eq hcont hLip hd hdc hab
    refine ((ODE.continuous_fderiv_nonautonomousSolution hwc hw hwd hwdc).comp
      (f := fun q : ℝ × ℝ × E ↦ (q.2.1, q.2.2, q.1)) (by fun_prop)).continuousOn.congr
        fun q hq ↦ ?_
    simp only [Function.comp_apply, hXw q.2.1 hq.2.1 q.1 hq.1]
  · simp [Icc_eq_empty hab]

/-- **The two-time flow is jointly `C¹`** in `(t, s, x)` on `[a, b] × [a, b] × E`. -/
theorem contDiffOn (hX : IsTwoTimeFlowOn v X a b) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × E ↦ X q.1 q.2.1 q.2.2) (Icc a b ×ˢ Icc a b ×ˢ univ) := by
  by_cases hab : a ≤ b
  · obtain ⟨w, hwc, hw, hwd, hwdc, -, -, hXw⟩ := hX.exists_eq hcont hLip hd hdc hab
    refine ((ODE.contDiff_one_nonautonomousSolution hwc hw hwd hwdc).comp
      (f := fun q : ℝ × ℝ × E ↦ (q.2.1, q.2.2, q.1)) (by fun_prop)).contDiffOn.congr
        fun q hq ↦ ?_
    simp only [Function.comp_apply, hXw q.2.1 hq.2.1 q.1 hq.1]
  · simp [Icc_eq_empty hab]

/-- **The derivative of a two-time flow in its initial time**:
`∂ₛX(t, s, x) = -DₓX(t, s, x) v(s, x)` for `s, t ∈ [a, b]`, the derivative taken within
`[a, b]`. -/
theorem hasDerivWithinAt_initialTime (hX : IsTwoTimeFlowOn v X a b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E) :
    HasDerivWithinAt (fun σ ↦ X t σ x) (-fderiv ℝ (X t s) x (v s x)) (Icc a b) s := by
  obtain ⟨w, hwc, hw, hwd, hwdc, -, hwv, hXw⟩ := hX.exists_eq hcont hLip hd hdc (hs.1.trans hs.2)
  have h := (ODE.hasDerivAt_nonautonomousSolution_initialTime hwc hw hwd hwdc s x t)
    |>.hasDerivWithinAt (s := Icc a b)
  rw [hwv hs, ← hXw s hs t ht] at h
  exact h.congr (fun σ hσ ↦ by rw [hXw σ hσ t ht]) (by rw [hXw s hs t ht])

/-- **Liouville's formula for a two-time flow.** The Jacobian determinant of `X t s` at `x` is the
exponential of the integral of the divergence of `v` along the trajectory,
`exp (∫ₛᵗ tr Dv(τ, X(τ, s, x)) dτ)`, for `s, t ∈ [a, b]`. -/
theorem det_fderiv (hX : IsTwoTimeFlowOn v X a b) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (x : E) :
    (fderiv ℝ (X t s) x).det =
      Real.exp (∫ τ in s..t, LinearMap.trace ℝ E (fderiv ℝ (v τ) (X τ s x))) := by
  obtain ⟨w, hwc, hw, hwd, hwdc, -, hwv, hXw⟩ := hX.exists_eq hcont hLip hd hdc (hs.1.trans hs.2)
  rw [hXw s hs t ht, ODE.det_fderiv_nonautonomousSolution hwc hw hwd hwdc]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' : τ ∈ Icc a b := ordConnected_Icc.uIcc_subset hs ht hτ
  simp only [hwv hτ', hXw s hs τ hτ']

/-- **A divergence-free field has a two-time flow with Jacobian determinant `1`.** -/
theorem det_fderiv_eq_one (hX : IsTwoTimeFlowOn v X a b)
    (hdiv : ∀ τ ∈ Icc a b, ∀ y, LinearMap.trace ℝ E (fderiv ℝ (v τ) y : E →ₗ[ℝ] E) = 0)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E) : (fderiv ℝ (X t s) x).det = 1 := by
  rw [hX.det_fderiv hcont hLip hd hdc hs ht, intervalIntegral.integral_congr fun τ hτ ↦
    hdiv τ (ordConnected_Icc.uIcc_subset hs ht hτ) _]
  simp

/-- **The two-time flow of a divergence-free field preserves volume.** Each map `X t s`,
`s, t ∈ [a, b]`, preserves every additive Haar measure, for `t` before or after `s`. -/
theorem measurePreserving [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hX : IsTwoTimeFlowOn v X a b)
    (hdiv : ∀ τ ∈ Icc a b, ∀ y, LinearMap.trace ℝ E (fderiv ℝ (v τ) y : E →ₗ[ℝ] E) = 0)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (μ : Measure E) [μ.IsAddHaarMeasure] :
    MeasurePreserving (X t s) μ μ := by
  obtain ⟨w, hwc, hw, hwd, hwdc, hwσ, -, hXw⟩ :=
    hX.exists_eq hcont hLip hd hdc (hs.1.trans hs.2)
  rw [hXw s hs t ht]
  refine ODE.measurePreserving_nonautonomousSolution hwc hw hwd hwdc (fun τ _ y ↦ ?_) μ
  obtain ⟨σ, hσ, hwσ⟩ := hwσ τ
  rw [hwσ]
  exact hdiv σ hσ y

end Differentiable

end IsTwoTimeFlowOn

end Lipschitz

end TauCeti
