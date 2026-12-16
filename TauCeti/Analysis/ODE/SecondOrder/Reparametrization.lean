/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.Inverse
import TauCeti.Order.Monotone.InvFunOn
import TauCeti.Topology.Order.IntermediateValue

/-!
# The reparametrization equation `φ'' + f(φ) φ'² = 0`

Let `f` be continuous on an open interval `s ⊆ ℝ`.  This file solves the autonomous second-order
equation

`φ'' + f(φ) φ'² = 0`

by an increasing change of parameter `φ` from an open interval `u` onto `s`.

This is the equation a change of parameter must satisfy to turn a curve with acceleration
`D_t γ' = f γ'` into one with zero acceleration: by the chain rule
`D_t (γ ∘ φ)' = (φ'' + f(φ) φ'²) γ'(φ)`.  So it turns a pregeodesic of a connection into a
geodesic.

The solution is explicit.  Writing `w = exp (∫ f)` for a primitive of `f` exponentiated, the
function `τ = ∫ w` is strictly increasing on `s` with derivative `w > 0`, and `φ` is its inverse on
`u = τ '' s`.  Then `φ' = 1 / w(φ)` and `φ'' = -f(φ) w(φ) φ' / w(φ)² = -f(φ) φ'²`.  No existence
theorem for differential equations is used, and `f` need only be continuous.

## Main results

* `TauCeti.exists_strictMonoOn_deriv_deriv_add_mul_deriv_sq_eq_zero`: an increasing `C²` solution
  `φ` of `φ'' + f(φ) φ'² = 0` with positive derivative, mapping an open interval onto `s`.
-/

public section

open Filter Set Topology intervalIntegral

namespace TauCeti

variable {f : ℝ → ℝ} {s : Set ℝ}

/-- The second stage of the solution: if `φ' = 1 / w(φ)` on an open set `u` which `φ` maps into
`s`, where `w` is positive on `s` with `w' = w f` there and `f` is continuous on `s`, then `φ` is
`C²` on `u` and solves `φ'' + f(φ) φ'² = 0` there. -/
private theorem contDiffOn_two_and_deriv_deriv_add_mul_deriv_sq_eq_zero {φ w : ℝ → ℝ}
    {u : Set ℝ} (hf : ContinuousOn f s) (hw : ∀ t ∈ s, HasDerivAt w (w t * f t) t)
    (hwpos : ∀ t ∈ s, 0 < w t) (hu : IsOpen u) (hmaps : MapsTo φ u s)
    (hφ : ∀ y ∈ u, HasDerivAt φ (w (φ y))⁻¹ y) :
    ContDiffOn ℝ 2 φ u ∧ ∀ t ∈ u, deriv (deriv φ) t + f (φ t) * deriv φ t ^ 2 = 0 := by
  have hwcont : ContinuousOn w s := fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt
  have hφcont : ContinuousOn φ u := fun y hy ↦ (hφ y hy).continuousAt.continuousWithinAt
  have hderiv : EqOn (deriv φ) (fun y ↦ (w (φ y))⁻¹) u := fun y hy ↦ (hφ y hy).deriv
  -- The derivative `1 / w(φ)` of `φ` has derivative `-f(φ) / w(φ)²`.
  have hφ' (y : ℝ) (hy : y ∈ u) :
      HasDerivAt (fun y ↦ (w (φ y))⁻¹) (-f (φ y) * (w (φ y))⁻¹ ^ 2) y := by
    have hwφ : HasDerivAt (fun y ↦ (w (φ y))⁻¹)
        (-(w (φ y) * f (φ y) * (w (φ y))⁻¹) / w (φ y) ^ 2) y :=
      ((hw (φ y) (hmaps hy)).comp y (hφ y hy)).inv (hwpos _ (hmaps hy)).ne'
    convert hwφ using 1
    field_simp
  refine ⟨?_, fun y hy ↦ ?_⟩
  · -- `φ` is `C²` since `φ'` is `C¹`: its derivative `-f(φ) / w(φ)²` is continuous.
    have hC1 : ContDiffOn ℝ 1 (fun y ↦ (w (φ y))⁻¹) u := by
      refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hu).2
        ⟨fun y hy ↦ (hφ' y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      refine contDiffOn_zero.2 (ContinuousOn.congr ?_ fun y hy ↦ (hφ' y hy).deriv)
      exact ((hf.comp hφcont hmaps).neg).mul
        (((hwcont.comp hφcont hmaps).inv₀ fun y hy ↦ (hwpos _ (hmaps hy)).ne').pow 2)
    exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hu).2
      ⟨fun y hy ↦ (hφ y hy).differentiableAt.differentiableWithinAt, by simp,
        hC1.congr hderiv⟩
  · rw [(hderiv.eventuallyEq_of_mem (hu.mem_nhds hy)).deriv_eq, (hφ' y hy).deriv, hderiv hy]
    ring

/-- **Solving the reparametrization equation.**  For `f` continuous on an open interval `s`,
there is an open interval `u` and a function `φ`, strictly increasing and `C²` on `u` with positive
derivative, mapping `u` onto `s` and solving `φ'' + f(φ) φ'² = 0` on `u`. -/
theorem exists_strictMonoOn_deriv_deriv_add_mul_deriv_sq_eq_zero (hs : IsOpen s)
    (hs' : s.OrdConnected) (hf : ContinuousOn f s) :
    ∃ φ : ℝ → ℝ, ∃ u : Set ℝ, IsOpen u ∧ u.OrdConnected ∧ StrictMonoOn φ u ∧ φ '' u = s ∧
      ContDiffOn ℝ 2 φ u ∧ (∀ t ∈ u, 0 < deriv φ t) ∧
      ∀ t ∈ u, deriv (deriv φ) t + f (φ t) * deriv φ t ^ 2 = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨id, ∅, isOpen_empty, ordConnected_empty, fun _ h ↦ h.elim, image_empty _,
      contDiffOn_empty, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  -- The weight `w = exp (∫ f)` is positive with `w' = w f`, and `τ = ∫ w` has `τ' = w`.
  set w : ℝ → ℝ := fun t ↦ Real.exp (∫ r in t₀..t, f r)
  have hw (t : ℝ) (ht : t ∈ s) : HasDerivAt w (w t * f t) t :=
    (integral_hasDerivAt_right (hf.mono (hs'.uIcc_subset ht₀ ht)).intervalIntegrable
      (hf.stronglyMeasurableAtFilter hs t ht) (hf.continuousAt (hs.mem_nhds ht))).exp
  have hwpos (t : ℝ) : 0 < w t := Real.exp_pos _
  have hwcont : ContinuousOn w s := fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt
  set τ : ℝ → ℝ := fun t ↦ ∫ r in t₀..t, w r
  have hτ (t : ℝ) (ht : t ∈ s) : HasDerivAt τ (w t) t :=
    integral_hasDerivAt_right (hwcont.mono (hs'.uIcc_subset ht₀ ht)).intervalIntegrable
      (hwcont.stronglyMeasurableAtFilter hs t ht) (hwcont.continuousAt (hs.mem_nhds ht))
  have hτcont : ContinuousOn τ s := fun t ht ↦ (hτ t ht).continuousAt.continuousWithinAt
  have hτmono : StrictMonoOn τ s :=
    strictMonoOn_of_deriv_pos hs'.convex hτcont fun t ht ↦ by
      rw [(hτ t (hs.interior_eq ▸ ht)).deriv]
      exact hwpos t
  -- `φ` is the inverse of `τ` on `u = τ '' s`, with derivative `1 / w(φ)`.
  set φ : ℝ → ℝ := Function.invFunOn τ s
  set u : Set ℝ := τ '' s
  have hinv : LeftInvOn φ τ s := hτmono.injOn.leftInvOn_invFunOn
  have hmaps : MapsTo φ u s := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [hinv hx]
  have hu : IsOpen u := isOpen_iff_mem_nhds.2 fun _ ⟨x, hx, hy⟩ ↦
    hy ▸ hτmono.image_mem_nhds hτcont (hs.mem_nhds hx)
  have hφ (y : ℝ) (hy : y ∈ u) : HasDerivAt φ (w (φ y))⁻¹ y := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hinv hx]
    exact hτmono.hasDerivAt_invFunOn hτcont (hs.mem_nhds hx) (hτ x hx) (hwpos x).ne'
  obtain ⟨hC2, hode⟩ := contDiffOn_two_and_deriv_deriv_add_mul_deriv_sq_eq_zero hf hw
    (fun t _ ↦ hwpos t) hu hmaps hφ
  refine ⟨φ, u, hu, (hs'.isPreconnected.image τ hτcont).ordConnected, hτmono.invFunOn,
    hinv.image_image, hC2, fun y hy ↦ ?_, hode⟩
  rw [(hφ y hy).deriv]
  exact inv_pos.2 (hwpos _)

end TauCeti
