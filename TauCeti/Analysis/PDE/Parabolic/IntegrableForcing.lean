/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
import TauCeti.Analysis.InnerProductSpace.Renorming
import TauCeti.Analysis.ODE.Gronwall.Quadratic
import TauCeti.Analysis.PDE.Parabolic.EnergyEstimate.Basic
import TauCeti.Analysis.PDE.Parabolic.Existence
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.L1Convergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Linear parabolic equations with a forcing in `L²(a, b; V*) + L¹(a, b; H)`

Let `V ↪ H ↪ V*` be a Gelfand triple, given by a continuous linear map `ι : V →L[ℝ] H`
(`ContinuousLinearMap.gelfandDual`). Consider on a time interval `(a, b)` the abstract linear
parabolic problem

`u' + A(t) u = f + g`, `u(a) = u₀`,

in which part of the forcing, `f ∈ L²(a, b; V*)`, is square integrable with values in `V*`, and the
other part, `g ∈ L¹(a, b; H)`, is only integrable in time but takes values in `H`. Since `g` need
not lie in `L²(a, b; V*)`, the theory for a time derivative in `L²(a, b; V*)` does not apply to
it directly. This is the natural class of forces in the energy estimate: `f` is paired with `u` in
`L²(a, b; V)` and `g` with `u` in `L^∞(a, b; H)`.

A function `u ∈ L²(a, b; V)` whose weak time derivative is `d + g`, with `d ∈ L²(a, b; V*)`, has a
representative `w` continuous on `[a, b]` with values in `H`, which satisfies the energy identity
(`TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual_add` and
`TauCeti.HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_of_gelfandDual_add`). For operators `A(t)` with
Gårding's inequality `α ‖v‖² - β ‖ι v‖² ≤ A(t) v v`, this file proves:

* the **energy estimate**
  `‖w t‖² + α ∫ₐᵗ ‖u‖² ≤ 2 E (‖w a‖² + α⁻¹ ∫ₐᵗ ‖f‖²) + 4 (E ∫ₐᵗ ‖g‖)²`, `E = e^{2 β (t - a)}`
  (`TauCeti.HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_gelfandDual_add`);
* **uniqueness** of the solution with a given initial value
  (`TauCeti.HasWeakLineDerivOn.eqOn_and_ae_eq_of_gelfandDual_add`);
* **existence** of a solution for every `u₀ ∈ H`, if `V` is separable and `ι` has dense range
  (`TauCeti.exists_hasWeakLineDerivOn_gelfandDual_add`).

The space `V` is a Banach space. It need not have an inner product.

## The argument

The energy estimate follows from the energy identity, Young's inequality for `f` and a quadratic
Grönwall inequality (`TauCeti.sq_add_le_of_sq_add_le_add_integral`). Only the `L¹` norm of `g`
enters.

For existence, let `gₙ` be square integrable with `gₙ → g` in `L¹(a, b; H)`. The functional of `gₙ`
lies in `L²(a, b; V*)`, so there is a solution `uₙ` for the forcing `f + gₙ`. The energy estimate
for `uₙ - uₘ` bounds the difference in `L²(a, b; V)` and in `C([a, b]; H)` by a multiple of
`∫ ‖gₙ - gₘ‖`. So `uₙ` converges in both spaces, and the equation passes to the limit.

## References

* T. Tao, *254A, Notes 1: Local well-posedness of the Navier–Stokes equations*, Exercise 27, which
  has the energy estimate for the heat equation with a force in `L¹L²` plus the divergence of a
  field in `L²L²`.
* J.-L. Lions, E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Springer, 1972, Chapter 3.
-/

public section

open MeasureTheory Filter Set Real
open scoped Interval Topology InnerProductSpace ENNReal

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {a b : ℝ}
  {A : ℝ → V →L[ℝ] StrongDual ℝ V} {α β Λ : ℝ} {f : ℝ → StrongDual ℝ V} {g : ℝ → H}

/-- **The energy estimate with a forcing in `L²(a, b; V*) + L¹(a, b; H)`.** Let `V` be a Banach
space, let `ι : V →L[ℝ] H` with `H` a Hilbert space, and let `A(t)` satisfy Gårding's inequality
`α ‖v‖² - β ‖ι v‖² ≤ A(t) v v` with `α > 0` and `β ≥ 0` for almost every `t ∈ (a, b)`. Let
`u ∈ L²(a, b; V)` be a weak solution of `u' + A(t) u = f + ι* g`, where `f ∈ L²(a, b; V*)` and
`g ∈ L¹(a, b; H)`: its weak derivative is `d + ι* g`, where `d ∈ L²(a, b; V*)` and `d + A(t) u = f`
almost everywhere. Let `w` be its continuous representative. Then for every `t ∈ [a, b]`, with
`E = exp (2 β (t - a))`,
`‖w t‖² + α ∫ₐᵗ ‖u‖² ≤ 2 E (‖w a‖² + α⁻¹ ∫ₐᵗ ‖f‖²) + 4 (E ∫ₐᵗ ‖g‖)²`.
Only the `L¹` norm of `g` enters. -/
theorem HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_gelfandDual_add
    [CompleteSpace H] {u : ℝ → V} {d : ℝ → StrongDual ℝ V} {w : ℝ → H}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
      (fun t ↦ d t + ι.gelfandDual (g t)) 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hd : MemLp d 2 (volume.restrict (Ioo a b)))
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hg : IntegrableOn g (Ioo a b)) (hα : 0 < α)
    (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), d t + A t (u t) = f t)
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + α * ∫ s in a..t, ‖u s‖ ^ 2 ≤
      2 * exp (2 * β * (t - a)) * (‖w a‖ ^ 2 + α⁻¹ * ∫ s in a..t, ‖f s‖ ^ 2) +
        4 * (exp (2 * β * (t - a)) * ∫ s in a..t, ‖g s‖) ^ 2 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have htb : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hu2 : IntegrableOn (fun r ↦ ‖u r‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hf2 : IntegrableOn (fun r ↦ α⁻¹ * ‖f r‖ ^ 2) (Ioo a b) :=
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).const_mul _
  have hmem : ∀ᵐ r ∂volume.restrict (Ioo a b), r ∈ Icc a b :=
    ae_restrict_of_forall_mem measurableSet_Ioo Ioo_subset_Icc_self
  have hgw : IntegrableOn (fun r ↦ ⟪g r, w r⟫_ℝ) (Ioo a b) :=
    (innerSL ℝ).integrableOn_of_bilin_of_continuousOn_of_ae_mem hg hw isCompact_Icc hmem
  have hgw' : IntegrableOn (fun r ↦ ‖g r‖ * ‖w r‖) (Ioo a b) :=
    (ContinuousLinearMap.mul ℝ ℝ).integrableOn_of_bilin_of_continuousOn_of_ae_mem hg.norm hw.norm
      isCompact_Icc hmem
  have hgn : IntegrableOn (fun r ↦ ‖g r‖) (Ioo a b) := hg.norm
  refine sq_add_le_of_sq_add_le_add_integral (φ := fun s ↦ ‖w s‖) (K := 2 * β)
    (ψ := fun s ↦ α * ∫ r in a..s, ‖u r‖ ^ 2) ht.1 (hw.norm.mono htb) (fun _ _ ↦ norm_nonneg _)
    (fun s hs ↦ mul_nonneg hα.le (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ by positivity))
    (hgn.intervalIntegrable_of_mem_Icc ha ht) (fun _ _ ↦ norm_nonneg _) (by positivity)
    fun s hs ↦ ?_
  have hs' := htb hs
  have hid := h.norm_sq_sub_norm_sq_eq_of_gelfandDual_add hu hd hg hw hae ha hs'
  have hsub : Ioo a s ⊆ Ioo a b := Ioo_subset_Ioo_right hs'.2
  have hR : IntegrableOn (fun r ↦ 2 * β * ‖w r‖ ^ 2 + 2 * (‖g r‖ * ‖w r‖)) (Ioo a b) :=
    (((hw.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _).add
      (hgw'.const_mul 2)
  have hu2' : IntegrableOn (fun r ↦ α * ‖u r‖ ^ 2) (Ioo a b) := hu2.const_mul α
  have hfu : IntegrableOn (fun r ↦ α⁻¹ * ‖f r‖ ^ 2 - α * ‖u r‖ ^ 2) (Ioo a b) := hf2.sub hu2'
  have hle : ∫ r in a..s, 2 * (d r (u r) + ⟪g r, w r⟫_ℝ) ≤ ∫ r in a..s,
      (α⁻¹ * ‖f r‖ ^ 2 - α * ‖u r‖ ^ 2 + (2 * β * ‖w r‖ ^ 2 + 2 * (‖g r‖ * ‖w r‖))) := by
    rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_ae_restrict
      (IntegrableOn.mono_set (((hd.integrable_apply hu).add hgw).const_mul 2) hsub)
      (IntegrableOn.mono_set (hfu.add hR) hsub) (ae_restrict_of_ae_restrict_of_subset hsub ?_)
    filter_upwards [hA, heq, hae] with r hAr heqr haer
    have hr := two_mul_apply_le_of_garding hα hAr
      (by rw [← heqr, add_apply] : d r (u r) + A r (u r) (u r) ≤ f r (u r))
    rw [haer] at hr
    linarith [real_inner_le_norm (g r) (w r)]
  rw [intervalIntegral.integral_const_mul, ← hid, intervalIntegral.integral_add
    (hfu.intervalIntegrable_of_mem_Icc ha hs') (hR.intervalIntegrable_of_mem_Icc ha hs'),
    intervalIntegral.integral_sub (hf2.intervalIntegrable_of_mem_Icc ha hs')
    (hu2'.intervalIntegrable_of_mem_Icc ha hs'), intervalIntegral.integral_const_mul α] at hle
  have hfs : ∫ r in a..s, α⁻¹ * ‖f r‖ ^ 2 ≤ ∫ r in a..t, α⁻¹ * ‖f r‖ ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (.of_forall fun _ ↦ by positivity)
      (hf2.intervalIntegrable_of_mem_Icc ha ht)
  rw [intervalIntegral.integral_const_mul _ (fun r ↦ ‖f r‖ ^ 2) (a := a) (b := t)] at hfs
  linarith

/-- **Uniqueness for a forcing in `L²(a, b; V*) + L¹(a, b; H)`.** Let `A(t)` satisfy Gårding's
inequality. Let `u₁` and `u₂` be weak solutions of `u' + A(t) u = f + ι* g` in `L²(a, b; V)`, with
weak derivatives `dᵢ + ι* g` such that `dᵢ ∈ L²(a, b; V*)` and `dᵢ + A(t) uᵢ = f`. If their
continuous representatives agree at `a`, then these agree on `[a, b]`, and `u₁ = u₂` almost
everywhere on `(a, b)`. -/
theorem HasWeakLineDerivOn.eqOn_and_ae_eq_of_gelfandDual_add {u₁ u₂ : ℝ → V}
    {d₁ d₂ : ℝ → StrongDual ℝ V} {w₁ w₂ : ℝ → H}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₁ t)))
      (fun t ↦ d₁ t + ι.gelfandDual (g t)) 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₂ t)))
      (fun t ↦ d₂ t + ι.gelfandDual (g t)) 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo a b))) (hd₁ : MemLp d₁ 2 (volume.restrict (Ioo a b)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo a b))) (hd₂ : MemLp d₂ 2 (volume.restrict (Ioo a b)))
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo a b), d₁ t + A t (u₁ t) = f t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo a b), d₂ t + A t (u₂ t) = f t)
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b)) (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    (h₀ : w₁ a = w₂ a) :
    EqOn w₁ w₂ (Icc a b) ∧ u₁ =ᵐ[volume.restrict (Ioo a b)] u₂ := by
  -- The difference `u₁ - u₂` and `0 = u₁ - u₁` both solve `y' + A y = 0`, `y(a) = 0`.
  have hsub {v : ℝ → V} {d : ℝ → StrongDual ℝ V}
      (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (v t)))
        (fun t ↦ d t + ι.gelfandDual (g t)) 1) :
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ ι.gelfandDual (ι ((u₁ - v) t))) (d₁ - d) 1 := by
    refine ((h₁.sub h).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv (.of_forall fun t ↦ ?_)
    · simp
    · simp
  have heq {v : ℝ → V} {d : ℝ → StrongDual ℝ V}
      (h : ∀ᵐ t ∂volume.restrict (Ioo a b), d t + A t (v t) = f t) :
      ∀ᵐ t ∂volume.restrict (Ioo a b), (d₁ - d) t + A t ((u₁ - v) t) = 0 := by
    filter_upwards [heq₁, h] with t ht₁ ht
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, sub_add_sub_comm, ht₁, ht, sub_self]
  have hae {v : ℝ → V} {q : ℝ → H} (h : (fun t ↦ ι (v t)) =ᵐ[volume.restrict (Ioo a b)] q) :
      (fun t ↦ ι ((u₁ - v) t)) =ᵐ[volume.restrict (Ioo a b)] w₁ - q := by
    filter_upwards [hae₁, h] with t ht₁ ht
    simp [← ht₁, ← ht]
  constructor
  · intro t ht
    have := (hsub h₂).eqOn_of_gelfandDual (hsub h₁) (hu₁.sub hu₂) (hd₁.sub hd₂) (hu₁.sub hu₁)
      (hd₁.sub hd₁) hα hβ hA (heq heq₂) (heq heq₁) (hw₁.sub hw₂) (hae hae₂) (hw₁.sub hw₁)
      (hae hae₁) (by simp [h₀]) ht
    simpa [sub_eq_zero] using this
  · filter_upwards [(hsub h₂).ae_eq_of_gelfandDual (hsub h₁) (hu₁.sub hu₂) (hd₁.sub hd₂)
      (hu₁.sub hu₁) (hd₁.sub hd₁) hα hβ hA (heq heq₂) (heq heq₁) (hw₁.sub hw₂) (hae hae₂)
      (hw₁.sub hw₁) (hae hae₁) (by simp [h₀])] with t ht
    simpa [sub_eq_zero] using ht

variable [CompleteSpace H]

/-- Two solutions with the same initial value and the same `f` differ in `L²(a, b; V)` and in
`C([a, b]; H)` by at most a multiple of the `L¹` distance of their forcings in `H`. -/
private theorem norm_sq_sub_add_mul_integral_le {u₁ u₂ : ℝ → V}
    {g₁ g₂ : Lp H 1 (volume.restrict (Ioo a b))} {w₁ w₂ : ℝ → H}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₁ t)))
      (fun t ↦ f t - A t (u₁ t) + ι.gelfandDual (g₁ t)) 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₂ t)))
      (fun t ↦ f t - A t (u₂ t) + ι.gelfandDual (g₂ t)) 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo a b))) (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo a b)))
    (hd₁ : MemLp (fun t ↦ f t - A t (u₁ t)) 2 (volume.restrict (Ioo a b)))
    (hd₂ : MemLp (fun t ↦ f t - A t (u₂ t)) 2 (volume.restrict (Ioo a b)))
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b)) (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    (h₀ : w₁ a = w₂ a) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w₁ t - w₂ t‖ ^ 2 + α * ∫ r in a..t, ‖u₁ r - u₂ r‖ ^ 2 ≤
      (2 * exp (2 * β * (b - a)) * dist g₁ g₂) ^ 2 := by
  have hg : IntegrableOn (⇑g₁ - ⇑g₂) (Ioo a b) :=
    (L1.integrable_coeFn g₁).sub (L1.integrable_coeFn g₂)
  have h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι ((u₁ - u₂) t)))
      (fun t ↦ -A t ((u₁ - u₂) t) + ι.gelfandDual ((⇑g₁ - ⇑g₂) t)) 1 := by
    refine ((h₁.sub h₂).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv (.of_forall fun t ↦ ?_)
    · simp
    · simp only [Pi.sub_apply, map_sub]
      abel
  have hd : MemLp (fun t ↦ -A t ((u₁ - u₂) t)) 2 (volume.restrict (Ioo a b)) :=
    (hd₁.sub hd₂).ae_eq (.of_forall fun t ↦ by
      simp only [Pi.sub_apply, map_sub]
      abel)
  have hae : (fun t ↦ ι ((u₁ - u₂) t)) =ᵐ[volume.restrict (Ioo a b)] w₁ - w₂ := by
    filter_upwards [hae₁, hae₂] with t ht₁ ht₂
    simp [← ht₁, ← ht₂]
  have key := h.norm_sq_add_mul_integral_le_of_gelfandDual_add (f := fun _ ↦ 0) (hu₁.sub hu₂) hd
    (MemLp.zero' (ε := StrongDual ℝ V)) hg hα hβ hA (.of_forall fun t ↦ neg_add_cancel _)
    (hw₁.sub hw₂) hae ht
  have hnn : 0 ≤ ∫ r in a..t, ‖(⇑g₁ - ⇑g₂) r‖ :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
  have hint : ∫ r in a..t, ‖(⇑g₁ - ⇑g₂) r‖ ≤ dist g₁ g₂ := by
    simp_rw [L1.dist_eq_integral_dist, dist_eq_norm]
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hg.norm (.of_forall fun _ ↦ norm_nonneg _)
      (.of_forall (Ioo_subset_Ioo_right ht.2))
  calc ‖w₁ t - w₂ t‖ ^ 2 + α * ∫ r in a..t, ‖u₁ r - u₂ r‖ ^ 2
      ≤ (2 * exp (2 * β * (t - a)) * ∫ r in a..t, ‖(⇑g₁ - ⇑g₂) r‖) ^ 2 := by
        refine key.trans_eq ?_
        simp [h₀]
        ring
    _ ≤ (2 * exp (2 * β * (b - a)) * dist g₁ g₂) ^ 2 := by
        gcongr
        exact ht.2

omit [CompleteSpace V] [CompleteSpace H] in
/-- The equation `u' + A u = f + ι* g` passes to limits in `L²(a, b; V)` and `L¹(a, b; H)`. -/
private theorem hasWeakLineDerivOn_of_tendsto
    (hA_bound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ Λ)
    (hAv : ∀ v : Lp V 2 (volume.restrict (Ioo a b)),
      MemLp (fun t ↦ f t - A t (v t)) 2 (volume.restrict (Ioo a b)))
    {x : ℕ → Lp H 1 (volume.restrict (Ioo a b))} {g : Lp H 1 (volume.restrict (Ioo a b))}
    {v : ℕ → Lp V 2 (volume.restrict (Ioo a b))} {v₀ : Lp V 2 (volume.restrict (Ioo a b))}
    (hx : Tendsto x atTop (𝓝 g)) (hv : Tendsto v atTop (𝓝 v₀))
    (h : ∀ n, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (v n t)))
      (fun t ↦ f t - A t (v n t) + ι.gelfandDual (x n t)) 1) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (v₀ t)))
      (fun t ↦ f t - A t (v₀ t) + ι.gelfandDual (g t)) 1 := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hvL := tendsto_lintegral_enorm_sub_of_tendsto_Lp hv
  -- `A vₙ → A v₀` in `L¹`, because `A` is bounded.
  have hAL : Tendsto (fun n ↦ ∫⁻ t in Ioo a b, ‖f t - A t (v n t) - (f t - A t (v₀ t))‖ₑ) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hvL (.inr (ENNReal.ofReal_ne_top (r := Λ))))
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hA_bound] with t ht
    rw [sub_sub_sub_cancel_left, ← map_sub, eNorm_sub_rev (v n t)]
    refine ((A t).le_opENorm _).trans ?_
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ht
  have hv₀ : IntegrableOn (fun t ↦ ι.gelfandDual (ι (v₀ t))) (Ioo a b) :=
    ((ι.gelfandDual.comp ι).comp_memLp' (Lp.memLp v₀)).integrable one_le_two
  have hd₀ : IntegrableOn (fun t ↦ f t - A t (v₀ t) + ι.gelfandDual (g t)) (Ioo a b) :=
    ((hAv v₀).integrable one_le_two).add
      (ι.gelfandDual.integrable_comp (L1.integrable_coeFn g))
  exact hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub hv₀.locallyIntegrableOn
    hd₀.locallyIntegrableOn h
    ((ι.gelfandDual.comp ι).lipschitzWith.tendsto_lintegral_enorm_comp_sub hvL)
    (tendsto_setLIntegral_enorm_add_sub
      (fun n ↦ ((hAv (v n)).sub (hAv v₀)).aestronglyMeasurable) hAL
      (ι.gelfandDual.lipschitzWith.tendsto_lintegral_enorm_comp_sub
        (tendsto_lintegral_enorm_sub_of_tendsto_Lp hx)))

variable [TopologicalSpace.SeparableSpace V]

/-- Existence for a square-integrable forcing `x`, with the solution given as a class in
`L²(a, b; V)`. -/
private theorem exists_Lp_solution (hι : DenseRange ι) (hab : a ≤ b)
    (hA : ∀ u v, AEStronglyMeasurable (fun t ↦ A t u v) (volume.restrict (Ioo a b)))
    (hA_bound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ Λ) (hα : 0 < α)
    (hA_garding : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (x : ℝ → H)
    (hx : MemLp x 2 (volume.restrict (Ioo a b))) (u₀ : H) :
    ∃ (v : Lp V 2 (volume.restrict (Ioo a b))) (w : ℝ → H),
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (v t)))
        (fun t ↦ f t - A t (v t) + ι.gelfandDual (x t)) 1 ∧ ContinuousOn w (Icc a b) ∧
        (fun t ↦ ι (v t)) =ᵐ[volume.restrict (Ioo a b)] w ∧ w a = u₀ := by
  obtain ⟨u, w, hu, -, h, hw, hae, hw₀⟩ := exists_hasWeakLineDerivOn_gelfandDual hι hab hA
    hA_bound hα hA_garding (hf.add (ι.gelfandDual.comp_memLp' hx)) u₀
  refine ⟨hu.toLp u, w, (h.congr_ae ?_).congr_ae_deriv ?_, hw, ?_, hw₀⟩
  · exact hu.coeFn_toLp.symm.fun_comp fun v ↦ ι.gelfandDual (ι v)
  · filter_upwards [hu.coeFn_toLp] with t ht
    simp only [ht, Pi.add_apply, Function.comp_apply]
    abel
  · exact (hu.coeFn_toLp.fun_comp ι).trans hae

/-- **Approximation.** For `β ≥ 0` there are square-integrable `xₙ → g` in `L¹(a, b; H)` such that
the solutions `vₙ` for the forcing `f + ι* xₙ` with initial value `u₀` converge in `L²(a, b; V)`,
and their continuous representatives converge uniformly on `[a, b]`. -/
private theorem exists_tendsto_solution (hι : DenseRange ι) (hab : a ≤ b) (hβ : 0 ≤ β)
    (hA : ∀ u v, AEStronglyMeasurable (fun t ↦ A t u v) (volume.restrict (Ioo a b)))
    (hA_bound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ Λ) (hα : 0 < α)
    (hA_garding : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hAv : ∀ v : Lp V 2 (volume.restrict (Ioo a b)),
      MemLp (fun t ↦ f t - A t (v t)) 2 (volume.restrict (Ioo a b)))
    (g : Lp H 1 (volume.restrict (Ioo a b))) (u₀ : H) :
    ∃ (x : ℕ → Lp H 1 (volume.restrict (Ioo a b))) (v : ℕ → Lp V 2 (volume.restrict (Ioo a b)))
      (v₀ : Lp V 2 (volume.restrict (Ioo a b))) (w : ℕ → ℝ → H) (w₀ : ℝ → H),
      Tendsto x atTop (𝓝 g) ∧ Tendsto v atTop (𝓝 v₀) ∧
      TendstoUniformlyOn w w₀ atTop (Icc a b) ∧ ∀ n,
        HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (v n t)))
          (fun t ↦ f t - A t (v n t) + ι.gelfandDual (x n t)) 1 ∧
        ContinuousOn (w n) (Icc a b) ∧
        (fun t ↦ ι (v n t)) =ᵐ[volume.restrict (Ioo a b)] w n ∧ w n a = u₀ := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.1 (Lp.simpleFunc.dense ENNReal.one_ne_top g)
  choose v w h hw hae hw₀ using fun n ↦ exists_Lp_solution hι hab hA hA_bound hα hA_garding hf
    (x n) (((Lp.simpleFunc.toSimpleFunc ⟨x n, hx n⟩).memLp_of_isFiniteMeasure 2 _).ae_eq
      (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨x n, hx n⟩)) u₀
  -- Both sequences are Cauchy because `x` is.
  set C := 2 * exp (2 * β * (b - a))
  have hest (n m : ℕ) {t : ℝ} (ht : t ∈ Icc a b) := norm_sq_sub_add_mul_integral_le (h n) (h m)
    (Lp.memLp _) (Lp.memLp _) (hAv _) (hAv _) hα hβ hA_garding (hw n) (hae n) (hw m) (hae m)
    ((hw₀ n).trans (hw₀ m).symm) ht
  have hxc := cauchySeq_iff_tendsto_dist_atTop_0.1 hxt.cauchySeq
  have hvc : CauchySeq v := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (g := fun n ↦ C / √α * dist (x n.1) (x n.2)) (fun n ↦ ?_)
      (by simpa using hxc.const_mul (C / √α)))
    have hle := hest n.1 n.2 (right_mem_Icc.2 hab)
    have hnorm : dist (v n.1) (v n.2) ^ 2 = ∫ r in a..b, ‖v n.1 r - v n.2 r‖ ^ 2 := by
      rw [dist_eq_norm, ← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral.integral_of_le hab,
        integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae ((Lp.coeFn_sub (v n.1) (v n.2)).fun_comp fun y ↦ ‖y‖ ^ 2)
    rw [← hnorm] at hle
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt hα.le]
    linarith [sq_nonneg ‖w n.1 b - w n.2 b‖]
  have hwc : UniformCauchySeqOn w atTop (Icc a b) := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hxt.cauchySeq (ε / C) (by positivity)
    refine ⟨N, fun n hn m hm t ht ↦ ?_⟩
    have hle : ‖w n t - w m t‖ ^ 2 ≤ (C * dist (x n) (x m)) ^ 2 :=
      (le_add_of_nonneg_right (mul_nonneg hα.le
        (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity))).trans (hest n m ht)
    rw [dist_eq_norm]
    exact (le_of_sq_le_sq hle (by positivity)).trans_lt
      ((lt_div_iff₀' (by positivity)).1 (hN n hn m hm))
  obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hvc
  choose! w₀ hw₀' using fun t (ht : t ∈ Icc a b) ↦ cauchySeq_tendsto_of_complete (hwc.cauchySeq ht)
  exact ⟨x, v, v₀, w, w₀, hxt, hv₀, hwc.tendstoUniformlyOn_of_tendsto hw₀',
    fun n ↦ ⟨h n, hw n, hae n, hw₀ n⟩⟩

/-- **Existence for a forcing in `L²(a, b; V*) + L¹(a, b; H)`.** Let `V` be a separable Banach
space, `H` a Hilbert space and `ι : V →L[ℝ] H` with dense range. Let `A(t) : V →L[ℝ] V*` be weakly
measurable and essentially bounded by `Λ`, and let it satisfy Gårding's inequality
`α ‖v‖² - β ‖ι v‖² ≤ A(t) v v` with `α > 0`. Then for all `f ∈ L²(a, b; V*)`, `g ∈ L¹(a, b; H)` and
`u₀ ∈ H` there is a weak solution `u ∈ L²(a, b; V)` of `u' + A(t) u = f + ι* g`, `u(a) = u₀`. Its
weak derivative is `(f - A u) + ι* g` with `f - A u ∈ L²(a, b; V*)`, and the initial value is taken
by a representative `w` of `ι ∘ u` continuous on `[a, b]`. For `β ≥ 0` it is unique, by
`TauCeti.HasWeakLineDerivOn.eqOn_and_ae_eq_of_gelfandDual_add`. For `g = 0` see
`TauCeti.exists_hasWeakLineDerivOn_gelfandDual`. -/
theorem exists_hasWeakLineDerivOn_gelfandDual_add (hι : DenseRange ι) (hab : a ≤ b)
    (hA : ∀ u v, AEStronglyMeasurable (fun t ↦ A t u v) (volume.restrict (Ioo a b)))
    (hA_bound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ Λ) (hα : 0 < α)
    (hA_garding : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hg : IntegrableOn g (Ioo a b)) (u₀ : H) :
    ∃ u : ℝ → V, ∃ w : ℝ → H, MemLp u 2 (volume.restrict (Ioo a b)) ∧
      MemLp (fun t ↦ f t - A t (u t)) 2 (volume.restrict (Ioo a b)) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
        (fun t ↦ f t - A t (u t) + ι.gelfandDual (g t)) 1 ∧
      ContinuousOn w (Icc a b) ∧ (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧
      w a = u₀ := by
  rcases hab.eq_or_lt with rfl | hab'
  · obtain ⟨u, w, hu, hd, h, hw, hae, hw₀⟩ :=
      exists_hasWeakLineDerivOn_gelfandDual hι hab hA hA_bound hα hA_garding hf u₀
    exact ⟨u, w, hu, hd, h.congr_ae_deriv (by simp [EventuallyEq]), hw, hae, hw₀⟩
  obtain ⟨B, hB⟩ := exists_isCoercive_of_ae_garding hab' hα hA_garding
  have := hB.separableSpace_strongDual
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hAv (v : Lp V 2 (volume.restrict (Ioo a b))) :
      MemLp (fun t ↦ f t - A t (v t)) 2 (volume.restrict (Ioo a b)) :=
    hf.sub ((Lp.memLp v).clm_apply_of_forall_aestronglyMeasurable hA hA_bound)
  -- Gårding's inequality also holds with `max β 0` instead of `β`.
  have hA' : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v,
      α * ‖v‖ ^ 2 - max β 0 * ‖ι v‖ ^ 2 ≤ A t v v := by
    filter_upwards [hA_garding] with t ht v
    exact (by gcongr; exact le_max_left _ _ : _ ≤ α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2).trans (ht v)
  obtain ⟨x, v, v₀, w, w₀, hx, hv, hw, h⟩ := exists_tendsto_solution hι hab (le_max_right β 0) hA
    hA_bound hα hA' hf hAv (hg.toL1 g) u₀
  have hw₀ : ContinuousOn w₀ (Icc a b) := hw.continuousOn (.of_forall fun n ↦ (h n).2.1)
  have hιv (n : ℕ) : AEStronglyMeasurable (fun t ↦ ι (v n t)) (volume.restrict (Ioo a b)) :=
    (ι.comp_memLp' (Lp.memLp (v n))).aestronglyMeasurable
  refine ⟨v₀, w₀, Lp.memLp v₀, hAv v₀,
    (hasWeakLineDerivOn_of_tendsto hA_bound hAv hx hv fun n ↦ (h n).1).congr_ae_deriv ?_, hw₀, ?_,
    tendsto_nhds_unique (hw.tendsto_at (left_mem_Icc.2 hab)) (by simp [(h _).2.2.2])⟩
  · filter_upwards [hg.coeFn_toL1] with t ht
    rw [ht]
  · -- `ι vₙ` converges in measure to `ι v₀` as well as to `w₀`.
    refine tendstoInMeasure_ae_unique ((tendstoInMeasure_of_tendsto_Lp hv).continuous_comp
      ι.continuous (.of_forall hιv)) (tendstoInMeasure_of_tendsto_ae hιv ?_)
    filter_upwards [ae_all_iff.2 fun n ↦ (h n).2.2.1, ae_restrict_mem measurableSet_Ioo]
      with t hwt htI
    exact (hw.tendsto_at (Ioo_subset_Icc_self htI)).congr fun n ↦ (hwt n).symm

end TauCeti
