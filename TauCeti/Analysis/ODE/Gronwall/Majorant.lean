/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Grönwall's inequality through an integral majorant

Energy estimates often bound a quantity `u` by the integral of a second quantity `g`, which is in
turn controlled affinely by `u`: `u t ≤ α + ∫ₐᵗ g` and `g ≤ A + β u`, with integrable nonnegative
`A` and `β`. Then `u t ≤ (α + ∫ₐᵗ A) exp (∫ₐᵗ β)`
(`TauCeti.le_add_integral_mul_exp_integral_of_le_add_integral`). This is the integral Grönwall
inequality `TauCeti.le_mul_exp_integral_of_le_add_integral_mul` after substituting the majorant of
`g`, with the forcing `A` absorbed into the constant on each `[a, t]`.

For example, with `u = log⁺ ‖v‖_{Hˢ}` and `g = ‖∇v‖_∞` for a solution `v` of the Euler equations,
the energy estimate and a logarithmic Sobolev inequality give exactly these two bounds, and the
conclusion is the double-exponential bound of Beale, Kato and Majda.
-/

public section

open Set MeasureTheory Real

namespace TauCeti

/-- **Grönwall's inequality through an integral majorant.** Let `u s ≤ α + ∫ₐˢ g` for every
`s ∈ [a, b]`, where `g ≤ A + β u` almost everywhere on `[a, b]`, with `g`, `A` and `β` integrable
there and `A` and `β` almost everywhere nonnegative there. Then `u t ≤ (α + ∫ₐᵗ A) exp (∫ₐᵗ β)`
for every `t ∈ [a, b]`. -/
theorem le_add_integral_mul_exp_integral_of_le_add_integral {u g A β : ℝ → ℝ} {a b α t : ℝ}
    (hg : IntegrableOn g (Icc a b)) (hA : IntegrableOn A (Icc a b))
    (hβ : IntegrableOn β (Icc a b)) (hA₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ A s)
    (hβ₀ : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ β s)
    (hgA : ∀ᵐ s ∂volume.restrict (Icc a b), g s ≤ A s + β s * u s)
    (hu : ∀ s ∈ Icc a b, u s ≤ α + ∫ r in a..s, g r) (ht : t ∈ Icc a b) :
    u t ≤ (α + ∫ s in a..t, A s) * exp (∫ s in a..t, β s) := by
  -- Grönwall's inequality applies to the continuous majorant `v s = α + ∫ₐˢ g` of `u`.
  set v : ℝ → ℝ := fun s ↦ α + ∫ r in a..s, g r
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hab : a ≤ b := ht.1.trans ht.2
  have hvc : ContinuousOn v (Icc a b) := by
    refine continuousOn_const.add ?_
    have := intervalIntegral.continuousOn_primitive_interval (f := g) (a := a) (b := b)
      (μ := volume) (by rwa [uIcc_of_le hab])
    rwa [uIcc_of_le hab] at this
  have hβv : IntegrableOn (fun s ↦ β s * v s) (Icc a b) := hβ.mul_continuousOn hvc isCompact_Icc
  -- `g ≤ A + β v`, as `β ≥ 0` and `u ≤ v`.
  have hgv : ∀ᵐ s ∂volume.restrict (Icc a b), g s ≤ A s + β s * v s := by
    filter_upwards [hgA, hβ₀, ae_restrict_mem measurableSet_Icc] with s hs hs₀ hsI
    nlinarith [mul_le_mul_of_nonneg_left (hu s hsI) hs₀]
  -- On `[a, t]`, `v s ≤ α + ∫ₐˢ A + ∫ₐˢ β v ≤ (α + ∫ₐᵗ A) + ∫ₐˢ β v`.
  have hrec (s : ℝ) (hs : s ∈ Icc a t) :
      v s ≤ (α + ∫ r in a..t, A r) + ∫ r in a..s, β r * v r := by
    have hst : Icc a s ⊆ Icc a b := (Icc_subset_Icc_right hs.2).trans hsub
    have hint {f : ℝ → ℝ} (hf : IntegrableOn f (Icc a b)) : IntervalIntegrable f volume a s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).2 (hf.mono_set hst)
    have hgs : ∫ r in a..s, g r ≤ (∫ r in a..s, A r) + ∫ r in a..s, β r * v r := by
      rw [← intervalIntegral.integral_add (hint hA) (hint hβv)]
      exact intervalIntegral.integral_mono_ae_restrict hs.1 (hint hg) ((hint hA).add (hint hβv))
        (ae_restrict_of_ae_restrict_of_subset hst hgv)
    have hAs : ∫ r in a..s, A r ≤ ∫ r in a..t, A r :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hsub) hA₀)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hA.mono_set hsub))
    simp only [v]
    linarith
  exact (hu t ht).trans <| le_mul_exp_integral_of_le_add_integral_mul (hβ.mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub hβ₀) (hβv.mono_set hsub)
    (ae_restrict_of_forall_mem measurableSet_Icc hrec) (right_mem_Icc.2 ht.1)
    (hrec t (right_mem_Icc.2 ht.1))

end TauCeti
