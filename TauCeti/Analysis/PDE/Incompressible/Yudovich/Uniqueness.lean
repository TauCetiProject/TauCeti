/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Yudovich.WeakContinuity
public import TauCeti.Dynamics.Flow.Interval
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Flow
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Lagrangian
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.TimeContinuity
import TauCeti.Analysis.PDE.Transport.LogLipschitz
import TauCeti.Dynamics.Flow.LogLipschitz
import TauCeti.Dynamics.Flow.Transport
import TauCeti.MeasureTheory.Integral.Bochner.MeasurePreserving

/-!
# Uniqueness of Yudovich solutions

Every Yudovich solution of the two-dimensional Euler equations is Lagrangian.
Pass to its weakly continuous representative `ω'` (`Yudovich/WeakContinuity.lean`). Then `ω'`
is carried by the flow `φ` of its own velocity: `ω' t ∘ φ t = ω' a` almost everywhere
(`Orientation.IsYudovichSolution.exists_lagrangian`).

The difference `ω' t - ω' a ∘ (φ t)⁻¹` solves the linear continuity equation with the
log-Lipschitz velocity `ω' ⋆ K`, with initial value `0`. So it vanishes, by
`TauCeti.ae_eq_zero_of_weak_continuity_equation`. Uniqueness of Lagrangian evolutions
(`Orientation.ae_eq_of_isFlowOn_convolution_biotSavartKernel`) then gives Yudovich's uniqueness
theorem (`Orientation.IsYudovichSolution.ae_eq`): two Yudovich solutions with the same initial
vorticity agree.

## Main declarations

* `Orientation.comp_ae_eq_of_isFlowOn`: weakly continuous weak solutions are carried by their flow.
* `Orientation.IsYudovichSolution.exists_lagrangian`: Yudovich solutions are Lagrangian.
* `Orientation.IsYudovichSolution.ae_eq`: uniqueness of Yudovich solutions.

## References

* V. I. Yudovich, *Non-stationary flow of an ideal incompressible liquid*, Zh. Vychisl. Mat. Mat.
  Fiz. 3 (1963), 1032–1066.
* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 8.
-/

public noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set TauCeti
open scoped Convolution ENNReal NNReal Real Topology

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] {o : Orientation ℝ E (Fin 2)}
  {ω₀ : E → ℝ} {ω : ℝ → E → ℝ} {a b c : ℝ}

/-- **Weak solutions are carried by their flow.** Let `w t` be bounded in `L¹ ∩ L^∞` for
`t ∈ [a, c]` and weakly continuous against continuous compactly supported functions, with
velocity `u t = w t ⋆ K` continuous in time at every point, and let it solve the vorticity equation
`∂ₜw + u · ∇w = 0` weakly on `[a, c)` with initial value `w a`. Then `w` is carried by every flow
`φ` of `u` on `[a, c]`: `w t ∘ φ t = w a` almost everywhere for every `t ∈ [a, c]`. -/
theorem comp_ae_eq_of_isFlowOn (hac : a < c) {w : ℝ → E → ℝ} {A M : ℝ}
    (hω : ∀ t ∈ Icc a c, Integrable (w t)) (hA : ∀ t ∈ Icc a c, ∫ y, ‖w t y‖ ≤ A)
    (hM : ∀ t ∈ Icc a c, ∀ᵐ y, ‖w t y‖ ≤ M)
    (hc : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ x, w t x * g x) (Icc a c))
    (hcont : ∀ x, ContinuousOn (fun t ↦ (w t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a c))
    (hweak : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Iio c ×ˢ univ → (∫ t in Ioo a c, ∫ x, w t x *
        fderiv ℝ ψ (t, x) (1, (w t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)) +
          ∫ x, w a x * ψ (a, x) = 0)
    {φ : ℝ → E → E} (hφ : IsFlowOn (fun t ↦ w t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a c) :
    ∀ t ∈ Icc a c, w t ∘ φ t =ᵐ[volume] w a := by
  have ha : a ∈ Icc a c := left_mem_Icc.2 hac.le
  have hM0 : 0 ≤ M := by obtain ⟨y, hy⟩ := (hM a ha).exists; exact (norm_nonneg _).trans hy
  have hLL (s : ℝ) (hs : s ∈ Icc a c) :
      LogLipschitzWith (7 * (A + M)).toNNReal (w s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) :=
    (o.logLipschitzWith_convolution_biotSavartKernel (hω s hs) (hM s hs)).weaken
      (Real.toNNReal_le_toNNReal (by gcongr; exact hA s hs))
  have := FiniteDimensional.completeSpace ℝ E
  have he (t : ℝ) (ht : t ∈ Icc a c) : ∃ e : E ≃ₜ E, ⇑e = φ t ∧ MeasurePreserving e := by
    obtain ⟨e, he, -⟩ := hφ.exists_homeomorph_of_logLipschitzWith hcont hLL ht
    exact ⟨e, he, he ▸ o.measurePreserving_of_isFlowOn_convolution_biotSavartKernel hω hA hM
      hcont hφ ht⟩
  have hint (t : ℝ) (ht : t ∈ Icc a c) : Integrable (fun y ↦ w a (invFun (φ t) y)) ∧
      ∫ y, ‖w a (invFun (φ t) y)‖ = ∫ x, ‖w a x‖ := by
    obtain ⟨e, he', hmp⟩ := he t ht
    rw [← he']
    exact ⟨MeasurePreserving.integrable_comp_invFun (e := e.toMeasurableEquiv) hmp (hω a ha),
      MeasurePreserving.integral_comp_invFun (e := e.toMeasurableEquiv) hmp fun x ↦ ‖w a x‖⟩
  have hbd {g : E → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) {f : E → ℝ}
      (hf : Integrable f) : Integrable fun x ↦ f x * g x :=
    hf.mul_of_top_left (hg.memLp_top_of_hasCompactSupport hgc _)
  have hρ0 := ae_eq_zero_of_weak_continuity_equation (A := 2 * A) (V := √(2 * A * M / π))
    (C := (7 * (A + M)).toNNReal) (ρ := fun t y ↦ w t y - w a (invFun (φ t) y))
    (v := fun t ↦ w t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) hac
    (fun t ht ↦ (hω t ht).sub (hint t ht).1) (fun t ht ↦ ?_) (fun g hg hgc ↦ ?_)
    (fun t ht x ↦ o.norm_convolution_biotSavartKernel_le_of_integral_norm_le hM0 (hω t ht)
      (hA t ht) (hM t ht) x) hLL hcont fun ψ hψ hψc hψs ↦
      hφ.integral_integral_sub_comp_invFun_mul_eq_zero hac hω hA hc
        (LogLipschitzWith.continuousOn_uncurry hLL hcont)
        (hφ.continuousOn_of_logLipschitzWith hLL) he (hψ.of_le (by simp)) hψc hψs
        (hweak ψ hψ hψc hψs)
  · intro t ht
    obtain ⟨e, he', hmp⟩ := he t ht
    have heq : w t =ᵐ[volume] fun y ↦ w a (invFun (φ t) y) :=
      (hρ0 t ht).mono fun y hy ↦ sub_eq_zero.1 hy
    rw [← he'] at heq ⊢
    exact (hmp.quasiMeasurePreserving.ae_eq_comp heq).trans
      (EventuallyEq.of_eq (funext fun x ↦ congrArg (w a) (leftInverse_invFun e.injective x)))
  · calc ∫ y, ‖w t y - w a (invFun (φ t) y)‖
        ≤ ∫ y, (‖w t y‖ + ‖w a (invFun (φ t) y)‖) :=
          integral_mono ((hω t ht).sub (hint t ht).1).norm ((hω t ht).norm.add (hint t ht).1.norm)
            fun y ↦ norm_sub_le _ _
      _ ≤ 2 * A := by
          rw [integral_add (hω t ht).norm (hint t ht).1.norm, (hint t ht).2]
          linarith [hA t ht, hA a ha]
  · refine ((hc g hg hgc).sub
      (hφ.continuousOn_integral_comp_invFun_mul he (hω a ha) hg hgc)).congr fun t ht ↦ ?_
    rw [Pi.sub_apply, ← integral_sub (hbd hg hgc (hω t ht)) (hbd hg hgc (hint t ht).1)]
    congr 1; ext x; ring

/-- **Yudovich solutions are Lagrangian.** A Yudovich solution on `[a, b)` agrees at almost every
time with a family `ω'` that starts at `ω₀` in the sense of distributions, is bounded in
`L¹ ∩ L^∞` on `[a, b]`, has velocity continuous in time at every point, and, on every `[a, c]` with
`c < b`, is carried by a flow `φ` of its velocity. -/
theorem IsYudovichSolution.exists_lagrangian (h : o.IsYudovichSolution ω₀ ω a b) (hab : a < b) :
    ∃ ω' : ℝ → E → ℝ, (∀ᵐ t ∂volume.restrict (Ioo a b), ω' t =ᵐ[volume] ω t) ∧
      (∀ ζ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
        ∫ x, ω' a x * ζ x = ∫ x, ω₀ x * ζ x) ∧
      ∃ A M : ℝ, (∀ t ∈ Icc a b, Integrable (ω' t) ∧ ∫ y, ‖ω' t y‖ ≤ A ∧
        ∀ᵐ y, ‖ω' t y‖ ≤ M) ∧
      (∀ x, ContinuousOn (fun t ↦ (ω' t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b)) ∧
      ∀ c ∈ Ioo a b, ∃ φ : ℝ → E → E,
        IsFlowOn (fun t ↦ ω' t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a c ∧
        ∀ t ∈ Icc a c, ω' t ∘ φ t =ᵐ[volume] ω' a := by
  obtain ⟨ω', hm, hae, hc, hi⟩ := h.exists_weaklyContinuous hab
  obtain ⟨A, M, -, hM0, hb⟩ := h.exists_bounds_of_ae_eq hab hm hae hc
  have hcont := continuousOn_convolution_biotSavartKernel_of_weak (o := o) hM0
    (fun t ht ↦ (hb t ht).1) (fun t ht ↦ (hb t ht).2.1) (fun t ht ↦ (hb t ht).2.2) hc
  refine ⟨ω', hae, hi, A, M, hb, hcont, fun c hc' ↦ ?_⟩
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc'.2.le
  obtain ⟨φ, hφ, -⟩ := o.exists_isFlowOn_convolution_biotSavartKernel
    (fun t ht ↦ (hb t (hsub ht)).1) (fun t ht ↦ (hb t (hsub ht)).2.1)
    (fun t ht ↦ (hb t (hsub ht)).2.2) fun x ↦ (hcont x).mono hsub
  refine ⟨φ, hφ, comp_ae_eq_of_isFlowOn hc'.1 (fun t ht ↦ (hb t (hsub ht)).1)
    (fun t ht ↦ (hb t (hsub ht)).2.1) (fun t ht ↦ (hb t (hsub ht)).2.2)
    (fun g hg hgc ↦ (hc g (hg.memLp_of_hasCompactSupport hgc)).mono hsub)
    (fun x ↦ (hcont x).mono hsub) (fun ψ hψ hψc hψs ↦ ?_) hφ⟩
  exact (h.mono hc'.2.le).integral_integral_mul_fderiv_add_integral_mul_eq_zero_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hc'.2.le) hae) hi hψ hψc hψs

/-- **Uniqueness of Yudovich solutions.** Two Yudovich solutions of the two-dimensional Euler
equations on `[a, b)` with the same initial vorticity `ω₀` agree at almost every time,
almost everywhere in space. -/
theorem IsYudovichSolution.ae_eq {ω' : ℝ → E → ℝ} (h : o.IsYudovichSolution ω₀ ω a b)
    (h' : o.IsYudovichSolution ω₀ ω' a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ω t =ᵐ[volume] ω' t := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  obtain ⟨ω₁, hae₁, hi₁, A₁, M₁, hb₁, hcont₁, hL₁⟩ := h.exists_lagrangian hab
  obtain ⟨ω₂, hae₂, hi₂, A₂, M₂, hb₂, hcont₂, hL₂⟩ := h'.exists_lagrangian hab
  -- The representatives start at the same function.
  have h0 : ω₂ a =ᵐ[volume] ω₁ a := by
    have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hb₂ a ha).1.sub (hb₁ a ha).1).locallyIntegrable fun g hg hgc ↦ by
        have hint {f : E → ℝ} (hf : Integrable f) : Integrable fun x ↦ f x * g x :=
          hf.mul_of_top_left (hg.continuous.memLp_top_of_hasCompactSupport hgc _)
        simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
        rw [integral_sub ((hint (hb₂ a ha).1).congr (ae_of_all _ fun _ ↦ mul_comm _ _))
          ((hint (hb₁ a ha).1).congr (ae_of_all _ fun _ ↦ mul_comm _ _))]
        simp only [mul_comm (g _)]
        rw [hi₁ g hg hgc, hi₂ g hg hgc, sub_self]
    exact hz.mono fun x hx ↦ sub_eq_zero.1 hx
  have key (t : ℝ) (ht : t ∈ Ioo a b) : ω₁ t =ᵐ[volume] ω₂ t := by
    obtain ⟨φ₁, hφ₁, htr₁⟩ := hL₁ t ht
    obtain ⟨φ₂, hφ₂, htr₂⟩ := hL₂ t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2.le
    exact o.ae_eq_of_isFlowOn_convolution_biotSavartKernel (A := max A₁ A₂) (M := max M₁ M₂)
      (fun s hs ↦ (hb₁ s (hsub hs)).1) (fun s hs ↦ (hb₂ s (hsub hs)).1)
      (fun s hs ↦ (hb₁ s (hsub hs)).2.1.trans (le_max_left _ _))
      (fun s hs ↦ (hb₂ s (hsub hs)).2.1.trans (le_max_right _ _))
      (fun s hs ↦ (hb₁ s (hsub hs)).2.2.mono fun _ hy ↦ hy.trans (le_max_left _ _))
      (fun s hs ↦ (hb₂ s (hsub hs)).2.2.mono fun _ hy ↦ hy.trans (le_max_right _ _))
      (fun x ↦ (hcont₁ x).mono hsub) (fun x ↦ (hcont₂ x).mono hsub) hφ₁ hφ₂ htr₁
      (fun s hs ↦ (htr₂ s hs).trans h0) (right_mem_Icc.2 ht.1.le)
  filter_upwards [hae₁, hae₂, ae_restrict_mem measurableSet_Ioo] with t h₁ h₂ ht
  exact h₁.symm.trans ((key t ht).trans h₂)

end Orientation
