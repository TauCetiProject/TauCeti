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
import TauCeti.Analysis.PDE.Transport.LogLipschitz
import TauCeti.Dynamics.Flow.LogLipschitz
import TauCeti.Dynamics.Flow.Transport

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

* `TauCeti.comp_invFun_facts`: a density carried by an area-preserving flow.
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

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {a c : ℝ}

/-- The inverse `Function.invFun e` of an area-preserving homeomorphism `e` preserves area and is a
measurable embedding. -/
lemma measurePreserving_invFun {e : E ≃ₜ E} (hmp : MeasurePreserving e) :
    MeasurePreserving (invFun e) ∧ MeasurableEmbedding (invFun e) := by
  have h : invFun e = e.toMeasurableEquiv.symm := funext fun y ↦ e.injective (by
    rw [invFun_eq ⟨e.symm y, e.apply_symm_apply y⟩]; exact (e.apply_symm_apply y).symm)
  rw [h]
  exact ⟨MeasurePreserving.symm e.toMeasurableEquiv hmp,
    e.toMeasurableEquiv.symm.measurableEmbedding⟩

/-- **A density carried by a flow.** Let the time maps of a flow `φ` on `[a, c]` be area-preserving
homeomorphisms and let `ω₁` be integrable. Then `ω₁ ∘ (φ t)⁻¹` is carried along by `φ`, has the
`L¹` norm of `ω₁`, and is weakly continuous in time against continuous compactly supported
functions. -/
lemma comp_invFun_facts {v φ : ℝ → E → E} (hφ : IsFlowOn v φ a c)
    (he : ∀ t ∈ Icc a c, ∃ e : E ≃ₜ E, ⇑e = φ t ∧ MeasurePreserving e) {ω₁ : E → ℝ}
    (hω₁ : Integrable ω₁) :
    (∀ t ∈ Icc a c, ∀ x, ω₁ (invFun (φ t) (φ t x)) = ω₁ x) ∧
    (∀ t ∈ Icc a c, Integrable (fun y ↦ ω₁ (invFun (φ t) y)) ∧
      ∫ y, ‖ω₁ (invFun (φ t) y)‖ = ∫ x, ‖ω₁ x‖) ∧
    ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ y, ω₁ (invFun (φ t) y) * g y) (Icc a c) := by
  refine ⟨fun t ht x ↦ ?_, fun t ht ↦ ?_, fun g hg hgc ↦ ?_⟩
  · obtain ⟨e, he', -⟩ := he t ht
    rw [← he', leftInverse_invFun e.injective x]
  · obtain ⟨e, he', hmp⟩ := he t ht
    obtain ⟨hmpi, hmei⟩ := measurePreserving_invFun hmp
    rw [← he']
    exact ⟨(hmpi.integrable_comp_emb hmei).2 hω₁, hmpi.integral_comp hmei fun x ↦ ‖ω₁ x‖⟩
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hgc
  have hcv (t : ℝ) (ht : t ∈ Icc a c) :
      ∫ y, ω₁ (invFun (φ t) y) * g y = ∫ x, ω₁ x * g (φ t x) := by
    obtain ⟨e, he', hmp⟩ := he t ht
    obtain ⟨hmpi, hmei⟩ := measurePreserving_invFun hmp
    rw [← he']
    refine Eq.trans ?_ (hmpi.integral_comp hmei fun x ↦ ω₁ x * g (e x))
    congr 1; ext y
    rw [invFun_eq ⟨e.symm y, e.apply_symm_apply y⟩]
  refine (continuousOn_of_dominated (F := fun t x ↦ ω₁ x * g (φ t x))
    (bound := fun x ↦ ‖ω₁ x‖ * B) (fun t ht ↦ ?_) (fun t _ ↦ ae_of_all _ fun x ↦ ?_)
    (hω₁.norm.mul_const B) (ae_of_all _ fun x ↦ ?_)).congr hcv
  · obtain ⟨e, he', -⟩ := he t ht
    have hφt : Continuous (φ t) := by rw [← he']; exact e.continuous
    exact hω₁.aestronglyMeasurable.mul (hg.comp hφt).aestronglyMeasurable
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · exact continuousOn_const.mul (hg.comp_continuousOn (hφ.isIntegralCurveOn x).continuousOn)

/-- **The difference with the transported density solves the linear equation.** Let `w` be
bounded in `L¹` and weakly continuous on `[a, c]` and solve `∂ₜw + u · ∇w = 0` weakly against `ψ`,
and let `φ` be a flow of `u` whose time maps are area-preserving homeomorphisms. Then
`w t - w a ∘ (φ t)⁻¹` solves the same equation against `ψ` with initial value `0`. -/
lemma integral_integral_sub_comp_invFun_mul_eq_zero (hac : a < c) {w : ℝ → E → ℝ} {A : ℝ}
    {u φ : ℝ → E → E} (hω : ∀ t ∈ Icc a c, Integrable (w t))
    (hA : ∀ t ∈ Icc a c, ∫ y, ‖w t y‖ ≤ A)
    (hc : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ x, w t x * g x) (Icc a c))
    (hφ : IsFlowOn u φ a c) (hv : ContinuousOn (uncurry u) (Icc a c ×ˢ univ))
    (hφc : ContinuousOn (uncurry φ) (Icc a c ×ˢ univ))
    (he : ∀ t ∈ Icc a c, ∃ e : E ≃ₜ E, ⇑e = φ t ∧ MeasurePreserving e)
    {ψ : ℝ × E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Iio c ×ˢ univ)
    (hweak : (∫ t in Ioo a c, ∫ x, w t x * fderiv ℝ ψ (t, x) (1, u t x)) +
      ∫ x, w a x * ψ (a, x) = 0) :
    ∫ t in Ioo a c, ∫ x, (w t x - w a (invFun (φ t) x)) * fderiv ℝ ψ (t, x) (1, u t x) = 0 := by
  have ha : a ∈ Icc a c := left_mem_Icc.2 hac.le
  obtain ⟨htr, hint, hwc⟩ := comp_invFun_facts hφ he (hω a ha)
  have hωa (x : E) : w a (invFun (φ a) x) = w a x := by simpa only [hφ.initial] using htr a ha x
  set D : ℝ → E → ℝ := fun t x ↦ fderiv ℝ ψ (t, x) (1, u t x)
  have hK : IsCompact (Prod.snd '' tsupport ψ) := hψc.image continuous_snd
  have hD : ContinuousOn (fun p : ℝ × E ↦ D p.1 p.2) (Icc a c ×ˢ univ) :=
    ((hψ.continuous_fderiv (by simp)).comp_continuousOn continuousOn_id).clm_apply
      (continuousOn_const.prodMk hv)
  have hDK (t : ℝ) (_ : t ∈ Icc a c) (x : E) (hx : x ∉ Prod.snd '' tsupport ψ) : D t x = 0 := by
    simp [D, fderiv_of_notMem_tsupport ℝ fun h ↦ hx ⟨(t, x), h, rfl⟩]
  have hDi (t : ℝ) (ht : t ∈ Icc a c) {f : E → ℝ} (hf : Integrable f) :
      Integrable fun x ↦ f x * D t x := by
    have hDt : Continuous (D t) := continuousOn_univ.1 (hD.comp (f := fun x : E ↦ (t, x))
      (Continuous.prodMk_right t).continuousOn fun x _ ↦ ⟨ht, mem_univ x⟩)
    obtain ⟨B, hB⟩ := hDt.bounded_above_of_compact_support (HasCompactSupport.intro hK (hDK t ht))
    exact hf.mul_bdd hDt.aestronglyMeasurable (ae_of_all _ hB)
  have hX := continuousOn_integral_mul isCompact_Icc hω hA hc hK hD hDK
  have hY := continuousOn_integral_mul (ρ := fun t y ↦ w a (invFun (φ t) y)) isCompact_Icc
    (fun t ht ↦ (hint t ht).1) (fun t ht ↦ ((hint t ht).2).trans_le (hA a ha)) hwc hK hD hDK
  have hT : ∫ t in Ioo a c, ∫ x, w a (invFun (φ t) x) * D t x = -∫ x, w a x * ψ (a, x) := by
    have hmp (t : ℝ) (ht : t ∈ Icc a c) : MeasurePreserving (φ t) :=
      let ⟨_, he', hmp⟩ := he t ht; he' ▸ hmp
    have hme (t : ℝ) (ht : t ∈ Icc a c) : MeasurableEmbedding (φ t) :=
      let ⟨e, he', _⟩ := he t ht; he' ▸ e.measurableEmbedding
    have h := hφ.integral_integral_fderiv_smul_eq_neg_integral hv hφc hmp hme
      (ω := fun t y ↦ w a (invFun (φ t) y)) (fun t ht x ↦ (htr t ht x).trans (hωa x).symm)
      (hint a ha).1 (hψ.of_le (by simp)) hψc hψs
    have hsd : ∫ t in Ioi a, ∫ x, fderiv ℝ ψ (t, x) (1, u t x) • w a (invFun (φ t) x) =
        ∫ t in Ioo a c, ∫ x, fderiv ℝ ψ (t, x) (1, u t x) • w a (invFun (φ t) x) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioo_subset_Ioi_self fun t ht ↦ ?_
      have hnot (x : E) : (t, x) ∉ tsupport ψ := fun h ↦
        (hψs h).1.not_ge (not_lt.1 fun h' ↦ ht.2 ⟨ht.1, h'⟩)
      simp [fderiv_of_notMem_tsupport ℝ (hnot _)]
    rw [hsd] at h
    simp only [smul_eq_mul, hωa] at h
    calc ∫ t in Ioo a c, ∫ x, w a (invFun (φ t) x) * D t x
        = ∫ t in Ioo a c, ∫ x, fderiv ℝ ψ (t, x) (1, u t x) * w a (invFun (φ t) x) :=
          setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ integral_congr_ae
            (ae_of_all _ fun x ↦ mul_comm _ _)
      _ = -∫ x, w a x * ψ (a, x) := by
          rw [h]; congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hsplit : ∀ t ∈ Ioo a c, ∫ x, (w t x - w a (invFun (φ t) x)) * D t x =
      (∫ x, w t x * D t x) - ∫ x, w a (invFun (φ t) x) * D t x := fun t ht ↦ by
    have ht' := Ioo_subset_Icc_self ht
    rw [← integral_sub (hDi t ht' (hω t ht')) (hDi t ht' (hint t ht').1)]; congr 1; ext x; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hsplit,
    integral_sub (hX.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hY.integrableOn_Icc.mono_set Ioo_subset_Icc_self), hT, eq_neg_of_add_eq_zero_left hweak,
    sub_neg_eq_add, neg_add_cancel]

end TauCeti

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
  have hA0 : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hA a ha)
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
  obtain ⟨htr, hint, hwc⟩ := comp_invFun_facts hφ he (hω a ha)
  have hbd (t : ℝ) (ht : t ∈ Icc a c) {g : E → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
      {f : E → ℝ} (hf : Integrable f) : Integrable fun x ↦ f x * g x := by
    obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hgc
    exact hf.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hB)
  have hρ0 := ae_eq_zero_of_weak_continuity_equation (A := 2 * A) (V := √(2 * A * M / π))
    (C := 7 * (A + M)) (ρ := fun t y ↦ w t y - w a (invFun (φ t) y))
    (v := fun t ↦ w t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) hac
    (fun t ht ↦ (hω t ht).sub (hint t ht).1) (fun t ht ↦ ?_) (fun g hg hgc ↦ ?_)
    (fun t ht x ↦ IsYudovichSolution.norm_velocity_le hM0 (hω t ht) (hA t ht) (hM t ht) x)
    (by positivity) (fun t ht x y ↦ ?_) hcont fun ψ hψ hψc hψs ↦
      integral_integral_sub_comp_invFun_mul_eq_zero hac hω hA hc hφ
        (LogLipschitzWith.continuousOn_uncurry hLL hcont)
        (hφ.continuousOn_of_logLipschitzWith hLL) he hψ hψc hψs (hweak ψ hψ hψc hψs)
  · intro t ht
    obtain ⟨e, he', hmp⟩ := he t ht
    have heq : w t =ᵐ[volume] fun y ↦ w a (invFun (φ t) y) :=
      (hρ0 t ht).mono fun y hy ↦ sub_eq_zero.1 hy
    have hmp' : MeasurePreserving (φ t) := by rw [← he']; exact hmp
    exact (hmp'.quasiMeasurePreserving.ae_eq_comp heq).trans
      (EventuallyEq.of_eq (funext fun x ↦ htr t ht x))
  · calc ∫ y, ‖w t y - w a (invFun (φ t) y)‖
        ≤ ∫ y, (‖w t y‖ + ‖w a (invFun (φ t) y)‖) :=
          integral_mono ((hω t ht).sub (hint t ht).1).norm ((hω t ht).norm.add (hint t ht).1.norm)
            fun y ↦ norm_sub_le _ _
      _ ≤ 2 * A := by
          rw [integral_add (hω t ht).norm (hint t ht).1.norm, (hint t ht).2]
          linarith [hA t ht, hA a ha]
  · refine ((hc g hg hgc).sub (hwc g hg hgc)).congr fun t ht ↦ ?_
    rw [Pi.sub_apply, ← integral_sub (hbd t ht hg hgc (hω t ht)) (hbd t ht hg hgc (hint t ht).1)]
    congr 1; ext x; ring
  · exact (o.norm_convolution_biotSavartKernel_sub_le (hω t ht) (hM t ht) x y).trans
      (mul_le_mul_of_nonneg_right (by gcongr; exact hA t ht)
        (mul_nonneg dist_nonneg (add_nonneg zero_le_one Real.posLog_nonneg)))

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
        obtain ⟨B, hB⟩ := hg.continuous.bounded_above_of_compact_support hgc
        have hint {f : E → ℝ} (hf : Integrable f) : Integrable fun x ↦ f x * g x :=
          hf.mul_bdd hg.continuous.aestronglyMeasurable (ae_of_all _ hB)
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
