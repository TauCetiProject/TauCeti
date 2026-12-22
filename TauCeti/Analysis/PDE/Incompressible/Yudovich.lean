/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
public import TauCeti.Dynamics.Flow.Interval
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Flow

/-!
# Yudovich solutions of the two-dimensional Euler equations

In an oriented Euclidean plane `E`, the Euler equations for a velocity `u` with scalar vorticity
`ω` reduce to the vorticity equation

`∂ₜω + ⟪u, ∇ω⟫ = 0`, `u = ω ⋆ K`,

where `K` is the Biot–Savart kernel (`Orientation.biotSavartKernel`). Yudovich's theory solves it
for an initial vorticity `ω₀ ∈ L¹ ∩ L^∞`, for which the velocity is bounded and log-Lipschitz but
need not be Lipschitz. A *Yudovich solution* on the time interval `[a, b)`
(`Orientation.IsYudovichSolution`) is a vorticity `ω ∈ L^∞(a, b; L¹ ∩ L^∞)` such that

`∫_a^b ∫ ω t x (∂ₜψ + ⟪u t, ∇ₓψ⟫)(t, x) dx dt + ∫ ω₀ x ψ (a, x) dx = 0`, `u t = ω t ⋆ K`,

for every smooth compactly supported `ψ : ℝ × E → ℝ` vanishing near time `b`. This is the vorticity
equation multiplied by `ψ` and integrated by parts, using that `u t` is divergence-free. As in
`TauCeti.IsContinuityEquation`, `∂ₜψ + ⟪u t, ∇ₓψ⟫` at `(t, x)` is written
`fderiv ℝ ψ (t, x) (1, u t x)`.

The construction of Yudovich's solutions is Lagrangian: the vorticity is constant along the
trajectories of the velocity, `ω t = ω₀ ∘ (φ t)⁻¹`, where `φ` is the flow of `u`, which exists and
preserves area by `Orientation.exists_isFlowOn_convolution_biotSavartKernel`. Since `u` depends on
`ω`, a vorticity of this form is a fixed point. This file proves that every such Lagrangian
vorticity, bounded in `L¹ ∩ L^∞` uniformly in time and with velocity continuous in time, is a
Yudovich solution (`Orientation.isYudovichSolution_of_isFlowOn`): the vorticity `ω t` with
`ω t (φ t x) = ω a x` solves the weak vorticity equation with initial value `ω a`. This is the
weak vorticity equation
`Orientation.integral_integral_fderiv_convolution_biotSavartKernel_mul_eq_neg_integral` for
transported vorticities. Their distribution and `Lᵖ` norms are conserved
(`Orientation.map_eq_of_isFlowOn_convolution_biotSavartKernel`,
`Orientation.eLpNorm_eq_of_isFlowOn_convolution_biotSavartKernel`). A Yudovich solution
on `[a, b)` restricts to a Yudovich solution on every `[a, b')` with `b' ≤ b`
(`Orientation.IsYudovichSolution.mono`), and only depends on the initial vorticity up to null sets
(`Orientation.IsYudovichSolution.congr`). Such solutions exist for every initial vorticity in
`L¹ ∩ L^∞` (`TauCeti.Analysis.PDE.Incompressible.Yudovich.Existence`).

## References

* V. I. Yudovich, *Non-stationary flow of an ideal incompressible liquid*, Zh. Vychisl. Mat. i
  Mat. Fiz. 3 (1963), 1032–1066.
* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 8, §8.2.
* G. Crippa, G. Stefani, *An elementary proof of existence and uniqueness for the Euler flow in
  localized Yudovich spaces*, Calc. Var. Partial Differential Equations 63 (2024).
-/

public section

open ContinuousLinearMap Function MeasureTheory Set
open scoped Convolution ENNReal NNReal

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

namespace Orientation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))
  {ω₀ : E → ℝ} {ω : ℝ → E → ℝ} {φ : ℝ → E → E} {A M a b t : ℝ}

/-- A **Yudovich solution** of the two-dimensional Euler equations on the time interval `[a, b)`
with initial vorticity `ω₀` is a vorticity `ω ∈ L^∞(a, b; L¹ ∩ L^∞)` that solves the vorticity
equation `∂ₜω + ⟪u, ∇ω⟫ = 0` with velocity `u t = ω t ⋆ K` in the weak sense: for every smooth
compactly supported `ψ : ℝ × E → ℝ` whose support lies in `(-∞, b) × E`,

`∫_a^b ∫ ω t x (∂ₜψ + ⟪u t, ∇ₓψ⟫)(t, x) dx dt + ∫ ω₀ x ψ (a, x) dx = 0`,

where `∂ₜψ + ⟪u t, ∇ₓψ⟫` at `(t, x)` is written `fderiv ℝ ψ (t, x) (1, u t x)`. -/
structure IsYudovichSolution (ω₀ : E → ℝ) (ω : ℝ → E → ℝ) (a b : ℝ) : Prop where
  /-- The vorticity is jointly measurable in time and space. -/
  aestronglyMeasurable :
    AEStronglyMeasurable (uncurry ω) ((volume.restrict (Ioo a b)).prod volume)
  /-- The vorticity is bounded in `L¹ ∩ L^∞` uniformly in time. -/
  exists_eLpNorm_le : ∃ C : ℝ≥0, ∀ᵐ t ∂volume.restrict (Ioo a b),
    eLpNorm (ω t) 1 volume ≤ C ∧ eLpNorm (ω t) ∞ volume ≤ C
  /-- The weak form of the vorticity equation with initial value `ω₀`. -/
  integral_integral_mul_fderiv_add_integral_mul_eq_zero ⦃ψ : ℝ × E → ℝ⦄
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Iio b ×ˢ univ) :
    (∫ t in Ioo a b, ∫ x, ω t x * fderiv ℝ ψ (t, x) (1, (ω t ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x)) +
      ∫ x, ω₀ x * ψ (a, x) = 0

variable {o}

omit [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] in
/-- A test function supported in `(-∞, b) × E` vanishes, with its derivative, at every time
`t ≥ b`. -/
private lemma fderiv_eq_zero_of_le {ψ : ℝ × E → ℝ} (hψs : tsupport ψ ⊆ Iio b ×ˢ univ)
    (ht : b ≤ t) (x : E) : fderiv ℝ ψ (t, x) = 0 :=
  fderiv_of_notMem_tsupport ℝ fun h ↦ (hψs h).1.not_ge ht

/-- A Yudovich solution on `[a, b)` is a Yudovich solution on `[a, b')` for every `b' ≤ b`. -/
theorem IsYudovichSolution.mono {b' : ℝ} (h : o.IsYudovichSolution ω₀ ω a b) (hb : b' ≤ b) :
    o.IsYudovichSolution ω₀ ω a b' where
  aestronglyMeasurable := h.aestronglyMeasurable.mono_measure
    (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hb) le_rfl) le_rfl)
  exists_eLpNorm_le := by
    obtain ⟨C, hC⟩ := h.exists_eLpNorm_le
    exact ⟨C, ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hb) le_rfl) hC⟩
  integral_integral_mul_fderiv_add_integral_mul_eq_zero ψ hψ hψc hψs := by
    rw [← h.integral_integral_mul_fderiv_add_integral_mul_eq_zero hψ hψc
      (hψs.trans (prod_mono (Iio_subset_Iio hb) subset_rfl)),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
        (Ioo_subset_Ioo_right hb) fun t ht ↦ ?_]
    simp [fderiv_eq_zero_of_le hψs (not_lt.1 fun h' ↦ ht.2 ⟨ht.1.1, h'⟩)]

/-- A Yudovich solution with initial vorticity `ω₀` is a Yudovich solution with every initial
vorticity that agrees with `ω₀` almost everywhere. -/
theorem IsYudovichSolution.congr {ω₀' : E → ℝ} (h : o.IsYudovichSolution ω₀ ω a b)
    (h₀ : ω₀ =ᵐ[volume] ω₀') : o.IsYudovichSolution ω₀' ω a b where
  aestronglyMeasurable := h.aestronglyMeasurable
  exists_eLpNorm_le := h.exists_eLpNorm_le
  integral_integral_mul_fderiv_add_integral_mul_eq_zero ψ hψ hψc hψs := by
    have h₁ : ∫ x, ω₀ x * ψ (a, x) = ∫ x, ω₀' x * ψ (a, x) :=
      integral_congr_ae (h₀.mono fun x hx ↦ by simp only [hx])
    rw [← h₁]
    exact h.integral_integral_mul_fderiv_add_integral_mul_eq_zero hψ hψc hψs

variable (o)

/-- **Lagrangian vorticities are Yudovich solutions.** For `s ∈ [a, b]` let `∫ |ω s| ≤ A` and
`|ω s| ≤ M` almost everywhere, let the velocity `u s = ω s ⋆ K` be continuous in `s` at every
point, and let `ω` be jointly measurable. If `φ` is a flow of `u` on `[a, b]` along which the
vorticity is constant, `ω t (φ t x) = ω a x` for every `t ∈ [a, b]`, then `ω` is a Yudovich
solution on `[a, b)` with initial vorticity `ω a`. -/
theorem isYudovichSolution_of_isFlowOn
    (hωm : AEStronglyMeasurable (uncurry ω) ((volume.restrict (Ioo a b)).prod volume))
    (hω : ∀ s ∈ Icc a b, Integrable (ω s)) (hA : ∀ s ∈ Icc a b, ∫ y, ‖ω s y‖ ≤ A)
    (hM : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω s y‖ ≤ M)
    (hcont : ∀ x, ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b))
    (hφ : IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b)
    (htr : ∀ s ∈ Icc a b, ∀ x, ω s (φ s x) = ω a x) :
    o.IsYudovichSolution (ω a) ω a b where
  aestronglyMeasurable := hωm
  exists_eLpNorm_le := by
    refine ⟨(max A M).toNNReal, ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_⟩
    have ht' := Ioo_subset_Icc_self ht
    rw [ENNReal.ofNNReal_toNNReal]
    refine ⟨?_, ?_⟩
    · rw [eLpNorm_one_eq_lintegral_eNorm (hω t ht').aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hω t ht')]
      exact ENNReal.ofReal_le_ofReal ((hA t ht').trans (le_max_left _ _))
    · rw [eLpNorm_exponent_top (hω t ht').aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound ((hM t ht').mono fun _ hy ↦ hy.trans (le_max_right _ _))
  integral_integral_mul_fderiv_add_integral_mul_eq_zero ψ hψ hψc hψs := by
    have h := o.integral_integral_fderiv_convolution_biotSavartKernel_mul_eq_neg_integral hω hA hM
      hcont hφ htr (hψ.of_le (by simp)) hψc hψs
    -- After time `b` the derivative of `ψ` vanishes, so only `(a, b)` contributes.
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
      fun t ht ↦ ?_] at h
    · simp only [mul_comm (ω _ _)] at h ⊢
      rw [h, neg_add_cancel]
    · simp [fderiv_eq_zero_of_le hψs (not_lt.1 fun h' ↦ ht.2 ⟨ht.1, h'⟩)]

end Orientation
