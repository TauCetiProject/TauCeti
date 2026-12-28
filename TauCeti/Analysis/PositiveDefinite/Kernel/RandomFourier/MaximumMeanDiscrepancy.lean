/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.RandomFourier.Basic
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Random Fourier features and the maximum mean discrepancy

Let `k(x, y) = ∫ cos ⟪ω, x - y⟫ dΛ(ω)` for a finite measure `Λ` on a real inner product space, and
let `rffKernel s` be the random Fourier feature kernel of finitely many pairs of a frequency and a
phase. If the two kernels differ by at most `ε` on `M × M`, then so do their double integrals at
probability measures carried by `M`, and the double integral forms
`∫∫ k dμ dμ - 2 ∫∫ k dν dμ + ∫∫ k dν dν` of the squared maximum mean discrepancy differ by at most
`4 ε`. The bound on the error on `M × M` is in
`TauCeti.Analysis.PositiveDefinite.Kernel.RandomFourier.Uniform`.

The two kernels are continuous, but their measurability on `E × E` is not needed: their integrals
over one variable are continuous in the other. For kernels which are measurable on the product see
`MeasureTheory.AEStronglyMeasurable.abs_integral_integral_sub_two_mul_add_sub_le`.

## Main results

* `TauCeti.abs_integral_integral_rffKernel_sub_le`: the bound `4 ε`.
-/

public section

open Function MeasureTheory Real
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {Λ : Measure E}

omit [InnerProductSpace ℝ E] in
/-- The iterated integrals of two continuous bounded kernels which differ by at most `ε` on `M × M`
differ by at most `ε`, for probability measures carried by `M`. -/
private theorem abs_integral_integral_sub_le_of_continuous {k l : E → E → ℝ} {C C' ε : ℝ}
    (hk : Continuous (uncurry k)) (hkC : ∀ x y, |k x y| ≤ C) (hl : Continuous (uncurry l))
    (hlC : ∀ x y, |l x y| ≤ C') {M : Set E} (h : ∀ x ∈ M, ∀ y ∈ M, |k x y - l x y| ≤ ε)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, x ∈ M)
    (hν : ∀ᵐ x ∂ν, x ∈ M) :
    |∫ x, ∫ y, k x y ∂ν ∂μ - ∫ x, ∫ y, l x y ∂ν ∂μ| ≤ ε := by
  have hs {f : E → E → ℝ} (hf : Continuous (uncurry f)) (x : E) :
      AEStronglyMeasurable (f x) ν := (hf.uncurry_left x).aestronglyMeasurable
  -- The integral over the second variable is continuous in the first.
  have hi {f : E → E → ℝ} {B : ℝ} (hf : Continuous (uncurry f)) (hB : ∀ x y, |f x y| ≤ B) :
      AEStronglyMeasurable (fun x ↦ ∫ y, f x y ∂ν) μ :=
    (continuous_of_dominated (hs hf) (fun x ↦ .of_forall (hB x)) (integrable_const B)
      (.of_forall fun y ↦ hf.uncurry_right y)).aestronglyMeasurable
  have := norm_integral_integral_sub_le (.of_forall (hs hk)) (.of_forall (hs hl)) (hi hk hkC)
    (hi hl hlC) (hμ.mono fun x hx ↦ hν.mono fun y hy ↦ h x hx y hy)
  simpa only [probReal_univ, mul_one, norm_eq_abs] using this

/-- **Random Fourier features and the squared MMD.** If the random kernel is within `ε` of the
kernel on `M × M`, then its double integral form `∫∫ k dμ dμ - 2 ∫∫ k dν dμ + ∫∫ k dν dν` is within
`4 ε` of that of the kernel, for all probability measures `μ` and `ν` which are carried by `M`. -/
theorem abs_integral_integral_rffKernel_sub_le [IsFiniteMeasure Λ] {M : Set E} {s : ι → E × ℝ}
    {ε : ℝ} (h : ∀ x ∈ M, ∀ y ∈ M, |rffKernel s x y - ∫ ω, cos ⟪ω, x - y⟫ ∂Λ| ≤ ε)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : ∀ᵐ x ∂μ, x ∈ M)
    (hν : ∀ᵐ x ∂ν, x ∈ M) :
    |(∫ x, ∫ y, rffKernel s x y ∂μ ∂μ - 2 * ∫ x, ∫ y, rffKernel s x y ∂ν ∂μ +
        ∫ x, ∫ y, rffKernel s x y ∂ν ∂ν) -
      (∫ x, ∫ y, (∫ ω, cos ⟪ω, x - y⟫ ∂Λ) ∂μ ∂μ - 2 * ∫ x, ∫ y, (∫ ω, cos ⟪ω, x - y⟫ ∂Λ) ∂ν ∂μ +
        ∫ x, ∫ y, (∫ ω, cos ⟪ω, x - y⟫ ∂Λ) ∂ν ∂ν)| ≤ 4 * ε := by
  have hb (x y : E) : |∫ ω, cos ⟪ω, x - y⟫ ∂Λ| ≤ Λ.real Set.univ :=
    (norm_eq_abs _).ge.trans ((norm_integral_le_of_norm_le_const
      (.of_forall fun ω ↦ abs_cos_le_one _)).trans_eq (one_mul _))
  have key {μ' ν' : Measure E} [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
      (hμ' : ∀ᵐ x ∂μ', x ∈ M) (hν' : ∀ᵐ x ∂ν', x ∈ M) :
      |∫ x, ∫ y, rffKernel s x y ∂ν' ∂μ' - ∫ x, ∫ y, (∫ ω, cos ⟪ω, x - y⟫ ∂Λ) ∂ν' ∂μ'| ≤ ε :=
    abs_integral_integral_sub_le_of_continuous (continuous_rffKernel s) (abs_rffKernel_le_two s)
      continuous_integral_cos_inner_sub hb h hμ' hν'
  have h₁ := key hμ hμ
  have h₂ := key hμ hν
  have h₃ := key hν hν
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

end TauCeti
