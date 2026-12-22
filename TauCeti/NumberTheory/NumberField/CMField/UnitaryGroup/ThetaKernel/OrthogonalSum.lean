/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Growth.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Integral
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar

/-!
# Theta integrals of an orthogonal sum, paired with functions on the summands

Let `V₁`, `V₂` and `T` be hermitian spaces with an adelic frame over a CM field, with adelic unitary
groups `G(s₁)`, `G(s₂)` and `G(t)`, and `Θ = (ω, θ)` a theta kernel for `V₁ ⊕ V₂` and `T`. Let `f₁`
and `f₂` decay rapidly on `G(s₁)` and `G(s₂)`, and let `φ` be a target-bounded datum
(`TauCeti.FramedHermitianSpace.ThetaKernel.IsTargetBounded`). Then the function

  `f₁(g₁) f₂(g₂) θ (ω (diag(g₁, g₂), h) φ)`

on `G(s₁) × G(s₂) × G(t)` is bounded, so it is integrable for finite measures. By Fubini's theorem,
pairing the theta integral of `φ` over `G(t)`, restricted to the points `diag(g₁, g₂)`, with
`f₁ ⊗ f₂` is the same as integrating over `G(t)` the pairing of the kernel with `f₁ ⊗ f₂`. This is
the change of order in the seesaw of `G(s₁) × G(s₂)` in the unitary group of `V₁ ⊕ V₂`.

## Main results

* `TauCeti.FramedHermitianSpace.ThetaKernel.IsTargetBounded.integrable_mul_mul_sumHom`:
  integrability of the function above.
* `TauCeti.FramedHermitianSpace.ThetaKernel.IsTargetBounded.integral_mul_mul_thetaIntegral_sumHom`:
  the change of order of integration.

## Attribution

Adapted from `New.Exchange.exists_integrable_kernel_bound` in
`src/New/Determinant/Exchange/OneSquare.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the kernels are bounded by moments of a
Fock vector and carry a character of the determinant, which here is part of `f₂`, and the measures
are quotient measures.
-/

public section

open MeasureTheory NumberField

namespace TauCeti.FramedHermitianSpace.ThetaKernel

variable {E ι₁ ι₂ κ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
  {s₁ : ι₁ → ℤˣ} {s₂ : ι₂ → ℤˣ} {t : κ → ℤˣ} {V₁ : FramedHermitianSpace E s₁}
  {V₂ : FramedHermitianSpace E s₂} {T : FramedHermitianSpace E t} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] {Θ : ThetaKernel (V₁.sum V₂) T X} {φ : X}
  {f₁ : adelicUnitaryGroup E s₁ → ℂ} {f₂ : adelicUnitaryGroup E s₂ → ℂ}

/-- For functions `f₁`, `f₂` of rapid decay on the groups of `V₁`, `V₂` and a target-bounded datum
`φ`, the product of `f₁(g₁) f₂(g₂)` and the theta kernel at `(diag(g₁, g₂), h)` is bounded. -/
theorem IsTargetBounded.exists_norm_mul_mul_sumHom_le (hφ : Θ.IsTargetBounded φ)
    (hf₁ : V₁.HasRapidDecay f₁) (hf₂ : V₂.HasRapidDecay f₂) :
    ∃ C : ℝ, ∀ g₁ g₂ h, ‖f₁ g₁ * f₂ g₂ *
      Θ.θ (Θ.ω (adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂), h) φ)‖ ≤ C := by
  obtain ⟨m, hm, hb⟩ := Θ.isTargetBounded_iff φ |>.1 hφ
  obtain ⟨C, hC₀, B, hC⟩ := hm.exists_nonneg
  obtain ⟨D, hD⟩ := hf₁.exists_norm_mul_norm_mul_height_sum_pow_le hf₂ B
  refine ⟨C * D, fun g₁ g₂ h ↦ ?_⟩
  set g := adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂)
  calc ‖f₁ g₁ * f₂ g₂ * Θ.θ (Θ.ω (g, h) φ)‖
      ≤ ‖f₁ g₁‖ * ‖f₂ g₂‖ * (C * (V₁.sum V₂).height g ^ B) := by
        rw [norm_mul, norm_mul]
        gcongr
        exact (hb g h).trans ((Real.le_norm_self _).trans (hC g))
    _ = C * (‖f₁ g₁‖ * ‖f₂ g₂‖ * (V₁.sum V₂).height g ^ B) := by ring
    _ ≤ C * D := mul_le_mul_of_nonneg_left (hD g₁ g₂) hC₀

variable [MeasurableSpace (adelicUnitaryGroup E s₁)]
  [OpensMeasurableSpace (adelicUnitaryGroup E s₁)]
  [MeasurableSpace (adelicUnitaryGroup E s₂)] [OpensMeasurableSpace (adelicUnitaryGroup E s₂)]
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  {μ₁ : Measure (adelicUnitaryGroup E s₁)} [IsFiniteMeasure μ₁]
  {μ₂ : Measure (adelicUnitaryGroup E s₂)} [IsFiniteMeasure μ₂]
  {ν : Measure (adelicUnitaryGroup E t)} [IsFiniteMeasure ν]

/-- For functions `f₁`, `f₂` of rapid decay on the groups of `V₁`, `V₂` and a target-bounded datum
`φ`, the product of `f₁(g₁) f₂(g₂)` and the theta kernel at `(diag(g₁, g₂), h)` is integrable for
finite measures on the three groups. -/
theorem IsTargetBounded.integrable_mul_mul_sumHom (hφ : Θ.IsTargetBounded φ)
    (hf₁ : V₁.HasRapidDecay f₁) (hf₁m : AEStronglyMeasurable f₁ μ₁) (hf₂ : V₂.HasRapidDecay f₂)
    (hf₂m : AEStronglyMeasurable f₂ μ₂) :
    Integrable (fun q : (adelicUnitaryGroup E s₁ × adelicUnitaryGroup E s₂) ×
        adelicUnitaryGroup E t ↦ f₁ q.1.1 * f₂ q.1.2 *
      Θ.θ (Θ.ω (adelicUnitaryGroup.sumHom E s₁ s₂ q.1, q.2) φ)) ((μ₁.prod μ₂).prod ν) := by
  obtain ⟨C, hC⟩ := hφ.exists_norm_mul_mul_sumHom_le hf₁ hf₂
  have h_kernel : Continuous fun q : (adelicUnitaryGroup E s₁ × adelicUnitaryGroup E s₂) ×
      adelicUnitaryGroup E t ↦ Θ.θ (Θ.ω (adelicUnitaryGroup.sumHom E s₁ s₂ q.1, q.2) φ) :=
    (by fun_prop : Continuous fun p ↦ Θ.θ (Θ.ω p φ)).comp
      ((adelicUnitaryGroup.continuous_sumHom.comp continuous_fst).prodMk continuous_snd)
  exact .of_bound ((hf₁m.comp_fst.mul hf₂m.comp_snd).comp_fst.mul h_kernel.aestronglyMeasurable) C
    (.of_forall fun q ↦ hC q.1.1 q.1.2 q.2)

/-- **Pairing a theta integral of an orthogonal sum with functions on the summands.** For `f₁`, `f₂`
of rapid decay on the groups of `V₁`, `V₂` and a target-bounded datum `φ`, the integral of
`f₁(g₁) f₂(g₂) I(φ)(diag(g₁, g₂))`, where `I(φ)` is the theta integral over `G(t)`, is the integral
over `h ∈ G(t)` of the integral of `f₁(g₁) f₂(g₂)` against the kernel at `(diag(g₁, g₂), h)`. -/
theorem IsTargetBounded.integral_mul_mul_thetaIntegral_sumHom (hφ : Θ.IsTargetBounded φ)
    (hf₁ : V₁.HasRapidDecay f₁) (hf₁m : AEStronglyMeasurable f₁ μ₁) (hf₂ : V₂.HasRapidDecay f₂)
    (hf₂m : AEStronglyMeasurable f₂ μ₂) :
    ∫ g, f₁ g.1 * f₂ g.2 * Θ.thetaIntegral ν φ (adelicUnitaryGroup.sumHom E s₁ s₂ g) ∂μ₁.prod μ₂ =
      ∫ h, ∫ g, f₁ g.1 * f₂ g.2 * Θ.θ (Θ.ω (adelicUnitaryGroup.sumHom E s₁ s₂ g, h) φ)
        ∂μ₁.prod μ₂ ∂ν := by
  simp only [thetaIntegral_def, ← integral_const_mul]
  exact integral_integral_swap (hφ.integrable_mul_mul_sumHom hf₁ hf₁m hf₂ hf₂m)

end TauCeti.FramedHermitianSpace.ThetaKernel
