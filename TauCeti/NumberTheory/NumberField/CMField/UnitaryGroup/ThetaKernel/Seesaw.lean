/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Arrow
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.OrthogonalSum

/-!
# The seesaw identity for a theta kernel that factors on an orthogonal sum

Let `V₁`, `V₂` and `T` be hermitian spaces with an adelic frame over a CM field, `Θ` a theta kernel
for `V₁ ⊕ V₂` and `T`, and `Θ₁`, `Θ₂` theta kernels for `V₁`, `V₂` and `T`. Suppose that for data
`φ`, `φ₁`, `φ₂` and a function `χ` on the group of `V₂` the kernels factor with a constant `c`

  `χ(g₂) θ(ω(diag(g₁, g₂), h) φ) = c · θ₁(ω₁(g₁, h) φ₁) θ₂(ω₂(g₂, h) φ₂)`.

Let `φ` be target-bounded, and let `f₁` and `f₂ χ` decay rapidly on the groups of `V₁` and `V₂`. For
finite measures on the three groups, for which `f₁` and `f₂ χ` are almost everywhere strongly
measurable, the theta integral of `φ` over the group of `T`, restricted to `diag(g₁, g₂)` and paired
with `f₁(g₁) f₂(g₂) χ(g₂)`, is `c` times the integral over the group of `T` of the product of the
lifts of `f₁` and `f₂`. For forms, it is also `c` times the pairing on `V₂` of `f₂` with the lift
of `f₁` to `T` followed by the lift back from `T` to `V₂`.

## Main results

In the namespace `TauCeti.FramedHermitianSpace.ThetaKernel.IsTargetBounded`.

* `integral_mul_mul_thetaIntegral_sumHom_eq_mul_integral_lift_mul_lift`:
  the pairing as the integral of a product of two lifts.
* `integral_mul_mul_thetaIntegral_sumHom_eq_mul_integral_mul_formLift_comp_formLift`:
  the pairing as the pairing on `V₂` with a composite of two lifts of forms.

## Attribution

Adapted from `New.Exchange.integral_upIntegrand` and
`New.Exchange.integral_transposedLift_mul_transposedLift` in
`src/New/Determinant/Exchange/OneSquare.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the kernels are those of data modulo an
ideal; here they are any kernels that factor.

## References

* S. Kudla, *Seesaw dual reductive pairs*, in Automorphic Forms of Several Variables, Progr. Math.
  46 (1984), 244–268: the origin of the seesaw identity.
-/

public section

open MeasureTheory NumberField

namespace TauCeti.FramedHermitianSpace.ThetaKernel

variable {E ι₁ ι₂ κ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
  {s₁ : ι₁ → ℤˣ} {s₂ : ι₂ → ℤˣ} {t : κ → ℤˣ} {V₁ : FramedHermitianSpace E s₁}
  {V₂ : FramedHermitianSpace E s₂} {T : FramedHermitianSpace E t} {X X₁ X₂ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] {Θ : ThetaKernel (V₁.sum V₂) T X}
  {Θ₁ : ThetaKernel V₁ T X₁} {Θ₂ : ThetaKernel V₂ T X₂} {φ : X} {φ₁ : X₁} {φ₂ : X₂}
  {χ : adelicUnitaryGroup E s₂ → ℂ}
  [MeasurableSpace (adelicUnitaryGroup E s₁)] [OpensMeasurableSpace (adelicUnitaryGroup E s₁)]
  [MeasurableSpace (adelicUnitaryGroup E s₂)] [OpensMeasurableSpace (adelicUnitaryGroup E s₂)]
  [MeasurableSpace (adelicUnitaryGroup E t)] [OpensMeasurableSpace (adelicUnitaryGroup E t)]
  {μ₁ : Measure (adelicUnitaryGroup E s₁)} [IsFiniteMeasure μ₁]
  {μ₂ : Measure (adelicUnitaryGroup E s₂)} [IsFiniteMeasure μ₂]
  {ν : Measure (adelicUnitaryGroup E t)} [IsFiniteMeasure ν]

namespace IsTargetBounded

/-- **The seesaw identity for functions.** Take finite measures on the three groups. Let `φ` be
target-bounded, and let the kernel at `φ`, times `χ(g₂)`, be `c` times the product of the two
kernels at `φ₁` and `φ₂`. If `f₁` and `f₂ χ` decay rapidly and are almost everywhere strongly
measurable, the theta integral of `φ` at `diag(g₁, g₂)`, paired with `f₁(g₁) f₂(g₂) χ(g₂)`, is
`c` times the integral over the group of `T` of the product of the lifts of `f₁` and `f₂`. -/
theorem integral_mul_mul_thetaIntegral_sumHom_eq_mul_integral_lift_mul_lift
    (hφ : Θ.IsTargetBounded φ) (c : ℂ)
    (hχ : ∀ g₁ g₂ h, χ g₂ * Θ.θ (Θ.ω (adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂), h) φ) =
      c * (Θ₁.θ (Θ₁.ω (g₁, h) φ₁) * Θ₂.θ (Θ₂.ω (g₂, h) φ₂)))
    {f₁ : adelicUnitaryGroup E s₁ → ℂ} {f₂ : adelicUnitaryGroup E s₂ → ℂ}
    (hf₁ : V₁.HasRapidDecay f₁) (hf₁m : AEStronglyMeasurable f₁ μ₁)
    (hf₂ : V₂.HasRapidDecay (f₂ * χ)) (hf₂m : AEStronglyMeasurable (f₂ * χ) μ₂) :
    ∫ g, f₁ g.1 * (f₂ g.2 * χ g.2) * Θ.thetaIntegral ν φ (adelicUnitaryGroup.sumHom E s₁ s₂ g)
        ∂μ₁.prod μ₂ =
      c * ∫ h, Θ₁.lift μ₁ φ₁ f₁ h * Θ₂.lift μ₂ φ₂ f₂ h ∂ν := by
  have h_swap := hφ.integral_mul_mul_thetaIntegral_sumHom ν hf₁ hf₁m hf₂ hf₂m
  simp only [Pi.mul_apply] at h_swap
  rw [h_swap, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  simp only [lift_def]
  rw [← integral_prod_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  linear_combination f₁ g.1 * f₂ g.2 * hχ g.1 g.2 h

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s₁)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s₁)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s₂)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s₂)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  {m₁ : Measure (infiniteAdelicUnitaryGroup E s₁)} {m₂ : Measure (infiniteAdelicUnitaryGroup E s₂)}
  {m : Measure (infiniteAdelicUnitaryGroup E t)} {e₁ : infiniteAdelicUnitaryGroup E s₁ → ℂ}
  {e₂ ε₂ : infiniteAdelicUnitaryGroup E s₂ → ℂ} {ε : infiniteAdelicUnitaryGroup E t → ℂ}

/-- **The seesaw identity for forms.** Take finite measures on the three groups. Let `φ` be
target-bounded, and let the kernel at `φ`, times `χ(g₂)`, be `c` times the product of the two
kernels at `φ₁` and `φ₂`. Let `φ₁` be an arrow from `e₁` to `ε` and, for the kernel with the
groups exchanged, `φ₂` an arrow from `ε` to `ε₂`. Let `y₁`, `y₂` be forms of types `e₁`, `e₂`
such that `y₂` and `y₂ χ` decay rapidly, and `χ` almost everywhere strongly measurable. The
theta integral of `φ` at `diag(g₁, g₂)`, paired with `y₁(g₁) y₂(g₂) χ(g₂)`, is `c` times the
pairing on `V₂` of `y₂` with the lift of `y₁` to `T` followed by the lift back to `V₂`. The
rapid decay of `y₁` is part of `φ₁` being an arrow. -/
theorem integral_mul_mul_thetaIntegral_sumHom_eq_mul_integral_mul_formLift_comp_formLift
    (hφ : Θ.IsTargetBounded φ) (c : ℂ)
    (hχ : ∀ g₁ g₂ h, χ g₂ * Θ.θ (Θ.ω (adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂), h) φ) =
      c * (Θ₁.θ (Θ₁.ω (g₁, h) φ₁) * Θ₂.θ (Θ₂.ω (g₂, h) φ₂)))
    (h₁ : Θ₁.IsArrow μ₁ m₁ m e₁ ε φ₁) (h₂ : Θ₂.swap.IsArrow ν m m₂ ε ε₂ φ₂)
    (y₁ : (V₁.formsOfType m₁ e₁).toSubmodule) (y₂ : (V₂.formsOfType m₂ e₂).toSubmodule)
    (hy₂ : V₂.HasRapidDecay (y₂.val : adelicUnitaryGroup E s₂ → ℂ))
    (hy₂χ : V₂.HasRapidDecay (y₂.val * χ : adelicUnitaryGroup E s₂ → ℂ))
    (hχm : AEStronglyMeasurable χ μ₂) :
    ∫ g, y₁.val g.1 * (y₂.val g.2 * χ g.2) *
        Θ.thetaIntegral ν φ (adelicUnitaryGroup.sumHom E s₁ s₂ g) ∂μ₁.prod μ₂ =
      c * ∫ g, y₂.val g * ((h₂.formLift ∘ₗ h₁.formLift) y₁).val g ∂μ₂ := by
  rw [hφ.integral_mul_mul_thetaIntegral_sumHom_eq_mul_integral_lift_mul_lift c hχ
    (isArrow_iff.1 h₁ y₁).left y₁.val.continuous.aestronglyMeasurable hy₂χ
    (y₂.val.continuous.aestronglyMeasurable.mul hχm), LinearMap.comp_apply, h₂.coe_formLift,
    ← h₁.coe_formLift]
  congr 1
  exact Θ₂.integral_mul_lift_eq_integral_mul_swap_lift μ₂ ν hy₂
    y₂.val.continuous.aestronglyMeasurable (isArrow_iff.1 h₂ (h₁.formLift y₁)).left
    (h₁.formLift y₁).val.continuous.aestronglyMeasurable φ₂

end IsTargetBounded

end TauCeti.FramedHermitianSpace.ThetaKernel
