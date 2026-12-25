/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.Basic
public import TauCeti.Analysis.Complex.Circle.Rotation

/-!
# Loops in a family of tori over a punctured disc

Let `P : D → (Λ →ₗ[ℤ] E)` be a family of periods over the open disc `D` of radius `R` about `0` in
`ℂ`, with family of tori `Y = (D × E) / Λ`, and let `Y*` be its restriction to the punctured disc.
At a point `[t₀, v₀]` of `Y*`, a period `μ ∈ Λ` and an integer `k` determine the loop

`s ↦ [t(s), v₀ + s P(t(s)) μ]`, where `t(s) = t₀ exp (2πi k s)`,

which winds `k` times around the puncture. The loops with `k = 0` are the loops of the fibre over
`t₀`, and the loop with `μ = 0` and `k = 1` is the meridian through `[t₀, v₀]`.

## Main declarations

* `TauCeti.torusFamilyPuncturedLoop`: the loop in `Y*` attached to `μ` and `k`.
* `TauCeti.coe_torusFamilyPuncturedLoop_apply`: its values.
* `TauCeti.coe_torusFamilyPuncturedLoop_apply_of_eq`: its value at a parameter `s`, written with a
  given point of the disc equal to `t(s)`.
-/

public section

open Complex
open scoped Real

namespace TauCeti

variable {R : ℝ} {Λ : Type*} [AddCommGroup Λ] {E : Type*} [AddCommGroup E]
  (P : Metric.ball (0 : ℂ) R → Λ →ₗ[ℤ] E)

/-- A point of the family over the rotated parameter still lies over the punctured disc. -/
private theorem coe_torusFamilyProjection_ballRotationLoop_ne_zero
    {t₀ : Metric.ball (0 : ℂ) R} {v₀ : E}
    (hy₀ : letI := periodAddAction P
      ((torusFamilyProjection P (Quotient.mk _ (t₀, v₀)) : Metric.ball (0 : ℂ) R) : ℂ) ≠ 0)
    (k : ℤ) (s : unitInterval) (v : E) :
    letI := periodAddAction P
    ((torusFamilyProjection P (Quotient.mk _ (ballRotationLoop t₀ k s, v)) :
      Metric.ball (0 : ℂ) R) : ℂ) ≠ 0 := by
  rw [torusFamilyProjection_mk] at hy₀ ⊢
  exact ballRotationLoop_ne_zero hy₀ k s

variable [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- **The standard loops in the punctured family.** For `t₀ ≠ 0`, a continuous period `μ ∈ Λ` and
an integer `k`, the loop `s ↦ [t(s), v₀ + s P(t(s)) μ]` at `[t₀, v₀]`, where
`t(s) = t₀ exp (2πi k s)` (`TauCeti.ballRotationLoop`) winds `k` times around the puncture. The
loop with `μ = 0` and `k = 1` is the *meridian* through `[t₀, v₀]`, the loop with `μ = 0` and
`k = -1` is the meridian with the opposite orientation, and the loops with `k = 0` are the loops of
the fibre over `t₀`. -/
noncomputable def torusFamilyPuncturedLoop {t₀ : Metric.ball (0 : ℂ) R} {v₀ : E}
    (hy₀ : letI := periodAddAction P
      ((torusFamilyProjection P (Quotient.mk _ (t₀, v₀)) : Metric.ball (0 : ℂ) R) : ℂ) ≠ 0)
    (μ : Λ) (hμ : Continuous fun t ↦ P t μ) (k : ℤ) :
    letI := periodAddAction P
    Path (X := {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) R × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) R) : ℂ) ≠ 0})
      ⟨Quotient.mk _ (t₀, v₀), hy₀⟩ ⟨Quotient.mk _ (t₀, v₀), hy₀⟩ :=
  letI := periodAddAction P
  { toFun s := ⟨Quotient.mk _ (ballRotationLoop t₀ k s,
        v₀ + (s : ℝ) • P (ballRotationLoop t₀ k s) μ),
      coe_torusFamilyProjection_ballRotationLoop_ne_zero P hy₀ k s _⟩
    continuous_toFun := Continuous.subtype_mk (continuous_quotient_mk'.comp <|
      (ballRotationLoop t₀ k).continuous.prodMk <| continuous_const.add <|
        continuous_subtypeVal.smul <| hμ.comp (ballRotationLoop t₀ k).continuous) _
    source' := by simp
    target' := by
      refine Subtype.ext (Quotient.sound ((mem_orbit_periodAddAction_iff P).2 ?_))
      simp }

/-- The value of the standard loop at `s`. -/
@[simp]
theorem coe_torusFamilyPuncturedLoop_apply {t₀ : Metric.ball (0 : ℂ) R} {v₀ : E}
    (hy₀ : letI := periodAddAction P
      ((torusFamilyProjection P (Quotient.mk _ (t₀, v₀)) : Metric.ball (0 : ℂ) R) : ℂ) ≠ 0)
    (μ : Λ) (hμ : Continuous fun t ↦ P t μ) (k : ℤ) (s : unitInterval) :
    letI := periodAddAction P
    (torusFamilyPuncturedLoop P hy₀ μ hμ k s).val =
      Quotient.mk _ (ballRotationLoop t₀ k s, v₀ + (s : ℝ) • P (ballRotationLoop t₀ k s) μ) :=
  (rfl)

/-- The value of the standard loop at `s`, for any point `t` of the disc equal to
`t₀ exp (2πi k s)`. -/
theorem coe_torusFamilyPuncturedLoop_apply_of_eq {t₀ t : Metric.ball (0 : ℂ) R} {v₀ : E}
    (hy₀ : letI := periodAddAction P
      ((torusFamilyProjection P (Quotient.mk _ (t₀, v₀)) : Metric.ball (0 : ℂ) R) : ℂ) ≠ 0)
    (μ : Λ) (hμ : Continuous fun t ↦ P t μ) (k : ℤ) (s : unitInterval)
    (ht : (t : ℂ) = t₀ * exp ((2 * π * k * s : ℝ) * I)) :
    letI := periodAddAction P
    (torusFamilyPuncturedLoop P hy₀ μ hμ k s).val =
      Quotient.mk _ (t, v₀ + (s : ℝ) • P t μ) := by
  obtain rfl : t = ballRotationLoop t₀ k s :=
    Subtype.ext (ht.trans (coe_ballRotationLoop_apply t₀ k s).symm)
  exact coe_torusFamilyPuncturedLoop_apply P hy₀ μ hμ k s

end TauCeti
