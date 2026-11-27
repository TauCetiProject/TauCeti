/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.Ergodic.Eigenfunction
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Checks: eigenfunctions of linear flows on `ℂ / Λ`

For an additive subgroup `Λ` of `ℂ` (a lattice, say) and `θ ∈ ℂ`, the linear flow
`z ↦ z + tθ` is an action of `ℝ` on `ℂ / Λ` (`TorusFlow Λ θ`). For `μ` in the dual of `Λ`, that is
`⟨μ, λ⟩ ∈ ℤ` for every `λ ∈ Λ` with the real inner product of `ℂ`, the function
`f(z) = exp(2πi⟨μ, z⟩)` is well defined on `ℂ / Λ` (`TorusFlow.mode`), has modulus `1`, and
satisfies the eigenfunction equation `f(t +ᵥ x) = exp(2πiat) f(x)` everywhere with eigenvalue
`a = ⟨μ, θ⟩` (`TorusFlow.mode_vadd`). When `⟨μ, θ⟩ ≠ 0` it is therefore not almost everywhere
constant for any nonzero measure invariant under the flow (`TorusFlow.not_exists_ae_eq_const_mode`),
so by the eigenfunction criterion the flow is not weakly mixing for such a measure.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped Real InnerProductSpace

namespace TauCeti.Examples.LinearTorusFlow

/-- The torus `ℂ / Λ`, carrying the linear flow `z ↦ z + tθ`. -/
@[expose] def TorusFlow (Λ : AddSubgroup ℂ) (_θ : ℂ) : Type := ℂ ⧸ Λ

namespace TorusFlow

variable {Λ : AddSubgroup ℂ} {θ : ℂ}

instance instAddCommGroup : AddCommGroup (TorusFlow Λ θ) :=
  inferInstanceAs (AddCommGroup (ℂ ⧸ Λ))

instance instMeasurableSpace : MeasurableSpace (TorusFlow Λ θ) :=
  inferInstanceAs (MeasurableSpace (ℂ ⧸ Λ))

/-- The class in `ℂ / Λ` of a complex number. -/
@[expose] def mk (z : ℂ) : TorusFlow Λ θ := (z : ℂ ⧸ Λ)

theorem mk_surjective : Function.Surjective (mk : ℂ → TorusFlow Λ θ) :=
  QuotientAddGroup.mk_surjective

/-- The flow `t ↦ tθ` as an additive map `ℝ → ℂ / Λ`. -/
def flowHom (Λ : AddSubgroup ℂ) (θ : ℂ) : ℝ →+ ℂ ⧸ Λ :=
  (QuotientAddGroup.mk' Λ).comp ((AddMonoidHom.mulRight θ).comp Complex.ofRealHom.toAddMonoidHom)

/-- The linear flow `z ↦ z + tθ` on `ℂ / Λ`. -/
instance instAddAction : AddAction ℝ (TorusFlow Λ θ) :=
  show AddAction ℝ (ℂ ⧸ Λ) from AddAction.compHom (ℂ ⧸ Λ) (flowHom Λ θ)

theorem vadd_mk (t : ℝ) (z : ℂ) : t +ᵥ (mk z : TorusFlow Λ θ) = mk (z + t * θ) := by
  change flowHom Λ θ t + ((z : ℂ) : ℂ ⧸ Λ) = ((z + t * θ : ℂ) : ℂ ⧸ Λ)
  simp [flowHom, add_comm]

/-- Each time-`t` map of the flow is measurable. -/
instance instMeasurableConstVAdd : MeasurableConstVAdd ℝ (TorusFlow Λ θ) where
  measurable_const_vadd t := by
    refine measurable_from_quotient.2 ?_
    change Measurable fun z : ℂ => t +ᵥ (mk z : TorusFlow Λ θ)
    simp_rw [vadd_mk]
    exact measurable_quotient_mk''.comp (measurable_add_const _)

/-- `exp(2πi⟨μ, z⟩)` only depends on `z` modulo `Λ` when `⟨μ, λ⟩ ∈ ℤ` for every `λ ∈ Λ`. -/
theorem exp_inner_eq_of_sub_mem {μ : ℂ} (hμ : ∀ l ∈ Λ, ∃ n : ℤ, ⟪μ, l⟫_ℝ = n) {z w : ℂ}
    (h : -z + w ∈ Λ) :
    exp (2 * π * ⟪μ, z⟫_ℝ * I) = exp (2 * π * ⟪μ, w⟫_ℝ * I) := by
  obtain ⟨n, hn⟩ := hμ _ h
  have hw : ⟪μ, w⟫_ℝ = ⟪μ, z⟫_ℝ + n := by
    rw [← hn, ← inner_add_right, add_neg_cancel_left]
  rw [hw, ofReal_add, mul_add, add_mul, exp_add, ofReal_intCast,
    show 2 * π * (n : ℂ) * I = n * (2 * π * I) by ring, exp_int_mul_two_pi_mul_I, mul_one]

/-- The mode `f(z) = exp(2πi⟨μ, z⟩)` on `ℂ / Λ`, for `μ` in the dual of `Λ`. -/
def mode {μ : ℂ} (hμ : ∀ l ∈ Λ, ∃ n : ℤ, ⟪μ, l⟫_ℝ = n) : TorusFlow Λ θ → ℂ :=
  Quotient.lift (fun z : ℂ => exp (2 * π * ⟪μ, z⟫_ℝ * I)) fun _ _ h =>
    exp_inner_eq_of_sub_mem hμ (QuotientAddGroup.leftRel_apply.1 h)

variable {μ : ℂ} (hμ : ∀ l ∈ Λ, ∃ n : ℤ, ⟪μ, l⟫_ℝ = n)

theorem mode_mk (z : ℂ) : mode (θ := θ) hμ (mk z) = exp (2 * π * ⟪μ, z⟫_ℝ * I) :=
  by unfold mode mk; rfl

/-- The mode has modulus `1`. -/
theorem norm_mode (x : TorusFlow Λ θ) : ‖mode hμ x‖ = 1 := by
  obtain ⟨z, rfl⟩ := mk_surjective x
  rw [mode_mk, show 2 * π * (⟪μ, z⟫_ℝ : ℂ) * I = ((2 * π * ⟪μ, z⟫_ℝ : ℝ) : ℂ) * I by
    push_cast; ring, norm_exp_ofReal_mul_I]

theorem measurable_mode : Measurable (mode (θ := θ) hμ) :=
  measurable_from_quotient.2 <| by
    change Measurable fun z : ℂ => exp (2 * π * ⟪μ, z⟫_ℝ * I)
    fun_prop

/-- **The mode is an eigenfunction** of the linear flow, with eigenvalue `⟨μ, θ⟩`:
`f(t +ᵥ x) = exp(2πi⟨μ, θ⟩t) f(x)` for every `x`. -/
theorem mode_vadd (t : ℝ) (x : TorusFlow Λ θ) :
    mode hμ (t +ᵥ x) = exp (2 * π * ⟪μ, θ⟫_ℝ * t * I) * mode hμ x := by
  obtain ⟨z, rfl⟩ := mk_surjective x
  rw [vadd_mk, mode_mk, mode_mk, ← exp_add, inner_add_right,
    show (t : ℂ) * θ = ((t : ℝ) • θ : ℂ) by simp, real_inner_smul_right]
  congr 1
  push_cast
  ring

/-- **A mode with nonzero eigenvalue is not almost everywhere constant** for any nonzero measure
invariant under the flow. -/
theorem not_exists_ae_eq_const_mode (hθ : ⟪μ, θ⟫_ℝ ≠ 0) {ν : Measure (TorusFlow Λ θ)}
    [VAddInvariantMeasure ℝ (TorusFlow Λ θ) ν] (hν : ν ≠ 0) :
    ¬ ∃ c : ℂ, mode hμ =ᵐ[ν] Function.const _ c := by
  refine Eigenfunction.not_exists_ae_eq_const_of_eigenfunction hθ
    (fun t => Filter.Eventually.of_forall fun x => mode_vadd hμ t x) fun h0 => hν ?_
  rw [← Measure.measure_univ_eq_zero]
  refine measure_mono_null (fun x _ => ?_) (ae_iff.1 h0)
  have := norm_mode hμ x
  intro hx
  simp [hx] at this

end TorusFlow

end TauCeti.Examples.LinearTorusFlow
