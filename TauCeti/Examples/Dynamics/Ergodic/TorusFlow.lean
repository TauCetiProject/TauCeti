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

For an additive subgroup `Λ` of `ℂ` (a lattice, say) and `θ ∈ ℂ`, the linear flow `z ↦ z + tθ` is an
action of `ℝ` on `ℂ / Λ` (`TorusFlow Λ θ`). For `μ` in the dual of `Λ`, that is `⟨μ, λ⟩ ∈ ℤ` for
every `λ ∈ Λ` with the real inner product of `ℂ`, the function `f(z) = exp(2πi⟨μ, z⟩)` is a
well-defined additive character of `ℂ / Λ` (`TorusFlow.mode`), has modulus `1`, and satisfies the
eigenfunction equation `f(t +ᵥ x) = exp(2πiat) f(x)` everywhere with eigenvalue `a = ⟨μ, θ⟩`
(`TorusFlow.mode_vadd`). When `⟨μ, θ⟩ ≠ 0` it is therefore not almost everywhere constant for any
nonzero measure invariant under the flow (`TorusFlow.not_exists_ae_eq_const_mode`), so by the
eigenfunction criterion (`MeasureTheory.Measure.isWeaklyMixing_iff_forall_eigenfunction`, which also
needs the action to be jointly measurable, as it is for closed `Λ` by
`TorusFlow.instMeasurableVAdd₂`) the flow is then not weakly mixing for any invariant probability
measure.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped Real InnerProductSpace

namespace TauCeti.Examples.LinearTorusFlow

/-- The quotient `ℂ / Λ` (a torus when `Λ` is a lattice), carrying the linear flow `z ↦ z + tθ`. -/
def TorusFlow (Λ : AddSubgroup ℂ) (_θ : ℂ) : Type := ℂ ⧸ Λ

namespace TorusFlow

variable {Λ : AddSubgroup ℂ} {θ : ℂ}

instance instAddCommGroup : AddCommGroup (TorusFlow Λ θ) :=
  inferInstanceAs (AddCommGroup (ℂ ⧸ Λ))

instance instMeasurableSpace : MeasurableSpace (TorusFlow Λ θ) :=
  inferInstanceAs (MeasurableSpace (ℂ ⧸ Λ))

/-- The class in `ℂ / Λ` of a complex number. -/
def mk (z : ℂ) : TorusFlow Λ θ := (z : ℂ ⧸ Λ)

theorem mk_surjective : Function.Surjective (mk : ℂ → TorusFlow Λ θ) :=
  QuotientAddGroup.mk_surjective

theorem mk_eq_mk_iff {z w : ℂ} : (mk z : TorusFlow Λ θ) = mk w ↔ -z + w ∈ Λ :=
  QuotientAddGroup.eq

@[simp] theorem mk_zero : (mk 0 : TorusFlow Λ θ) = 0 := by rfl

@[simp] theorem mk_add (z w : ℂ) : (mk (z + w) : TorusFlow Λ θ) = mk z + mk w := by rfl

@[simp] theorem mk_neg (z : ℂ) : (mk (-z) : TorusFlow Λ θ) = -mk z := by rfl

@[simp] theorem mk_sub (z w : ℂ) : (mk (z - w) : TorusFlow Λ θ) = mk z - mk w := by rfl

@[simp] theorem mk_eq_zero_iff {z : ℂ} : (mk z : TorusFlow Λ θ) = 0 ↔ z ∈ Λ :=
  QuotientAddGroup.eq_zero_iff z

/-- A function on `ℂ / Λ` is measurable exactly when its composite with `mk` is. -/
theorem measurable_from_mk {β : Type*} [MeasurableSpace β] {f : TorusFlow Λ θ → β} :
    Measurable f ↔ Measurable (f ∘ mk) :=
  measurable_from_quotient

@[fun_prop] theorem measurable_mk : Measurable (mk : ℂ → TorusFlow Λ θ) :=
  measurable_from_mk.1 measurable_id

/-- The flow `t ↦ [tθ]` as an additive map `ℝ → ℂ / Λ`. -/
def flowHom (Λ : AddSubgroup ℂ) (θ : ℂ) : ℝ →+ TorusFlow Λ θ :=
  (QuotientAddGroup.mk' Λ).comp ((AddMonoidHom.mulRight θ).comp Complex.ofRealHom.toAddMonoidHom)

@[simp] theorem flowHom_apply (t : ℝ) : flowHom Λ θ t = mk (t * θ) := by rfl

/-- The linear flow `z ↦ z + tθ` on `ℂ / Λ`, `t +ᵥ [z] = [z + tθ]`. -/
instance instAddAction : AddAction ℝ (TorusFlow Λ θ) :=
  AddAction.compHom (TorusFlow Λ θ) (flowHom Λ θ)

/-- The flow at time `t` is translation by the class of `tθ`. -/
theorem vadd_eq_mk_add (t : ℝ) (x : TorusFlow Λ θ) : t +ᵥ x = mk (t * θ) + x :=
  (AddAction.compHom_vadd_def (flowHom Λ θ) t x).trans (by rw [flowHom_apply, vadd_eq_add])

@[simp] theorem vadd_mk (t : ℝ) (z : ℂ) : t +ᵥ (mk z : TorusFlow Λ θ) = mk (z + t * θ) := by
  rw [vadd_eq_mk_add, ← mk_add, add_comm]

/-- Each time-`t` map of the flow is measurable. -/
instance instMeasurableConstVAdd : MeasurableConstVAdd ℝ (TorusFlow Λ θ) where
  measurable_const_vadd t := by
    refine measurable_from_mk.2 ?_
    simp only [Function.comp_def, vadd_mk]
    exact measurable_mk.comp (measurable_add_const _)

/-- For closed `Λ` (a lattice, say), the flow is jointly measurable in time and position. -/
instance instMeasurableVAdd₂ [IsClosed (Λ : Set ℂ)] : MeasurableVAdd₂ ℝ (TorusFlow Λ θ) where
  measurable_vadd := by
    have h : (Function.uncurry (· +ᵥ ·) : ℝ × TorusFlow Λ θ → TorusFlow Λ θ) =
        fun p => mk (p.1 * θ) + p.2 :=
      funext fun p => vadd_eq_mk_add p.1 p.2
    rw [h]
    -- Through the synonym `TorusFlow Λ θ = ℂ ⧸ Λ`, this map is continuous, and the quotient
    -- σ-algebra on `ℂ ⧸ Λ` is Borel as `Λ` is closed.
    exact (by fun_prop : Continuous fun p : ℝ × (ℂ ⧸ Λ) => ((p.1 * θ : ℂ) : ℂ ⧸ Λ) + p.2).measurable

/-- `exp(2πi⟨μ, z⟩)` only depends on `z` modulo `Λ` when `⟨μ, λ⟩ ∈ ℤ` for every `λ ∈ Λ`. -/
theorem exp_inner_eq_of_sub_mem {μ : ℂ} (hμ : ∀ l ∈ Λ, ∃ n : ℤ, ⟪μ, l⟫_ℝ = n) {z w : ℂ}
    (h : -z + w ∈ Λ) :
    exp (2 * π * ⟪μ, z⟫_ℝ * I) = exp (2 * π * ⟪μ, w⟫_ℝ * I) := by
  obtain ⟨n, hn⟩ := hμ _ h
  have hw : ⟪μ, w⟫_ℝ = ⟪μ, z⟫_ℝ + n := by
    rw [← hn, ← inner_add_right, add_neg_cancel_left]
  exact exp_eq_exp_iff_exists_int.2 ⟨-n, by rw [hw]; push_cast; ring⟩

/-- The mode `f(z) = exp(2πi⟨μ, z⟩)` on `ℂ / Λ`, for `μ` in the dual of `Λ`, as an additive
character. -/
def mode {μ : ℂ} (hμ : ∀ l ∈ Λ, ∃ n : ℤ, ⟪μ, l⟫_ℝ = n) : AddChar (TorusFlow Λ θ) ℂ where
  toFun := Quotient.lift (fun z : ℂ => exp (2 * π * ⟪μ, z⟫_ℝ * I)) fun _ _ h =>
    exp_inner_eq_of_sub_mem hμ (QuotientAddGroup.leftRel_apply.1 h)
  -- `toFun` is a `Quotient.lift`, which reduces definitionally on a class `mk z`, and `0` is by
  -- definition the class `mk 0`; the `change`s below unfold the lift on such classes.
  map_zero_eq_one' := by
    change exp (2 * π * ⟪μ, 0⟫_ℝ * I) = 1
    simp
  map_add_eq_mul' x y := by
    obtain ⟨z, rfl⟩ := mk_surjective x
    obtain ⟨w, rfl⟩ := mk_surjective y
    -- `mk z + mk w` is by definition `mk (z + w)`, on which the lift reduces as above.
    change exp (2 * π * ⟪μ, z + w⟫_ℝ * I) =
      exp (2 * π * ⟪μ, z⟫_ℝ * I) * exp (2 * π * ⟪μ, w⟫_ℝ * I)
    rw [← exp_add, inner_add_right]
    congr 1
    push_cast
    ring

variable {μ : ℂ} (hμ : ∀ l ∈ Λ, ∃ n : ℤ, ⟪μ, l⟫_ℝ = n)

@[simp] theorem mode_mk (z : ℂ) : mode (θ := θ) hμ (mk z) = exp (2 * π * ⟪μ, z⟫_ℝ * I) := by
  rfl

/-- The mode has modulus `1`. -/
@[simp] theorem norm_mode (x : TorusFlow Λ θ) : ‖mode hμ x‖ = 1 := by
  obtain ⟨z, rfl⟩ := mk_surjective x
  rw [mode_mk, show 2 * π * (⟪μ, z⟫_ℝ : ℂ) * I = ((2 * π * ⟪μ, z⟫_ℝ : ℝ) : ℂ) * I by
    push_cast; ring, norm_exp_ofReal_mul_I]

@[fun_prop] theorem measurable_mode : Measurable ⇑(mode (θ := θ) hμ) :=
  measurable_from_mk.2 <| by
    simp only [Function.comp_def, mode_mk]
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
    ¬ ∃ c : ℂ, ⇑(mode hμ) =ᵐ[ν] Function.const _ c := by
  refine Eigenfunction.not_exists_ae_eq_const_of_eigenfunction hθ
    (fun t => Filter.Eventually.of_forall fun x => mode_vadd hμ t x) fun h0 => hν ?_
  rw [← Measure.measure_univ_eq_zero]
  refine measure_mono_null (fun x _ => ?_) (ae_iff.1 h0)
  have := norm_mode hμ x
  intro hx
  simp [hx] at this

end TorusFlow

end TauCeti.Examples.LinearTorusFlow
