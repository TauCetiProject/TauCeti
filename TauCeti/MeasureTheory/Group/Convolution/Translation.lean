/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Translations of convolution laws

Translating two summands by `a` and `b` translates their convolution by `a + b`.
Consequently, translating each of `n` summands by `a` translates the convolution power by
`n • a`. These identities hold for measures on measurable commutative additive monoids,
including measures of arbitrary total mass and the zeroth convolution power.
For measurable distributive scalar multiplication, `Measure.convolutionPower_map_smul_add`
also transports a common scaling of the summands.

Adding an independent `ν`-distributed summand to `f y`, with `y` drawn from `μ`, gives the
convolution of the law of `f` with `ν`: `Measure.bind_map_add_eq_conv`, generated from its
multiplicative form `Measure.bind_map_mul_eq_mconv`. Translating on the right instead gives the
convolution of `ν` with the law of `f`: `Measure.bind_map_mul_const_eq_mconv`.
-/

public section

open scoped MeasureTheory

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [AddCommMonoid α] [MeasurableAdd₂ α]

/-- The convolution of translated measures is the translation of their convolution by the
sum of the two offsets. -/
theorem conv_map_add (μ ν : Measure α) [SFinite ν] (a b : α) :
    (μ.map (a + ·)) ∗ (ν.map (b + ·)) = (μ ∗ ν).map (a + b + ·) := by
  rw [conv, map_prod_map μ ν (measurable_const_add a) (measurable_const_add b),
    map_map measurable_add ((measurable_const_add a).prodMap (measurable_const_add b)), conv,
    map_map (measurable_const_add (a + b)) measurable_add]
  congr 1
  funext x
  simp [add_left_comm, add_comm]

/-- Translating each summand translates an `n`-fold convolution by `n` times the offset.
At `n = 0` both sides are the point mass at zero. -/
theorem convolutionPower_map_add (μ : Measure α) [SFinite μ] (a : α) (n : ℕ) :
    (μ.map (a + ·)).convolutionPower n = (μ.convolutionPower n).map (n • a + ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [convolutionPower_succ, ih, conv_map_add, convolutionPower_succ, succ_nsmul]

/-- Applying the same affine map to every summand scales the convolution power and adds the
translation once per summand, including for the empty sum. -/
theorem convolutionPower_map_smul_add
    {M : Type*} [DistribSMul M α] [MeasurableConstSMul M α]
    (μ : Measure α) [SFinite μ] (a : M) (b : α) (n : ℕ) :
    (μ.map fun x ↦ a • x + b).convolutionPower n =
      (μ.convolutionPower n).map fun x ↦ a • x + n • b := by
  let f : α →+ α := DistribSMul.toAddMonoidHom α a
  have hf : Measurable f := measurable_id.const_smul a
  have hmap (ρ : Measure α) (c : α) : (ρ.map fun x ↦ a • x + c) = (ρ.map f).map (c + ·) := by
    rw [map_map (by fun_prop) hf]
    simp [f, Function.comp_def, add_comm]
  rw [hmap, convolutionPower_map_add, ← map_convolutionPower μ f hf, ← hmap]

section Monoid

variable {M : Type*} [MeasurableSpace M] [Monoid M] [MeasurableMul₂ M]

/-- Drawing `y` from `μ` and then translating `ν` on the left by `f y` gives the multiplicative
convolution of the pushforward `μ.map f` with `ν`. -/
@[to_additive
  /-- Drawing `y` from `μ` and then translating `ν` by `f y` gives the convolution of the
  pushforward `μ.map f` with `ν`. -/]
theorem bind_map_mul_eq_mconv {β : Type*} [MeasurableSpace β] (μ : Measure β) (ν : Measure M)
    [SFinite ν] {f : β → M} (hf : Measurable f) :
    μ.bind (fun y ↦ ν.map (f y * ·)) = μ.map f ∗ₘ ν := by
  rw [← map_uncurry_prod_eq_bind_map μ ν (f := fun y x ↦ f y * x) (by fun_prop), mconv]
  conv_rhs => rw [← map_id (μ := ν), map_prod_map _ _ hf measurable_id,
    map_map measurable_mul (by fun_prop)]
  -- Both maps send `(y, x)` to `f y * x`.
  rfl

/-- Drawing `y` from `μ` and then translating `ν` on the right by `f y` gives the multiplicative
convolution of `ν` with the pushforward `μ.map f`. -/
@[to_additive
  /-- Drawing `y` from `μ` and then translating `ν` by `f y` on the right gives the convolution of
  `ν` with the pushforward `μ.map f`. -/]
theorem bind_map_mul_const_eq_mconv {β : Type*} [MeasurableSpace β] (μ : Measure β)
    (ν : Measure M) [SFinite μ] [SFinite ν] {f : β → M} (hf : Measurable f) :
    μ.bind (fun y ↦ ν.map (· * f y)) = ν ∗ₘ μ.map f := by
  rw [← map_uncurry_prod_eq_bind_map μ ν (f := fun y x ↦ x * f y) (by fun_prop), mconv]
  conv_rhs => rw [← map_id (μ := ν), map_prod_map _ _ measurable_id hf, ← prod_swap,
    map_map (by fun_prop) measurable_swap, map_map measurable_mul (by fun_prop)]
  -- Both maps send `(y, x)` to `x * f y`.
  rfl

end Monoid

end MeasureTheory.Measure
