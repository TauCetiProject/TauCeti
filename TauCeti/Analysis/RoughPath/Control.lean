/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.MeanInequalities

/-!
# Controls

A *control* on a set `s` of a partially ordered topological space is a function
`ω : α → α → ℝ≥0`, superadditive (`ω a b + ω b c ≤ ω a c` for `a ≤ b ≤ c` in `s`), vanishing on
the diagonal and continuous on the ordered pairs of `s` (P. Friz and N. Victoir, *Multidimensional
Stochastic Processes as Rough Paths*, CUP 2010, Definition 1.6, p. 22; T. Lyons, M. Caruana and
T. Lévy, *Differential Equations Driven by Rough Paths*, LNM 1908, Definition 1.9, p. 7).

Controls measure the regularity of paths: a control `ω` controls the `p`-variation of a path `X`
in a metric space when `d(X s, X t) ^ p ≤ ω s t` for all `s ≤ t`. By superadditivity, this bound
on increments bounds the `p`-th power of the `p`-variation of `X` on every interval `[s, t]` by
`ω s t`, which is how `p`-variation regularity enters the estimates for Young integrals and rough
paths. The basic example is `(s, t) ↦ ‖X‖_{p, [s, t]} ^ p`, the `p`-th power of the `p`-variation
of a continuous path `X` of finite `p`-variation.

The structure `ControlOn` and the power `ControlOn.rpow` follow the shape of Mathlib PR
[#38053](https://github.com/leanprover-community/mathlib4/pull/38053) by Nikolas Tapia.

## Main definitions

* `TauCeti.ControlOn α s`: the controls on `s`.
* `TauCeti.ControlOn.length s`: the control `(a, b) ↦ b - a` on a set of reals.
* `TauCeti.ControlOn.rpow ω θ`: the power `ω ^ θ`, `θ ≥ 1`, of a control.
* `TauCeti.ControlOn.rpowMulRpow ω₁ ω₂ a b`: the product `ω₁ ^ a * ω₂ ^ b`, `a, b ≥ 0`,
  `a + b ≥ 1`, of two controls.
* the sum `ω₁ + ω₂` of two controls.

## Main results

* `TauCeti.ControlOn.toFun_le_toFun_right`, `TauCeti.ControlOn.toFun_le_toFun_left`: a control
  is monotone under enlarging the interval.

The controls of this file follow Friz–Victoir, Exercise 1.9, p. 22: powers with exponent `≥ 1`,
sums, products `ω₁ ^ a * ω₂ ^ b` with `a + b ≥ 1`, and the length `(s, t) ↦ t - s`. The product
is superadditive by Hölder's inequality for two terms.
-/

public section

noncomputable section

namespace TauCeti

open Set Topology
open scoped NNReal ENNReal

/-- A control on `s`: a function of two variables, continuous on the ordered pairs of `s`,
vanishing on the diagonal and superadditive on `s`. -/
@[ext]
structure ControlOn (α : Type*) [PartialOrder α] [TopologicalSpace α] (s : Set α) where
  /-- The underlying two-variable function. -/
  toFun : α → α → ℝ≥0
  /-- Superadditivity on `s`. -/
  superadd ⦃a⦄ (_ : a ∈ s) ⦃b⦄ (_ : b ∈ s) ⦃c⦄ (_ : c ∈ s) :
    a ≤ b → b ≤ c → toFun a b + toFun b c ≤ toFun a c
  /-- The diagonal vanishes. -/
  zero_diag ⦃a⦄ : toFun a a = 0
  /-- Continuity on the ordered pairs of `s`. -/
  continuous : ContinuousOn (fun p : α × α ↦ toFun p.1 p.2) {p | p ∈ s ×ˢ s ∧ p.1 ≤ p.2}

namespace ControlOn

variable {α : Type*} [PartialOrder α] [TopologicalSpace α] {s : Set α}

/-- A control grows when the right endpoint moves to the right. -/
theorem toFun_le_toFun_right (ω : ControlOn α s) {a b c : α} (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hab : a ≤ b) (hbc : b ≤ c) : ω.toFun a b ≤ ω.toFun a c :=
  le_self_add.trans (ω.superadd ha hb hc hab hbc)

/-- A control grows when the left endpoint moves to the left. -/
theorem toFun_le_toFun_left (ω : ControlOn α s) {a b c : α} (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hab : a ≤ b) (hbc : b ≤ c) : ω.toFun b c ≤ ω.toFun a c :=
  le_add_self.trans (ω.superadd ha hb hc hab hbc)

/-- The sum of two controls is a control. -/
instance : Add (ControlOn α s) where
  add ω₁ ω₂ :=
    { toFun := fun a b ↦ ω₁.toFun a b + ω₂.toFun a b
      superadd := fun _ ha _ hb _ hc hab hbc ↦ by
        rw [add_add_add_comm]
        exact add_le_add (ω₁.superadd ha hb hc hab hbc) (ω₂.superadd ha hb hc hab hbc)
      zero_diag := fun a ↦ by rw [ω₁.zero_diag, ω₂.zero_diag, add_zero]
      continuous := ω₁.continuous.add ω₂.continuous }

@[simp]
theorem add_toFun (ω₁ ω₂ : ControlOn α s) (a b : α) :
    (ω₁ + ω₂).toFun a b = ω₁.toFun a b + ω₂.toFun a b :=
  rfl

/-- The power `ω ^ θ` of a control `ω` with exponent `θ ≥ 1` is a control. -/
def rpow (ω : ControlOn α s) (θ : ℝ) (hθ : 1 ≤ θ) : ControlOn α s where
  toFun a b := ω.toFun a b ^ θ
  superadd _ ha _ hb _ hc hab hbc := (NNReal.add_rpow_le_rpow_add _ _ hθ).trans
    (NNReal.rpow_le_rpow (ω.superadd ha hb hc hab hbc) (by linarith))
  zero_diag a := by rw [ω.zero_diag, NNReal.zero_rpow (by linarith)]
  continuous := (NNReal.continuous_rpow_const (by linarith)).comp_continuousOn ω.continuous

@[simp]
theorem rpow_toFun (ω : ControlOn α s) (θ : ℝ) (hθ : 1 ≤ θ) (a b : α) :
    (ω.rpow θ hθ).toFun a b = ω.toFun a b ^ θ :=
  (rfl)

/-- The product `ω₁ ^ a * ω₂ ^ b` of two controls with exponents `a, b ≥ 0`, `a + b ≥ 1`, is a
control. -/
def rpowMulRpow (ω₁ ω₂ : ControlOn α s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 1 ≤ a + b) : ControlOn α s where
  toFun x y := ω₁.toFun x y ^ a * ω₂.toFun x y ^ b
  superadd x hx y hy z hz hxy hyz := by
    have hθ : 0 < a + b := by linarith
    have hpow (u v : ℝ≥0) :
        u ^ a * v ^ b = (u ^ (a / (a + b)) * v ^ (b / (a + b))) ^ (a + b) := by
      rw [NNReal.mul_rpow, ← NNReal.rpow_mul, ← NNReal.rpow_mul, div_mul_cancel₀ _ hθ.ne',
        div_mul_cancel₀ _ hθ.ne']
    rw [hpow, hpow, hpow]
    refine (NNReal.add_rpow_le_rpow_add _ _ hab).trans (NNReal.rpow_le_rpow ?_ hθ.le)
    have hmean :
        ω₁.toFun x y ^ (a / (a + b)) * ω₂.toFun x y ^ (b / (a + b)) +
          ω₁.toFun y z ^ (a / (a + b)) * ω₂.toFun y z ^ (b / (a + b)) ≤
        (ω₁.toFun x y + ω₁.toFun y z) ^ (a / (a + b)) *
          (ω₂.toFun x y + ω₂.toFun y z) ^ (b / (a + b)) := by
      rw [← NNReal.coe_le_coe]
      push_cast
      simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
        Real.prod_rpow_add_prod_rpow_le_prod_add_rpow Finset.univ
          (w := ![a / (a + b), b / (a + b)])
          (a := ![(ω₁.toFun x y : ℝ), (ω₂.toFun x y : ℝ)])
          (b := ![(ω₁.toFun y z : ℝ), (ω₂.toFun y z : ℝ)])
          (by intro i _; fin_cases i <;> simp [div_nonneg ha hθ.le, div_nonneg hb hθ.le])
          (by simp [Fin.sum_univ_two, ← add_div, hθ.ne'])
          (by intro i _; fin_cases i <;> simp)
          (by intro i _; fin_cases i <;> simp)
    refine hmean.trans ?_
    gcongr
    · exact ω₁.superadd hx hy hz hxy hyz
    · exact ω₂.superadd hx hy hz hxy hyz
  zero_diag x := by
    rcases ha.eq_or_lt with rfl | ha
    · rw [ω₂.zero_diag, NNReal.zero_rpow (by linarith), mul_zero]
    · rw [ω₁.zero_diag, NNReal.zero_rpow ha.ne', zero_mul]
  continuous := ((NNReal.continuous_rpow_const ha).comp_continuousOn ω₁.continuous).mul
    ((NNReal.continuous_rpow_const hb).comp_continuousOn ω₂.continuous)

@[simp]
theorem rpowMulRpow_toFun (ω₁ ω₂ : ControlOn α s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 1 ≤ a + b) (x y : α) :
    (ω₁.rpowMulRpow ω₂ ha hb hab).toFun x y = ω₁.toFun x y ^ a * ω₂.toFun x y ^ b :=
  (rfl)

/-- The length control `(a, b) ↦ b - a` on a set of reals. -/
def length (s : Set ℝ) : ControlOn ℝ s where
  toFun a b := Real.toNNReal (b - a)
  superadd _ _ _ _ _ _ hab hbc := by
    rw [← Real.toNNReal_add (sub_nonneg.2 hab) (sub_nonneg.2 hbc)]
    exact (congrArg Real.toNNReal (by ring)).le
  zero_diag a := by simp
  continuous := (continuous_real_toNNReal.comp (continuous_snd.sub continuous_fst)).continuousOn

@[simp]
theorem length_toFun (s : Set ℝ) (a b : ℝ) : (length s).toFun a b = Real.toNNReal (b - a) :=
  (rfl)

end ControlOn

end TauCeti
