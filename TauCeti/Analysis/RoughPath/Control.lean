/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Topology.EMetricSpace.RVariation

/-!
# Controls and the variation of Hölder paths

A *control* on a set `s` of a partially ordered topological space is a function
`ω : α → α → ℝ≥0`, superadditive (`ω a b + ω b c ≤ ω a c` for `a ≤ b ≤ c` in `s`), vanishing on
the diagonal and continuous on the ordered pairs of `s` (P. Friz and N. Victoir, *Multidimensional
Stochastic Processes as Rough Paths*, CUP 2010, Definition 1.6, p. 22; T. Lyons, M. Caruana and
T. Lévy, *Differential Equations Driven by Rough Paths*, LNM 1908, Definition 1.9, p. 7).

## Main definitions

* `TauCeti.ControlOn α s`: the controls on `s`.
* `TauCeti.ControlOn.length s`: the control `(a, b) ↦ b - a` on a set of reals.
* `TauCeti.ControlOn.rpow ω θ`: the power `ω ^ θ`, `θ ≥ 1`, of a control.
* `TauCeti.ControlOn.rpowMulRpow ω₁ ω₂ a b`: the product `ω₁ ^ a * ω₂ ^ b`, `a, b ≥ 0`,
  `a + b ≥ 1`, of two controls.
* the sum `ω₁ + ω₂` of two controls.

## Main results

* `TauCeti.ControlOn.toFun_le_toFun_right`, `TauCeti.ControlOn.toFun_le_toFun_left`: a control
  is monotone under enlarging the interval;
* `TauCeti.rEVariationOn_inv_le_of_holderOnWith`: an `α`-Hölder path with constant `C` on
  `[a, b]` has `1/α`-variation at most `C (b - a) ^ α`, from
  `∑ ‖ΔX‖ ^ (1/α) ≤ C ^ (1/α) ∑ Δt`.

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
@[expose] def rpow (ω : ControlOn α s) (θ : ℝ) (hθ : 1 ≤ θ) : ControlOn α s where
  toFun a b := ω.toFun a b ^ θ
  superadd _ ha _ hb _ hc hab hbc := (NNReal.add_rpow_le_rpow_add _ _ hθ).trans
    (NNReal.rpow_le_rpow (ω.superadd ha hb hc hab hbc) (by linarith))
  zero_diag a := by rw [ω.zero_diag, NNReal.zero_rpow (by linarith)]
  continuous := (NNReal.continuous_rpow_const (by linarith)).comp_continuousOn ω.continuous

@[simp]
theorem rpow_toFun (ω : ControlOn α s) (θ : ℝ) (hθ : 1 ≤ θ) (a b : α) :
    (ω.rpow θ hθ).toFun a b = ω.toFun a b ^ θ :=
  rfl

/-- Hölder's inequality for two terms: for weights `α, β ≥ 0` with `α + β = 1`,
`x₁ ^ α * y₁ ^ β + x₂ ^ α * y₂ ^ β ≤ (x₁ + x₂) ^ α * (y₁ + y₂) ^ β`. -/
private lemma rpow_mul_rpow_add_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1)
    (x₁ x₂ y₁ y₂ : ℝ≥0) :
    x₁ ^ α * y₁ ^ β + x₂ ^ α * y₂ ^ β ≤ (x₁ + x₂) ^ α * (y₁ + y₂) ^ β := by
  rcases hα.eq_or_lt with rfl | hα
  · obtain rfl : β = 1 := by linarith
    simp
  rcases hβ.eq_or_lt with rfl | hβ
  · obtain rfl : α = 1 := by linarith
    simp
  have hpq : (1 / α).HolderConjugate (1 / β) :=
    ⟨by simp [h], one_div_pos.2 hα, one_div_pos.2 hβ⟩
  have := NNReal.inner_le_Lp_mul_Lq Finset.univ ![x₁ ^ α, x₂ ^ α] ![y₁ ^ β, y₂ ^ β] hpq
  simpa [Fin.sum_univ_two, ← NNReal.rpow_mul, hα.ne', hβ.ne'] using this

/-- The product `ω₁ ^ a * ω₂ ^ b` of two controls with exponents `a, b ≥ 0`, `a + b ≥ 1`, is a
control. -/
@[expose] def rpowMulRpow (ω₁ ω₂ : ControlOn α s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 1 ≤ a + b) : ControlOn α s where
  toFun x y := ω₁.toFun x y ^ a * ω₂.toFun x y ^ b
  superadd _ hx _ hy _ hz hxy hyz := by
    have hθ : 0 < a + b := by linarith
    have hpow (u v : ℝ≥0) :
        u ^ a * v ^ b = (u ^ (a / (a + b)) * v ^ (b / (a + b))) ^ (a + b) := by
      rw [NNReal.mul_rpow, ← NNReal.rpow_mul, ← NNReal.rpow_mul, div_mul_cancel₀ _ hθ.ne',
        div_mul_cancel₀ _ hθ.ne']
    rw [hpow, hpow, hpow]
    refine (NNReal.add_rpow_le_rpow_add _ _ hab).trans (NNReal.rpow_le_rpow ?_ hθ.le)
    refine (rpow_mul_rpow_add_le (div_nonneg ha hθ.le) (div_nonneg hb hθ.le) (by field_simp)
      _ _ _ _).trans ?_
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
  rfl

/-- The length control `(a, b) ↦ b - a` on a set of reals. -/
@[expose] def length (s : Set ℝ) : ControlOn ℝ s where
  toFun a b := Real.toNNReal (b - a)
  superadd _ _ _ _ _ _ hab hbc := by
    rw [← Real.toNNReal_add (sub_nonneg.2 hab) (sub_nonneg.2 hbc)]
    exact (congrArg Real.toNNReal (by ring)).le
  zero_diag a := by simp
  continuous := (continuous_real_toNNReal.comp (continuous_snd.sub continuous_fst)).continuousOn

@[simp]
theorem length_toFun (s : Set ℝ) (a b : ℝ) : (length s).toFun a b = Real.toNNReal (b - a) :=
  rfl

end ControlOn

/-- **Hölder paths have finite variation.** An `α`-Hölder path `X` with constant `C` on `[a, b]`,
`α > 0`, has `1/α`-variation on `[a, b]` at most `C (b - a) ^ α`. -/
theorem rEVariationOn_inv_le_of_holderOnWith {E : Type*} [PseudoEMetricSpace E] {a b : ℝ}
    {C α : ℝ≥0} (hα : 0 < α) {X : ℝ → E} (hX : HolderOnWith C α X (Icc a b)) :
    rEVariationOn ((α⁻¹ : ℝ≥0) : ℝ≥0∞) X (Icc a b) ≤ C * ENNReal.ofReal ((b - a) ^ (α : ℝ)) := by
  have hα' : (0 : ℝ) < α := hα
  have hr0 : ((α⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simpa using hα.ne'
  have hreal : ((α⁻¹ : ℝ≥0) : ℝ≥0∞).toReal = (α : ℝ)⁻¹ := by simp
  rw [rEVariationOn_le_iff hr0 ENNReal.coe_ne_top]
  intro n u hu us
  rw [hreal, inv_inv]
  have hab : a ≤ b := (us 0).1.trans (us 0).2
  have hstep (i : ℕ) : 0 ≤ u (i + 1) - u i := sub_nonneg.2 (hu (Nat.le_succ i))
  have hterm (i : ℕ) : edist (X (u (i + 1))) (X (u i)) ^ (α : ℝ)⁻¹ ≤
      (C : ℝ≥0∞) ^ (α : ℝ)⁻¹ * ENNReal.ofReal (u (i + 1) - u i) := by
    calc edist (X (u (i + 1))) (X (u i)) ^ (α : ℝ)⁻¹
        ≤ ((C : ℝ≥0∞) * edist (u (i + 1)) (u i) ^ (α : ℝ)) ^ (α : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow (hX _ (us _) _ (us _)) (inv_nonneg.2 hα'.le)
      _ = (C : ℝ≥0∞) ^ (α : ℝ)⁻¹ * edist (u (i + 1)) (u i) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hα'.le), ← ENNReal.rpow_mul,
            mul_inv_cancel₀ hα'.ne', ENNReal.rpow_one]
      _ = _ := by rw [edist_dist, Real.dist_eq, abs_of_nonneg (hstep i)]
  have hsum : ∑ i ∈ Finset.range n, edist (X (u (i + 1))) (X (u i)) ^ (α : ℝ)⁻¹ ≤
      (C : ℝ≥0∞) ^ (α : ℝ)⁻¹ * ENNReal.ofReal (b - a) := by
    calc ∑ i ∈ Finset.range n, edist (X (u (i + 1))) (X (u i)) ^ (α : ℝ)⁻¹
        ≤ ∑ i ∈ Finset.range n, (C : ℝ≥0∞) ^ (α : ℝ)⁻¹ * ENNReal.ofReal (u (i + 1) - u i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (C : ℝ≥0∞) ^ (α : ℝ)⁻¹ * ENNReal.ofReal (u n - u 0) := by
          rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hstep i,
            Finset.sum_range_sub u]
      _ ≤ _ := by
          gcongr _ * ENNReal.ofReal ?_
          linarith [(us n).2, (us 0).1]
  calc (∑ i ∈ Finset.range n, edist (X (u (i + 1))) (X (u i)) ^ (α : ℝ)⁻¹) ^ (α : ℝ)
      ≤ ((C : ℝ≥0∞) ^ (α : ℝ)⁻¹ * ENNReal.ofReal (b - a)) ^ (α : ℝ) :=
        ENNReal.rpow_le_rpow hsum hα'.le
    _ = C * ENNReal.ofReal ((b - a) ^ (α : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hα'.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hα'.ne',
          ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 hab) hα'.le]

end TauCeti
