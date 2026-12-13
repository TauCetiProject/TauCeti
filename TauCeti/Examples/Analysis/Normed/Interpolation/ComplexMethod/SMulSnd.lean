/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.SMulSnd
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Checks for doubling the second endpoint norm of a complex interpolation couple

The couple `(ℂ, ℂ)` with the norm of the second endpoint doubled, `(refl ℂ ℂ).smulSnd c` for
the unit `c = 2`, has the interpolation norm `2 ^ θ |z|`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_refl_smulSnd`). At `θ = 1/4` and `z = 1` the
norm is `2 ^ (1/4)`, strictly smaller than the value `2 ^ (3/4)` that weighting the second
endpoint by `1 - θ` instead of `θ` would give.

The function `2 ^ (θ - z)` times the Gaussian `exp (δ (z - θ)²)` pins this direction. On the
doubled couple the factor `2 ^ (θ - z)` balances the two boundary lines: its boundary values have
norm `2 ^ θ` in the first endpoint on `re z = 0`, and norm `2 · 2 ^ (θ - 1) = 2 ^ θ` in the doubled
second endpoint on `re z = 1`, while the constant function `1` has the unbalanced boundary norms
`1` and `2`. Damped by the Gaussian (`TauCeti.Complex.HadamardThreeLines.stripGaussian`), it is
an admissible function with value `1` at `θ` and boundary norms `exp (δ (θ² - t²)) 2 ^ θ` and
`exp (δ ((1 - θ)² - t²)) 2 ^ θ`, which tend to `2 ^ θ` as `δ` decreases to `0`. This bounds the
interpolation norm of `1` by `2 ^ θ` directly, without the rescaling isomorphism
`TauCeti.CompatibleCouple.ComplexMethodSpace.smulSndEquiv` behind
`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_refl_smulSnd`.
-/

public section

open Complex TauCeti CompatibleCouple ComplexMethodSpace TauCeti.Complex.HadamardThreeLines
open scoped BoundedContinuousFunction ZeroAtInfty

/-- Doubling the second endpoint norm of `(ℂ, ℂ)` gives the interpolation norm `2 ^ θ |z|`. -/
example {θ : ℝ} (u : ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).ComplexMethodSpace θ) :
    ‖u‖ = 2 ^ θ * ‖((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).sumSpaceEmbed (toSum u)‖ := by
  simpa using norm_refl_smulSnd (Units.mk0 (2 : ℂ) two_ne_zero) u

/-- At `θ = 1/4`, the element `1` of the couple `(ℂ, ℂ)` with doubled second endpoint norm has
interpolation norm `2 ^ (1/4)`. -/
example : ∃ u : ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).ComplexMethodSpace (1 / 4),
    ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).sumSpaceEmbed (toSum u) = 1 ∧
      ‖u‖ = 2 ^ (1 / 4 : ℝ) := by
  have hx : ((1 : ℂ), (2 : ℂ)) ∈ ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).inter := by
    simp [Units.smul_def]
  have hθ : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  refine ⟨ofInter (1 / 4) ⟨_, hx⟩, by simp [toSum_ofInter hθ], ?_⟩
  rw [norm_refl_smulSnd, toSum_ofInter hθ]
  simp

/-- The value `2 ^ (1/4)` differs from `2 ^ (3/4)`, which would weight the second endpoint by
`1 - θ`. -/
example : (2 : ℝ) ^ (1 / 4 : ℝ) < 2 ^ (3 / 4 : ℝ) :=
  Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)

/-! ### The function `2 ^ (θ - z)` times the Gaussian pins the direction -/

namespace TauCeti.ComplexMethodSMulSndChecks

/-- The modulus of `2 ^ w` is `2 ^ re w`. -/
private theorem norm_two_cpow (w : ℂ) : ‖(2 : ℂ) ^ w‖ = 2 ^ w.re := by
  simpa using norm_cpow_eq_rpow_re_of_pos two_pos w

/-- The bounded continuous function `t ↦ 2 ^ (θ - i t)`. It gives the boundary values of
`z ↦ 2 ^ (θ - z)` on the line `re z = 0` in the first endpoint, and on the line `re z = 1`, where
`2 ^ (θ - z)` is `2 ^ (θ - 1 - i t)`, in the doubled second endpoint. -/
noncomputable def twoCpowTrace (θ : ℝ) : ℝ →ᵇ ℂ :=
  .ofNormedAddCommGroup (fun t => (2 : ℂ) ^ ((θ : ℂ) - t * I))
    ((continuous_const.sub (continuous_ofReal.mul continuous_const)).const_cpow
      (Or.inl two_ne_zero)) (2 ^ θ) fun t => by simp [norm_two_cpow]

/-- The value of `twoCpowTrace θ` at `t` is `2 ^ (θ - i t)`. -/
@[simp]
theorem twoCpowTrace_apply (θ t : ℝ) : twoCpowTrace θ t = (2 : ℂ) ^ ((θ : ℂ) - t * I) :=
  (rfl)

/-- The boundary values of `2 ^ (θ - z)` have constant modulus `2 ^ θ`. -/
private theorem norm_twoCpowTrace_apply (θ t : ℝ) : ‖twoCpowTrace θ t‖ = 2 ^ θ := by
  simp [norm_two_cpow]

/-- The supremum norm of the boundary values of `2 ^ (θ - z)` is `2 ^ θ`. -/
private theorem norm_twoCpowTrace (θ : ℝ) : ‖twoCpowTrace θ‖ = 2 ^ θ :=
  le_antisymm ((BoundedContinuousFunction.norm_le (by positivity)).2 fun t =>
      (norm_twoCpowTrace_apply θ t).le)
    ((norm_twoCpowTrace_apply θ 0).symm.trans_le (BoundedContinuousFunction.norm_coe_le_norm _ 0))

/-- The function `z ↦ 2 ^ (θ - z)`, times the element `1` of the ambient space, is a
bounded-boundary strip function of the couple `(ℂ, 2 ℂ)`, with the same boundary values
`t ↦ 2 ^ (θ - i t)` read in either endpoint. -/
private theorem isBoundedStripFunction_two_cpow (θ : ℝ) :
    ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).IsBoundedStripFunction
      (fun z => (2 : ℂ) ^ ((θ : ℂ) - z) •
        ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).fstToSum 1)
      (twoCpowTrace θ, twoCpowTrace θ) where
  diffContOnCl := ((differentiable_const _).sub differentiable_id |>.const_cpow
    (Or.inl two_ne_zero) |>.smul_const _).diffContOnCl
  isBounded := by
    refine isBounded_iff_forall_norm_le.2 ⟨2 ^ |θ| * ‖((refl ℂ ℂ).smulSnd
      (Units.mk0 2 two_ne_zero)).fstToSum (1 : ℂ)‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [norm_smul, norm_two_cpow]
    gcongr
    · exact one_le_two
    · simpa using (le_abs_self θ).trans' (sub_le_self θ hz.1)
  apply_mul_I t := by
    simp [← map_smul]
  apply_one_add_mul_I t := by
    refine sumSpace_ext _ ?_
    rw [map_smul, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, twoCpowTrace_apply,
      show (θ : ℂ) - (1 + t * I) = ((θ : ℂ) - t * I) - 1 by ring,
      cpow_sub _ _ two_ne_zero, cpow_one]
    simp [Units.smul_def, div_eq_inv_mul]

/-- On the doubled couple `(ℂ, 2 ℂ)`, the function `2 ^ (θ - z)` balances the two boundary lines:
its boundary values have norm `2 ^ θ` in the first endpoint on `re z = 0` and norm `2 ^ θ` in the
doubled second endpoint on `re z = 1`, where its modulus is `2 ^ (θ - 1)`. At `z = θ` it is `1`. -/
example (θ : ℝ) : ∃ g : (ℝ →ᵇ ℂ) × (ℝ →ᵇ ℂ),
    ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).IsBoundedStripFunction
      (fun z => (2 : ℂ) ^ ((θ : ℂ) - z) •
        ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).fstToSum 1) g ∧
      (∀ t, ‖g.1 t‖ = 2 ^ θ) ∧ ∀ t, ‖g.2 t‖ = 2 ^ θ :=
  ⟨_, isBoundedStripFunction_two_cpow θ, norm_twoCpowTrace_apply θ, norm_twoCpowTrace_apply θ⟩

/-- The constant function `1` on the doubled couple `(ℂ, 2 ℂ)` reads `1` in the first endpoint
and `2` in the second, so its boundary norms are `1` and `2`: without the factor `2 ^ (θ - z)` the
boundary lines are not balanced and only the bound `2` follows. -/
example : ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).IsBoundedStripFunction
    (fun _ => ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).fstToSum 1)
    (.const ℝ 1, .const ℝ 2) := by
  have hx : ((1 : ℂ), (2 : ℂ)) ∈ ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).inter := by
    simp [Units.smul_def]
  simpa [interFst_apply, interSnd_apply] using IsBoundedStripFunction.const ⟨_, hx⟩

/-- **The function `2 ^ (θ - z)` times the Gaussian.** For `δ > 0`, the function
`exp (δ (z - θ)²) 2 ^ (θ - z)` is admissible for the doubled couple `(ℂ, 2 ℂ)`, equals `1` at
`z = θ`, and its boundary values have norms `exp (δ (θ² - t²)) 2 ^ θ` on `re z = 0` and
`exp (δ ((1 - θ)² - t²)) 2 ^ θ` on `re z = 1`, read in the endpoints. -/
example (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ g : C₀(ℝ, ℂ) × C₀(ℝ, ℂ),
    ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).IsStripFunction
      (fun z => stripGaussian δ θ z • (2 : ℂ) ^ ((θ : ℂ) - z) •
        ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).fstToSum 1) g ∧
      (∀ t, ‖g.1 t‖ = Real.exp (δ * (θ ^ 2 - t ^ 2)) * 2 ^ θ) ∧
      ∀ t, ‖g.2 t‖ = Real.exp (δ * ((1 - θ) ^ 2 - t ^ 2)) * 2 ^ θ := by
  have hΦ := isBoundedStripFunction_two_cpow θ
  refine ⟨_, isStripFunction_stripGaussian_smul hδ θ hΦ.diffContOnCl hΦ.isBounded
    hΦ.apply_mul_I hΦ.apply_one_add_mul_I, fun t => ?_, fun t => ?_⟩ <;>
  · rw [stripGaussianSMul_apply, norm_smul, norm_twoCpowTrace_apply, norm_stripGaussian]
    simp

/-- The damped function `exp (δ (z - θ)²) 2 ^ (θ - z)` takes the value `1` at `z = θ`. -/
example (θ δ : ℝ) : stripGaussian δ θ θ • (2 : ℂ) ^ ((θ : ℂ) - θ) •
    ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).fstToSum 1 =
      ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).fstToSum 1 := by
  simp

/-- Letting `δ` decrease to `0` in the damped functions `exp (δ (z - θ)²) 2 ^ (θ - z)` bounds the
interpolation norm of `1` by `2 ^ θ`: the value `2 ^ θ |z|` at `z = 1`, with the weight `θ` of the
doubled endpoint as exponent. -/
example {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (u : ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).ComplexMethodSpace θ)
    (hu : ((refl ℂ ℂ).smulSnd (Units.mk0 2 two_ne_zero)).sumSpaceEmbed (toSum u) = 1) :
    ‖u‖ ≤ 2 ^ θ := by
  have hΦ := isBoundedStripFunction_two_cpow θ
  refine Real.le_of_forall_pos_le_exp_mul (c := (|θ| + 1) ^ 2) fun δ hδ => ?_
  have hF := isStripFunction_stripGaussian_smul hδ θ hΦ.diffContOnCl hΦ.isBounded
    hΦ.apply_mul_I hΦ.apply_one_add_mul_I
  refine (norm_le_of_toSum_eq hθ hF (sumSpace_ext _ (by simp [hu]))).trans
    (norm_prod_le_iff.2 ⟨?_, ?_⟩) <;>
  · exact (norm_stripGaussianSMul_le hδ θ (by simp) _).trans_eq (by rw [norm_twoCpowTrace])

end TauCeti.ComplexMethodSMulSndChecks
