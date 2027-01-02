/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LConvolution
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Group.Convolution.Support
import TauCeti.MeasureTheory.Group.Opposite

/-!
# Convolution of scalar functions on a group

For functions `f g : G → 𝕜` with values in `ℝ` or `ℂ` on a group `G` with a measure `μ`, the
convolution is

`(f ⋆ₘ[μ] g) x = ∫ y, f y * g (y⁻¹ * x) ∂μ`.

It is the Bochner counterpart of Mathlib's `MeasureTheory.mlconvolution`, which integrates
extended nonnegative functions with the lower Lebesgue integral. The group need not be
commutative: the factor `g (y⁻¹ * x)` is evaluated at a left translate, so that convolving the
indicator of a set `A` with `g` integrates the left translates `x ↦ g (a⁻¹ * x)` over `a ∈ A`.
Convolving with `A.indicator 1 / μ A` instead, for `A` of positive finite measure, averages them.

The kernel `f` may be integrated against a measure `ν` other than the measure `μ` on the group
in which the convolution `f ⋆ₘ[ν] g` is measured or integrated. The analytic lemmas below only
ask `μ` to be left invariant, so that they apply for instance to a kernel integrated against the
counting measure of a countable subgroup.

This is the convolution that the almost periodicity arguments of Croot and Sisask use on groups
with a measure invariant under left and right translation and under inversion, such as the
counting measure on a countable group or the Haar probability measure on a compact group.
Young's inequalities for it are in `TauCeti.Analysis.Convolution.Young`, and its comparison with
the convolutions of Mathlib in `TauCeti.MeasureTheory.Group.Convolution.Comparison`.

## Main declarations

* `MeasureTheory.mconvolution`: the convolution `f ⋆ₘ[μ] g`.
* `MeasureTheory.mlconvolution_apply_le_of_forall_le`,
  `MeasureTheory.lconvolution_apply_le_of_forall_le`: convolving a function with values in `[0, ∞]`
  with a weight of total mass at most `1` keeps upper bounds.
* `MeasureTheory.add_mconvolution_apply`, `MeasureTheory.mconvolution_add_apply` and their
  subtraction versions: additivity in each argument at a point where both integrands are
  integrable.
* `MeasureTheory.mconvolution_ofReal`: reading two real functions in an `RCLike` field commutes
  with convolution.
* `MeasureTheory.indicator_mconvolution`: cutting the first factor off to a set `A` is restricting
  the measure to `A`, `A.indicator f ⋆ₘ[μ] g = f ⋆ₘ[μ.restrict A] g`.
* `MeasureTheory.mconvolution_comp_mul_left`, `MeasureTheory.mconvolution_comp_mul_right`:
  convolution commutes with left translation of the first factor and with right translation of
  the second.
* `MeasureTheory.mconvolution_apply_inv`: `(f ⋆ₘ[μ] g) x⁻¹` is the convolution of the inverted
  factors in the opposite order, evaluated at `x`.
* `MeasureTheory.const_mconvolution`, `MeasureTheory.const_mconvolution_of_isInvInvariant`:
  convolving a constant `c` with `g` gives the constant `c * ∫ y, g y⁻¹ ∂μ` for a left-invariant
  measure, which is `c * ∫ g` when the measure is also inversion invariant.
* `MeasureTheory.mconvolution_comm_of_forall_conj`: a class function commutes with every function
  under convolution, for a measure invariant under left translation and inversion.
* `MeasureTheory.support_mconvolution_subset`: `f ⋆ₘ[μ] g` is supported in
  `support f * support g`.
* `Set.indicator_one_mul_indicator_one_inv_mul`: the integrand `y ↦ 1_A y * 1_B (y⁻¹ * x)` of
  the convolution of two indicators is the indicator of `A ∩ x • B⁻¹`.
* `MeasureTheory.mconvolution_map_op_apply`: convolution on the opposite group `Gᵐᵒᵖ` with respect
  to `μ.map MulOpposite.op` reverses the factors.
* `MeasureTheory.mconvolution_assoc_apply`: pointwise associativity
  `((f ⋆ₘ[ν] g) ⋆ₘ[μ] h) x = (f ⋆ₘ[ν] (g ⋆ₘ[μ] h)) x` when the triple product
  `(y, z) ↦ f y * g z * h ((y * z)⁻¹ * x)` is integrable on `ν.prod μ`; and
  `MeasureTheory.mconvolution_assoc`: associativity almost everywhere for integrable `f`, `g`, `h`
  on an s-finite `ν` and a left-invariant s-finite `μ`; and
  `MeasureTheory.mconvolution_assoc_apply_of_hasCompactSupport`: pointwise associativity for
  continuous compactly supported `f` and `g` and continuous `h` on a topological group, for
  measures finite on compact sets, with no σ-finiteness or integrability hypothesis.
* `MeasureTheory.mconvolution_congr_ae`, `MeasureTheory.mconvolution_congr_ae_left`, and
  `MeasureTheory.mconvolution_congr_ae_right`: almost everywhere equal factors have almost
  everywhere equal convolutions (and pointwise equal convolutions when only one factor changes
  a.e.).
* `MeasureTheory.Integrable.mconvolution`: the convolution of integrable functions is integrable.
* `MeasureTheory.Integrable.mul_comp_mul_prod`: for a measurable `φ : S → G`, the shear integrand
  `(s, x) ↦ a(s) e(φ(s) x)` is integrable on `S × G` if `a` and `e` are.
* `MeasureTheory.integral_mconvolution`: `∫ f ⋆ₘ[ν] g ∂μ = (∫ f ∂ν) * (∫ g ∂μ)` for a
  left-invariant `μ`, an s-finite `ν`, and integrable `f` and `g`.
* `MeasureTheory.lintegral_mlconvolution`: the lower-integral form
  `∫⁻ x, (u ⋆ₘₗ[ν] v) x ∂μ = (∫⁻ y, u y ∂ν) * ∫⁻ x, v x ∂μ` for almost everywhere measurable
  nonnegative `u` and `v`, an s-finite left-invariant `μ`, and an s-finite `ν`. Its additive
  form is `MeasureTheory.lintegral_lconvolution`.
* `MeasureTheory.integral_mconvolution_mul`: the transfer identity
  `∫ (f ⋆ₘ[ν] g) * h ∂μ = ∫ f * (h ⋆ₘ[μ] g') ∂ν`, where `g' y = g y⁻¹`, for s-finite `μ` and `ν`
  and an integrand `(x, y) ↦ f y * g (y⁻¹ * x) * h x` integrable on `G × G`. Without this
  integrability the two iterated integrals can differ.
* `MeasureTheory.integral_mconvolution_smul_of_hasCompactSupport`: integrating a continuous
  vector-valued `F` against a convolution,
  `∫ x, (f ⋆ₘ[ν] g) x • F x ∂μ = ∫ z, f z • ∫ y, g y • F (z * y) ∂μ ∂ν`, for continuous compactly
  supported `f` and `g` on a topological group.

## Attribution

`MeasureTheory.Integrable.mul_comp_mul_prod` is adapted from
`New.Subgroup.integrable_mul_comp_inv_mul` in
`src/Lib/Adelic/QuotientMeasure/MovingTheQuotient.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean), where the
functions are complex valued and the map is `s ↦ g s⁻¹` on a subgroup.

## References

* E. Croot and O. Sisask, *A probabilistic technique for finding almost-periods of convolutions*,
  Geom. Funct. Anal. 20 (2010), 1367–1396.
* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012), 627–655.
-/

public section

namespace MeasureTheory

open Measure
open scoped ENNReal

variable {G 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜]

section Def

variable [Mul G] [Inv G]

open scoped ENNReal in
/-- Convolving with a weight of total mass at most `1` averages the values `g (y⁻¹ * x)` over the
points `y` where the weight is nonzero, so the result is at most any bound `S` for these values. No
measurability is assumed. -/
@[to_additive /-- Convolving with a weight of total mass at most `1` averages the values
`g (-y + x)` over the points `y` where the weight is nonzero, so the result is at most any bound `S`
for these values. No measurability is assumed. -/]
theorem mlconvolution_apply_le_of_forall_le {f g : G → ℝ≥0∞} {μ : Measure G} {x : G} {S : ℝ≥0∞}
    (hf : ∫⁻ y, f y ∂μ ≤ 1) (hg : ∀ y, f y ≠ 0 → g (y⁻¹ * x) ≤ S) : (f ⋆ₘₗ[μ] g) x ≤ S := by
  rcases eq_or_ne S ∞ with rfl | hS
  · exact le_top
  rw [mlconvolution_def]
  calc ∫⁻ y, f y * g (y⁻¹ * x) ∂μ ≤ ∫⁻ y, f y * S ∂μ := by
        refine lintegral_mono fun y ↦ ?_
        rcases eq_or_ne (f y) 0 with h0 | h0
        · simp [h0]
        · gcongr
          exact hg y h0
    _ = (∫⁻ y, f y ∂μ) * S := lintegral_mul_const' _ _ hS
    _ ≤ S := mul_le_of_le_one_left' hf

/-- The convolution of scalar functions on a group with respect to a measure `μ`:
`(f ⋆ₘ[μ] g) x = ∫ y, f y * g (y⁻¹ * x) ∂μ`. It is the Bochner counterpart of
`MeasureTheory.mlconvolution`. -/
noncomputable def mconvolution (f g : G → 𝕜) (μ : Measure G) : G → 𝕜 :=
  fun x ↦ ∫ y, f y * g (y⁻¹ * x) ∂μ

/-- Scoped notation for the convolution `MeasureTheory.mconvolution` of scalar functions on a
group with respect to a measure `μ`. -/
scoped[MeasureTheory] notation:67 f " ⋆ₘ[" μ:67 "] " g:66 => MeasureTheory.mconvolution f g μ

variable {f f' g g' : G → 𝕜} {μ : Measure G}

theorem mconvolution_def (x : G) : (f ⋆ₘ[μ] g) x = ∫ y, f y * g (y⁻¹ * x) ∂μ := (rfl)

@[simp]
theorem zero_mconvolution (g : G → 𝕜) (μ : Measure G) : (0 : G → 𝕜) ⋆ₘ[μ] g = 0 := by
  ext x
  simp [mconvolution_def]

@[simp]
theorem mconvolution_zero (f : G → 𝕜) (μ : Measure G) : f ⋆ₘ[μ] (0 : G → 𝕜) = 0 := by
  ext x
  simp [mconvolution_def]

@[simp]
theorem smul_mconvolution (c : 𝕜) (f g : G → 𝕜) (μ : Measure G) :
    (c • f) ⋆ₘ[μ] g = c • (f ⋆ₘ[μ] g) := by
  ext x
  simp [mconvolution_def, mul_assoc, integral_const_mul]

@[simp]
theorem mconvolution_smul (c : 𝕜) (f g : G → 𝕜) (μ : Measure G) :
    f ⋆ₘ[μ] (c • g) = c • (f ⋆ₘ[μ] g) := by
  ext x
  simp [mconvolution_def, mul_left_comm _ c, integral_const_mul]

@[simp]
theorem neg_mconvolution (f g : G → 𝕜) (μ : Measure G) : (-f) ⋆ₘ[μ] g = -(f ⋆ₘ[μ] g) := by
  ext x
  simp [mconvolution_def, integral_neg]

@[simp]
theorem mconvolution_neg (f g : G → 𝕜) (μ : Measure G) : f ⋆ₘ[μ] (-g) = -(f ⋆ₘ[μ] g) := by
  ext x
  simp [mconvolution_def, integral_neg]

/-- The convolution with a constant function is the constant `(∫ f) * c`. -/
@[simp]
theorem mconvolution_const (f : G → 𝕜) (μ : Measure G) (c : 𝕜) :
    (f ⋆ₘ[μ] fun _ ↦ c) = fun _ ↦ (∫ y, f y ∂μ) * c := by
  ext x
  simp [mconvolution_def, integral_mul_const]

/-- Convolution is additive in the first factor at a point `x` where both integrands
`y ↦ f y * g (y⁻¹ * x)` and `y ↦ f' y * g (y⁻¹ * x)` are integrable. -/
theorem add_mconvolution_apply {x : G} (hf : Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ)
    (hf' : Integrable (fun y ↦ f' y * g (y⁻¹ * x)) μ) :
    ((f + f') ⋆ₘ[μ] g) x = (f ⋆ₘ[μ] g) x + (f' ⋆ₘ[μ] g) x := by
  simp only [mconvolution_def, Pi.add_apply, add_mul, integral_add hf hf']

/-- Convolution is additive in the second factor at a point `x` where both integrands
`y ↦ f y * g (y⁻¹ * x)` and `y ↦ f y * g' (y⁻¹ * x)` are integrable. -/
theorem mconvolution_add_apply {x : G} (hg : Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ)
    (hg' : Integrable (fun y ↦ f y * g' (y⁻¹ * x)) μ) :
    (f ⋆ₘ[μ] (g + g')) x = (f ⋆ₘ[μ] g) x + (f ⋆ₘ[μ] g') x := by
  simp only [mconvolution_def, Pi.add_apply, mul_add, integral_add hg hg']

/-- Convolution is subtractive in the first factor at a point `x` where both integrands
`y ↦ f y * g (y⁻¹ * x)` and `y ↦ f' y * g (y⁻¹ * x)` are integrable. -/
theorem sub_mconvolution_apply {x : G} (hf : Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ)
    (hf' : Integrable (fun y ↦ f' y * g (y⁻¹ * x)) μ) :
    ((f - f') ⋆ₘ[μ] g) x = (f ⋆ₘ[μ] g) x - (f' ⋆ₘ[μ] g) x := by
  simp only [mconvolution_def, Pi.sub_apply, sub_mul, integral_sub hf hf']

/-- Convolution is subtractive in the second factor at a point `x` where both integrands
`y ↦ f y * g (y⁻¹ * x)` and `y ↦ f y * g' (y⁻¹ * x)` are integrable. -/
theorem mconvolution_sub_apply {x : G} (hg : Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ)
    (hg' : Integrable (fun y ↦ f y * g' (y⁻¹ * x)) μ) :
    (f ⋆ₘ[μ] (g - g')) x = (f ⋆ₘ[μ] g) x - (f ⋆ₘ[μ] g') x := by
  simp only [mconvolution_def, Pi.sub_apply, mul_sub, integral_sub hg hg']

/-- Pointwise left-factor congruence of convolution under `μ`-a.e. equality. -/
theorem mconvolution_congr_ae_left (hf : f =ᵐ[μ] f') (x : G) :
    (f ⋆ₘ[μ] g) x = (f' ⋆ₘ[μ] g) x := by
  rw [mconvolution_def, mconvolution_def]
  exact integral_congr_ae (hf.mono fun y hy ↦ by dsimp only; rw [hy])

/-- The convolution of two real functions read in an `RCLike` field is their real convolution read
in that field. No integrability is needed. -/
theorem mconvolution_ofReal (f g : G → ℝ) (μ : Measure G) :
    (fun y ↦ (f y : 𝕜)) ⋆ₘ[μ] (fun y ↦ (g y : 𝕜)) = fun x ↦ (((f ⋆ₘ[μ] g) x : ℝ) : 𝕜) := by
  ext x
  simp only [mconvolution_def, ← RCLike.ofReal_mul, integral_ofReal]

/-- Convolving with a function cut off to a null-measurable set `A` as first factor is convolving
against the restriction of the measure to `A`. When `μ A` is finite, this reduces convolution by
`A.indicator f` with respect to an arbitrary `μ` to convolution with respect to a finite measure. -/
theorem indicator_mconvolution {A : Set G} (hA : NullMeasurableSet A μ) (f g : G → 𝕜) :
    A.indicator f ⋆ₘ[μ] g = f ⋆ₘ[μ.restrict A] g := by
  ext x
  rw [mconvolution_def, mconvolution_def, ← integral_indicator₀ hA]
  exact integral_congr_ae (.of_forall fun y ↦
    (Set.indicator_mul_left A f fun y ↦ g (y⁻¹ * x)).symm)

end Def

/-- Convolution commutes with right translation of the second factor:
`(f ⋆ₘ[μ] g) (y * x) = (f ⋆ₘ[μ] g (· * x)) y`. No invariance of `μ` is needed. -/
theorem mconvolution_comp_mul_right [Semigroup G] [Inv G] {f g : G → 𝕜} {μ : Measure G} (x : G) :
    (fun y ↦ (f ⋆ₘ[μ] g) (y * x)) = f ⋆ₘ[μ] fun y ↦ g (y * x) := by
  ext y
  simp [mconvolution_def, mul_assoc]

section Group

variable [Group G] {f f' g g' h : G → 𝕜} {μ ν : Measure G}

/-- Convolution commutes with left translation of the first factor:
`(f ⋆ₘ[μ] g) (x * y) = (f (x * ·) ⋆ₘ[μ] g) y` for a left-invariant measure. -/
theorem mconvolution_comp_mul_left [MeasurableMul G] [μ.IsMulLeftInvariant] (x : G) :
    (fun y ↦ (f ⋆ₘ[μ] g) (x * y)) = (fun y ↦ f (x * y)) ⋆ₘ[μ] g := by
  ext y
  simp only [mconvolution_def]
  rw [← integral_mul_left_eq_self (fun z ↦ f z * g (z⁻¹ * (x * y))) x]
  simp [mul_assoc]

/-- Inverting the point at which a convolution is evaluated exchanges its factors and inverts
both of them: `(f ⋆ₘ[μ] g) x⁻¹ = ((fun y ↦ g y⁻¹) ⋆ₘ[μ] fun y ↦ f y⁻¹) x` for a left-invariant
measure. -/
theorem mconvolution_apply_inv [MeasurableMul G] [μ.IsMulLeftInvariant] (f g : G → 𝕜) (x : G) :
    (f ⋆ₘ[μ] g) x⁻¹ = ((fun y ↦ g y⁻¹) ⋆ₘ[μ] fun y ↦ f y⁻¹) x := by
  rw [mconvolution_def, mconvolution_def,
    ← integral_mul_left_eq_self (fun y ↦ g y⁻¹ * f (y⁻¹ * x)⁻¹) x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [mul_inv_rev, inv_inv, inv_mul_cancel_left, mul_comm (f y)]

/-- Convolving a constant function `c` with `g` gives the constant `c * ∫ y, g y⁻¹ ∂μ`, for a
left-invariant measure. -/
theorem const_mconvolution [MeasurableMul G] [μ.IsMulLeftInvariant] (c : 𝕜) (g : G → 𝕜) :
    ((fun _ ↦ c) ⋆ₘ[μ] g) = fun _ ↦ c * ∫ y, g y⁻¹ ∂μ := by
  ext x
  rw [mconvolution_def, integral_const_mul, ← integral_mul_left_eq_self (fun y ↦ g (y⁻¹ * x)) x]
  simp

/-- Convolving a constant function `c` with `g` gives the constant `c * ∫ g`, for a measure
invariant under left translation and inversion. -/
@[simp]
theorem const_mconvolution_of_isInvInvariant [MeasurableMul G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (c : 𝕜) (g : G → 𝕜) :
    ((fun _ ↦ c) ⋆ₘ[μ] g) = fun _ ↦ c * ∫ y, g y ∂μ := by
  rw [const_mconvolution, integral_inv_eq_self g μ]

/-- **A class function is central for convolution**: `k ⋆ₘ[μ] f = f ⋆ₘ[μ] k` for every `f` when `k`
is constant on conjugacy classes and `μ` is invariant under left translation and inversion. -/
theorem mconvolution_comm_of_forall_conj [MeasurableMul G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {k : G → 𝕜} (hk : ∀ g h, k (h * g * h⁻¹) = k g)
    (f : G → 𝕜) : k ⋆ₘ[μ] f = f ⋆ₘ[μ] k := by
  ext x
  rw [mconvolution_def, mconvolution_def, ← integral_inv_eq_self (fun z ↦ f z * k (z⁻¹ * x)),
    ← integral_mul_left_eq_self (fun z ↦ f z⁻¹ * k (z⁻¹⁻¹ * x)) x⁻¹]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  -- The arguments of `k` on the two sides are conjugate by `x⁻¹`.
  have h : k (x⁻¹ * z * x) = k z := by simpa only [inv_inv] using hk z x⁻¹
  simp only [mul_inv_rev, inv_inv, h, mul_comm (k z)]

open scoped Pointwise in
/-- The convolution `f ⋆ₘ[μ] g` vanishes off the pointwise product `support f * support g`. -/
theorem support_mconvolution_subset (f g : G → 𝕜) (μ : Measure G) :
    Function.support (f ⋆ₘ[μ] g) ⊆ Function.support f * Function.support g := by
  rw [show f ⋆ₘ[μ] g = fun x ↦ ∫ y, f y * g (y⁻¹ * x) ∂μ from funext mconvolution_def]
  exact TauCeti.support_integral_subset_mul μ fun _ _ h ↦
    ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩

open scoped Pointwise in
/-- The integrand `y ↦ 1_A y * 1_B (y⁻¹ * x)` of the convolution of the indicators of `A` and `B`
at `x` is the indicator of `A ∩ x • B⁻¹`, the set of `a ∈ A` with `a⁻¹ * x ∈ B`. -/
theorem _root_.Set.indicator_one_mul_indicator_one_inv_mul {M₀ : Type*} [MulZeroOneClass M₀]
    (A B : Set G) (x : G) :
    (fun y ↦ A.indicator (1 : G → M₀) y * B.indicator 1 (y⁻¹ * x)) =
      (A ∩ x • B⁻¹).indicator 1 := by
  ext y
  rw [Set.inter_indicator_one, Pi.mul_apply]
  congr 1
  exact Set.indicator_const_eq_indicator_const (by simp [Set.mem_smul_set_iff_inv_smul_mem])

/-- Convolution on the opposite group `Gᵐᵒᵖ` with respect to `μ.map MulOpposite.op` reverses the
factors: `((g ∘ unop) ⋆ₘ[μ.map op] (f ∘ unop)) (op y) = (f ⋆ₘ[μ] g) y`. -/
theorem mconvolution_map_op_apply [MeasurableMul G] [MeasurableInv G] [μ.IsMulLeftInvariant]
    [μ.IsInvInvariant] (f g : G → 𝕜) (y : G) :
    ((g ∘ MulOpposite.unop) ⋆ₘ[μ.map MulOpposite.op] (f ∘ MulOpposite.unop)) (MulOpposite.op y) =
      (f ⋆ₘ[μ] g) y := by
  have he : MeasurableEmbedding (MulOpposite.op : G → Gᵐᵒᵖ) := measurableEmbedding_mul_op
  rw [mconvolution_def, mconvolution_def, he.integral_map]
  symm
  rw [← integral_div_left_eq_self (fun z ↦ f z * g (z⁻¹ * y)) μ y]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [Function.comp_apply, div_eq_mul_inv, mul_inv_rev, inv_inv, ← MulOpposite.op_inv,
    ← MulOpposite.op_mul, MulOpposite.unop_op]
  rw [inv_mul_cancel_right u y, mul_comm (f (y * u⁻¹)) (g u)]

variable [SFinite μ] [SFinite ν]

/-- **The transfer identity.** For the pairing `(u, v) ↦ ∫ u * v`, the operator
`f ↦ f ⋆ₘ[ν] g` is the transpose of `h ↦ h ⋆ₘ[μ] g'`, where `g' y = g y⁻¹`:
`∫ (f ⋆ₘ[ν] g) * h ∂μ = ∫ f * (h ⋆ₘ[μ] g') ∂ν`, whenever the integrand
`(x, y) ↦ f y * g (y⁻¹ * x) * h x` is integrable on `G × G`. This integrability is needed: on
`ℤ` with the counting measure, for `f` and `h` the indicator of `ℕ` and `g = δ₀ - δ₁`, the left
side is `1` and the right side is `0`. -/
theorem integral_mconvolution_mul
    (hfgh : Integrable (fun p : G × G ↦ f p.2 * g (p.2⁻¹ * p.1) * h p.1) (μ.prod ν)) :
    ∫ x, (f ⋆ₘ[ν] g) x * h x ∂μ = ∫ y, f y * (h ⋆ₘ[μ] fun z ↦ g z⁻¹) y ∂ν := by
  simp only [mconvolution_def, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap hfgh]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [mul_inv_rev, inv_inv]
  ring

variable [MeasurableMul₂ G] [MeasurableInv G] [μ.IsMulLeftInvariant]

/-- The lower-integral identity for a convolution of almost everywhere measurable extended
nonnegative functions:
`∫⁻ x, (u ⋆ₘₗ[ν] v) x ∂μ = (∫⁻ y, u y ∂ν) * ∫⁻ x, v x ∂μ` for an s-finite left-invariant `μ`
and an s-finite `ν`. -/
@[to_additive /-- The lower-integral identity for an additive convolution of almost everywhere
measurable extended nonnegative functions:
`∫⁻ x, (u ⋆ₗ[ν] v) x ∂μ = (∫⁻ y, u y ∂ν) * ∫⁻ x, v x ∂μ` for an s-finite left-invariant `μ`
and an s-finite `ν`. -/]
theorem lintegral_mlconvolution {u v : G → ℝ≥0∞} (hu : AEMeasurable u ν)
    (hv : AEMeasurable v μ) :
    ∫⁻ x, (u ⋆ₘₗ[ν] v) x ∂μ = (∫⁻ y, u y ∂ν) * ∫⁻ x, v x ∂μ := by
  -- The shear `(x, y) ↦ (y, y⁻¹ * x)` turns the double integral into one over a product.
  have hshear := measurePreserving_prod_inv_mul_swap μ ν
  have huv : AEMeasurable (fun z : G × G ↦ u z.1 * v z.2) (ν.prod μ) :=
    (hu.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).mul
      (hv.comp_quasiMeasurePreserving quasiMeasurePreserving_snd)
  simp_rw [mlconvolution_def]
  rw [lintegral_lintegral (f := fun x y ↦ u y * v (y⁻¹ * x))
    (huv.comp_quasiMeasurePreserving hshear.quasiMeasurePreserving), ← lintegral_prod_mul hu hv]
  exact hshear.lintegral_comp' huv

/-- The integrand `(x, y) ↦ f y * g (y⁻¹ * x)` of a convolution of almost everywhere strongly
measurable functions is almost everywhere strongly measurable on `G × G`. -/
theorem AEStronglyMeasurable.mconvolution_integrand (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun p : G × G ↦ f p.2 * g (p.2⁻¹ * p.1)) (μ.prod ν) :=
  (hf.comp_quasiMeasurePreserving quasiMeasurePreserving_snd).mul
    (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_mul_swap μ ν))

/-- The convolution of almost everywhere strongly measurable functions is almost everywhere
strongly measurable. -/
protected theorem AEStronglyMeasurable.mconvolution (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g μ) : AEStronglyMeasurable (f ⋆ₘ[ν] g) μ := by
  have h := (hf.mconvolution_integrand hg).integral_prod_right'
  simp only [← mconvolution_def] at h
  exact h

/-- Almost everywhere equal factors have almost everywhere equal convolutions. -/
theorem mconvolution_congr_ae (hf : f =ᵐ[ν] f') (hg : g =ᵐ[μ] g') :
    f ⋆ₘ[ν] g =ᵐ[μ] f' ⋆ₘ[ν] g' := by
  have h : ∀ᵐ p ∂μ.prod ν, f p.2 * g (p.2⁻¹ * p.1) = f' p.2 * g' (p.2⁻¹ * p.1) := by
    filter_upwards [quasiMeasurePreserving_snd.ae hf,
      (quasiMeasurePreserving_inv_mul_swap μ ν).ae hg] with p hfp hgp
    rw [hfp, hgp]
  filter_upwards [ae_ae_of_ae_prod h] with x hx
  simp only [mconvolution_def]
  exact integral_congr_ae hx

omit [SFinite ν] in
/-- Pointwise right-factor congruence of convolution under `μ`-a.e. equality. Requires only left
invariance and `s`-finiteness of `μ`. -/
theorem mconvolution_congr_ae_right (hg : g =ᵐ[μ] g') (x : G) :
    (f ⋆ₘ[μ] g) x = (f ⋆ₘ[μ] g') x := by
  have hqmp : QuasiMeasurePreserving (fun y : G ↦ y⁻¹ * x) μ μ := by
    simpa only [Function.comp_def, mul_inv_rev, inv_inv] using
      (quasiMeasurePreserving_inv μ).comp (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving
  rw [mconvolution_def, mconvolution_def]
  exact integral_congr_ae ((hqmp.ae hg).mono fun y hy ↦ by dsimp only; rw [hy])

omit [MeasurableInv G] in
/-- If `a` is integrable on `S` and `e` is integrable on `G` for a left invariant measure, then for
every measurable `φ : S → G` the shear integrand `(s, x) ↦ a s * e (φ s * x)` is integrable on
`S × G`: it is `(s, x) ↦ a s * e x` composed with the measure-preserving shear
`(s, x) ↦ (s, φ s * x)`. -/
theorem Integrable.mul_comp_mul_prod {S A : Type*} [MeasurableSpace S] [NormedRing A]
    {ρ : Measure S} [SFinite ρ] {φ : S → G} (hφ : Measurable φ) {a : S → A}
    (ha : Integrable a ρ) {e : G → A} (he : Integrable e μ) :
    Integrable (fun p : S × G ↦ a p.1 * e (φ p.1 * p.2)) (ρ.prod μ) := by
  have h_shear : MeasurePreserving (fun p : S × G ↦ (p.1, φ p.1 * p.2)) (ρ.prod μ) (ρ.prod μ) :=
    (MeasurePreserving.id ρ).skew_product (g := fun (s : S) (x : G) ↦ φ s * x)
      ((hφ.comp measurable_fst).mul measurable_snd)
      (.of_forall fun s ↦ map_mul_left_eq_self μ (φ s))
  exact h_shear.integrable_comp_of_integrable (ha.mul_prod he)

/-- The integrand `(x, y) ↦ f y * g (y⁻¹ * x)` of a convolution of integrable functions is
integrable on `G × G`: it is the shear integrand `(y, x) ↦ f y * g (y⁻¹ * x)` of
`Integrable.mul_comp_mul_prod` with the factors swapped. -/
theorem Integrable.mconvolution_integrand (hf : Integrable f ν) (hg : Integrable g μ) :
    Integrable (fun p : G × G ↦ f p.2 * g (p.2⁻¹ * p.1)) (μ.prod ν) :=
  (hf.mul_comp_mul_prod measurable_inv hg).swap

/-- The convolution of integrable functions is integrable. -/
protected theorem Integrable.mconvolution (hf : Integrable f ν) (hg : Integrable g μ) :
    Integrable (f ⋆ₘ[ν] g) μ := by
  have h := (hf.mconvolution_integrand hg).integral_prod_left
  simp only [← mconvolution_def] at h
  exact h

/-- The integrand of the transfer identity `MeasureTheory.integral_mconvolution_mul` is integrable
when `f` and `g` are integrable and `h` is almost everywhere strongly measurable and essentially
bounded by `C`. -/
theorem Integrable.mconvolution_integrand_mul (hf : Integrable f ν) (hg : Integrable g μ)
    (hh : AEStronglyMeasurable h μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖h x‖ ≤ C) :
    Integrable (fun p : G × G ↦ f p.2 * g (p.2⁻¹ * p.1) * h p.1) (μ.prod ν) :=
  (hf.mconvolution_integrand hg).mul_bdd
    (hh.comp_quasiMeasurePreserving quasiMeasurePreserving_fst) (quasiMeasurePreserving_fst.ae hC)

/-- The integral of a convolution of integrable functions is the product of their integrals. -/
theorem integral_mconvolution (hf : Integrable f ν) (hg : Integrable g μ) :
    ∫ x, (f ⋆ₘ[ν] g) x ∂μ = (∫ y, f y ∂ν) * ∫ x, g x ∂μ := by
  have hshear := measurePreserving_prod_inv_mul_swap μ ν
  have hfg : AEStronglyMeasurable (fun p : G × G ↦ f p.1 * g p.2)
      ((μ.prod ν).map fun p ↦ (p.2, p.2⁻¹ * p.1)) := by
    rw [hshear.map_eq]
    exact (hf.mul_prod hg).aestronglyMeasurable
  simp only [mconvolution_def]
  rw [integral_integral (hf.mconvolution_integrand hg), ← integral_prod_mul, ← hshear.map_eq,
    integral_map hshear.aemeasurable hfg]

/-- Pointwise associativity of convolution: for an s-finite measure `ν` on the first factor and
a left-invariant s-finite measure `μ` on the second, under integrability of the triple product
`(y, z) ↦ f y * g z * h ((y * z)⁻¹ * x)` on `ν.prod μ`, the two parenthesizations of
`f ⋆ₘ[ν] g ⋆ₘ[μ] h` agree at `x`. The proof adapts Mathlib's
`MeasureTheory.convolution_assoc'` to left-translate convolution on a possibly noncommutative
group. -/
theorem mconvolution_assoc_apply {x : G}
    (hint : Integrable (fun p : G × G ↦ f p.1 * g p.2 * h ((p.1 * p.2)⁻¹ * x)) (ν.prod μ)) :
    ((f ⋆ₘ[ν] g) ⋆ₘ[μ] h) x = (f ⋆ₘ[ν] (g ⋆ₘ[μ] h)) x := by
  have hT : MeasurePreserving (fun p : G × G ↦ (p.2, p.2⁻¹ * p.1)) (μ.prod ν) (ν.prod μ) :=
    measurePreserving_prod_inv_mul_swap μ ν
  have hFG : Integrable (Function.uncurry fun y z ↦ f z * g (z⁻¹ * y) * h (y⁻¹ * x))
      (μ.prod ν) := by
    have h := hT.integrable_comp_of_integrable hint
    refine h.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply, Function.uncurry]
    have hx : (p.2 * (p.2⁻¹ * p.1))⁻¹ * x = p.1⁻¹ * x := by group
    simp only [hx]
  calc ((f ⋆ₘ[ν] g) ⋆ₘ[μ] h) x
      = ∫ y, (∫ z, f z * g (z⁻¹ * y) ∂ν) * h (y⁻¹ * x) ∂μ := by
        simp only [mconvolution_def]
    _ = ∫ y, ∫ z, f z * g (z⁻¹ * y) * h (y⁻¹ * x) ∂ν ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [integral_mul_const]
    _ = ∫ z, ∫ y, f z * g (z⁻¹ * y) * h (y⁻¹ * x) ∂μ ∂ν := by
        rw [integral_integral_swap hFG]
    _ = ∫ z, f z * (g ⋆ₘ[μ] h) (z⁻¹ * x) ∂ν := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [congrFun (mconvolution_comp_mul_left (f := g) (g := h) (μ := μ) z⁻¹) x,
          mconvolution_def, ← integral_const_mul]
        simp only [mul_assoc]
    _ = (f ⋆ₘ[ν] (g ⋆ₘ[μ] h)) x := by
        simp only [mconvolution_def]

/-- Associativity of convolution for integrable functions, almost everywhere with respect to a
left-invariant s-finite measure `μ` on the outer factor and an arbitrary s-finite measure `ν` on
the inner factor. -/
theorem mconvolution_assoc (hf : Integrable f ν) (hg : Integrable g μ) (hh : Integrable h μ) :
    (f ⋆ₘ[ν] g) ⋆ₘ[μ] h =ᵐ[μ] f ⋆ₘ[ν] (g ⋆ₘ[μ] h) := by
  have hcomp : Integrable (fun q : (G × G) × G ↦
      f q.1.1 * g q.1.2 * h ((q.1.1 * q.1.2)⁻¹ * q.2)) ((ν.prod μ).prod μ) :=
    (hf.mul_prod hg).mul_comp_mul_prod (φ := fun p : G × G ↦ (p.1 * p.2)⁻¹) (by fun_prop) hh
  filter_upwards [hcomp.swap.prod_right_ae] with x hx
  exact mconvolution_assoc_apply (f := f) (g := g) (h := h) (x := x) hx

end Group

section IsTopologicalGroup

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [OpensMeasurableSpace G]
  [MeasurableMul G] {f g h : G → 𝕜} {μ ν : Measure G}

/-- **Integrating against a convolution**: for continuous compactly supported `f` and `g` and a
continuous function `F` with values in a normed space,
`∫ x, (f ⋆ₘ[ν] g) x • F x ∂μ = ∫ z, f z • ∫ y, g y • F (z * y) ∂μ ∂ν`. The measures are finite on
compact sets, and `μ` is left invariant. -/
theorem integral_mconvolution_smul_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsFiniteMeasureOnCompacts ν]
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] (hf : Continuous f)
    (h'f : HasCompactSupport f) (hg : Continuous g) (h'g : HasCompactSupport g) {F : G → E}
    (hF : Continuous F) :
    ∫ x, (f ⋆ₘ[ν] g) x • F x ∂μ = ∫ z, f z • ∫ y, g y • F (z * y) ∂μ ∂ν := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  have hc : Continuous (Function.uncurry fun x z : G ↦ (f z * g (z⁻¹ * x)) • F x) := by
    fun_prop
  have hs : HasCompactSupport (Function.uncurry fun x z : G ↦ (f z * g (z⁻¹ * x)) • F x) :=
    TauCeti.hasCompactSupport_uncurry_of_inv_mul_mem h'f h'g fun _ _ hne ↦
      TauCeti.mem_tsupport_and_inv_mul_mem_tsupport hne (by intro h0; simp [h0])
        (by intro h0; simp [h0])
  calc ∫ x, (f ⋆ₘ[ν] g) x • F x ∂μ = ∫ x, ∫ z, (f z * g (z⁻¹ * x)) • F x ∂ν ∂μ := by
        simp_rw [mconvolution_def, ← integral_smul_const]
    _ = ∫ z, ∫ x, (f z * g (z⁻¹ * x)) • F x ∂μ ∂ν :=
      integral_integral_swap_of_hasCompactSupport hc hs
    _ = ∫ z, f z • ∫ y, g y • F (z * y) ∂μ ∂ν := by
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      -- Substitute `x = z * y` in the inner integral.
      simpa only [inv_mul_cancel_left, mul_smul, integral_smul] using
        (integral_mul_left_eq_self (μ := μ) (fun x ↦ (f z * g (z⁻¹ * x)) • F x) z).symm

/-- Pointwise associativity of convolution for continuous compactly supported `f` and `g` and
continuous `h` on a topological group, for a measure `ν` finite on compact sets and a
left-invariant measure `μ` finite on compact sets: the two parenthesizations of
`f ⋆ₘ[ν] g ⋆ₘ[μ] h` agree at every `x`. Unlike `MeasureTheory.mconvolution_assoc_apply`, no
σ-finiteness or integrability is assumed, and of the measurability of the group operations only
`MeasurableMul G` is required, not `MeasurableMul₂ G` or `MeasurableInv G`. -/
theorem mconvolution_assoc_apply_of_hasCompactSupport [IsFiniteMeasureOnCompacts ν]
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] (hf : Continuous f)
    (h'f : HasCompactSupport f) (hg : Continuous g) (h'g : HasCompactSupport g)
    (hh : Continuous h) (x : G) :
    ((f ⋆ₘ[ν] g) ⋆ₘ[μ] h) x = (f ⋆ₘ[ν] (g ⋆ₘ[μ] h)) x := by
  -- This is the integral of `F z = h (z⁻¹ * x)` against `f ⋆ₘ[ν] g`.
  simpa only [mconvolution_def, smul_eq_mul, mul_inv_rev, mul_assoc] using
    integral_mconvolution_smul_of_hasCompactSupport (μ := μ) (ν := ν) hf h'f hg h'g
      (F := fun z ↦ h (z⁻¹ * x)) (by fun_prop)

end IsTopologicalGroup

end MeasureTheory
