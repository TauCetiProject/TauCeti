/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Geometry.Manifold.Notation
public import TauCeti.Analysis.Asymptotics.MvPolynomial
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Restriction of a function on the upper half-plane to the imaginary axis

The Mellin transform computing the completed L-function of a modular form integrates the
form along the positive imaginary axis: Mathlib's `CuspForm.Λ_eq_mellin` reads
`Λ hk f = mellin (fun t ↦ f (ofComplex (I * t)))` for a cusp form. This file names that
restriction,
`resToImagAxis F t = F (i t)` for `t > 0` (and `0` otherwise, since `i t ∈ ℍ` fails for
`t ≤ 0`), for an arbitrary `F : ℍ → ℂ`.

The three predicates `RealOnImagAxis`, `PosOnImagAxis` and `EventuallyPosOnImagAxis` record
that the restriction is real-valued, real and positive, or real and eventually positive along
`atTop`. `RealOnImagAxis` is closed under constants, negation, addition, subtraction,
multiplication, multiplication by a real scalar, and natural powers; the two positivity
predicates are closed under the operations that preserve strict positivity —
positive constants, addition, multiplication, multiplication by a positive real scalar, and
natural powers — but not under negation or subtraction. The closure lemmas are tagged
`@[fun_prop]`, except `PosOnImagAxis.const` and `EventuallyPosOnImagAxis.const`, whose
constant is not determined by the goal.

## Main definitions

* `UpperHalfPlane.resToImagAxis`: the restriction `t ↦ F (i t)`, extended by `0` on `t ≤ 0`.
* `UpperHalfPlane.RealOnImagAxis`, `PosOnImagAxis`, `EventuallyPosOnImagAxis`: the restriction
  is real-valued, positive, or eventually positive along `atTop`.

## Main results

* `UpperHalfPlane.resToImagAxis_of_pos`, `resToImagAxis_of_nonpos`: the characteristic
  equations of the restriction.
* `UpperHalfPlane.eq_of_resToImagAxis_eq`: the restriction determines a holomorphic function.
* `UpperHalfPlane.resToImagAxis_zero`, `_add`, `_neg`, `_sub`, `_mul`, `_smul`: the
  restriction commutes with the pointwise operations, unconditionally.
* `UpperHalfPlane.differentiableAt_resToImagAxis`: the restriction is real-differentiable at
  `t > 0` when `F ∘ ofComplex` is, and `differentiableAt_resToImagAxis_of_mDiffAt`: the same
  from manifold differentiability at the corresponding point.
* `UpperHalfPlane.tendsto_ofComplex_add_mul_I_atTop_atImInfty`: `x + i t → i∞` as `t → ∞`, and
  its case `x = 0`, `UpperHalfPlane.tendsto_ofComplex_I_mul_atTop_atImInfty`.
* `UpperHalfPlane.smul_ofComplex_neg_div_add_mul_I`: for a matrix `σ = [a, b; c, d]` of
  determinant one with `c ≠ 0`, and `y > 0`, `σ (-d / c + i / (c ^ 2 y)) = a / c + i y`, and
  `UpperHalfPlane.tendsto_ofComplex_neg_div_add_mul_I_atImInfty`: this preimage tends to `i∞` as
  `y → 0⁺`.
* `Asymptotics.IsBigO.resToImagAxis`: an asymptotic bound at `i∞` restricts to a bound on the
  imaginary axis at `+∞`.
* `UpperHalfPlane.isBigO_aeval_num_denom`: along the imaginary axis, a polynomial in the
  numerator and denominator of a Möbius transformation grows at most polynomially.

## Provenance

Ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/Modularforms/ResToImagAxis.lean`, Chris Birkbeck,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>), with the
`Function.resToImagAxis` dot-notation alias dropped in favour of the single definition, the
repeated unfolding replaced by `resToImagAxis_of_pos`, and eventual positivity phrased with
the `atTop` filter. The slash-action behaviour of the restriction, the one modular-forms
statement of the source file, lives in
`TauCeti/NumberTheory/ModularForms/ResToImagAxis.lean`.
-/

public section

open Complex Filter Topology

open scoped Manifold MatrixGroups

namespace UpperHalfPlane

/-- The restriction of `F : ℍ → ℂ` to the positive imaginary axis, `t ↦ F (i t)`. Since
`i t` lies in `ℍ` only for `t > 0`, the restriction is extended by `0` on `t ≤ 0`. -/
noncomputable def resToImagAxis (F : ℍ → ℂ) : ℝ → ℂ :=
  fun t ↦ if ht : 0 < t then F ⟨Complex.I * t, by simpa using ht⟩ else 0

/-- The characteristic equation of `resToImagAxis` on its domain of interest. -/
@[simp]
theorem resToImagAxis_of_pos (F : ℍ → ℂ) {t : ℝ} (ht : 0 < t) :
    resToImagAxis F t = F ⟨Complex.I * t, by simpa using ht⟩ := dite_eq_left ht

/-- Off the positive axis the restriction is `0` by convention. -/
@[simp]
theorem resToImagAxis_of_nonpos (F : ℍ → ℂ) {t : ℝ} (ht : t ≤ 0) :
    resToImagAxis F t = 0 := dite_eq_right (not_lt.mpr ht)

/-- Holomorphic functions on the upper half-plane are determined by their restriction to the
positive imaginary axis. -/
theorem eq_of_resToImagAxis_eq {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (h : resToImagAxis f = resToImagAxis g) : f = g := by
  let axis (t : Set.Ioi (0 : ℝ)) : ℍ :=
    ⟨Complex.I * (t : ℝ), by simpa only [I_mul_im, ofReal_re, Set.mem_Ioi] using t.property⟩
  have hcont : Continuous axis := continuous_induced_rng.mpr (by dsimp [axis]; fun_prop)
  have hinj : Function.Injective axis := fun _ _ he ↦
    Subtype.ext (by simpa [axis, im] using congrArg im he)
  let one : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  have ht : Tendsto axis (𝓝[≠] one) (𝓝[≠] (axis one)) :=
    hcont.continuousWithinAt.tendsto_nhdsWithin fun _ ht ↦ hinj.ne ht
  refine sub_eq_zero.mp (eq_zero_of_frequently (hf.sub hg) (ht.frequently ?_))
  apply (Eventually.of_forall fun t ↦ ?_).frequently
  exact sub_eq_zero.mpr (by simpa [axis, resToImagAxis_of_pos _ t.property] using congrFun h t)

/-! ### The restriction commutes with the pointwise operations

Each identity is unconditional in `t`: off the positive axis both sides are `0`.
-/

/-- The restriction of `0` is `0`. -/
@[simp]
theorem resToImagAxis_zero : resToImagAxis 0 = 0 := by
  funext t
  rcases le_or_gt t 0 with ht | ht <;> simp [resToImagAxis_of_pos, resToImagAxis_of_nonpos, ht]

/-- The restriction commutes with negation. -/
@[simp]
theorem resToImagAxis_neg (F : ℍ → ℂ) : resToImagAxis (-F) = -resToImagAxis F := by
  funext t
  rcases le_or_gt t 0 with ht | ht <;> simp [resToImagAxis_of_pos, resToImagAxis_of_nonpos, ht]

/-- The restriction commutes with addition. -/
@[simp]
theorem resToImagAxis_add (F G : ℍ → ℂ) :
    resToImagAxis (F + G) = resToImagAxis F + resToImagAxis G := by
  funext t
  rcases le_or_gt t 0 with ht | ht <;> simp [resToImagAxis_of_pos, resToImagAxis_of_nonpos, ht]

/-- The restriction commutes with subtraction. -/
@[simp]
theorem resToImagAxis_sub (F G : ℍ → ℂ) :
    resToImagAxis (F - G) = resToImagAxis F - resToImagAxis G := by
  funext t
  rcases le_or_gt t 0 with ht | ht <;> simp [resToImagAxis_of_pos, resToImagAxis_of_nonpos, ht]

/-- The restriction commutes with pointwise multiplication. -/
@[simp]
theorem resToImagAxis_mul (F G : ℍ → ℂ) :
    resToImagAxis (F * G) = resToImagAxis F * resToImagAxis G := by
  funext t
  rcases le_or_gt t 0 with ht | ht <;> simp [resToImagAxis_of_pos, resToImagAxis_of_nonpos, ht]

/-- The restriction commutes with scalar multiplication, by any scalar acting on `ℂ` and
fixing `0` (in particular complex, real and rational scalars). The scalar generality follows
Mathlib's `Set.indicator_const_smul` and `Function.extend_smul`. -/
@[simp]
theorem resToImagAxis_smul {α : Type*} [SMulZeroClass α ℂ] (c : α) (F : ℍ → ℂ) :
    resToImagAxis (c • F) = c • resToImagAxis F := by
  funext t
  rcases le_or_gt t 0 with ht | ht <;> simp [resToImagAxis_of_pos, resToImagAxis_of_nonpos, ht]

/-! ### Behaviour at `i∞` -/

/-- For `t > 0`, the point `x + i t` of `ℍ` has coercion `x + i t`. -/
theorem coe_ofComplex_add_mul_I {x t : ℝ} (ht : 0 < t) :
    (ofComplex (x + t * Complex.I) : ℂ) = x + t * Complex.I := by
  rw [ofComplex_apply_of_im_pos (by simpa using ht), coe_mk]

/-- For `t > 0`, the point `x + i t` of `ℍ` has imaginary part `t`. -/
theorem im_ofComplex_add_mul_I {x t : ℝ} (ht : 0 < t) :
    (ofComplex (x + t * Complex.I)).im = t := by
  simp [← coe_im, coe_ofComplex_add_mul_I ht]

/-- Along a vertical line, `x + i t` tends to `i∞` as `t → ∞`. -/
theorem tendsto_ofComplex_add_mul_I_atTop_atImInfty (x : ℝ) :
    Tendsto (fun t : ℝ ↦ ofComplex (x + t * Complex.I)) atTop atImInfty :=
  tendsto_comap_im_ofComplex.comp <| tendsto_comap_iff.mpr <| tendsto_id.congr fun t ↦ by simp

section RadialApproach

variable {R : Type*} [CommRing R] [Algebra R ℝ] {σ : SL(2, R)}

/-- For `σ = [a, b; c, d]` with `c ≠ 0`, the point `a / c + i y` above the cusp `σ ∞` is the image
under `σ` of `-d / c + i / (c ^ 2 y)`. -/
theorem smul_ofComplex_neg_div_add_mul_I (hc : algebraMap R ℝ (σ 1 0) ≠ 0) {y : ℝ} (hy : 0 < y) :
    σ • ofComplex ((-(algebraMap R ℝ (σ 1 1) / algebraMap R ℝ (σ 1 0)) : ℝ) +
        ((algebraMap R ℝ (σ 1 0) ^ 2 * y)⁻¹ : ℝ) * Complex.I) =
      ofComplex ((algebraMap R ℝ (σ 0 0) / algebraMap R ℝ (σ 1 0) : ℝ) + y * Complex.I) := by
  have hdet : (algebraMap R ℝ (σ 0 0) * algebraMap R ℝ (σ 1 1) -
      algebraMap R ℝ (σ 0 1) * algebraMap R ℝ (σ 1 0) : ℂ) = 1 := by
    have h := congrArg (algebraMap R ℝ) σ.det_coe
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_one] at h
    exact_mod_cast h
  have hc' : (algebraMap R ℝ (σ 1 0) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  ext1
  rw [coe_specialLinearGroup_apply, coe_ofComplex_add_mul_I (by positivity),
    coe_ofComplex_add_mul_I hy]
  push_cast
  field_simp
  linear_combination (-(algebraMap R ℝ (σ 1 0) * y) : ℂ) * hdet -
    (algebraMap R ℝ (σ 1 0) * y : ℂ) * Complex.I_sq

/-- As `y → 0⁺`, the preimage `-d / c + i / (c ^ 2 y)` under `σ = [a, b; c, d]` of the point
`a / c + i y` tends to `i∞`. -/
theorem tendsto_ofComplex_neg_div_add_mul_I_atImInfty (hc : algebraMap R ℝ (σ 1 0) ≠ 0) :
    Tendsto (fun y : ℝ ↦ ofComplex ((-(algebraMap R ℝ (σ 1 1) / algebraMap R ℝ (σ 1 0)) : ℝ) +
      ((algebraMap R ℝ (σ 1 0) ^ 2 * y)⁻¹ : ℝ) * Complex.I)) (𝓝[>] 0) atImInfty :=
  (tendsto_ofComplex_add_mul_I_atTop_atImInfty _).comp <| by
    simpa only [mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr (sq_pos_of_ne_zero hc))

end RadialApproach

/-- Along the imaginary axis, `i t` tends to `i∞` as `t → ∞`. -/
theorem tendsto_ofComplex_I_mul_atTop_atImInfty :
    Tendsto (fun t : ℝ ↦ ofComplex (Complex.I * t)) atTop atImInfty := by
  simpa [mul_comm] using tendsto_ofComplex_add_mul_I_atTop_atImInfty 0

/-- **An asymptotic bound at `i∞` restricts to the imaginary axis**: if `F = O(G)` along
`atImInfty`, then `resToImagAxis F = O(t ↦ G (i t))` along `atTop`. -/
theorem _root_.Asymptotics.IsBigO.resToImagAxis {E : Type*} [Norm E] {F : ℍ → ℂ} {G : ℍ → E}
    (h : F =O[atImInfty] G) :
    resToImagAxis F =O[atTop] fun t ↦ G (ofComplex (Complex.I * t)) := by
  refine (h.comp_tendsto tendsto_ofComplex_I_mul_atTop_atImInfty).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Function.comp_apply, resToImagAxis_of_pos _ ht,
    ofComplex_apply_of_im_pos (by simpa using ht)]

open Asymptotics in
/-- Along the imaginary axis, a polynomial `P` in the numerator `a i t + b` and denominator
`c i t + d` of the Möbius transformation of a real matrix grows at most like `t ^ n` for
`n ≥ P.totalDegree`. -/
theorem isBigO_aeval_num_denom {R : Type*} [CommSemiring R] [Algebra R ℂ]
    {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.totalDegree ≤ n) (g : GL (Fin 2) ℝ) :
    (fun t : ℝ ↦ MvPolynomial.aeval ![num g (Complex.I * t), denom g (Complex.I * t)] P) =O[atTop]
      fun t ↦ t ^ n := by
  have hI : (fun t : ℝ ↦ Complex.I * (t : ℂ)) =O[atTop] fun t : ℝ ↦ t :=
    isBigO_of_le _ fun t ↦ by simp
  have haffine (a b : ℂ) : (fun t : ℝ ↦ a * (Complex.I * (t : ℂ)) + b) =O[atTop] fun t : ℝ ↦ t :=
    (hI.const_mul_left a).add (isLittleO_const_id_atTop b).isBigO
  refine TauCeti.isBigO_aeval_of_totalDegree_le hP (fun i ↦ ?_)
    (isLittleO_const_id_atTop (1 : ℝ)).isBigO
  fin_cases i
  · simpa [num] using haffine (g 0 0 : ℂ) (g 0 1 : ℂ)
  · simpa [denom] using haffine (g 1 0 : ℂ) (g 1 1 : ℂ)

/-! ### Real-valuedness, positivity, and eventual positivity -/

/-- `F` is real-valued on the positive imaginary axis. -/
@[fun_prop]
def RealOnImagAxis (F : ℍ → ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → (resToImagAxis F t).im = 0

/-- A function is real-valued on the positive imaginary axis exactly when the imaginary part
of its restriction vanishes at every positive parameter. -/
theorem realOnImagAxis_iff (F : ℍ → ℂ) :
    RealOnImagAxis F ↔ ∀ t : ℝ, 0 < t → (resToImagAxis F t).im = 0 :=
  Iff.rfl

/-- `F` is real and strictly positive on the positive imaginary axis. -/
@[fun_prop]
def PosOnImagAxis (F : ℍ → ℂ) : Prop :=
  RealOnImagAxis F ∧ ∀ t : ℝ, 0 < t → 0 < (resToImagAxis F t).re

/-- `F` is real on the positive imaginary axis and strictly positive far out along it. -/
@[fun_prop]
def EventuallyPosOnImagAxis (F : ℍ → ℂ) : Prop :=
  RealOnImagAxis F ∧ ∀ᶠ t : ℝ in atTop, 0 < (resToImagAxis F t).re

/-! ### Differentiability -/

/-- The restriction is real-differentiable at `t > 0` whenever `F ∘ ofComplex` is: the
restriction is its composite with `t ↦ i t`, so only real differentiability at the
corresponding point is used — holomorphy is not needed. -/
theorem differentiableAt_resToImagAxis (F : ℍ → ℂ) {t : ℝ} (ht : 0 < t)
    (hF : DifferentiableAt ℝ (fun z : ℂ ↦ F (ofComplex z)) (Complex.I * t)) :
    DifferentiableAt ℝ (resToImagAxis F) t := by
  have h_diff : DifferentiableAt ℝ (fun t : ℝ ↦ F (ofComplex (Complex.I * t))) t := by
    have hmul : DifferentiableAt ℝ (fun s : ℝ ↦ Complex.I * s) t := by fun_prop
    simpa only [Function.comp_def] using hF.comp t hmul
  refine h_diff.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [resToImagAxis_of_pos F hs, ofComplex_apply_of_im_pos (by simp [hs])]

/-- The manifold-differentiable case, which is how modular forms supply the hypothesis. -/
@[fun_prop]
theorem differentiableAt_resToImagAxis_of_mDiffAt (F : ℍ → ℂ) {t : ℝ} (ht : 0 < t)
    (hF : MDiffAt F ⟨Complex.I * t, by simpa using ht⟩) :
    DifferentiableAt ℝ (resToImagAxis F) t :=
  differentiableAt_resToImagAxis F ht ((mdifferentiableAt_iff.mp hF).restrictScalars ℝ)

/-! ### Real-valuedness is preserved by the algebraic operations -/

namespace RealOnImagAxis

/-- A real constant is real-valued on the imaginary axis. -/
@[fun_prop]
theorem const (c : ℝ) : RealOnImagAxis (fun _ ↦ (c : ℂ)) := fun t ht ↦ by
  simp [resToImagAxis_of_pos _ ht]

/-- The zero function is real-valued on the imaginary axis. -/
@[fun_prop]
theorem zero : RealOnImagAxis (fun _ ↦ 0) := by simpa using const 0

/-- The constant function `1` is real-valued on the imaginary axis. -/
@[fun_prop]
theorem one : RealOnImagAxis (fun _ ↦ 1) := by simpa using const 1

/-- Negation preserves real-valuedness on the imaginary axis. -/
@[fun_prop]
theorem neg {F : ℍ → ℂ} (hF : RealOnImagAxis F) : RealOnImagAxis (-F) := fun t ht ↦ by
  simp [hF t ht]

/-- Addition preserves real-valuedness on the imaginary axis. -/
@[fun_prop]
theorem add {F G : ℍ → ℂ} (hF : RealOnImagAxis F) (hG : RealOnImagAxis G) :
    RealOnImagAxis (F + G) := fun t ht ↦ by
  simp [hF t ht, hG t ht]

/-- Subtraction preserves real-valuedness on the imaginary axis. -/
@[fun_prop]
theorem sub {F G : ℍ → ℂ} (hF : RealOnImagAxis F) (hG : RealOnImagAxis G) :
    RealOnImagAxis (F - G) := by simpa [sub_eq_add_neg] using hF.add hG.neg

/-- Multiplication preserves real-valuedness on the imaginary axis. -/
@[fun_prop]
theorem mul {F G : ℍ → ℂ} (hF : RealOnImagAxis F) (hG : RealOnImagAxis G) :
    RealOnImagAxis (F * G) := fun t ht ↦ by
  simp [Complex.mul_im, hF t ht, hG t ht]

/-- Real scalar multiplication preserves real-valuedness on the imaginary axis. -/
@[fun_prop]
theorem const_smul {F : ℍ → ℂ} {c : ℝ} (hF : RealOnImagAxis F) : RealOnImagAxis (c • F) :=
  fun t ht ↦ by
  simp [Complex.real_smul, Complex.mul_im, hF t ht]

/-- Natural powers preserve real-valuedness on the imaginary axis. -/
@[fun_prop]
theorem pow {F : ℍ → ℂ} (hF : RealOnImagAxis F) (n : ℕ) : RealOnImagAxis (F ^ n) := by
  induction n with
  | zero => simpa [Pi.one_def] using one
  | succ n hn => simpa [pow_succ] using hn.mul hF

end RealOnImagAxis

/-! ### Positivity is preserved by the algebraic operations -/

namespace PosOnImagAxis

/-- A positive real constant is positive on the imaginary axis. -/
theorem const {c : ℝ} (hc : 0 < c) : PosOnImagAxis (fun _ ↦ (c : ℂ)) :=
  ⟨RealOnImagAxis.const c, fun t ht ↦ by simpa [resToImagAxis_of_pos _ ht] using hc⟩

/-- The constant function `1` is positive on the imaginary axis. -/
@[fun_prop]
theorem one : PosOnImagAxis (fun _ ↦ 1) := by simpa using const one_pos

/-- Addition preserves positivity on the imaginary axis. -/
@[fun_prop]
theorem add {F G : ℍ → ℂ} (hF : PosOnImagAxis F) (hG : PosOnImagAxis G) :
    PosOnImagAxis (F + G) :=
  ⟨hF.1.add hG.1, fun t ht ↦ by simpa using add_pos (hF.2 t ht) (hG.2 t ht)⟩

/-- Multiplication preserves positivity on the imaginary axis: the two restrictions are real
there, so the real part of the product is the product of the real parts. -/
@[fun_prop]
theorem mul {F G : ℍ → ℂ} (hF : PosOnImagAxis F) (hG : PosOnImagAxis G) :
    PosOnImagAxis (F * G) :=
  ⟨hF.1.mul hG.1, fun t ht ↦ by
    simpa [Complex.mul_re, hF.1 t ht, hG.1 t ht] using mul_pos (hF.2 t ht) (hG.2 t ht)⟩

/-- Positive scalar multiplication preserves positivity on the imaginary axis. -/
@[fun_prop]
theorem const_smul {F : ℍ → ℂ} {c : ℝ} (hF : PosOnImagAxis F) (hc : 0 < c) :
    PosOnImagAxis (c • F) :=
  ⟨hF.1.const_smul, fun t ht ↦ by
    simpa [Complex.real_smul, Complex.mul_re] using mul_pos hc (hF.2 t ht)⟩

/-- Natural powers preserve positivity on the imaginary axis. -/
@[fun_prop]
theorem pow {F : ℍ → ℂ} (hF : PosOnImagAxis F) (n : ℕ) : PosOnImagAxis (F ^ n) := by
  induction n with
  | zero => simpa [Pi.one_def] using one
  | succ n hn => simpa [pow_succ] using hn.mul hF

end PosOnImagAxis

/-! ### Eventual positivity is preserved by the algebraic operations -/

namespace EventuallyPosOnImagAxis

/-- Positivity everywhere implies positivity far out. -/
@[fun_prop]
theorem _root_.UpperHalfPlane.PosOnImagAxis.eventuallyPos {F : ℍ → ℂ}
    (hF : PosOnImagAxis F) : EventuallyPosOnImagAxis F :=
  ⟨hF.1, by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using hF.2 t ht⟩

/-- The constant function `1` is eventually positive on the imaginary axis. -/
@[fun_prop]
theorem one : EventuallyPosOnImagAxis (fun _ ↦ 1) := PosOnImagAxis.one.eventuallyPos

/-- A positive real constant is eventually positive on the imaginary axis. -/
theorem const {c : ℝ} (hc : 0 < c) : EventuallyPosOnImagAxis (fun _ ↦ (c : ℂ)) :=
  (PosOnImagAxis.const hc).eventuallyPos

/-- Addition preserves eventual positivity on the imaginary axis. -/
@[fun_prop]
theorem add {F G : ℍ → ℂ} (hF : EventuallyPosOnImagAxis F) (hG : EventuallyPosOnImagAxis G) :
    EventuallyPosOnImagAxis (F + G) :=
  ⟨hF.1.add hG.1, by
    filter_upwards [hF.2, hG.2] with t hf hg
    simpa using add_pos hf hg⟩

/-- Multiplication preserves eventual positivity on the imaginary axis. -/
@[fun_prop]
theorem mul {F G : ℍ → ℂ} (hF : EventuallyPosOnImagAxis F) (hG : EventuallyPosOnImagAxis G) :
    EventuallyPosOnImagAxis (F * G) :=
  ⟨hF.1.mul hG.1, by
    filter_upwards [hF.2, hG.2, eventually_gt_atTop (0 : ℝ)] with t hf hg ht
    simpa [Complex.mul_re, hF.1 t ht, hG.1 t ht] using mul_pos hf hg⟩

/-- Positive scalar multiplication preserves eventual positivity on the imaginary axis. -/
@[fun_prop]
theorem const_smul {F : ℍ → ℂ} {c : ℝ} (hF : EventuallyPosOnImagAxis F) (hc : 0 < c) :
    EventuallyPosOnImagAxis (c • F) :=
  ⟨hF.1.const_smul, by
    filter_upwards [hF.2] with t hf
    simpa [Complex.real_smul, Complex.mul_re] using mul_pos hc hf⟩

/-- Natural powers preserve eventual positivity on the imaginary axis. -/
@[fun_prop]
theorem pow {F : ℍ → ℂ} (hF : EventuallyPosOnImagAxis F) (n : ℕ) :
    EventuallyPosOnImagAxis (F ^ n) := by
  induction n with
  | zero => simpa [Pi.one_def] using one
  | succ n hn => simpa [pow_succ] using hn.mul hF

end EventuallyPosOnImagAxis

/-- Along the vertical ray from `τ₀ ∈ ℍ`, `z - τ₀ = t i`. -/
theorem coe_ofComplex_add_mul_I_sub (τ₀ : ℍ) {t : ℝ} (ht : 0 < t) :
    ((ofComplex ((τ₀ : ℂ) + t * Complex.I) : ℍ) : ℂ) - τ₀ = t * Complex.I := by
  rw [ofComplex_apply_of_im_pos (by simpa using add_pos τ₀.im_pos ht), coe_mk, add_sub_cancel_left]

end UpperHalfPlane
