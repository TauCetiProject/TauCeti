/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.Algebra.Support

/-!
# Weak solutions of conservation laws and the Rankine–Hugoniot condition

For a flux `f : E → E` on a real Banach space of states, a *weak solution* of the conservation law
`∂ₜu + ∂ₓf(u) = 0` on `(0, ∞) × ℝ` with initial datum `u₀` is a measurable, essentially bounded
`u` such that
`∫₀^∞ ∫ (∂ₜφ u + ∂ₓφ f(u)) dx dt + ∫ φ(0, x) u₀(x) dx = 0`
for every `C¹` test function `φ` of compact support on `ℝ × ℝ`.

The single jump from the state `a` to the state `b` moving with speed `s`, the function equal to
`a` on `x < s t` and to `b` on `x ≥ s t`, is a weak solution with the Riemann datum `a` on `x < 0`,
`b` on `x ≥ 0`, exactly when the jump satisfies the *Rankine–Hugoniot condition*
`f b - f a = s (b - a)`. After the shear `(t, x) ↦ (t, x + s t)`, which moves the interface to
`x = 0`, the integral identity of the jump reduces to
`(∫₀^∞ φ(t, s t) dt) • ((f a - f b) - s (a - b)) = 0`, by Fubini's theorem and the fundamental
theorem of calculus on each half-line; a bump function makes the first factor positive.

The same computation shows that a superposition of jumps is a weak solution: if `u` is `a` plus
an integral, over a measure of parameters `i`, of jumps `c i` across the lines `x = s i t`, and
`f(u)` is `f a` plus the integral of the flux jumps `s i • c i`, then each jump satisfies the
Rankine–Hugoniot condition for its flux jump, and Fubini's theorem turns the weak residual of `u`
into the integral of their vanishing residuals. Rarefaction fans and Riemann fans of systems are
of this form.

## Main declarations

* `TauCeti.IsWeakConservationLaw f u₀ u`: `u` is a weak solution of `∂ₜu + ∂ₓf(u) = 0` with
  datum `u₀`.
* `TauCeti.riemannData a b`: the Riemann datum, `a` on `x < 0` and `b` on `x ≥ 0`.

## Main results

* `TauCeti.isWeakConservationLaw_singleJump_iff`: the Rankine–Hugoniot condition.
* `TauCeti.isWeakConservationLaw_of_ae_eq_integral`: superpositions of jumps are weak solutions.
* `TauCeti.locallyIntegrable_riemannData`: the Riemann datum is locally integrable.

## References

* E. Godlewski and P.-A. Raviart, *Numerical Approximation of Hyperbolic Systems of
  Conservation Laws*, 2nd ed., Springer, 2021, Chapter I, Theorem 4.1, p. 32.

The proof of the Rankine–Hugoniot condition is adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>, `NASC/ConservationLaws/Basic.lean`,
`isWeakConservationLaw_singleJump_iff` and its helper lemmas), whose definition of a weak solution
asks local integrability of `u` and `f ∘ u` in place of measurability and essential boundedness.
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace TauCeti

section RiemannData

variable {E : Type*}

/-- The **Riemann datum** with left state `a` and right state `b`: `a` on `x < 0` and `b` on
`x ≥ 0`. -/
def riemannData (a b : E) (x : ℝ) : E := if x < 0 then a else b

/-- Unfolds `TauCeti.riemannData`. -/
theorem riemannData_def (a b : E) (x : ℝ) : riemannData a b x = if x < 0 then a else b :=
  (rfl)

/-- On `x < 0` the Riemann datum is the left state. -/
@[simp]
theorem riemannData_of_neg {a b : E} {x : ℝ} (hx : x < 0) : riemannData a b x = a := by
  simp [riemannData_def, hx]

/-- On `x ≥ 0` the Riemann datum is the right state. -/
@[simp]
theorem riemannData_of_nonneg {a b : E} {x : ℝ} (hx : 0 ≤ x) : riemannData a b x = b := by
  simp [riemannData_def, hx.not_gt]

/-- With equal states the Riemann datum is constant. -/
@[simp]
theorem riemannData_self (a : E) : riemannData a a = fun _ ↦ a :=
  funext fun _ ↦ ite_self a

end RiemannData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A **weak solution** of the conservation law `∂ₜu + ∂ₓf(u) = 0` on `(0, ∞) × ℝ` with initial
datum `u₀`: `u₀` is locally integrable, `u` is measurable and essentially bounded on
`(0, ∞) × ℝ`, and
`∫₀^∞ ∫ (∂ₜφ u + ∂ₓφ f(u)) dx dt + ∫ φ(0, x) u₀(x) dx = 0` for every `C¹` function `φ` of compact
support on `ℝ × ℝ` (time first, then space). -/
def IsWeakConservationLaw (f : E → E) (u₀ : ℝ → E) (u : ℝ → ℝ → E) : Prop :=
  LocallyIntegrable u₀ volume ∧
  AEStronglyMeasurable (Function.uncurry u) ((volume.restrict (Ioi 0)).prod volume) ∧
  (∃ M : ℝ, ∀ᵐ z ∂((volume.restrict (Ioi 0)).prod volume), ‖u z.1 z.2‖ ≤ M) ∧
  ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ t in Ioi 0, ∫ x, (fderiv ℝ φ (t, x) (1, 0) • u t x + fderiv ℝ φ (t, x) (0, 1) • f (u t x)))
      + ∫ x, φ (0, x) • u₀ x = 0

/-- Unfolds `TauCeti.IsWeakConservationLaw`. -/
theorem isWeakConservationLaw_iff {f : E → E} {u₀ : ℝ → E} {u : ℝ → ℝ → E} :
    IsWeakConservationLaw f u₀ u ↔
      LocallyIntegrable u₀ volume ∧
      AEStronglyMeasurable (Function.uncurry u) ((volume.restrict (Ioi 0)).prod volume) ∧
      (∃ M : ℝ, ∀ᵐ z ∂((volume.restrict (Ioi 0)).prod volume), ‖u z.1 z.2‖ ≤ M) ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        (∫ t in Ioi 0, ∫ x,
          (fderiv ℝ φ (t, x) (1, 0) • u t x + fderiv ℝ φ (t, x) (0, 1) • f (u t x)))
          + ∫ x, φ (0, x) • u₀ x = 0 :=
  Iff.rfl

omit [NormedSpace ℝ E] in
/-- The Riemann datum is locally integrable. -/
theorem locallyIntegrable_riemannData (a b : E) : LocallyIntegrable (riemannData a b) volume := by
  have h : riemannData a b = (Iio 0).indicator (fun _ ↦ a) + (Ici 0).indicator (fun _ ↦ b) := by
    funext x
    by_cases hx : x < 0
    · simp [hx]
    · simp [hx, le_of_not_gt hx]
  rw [h]
  exact ((locallyIntegrable_const a).indicator measurableSet_Iio).add
    ((locallyIntegrable_const b).indicator measurableSet_Ici)

section Jump

variable {φ : ℝ × ℝ → ℝ}

/-- The shear `(t, x) ↦ (t, x + s t)`, which moves the line `x = 0` to the line `x = s t`. -/
private def shear (s : ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (.refl ℝ ℝ) (s • ContinuousLinearMap.id ℝ ℝ)

/-- The coordinates of the shear. -/
@[simp]
private theorem shear_apply (s : ℝ) (p : ℝ × ℝ) : shear s p = (p.1, p.2 + s * p.1) := by
  simp [shear]

/-- A step `x ↦ g x • (l or r)`, against an integrable weight `g` on the half-plane `t > 0`, is
integrable; here `g` is a partial derivative of a test function. -/
private theorem integrable_fderiv_smul_step (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (v : ℝ × ℝ) (l r : E) :
    Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ φ p v • (if p.2 < 0 then l else r))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hi : Integrable (fderiv ℝ φ · v) ((volume : Measure ℝ).prod volume) :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφs.fderiv_apply ℝ v)
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < 0} := measurableSet_lt measurable_snd measurable_const
  refine ((((hi.smul_const l).indicator hS).add ((hi.smul_const r).indicator hS.compl)).congr
    (Eventually.of_forall fun p ↦ ?_)).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  by_cases hp : p.2 < 0 <;> simp [hp]

/-- The time derivative of the stationary jump cancels the initial term. (Without completeness
of `E` both sides are the junk value `0`.) -/
private theorem integral_stationaryJump_time (hφ : ContDiff ℝ 1 φ)
    (hφs : HasCompactSupport φ) (l r : E) :
    (∫ t in Ioi 0, ∫ x, fderiv ℝ φ (t, x) (1, 0) • (if x < 0 then l else r)) =
      -∫ x, φ (0, x) • (if x < 0 then l else r) := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [integral_of_not_completeSpace hE, neg_zero]
  rw [integral_integral_swap (integrable_fderiv_smul_step hφ hφs (1, 0) l r), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp_rw [← (hasDerivAt_slice_left (hφ.differentiable one_ne_zero (_, x))).deriv,
    integral_smul_const]
  have htime : ContDiff ℝ 1 (fun t ↦ φ (t, x)) := hφ.comp (contDiff_prodMk_left x)
  rw [(hφs.comp_prodMk_left x).integral_Ioi_deriv_eq htime 0, neg_smul]

/-- The space derivative of the stationary jump pairs the jump `l - r` with the trace of the
test function on `x = 0`. -/
private theorem integral_stationaryJump_space [CompleteSpace E] (hφ : ContDiff ℝ 1 φ)
    (hφs : HasCompactSupport φ) (l r : E) :
    (∫ t in Ioi 0, ∫ x, fderiv ℝ φ (t, x) (0, 1) • (if x < 0 then l else r)) =
      (∫ t in Ioi 0, φ (t, 0)) • (l - r) := by
  rw [← integral_smul_const]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have hgc : ContDiff ℝ 1 (fun x ↦ φ (t, x)) := hφ.comp (contDiff_prodMk_right t)
  have hgs := hφs.comp_prodMk_right t
  have hgi : Integrable (deriv fun x ↦ φ (t, x)) :=
    (hgc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hgs.deriv
  simp_rw [← (hasDerivAt_slice_right (hφ.differentiable one_ne_zero (t, _))).deriv,
    smul_ite]
  have hsplit : (∫ x, if x < 0 then deriv (fun x ↦ φ (t, x)) x • l
      else deriv (fun x ↦ φ (t, x)) x • r) =
      (∫ x in Iic 0, deriv (fun x ↦ φ (t, x)) x) • l +
        (∫ x in Ioi 0, deriv (fun x ↦ φ (t, x)) x) • r := by
    calc
      _ = (∫ x in Iio 0, deriv (fun x ↦ φ (t, x)) x • l) +
          ∫ x in Ici 0, deriv (fun x ↦ φ (t, x)) x • r := by
        rw [← compl_Iio, ← integral_piecewise measurableSet_Iio
          (hgi.smul_const l).integrableOn (hgi.smul_const r).integrableOn]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x < 0 <;> simp [hx]
      _ = _ := by
        rw [integral_smul_const, integral_smul_const,
          ← integral_Iic_eq_integral_Iio, integral_Ici_eq_integral_Ioi]
  rw [hsplit, hgs.integral_Iic_deriv_eq hgc 0, hgs.integral_Ioi_deriv_eq hgc 0]
  module

/-- In the sheared coordinates the time derivative is the material derivative
`∂ₜφ + s ∂ₓφ`, and the space derivative is unchanged. -/
private theorem fderiv_comp_shear (s t x : ℝ) :
    fderiv ℝ (φ ∘ shear s) (t, x) (1, 0) = fderiv ℝ φ (t, x + s * t) (1, 0) +
      s * fderiv ℝ φ (t, x + s * t) (0, 1) ∧
    fderiv ℝ (φ ∘ shear s) (t, x) (0, 1) = fderiv ℝ φ (t, x + s * t) (0, 1) := by
  simp only [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, shear_apply, mul_one, mul_zero, zero_add, add_zero, and_true]
  rw [show ((1 : ℝ), s) = ((1 : ℝ), (0 : ℝ)) + s • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
    map_smul, smul_eq_mul]

/-- The weak residual of the jump from `l` to `r` with speed `s`, with fluxes `fl` and `fr` on the
two sides, is the Rankine–Hugoniot defect `(fl - fr) - s • (l - r)` times the integral of the
test function along the interface. -/
private theorem integral_jump_eq [CompleteSpace E] (hφ : ContDiff ℝ 1 φ)
    (hφs : HasCompactSupport φ) (l r fl fr : E) (s : ℝ) :
    (∫ t in Ioi 0, ∫ x, (fderiv ℝ φ (t, x) (1, 0) • (if x < s * t then l else r) +
      fderiv ℝ φ (t, x) (0, 1) • (if x < s * t then fl else fr))) +
      ∫ x, φ (0, x) • (if x < 0 then l else r) =
      (∫ t in Ioi 0, φ (t, s * t)) • ((fl - fr) - s • (l - r)) := by
  set ψ := φ ∘ shear s
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (shear s).contDiff
  have hψs : HasCompactSupport ψ := hφs.comp_homeomorph (shear s).toHomeomorph
  -- Translating `x` by `s t` moves the interface to `x = 0`.
  have htranslate (t : ℝ) :
      (∫ x, (fderiv ℝ φ (t, x) (1, 0) • (if x < s * t then l else r) +
        fderiv ℝ φ (t, x) (0, 1) • (if x < s * t then fl else fr))) =
        ∫ x, (fderiv ℝ ψ (t, x) (1, 0) • (if x < 0 then l else r) +
          fderiv ℝ ψ (t, x) (0, 1) • (if x < 0 then fl - s • l else fr - s • r)) := by
    rw [← integral_add_right_eq_self _ (s * t)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hlt : x + s * t < s * t ↔ x < 0 := by constructor <;> intro h <;> linarith
    have h₁ : fderiv ℝ ψ (t, x) (1, 0) = fderiv ℝ φ (t, x + s * t) (1, 0) +
        s * fderiv ℝ φ (t, x + s * t) (0, 1) := (fderiv_comp_shear s t x).1
    have h₂ : fderiv ℝ ψ (t, x) (0, 1) = fderiv ℝ φ (t, x + s * t) (0, 1) :=
      (fderiv_comp_shear s t x).2
    simp only [hlt, h₁, h₂]
    by_cases hx : x < 0 <;> simp only [hx, ite_true, ite_false] <;> module
  simp_rw [htranslate]
  rw [integral_integral_add (integrable_fderiv_smul_step hψ hψs (1, 0) l r)
      (integrable_fderiv_smul_step hψ hψs (0, 1) (fl - s • l) (fr - s • r)),
    integral_stationaryJump_time hψ hψs, integral_stationaryJump_space hψ hψs]
  have h₀ (x : ℝ) : ψ (0, x) = φ (0, x) := by simp [ψ]
  have hs (t : ℝ) : ψ (t, 0) = φ (t, s * t) := by simp [ψ]
  simp only [h₀, hs, smul_sub]
  abel

/-- There is a test function with positive integral along the line `x = s t`, `t > 0`. -/
private theorem exists_integral_jump_pos (s : ℝ) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      0 < ∫ t in Ioi 0, φ (t, s * t) := by
  let b : ContDiffBump (1 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let c : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let ψ (p : ℝ × ℝ) := b p.1 * c p.2
  have hψs : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (b.hasCompactSupport.prod c.hasCompactSupport) fun y hy ↦ ?_
    simp only [mem_prod, not_and_or] at hy
    rcases hy with h | h
    · simp only [ψ, image_eq_zero_of_notMem_tsupport h, zero_mul]
    · simp only [ψ, image_eq_zero_of_notMem_tsupport h, mul_zero]
  refine ⟨ψ ∘ shear (-s), ((b.contDiff.comp contDiff_fst).mul (c.contDiff.comp contDiff_snd)).comp
    (shear (-s)).contDiff, hψs.comp_homeomorph (shear (-s)).toHomeomorph, ?_⟩
  have hc : c 0 = 1 := c.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [c]))
  have hb : b 1 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [b]))
  have he (t : ℝ) : (ψ ∘ shear (-s)) (t, s * t) = b t := by
    simp [ψ, hc]
  simp_rw [he]
  have hbi : Integrable b := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  rw [integral_pos_iff_support_of_nonneg b.nonneg' hbi.integrableOn,
    Measure.restrict_apply b.continuous.isOpen_support.measurableSet]
  exact (b.continuous.isOpen_support.inter isOpen_Ioi).measure_pos volume ⟨1, by simp [hb]⟩

end Jump

/-- **The Rankine–Hugoniot condition.** The single jump from the state `a` to the state `b` with
speed `s`, equal to `a` on `x < s t` and to `b` on `x ≥ s t`, is a weak solution of
`∂ₜu + ∂ₓf(u) = 0` with the Riemann datum `riemannData a b` exactly when
`f b - f a = s • (b - a)`. -/
theorem isWeakConservationLaw_singleJump_iff [CompleteSpace E] (f : E → E) (a b : E) (s : ℝ) :
    IsWeakConservationLaw f (riemannData a b) (fun t x => if x < s * t then a else b) ↔
      f b - f a = s • (b - a) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry fun t x : ℝ ↦ if x < s * t then a else b)
      ((volume.restrict (Ioi 0)).prod volume) :=
    (stronglyMeasurable_const.piecewise (measurableSet_lt measurable_snd
      (measurable_const.mul measurable_fst)) stronglyMeasurable_const).aestronglyMeasurable
  have hbdd : ∀ᵐ z ∂((volume.restrict (Ioi (0 : ℝ))).prod volume),
      ‖(fun t x : ℝ ↦ if x < s * t then a else b) z.1 z.2‖ ≤ max ‖a‖ ‖b‖ :=
    Eventually.of_forall fun z ↦ by
      dsimp only
      split_ifs
      exacts [le_max_left _ _, le_max_right _ _]
  have hres (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
      (∫ t in Ioi 0, ∫ x, (fderiv ℝ φ (t, x) (1, 0) • (if x < s * t then a else b) +
        fderiv ℝ φ (t, x) (0, 1) • f (if x < s * t then a else b))) +
        ∫ x, φ (0, x) • riemannData a b x =
        (∫ t in Ioi 0, φ (t, s * t)) • ((f a - f b) - s • (a - b)) := by
    simp_rw [apply_ite f, riemannData_def]
    exact integral_jump_eq hφ hφs a b (f a) (f b) s
  have hdefect : f a - f b - s • (a - b) = 0 ↔ f b - f a = s • (b - a) := by
    constructor <;> intro h <;> linear_combination (norm := module) -h
  constructor
  · intro H
    obtain ⟨φ, hφ, hφs, hpos⟩ := exists_integral_jump_pos s
    have h := (hres φ hφ hφs).symm.trans ((isWeakConservationLaw_iff.1 H).2.2.2 φ hφ hφs)
    exact hdefect.1 ((smul_eq_zero.1 h).resolve_left hpos.ne')
  · intro H
    refine isWeakConservationLaw_iff.2
      ⟨locallyIntegrable_riemannData a b, hmeas, ⟨_, hbdd⟩, fun φ hφ hφs ↦ ?_⟩
    rw [hres φ hφ hφs, hdefect.2 H, smul_zero]

section Superposition

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A test-function weight times a superposition of steps `x ↦ 0` before and `d i` after a
measurable interface is integrable on the product with the parameter measure. -/
private theorem integrable_smul_step {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {g : β → ℝ} (hg : Integrable g ν) {d : α → E} (hd : Integrable d μ) {S : Set (β × α)}
    (hS : MeasurableSet S) :
    Integrable (fun z : β × α ↦ g z.1 • S.indicator (fun z ↦ d z.2) z) (ν.prod μ) := by
  have hm : AEStronglyMeasurable (fun z : β × α ↦ g z.1) (ν.prod μ) :=
    hg.aestronglyMeasurable.comp_fst
  have hm' : AEStronglyMeasurable (S.indicator fun z : β × α ↦ d z.2) (ν.prod μ) :=
    hd.aestronglyMeasurable.comp_snd.indicator hS
  refine (hg.norm.mul_prod hd.norm).mono' (hm.smul hm') (Eventually.of_forall fun z ↦ ?_)
  rw [norm_smul]
  gcongr
  exact norm_indicator_le_norm_self _ _

omit [NormedSpace ℝ E] in
/-- A step `if x < y then 0 else d`, written with the condition `y ≤ x` of an indicator. -/
private theorem ite_lt_eq_ite_le (x y : ℝ) (d : E) :
    (if x < y then 0 else d) = if y ≤ x then d else 0 := by
  by_cases h : x < y
  · simp [h, not_le.2 h]
  · simp [h, le_of_not_gt h]

/-- The superposition of steps along the lines `x = s i * t` against a test-function weight. -/
private theorem integrable_smul_jump {ρ : Measure (ℝ × ℝ)} {s : α → ℝ}
    (hs : Measurable s) {g : ℝ × ℝ → ℝ} (hg : Integrable g ρ) {d : α → E} (hd : Integrable d μ) :
    Integrable (fun z : (ℝ × ℝ) × α ↦ g z.1 • (if z.1.2 < s z.2 * z.1.1 then 0 else d z.2))
      (ρ.prod μ) := by
  have hS : MeasurableSet {z : (ℝ × ℝ) × α | s z.2 * z.1.1 ≤ z.1.2} :=
    measurableSet_le ((hs.comp measurable_snd).mul (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst)
  refine (integrable_smul_step hg hd hS).congr (Eventually.of_forall fun z ↦ ?_)
  simp only [ite_lt_eq_ite_le, Set.indicator_apply, Set.mem_ofPred_eq]

omit [NormedSpace ℝ E] in
/-- For fixed `(t, x)`, the step `i ↦ if x < s i * t then 0 else d i` is integrable. -/
private theorem integrable_jump {s : α → ℝ} (hs : Measurable s) {d : α → E}
    (hd : Integrable d μ) (t x : ℝ) : Integrable (fun i ↦ if x < s i * t then 0 else d i) μ := by
  refine (hd.indicator (measurableSet_le (hs.mul_const t) (measurable_const (a := x)))).congr
    (Eventually.of_forall fun i ↦ ?_)
  simp only [ite_lt_eq_ite_le, Set.indicator_apply, Set.mem_ofPred_eq]

/-- The superposition of steps is measurable in `(t, x)`. -/
private theorem aestronglyMeasurable_integral_jump [SFinite μ] {ρ : Measure (ℝ × ℝ)} {s : α → ℝ}
    (hs : Measurable s) {d : α → E} (hd : Integrable d μ) :
    AEStronglyMeasurable (fun z : ℝ × ℝ ↦ ∫ i, (if z.2 < s i * z.1 then 0 else d i) ∂μ) ρ := by
  have hS : MeasurableSet {z : (ℝ × ℝ) × α | s z.2 * z.1.1 ≤ z.1.2} :=
    measurableSet_le ((hs.comp measurable_snd).mul (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst)
  have h := (hd.aestronglyMeasurable.comp_snd (μ := ρ)).indicator hS
  refine h.integral_prod_right'.congr (Eventually.of_forall fun z ↦ ?_)
  simp only [ite_lt_eq_ite_le, Set.indicator_apply, Set.mem_ofPred_eq]

/-- Pulling the integral over the parameters out of a weighted superposition of steps. -/
private theorem smul_add_integral_jump {s : α → ℝ} {c : α → E} (hs : Measurable s)
    (hc : Integrable c μ) (hsc : Integrable (fun i ↦ s i • c i) μ) (a fa : E) (w₁ w₂ t x : ℝ) :
    w₁ • (a + ∫ i, (if x < s i * t then 0 else c i) ∂μ) +
      w₂ • (fa + ∫ i, (if x < s i * t then 0 else s i • c i) ∂μ) =
      (w₁ • a + w₂ • fa) + ∫ i, (w₁ • (if x < s i * t then 0 else c i) +
        w₂ • (if x < s i * t then 0 else s i • c i)) ∂μ := by
  have h₁ : Integrable (fun i ↦ w₁ • (if x < s i * t then 0 else c i)) μ :=
    (integrable_jump hs hc t x).smul w₁
  have h₂ : Integrable (fun i ↦ w₂ • (if x < s i * t then 0 else s i • c i)) μ :=
    (integrable_jump hs hsc t x).smul w₂
  rw [integral_add h₁ h₂, integral_smul, integral_smul]
  module

/-- The Riemann datum from `a` to `a + ∫ c` is `a` plus the superposition of the steps from `0`
to `c i` at `x = 0`. -/
private theorem smul_riemannData_eq_add_integral (c : α → E) (a : E) (w x : ℝ) :
    w • riemannData a (a + ∫ i, c i ∂μ) x = w • a + ∫ i, w • (if x < 0 then 0 else c i) ∂μ := by
  rw [integral_smul, ← smul_add]
  by_cases hx : x < 0
  · simp [hx]
  · simp [hx, le_of_not_gt hx]

/-- The weak residual of the superposition `a + ∫ i, (if x < s i * t then 0 else c i) ∂μ`, with
flux `f a + ∫ i, (if x < s i * t then 0 else s i • c i) ∂μ` and the Riemann datum from `a` to
`a + ∫ c`, vanishes: it is the integral over `i` of the residuals of the single jumps from `0`
to `c i` with speed `s i`, which satisfy the Rankine–Hugoniot condition for the linear flux
`v ↦ s i • v`. -/
private theorem integral_superposition_residual [CompleteSpace E] [SFinite μ] {s : α → ℝ}
    {c : α → E} (hs : Measurable s) (hc : Integrable c μ)
    (hsc : Integrable (fun i ↦ s i • c i) μ) (a fa : E)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    (∫ t in Ioi 0, ∫ x, (fderiv ℝ φ (t, x) (1, 0) •
        (a + ∫ i, (if x < s i * t then 0 else c i) ∂μ) + fderiv ℝ φ (t, x) (0, 1) •
        (fa + ∫ i, (if x < s i * t then 0 else s i • c i) ∂μ))) +
      ∫ x, φ (0, x) • riemannData a (a + ∫ i, c i ∂μ) x = 0 := by
  set ρ := (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)
  have hint (v : ℝ × ℝ) : Integrable (fderiv ℝ φ · v) ρ :=
    (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφs.fderiv_apply ℝ v)).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have h0 : Integrable (fun x ↦ φ (0, x)) :=
    (hφ.continuous.comp (Continuous.prodMk_right 0)).integrable_of_hasCompactSupport
      (hφs.comp_prodMk_right 0)
  set H : (ℝ × ℝ) × α → E := fun z ↦
    fderiv ℝ φ z.1 (1, 0) • (if z.1.2 < s z.2 * z.1.1 then 0 else c z.2) +
      fderiv ℝ φ z.1 (0, 1) • (if z.1.2 < s z.2 * z.1.1 then 0 else s z.2 • c z.2)
  have hH : Integrable H (ρ.prod μ) :=
    (integrable_smul_jump hs (hint (1, 0)) hc).add (integrable_smul_jump hs (hint (0, 1)) hsc)
  set H₀ : ℝ × α → E := fun z ↦ φ (0, z.1) • (if z.1 < 0 then 0 else c z.2) with hH₀def
  have hH₀ : Integrable H₀ ((volume : Measure ℝ).prod μ) := by
    refine (integrable_smul_step h0 hc
      (measurableSet_le (measurable_const (a := (0 : ℝ))) measurable_fst)).congr
      (Eventually.of_forall fun z ↦ ?_)
    simp only [hH₀def, ite_lt_eq_ite_le, Set.indicator_apply, Set.mem_ofPred_eq]
  have hsplit (p : ℝ × ℝ) : fderiv ℝ φ p (1, 0) • (a + ∫ i, (if p.2 < s i * p.1 then 0 else c i) ∂μ)
      + fderiv ℝ φ p (0, 1) • (fa + ∫ i, (if p.2 < s i * p.1 then 0 else s i • c i) ∂μ) =
      (fderiv ℝ φ p (1, 0) • a + fderiv ℝ φ p (0, 1) • fa) + ∫ i, H (p, i) ∂μ :=
    smul_add_integral_jump hs hc hsc a fa _ _ p.1 p.2
  have hsplit₀ (x : ℝ) : φ (0, x) • riemannData a (a + ∫ i, c i ∂μ) x =
      φ (0, x) • a + ∫ i, H₀ (x, i) ∂μ := smul_riemannData_eq_add_integral c a _ x
  have hA : Integrable (fun p ↦ fderiv ℝ φ p (1, 0) • a + fderiv ℝ φ p (0, 1) • fa) ρ :=
    ((hint (1, 0)).smul_const a).add ((hint (0, 1)).smul_const fa)
  have hconst := integral_jump_eq hφ hφs a a fa fa 0
  simp only [ite_self, sub_self, smul_zero] at hconst
  have hjump (i : α) := integral_jump_eq hφ hφs 0 (c i) 0 (s i • c i) (s i)
  simp only [zero_sub, smul_neg, sub_neg_eq_add, neg_add_cancel, smul_zero] at hjump
  simp_rw [hsplit, hsplit₀]
  have e₁ := integral_prod (μ := volume.restrict (Ioi 0)) (ν := volume)
    (fun p : ℝ × ℝ ↦ (fderiv ℝ φ p (1, 0) • a + fderiv ℝ φ p (0, 1) • fa) + ∫ i, H (p, i) ∂μ)
    (hA.add hH.integral_prod_left)
  have e₂ := integral_prod (μ := volume.restrict (Ioi 0)) (ν := volume) _ hA
  rw [← e₁, integral_add hA hH.integral_prod_left, integral_add (h0.smul_const a)
    hH₀.integral_prod_left, integral_integral_swap (f := fun p i ↦ H (p, i)) hH,
    integral_integral_swap (f := fun x i ↦ H₀ (x, i)) hH₀, e₂, add_add_add_comm, hconst, zero_add,
    ← integral_add hH.integral_prod_right hH₀.integral_prod_right]
  refine integral_eq_zero_of_ae (hH.prod_left_ae.mono fun i hi ↦ ?_)
  change (∫ p, H (p, i) ∂ρ) + ∫ x, H₀ (x, i) = 0
  rw [integral_prod _ hi]
  exact hjump i

/-- **Superpositions of jumps are weak solutions.** Let `μ` be a measure on a space of
parameters `i`, each carrying a speed `s i` and a jump `c i`, with `c` and `s • c` integrable. If,
for almost every `(t, x)` with `t > 0`, the state is `a` plus the jumps `c i` of the lines
`x = s i * t` to the left of `x`, and the flux of the state is `f a` plus the corresponding jumps
`s i • c i`, then the state is a weak solution of `∂ₜu + ∂ₓf(u) = 0` with the Riemann datum from
`a` to `a + ∫ c`.

Each jump `c i` with speed `s i` satisfies the Rankine–Hugoniot condition for its flux jump
`s i • c i`, so its weak residual vanishes, and the residual of the superposition is their
integral. A rarefaction fan is the superposition of its infinitesimal jumps `W' ξ dξ`, and a
fan of several waves adds the jumps of its shocks. -/
theorem isWeakConservationLaw_of_ae_eq_integral [SFinite μ] (f : E → E) (a : E)
    {s : α → ℝ} {c : α → E} (hs : Measurable s) (hc : Integrable c μ)
    (hsc : Integrable (fun i ↦ s i • c i) μ) {u : ℝ → ℝ → E}
    (hu : ∀ᵐ z ∂((volume.restrict (Ioi 0)).prod volume),
      u z.1 z.2 = a + ∫ i, (if z.2 < s i * z.1 then 0 else c i) ∂μ ∧
        f (u z.1 z.2) = f a + ∫ i, (if z.2 < s i * z.1 then 0 else s i • c i) ∂μ) :
    IsWeakConservationLaw f (riemannData a (a + ∫ i, c i ∂μ)) u := by
  refine ⟨locallyIntegrable_riemannData _ _,
    (aestronglyMeasurable_const.add (aestronglyMeasurable_integral_jump hs hc)).congr
      (hu.mono fun z hz ↦ hz.1.symm), ⟨‖a‖ + ∫ i, ‖c i‖ ∂μ, ?_⟩, fun φ hφ hφs ↦ ?_⟩
  · filter_upwards [hu] with z hz
    rw [hz.1]
    refine (norm_add_le _ _).trans (add_le_add_right ((norm_integral_le_integral_norm _).trans
      (integral_mono (integrable_jump hs hc _ _).norm hc.norm fun i ↦ ?_)) _)
    dsimp only
    split_ifs <;> simp
  · by_cases hE : CompleteSpace E
    swap
    · simp only [integral_of_not_completeSpace hE, add_zero]
    rw [← integral_superposition_residual hs hc hsc a (f a) hφ hφs]
    congr 1
    refine integral_congr_ae ((Measure.ae_ae_of_ae_prod hu).mono fun t ht ↦ ?_)
    refine integral_congr_ae (ht.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx.2, hx.1]

end Superposition

end TauCeti
