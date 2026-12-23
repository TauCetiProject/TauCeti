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
theorem of calculus on each half-line; a bump function makes the first factor positive. In
particular, every constant state is a weak solution of every conservation law, with itself as datum.

## Main declarations

* `TauCeti.IsWeakConservationLaw f u₀ u`: `u` is a weak solution of `∂ₜu + ∂ₓf(u) = 0` with
  datum `u₀`.
* `TauCeti.riemannData a b`: the Riemann datum, `a` on `x < 0` and `b` on `x ≥ 0`.

## Main results

* `TauCeti.integral_singleJump_eq`: the weak residual of a single jump, the Rankine–Hugoniot
  defect times the integral of the test function along the interface.
* `TauCeti.isWeakConservationLaw_singleJump_iff`: the Rankine–Hugoniot condition.
* `TauCeti.isWeakConservationLaw_const`: constant states are weak solutions.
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

/-- **The weak residual of a single jump.** For the jump from `l` to `r` along the line
`x = s t`, carrying the fluxes `fl` and `fr` on its two sides, the weak residual
`∫₀^∞ ∫ (∂ₜφ u + ∂ₓφ g) dx dt + ∫ φ(0, x) u(0, x) dx` is the integral of the test function along
the interface times the Rankine–Hugoniot defect `(fl - fr) - s • (l - r)`. With the states
`l = a`, `r = b` and the fluxes `fl = f(a)`, `fr = f(b)` this is the weak form of
`∂ₜu + ∂ₓf(u) = 0`; with the entropies `η(a)`, `η(b)` and the entropy fluxes `q(a)`, `q(b)` it is
the residual of the entropy inequality. -/
theorem integral_singleJump_eq [CompleteSpace E] (hφ : ContDiff ℝ 1 φ)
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

/-- There is a nonnegative `C¹` test function of compact support with positive integral along the
line `x = s t`, `t > 0`. -/
theorem exists_nonneg_integral_line_pos (s : ℝ) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ z, 0 ≤ φ z) ∧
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
    (shear (-s)).contDiff, hψs.comp_homeomorph (shear (-s)).toHomeomorph,
    fun z ↦ mul_nonneg (b.nonneg' _) (c.nonneg' _), ?_⟩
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
    exact integral_singleJump_eq hφ hφs a b (f a) (f b) s
  have hdefect : f a - f b - s • (a - b) = 0 ↔ f b - f a = s • (b - a) := by
    constructor <;> intro h <;> linear_combination (norm := module) -h
  constructor
  · intro H
    obtain ⟨φ, hφ, hφs, -, hpos⟩ := exists_nonneg_integral_line_pos s
    have h := (hres φ hφ hφs).symm.trans ((isWeakConservationLaw_iff.1 H).2.2.2 φ hφ hφs)
    exact hdefect.1 ((smul_eq_zero.1 h).resolve_left hpos.ne')
  · intro H
    refine isWeakConservationLaw_iff.2
      ⟨locallyIntegrable_riemannData a b, hmeas, ⟨_, hbdd⟩, fun φ hφ hφs ↦ ?_⟩
    rw [hres φ hφ hφs, hdefect.2 H, smul_zero]

/-- **A constant state is a weak solution** of every conservation law, with itself as datum. -/
@[simp]
theorem isWeakConservationLaw_const (f : E → E) (a : E) :
    IsWeakConservationLaw f (fun _ ↦ a) (fun _ _ ↦ a) := by
  by_cases hE : CompleteSpace E
  · simpa [riemannData_self] using (isWeakConservationLaw_singleJump_iff f a a 0).2 (by simp)
  · exact isWeakConservationLaw_iff.2 ⟨locallyIntegrable_const a,
      aestronglyMeasurable_const, ⟨‖a‖, .of_forall fun _ ↦ le_rfl⟩, fun _ _ _ ↦ by
        simp [integral_of_not_completeSpace hE]⟩

end TauCeti
