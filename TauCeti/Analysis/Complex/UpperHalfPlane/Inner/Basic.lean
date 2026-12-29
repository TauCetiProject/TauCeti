/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Function
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.UpperHalfPlane.IdentityTheorem

/-!
# Inner functions of the upper half-plane

A bounded holomorphic function `θ` on the upper half-plane `ℂ₊` is *inner* when its boundary
function `θ*` (`TauCeti.upperHalfPlaneBoundaryFun`) has modulus `1` almost everywhere
(`TauCeti.IsUpperHalfPlaneInner`). The condition only concerns the values of `θ` on `ℂ₊`
(`Set.EqOn.isUpperHalfPlaneInner_iff`).

An inner function is bounded by `1`, because it is the Poisson integral of its boundary function
(`TauCeti.IsUpperHalfPlaneInner.norm_le_one`). By the maximum principle it is either a constant
or of modulus less than `1` everywhere on `ℂ₊`
(`TauCeti.IsUpperHalfPlaneInner.exists_eqOn_const_or_forall_norm_lt_one`).

## Main results

* `DifferentiableOn.isUpperHalfPlaneInner_of_ae_continuousWithinAt`: a bounded holomorphic function
  that is continuous up to almost every real point, with modulus `1` there, is inner.
* `TauCeti.IsUpperHalfPlaneInner.mul`, `TauCeti.IsUpperHalfPlaneInner.pow`,
  `TauCeti.IsUpperHalfPlaneInner.prod`: products of inner functions are inner.
* `TauCeti.isUpperHalfPlaneInner_const_iff`, `TauCeti.isUpperHalfPlaneInner_cexp_iff`: a constant
  `c` is inner exactly when `|c| = 1`, and `e^{icz}` is inner exactly when `c ≥ 0`.
* `TauCeti.IsUpperHalfPlaneInner.exists_analyticOrderAt_eq_encard`: the zeros of an inner function
  in `ℂ₊`, listed with multiplicity.

## References

* J. B. Garnett, *Bounded Analytic Functions*, revised 1st ed., Springer (2007), Chapter II.
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
-/

public section

open Complex Filter MeasureTheory Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

namespace TauCeti

variable {θ φ : ℂ → ℂ}

/-- A function `θ` is **inner** on the upper half-plane when it is holomorphic and bounded there
and its boundary function has modulus `1` almost everywhere on `ℝ`. -/
def IsUpperHalfPlaneInner (θ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ θ upperHalfPlaneSet ∧ (∃ S : ℝ, ∀ z ∈ upperHalfPlaneSet, ‖θ z‖ ≤ S) ∧
    ∀ᵐ x : ℝ, ‖upperHalfPlaneBoundaryFun θ x‖ = 1

/-- The defining property of an inner function on the upper half-plane. -/
theorem isUpperHalfPlaneInner_iff : IsUpperHalfPlaneInner θ ↔
    DifferentiableOn ℂ θ upperHalfPlaneSet ∧ (∃ S : ℝ, ∀ z ∈ upperHalfPlaneSet, ‖θ z‖ ≤ S) ∧
      ∀ᵐ x : ℝ, ‖upperHalfPlaneBoundaryFun θ x‖ = 1 :=
  Iff.rfl

/-- Being inner only depends on the values in the upper half-plane. -/
theorem _root_.Set.EqOn.isUpperHalfPlaneInner_iff (h : EqOn θ φ upperHalfPlaneSet) :
    IsUpperHalfPlaneInner θ ↔ IsUpperHalfPlaneInner φ := by
  rw [TauCeti.isUpperHalfPlaneInner_iff, TauCeti.isUpperHalfPlaneInner_iff,
    differentiableOn_congr h, upperHalfPlaneBoundaryFun_congr h]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ exists_congr fun S ↦ ?_
  exact forall₂_congr fun z hz ↦ by rw [h hz]

/-- A bounded holomorphic function on `ℂ₊` that is continuous within the closed half-plane at
almost every real point, with a value of modulus `1` there, is inner. -/
theorem _root_.DifferentiableOn.isUpperHalfPlaneInner_of_ae_continuousWithinAt {S : ℝ}
    (hd : DifferentiableOn ℂ θ upperHalfPlaneSet) (hS : ∀ z ∈ upperHalfPlaneSet, ‖θ z‖ ≤ S)
    (h : ∀ᵐ x : ℝ, ContinuousWithinAt θ {z | 0 ≤ z.im} x ∧ ‖θ x‖ = 1) :
    IsUpperHalfPlaneInner θ := by
  refine ⟨hd, ⟨S, hS⟩, h.mono fun x hx ↦ ?_⟩
  rw [upperHalfPlaneBoundaryFun_eq_of_continuousWithinAt hx.1, hx.2]

namespace IsUpperHalfPlaneInner

/-- An inner function is holomorphic on the upper half-plane. -/
theorem differentiableOn (hθ : IsUpperHalfPlaneInner θ) :
    DifferentiableOn ℂ θ upperHalfPlaneSet :=
  hθ.1

/-- An inner function is analytic at each point of the open upper half-plane. -/
theorem analyticAt (hθ : IsUpperHalfPlaneInner θ) {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ θ z :=
  hθ.differentiableOn.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

/-- The boundary function of an inner function has modulus `1` almost everywhere. -/
theorem ae_norm_upperHalfPlaneBoundaryFun_eq_one (hθ : IsUpperHalfPlaneInner θ) :
    ∀ᵐ x : ℝ, ‖upperHalfPlaneBoundaryFun θ x‖ = 1 :=
  hθ.2.2

/-- An inner function is bounded by `1` on the upper half-plane. -/
theorem norm_le_one (hθ : IsUpperHalfPlaneInner θ) {z : ℂ} (hz : 0 < z.im) : ‖θ z‖ ≤ 1 := by
  obtain ⟨S, hS⟩ := hθ.2.1
  exact hθ.differentiableOn.norm_le_of_ae_norm_upperHalfPlaneBoundaryFun_le hS
    (hθ.ae_norm_upperHalfPlaneBoundaryFun_eq_one.mono fun _ hx ↦ hx.le) hz

/-- The product of two inner functions is inner. -/
theorem mul (hθ : IsUpperHalfPlaneInner θ) (hφ : IsUpperHalfPlaneInner φ) :
    IsUpperHalfPlaneInner (θ * φ) := by
  have hθ1 (z : ℂ) (hz : z ∈ upperHalfPlaneSet) : ‖θ z‖ ≤ 1 := hθ.norm_le_one hz
  have hφ1 (z : ℂ) (hz : z ∈ upperHalfPlaneSet) : ‖φ z‖ ≤ 1 := hφ.norm_le_one hz
  refine ⟨hθ.differentiableOn.mul hφ.differentiableOn, ⟨1, fun z hz ↦ ?_⟩, ?_⟩
  · rw [Pi.mul_apply, norm_mul]
    exact (mul_le_mul (hθ1 z hz) (hφ1 z hz) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · filter_upwards [upperHalfPlaneBoundaryFun_mul_ae_eq hθ.differentiableOn hθ1
      hφ.differentiableOn hφ1, hθ.ae_norm_upperHalfPlaneBoundaryFun_eq_one,
      hφ.ae_norm_upperHalfPlaneBoundaryFun_eq_one] with x hx h1 h2
    rw [hx, Pi.mul_apply, norm_mul, h1, h2, one_mul]

end IsUpperHalfPlaneInner

/-- A constant function is inner exactly when it has modulus `1`. -/
@[simp]
theorem isUpperHalfPlaneInner_const_iff {c : ℂ} :
    (IsUpperHalfPlaneInner fun _ ↦ c) ↔ ‖c‖ = 1 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.ae_norm_upperHalfPlaneBoundaryFun_eq_one.exists
    rwa [upperHalfPlaneBoundaryFun_const] at hx
  · exact fun h ↦ ⟨differentiableOn_const c, ⟨‖c‖, fun _ _ ↦ le_rfl⟩, .of_forall fun x ↦ by
      rwa [upperHalfPlaneBoundaryFun_const]⟩

/-- The constant function `1` is inner. -/
@[simp]
theorem isUpperHalfPlaneInner_one : IsUpperHalfPlaneInner 1 :=
  isUpperHalfPlaneInner_const_iff.2 norm_one

namespace IsUpperHalfPlaneInner

/-- A finite product of inner functions is inner. -/
theorem prod {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, IsUpperHalfPlaneInner (f i)) : IsUpperHalfPlaneInner (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsUpperHalfPlaneInner (fun _ _ ↦ mul) isUpperHalfPlaneInner_one h

/-- A power of an inner function is inner. -/
theorem pow (hθ : IsUpperHalfPlaneInner θ) (n : ℕ) : IsUpperHalfPlaneInner (θ ^ n) := by
  simpa using prod (s := Finset.range n) fun _ _ ↦ hθ

/-- An inner function is not identically zero on the upper half-plane. -/
theorem exists_ne_zero (hθ : IsUpperHalfPlaneInner θ) : ∃ z : ℂ, 0 < z.im ∧ θ z ≠ 0 := by
  by_contra! h
  have := (Set.EqOn.isUpperHalfPlaneInner_iff (φ := fun _ ↦ 0) fun z hz ↦ h z hz).1 hθ
  simp at this

/-- An inner function vanishes to finite order at each point of the upper half-plane. -/
theorem analyticOrderAt_ne_top (hθ : IsUpperHalfPlaneInner θ) {z : ℂ} (hz : 0 < z.im) :
    analyticOrderAt θ z ≠ ⊤ :=
  hθ.differentiableOn.analyticOrderAt_ne_top_of_upperHalfPlaneSet hθ.exists_ne_zero hz

/-- **The zeros of an inner function with multiplicity**: there is a family `(aᵢ)` of points of
`ℂ₊` in which each `z` in `ℂ₊` occurs exactly `ord_z θ` times. -/
theorem exists_analyticOrderAt_eq_encard (hθ : IsUpperHalfPlaneInner θ) :
    ∃ (ι : Type) (a : ι → ℂ), (∀ i, 0 < (a i).im) ∧
      ∀ z : ℂ, 0 < z.im → analyticOrderAt θ z = {i | a i = z}.encard :=
  TauCeti.exists_analyticOrderAt_eq_encard (U := upperHalfPlaneSet) fun _ ↦
    hθ.analyticOrderAt_ne_top

/-- **The maximum principle for inner functions**: an inner function either equals a constant of
modulus `1` on the upper half-plane, or has modulus less than `1` everywhere there. -/
theorem exists_eqOn_const_or_forall_norm_lt_one (hθ : IsUpperHalfPlaneInner θ) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ EqOn θ (fun _ ↦ c) upperHalfPlaneSet) ∨
      ∀ z : ℂ, 0 < z.im → ‖θ z‖ < 1 := by
  by_contra! ⟨h1, z, hz, h2⟩
  have hz1 : ‖θ z‖ = 1 := le_antisymm (hθ.norm_le_one hz) h2
  refine h1 (θ z) hz1 (Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet hθ.differentiableOn hz
    fun w hw ↦ ?_)
  simpa [hz1] using hθ.norm_le_one hw

end IsUpperHalfPlaneInner

/-- For real `c`, the function `e^{icz}` is inner exactly when `c ≥ 0`: its modulus is
`e^{-c Im z}`. -/
theorem isUpperHalfPlaneInner_cexp_iff {c : ℝ} :
    (IsUpperHalfPlaneInner fun z ↦ cexp (I * c * z)) ↔ 0 ≤ c := by
  have hn (z : ℂ) : ‖cexp (I * c * z)‖ = Real.exp (-(c * z.im)) := by simp [norm_exp]
  constructor
  · intro h
    have h1 := h.norm_le_one (z := I) (by simp)
    rw [hn, Real.exp_le_one_iff] at h1
    simpa using h1
  · intro hc
    have hd : Differentiable ℂ fun z ↦ cexp (I * c * z) := by fun_prop
    refine hd.differentiableOn.isUpperHalfPlaneInner_of_ae_continuousWithinAt (S := 1)
      (fun z hz ↦ ?_) (.of_forall fun x ↦ ⟨hd.continuous.continuousWithinAt, by simp [hn]⟩)
    rw [hn, Real.exp_le_one_iff]
    exact neg_nonpos.2 (mul_nonneg hc (le_of_lt hz))

end TauCeti
