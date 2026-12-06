/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import TauCeti.Geometry.Manifold.SmoothSingular.Stokes
public import TauCeti.Geometry.Symplectic.Prequantization.Exact
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Parallel transport on the exact prequantum line

In the global unit frame of `exactPrequantumConnection θ ℏ`, parallel transport along
a curve is multiplication by the phase with angle `-∫ θ / ℏ`. We differentiate this
phase and prove uniqueness of the parallel section with prescribed initial value.
On a loop this gives its line holonomy. Changing the primitive multiplies the holonomy
by the phase of the added form. When a loop bounds a smooth singular two-chain, its
angle is the integral of the symplectic form over that chain divided by `ℏ`, with positive sign
when `dθ = -ω`.

We use the connection convention of the exact line in Schottenloher, *Lecture Notes on
Geometric Quantization*, version 15.6, Example 7.3 and Remark 7.4, pp. 96–97, conjugated
and rescaled as in `exactPrequantumConnection`.
-/

public noncomputable section

open Set
open scoped ContDiff Manifold Real

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

section Transport

variable [IsManifold I 1 M] (θ : SmoothForm I M ℝ 1) (ℏ : ℝ) {γ : ℝ → M}

/-- The unitary multiplier for transport along a curve from time `a` to `b` in the global
unit frame of the exact prequantum line. Its angle is the negative scaled line integral. -/
def exactPrequantumTransport (γ : ℝ → M) (a b : ℝ) : Circle :=
  Circle.exp (-(pathIntegral θ.val γ a b / ℏ))

/-- The transport phase in terms of the oriented line integral. -/
theorem exactPrequantumTransport_def (γ : ℝ → M) (a b : ℝ) :
    exactPrequantumTransport θ ℏ γ a b = Circle.exp (-(pathIntegral θ.val γ a b / ℏ)) :=
  (rfl)

@[simp]
theorem exactPrequantumTransport_same (γ : ℝ → M) (a : ℝ) :
    exactPrequantumTransport θ ℏ γ a a = 1 := by
  simp [exactPrequantumTransport_def]

@[simp]
theorem exactPrequantumTransport_const (x : M) (a b : ℝ) :
    exactPrequantumTransport θ ℏ (fun _ ↦ x) a b = 1 := by
  simp [exactPrequantumTransport_def]

@[simp]
theorem exactPrequantumTransport_zero (γ : ℝ → M) (a b : ℝ) :
    exactPrequantumTransport (0 : SmoothForm I M ℝ 1) ℏ γ a b = 1 := by
  simp [exactPrequantumTransport_def]

/-- Reversing the interval inverts transport. -/
theorem exactPrequantumTransport_symm (γ : ℝ → M) (a b : ℝ) :
    exactPrequantumTransport θ ℏ γ b a = (exactPrequantumTransport θ ℏ γ a b)⁻¹ := by
  rw [exactPrequantumTransport_def, exactPrequantumTransport_def, pathIntegral_symm θ.val γ a b,
    neg_div, neg_neg, Circle.exp_neg, inv_inv]

/-- Transport composes across successive intervals on a `C¹` curve. -/
theorem exactPrequantumTransport_mul (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (a b c : ℝ) :
    exactPrequantumTransport θ ℏ γ a b * exactPrequantumTransport θ ℏ γ b c =
      exactPrequantumTransport θ ℏ γ a c := by
  have h := (θ.isSmoothForm.of_le (m := 0) bot_le).intervalIntegrable_apply_curveVelocity hγ
  simp only [exactPrequantumTransport_def, ← Circle.exp_add, ← neg_add, ← add_div,
    pathIntegral_add_adjacent (h a b) (h b c)]

/-- Adding a one-form multiplies transport by its phase. In particular, the holonomy
change from a closed change of primitive is determined by its periods. -/
theorem exactPrequantumTransport_add (β : SmoothForm I M ℝ 1) (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    (a b : ℝ) :
    exactPrequantumTransport (θ + β) ℏ γ a b =
      exactPrequantumTransport θ ℏ γ a b * exactPrequantumTransport β ℏ γ a b := by
  rw [exactPrequantumTransport_def, AddMemClass.coe_add, pathIntegral_add
    ((θ.isSmoothForm.of_le bot_le).intervalIntegrable_apply_curveVelocity hγ a b)
    ((β.isSmoothForm.of_le bot_le).intervalIntegrable_apply_curveVelocity hγ a b),
    add_div, neg_add, Circle.exp_add, exactPrequantumTransport_def, exactPrequantumTransport_def]

/-- At nonzero scale the holonomy is trivial exactly for periods in `2πℏℤ`. -/
theorem exactPrequantumTransport_eq_one_iff (hℏ : ℏ ≠ 0) (γ : ℝ → M) (a b : ℝ) :
    exactPrequantumTransport θ ℏ γ a b = 1 ↔
      ∃ n : ℤ, pathIntegral θ.val γ a b = n * (2 * π * ℏ) := by
  rw [exactPrequantumTransport_def, Circle.exp_neg, inv_eq_one, Circle.exp_eq_one]
  exact exists_congr fun n ↦ by rw [div_eq_iff hℏ, mul_assoc]

/-- The moving endpoint derivative of transport, with arbitrary initial fibre value `z`.
This is the parallel section equation in the global unit frame. -/
theorem hasDerivAt_exactPrequantumTransport_mul (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (a t : ℝ) (z : ℂ) :
    HasDerivAt (fun r ↦ (exactPrequantumTransport θ ℏ γ a r : ℂ) * z)
      (-((θ.val (γ t) ![Manifold.curveVelocity I γ t] / ℏ : ℝ) : ℂ) *
        (Complex.I * ((exactPrequantumTransport θ ℏ γ a t : ℂ) * z))) t := by
  have h := (θ.isSmoothForm.of_le (m := 0) bot_le).continuous_apply_curveVelocity hγ
  have hd := (((h.integral_hasStrictDerivAt a t).hasDerivAt.div_const ℏ).neg.ofReal_comp.mul_const
    Complex.I).cexp.mul_const z
  simp only [exactPrequantumTransport_def, Circle.coe_exp, pathIntegral_def,
    Matrix.vec_single_eq_const, Pi.neg_apply, Complex.ofReal_neg] at hd ⊢
  exact hd.congr_deriv (by ring)

/-- A differentiable section along a smooth curve is parallel at `t` exactly when its
derivative solves the scalar transport equation there. The connection is pulled back to
the parameter line, so the section can have arbitrary dependence on time. -/
theorem exactPrequantumConnection_mpullback_eq_zero_iff (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    {s : ℝ → ℂ} {t : ℝ} (hs : DifferentiableAt ℝ s t) :
    exactPrequantumConnection (SmoothForm.mpullback γ hγ θ) ℏ s t 1 = 0 ↔
      HasDerivAt s (-((θ.val (γ t) ![Manifold.curveVelocity I γ t] / ℏ : ℝ) : ℂ) *
        (Complex.I * s t)) t := by
  rw [exactPrequantumConnection_apply, SmoothForm.mpullback_apply_one,
    Manifold.curveVelocity_apply, Complex.real_smul, neg_mul, add_eq_zero_iff_eq_neg]
  -- Identify the unit tangent to the parameter line with the real number one.
  erw [mvfderiv_apply_one_eq_deriv s t]
  exact ⟨fun h ↦ h ▸ hs.hasDerivAt, fun h ↦ h.deriv⟩

/-- Uniqueness of transport on an interval, including one-sided parallel sections at its
endpoints. The quotient of a parallel section by the unitary transport phase is constant. -/
theorem eq_exactPrequantumTransport_mul_of_hasDerivWithinAt (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    {s : ℝ → ℂ} {a b : ℝ} (hs : ∀ t ∈ uIcc a b, HasDerivWithinAt s
      (-((θ.val (γ t) ![Manifold.curveVelocity I γ t] / ℏ : ℝ) : ℂ) * (Complex.I * s t))
      (uIcc a b) t) :
    s b = (exactPrequantumTransport θ ℏ γ a b : ℂ) * s a := by
  let P (t : ℝ) : ℂ := exactPrequantumTransport θ ℏ γ a t
  have hP (t : ℝ) : HasDerivAt P
      (-((θ.val (γ t) ![Manifold.curveVelocity I γ t] / ℏ : ℝ) : ℂ) * (Complex.I * P t)) t := by
    simpa only [P, mul_one] using hasDerivAt_exactPrequantumTransport_mul θ ℏ hγ a t 1
  have hzero (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivWithinAt (fun r ↦ s r / P r) 0 (uIcc a b) t := by
    refine ((hs t ht).fun_div (hP t).hasDerivWithinAt (Circle.coe_ne_zero _)).congr_deriv ?_
    ring
  have he := isPreconnected_uIcc.eq_of_hasDerivWithinAt_zero hzero right_mem_uIcc left_mem_uIcc
  simp only [P, exactPrequantumTransport_same, Circle.coe_one, div_one] at he
  exact (div_eq_iff (Circle.coe_ne_zero _)).mp he |>.trans (mul_comm ..)

/-- A section of the pulled-back exact line is parallel with value `z` at `a` if and only if
it is obtained by multiplying `z` by the transport phase. -/
theorem exactPrequantumConnection_parallel_iff (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (s : ℝ → ℂ) (a : ℝ) (z : ℂ) :
    (s a = z ∧ Differentiable ℝ s ∧
      ∀ t, exactPrequantumConnection (SmoothForm.mpullback γ hγ θ) ℏ s t 1 = 0) ↔
      s = fun t ↦ (exactPrequantumTransport θ ℏ γ a t : ℂ) * z := by
  have hγ₁ : ContMDiff 𝓘(ℝ) I 1 γ := hγ.of_le (by simp)
  constructor
  · rintro ⟨rfl, hs, hpar⟩
    funext b
    apply eq_exactPrequantumTransport_mul_of_hasDerivWithinAt θ ℏ hγ₁
    intro t _
    exact ((exactPrequantumConnection_mpullback_eq_zero_iff θ ℏ hγ (hs t)).1
      (hpar t)).hasDerivWithinAt
  · rintro rfl
    have hd := fun t ↦ hasDerivAt_exactPrequantumTransport_mul θ ℏ hγ₁ a t z
    exact ⟨by simp, fun t ↦ (hd t).differentiableAt, fun t ↦
      (exactPrequantumConnection_mpullback_eq_zero_iff θ ℏ hγ (hd t).differentiableAt).2 (hd t)⟩

end Transport

/-- **Holonomy of a bounding loop.** If the smooth singular one-simplex of the curve is
the boundary of an integral two-chain `c` and `dθ = -σ`, the line holonomy has angle
`∫_c σ / ℏ`. The sign uses the boundary orientation of `c`. -/
theorem exactPrequantumTransport_of_boundary_eq_ofCurve {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] (θ : SmoothForm I M ℝ 1) {σ : RoughForm I M ℝ 2}
    (hθ : mextDeriv θ.val = -σ) (ℏ : ℝ) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (c : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).X 2)
    (hc : (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).d 2 1).hom c =
      ((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := ModuleCat.of ℤ ℤ)
        (SmoothSimplex.ofCurve hγ)).hom 1) :
    exactPrequantumTransport θ ℏ γ 0 1 = Circle.exp ((integrationCochain σ).hom c / ℏ) := by
  have h := integrationCochain_d_apply (θ.isSmoothForm.of_le (by simp)) c
  rw [hc, integrationCochain_ιChainComplex, one_smul, SmoothSimplex.integral_ofCurve, hθ,
    integrationCochain_neg] at h
  rw [exactPrequantumTransport_def, h, ModuleCat.hom_neg, LinearMap.neg_apply, neg_div, neg_neg]

/-- A constant multiple of the angular form on `ℝ / pℤ` contributes the indicated phase on
one circuit. For period one and coefficient `ℏ/2`, its angle is `-1/2` at nonzero scale. -/
theorem exactPrequantumTransport_smul_timeForm (p : ℝ) [Fact (0 < p)] (c ℏ : ℝ) :
    exactPrequantumTransport (c • AddCircle.timeForm p) ℏ ((↑) : ℝ → AddCircle p) 0 p =
      Circle.exp (-(c * p / ℏ)) := by
  simp [exactPrequantumTransport_def, AddCircle.pathIntegral_timeForm_coe]

end TauCeti
