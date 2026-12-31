/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import TauCeti.Analysis.Complex.CauchyRiemann.StandardFrame.Basic
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Autonomous
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Semilinear
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Pseudoholomorphic discs through prescribed points of a given disc

Let `J` be a `C¹` almost complex structure near `0` in a finite-dimensional complex inner product
space `F`, with `J(0) = i`, and let `V` be a small `J`-holomorphic disc in `F`, that is, a solution
on the unit disc of

`∂ₛV + J(V) ∂ₜV = 0`.

For a polynomial `P ≠ 0` this file constructs `J`-holomorphic discs `u_c`, for `c ∈ F`, which agree
with `V` at all zeros of `P`, and for small `c` are close to `V + c P`. So `V` can be moved in every
direction while any finite set of its points is held fixed. The bound on the size of `V` does not
depend on `P`: only the range of the parameter `c` does.

**Dividing by `P`.** Let `M(z)` be the frame along `V` that turns `i` into `J(V(z))`, so that
`J(V) M = M i`. Put `u = V + M (P g)`. For a map `g : ℂ → F` this disc agrees with `V` at the zeros
of `P`. Since `P` is holomorphic, the Cauchy–Riemann equation for `u` is an equation
`P ∂bar g = R(z, g, ∂bar g, ∂g)`, where the difference of two values of `R` is at most `|P|` times a
small multiple of the difference of the arguments. Hence the quotient `R / P` is Lipschitz in
`(g, ∂bar g, ∂g)` with a small constant, although it need not be continuous in `z` at the zeros of
`P`. The equation `∂bar g = R / P` is solved in `L³` near every small constant `c`
(`TauCeti.exists_pos_forall_exists_ae_eq_indicator_apply_add_cauchyTransform`).

**Regularity.** The disc `u_c` obtained in this way is continuous and is a weak solution of the
Cauchy–Riemann equation, with derivative in `L³`. As `3 > 2`, it is `C¹`, and its derivative
converges locally uniformly to that of `V` as `c → 0`.

## Main results

* `TauCeti.exists_pos_forall_exists_forall_eval_eq_zero_eq`: the family `u_c`, with
  `u_c - u_{c'} = P (c - c')` up to an error `κ |P| ‖c - c'‖`, for any prescribed `κ > 0`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6 (small pseudoholomorphic discs and their
  intersections with the support of a limit).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix B (elliptic regularity of the Cauchy–Riemann
  equation).
-/

public section

noncomputable section

open Complex Metric Set Filter MeasureTheory
open scoped ENNReal NNReal Topology Polynomial

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

section Pointwise

/-- The derivative `∂ₜu`, for `u = V + M (P g)`, in terms of `h = ∂bar g` and `k = ∂g`, where `Vt`,
`Mt` are the derivatives of `V`, `M` in the direction `i` and `P'` is the derivative of `P`. -/
private def dt (Vt : F) (M Mt : F →L[ℝ] F) (P P' : ℂ) (g h k : F) : F :=
  Vt + Mt (P • g) + M (I • P' • g + P • I • (k - h))

/-- The right side of the equation for `2 P ∂bar g`, at one point: `J₁ = J V` is the structure at
`V`, and `Y = Mₛ + J₁ Mₜ`. -/
private def numerator (J : F → F →L[ℝ] F) (V Vt : F) (M Mt Y : F →L[ℝ] F) (P P' : ℂ)
    (g h k : F) : F :=
  (J V (I • P • h) + P • h) - (J (V + M (P • g)) - J V) (dt Vt M Mt P P' g h k) - Y (P • g)

/-- The right side of the equation for `∂bar g`, at one point. -/
private def quotientRHS (J : F → F →L[ℝ] F) (V Vt : F) (M Mt Y : F →L[ℝ] F) (P P' : ℂ)
    (g h k : F) : F :=
  P⁻¹ • (2 : ℝ)⁻¹ • numerator J V Vt M Mt Y P P' g h k

variable {J : F → F →L[ℝ] F} {V Vt Vs : F} {M Ms Mt Y : F →L[ℝ] F} {P P' : ℂ} {g g' h h' k k' : F}
  {a b ℓ m ρ : ℝ}

private theorem quotientRHS_zero : quotientRHS J V Vt M Mt Y P P' 0 0 0 = 0 := by
  simp [quotientRHS, numerator]

private theorem norm_dt_le (hM : ‖M‖ ≤ 2) (hMt : ‖Mt‖ ≤ m) (hP : ‖P‖ ≤ ρ)
    (hP' : ‖P'‖ ≤ ρ) :
    ‖dt Vt M Mt P P' g h k‖ ≤ ‖Vt‖ + m * ρ * ‖g‖ + 2 * ρ * (‖g‖ + ‖h‖ + ‖k‖) := by
  have hρ : 0 ≤ ρ := (norm_nonneg P).trans hP
  have h1 : ‖Mt (P • g)‖ ≤ m * ρ * ‖g‖ := by
    refine (Mt.le_of_opNorm_le hMt _).trans ?_
    rw [norm_smul, mul_assoc]
    have := (norm_nonneg _).trans hMt
    gcongr
  have h2 : ‖M (I • P' • g + P • I • (k - h))‖ ≤ 2 * (ρ * ‖g‖ + ρ * (‖k‖ + ‖h‖)) := by
    refine (M.le_of_opNorm_le hM _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
    gcongr
    exact norm_sub_le _ _
  exact (norm_add₃_le).trans (by linarith)

private theorem dt_sub_dt : dt Vt M Mt P P' g h k - dt Vt M Mt P P' g' h' k' =
    dt 0 M Mt P P' (g - g') (h - h') (k - k') := by
  simp only [dt, smul_sub, map_add, map_sub]
  abel

private theorem norm_apply_smul_le (hM : ‖M‖ ≤ 2) (x : F) : ‖M (P • x)‖ ≤ 2 * ‖P‖ * ‖x‖ := by
  refine (M.le_of_opNorm_le hM _).trans_eq ?_
  rw [norm_smul, mul_assoc]

private theorem numerator_sub_numerator :
    numerator J V Vt M Mt Y P P' g h k - numerator J V Vt M Mt Y P P' g' h' k' =
      (J V (I • P • (h - h')) + P • (h - h')) -
        (J (V + M (P • g)) - J (V + M (P • g'))) (dt Vt M Mt P P' g h k) -
          (J (V + M (P • g')) - J V) (dt 0 M Mt P P' (g - g') (h - h') (k - k')) -
            Y (P • (g - g')) := by
  rw [← dt_sub_dt (Vt := Vt)]
  simp only [numerator, smul_sub, map_sub, sub_apply]
  abel

/-- The numerators differ by `O(|P|)`: the nonlinear term carries the factor
`J(V + M (P g)) - J(V) = O(|P|)`. -/
private theorem norm_numerator_sub_le (hJ0 : ∀ v, ‖J V (I • v) + v‖ ≤ a * ‖v‖)
    (hJ : ∀ g g' : F, ‖g‖ ≤ 1 → ‖g'‖ ≤ 1 →
      ‖J (V + M (P • g)) - J (V + M (P • g'))‖ ≤ ℓ * ‖M (P • g) - M (P • g')‖)
    (hℓ : 0 ≤ ℓ) (hM : ‖M‖ ≤ 2) (hY : ‖Y‖ ≤ m) (hg : ‖g‖ ≤ 1) (hg' : ‖g'‖ ≤ 1) {x x' : ℝ}
    (hX : ‖dt Vt M Mt P P' g h k‖ ≤ x)
    (hX' : ‖dt 0 M Mt P P' (g - g') (h - h') (k - k')‖ ≤ x') :
    ‖numerator J V Vt M Mt Y P P' g h k - numerator J V Vt M Mt Y P P' g' h' k'‖ ≤
      ‖P‖ * (a * ‖h - h'‖ + 2 * ℓ * ‖g - g'‖ * x + 2 * ℓ * x' + m * ‖g - g'‖) := by
  have hΔ' : ‖J (V + M (P • g')) - J V‖ ≤ 2 * ℓ * ‖P‖ := by
    have h1 := hJ g' 0 hg' (by simp)
    rw [smul_zero, map_zero, add_zero, sub_zero] at h1
    refine h1.trans ?_
    have := (norm_apply_smul_le (P := P) hM g').trans (mul_le_of_le_one_right (by positivity) hg')
    calc _ ≤ ℓ * (2 * ‖P‖) := by gcongr
      _ = _ := by ring
  have hΔΔ : ‖J (V + M (P • g)) - J (V + M (P • g'))‖ ≤ 2 * ℓ * ‖P‖ * ‖g - g'‖ := by
    refine (hJ g g' hg hg').trans ?_
    rw [← map_sub, ← smul_sub]
    calc _ ≤ ℓ * (2 * ‖P‖ * ‖g - g'‖) := by gcongr; exact norm_apply_smul_le hM _
      _ = _ := by ring
  have h1 : ‖J V (I • P • (h - h')) + P • (h - h')‖ ≤ ‖P‖ * (a * ‖h - h'‖) :=
    (hJ0 _).trans_eq (by rw [norm_smul]; ring)
  have h2 := (ContinuousLinearMap.le_of_opNorm_le _ hΔΔ (dt Vt M Mt P P' g h k)).trans
    (mul_le_mul_of_nonneg_left hX (by positivity))
  have h3 := (ContinuousLinearMap.le_of_opNorm_le _ hΔ'
    (dt 0 M Mt P P' (g - g') (h - h') (k - k'))).trans
    (mul_le_mul_of_nonneg_left hX' (by positivity))
  have h4 : ‖Y (P • (g - g'))‖ ≤ ‖P‖ * (m * ‖g - g'‖) :=
    (Y.le_of_opNorm_le hY _).trans_eq (by rw [norm_smul]; ring)
  rw [numerator_sub_numerator]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)) h4).trans_eq ?_)
  ring

/-- **The Lipschitz bound after division by `P`.** The factor `|P|` of the difference of the
numerators absorbs the division. -/
private theorem norm_quotientRHS_sub_le (hJ0 : ∀ v, ‖J V (I • v) + v‖ ≤ a * ‖v‖)
    (hJ : ∀ g g' : F, ‖g‖ ≤ 1 → ‖g'‖ ≤ 1 →
      ‖J (V + M (P • g)) - J (V + M (P • g'))‖ ≤ ℓ * ‖M (P • g) - M (P • g')‖)
    (hℓ : 0 ≤ ℓ) (ha : 0 ≤ a) (hM : ‖M‖ ≤ 2) (hMt : ‖Mt‖ ≤ m) (hY : ‖Y‖ ≤ m) (hP : ‖P‖ ≤ ρ)
    (hP' : ‖P'‖ ≤ ρ) (hVt : ‖Vt‖ ≤ b) (hg : ‖g‖ ≤ 1) (hg' : ‖g'‖ ≤ 1) :
    ‖quotientRHS J V Vt M Mt Y P P' g h k - quotientRHS J V Vt M Mt Y P P' g' h' k'‖ ≤
      (a + 2 * ℓ * (b + m * ρ + 2 * ρ) + m) *
        (‖g - g'‖ * (1 + ‖h‖ + ‖k‖) + ‖h - h'‖ + ‖k - k'‖) := by
  have hρ : 0 ≤ ρ := (norm_nonneg P).trans hP
  have hm : 0 ≤ m := (norm_nonneg _).trans hMt
  have hb : 0 ≤ b := (norm_nonneg _).trans hVt
  set β := b + m * ρ + 2 * ρ
  have hβ0 : 0 ≤ β := by positivity
  set T := ‖g - g'‖ * (1 + ‖h‖ + ‖k‖) + ‖h - h'‖ + ‖k - k'‖
  have hT0 : 0 ≤ T := by positivity
  have hgT : 0 ≤ ‖g - g'‖ * (‖h‖ + ‖k‖) := by positivity
  have hX : ‖dt Vt M Mt P P' g h k‖ ≤ β * (1 + ‖h‖ + ‖k‖) := by
    refine (norm_dt_le hM hMt hP hP').trans ?_
    have h1 : m * ρ * ‖g‖ ≤ m * ρ := mul_le_of_le_one_right (by positivity) hg
    have h2 : 2 * ρ * ‖g‖ ≤ 2 * ρ := mul_le_of_le_one_right (by positivity) hg
    have h3 : 0 ≤ (b + m * ρ) * (‖h‖ + ‖k‖) := by positivity
    linarith
  have hX' : ‖dt 0 M Mt P P' (g - g') (h - h') (k - k')‖ ≤ β * T := by
    refine (norm_dt_le hM hMt hP hP').trans ?_
    rw [norm_zero, zero_add]
    have h1 : 0 ≤ b * ‖g - g'‖ + (b + m * ρ) * (‖h - h'‖ + ‖k - k'‖) := by positivity
    have h2 := mul_nonneg hβ0 hgT
    linarith
  rw [quotientRHS, quotientRHS, ← smul_sub, ← smul_sub, norm_smul,
    norm_smul, norm_inv, norm_inv, Real.norm_ofNat]
  rcases eq_or_ne P 0 with rfl | hP0
  · simp only [norm_zero, inv_zero, zero_mul]
    positivity
  rw [inv_mul_le_iff₀ (norm_pos_iff.2 hP0), inv_mul_le_iff₀ two_pos]
  refine (norm_numerator_sub_le hJ0 hJ hℓ hM hY hg hg' hX hX').trans ?_
  rw [mul_left_comm 2]
  gcongr
  have h5 := mul_nonneg ha (by positivity : 0 ≤ ‖g - g'‖ * (1 + ‖h‖ + ‖k‖) + ‖k - k'‖)
  have h6 := mul_nonneg hm (by positivity : 0 ≤ ‖g - g'‖ * (‖h‖ + ‖k‖) + ‖h - h'‖ + ‖k - k'‖)
  have h7 : 0 ≤ 2 * ℓ * β * (‖h - h'‖ + ‖k - k'‖) := by positivity
  linarith [mul_nonneg ha hT0, mul_nonneg hm hT0]

/-- **The equation for `∂bar g` is the Cauchy–Riemann equation for `u = V + M (P g)`**, where `P`
does not vanish. Here `J(V) M = M i`, and `Vₛ + J(V) Vₜ = 0`. -/
private theorem add_apply_dt_eq_zero (hP : P ≠ 0) (hV : Vs + J V Vt = 0)
    (hMI : ∀ v, J V (M v) = M (I • v)) (hM : ∀ v, M v = (2 : ℝ)⁻¹ • (v - J V (I • v)))
    (hh : h = quotientRHS J V Vt M Mt (Ms + J V ∘L Mt) P P' g h k) :
    (Vs + Ms (P • g) + M (P' • g + P • (k + h))) +
      J (V + M (P • g)) (dt Vt M Mt P P' g h k) = 0 := by
  set X := dt Vt M Mt P P' g h k with hX
  have h1 : (2 : ℝ) • P • h = (J V (I • P • h) + P • h) - (J (V + M (P • g)) - J V) X -
      (Ms + J V ∘L Mt) (P • g) := by
    conv_lhs => rw [hh, quotientRHS, numerator]
    rw [smul_inv_smul₀ hP, smul_inv_smul₀ two_ne_zero]
  have h2 : (2 : ℝ) • M (P • h) = P • h - J V (I • P • h) := by
    rw [hM, smul_inv_smul₀ two_ne_zero]
  have h3 : J V X = J V Vt + J V (Mt (P • g)) + M (-(P' • g) - P • (k - h)) := by
    rw [hX, dt, map_add, map_add, hMI]
    have hII (v : F) : I • I • v = -v := by rw [smul_smul, I_mul_I, neg_one_smul]
    rw [smul_add, hII, smul_comm P I, hII, ← sub_eq_add_neg]
  have h4 : J (V + M (P • g)) X = (J (V + M (P • g)) - J V) X + J V X := by
    rw [sub_apply, sub_add_cancel]
  have h5 : (J (V + M (P • g)) - J V) X = -((2 : ℝ) • M (P • h)) - (Ms + J V ∘L Mt) (P • g) := by
    rw [h2]
    linear_combination (norm := module) (1 : ℝ) • h1
  rw [h4, h5, h3]
  simp only [add_apply, ContinuousLinearMap.comp_apply, map_add, map_sub, map_neg, smul_add,
    smul_sub, two_smul]
  linear_combination (norm := module) (1 : ℝ) • hV

end Pointwise

section Family

/-- A `J`-holomorphic disc `V` near `0`, where `J` is standard at `0`, with the constants of the
estimates: on the ball of radius `R` the structure `J` is `a`-close to `J(0) = i` and has derivative
at most `ℓ`, and `V` has derivative at most `b`. -/
private structure IsSmallDisc (J : F → F →L[ℝ] F) (V : ℂ → F) (R a ℓ b : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 J (ball 0 R)
  apply_zero : ∀ v, J 0 v = I • v
  apply_apply : ∀ x ∈ ball (0 : F) R, ∀ v, J x (J x v) = -v
  norm_sub_le : ∀ x ∈ ball (0 : F) R, ‖J x - J 0‖ ≤ a
  norm_fderiv_le : ∀ x ∈ ball (0 : F) R, ‖fderiv ℝ J x‖ ≤ ℓ
  le_one : a ≤ 1
  disc : ContDiffOn ℝ 1 V (ball 0 1)
  norm_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖V z‖ < R / 2
  norm_fderiv_disc_le : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ b
  cauchyRiemann : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ V z 1 + J (V z) (fderiv ℝ V z I) = 0

/-- The frame `M(z) = (1 - J(V z) J(0)) / 2` along the disc `V`, which intertwines `i` with
`J(V z)`. -/
private def frameAlong (J : F → F →L[ℝ] F) (V : ℂ → F) (z : ℂ) : F →L[ℝ] F :=
  standardFrame J 0 (.refl ℝ F) (V z)

namespace IsSmallDisc

variable {J : F → F →L[ℝ] F} {V : ℂ → F} {R a b ℓ : ℝ} {z : ℂ}

private theorem mem_ball (hV : IsSmallDisc J V R a ℓ b) (hz : z ∈ ball (0 : ℂ) 1) :
    V z ∈ ball (0 : F) R := by
  have h := hV.norm_lt z hz
  rw [mem_ball_zero_iff]
  linarith [norm_nonneg (V z)]

private theorem nonneg_slope (hV : IsSmallDisc J V R a ℓ b) (hz : z ∈ ball (0 : ℂ) 1) : 0 ≤ ℓ :=
  (norm_nonneg (fderiv ℝ J (V z))).trans (hV.norm_fderiv_le _ (hV.mem_ball hz))

private theorem nonneg_disc (hV : IsSmallDisc J V R a ℓ b) (hz : z ∈ ball (0 : ℂ) 1) : 0 ≤ b :=
  (norm_nonneg (fderiv ℝ V z)).trans (hV.norm_fderiv_disc_le _ hz)

private theorem frameAlong_apply (hV : IsSmallDisc J V R a ℓ b) (z : ℂ) (v : F) :
    frameAlong J V z v = (2 : ℝ)⁻¹ • (v - J (V z) (I • v)) := by
  rw [frameAlong, standardFrame_apply, ContinuousLinearEquiv.refl_apply, hV.apply_zero]

private theorem apply_frameAlong (hV : IsSmallDisc J V R a ℓ b) (hz : z ∈ ball (0 : ℂ) 1) (v : F) :
    J (V z) (frameAlong J V z v) = frameAlong J V z (I • v) :=
  congr($(comp_standardFrame (z₀ := 0) (Φ₁ := .refl ℝ F)
    (ContinuousLinearMap.ext (hV.apply_apply _ (hV.mem_ball hz)))
    (ContinuousLinearMap.ext hV.apply_zero)) v)

private theorem norm_apply_I_smul_add_le (hV : IsSmallDisc J V R a ℓ b)
    (hz : z ∈ ball (0 : ℂ) 1) (v : F) : ‖J (V z) (I • v) + v‖ ≤ a * ‖v‖ := by
  have h : J (V z) (I • v) + v = (J (V z) - J 0) (I • v) := by
    rw [sub_apply, hV.apply_zero, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add]
  rw [h]
  refine (ContinuousLinearMap.le_of_opNorm_le _ (hV.norm_sub_le _ (hV.mem_ball hz)) _).trans_eq ?_
  rw [norm_smul, Complex.norm_I, one_mul]

private theorem norm_frameAlong_sub_le (hV : IsSmallDisc J V R a ℓ b)
    (hz : z ∈ ball (0 : ℂ) 1) (v : F) : ‖frameAlong J V z v - v‖ ≤ a * ‖v‖ := by
  have h : frameAlong J V z v - v = -((2 : ℝ)⁻¹ • (J (V z) (I • v) + v)) := by
    rw [hV.frameAlong_apply]
    module
  have h1 := hV.norm_apply_I_smul_add_le hz v
  rw [h, norm_neg, norm_smul, norm_inv, Real.norm_ofNat]
  linarith [norm_nonneg (J (V z) (I • v) + v)]

private theorem norm_frameAlong_le (hV : IsSmallDisc J V R a ℓ b) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖frameAlong J V z‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v ↦ ?_
  have h1 := norm_le_norm_add_norm_sub' (frameAlong J V z v) v
  have h2 := hV.norm_frameAlong_sub_le hz v
  nlinarith [norm_nonneg v, hV.le_one]

private theorem differentiableAt_disc (hV : IsSmallDisc J V R a ℓ b) (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℝ V z :=
  (hV.disc.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hz)

private theorem contDiffOn_frameAlong (hV : IsSmallDisc J V R a ℓ b) :
    ContDiffOn ℝ 1 (frameAlong J V) (ball 0 1) :=
  hV.contDiffOn.standardFrame.comp hV.disc fun _ hz ↦ hV.mem_ball hz

private theorem norm_fderiv_frameAlong_le (hV : IsSmallDisc J V R a ℓ b)
    (hz : z ∈ ball (0 : ℂ) 1) : ‖fderiv ℝ (frameAlong J V) z‖ ≤ ℓ * b := by
  have hℓ := hV.nonneg_slope hz
  have hb := hV.nonneg_disc hz
  have hdJ (x) (hx : x ∈ ball (0 : F) R) : DifferentiableAt ℝ J x :=
    (hV.contDiffOn.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hx)
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  -- The frame is an affine function of `J ∘ V`, of slope at most `1/2`.
  have hV1 : ∀ᶠ w in 𝓝 z, w ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds hz
  filter_upwards [hV1] with w hw
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hVl : ‖V w - V z‖ ≤ b * ‖w - z‖ := (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ hV.differentiableAt_disc hx) hV.norm_fderiv_disc_le hz hw
  have hJl : ‖J (V w) - J (V z)‖ ≤ ℓ * ‖V w - V z‖ :=
    (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le hdJ hV.norm_fderiv_le (hV.mem_ball hz)
      (hV.mem_ball hw)
  have h : (frameAlong J V w - frameAlong J V z) v =
      -((2 : ℝ)⁻¹ • (J (V w) - J (V z)) (I • v)) := by
    rw [sub_apply, hV.frameAlong_apply, hV.frameAlong_apply, sub_apply]
    module
  rw [h, norm_neg, norm_smul, norm_inv, Real.norm_ofNat]
  have h1 : ‖(J (V w) - J (V z)) (I • v)‖ ≤ ℓ * (b * ‖w - z‖) * ‖v‖ :=
    (ContinuousLinearMap.le_of_opNorm_le _ (hJl.trans (mul_le_mul_of_nonneg_left hVl hℓ))
      _).trans_eq (by
      rw [norm_smul, Complex.norm_I, one_mul])
  have h2 : 0 ≤ ℓ * (b * ‖w - z‖) * ‖v‖ := by positivity
  linarith

/-- The right side of the equation for `∂bar g`, along the disc `V`. -/
private def nonlinearity (J : F → F →L[ℝ] F) (V : ℂ → F) (P : ℂ[X]) (z : ℂ) (g h k : F) : F :=
  quotientRHS J (V z) (fderiv ℝ V z I) (frameAlong J V z) (fderiv ℝ (frameAlong J V) z I)
    (fderiv ℝ (frameAlong J V) z 1 + J (V z) ∘L fderiv ℝ (frameAlong J V) z I) (P.eval z)
    (P.derivative.eval z) g h k

variable {P : ℂ[X]} {ρ : ℝ}

/-- The perturbed points `V + M (P g)` stay in the ball where `J` is controlled. -/
private theorem add_frameAlong_mem_ball (hV : IsSmallDisc J V R a ℓ b) (hρR : 4 * ρ ≤ R)
    (hz : z ∈ ball (0 : ℂ) 1) (hP : ‖P.eval z‖ ≤ ρ) {g : F} (hg : ‖g‖ ≤ 1) :
    V z + frameAlong J V z (P.eval z • g) ∈ ball (0 : F) R := by
  have h1 : ‖frameAlong J V z (P.eval z • g)‖ ≤ 2 * ρ := by
    refine (ContinuousLinearMap.le_of_opNorm_le _ (hV.norm_frameAlong_le hz) _).trans ?_
    rw [norm_smul]
    gcongr
    exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans hP
  rw [mem_ball_zero_iff]
  linarith [norm_add_le (V z) (frameAlong J V z (P.eval z • g)), hV.norm_lt z hz]

private theorem norm_nonlinearity_sub_le (hV : IsSmallDisc J V R a ℓ b) (hρR : 4 * ρ ≤ R)
    (hz : z ∈ ball (0 : ℂ) 1) (hP : ‖P.eval z‖ ≤ ρ) (hP' : ‖P.derivative.eval z‖ ≤ ρ)
    {g g' h h' k k' : F} (hg : ‖g‖ ≤ 1) (hg' : ‖g'‖ ≤ 1) :
    ‖nonlinearity J V P z g h k - nonlinearity J V P z g' h' k'‖ ≤
      (a + 2 * ℓ * (b + 3 * (ℓ * b) * ρ + 2 * ρ) + 3 * (ℓ * b)) *
        (‖g - g'‖ * (1 + ‖h‖ + ‖k‖) + ‖h - h'‖ + ‖k - k'‖) := by
  have hℓ := hV.nonneg_slope hz
  have hb := hV.nonneg_disc hz
  have ha : 0 ≤ a := (norm_nonneg _).trans (hV.norm_sub_le _ (hV.mem_ball hz))
  have hDM (v : ℂ) (hv : ‖v‖ = 1) : ‖fderiv ℝ (frameAlong J V) z v‖ ≤ ℓ * b :=
    (ContinuousLinearMap.le_of_opNorm_le _ (hV.norm_fderiv_frameAlong_le hz) v).trans_eq
      (by rw [hv, mul_one])
  have hJz : ‖J (V z)‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v ↦ ?_
    have h1 : J (V z) v = (J (V z) - J 0) v + I • v := by
      rw [sub_apply, hV.apply_zero, sub_add_cancel]
    have h2 := ContinuousLinearMap.le_of_opNorm_le _ (hV.norm_sub_le _ (hV.mem_ball hz)) v
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    nlinarith [norm_nonneg v, hV.le_one]
  refine norm_quotientRHS_sub_le (hV.norm_apply_I_smul_add_le hz) (fun x x' hx hx' ↦ ?_) hℓ ha
    (hV.norm_frameAlong_le hz) ((hDM I Complex.norm_I).trans (by linarith [mul_nonneg hℓ hb])) ?_ hP
    hP' ?_ hg hg'
  · refine ((convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ (hV.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds hy)) hV.norm_fderiv_le (hV.add_frameAlong_mem_ball hρR hz hP hx')
          (hV.add_frameAlong_mem_ball hρR hz hP hx)).trans_eq ?_
    rw [add_sub_add_left_eq_sub]
  · refine (norm_add_le _ _).trans ?_
    have h1 : ‖J (V z) ∘L fderiv ℝ (frameAlong J V) z I‖ ≤ 2 * (ℓ * b) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hDM I Complex.norm_I)
    linarith [hDM 1 norm_one]
  · exact (ContinuousLinearMap.le_of_opNorm_le _ (hV.norm_fderiv_disc_le _ hz) I).trans_eq
      (by rw [Complex.norm_I, mul_one])

/-- The nonlinearity is measurable along continuous `g` and measurable `h`, `k`. -/
private theorem aestronglyMeasurable_nonlinearity [FiniteDimensional ℂ F]
    (hV : IsSmallDisc J V R a ℓ b)
    (hρR : 4 * ρ ≤ R) (hP : ∀ z ∈ ball (0 : ℂ) 1, ‖P.eval z‖ ≤ ρ) {g h k : ℂ → F}
    (hg : Continuous g) (hg1 : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1)
    (hh : AEStronglyMeasurable h volume) (hk : AEStronglyMeasurable k volume) :
    AEStronglyMeasurable (fun z ↦ nonlinearity J V P z (g z) (h z) (k z))
      (volume.restrict (ball 0 1)) := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have hPc (Q : ℂ[X]) : Continuous fun z ↦ Q.eval z := Q.continuous
  have hM := hV.contDiffOn_frameAlong
  have hDM := hM.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hDV := hV.disc.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hJV : ContinuousOn (fun z ↦ J (V z)) (ball 0 1) :=
    hV.contDiffOn.continuousOn.comp hV.disc.continuousOn fun _ hz ↦ hV.mem_ball hz
  have hw : ContinuousOn (fun z ↦ P.eval z • g z) (ball 0 1) :=
    ((hPc P).smul hg).continuousOn
  have hJu : ContinuousOn (fun z ↦ J (V z + frameAlong J V z (P.eval z • g z))) (ball 0 1) :=
    hV.contDiffOn.continuousOn.comp (hV.disc.continuousOn.add (hM.continuousOn.clm_apply hw))
      fun z hz ↦ hV.add_frameAlong_mem_ball hρR hz (hP z hz) (hg1 z hz)
  have hb : MeasurableSet (ball (0 : ℂ) 1) := measurableSet_ball
  replace hh := hh.restrict (s := ball 0 1)
  replace hk := hk.restrict (s := ball 0 1)
  have hPm := ((hPc P).aestronglyMeasurable (μ := volume)).restrict (s := ball (0 : ℂ) 1)
  have hJm := hJV.aestronglyMeasurable (μ := volume) hb
  have hwm := hw.aestronglyMeasurable (μ := volume) hb
  have hDtm := (hDM.clm_apply (continuousOn_const (c := I))).aestronglyMeasurable (μ := volume) hb
  have hD1m := (hDM.clm_apply (continuousOn_const (c := (1 : ℂ)))).aestronglyMeasurable
    (μ := volume) hb
  have happ {L : ℂ → F →L[ℝ] F} {v : ℂ → F}
      (hL : AEStronglyMeasurable L (volume.restrict (ball 0 1)))
      (hv : AEStronglyMeasurable v (volume.restrict (ball 0 1))) :
      AEStronglyMeasurable (fun z ↦ L z (v z)) (volume.restrict (ball 0 1)) :=
    (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).aestronglyMeasurable_comp₂ hL hv
  have hdt : AEStronglyMeasurable (fun z ↦ dt (fderiv ℝ V z I) (frameAlong J V z)
      (fderiv ℝ (frameAlong J V) z I) (P.eval z) (P.derivative.eval z) (g z) (h z) (k z))
      (volume.restrict (ball 0 1)) :=
    (((hDV.clm_apply (continuousOn_const (c := I))).aestronglyMeasurable hb).add
      (happ hDtm hwm)).add (happ (hM.continuousOn.aestronglyMeasurable hb)
        ((((hPc P.derivative).smul hg).const_smul I).aestronglyMeasurable.restrict.add
          (hPm.smul ((hk.sub hh).const_smul I))))
  exact hPm.inv₀.smul ((((happ hJm ((hPm.smul hh).const_smul I)).add (hPm.smul hh)).sub
    (happ ((hJu.aestronglyMeasurable hb).sub hJm) hdt)).sub
      ((happ hD1m hwm).add (happ hJm (happ hDtm hwm))) |>.const_smul (2 : ℝ)⁻¹)

/-- The operator `Ψ(z) = M(z) P(z)`, so that `u = V + Ψ g`. -/
private def twist (J : F → F →L[ℝ] F) (V : ℂ → F) (P : ℂ[X]) (z : ℂ) : F →L[ℝ] F :=
  frameAlong J V z ∘L (P.eval z • ContinuousLinearMap.id ℝ F)

private theorem twist_apply (z : ℂ) (v : F) :
    twist J V P z v = frameAlong J V z (P.eval z • v) := rfl

private theorem contDiffOn_twist (hV : IsSmallDisc J V R a ℓ b) :
    ContDiffOn ℝ 1 (twist J V P) (ball 0 1) :=
  hV.contDiffOn_frameAlong.clm_comp
    (((by simpa using P.contDiff_aeval (𝕜 := ℂ) 1 : ContDiff ℂ 1 fun z ↦ P.eval z).restrict_scalars
      ℝ).smul contDiff_const).contDiffOn

private theorem fderiv_twist_apply (hV : IsSmallDisc J V R a ℓ b) (hz : z ∈ ball (0 : ℂ) 1)
    (v : ℂ) (x : F) : fderiv ℝ (twist J V P) z v x =
      fderiv ℝ (frameAlong J V) z v (P.eval z • x) +
        frameAlong J V z ((v * P.derivative.eval z) • x) := by
  have hM : HasFDerivAt (frameAlong J V) (fderiv ℝ (frameAlong J V) z) z :=
    ((hV.contDiffOn_frameAlong.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasFDerivAt
  have hP := ((P.hasDerivAt z).hasFDerivAt.restrictScalars ℝ).smul_const
    (ContinuousLinearMap.id ℝ F)
  have h := (hM.clm_comp hP).fderiv
  rw [show twist J V P = fun z ↦ frameAlong J V z ∘L (P.eval z • ContinuousLinearMap.id ℝ F) from
    rfl, h]
  simp [add_comm]

end IsSmallDisc

end Family

section Solution

local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {J : F → F →L[ℝ] F} {V : ℂ → F} {R a b ℓ ρ : ℝ} {P : ℂ[X]} {c : F} {h k : ℂ → F} {z : ℂ}

namespace IsSmallDisc

/-- The disc `u = V + M (P (c + T h))` built from a source `h`. -/
private def solution (J : F → F →L[ℝ] F) (V : ℂ → F) (P : ℂ[X]) (c : F) (h : ℂ → F) (z : ℂ) : F :=
  V z + twist J V P z (c + cauchyTransform h z)

/-- The weak derivative of `u = V + M (P (c + T h))`, where `k = ∂(T h)`. -/
private def solutionDeriv (J : F → F →L[ℝ] F) (V : ℂ → F) (P : ℂ[X]) (c : F) (h k : ℂ → F)
    (z : ℂ) : ℂ →L[ℝ] F :=
  fderiv ℝ V z + ((fderiv ℝ (twist J V P) z).flip (c + cauchyTransform h z) +
    twist J V P z ∘L wirtingerPartsCLM (k z) (h z))

omit [FiniteDimensional ℂ F] in
private theorem norm_twist_le (hV : IsSmallDisc J V R a ℓ b) (hz : z ∈ ball (0 : ℂ) 1)
    (hP : ‖P.eval z‖ ≤ ρ) : ‖twist J V P z‖ ≤ 2 * ρ := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hP
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [twist_apply]
  refine (ContinuousLinearMap.le_of_opNorm_le _ (hV.norm_frameAlong_le hz) _).trans ?_
  rw [norm_smul, mul_assoc]
  gcongr

omit [FiniteDimensional ℂ F] in
private theorem norm_solutionDeriv_le (hV : IsSmallDisc J V R a ℓ b) (hz : z ∈ ball (0 : ℂ) 1)
    (hP : ‖P.eval z‖ ≤ ρ) (hP' : ‖P.derivative.eval z‖ ≤ ρ)
    (hg : ‖c + cauchyTransform h z‖ ≤ 1) :
    ‖solutionDeriv J V P c h k z‖ ≤
      (b + (ℓ * b * ρ + 2 * ρ)) + 2 * ρ * ‖wirtingerPartsCLM (k z) (h z)‖ := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hP
  have hℓb := mul_nonneg (hV.nonneg_slope hz) (hV.nonneg_disc hz)
  set g := c + cauchyTransform h z
  have h1 : ‖(fderiv ℝ (twist J V P) z).flip g‖ ≤ ℓ * b * ρ + 2 * ρ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [ContinuousLinearMap.flip_apply, hV.fderiv_twist_apply hz]
    have h2 : ‖fderiv ℝ (frameAlong J V) z v (P.eval z • g)‖ ≤ ℓ * b * ‖v‖ * (ρ * 1) := by
      refine (ContinuousLinearMap.le_of_opNorm_le _ (ContinuousLinearMap.le_of_opNorm_le _
        (hV.norm_fderiv_frameAlong_le hz) v) _).trans ?_
      rw [norm_smul]
      gcongr
    have h3 : ‖frameAlong J V z ((v * P.derivative.eval z) • g)‖ ≤ 2 * (‖v‖ * ρ * 1) := by
      refine (ContinuousLinearMap.le_of_opNorm_le _ (hV.norm_frameAlong_le hz) _).trans ?_
      rw [norm_smul, norm_mul]
      gcongr
    exact (norm_add_le _ _).trans (by linarith)
  have h4 : ‖twist J V P z ∘L wirtingerPartsCLM (k z) (h z)‖ ≤
      2 * ρ * ‖wirtingerPartsCLM (k z) (h z)‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hV.norm_twist_le hz hP)
  refine (norm_add_le _ _).trans ?_
  linarith [norm_add_le ((fderiv ℝ (twist J V P) z).flip g)
    (twist J V P z ∘L wirtingerPartsCLM (k z) (h z)), hV.norm_fderiv_disc_le z hz]

private theorem hasWeakFDerivOn_solution (hV : IsSmallDisc J V R a ℓ b)
    (hT : Continuous (cauchyTransform h))
    (hDg : MemLp (fun z ↦ wirtingerPartsCLM (k z) (h z)) 3)
    (hD : HasWeakFDerivOn volume ⟨ball (0 : ℂ) 1, isOpen_ball⟩ (cauchyTransform h)
      fun z ↦ wirtingerPartsCLM (k z) (h z)) :
    HasWeakFDerivOn volume ⟨ball (0 : ℂ) 1, isOpen_ball⟩ (solution J V P c h)
      (solutionDeriv J V P c h k) := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have hΨ := hV.contDiffOn_twist (P := P)
  have hDΨ := hΨ.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hg : Continuous fun z ↦ c + cauchyTransform h z := continuous_const.add hT
  have hweak : HasWeakFDerivOn volume ⟨ball (0 : ℂ) 1, isOpen_ball⟩
      (fun z ↦ c + cauchyTransform h z) fun z ↦ wirtingerPartsCLM (k z) (h z) := by
    have h := (hasWeakFDerivOn_const (μ := volume) (Ω := ⟨ball (0 : ℂ) 1, isOpen_ball⟩) c).add hD
    exact h.congr_ae_deriv (.of_forall fun z ↦ zero_add _)
  have hB := HasWeakFDerivOn.bilin_of_holderTriple (ContinuousLinearMap.id ℝ (F →L[ℝ] F))
    (r := 3) (s := 3) (t := ∞) (by norm_num) hΨ.hasWeakFDerivOn_fderiv hweak
    (fun K hK hKU ↦ memLpLoc_iff.1 hΨ.continuousOn.memLpLoc K hKU hK)
    (fun K hK hKU ↦ memLpLoc_iff.1 hDΨ.memLpLoc K hKU hK)
    (fun K hK hKU ↦ memLpLoc_iff.1 hg.continuousOn.memLpLoc K hKU hK)
    (fun K _ _ ↦ hDg.restrict K)
  exact (hV.disc.hasWeakFDerivOn_fderiv.add hB).congr_ae_deriv (.of_forall fun z ↦ rfl)

private theorem aestronglyMeasurable_solutionDeriv (hV : IsSmallDisc J V R a ℓ b)
    (hT : Continuous (cauchyTransform h))
    (hDg : MemLp (fun z ↦ wirtingerPartsCLM (k z) (h z)) 3) :
    AEStronglyMeasurable (solutionDeriv J V P c h k) (volume.restrict (ball 0 1)) := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have hΨ := hV.contDiffOn_twist (P := P)
  have hDΨ := hΨ.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hDV := hV.disc.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hg : Continuous fun z ↦ c + cauchyTransform h z := continuous_const.add hT
  have hflip : ContinuousOn (fun z ↦ (fderiv ℝ (twist J V P) z).flip (c + cauchyTransform h z))
      (ball 0 1) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ ℂ F F).continuous.comp_continuousOn hDΨ).clm_apply
      hg.continuousOn
  exact (hDV.aestronglyMeasurable measurableSet_ball).add
    ((hflip.aestronglyMeasurable measurableSet_ball).add
      ((ContinuousLinearMap.compL ℝ ℂ F F).aestronglyMeasurable_comp₂
        (hΨ.continuousOn.aestronglyMeasurable measurableSet_ball)
        hDg.aestronglyMeasurable.restrict))

/-- The `L³` bound of the weak derivative depends on the constants only. -/
private theorem eLpNorm_solutionDeriv_le (hV : IsSmallDisc J V R a ℓ b)
    (hT : Continuous (cauchyTransform h))
    (hDg : MemLp (fun z ↦ wirtingerPartsCLM (k z) (h z)) 3)
    (hP : ∀ z ∈ ball (0 : ℂ) 1, ‖P.eval z‖ ≤ ρ)
    (hP' : ∀ z ∈ ball (0 : ℂ) 1, ‖P.derivative.eval z‖ ≤ ρ)
    (hg : ∀ z ∈ ball (0 : ℂ) 1, ‖c + cauchyTransform h z‖ ≤ 1) :
    eLpNorm (solutionDeriv J V P c h k) 3 (volume.restrict (ball 0 1)) ≤
      eLpNorm (fun _ : ℂ ↦ b + (ℓ * b * ρ + 2 * ρ)) 3 (volume.restrict (ball 0 1)) +
        ‖2 * ρ‖ₑ * eLpNorm (fun z ↦ wirtingerPartsCLM (k z) (h z)) 3 volume := by
  have hle : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1), ‖solutionDeriv J V P c h k z‖ ≤
      ((fun _ : ℂ ↦ b + (ℓ * b * ρ + 2 * ρ)) +
        (2 * ρ) • fun z ↦ ‖wirtingerPartsCLM (k z) (h z)‖) z :=
    (ae_restrict_mem measurableSet_ball).mono fun z hz ↦
      hV.norm_solutionDeriv_le hz (hP z hz) (hP' z hz) (hg z hz)
  refine (eLpNorm_mono_ae_real (hV.aestronglyMeasurable_solutionDeriv hT hDg) hle).trans
    ((eLpNorm_add_le (by norm_num)).trans ?_)
  rw [eLpNorm_const_smul, eLpNorm_norm _ hDg.aestronglyMeasurable.restrict]
  gcongr
  exact Measure.restrict_le_self

/-- **Dividing by `P` solves the Cauchy–Riemann equation.** If `h = ∂bar g` solves the divided
equation, then `u = V + M (P g)` is a `C¹` solution of `∂ₛu + J(u) ∂ₜu = 0`, and its derivative is
bounded in `L³` by constants. -/
private theorem contDiffOn_solution (hV : IsSmallDisc J V R a ℓ b) (hρR : 4 * ρ ≤ R)
    (hP0 : P ≠ 0) (hP : ∀ z ∈ ball (0 : ℂ) 1, ‖P.eval z‖ ≤ ρ)
    (hP' : ∀ z ∈ ball (0 : ℂ) 1, ‖P.derivative.eval z‖ ≤ ρ)
    (hT : Continuous (cauchyTransform h))
    (hDg : MemLp (fun z ↦ wirtingerPartsCLM (k z) (h z)) 3)
    (hD : HasWeakFDerivOn volume ⟨ball (0 : ℂ) 1, isOpen_ball⟩ (cauchyTransform h)
      fun z ↦ wirtingerPartsCLM (k z) (h z))
    (hg : ∀ z ∈ ball (0 : ℂ) 1, ‖c + cauchyTransform h z‖ ≤ 1)
    (hh : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      h z = nonlinearity J V P z (c + cauchyTransform h z) (h z) (k z)) :
    ContDiffOn ℝ 1 (solution J V P c h) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (solution J V P c h) z 1 +
        J (solution J V P c h z) (fderiv ℝ (solution J V P c h) z I) = 0) ∧
      eLpNorm (fderiv ℝ (solution J V P c h)) 3 (volume.restrict (ball 0 1)) ≤
        eLpNorm (fun _ : ℂ ↦ b + (ℓ * b * ρ + 2 * ρ)) 3 (volume.restrict (ball 0 1)) +
          ‖2 * ρ‖ₑ * eLpNorm (fun z ↦ wirtingerPartsCLM (k z) (h z)) 3 volume := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have hmaps : MapsTo (solution J V P c h) (ball 0 1) (ball 0 R) := fun z hz ↦
    hV.add_frameAlong_mem_ball hρR hz (hP z hz) (hg z hz)
  have hcont : ContinuousOn (solution J V P c h) (ball 0 1) :=
    hV.disc.continuousOn.add
      (hV.contDiffOn_twist.continuousOn.clm_apply (continuous_const.add hT).continuousOn)
  have hweak := hV.hasWeakFDerivOn_solution (P := P) (c := c) hT hDg hD
  have hle := hV.eLpNorm_solutionDeriv_le hT hDg hP hP' hg
  have hLp : MemLp (solutionDeriv J V P c h k) 3 (volume.restrict (ball 0 1)) := by
    refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (hle.trans_lt ?_)
    have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) :=
      ⟨by simpa using measure_ball_lt_top⟩
    exact ENNReal.add_lt_top.2 ⟨(memLp_const _).eLpNorm_lt_top,
      ENNReal.mul_lt_top eNorm_lt_top hDg.eLpNorm_lt_top⟩
  have hcr : IsWeakCauchyRiemannOn 3 (ball (0 : ℂ) 1) (fun _ ↦ J) 0 (solution J V P c h) := by
    refine isWeakCauchyRiemannOn_iff_of_isOpen (Ω := ⟨ball (0 : ℂ) 1, isOpen_ball⟩) |>.2
      ⟨hcont, hcont.memLpLoc, _, hweak, hLp.memLpLoc, ?_⟩
    -- The polynomial `P` vanishes on a finite set only.
    have hroots : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1), P.eval z ≠ 0 := by
      refine ae_restrict_of_ae ?_
      have := (P.roots.toFinset.finite_toSet.measure_zero (volume : Measure ℂ))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with z hz h0
      exact hz (by simpa [hP0] using h0)
    filter_upwards [hh, hroots, ae_restrict_mem measurableSet_ball] with z hz h0 hzD
    have key := add_apply_dt_eq_zero (g := c + cauchyTransform h z) (k := k z)
      h0 (hV.cauchyRiemann z hzD) (hV.apply_frameAlong hzD) (hV.frameAlong_apply z) hz
    rw [Pi.zero_apply, Pi.zero_apply, ← key]
    simp only [solutionDeriv, add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, hV.fderiv_twist_apply hzD, twist_apply,
      wirtingerPartsCLM_apply, solution, dt, one_mul, map_one, one_smul, conj_I]
    congr 1
    · rw [map_add]
      abel
    · rw [map_add (frameAlong J V z), smul_sub, sub_eq_add_neg, ← neg_smul, mul_smul]
      congr 1
      abel
  have hC1 : ContDiffOn ℝ 1 (solution J V P c h) (ball 0 1) :=
    contDiffOn_of_isWeakCauchyRiemannOn_of_sq_eq_neg_one (ℓ := 1) (p := 3)
      (Ω := ⟨ball (0 : ℂ) 1, isOpen_ball⟩) (by norm_num) isOpen_ball hV.contDiffOn hmaps
      (fun z hz ↦ hV.apply_apply _ (hmaps hz)) hcr
  refine ⟨hC1, ?_, ?_⟩
  · exact (isWeakCauchyRiemannOn_iff_of_contDiffOn (p := 3) (Ω := ⟨ball (0 : ℂ) 1, isOpen_ball⟩)
      hC1 (hV.contDiffOn.continuousOn.comp hcont hmaps) continuousOn_const).1 hcr
  · refine le_of_eq_of_le (eLpNorm_congr_ae ?_) hle
    exact (hweak.ae_eq hC1.hasWeakFDerivOn_fderiv).symm

/-- The bound of the derivatives of the discs `u_c` in `L³`. -/
private def derivBound (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (b ℓ ρ : ℝ) : ℝ≥0∞ :=
  haveI : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  eLpNorm (fun _ : ℂ ↦ b + (ℓ * b * ρ + 2 * ρ)) 3 (volume.restrict (ball 0 1)) +
    ‖2 * ρ‖ₑ * ((‖beurlingLp (F := F) 3 (by norm_num) (by norm_num)‖₊ : ℝ≥0∞) + 1)

private theorem derivBound_ne_top : derivBound F b ℓ ρ ≠ ∞ := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  exact (ENNReal.add_lt_top.2 ⟨(memLp_const _).eLpNorm_lt_top,
    ENNReal.mul_lt_top eNorm_lt_top (by finiteness)⟩).ne

private theorem contDiffOn_solution_of_ae_eq [CompleteSpace F]
    {hp1 : (1 : ℝ≥0∞) < 3} {hp_top : (3 : ℝ≥0∞) ≠ ∞}
    (hV : IsSmallDisc J V R a ℓ b) (hρR : 4 * ρ ≤ R)
    (hP0 : P ≠ 0) (hP : ∀ z ∈ ball (0 : ℂ) 1, ‖P.eval z‖ ≤ ρ)
    (hP' : ∀ z ∈ ball (0 : ℂ) 1, ‖P.derivative.eval z‖ ≤ ρ)
    (hh : MemLp h 3 volume) (hh1 : eLpNorm h 3 volume ≤ 1)
    (hs : Function.support h ⊆ closedBall 0 1)
    (hg : ∀ z ∈ ball (0 : ℂ) 1, ‖c + cauchyTransform h z‖ ≤ 1)
    (heq : h =ᵐ[volume] (ball 0 1).indicator fun z ↦ nonlinearity J V P z
      (c + cauchyTransform h z) (h z) (beurlingLp 3 hp1 hp_top (hh.toLp h) z)) :
    ContDiffOn ℝ 1 (solution J V P c h) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (solution J V P c h) z 1 +
        J (solution J V P c h z) (fderiv ℝ (solution J V P c h) z I) = 0) ∧
      eLpNorm (fderiv ℝ (solution J V P c h)) 3 (volume.restrict (ball 0 1)) ≤
        derivBound F b ℓ ρ := by
  have hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1), h z = nonlinearity J V P z
      (c + cauchyTransform h z) (h z) (beurlingLp 3 hp1 hp_top (hh.toLp h) z) := by
    filter_upwards [ae_restrict_of_ae heq, ae_restrict_mem measurableSet_ball] with z hz hzD
    rwa [indicator_of_mem hzD] at hz
  obtain ⟨h1, h2, h3⟩ := hV.contDiffOn_solution hρR hP0 hP hP'
    (continuous_cauchyTransform_of_memLp_of_two_lt (by norm_num) hh hs)
    ((Lp.memLp _).wirtingerPartsCLM hh)
    (hasWeakFDerivOn_cauchyTransform_of_memLp hp1 hp_top hh hs _) hg hae
  refine ⟨h1, h2, h3.trans ?_⟩
  rw [derivBound]
  gcongr
  exact (eLpNorm_wirtingerPartsCLM_beurlingLp_le hp1 hp_top hh).trans
    (mul_le_of_le_one_right' hh1)

omit [FiniteDimensional ℂ F] in
/-- The discs `u_c` depend on `c` as `V + P c`, up to a small multiple of `P`. -/
private theorem norm_solution_sub_sub_le (hV : IsSmallDisc J V R a ℓ b) (hz : z ∈ ball (0 : ℂ) 1)
    {c' : F} {h' : ℂ → F} {δ : ℝ}
    (hδ : ‖cauchyTransform h z - cauchyTransform h' z‖ ≤ δ * ‖c - c'‖) :
    ‖solution J V P c h z - solution J V P c' h' z - P.eval z • (c - c')‖ ≤
      (a + 2 * δ) * ‖P.eval z‖ * ‖c - c'‖ := by
  set d := cauchyTransform h z - cauchyTransform h' z
  have hsplit : solution J V P c h z - solution J V P c' h' z - P.eval z • (c - c') =
      (frameAlong J V z (P.eval z • (c - c')) - P.eval z • (c - c')) +
        frameAlong J V z (P.eval z • d) := by
    simp only [solution, twist_apply, d, smul_sub, map_add, map_sub]
    abel
  have h1 := hV.norm_frameAlong_sub_le hz (P.eval z • (c - c'))
  have h2 : ‖frameAlong J V z (P.eval z • d)‖ ≤ 2 * (‖P.eval z‖ * (δ * ‖c - c'‖)) := by
    refine (ContinuousLinearMap.le_of_opNorm_le _ (hV.norm_frameAlong_le hz) _).trans ?_
    rw [norm_smul]
    gcongr
  rw [hsplit]
  rw [norm_smul] at h1
  exact (norm_add_le _ _).trans (by linarith)

/-- The derivatives of a family of `J`-holomorphic discs converge with the discs. -/
private theorem tendstoLocallyUniformlyOn_fderiv (hV : IsSmallDisc J V R a ℓ b) {r A : ℝ}
    (hr : 0 < r) (hrR : r < R) {u : F → ℂ → F} {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hu : ∀ c, ContDiffOn ℝ 1 (u c) (ball 0 1))
    (hcr : ∀ c, ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (u c) z 1 + J (u c z) (fderiv ℝ (u c) z I) = 0)
    (hur : ∀ c, ∀ z ∈ ball (0 : ℂ) 1, ‖u c z‖ ≤ r)
    (huB : ∀ c, eLpNorm (fderiv ℝ (u c)) 3 (volume.restrict (ball 0 1)) ≤ B)
    (huV : ∀ᶠ c in 𝓝 0, ∀ z ∈ ball (0 : ℂ) 1, ‖u c z - V z‖ ≤ A * ‖c‖) :
    TendstoLocallyUniformlyOn (fun c ↦ fderiv ℝ (u c)) (fderiv ℝ V) (𝓝 0) (ball 0 1) := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have hlim : TendstoUniformlyOn u V (𝓝 0) (ball 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hA : Tendsto (fun c : F ↦ A * ‖c‖) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_norm_zero (E := F)).const_mul A
    filter_upwards [huV, hA.eventually_lt_const hδ] with c hc hcδ z hz
    rw [dist_comm, dist_eq_norm]
    exact (hc z hz).trans_lt hcδ
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  refine fun K hK hKc ↦ tendstoUniformlyOn_of_seq_tendstoUniformlyOn fun c hc ↦ ?_
  have h := tendstoLocallyUniformlyOn_fderiv_of_fderiv_add_eq_zero_of_eLpNorm_fderiv_le
    (p := 3) (Ω := ⟨ball (0 : ℂ) 1, isOpen_ball⟩) (B := B.toNNReal) (by norm_num) (by norm_num)
    hr hrR hV.contDiffOn
    (fun w hw ↦ ContinuousLinearMap.ext fun v ↦ by simpa using hV.apply_apply w hw v)
    (fun n ↦ hu (c n)) (fun n z hz ↦ mem_closedBall_zero_iff.2 (hur (c n) z hz))
    (fun n ↦ hcr (c n)) (fun n ↦ by rw [ENNReal.coe_toNNReal hB]; exact huB (c n))
    (hlim.seq_tendstoUniformlyOn c hc).tendstoLocallyUniformlyOn
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 h.2 K hK hKc

/-- The family of discs `u_c`, for `J` and `V` with explicit constants. -/
private theorem exists_family [CompleteSpace F]
    {hp1 : (1 : ℝ≥0∞) < 3} {hp_top : (3 : ℝ≥0∞) ≠ ∞}
    (hV : IsSmallDisc J V R a ℓ b) (hρ : 0 ≤ ρ) (hR : 0 < R) (hρR : 8 * ρ ≤ R)
    (hP0 : P ≠ 0) (hP : ∀ z ∈ ball (0 : ℂ) 1, ‖P.eval z‖ ≤ ρ)
    (hP' : ∀ z ∈ ball (0 : ℂ) 1, ‖P.derivative.eval z‖ ≤ ρ) {δ : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {H : F → ℂ → F}
    (hH : ∀ c, ‖c‖ ≤ 2⁻¹ → ∃ hh : MemLp (H c) 3 volume, eLpNorm (H c) 3 volume ≤ 1 ∧
      Function.support (H c) ⊆ closedBall 0 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖c + cauchyTransform (H c) z‖ ≤ 1) ∧
      H c =ᵐ[volume] (ball 0 1).indicator fun z ↦ nonlinearity J V P z
        (c + cauchyTransform (H c) z) (H c z) (beurlingLp 3 hp1 hp_top (hh.toLp _) z))
    (hHδ : ∀ c c', ‖c‖ ≤ 2⁻¹ → ‖c'‖ ≤ 2⁻¹ → ∀ z ∈ ball (0 : ℂ) 1,
      ‖cauchyTransform (H c) z - cauchyTransform (H c') z‖ ≤ δ * ‖c - c'‖)
    (hH0 : ∀ z ∈ ball (0 : ℂ) 1, cauchyTransform (H 0) z = 0) :
    ∃ u : F → ℂ → F, (∀ c, ContDiffOn ℝ 1 (u c) (ball 0 1)) ∧
      (∀ c, ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (u c) z 1 + J (u c z) (fderiv ℝ (u c) z I) = 0) ∧
      (∀ c z, P.eval z = 0 → u c z = V z) ∧
      (∀ c c', ‖c‖ ≤ 2⁻¹ → ‖c'‖ ≤ 2⁻¹ → ∀ z ∈ ball (0 : ℂ) 1,
        ‖u c z - u c' z - P.eval z • (c - c')‖ ≤ (a + 2 * δ) * ‖P.eval z‖ * ‖c - c'‖) ∧
      EqOn (u 0) V (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun c ↦ fderiv ℝ (u c)) (fderiv ℝ V) (𝓝 0) (ball 0 1) := by
  classical
  -- Read the parameter in the ball where the discs are constructed.
  let π (c : F) : F := if ‖c‖ ≤ 2⁻¹ then c else 0
  have hπ (c : F) : ‖π c‖ ≤ 2⁻¹ := by
    by_cases h : ‖c‖ ≤ 2⁻¹ <;> simp [π, h]
  have hπc {c : F} (h : ‖c‖ ≤ 2⁻¹) : π c = c := by simp [π, h]
  let u (c : F) : ℂ → F := solution J V P (π c) (H (π c))
  have hsol (c : F) : ContDiffOn ℝ 1 (u c) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (u c) z 1 + J (u c z) (fderiv ℝ (u c) z I) = 0) ∧
      eLpNorm (fderiv ℝ (u c)) 3 (volume.restrict (ball 0 1)) ≤ derivBound F b ℓ ρ := by
    obtain ⟨hh, hh1, hs, hg, heq⟩ := hH (π c) (hπ c)
    exact hV.contDiffOn_solution_of_ae_eq (by linarith) hP0 hP hP' hh hh1 hs hg heq
  have hdiff (c c' : F) (hc : ‖c‖ ≤ 2⁻¹) (hc' : ‖c'‖ ≤ 2⁻¹) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      ‖u c z - u c' z - P.eval z • (c - c')‖ ≤ (a + 2 * δ) * ‖P.eval z‖ * ‖c - c'‖ := by
    simp only [u, hπc hc, hπc hc']
    exact hV.norm_solution_sub_sub_le hz (hHδ c c' hc hc' z hz)
  have hu0 : EqOn (u 0) V (ball 0 1) := fun z hz ↦ by
    simp [u, hπc (c := 0) (by simp), solution, hH0 z hz]
  refine ⟨u, fun c ↦ (hsol c).1, fun c ↦ (hsol c).2.1, fun c z hz ↦ ?_, hdiff, hu0, ?_⟩
  · simp [u, solution, twist_apply, hz]
  · refine hV.tendstoLocallyUniformlyOn_fderiv (r := 3 / 4 * R) (A := (a + 2 * δ + 1) * ρ)
      (by positivity) (by linarith) derivBound_ne_top (fun c ↦ (hsol c).1)
      (fun c ↦ (hsol c).2.1) (fun c z hz ↦ ?_) (fun c ↦ (hsol c).2.2) ?_
    · obtain ⟨-, -, -, hg, -⟩ := hH (π c) (hπ c)
      have h1 := (ContinuousLinearMap.le_of_opNorm_le _ (hV.norm_twist_le hz (hP z hz)) _).trans
        (mul_le_of_le_one_right (by positivity) (hg z hz))
      exact (norm_add_le _ _).trans (by linarith [hV.norm_lt z hz])
    · filter_upwards [closedBall_mem_nhds (0 : F) (by norm_num : (0 : ℝ) < 2⁻¹)] with c hc z hz
      have h := hdiff c 0 (mem_closedBall_zero_iff.1 hc) (by simp) z hz
      rw [hu0 hz, sub_zero] at h
      have h1 := norm_le_norm_add_norm_sub' (u c z - V z) (P.eval z • c)
      rw [norm_smul] at h1
      calc _ ≤ (a + 2 * δ + 1) * ‖P.eval z‖ * ‖c‖ := by linarith
        _ ≤ _ := by gcongr; exact hP z hz

end IsSmallDisc

omit [FiniteDimensional ℂ F] in
/-- An almost complex structure of class `C¹` at `0` has uniform constants on a small ball. -/
private theorem exists_ball_bounds (hJ : ContDiffAt ℝ 1 J 0)
    (hJsq : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ContDiffOn ℝ 1 J (ball 0 R) ∧ (∀ x ∈ ball (0 : F) R, ∀ v, J x (J x v) = -v) ∧
      (∀ x ∈ ball (0 : F) R, ‖J x - J 0‖ ≤ ε) ∧
      ∀ x ∈ ball (0 : F) R, ‖fderiv ℝ J x‖ ≤ ‖fderiv ℝ J 0‖ + 1 := by
  have h1 : ∀ᶠ x in 𝓝 (0 : F), ContDiffAt ℝ 1 J x := hJ.eventually (by simp)
  have h2 : ∀ᶠ x in 𝓝 (0 : F), ‖J x - J 0‖ < ε := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 hJ.continuousAt ε hε
  have h3 : ∀ᶠ x in 𝓝 (0 : F), ‖fderiv ℝ J x‖ < ‖fderiv ℝ J 0‖ + 1 :=
    (hJ.fderiv_right (m := 0) le_rfl).continuousAt.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (hJsq.and (h2.and h3)))
  exact ⟨R, hR, fun x hx ↦ (h x hx).1.contDiffWithinAt, fun x hx ↦ (h x hx).2.1,
    fun x hx ↦ (h x hx).2.2.1.le, fun x hx ↦ (h x hx).2.2.2.le⟩

/-- A nonzero polynomial has a small nonzero multiple, with small derivative, on the disc. -/
private theorem exists_pos_forall_norm_eval_le (P : ℂ[X]) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ t : ℝ, 0 < t ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖(Polynomial.C (t : ℂ) * P).eval z‖ ≤ ρ ∧
      ‖(Polynomial.C (t : ℂ) * P).derivative.eval z‖ ≤ ρ := by
  have hbd (Q : ℂ[X]) : ∃ A, ∀ z ∈ closedBall (0 : ℂ) 1, ‖Q.eval z‖ ≤ A :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn Q.continuous.continuousOn
  obtain ⟨A, hA⟩ := hbd P
  obtain ⟨A', hA'⟩ := hbd P.derivative
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
  have hA0' : 0 ≤ A' := (norm_nonneg _).trans (hA' 0 (by simp))
  have hden : 0 < A + A' + 1 := by positivity
  refine ⟨ρ / (A + A' + 1), by positivity, fun z hz ↦ ?_⟩
  have key {q : ℂ} {B : ℝ} (hq : ‖q‖ ≤ B) (hB : B ≤ A + A' + 1) :
      ‖((ρ / (A + A' + 1) : ℝ) : ℂ) * q‖ ≤ ρ := by
    rw [norm_mul, Complex.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ hden]
    gcongr
    exact hq.trans hB
  simp only [Polynomial.derivative_C_mul, Polynomial.eval_C_mul]
  exact ⟨key (hA z (ball_subset_closedBall hz)) (by linarith),
    key (hA' z (ball_subset_closedBall hz)) (by linarith)⟩

/-- The family of discs for a polynomial `P` which is small on the disc. -/
private theorem exists_family_of_small (hJ : ContDiffAt ℝ 1 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJsq : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∃ ρ > 0, ∀ V : ℂ → F, ContDiffOn ℝ 1 V (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖V z‖ < r) → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r) →
      (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ V z 1 + J (V z) (fderiv ℝ V z I) = 0) →
      ∀ P : ℂ[X], P ≠ 0 → (∀ z ∈ ball (0 : ℂ) 1, ‖P.eval z‖ ≤ ρ ∧ ‖P.derivative.eval z‖ ≤ ρ) →
      ∃ u : F → ℂ → F, (∀ c, ContDiffOn ℝ 1 (u c) (ball 0 1)) ∧
        (∀ c, ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (u c) z 1 + J (u c z) (fderiv ℝ (u c) z I) = 0) ∧
        (∀ c z, P.eval z = 0 → u c z = V z) ∧
        (∀ c c', ‖c‖ ≤ 2⁻¹ → ‖c'‖ ≤ 2⁻¹ → ∀ z ∈ ball (0 : ℂ) 1,
          ‖u c z - u c' z - P.eval z • (c - c')‖ ≤ κ * ‖P.eval z‖ * ‖c - c'‖) ∧
        EqOn (u 0) V (ball 0 1) ∧
        TendstoLocallyUniformlyOn (fun c ↦ fderiv ℝ (u c)) (fderiv ℝ V) (𝓝 0) (ball 0 1) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨ε₀, hε₀, C, hC, hS⟩ :=
    exists_pos_forall_exists_ae_eq_indicator_apply_add_cauchyTransform F (p := 3)
      (by norm_num) (by norm_num) (by norm_num)
  -- The Lipschitz constant `ε` that is needed, and the constants of `J` that achieve it.
  set ε := min ε₀ (κ / (4 * (C + 1)))
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  have hCε : C * ε ≤ κ / 4 := by
    calc C * ε ≤ (C + 1) * (κ / (4 * (C + 1))) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = κ / 4 := by field_simp
  set a := min (ε / 2) (min 1 (κ / 2))
  have ha : 0 < a := by positivity
  obtain ⟨R, hR, hJR, hsqR, haR, hℓR⟩ := exists_ball_bounds hJ hJsq ha
  set ℓ := ‖fderiv ℝ J 0‖ + 1
  have : 0 < ℓ := by positivity
  set s := min (min 1 (R / 8)) (ε / (2 * (9 * ℓ + 6 * ℓ ^ 2)))
  have hs : 0 < s := by positivity
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hsR : 8 * s ≤ R := by linarith [(min_le_left _ _ : s ≤ _).trans (min_le_right _ _)]
  have hsε : a + 2 * ℓ * (s + 3 * (ℓ * s) * s + 2 * s) + 3 * (ℓ * s) ≤ ε := by
    have h1 : s * (9 * ℓ + 6 * ℓ ^ 2) ≤ ε / 2 := by
      have := (min_le_right _ _ : s ≤ ε / (2 * (9 * ℓ + 6 * ℓ ^ 2)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have h2 : ℓ ^ 2 * s * s ≤ ℓ ^ 2 * s := mul_le_of_le_one_right (by positivity) hs1
    linarith [(min_le_left _ _ : a ≤ ε / 2)]
  refine ⟨s, hs, s, hs, fun V hV hVs hDV hcr P hP0 hP ↦ ?_⟩
  have hsmall : IsSmallDisc J V R a ℓ s := ⟨hJR, hJ0, hsqR, haR, hℓR,
    (min_le_right _ _).trans (min_le_left _ _), hV, fun z hz ↦ (hVs z hz).trans_le (by linarith),
    hDV, hcr⟩
  obtain ⟨H, hH, hHδ, hH0⟩ := hS (IsSmallDisc.nonlinearity J V P) ε hε.le (min_le_left _ _)
    (fun g h k hg hg1 hh hk ↦ hsmall.aestronglyMeasurable_nonlinearity (by linarith)
      (fun z hz ↦ (hP z hz).1) hg hg1 hh hk)
    (fun z _ ↦ quotientRHS_zero)
    fun z hz g g' h h' k k' hg hg' ↦ (hsmall.norm_nonlinearity_sub_le (by linarith) hz (hP z hz).1
      (hP z hz).2 hg hg').trans (by gcongr)
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := hsmall.exists_family hs.le hR hsR hP0 (fun z hz ↦ (hP z hz).1)
    (fun z hz ↦ (hP z hz).2) (by positivity) ha.le hH hHδ hH0
  refine ⟨u, h1, h2, h3, fun c c' hc hc' z hz ↦ (h4 c c' hc hc' z hz).trans ?_, h5⟩
  gcongr
  linarith [((min_le_right _ _).trans (min_le_right _ _) : a ≤ κ / 2)]

/-- **Pseudoholomorphic discs through prescribed points of a disc.** Let `J` be a `C¹` almost
complex structure near `0` in a finite-dimensional complex inner product space `F`, with `J(0) = i`,
and let `κ > 0`. Let `V` be a `J`-holomorphic disc in `F` whose values and derivative are smaller
than a constant `r` depending only on `J` and `κ`. Then for every polynomial `P ≠ 0` there are
`J`-holomorphic discs `u c`, for `c ∈ F`, which agree with `V` at the zeros of `P`, such that
`u c - u c'` is `P (c - c')` up to an error `κ |P| ‖c - c'‖` for `c`, `c'` in some ball about `0`.
Moreover `u 0 = V`, and the derivative of `u c` converges to that of `V` locally uniformly on the
disc as `c → 0`. -/
theorem exists_pos_forall_exists_forall_eval_eq_zero_eq (hJ : ContDiffAt ℝ 1 J 0)
    (hJ0 : ∀ v, J 0 v = I • v) (hJsq : ∀ᶠ x in 𝓝 (0 : F), ∀ v, J x (J x v) = -v) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ r > 0, ∀ V : ℂ → F, ContDiffOn ℝ 1 V (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖V z‖ < r) → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r) →
      (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ V z 1 + J (V z) (fderiv ℝ V z I) = 0) →
      ∀ P : ℂ[X], P ≠ 0 → ∃ ρ > 0, ∃ u : F → ℂ → F,
        (∀ c, ContDiffOn ℝ 1 (u c) (ball 0 1)) ∧
        (∀ c, ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (u c) z 1 + J (u c z) (fderiv ℝ (u c) z I) = 0) ∧
        (∀ c z, P.eval z = 0 → u c z = V z) ∧
        (∀ c c', ‖c‖ ≤ ρ → ‖c'‖ ≤ ρ → ∀ z ∈ ball (0 : ℂ) 1,
          ‖u c z - u c' z - P.eval z • (c - c')‖ ≤ κ * ‖P.eval z‖ * ‖c - c'‖) ∧
        EqOn (u 0) V (ball 0 1) ∧
        TendstoLocallyUniformlyOn (fun c ↦ fderiv ℝ (u c)) (fderiv ℝ V) (𝓝 0) (ball 0 1) := by
  obtain ⟨r, hr, ρ, hρ, H⟩ := exists_family_of_small hJ hJ0 hJsq hκ
  refine ⟨r, hr, fun V hV hVr hDV hcr P hP0 ↦ ?_⟩
  obtain ⟨t, ht, htP⟩ := exists_pos_forall_norm_eval_le P hρ
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  obtain ⟨u, h1, h2, h3, h4, h5, h6⟩ := H V hV hVr hDV hcr (Polynomial.C (t : ℂ) * P)
    (mul_ne_zero (Polynomial.C_ne_zero.2 htC) hP0) htP
  have hnorm (c : F) : ‖(t : ℂ)⁻¹ • c‖ = t⁻¹ * ‖c‖ := by
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg ht.le]
  have hle {c : F} (hc : ‖c‖ ≤ t / 2) : ‖(t : ℂ)⁻¹ • c‖ ≤ 2⁻¹ := by
    rw [hnorm, inv_mul_le_iff₀ ht]
    linarith
  refine ⟨t / 2, by positivity, fun c ↦ u ((t : ℂ)⁻¹ • c), fun c ↦ h1 _, fun c ↦ h2 _,
    fun c z hz ↦ h3 _ z (by simp [hz]), fun c c' hc hc' z hz ↦ ?_, by simpa using h5,
    fun s hs z hz ↦ ?_⟩
  · have h := h4 _ _ (hle hc) (hle hc') z hz
    rw [← smul_sub, Polynomial.eval_C_mul, smul_smul, hnorm, norm_mul,
      Complex.norm_of_nonneg ht.le, mul_right_comm, mul_inv_cancel₀ htC, one_mul] at h
    exact h.trans_eq (by field_simp)
  · obtain ⟨T, hT, h⟩ := h6 s hs z hz
    have hlim : Tendsto (fun c : F ↦ (t : ℂ)⁻¹ • c) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_smul (t : ℂ)⁻¹).tendsto (0 : F)
    exact ⟨T, hT, hlim.eventually h⟩

end Solution

end TauCeti
