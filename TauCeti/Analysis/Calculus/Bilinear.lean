/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import TauCeti.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Derivatives of maps built from a continuous bilinear map

The quadratic map `z ↦ B z z` attached to a continuous bilinear map `B : E →L[𝕜] E →L[𝕜] F` is
smooth, with derivative at `y` the polarization `B.flip y + B y` of `B` evaluated at `y`; since
that derivative is linear in `y`, the second derivative is the constant continuous linear map
`B.flip + B`. This is the derivative computation behind the local model of a nondegenerate
critical point, but it depends on nothing beyond the bilinear chain rule
`ContinuousLinearMap.hasStrictFDerivAt_of_bilinear` and the smoothness of bounded bilinear maps.

The same chain rule differentiates the pairing `y ↦ B (u y) (∂_w u y)` of a `C²` map `u` with one
of its directional derivatives, the one-form `x ↦ B x` pulled back along `u` and evaluated in the
direction `w`; its derivative involves the second derivative of `u`. Along a curve, it shows that a
pairing `s ↦ B (u s) (v s)` which is constant has vanishing derivative `B u' v + B u v'`.

## Main results

* `ContinuousLinearMap.contDiff_apply_self`: `z ↦ B z z` is `C^n` for every `n`, and its
  corollary `ContinuousLinearMap.differentiable_apply_self`.
* `ContinuousLinearMap.hasStrictFDerivAt_apply_self`: `z ↦ B z z` is strictly
  differentiable at `y`, with derivative the polarization of `B` evaluated at `y`.
* `ContinuousLinearMap.hasFDerivAt_apply_self`, and its `fderiv` form
  `ContinuousLinearMap.fderiv_apply_self`.
* `HasFDerivAt.isLittleO_fderiv_apply_self_sub`: near a zero `x₀` of a map `f` with derivative `L`,
  the derivative of `x ↦ B (x - x₀) (x - x₀)` in the direction `f x` is that in the direction
  `L (x - x₀)` up to `o(‖x - x₀‖ ^ 2)`.
* `ContinuousLinearMap.inv_two_smul_apply_self_add_of_symm`,
  `ContinuousLinearMap.inv_two_smul_apply_self_smul` and
  `ContinuousLinearMap.exists_norm_inv_two_smul_apply_self_le`: the quadratic map
  `z ↦ 2⁻¹ • B z z` is polarized by a symmetric `B`, homogeneous of degree two, and bounded by a
  multiple of `‖z‖²`.
* `ContinuousLinearMap.hasStrictFDerivAt_inv_two_smul_apply_self_of_symm`: for a symmetric `B` over
  a field in which `2 ≠ 0`, the quadratic map `z ↦ 2⁻¹ • B z z` is strictly differentiable with
  derivative `B y` at `y`, with its corollary
  `ContinuousLinearMap.hasFDerivAt_inv_two_smul_apply_self_of_symm` and `fderiv` form
  `ContinuousLinearMap.fderiv_inv_two_smul_apply_self_of_symm`.
* `ContinuousLinearMap.hasFDerivAt_apply_self_div_two_of_symm`: its scalar case, for a symmetric
  form `B` the quadratic function `z ↦ B z z / 2` has derivative `B y` at `y`, and its `fderiv`
  form `ContinuousLinearMap.fderiv_apply_self_div_two_of_symm`.
* `ContinuousLinearMap.fderiv_fderiv_apply_self`: the second derivative of `z ↦ B z z` is
  the constant `B.flip + B`.
* `ContinuousLinearMap.hasFDerivAt_bilinear_fderiv_apply`: the derivative of
  `y ↦ B (u y) (∂_w u y)` at a point where `u` is `C²`.
* `ContinuousLinearMap.contDiffAt_bilinear_fderiv_apply`: `y ↦ B (u y) (∂_w u y)` is `C^n` at a
  point where `u` is `C^(n+1)`.
* `ContinuousLinearMap.apply_add_apply_eq_zero_of_const`: if `s ↦ B (u s) (v s)` is constant, then
  `B u' (v t) + B (u t) v' = 0`.
* `ContinuousLinearMap.contDiff_precomp_comp`: the pullback `(v, w) ↦ B (L v) (L w)` of a
  continuous bilinear map `B` along a continuous linear map `L` depends smoothly on `(B, L)`.
* `ContDiffOn.clm_bilinearComp`: the pullback `B x (L₁ x ·) (L₂ x ·)` of a smooth family of
  bilinear maps along smooth families of linear maps is smooth.
* `DifferentiableAt.clm_bilinearComp`: a bilinear pullback of differentiable families is
  differentiable at the point.
* `DifferentiableAt.fderiv_apply_of_bilinear_pullback`: differentiating the pullback of a varying
  bilinear form by the derivative of a map produces two Hessian terms.
* `ContinuousLinearMap.continuous_bilinearComp`: `B.bilinearComp L₁ L₂` is jointly continuous in
  `(B, L₁, L₂)`, and its family form `ContinuousAt.clm_bilinearComp`.
* `ContinuousLinearMap.iteratedFDeriv_pullbackBilinL_comp`: the iterated derivatives of a family
  of bilinear maps, read along `u` and pulled back along `u`, are those of the family, taken in
  the directions of the images under `u` and pulled back along `u`.
* `ContinuousLinearMap.apply_self_fderiv_eq_of_eventuallyEq`: a local map fixing zero and
  preserving quadratic functions has a derivative preserving those quadratic functions.
* `ContinuousAt.hasFDerivAt_clm_apply_zero`: evaluating a family `A q` of continuous linear maps,
  continuous at `p`, on a vector `x` is differentiable at `(0, p)`, with no differentiability in
  `q`. For instance, the tube `(u, t) ↦ γ t + A t u` around a curve `γ`, built from a merely
  continuous frame `A t` of normal vectors, is differentiable along the curve.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Asymptotics
open scoped Topology

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {n : WithTop ℕ∞}


/-- Differentiate `w ↦ B w.1 w.2 w.2` on `E × F`, where `B` varies differentiably within
`t` at `p.1` and is evaluated twice on the second coordinate. -/
theorem _root_.HasFDerivWithinAt.comp_fst_clm_apply_snd_self {B : E → F →L[𝕜] F →L[𝕜] G}
    {B' : E →L[𝕜] F →L[𝕜] F →L[𝕜] G}
    {s : Set (E × F)} {t : Set E} {p : E × F} (hB : HasFDerivWithinAt B B' t p.1)
    (hs : Set.MapsTo Prod.fst s t) :
    HasFDerivWithinAt (fun w : E × F ↦ B w.1 w.2 w.2)
      ((B p.1 p.2).comp (ContinuousLinearMap.snd 𝕜 E F) +
        ((B p.1).comp (ContinuousLinearMap.snd 𝕜 E F) +
          (B'.comp (ContinuousLinearMap.fst 𝕜 E F)).flip p.2).flip p.2) s p :=
  ((hB.comp p hasFDerivWithinAt_fst hs).clm_apply hasFDerivWithinAt_snd).clm_apply
    hasFDerivWithinAt_snd

/-- The map `z ↦ B z z` attached to a continuous bilinear map `B` is `C^n` for every `n`. -/
theorem _root_.ContinuousLinearMap.contDiff_apply_self (B : E →L[𝕜] E →L[𝕜] F) : ContDiff 𝕜 n
    (fun z ↦ B z z) :=
  B.isBoundedBilinearMap.contDiff.comp₂ contDiff_id contDiff_id

/-- The map `z ↦ B z z` attached to a continuous bilinear map `B` is differentiable. -/
theorem _root_.ContinuousLinearMap.differentiable_apply_self (B : E →L[𝕜] E →L[𝕜] F) :
    Differentiable 𝕜 (fun z ↦ B z z) :=
  (ContinuousLinearMap.contDiff_apply_self (n := 1) B).differentiable one_ne_zero

/-- A symmetric continuous form that is linear over `𝕜` in its first argument and linear over
`𝕜'` in its second is `𝕜'`-bilinear, so its diagonal is differentiable over `𝕜'`.
Adapted from `New.differentiable_of_symm` in
`src/Lib/Shimura/ComplexTheta/AppellHumbertData.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC). -/
theorem _root_.ContinuousLinearMap.differentiable_apply_self_of_symm
    {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedSpace 𝕜' E] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
    (Q : E →L[𝕜] E →L[𝕜'] F) (hQ : ∀ u v, Q u v = Q v u) :
    Differentiable 𝕜' fun z ↦ Q z z := by
  have h_smul (c : 𝕜') (u : E) : Q (c • u) = c • Q u := by
    ext v
    rw [hQ (c • u) v, map_smul, hQ v u, _root_.smul_apply]
  exact ({ Q with map_smul' := h_smul } : E →L[𝕜'] E →L[𝕜'] F).differentiable_apply_self

/-- The map `z ↦ B z z` attached to a continuous bilinear map `B` is strictly differentiable at
`y`, with derivative the polarization of `B` evaluated at `y`. -/
theorem _root_.ContinuousLinearMap.hasStrictFDerivAt_apply_self (B : E →L[𝕜] E →L[𝕜] F) (y : E) :
    HasStrictFDerivAt (fun z ↦ B z z) (B.flip y + B y) y := by
  have h : HasStrictFDerivAt (fun z ↦ B z z)
      (B.precompR E y (ContinuousLinearMap.id 𝕜 E) +
        B.precompL E (ContinuousLinearMap.id 𝕜 E) y) y :=
    B.hasStrictFDerivAt_of_bilinear (hasStrictFDerivAt_id y) (hasStrictFDerivAt_id y)
  convert h using 1
  ext v
  simp [add_comm]

/-- The map `z ↦ B z z` attached to a continuous bilinear map `B` is differentiable at `y`, with
derivative the polarization of `B` evaluated at `y`. -/
theorem _root_.ContinuousLinearMap.hasFDerivAt_apply_self (B : E →L[𝕜] E →L[𝕜] F) (y : E) :
    HasFDerivAt (fun z ↦ B z z) (B.flip y + B y) y :=
  (ContinuousLinearMap.hasStrictFDerivAt_apply_self B y).hasFDerivAt

/-- At `y`, the differential of `z ↦ B z z` is `B.flip y + B y`. -/
@[simp]
theorem _root_.ContinuousLinearMap.fderiv_apply_self (B : E →L[𝕜] E →L[𝕜] F) (y : E) :
    fderiv 𝕜 (fun z ↦ B z z) y = B.flip y + B y :=
  (ContinuousLinearMap.hasFDerivAt_apply_self B y).fderiv

/-- **The derivative of a quadratic map along a map.** Let `f x₀ = 0` and let `L` be the derivative
of `f` at `x₀`. As `x → x₀`, the derivative at `x` of `x ↦ B (x - x₀) (x - x₀)` in the direction
`f x` differs from its derivative `B (x - x₀) (L (x - x₀)) + B (L (x - x₀)) (x - x₀)` in the
direction `L (x - x₀)` by `o(‖x - x₀‖ ^ 2)`. -/
theorem _root_.HasFDerivAt.isLittleO_fderiv_apply_self_sub {B : E →L[𝕜] E →L[𝕜] F}
    {f : E → E} {L : E →L[𝕜] E} {x₀ : E} (hf : HasFDerivAt f L x₀) (hf₀ : f x₀ = 0) :
    (fun x ↦ fderiv 𝕜 (fun x ↦ B (x - x₀) (x - x₀)) x (f x) -
      (B (x - x₀) (L (x - x₀)) + B (L (x - x₀)) (x - x₀))) =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ 2 := by
  have hg : (fun x ↦ ‖f x - L (x - x₀)‖) =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ := by
    simpa only [hf₀, sub_zero] using hf.isLittleO.norm_norm
  have h₁ := (B.isBoundedBilinearMap.isBigO_comp (l := 𝓝 x₀) (g := fun x ↦ x - x₀)
    (h := fun x ↦ f x - L (x - x₀))).trans_isLittleO ((isBigO_refl _ _).mul_isLittleO hg)
  have h₂ := (B.isBoundedBilinearMap.isBigO_comp (l := 𝓝 x₀) (g := fun x ↦ f x - L (x - x₀))
    (h := fun x ↦ x - x₀)).trans_isLittleO (hg.mul_isBigO (isBigO_refl _ _))
  refine (h₁.add h₂).congr (fun x ↦ ?_) fun x ↦ (sq _).symm
  have hd : HasFDerivAt (fun x ↦ B (x - x₀) (x - x₀)) (B.flip (x - x₀) + B (x - x₀)) x :=
    (hasFDerivAt_comp_sub (f := fun z ↦ B z z) x₀).2 (B.hasFDerivAt_apply_self (x - x₀))
  rw [hd.fderiv, _root_.add_apply, ContinuousLinearMap.flip_apply]
  simp only [map_sub, _root_.sub_apply]
  abel

/-- For a symmetric continuous bilinear map `B` over a field in which `2 ≠ 0`, the quadratic map
`z ↦ 2⁻¹ • B z z` is polarized by `B`: `2⁻¹ B (y + z) (y + z) = 2⁻¹ B y y + 2⁻¹ B z z + B y z`. -/
theorem _root_.ContinuousLinearMap.inv_two_smul_apply_self_add_of_symm [NeZero (2 : 𝕜)]
    (B : E →L[𝕜] E →L[𝕜] F) (hB : ∀ v w, B v w = B w v) (y z : E) :
    (2⁻¹ : 𝕜) • B (y + z) (y + z) = (2⁻¹ : 𝕜) • B y y + (2⁻¹ : 𝕜) • B z z + B y z := by
  have h : (2⁻¹ : 𝕜) • B y z + (2⁻¹ : 𝕜) • B z y = B y z := by
    rw [hB z y, ← smul_add, ← two_smul 𝕜, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  conv_rhs => rw [← h]
  simp only [map_add, add_apply, smul_add]
  abel

/-- The quadratic map `z ↦ 2⁻¹ • B z z` of a continuous bilinear map is homogeneous of degree two:
`2⁻¹ B (c y) (c y) = c² 2⁻¹ B y y`. -/
theorem _root_.ContinuousLinearMap.inv_two_smul_apply_self_smul (B : E →L[𝕜] E →L[𝕜] F) (c : 𝕜)
    (y : E) : (2⁻¹ : 𝕜) • B (c • y) (c • y) = c ^ 2 • (2⁻¹ : 𝕜) • B y y := by
  simp only [map_smul, smul_apply]
  module

/-- The quadratic map `z ↦ 2⁻¹ • B z z` of a continuous bilinear map is bounded by a constant
multiple of `‖z‖²`. The constant is not given in terms of `‖B‖`, so that the statement also applies
when the instance search finds no norm on the space of bilinear maps. -/
theorem _root_.ContinuousLinearMap.exists_norm_inv_two_smul_apply_self_le
    (B : E →L[𝕜] E →L[𝕜] F) : ∃ C, 0 < C ∧ ∀ y, ‖(2⁻¹ : 𝕜) • B y y‖ ≤ C * ‖y‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := B.isBoundedBilinearMap.bound
  refine ⟨(‖(2⁻¹ : 𝕜)‖ + 1) * C, by positivity, fun y ↦ ?_⟩
  calc ‖(2⁻¹ : 𝕜) • B y y‖ = ‖(2⁻¹ : 𝕜)‖ * ‖B y y‖ := norm_smul _ _
    _ ≤ (‖(2⁻¹ : 𝕜)‖ + 1) * (C * ‖y‖ * ‖y‖) :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) (h y y) (norm_nonneg _) (by positivity)
    _ = (‖(2⁻¹ : 𝕜)‖ + 1) * C * ‖y‖ ^ 2 := by ring

/-- For a symmetric continuous bilinear map `B` over a field in which `2 ≠ 0`, the quadratic map
`z ↦ 2⁻¹ • B z z` is strictly differentiable at `y`, with derivative `B y`. -/
theorem _root_.ContinuousLinearMap.hasStrictFDerivAt_inv_two_smul_apply_self_of_symm
    [NeZero (2 : 𝕜)] (B : E →L[𝕜] E →L[𝕜] F) (hB : ∀ v w, B v w = B w v) (y : E) :
    HasStrictFDerivAt (fun z ↦ (2⁻¹ : 𝕜) • B z z) (B y) y := by
  refine ((B.hasStrictFDerivAt_apply_self y).const_smul (2⁻¹ : 𝕜)).congr_fderiv ?_
  ext v
  rw [smul_apply, add_apply, ContinuousLinearMap.flip_apply, hB v y, ← two_smul 𝕜, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- For a symmetric continuous bilinear map `B` over a field in which `2 ≠ 0`, the quadratic map
`z ↦ 2⁻¹ • B z z` has derivative `B y` at `y`. -/
theorem _root_.ContinuousLinearMap.hasFDerivAt_inv_two_smul_apply_self_of_symm [NeZero (2 : 𝕜)]
    (B : E →L[𝕜] E →L[𝕜] F) (hB : ∀ v w, B v w = B w v) (y : E) :
    HasFDerivAt (fun z ↦ (2⁻¹ : 𝕜) • B z z) (B y) y :=
  (B.hasStrictFDerivAt_inv_two_smul_apply_self_of_symm hB y).hasFDerivAt

/-- For a symmetric continuous bilinear map `B` over a field in which `2 ≠ 0`, the differential
of `z ↦ 2⁻¹ • B z z` at `y` is `B y`. -/
@[simp]
theorem _root_.ContinuousLinearMap.fderiv_inv_two_smul_apply_self_of_symm [NeZero (2 : 𝕜)]
    (B : E →L[𝕜] E →L[𝕜] F) (hB : ∀ v w, B v w = B w v) (y : E) :
    fderiv 𝕜 (fun z ↦ (2⁻¹ : 𝕜) • B z z) y = B y :=
  (B.hasFDerivAt_inv_two_smul_apply_self_of_symm hB y).fderiv

/-- For a symmetric continuous bilinear form `B` over a field in which `2 ≠ 0`, the quadratic
function `z ↦ B z z / 2` has derivative `B y` at `y`. This is the scalar case of
`ContinuousLinearMap.hasFDerivAt_inv_two_smul_apply_self_of_symm`. -/
theorem _root_.ContinuousLinearMap.hasFDerivAt_apply_self_div_two_of_symm [NeZero (2 : 𝕜)]
    (B : E →L[𝕜] E →L[𝕜] 𝕜) (hB : ∀ v w, B v w = B w v) (y : E) :
    HasFDerivAt (fun z ↦ B z z / 2) (B y) y := by
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    B.hasFDerivAt_inv_two_smul_apply_self_of_symm hB y

/-- For a symmetric continuous bilinear form `B` over a field in which `2 ≠ 0`, the differential
of `z ↦ B z z / 2` at `y` is `B y`. -/
@[simp]
theorem _root_.ContinuousLinearMap.fderiv_apply_self_div_two_of_symm [NeZero (2 : 𝕜)]
    (B : E →L[𝕜] E →L[𝕜] 𝕜) (hB : ∀ v w, B v w = B w v) (y : E) :
    fderiv 𝕜 (fun z ↦ B z z / 2) y = B y :=
  (B.hasFDerivAt_apply_self_div_two_of_symm hB y).fderiv

/-- The second derivative of `z ↦ B z z` is the constant `B.flip + B`. -/
@[simp]
theorem _root_.ContinuousLinearMap.fderiv_fderiv_apply_self (B : E →L[𝕜] E →L[𝕜] F) (y : E) :
    fderiv 𝕜 (fderiv 𝕜 fun z ↦ B z z) y = B.flip + B := by
  have hEq : (fderiv 𝕜 fun z ↦ B z z) = fun z ↦ (B.flip + B) z := by
    funext z
    rw [ContinuousLinearMap.fderiv_apply_self, add_apply]
  rw [hEq]
  exact (B.flip + B).fderiv

/-- The derivative of `y ↦ B (u y) (∂_w u y)` in the direction `v`, at a point where `u` is `C²`,
is `B (u) (∂_v ∂_w u) + B (∂_v u) (∂_w u)`. -/
theorem _root_.ContinuousLinearMap.hasFDerivAt_bilinear_fderiv_apply (B : F →L[𝕜] F →L[𝕜] G)
    {u : E → F} {z : E} (hu : ContDiffAt 𝕜 2 u z) (w : E) :
    HasFDerivAt (fun y ↦ B (u y) (fderiv 𝕜 u y w))
      (B.precompR E (u z) ((fderiv 𝕜 (fderiv 𝕜 u) z).flip w) +
        B.precompL E (fderiv 𝕜 u z) (fderiv 𝕜 u z w)) z :=
  B.hasFDerivAt_of_bilinear (hu.differentiableAt (by norm_num)).hasFDerivAt
    (hu.hasFDerivAt_fderiv_apply le_rfl w)

/-- If `u` is `C^(n+1)` at `z`, then `y ↦ B (u y) (∂_w u y)` is `C^n` at `z`. -/
theorem _root_.ContinuousLinearMap.contDiffAt_bilinear_fderiv_apply (B : F →L[𝕜] F →L[𝕜] G)
    {u : E → F} {z : E} (hu : ContDiffAt 𝕜 (n + 1) u z) (w : E) :
    ContDiffAt 𝕜 n (fun y ↦ B (u y) (fderiv 𝕜 u y w)) z :=
  (B.contDiff.contDiffAt.comp z (hu.of_le le_self_add)).clm_apply
    ((hu.fderiv_right le_rfl).clm_apply contDiffAt_const)

/-- If the pairing `s ↦ B (u s) (v s)` of two curves is constant, its derivative
`B u' (v t) + B (u t) v'` vanishes. -/
theorem _root_.ContinuousLinearMap.apply_add_apply_eq_zero_of_const (B : E →L[𝕜] F →L[𝕜] G)
    {u : 𝕜 → E} {v : 𝕜 → F} {u' : E} {v' : F} {t : 𝕜} (hu : HasDerivAt u u' t)
    (hv : HasDerivAt v v' t) {c : G} (h : ∀ s, B (u s) (v s) = c) :
    B u' (v t) + B (u t) v' = 0 := by
  have hd := B.hasDerivAt_of_bilinear (fun _ ↦ hu) (fun _ ↦ hv)
  rw [funext h, add_comm] at hd
  exact hd.unique (hasDerivAt_const t c)

/-- The pullback `(v, w) ↦ B (L v) (L w)` of a continuous bilinear map `B` along a continuous linear
map `L` is `C^n` as a function of the pair `(B, L)`. -/
theorem _root_.ContinuousLinearMap.contDiff_precomp_comp :
    ContDiff 𝕜 n fun p : (F →L[𝕜] F →L[𝕜] G) × (E →L[𝕜] F) ↦
      (ContinuousLinearMap.precomp G p.2).comp (p.1.comp p.2) := by
  have h : (fun p : (F →L[𝕜] F →L[𝕜] G) × (E →L[𝕜] F) ↦
      (ContinuousLinearMap.precomp G p.2).comp (p.1.comp p.2)) = fun p ↦
      ((ContinuousLinearMap.compL 𝕜 E F G).flip p.2).comp (p.1.comp p.2) := by
    ext p v w
    rfl
  rw [h]
  exact ((ContinuousLinearMap.compL 𝕜 E F G).flip.contDiff.comp contDiff_snd).clm_comp
    (contDiff_fst.clm_comp contDiff_snd)

/-- The pullback `(v, w) ↦ B x (L₁ x v) (L₂ x w)` of a `C^n` family of continuous bilinear maps
along two `C^n` families of continuous linear maps is `C^n`. -/
theorem _root_.ContDiffOn.clm_bilinearComp {P E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂]
    [NormedSpace 𝕜 E₂] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂]
    [NormedSpace 𝕜 F₂] {s : Set P} {B : P → F₁ →L[𝕜] F₂ →L[𝕜] G} {L₁ : P → E₁ →L[𝕜] F₁}
    {L₂ : P → E₂ →L[𝕜] F₂} (hB : ContDiffOn 𝕜 n B s) (hL₁ : ContDiffOn 𝕜 n L₁ s)
    (hL₂ : ContDiffOn 𝕜 n L₂ s) :
    ContDiffOn 𝕜 n (fun x ↦ (B x).bilinearComp (L₁ x) (L₂ x)) s := by
  refine (((ContinuousLinearMap.compL 𝕜 E₂ F₂ G).flip.contDiff.comp_contDiffOn hL₂).clm_comp
    (hB.clm_comp hL₁)).congr fun x _ ↦ ?_
  -- Both sides pull `B x` back along `L₁ x` in the first slot and `L₂ x` in the second.
  ext u v
  rfl

/-- Pulling back a varying continuous bilinear map along two varying continuous linear maps
preserves differentiability at a point. -/
theorem _root_.DifferentiableAt.clm_bilinearComp {P E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {B : P → F₁ →L[𝕜] F₂ →L[𝕜] G}
    {L₁ : P → E₁ →L[𝕜] F₁} {L₂ : P → E₂ →L[𝕜] F₂} {x : P}
    (hB : DifferentiableAt 𝕜 B x) (hL₁ : DifferentiableAt 𝕜 L₁ x)
    (hL₂ : DifferentiableAt 𝕜 L₂ x) :
    DifferentiableAt 𝕜 (fun y ↦ (B y).bilinearComp (L₁ y) (L₂ y)) x := by
  have h₂ := ((ContinuousLinearMap.compL 𝕜 E₂ F₂ G).flip.differentiableAt).comp x hL₂
  refine (h₂.clm_comp (hB.clm_comp hL₁)).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro y
  ext u v
  -- Both sides evaluate `B y` at `L₁ y u` and `L₂ y v`.
  rfl

/-- The derivative of a bilinear pullback by `fderiv 𝕜 f` includes the derivatives of the
bilinear form and of each of its two vector arguments. -/
theorem _root_.DifferentiableAt.fderiv_apply_of_bilinear_pullback
    {B : E → E →L[𝕜] E →L[𝕜] G} {C : F → F →L[𝕜] F →L[𝕜] G}
    {f : E → F} {x : E} (hC : DifferentiableAt 𝕜 C (f x))
    (hf : DifferentiableAt 𝕜 f x) (hD : DifferentiableAt 𝕜 (fderiv 𝕜 f) x)
    (hpull : ∀ᶠ y in 𝓝 x, ∀ u v, B y u v = C (f y) (fderiv 𝕜 f y u) (fderiv 𝕜 f y v))
    (a u v : E) :
    fderiv 𝕜 B x a u v =
      fderiv 𝕜 C (f x) (fderiv 𝕜 f x a) (fderiv 𝕜 f x u) (fderiv 𝕜 f x v) +
        C (f x) (fderiv 𝕜 (fderiv 𝕜 f) x a u) (fderiv 𝕜 f x v) +
        C (f x) (fderiv 𝕜 f x u) (fderiv 𝕜 (fderiv 𝕜 f) x a v) := by
  have hB : DifferentiableAt 𝕜 B x :=
    ((hC.comp x hf).clm_bilinearComp hD hD).congr_of_eventuallyEq <|
      hpull.mono fun y hy ↦ by
        ext u v
        exact hy u v
  have heq : (fun y ↦ B y u v) =ᶠ[𝓝 x]
      fun y ↦ C (f y) (fderiv 𝕜 f y u) (fderiv 𝕜 f y v) :=
    hpull.mono fun y hy ↦ hy u v
  have hv (w : E) : DifferentiableAt 𝕜 (fun y ↦ fderiv 𝕜 f y w) x :=
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).differentiableAt
  rw [← fderiv_clm_apply_const_apply₂ hB u v a, heq.fderiv_eq]
  have hprod := fderiv_bilin_apply (hC.comp x hf) (hv u) (hv v) a
  rw [fderiv_comp x hC hf] at hprod
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    fderiv_clm_apply_const_apply hD] using hprod

/-- The pullback `(v, w) ↦ B (L₁ v) (L₂ w)` of a continuous bilinear map `B` along two continuous
linear maps `L₁`, `L₂` is jointly continuous in `(B, L₁, L₂)`. -/
theorem _root_.ContinuousLinearMap.continuous_bilinearComp {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] :
    Continuous fun p : (F₁ →L[𝕜] F₂ →L[𝕜] G) × (E₁ →L[𝕜] F₁) × (E₂ →L[𝕜] F₂) ↦
      p.1.bilinearComp p.2.1 p.2.2 :=
  (contDiffOn_univ.1 (contDiffOn_fst.clm_bilinearComp (n := 0)
    (contDiff_fst.comp contDiff_snd).contDiffOn
    (contDiff_snd.comp contDiff_snd).contDiffOn)).continuous

/-- The pullback `(v, w) ↦ B x (L₁ x v) (L₂ x w)` of a family of continuous bilinear maps along two
families of continuous linear maps, all continuous at `x₀`, is continuous at `x₀`. -/
theorem _root_.ContinuousAt.clm_bilinearComp {X E₁ E₂ F₁ F₂ : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    {B : X → F₁ →L[𝕜] F₂ →L[𝕜] G} {L₁ : X → E₁ →L[𝕜] F₁} {L₂ : X → E₂ →L[𝕜] F₂} {x₀ : X}
    (hB : ContinuousAt B x₀) (hL₁ : ContinuousAt L₁ x₀) (hL₂ : ContinuousAt L₂ x₀) :
    ContinuousAt (fun x ↦ (B x).bilinearComp (L₁ x) (L₂ x)) x₀ :=
  ContinuousLinearMap.continuous_bilinearComp.continuousAt.comp (f := fun x ↦ (B x, L₁ x, L₂ x))
    (hB.prodMk (hL₁.prodMk hL₂))

noncomputable section PullbackBilin

-- Cache the canonical operator-space instances: searching for the structure on nested operator
-- spaces otherwise fails.
private local instance : NormedAddCommGroup (E →L[𝕜] G) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace 𝕜 (E →L[𝕜] G) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (F →L[𝕜] G) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace 𝕜 (F →L[𝕜] G) := ContinuousLinearMap.toNormedSpace

/-- The iterated derivatives of a family `B` of bilinear maps, read along a continuous linear map
`u` and pulled back along `u`, are those of `B` at the image point, taken in the directions of the
images under `u` and pulled back along `u`. -/
theorem _root_.ContinuousLinearMap.iteratedFDeriv_pullbackBilinL_comp
    {B : F → F →L[𝕜] F →L[𝕜] G} {U : Set F} (hU : IsOpen U) (hB : ContDiffOn 𝕜 n B U)
    (u : E →L[𝕜] F) {z : E} (hz : u z ∈ U) {m : ℕ} (hm : m ≤ n) :
    iteratedFDeriv 𝕜 m (ContinuousLinearMap.pullbackBilinL u ∘ (B ∘ u)) z =
      (ContinuousLinearMap.pullbackBilinL u).compContinuousMultilinearMap
        ((iteratedFDeriv 𝕜 m B (u z)).compContinuousLinearMap fun _ ↦ u) := by
  have hU' : IsOpen (u ⁻¹' U) := hU.preimage u.continuous
  have hBu : ContDiffAt 𝕜 n (B ∘ u) z :=
    (hB.contDiffAt (hU.mem_nhds hz)).comp z u.contDiff.contDiffAt
  rw [(ContinuousLinearMap.pullbackBilinL u).iteratedFDeriv_comp_left hBu hm,
    ← iteratedFDerivWithin_of_isOpen m hU' hz, ← iteratedFDerivWithin_of_isOpen m hU hz,
    u.iteratedFDerivWithin_comp_right hB hU.uniqueDiffOn hU'.uniqueDiffOn hz hm]

end PullbackBilin

/-- If a family `A` of continuous linear maps is continuous at `p`, then `(x, q) ↦ A q x` is
differentiable at `(0, p)`, with derivative `(x, q) ↦ A p x`. No differentiability in `q` is
needed. -/
theorem _root_.ContinuousAt.hasFDerivAt_clm_apply_zero {P : Type*} [NormedAddCommGroup P]
    [NormedSpace 𝕜 P] {A : P → E →L[𝕜] F} {p : P} (hA : ContinuousAt A p) :
    HasFDerivAt (fun q : E × P ↦ A q.2 q.1) ((A p).comp (ContinuousLinearMap.fst 𝕜 E P))
      (0, p) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h : E × P ↦ A ((0, p) + h).2 ((0, p) + h).1 - A (0, p).2 (0, p).1 -
      (A p).comp (ContinuousLinearMap.fst 𝕜 E P) h) = fun h ↦ (A (p + h.2) - A p) h.1 := by
    ext h
    simp
  have htend : Filter.Tendsto (fun h : E × P ↦ ‖A (p + h.2) - A p‖) (nhds 0) (nhds 0) := by
    have : Filter.Tendsto (fun h : E × P ↦ A (p + h.2)) (nhds 0) (nhds (A p)) := by
      refine hA.tendsto.comp ?_
      simpa using (tendsto_const_nhds (x := p)).add
        ((continuous_snd (X := E) (Y := P)).tendsto (0 : E × P))
    simpa using (this.sub_const (A p)).norm
  rw [hrem]
  refine Asymptotics.IsBigO.trans_isLittleO
    (g := fun h : E × P ↦ ‖A (p + h.2) - A p‖ * ‖h‖) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact ((A (p + h.2) - A p).le_opNorm h.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le h) (norm_nonneg _))
  · have h := ((Asymptotics.isLittleO_one_iff ℝ).2 htend).mul_isBigO
      (Asymptotics.isBigO_refl (fun h : E × P ↦ ‖h‖) (nhds 0))
    simp only [one_mul] at h
    exact h.trans_isBigO (Asymptotics.isBigO_norm_left.2 (Asymptotics.isBigO_refl _ _))

end TauCeti

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative at the origin of a local map preserving quadratic functions also preserves
those quadratic functions. Only differentiability at the origin is required; the bilinear forms
need not be symmetric or nondegenerate. -/
theorem apply_self_fderiv_eq_of_eventuallyEq (B : F →L[ℝ] F →L[ℝ] ℝ)
    (C : E →L[ℝ] E →L[ℝ] ℝ) {φ : E → F} (hφ : DifferentiableAt ℝ φ 0) (hφ0 : φ 0 = 0)
    (h : (fun y ↦ B (φ y) (φ y)) =ᶠ[nhds 0] (fun y ↦ C y y)) (v : E) :
    B (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 v) = C v v := by
  -- Rescale along the ray through v; quadratic homogeneity removes the scale.
  have hlim := hφ.hasFDerivAt.lim_real v
  simp only [zero_add, hφ0, sub_zero] at hlim
  have hquad := (B.continuous₂.tendsto _).comp (hlim.prodMk_nhds hlim)
  have hnear : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • v) Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v
  have heq : (fun t : ℝ ↦ B (t • φ (t⁻¹ • v)) (t • φ (t⁻¹ • v)))
      =ᶠ[Filter.atTop] (fun _ ↦ C v v) := by
    filter_upwards [hnear.eventually h, Filter.eventually_ne_atTop 0] with t ht ht0
    simp only [map_smul, smul_apply, smul_smul]
    rw [ht]
    simp [mul_assoc, ht0]
  exact tendsto_nhds_unique hquad (tendsto_const_nhds.congr' heq.symm)

end ContinuousLinearMap

end
