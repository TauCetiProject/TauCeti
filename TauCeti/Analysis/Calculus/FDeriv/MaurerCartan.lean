/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.Div
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Algebra.Ring.SquareZero
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.InverseProduct

/-!
# Fréchet calculus of the right Maurer–Cartan form

For a map `O` into a normed algebra, the right Maurer–Cartan form at `x` sends
`v` to `fderiv 𝕜 O x v * Ring.inverse (O x)`. This vanishes if `O` is not differentiable at
`x` or if `O x` is not a unit. This file gives the product, constant-multiplier,
inverse, dilation and pullback formulas and the regularity of the form, and computes the form of a
square-zero perturbation.
Over an `IsRCLikeNormedField 𝕜`, on a preconnected open set, differentiable unit-valued maps
with equal forms and equal values at a point agree throughout the set.

For a horizontal equation `A(t) * B₁(t) = B₂(t) * C` near `s` with a constant `C`,
differentiable frames and unit values at `s`, the forward q-Lax equation is
`∂ᵥA = Ω₂(v) * A - A * Ω₁(v)`, where `Ω₁` and `Ω₂` are the right Maurer–Cartan forms of the
frames at `s` (`DifferentiableAt.fderiv_apply_eq_rightMaurerCartan_apply_mul_sub_mul`).
If the horizontal equation holds locally for the families precomposed with a differentiable map
`φ`, the corresponding equation for `A ∘ φ` uses the pulled-back forms `Ωᵢ ∘ dφ`
(`DifferentiableAt.fderiv_comp_apply_eq_rightMaurerCartan_apply_mul_sub_mul`).

For maps of class `minSmoothness 𝕜 2` with unit values near the point, the form satisfies
`∂ᵥ(O;w) - ∂_w(O;v) = [O;v, O;w]` (`ContDiffAt.fderiv_rightMaurerCartan_sub_swap`).

The normalized gauge formula for `G B G₀⁻¹` follows by the constant and product rules.
See the checked example in `TauCeti.Examples.Analysis.Calculus.FDeriv.MaurerCartan`.

## References

* The `O;x` convention and the product and inverse rules follow Lemma 3.4 of S.-J. Oh and D. Tataru,
  *The hyperbolic Yang–Mills equation for connections in an arbitrary topological class*,
  Comm. Math. Phys. 365 (2019), no. 2, 683–739.
  Both flatness formulations here express the first identity of Equation (3.9).
  [arXiv:1709.08604](https://arxiv.org/abs/1709.08604).
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped Ring Topology ContDiff

namespace TauCeti

section Topological

variable (𝕜 : Type*) {E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E]
  [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- The **right Maurer–Cartan form** `O;x = (∂O) O⁻¹` of a map `O : E → 𝔸` at `x` sends
`v` to `fderiv 𝕜 O x v * Ring.inverse (O x)`. It defaults to zero if `O` is not differentiable
at `x` or if `O x` is not a unit. -/
def rightMaurerCartan (O : E → 𝔸) (x : E) : E →L[𝕜] 𝔸 :=
  (mul 𝕜 𝔸).flip (O x)⁻¹ʳ ∘L fderiv 𝕜 O x

/-- The right Maurer–Cartan form as a family of continuous linear maps. -/
theorem rightMaurerCartan_def (O : E → 𝔸) :
    rightMaurerCartan 𝕜 O = fun x ↦ (mul 𝕜 𝔸).flip (O x)⁻¹ʳ ∘L fderiv 𝕜 O x :=
  (rfl)

variable {𝕜}

@[simp]
theorem rightMaurerCartan_apply (O : E → 𝔸) (x v : E) :
    rightMaurerCartan 𝕜 O x v = fderiv 𝕜 O x v * (O x)⁻¹ʳ :=
  (rfl)

section
variable [ContinuousAdd E] [ContinuousSMul 𝕜 E]

/-- Compute the right Maurer–Cartan form directly from a specified Fréchet derivative. -/
theorem _root_.HasFDerivAt.rightMaurerCartan_apply {O : E → 𝔸} {L : E →L[𝕜] 𝔸} {x : E}
    (h : HasFDerivAt O L x) (v : E) :
    rightMaurerCartan 𝕜 O x v = L v * (O x)⁻¹ʳ := by
  rw [TauCeti.rightMaurerCartan_apply, h.fderiv]
end

/-- The `fderiv` is the right Maurer–Cartan form multiplied by the value of the map at an
invertible point. -/
theorem _root_.IsUnit.fderiv_apply_eq_rightMaurerCartan_apply_mul {O : E → 𝔸} {x : E}
    (hOx : IsUnit (O x)) (v : E) :
    fderiv 𝕜 O x v = rightMaurerCartan 𝕜 O x v * O x := by
  rw [rightMaurerCartan_apply, Ring.inverse_mul_cancel_right _ _ hOx]

/-- A constant map has vanishing Maurer–Cartan form. -/
@[simp]
theorem rightMaurerCartan_const (c : 𝔸) : rightMaurerCartan 𝕜 (fun _ : E ↦ c) = 0 := by
  ext x v
  simp

variable [ContinuousAdd E] [ContinuousSMul 𝕜 E]
variable {O : E → 𝔸} {x : E}

/-- Right multiplication by a constant unit leaves the right Maurer–Cartan form unchanged:
`(Oc);x = O;x`. -/
@[simp] theorem _root_.IsUnit.rightMaurerCartan_mul_const {c : 𝔸} (hc : IsUnit c) :
    rightMaurerCartan 𝕜 (fun y ↦ O y * c) x = rightMaurerCartan 𝕜 O x := by
  let := hc.op.invertible
  have hd : fderiv 𝕜 (fun y ↦ O y * c) x = MulOpposite.op c • fderiv 𝕜 O x := by
    have he : (fun y ↦ O y * c) = MulOpposite.op c • O := by
      funext y
      rw [Pi.smul_apply, op_smul_eq_mul]
    rw [he, fderiv_const_smul_of_invertible]
  ext v
  rw [rightMaurerCartan_apply, rightMaurerCartan_apply, hd, FunLike.coe_smul, Pi.smul_apply,
    op_smul_eq_mul, Ring.inverse_mul (.inr hc), ← mul_assoc, Ring.mul_inverse_cancel_right _ _ hc]

/-- Left multiplication by a constant unit conjugates the right Maurer–Cartan form:
`(cO);x = c (O;x) c⁻¹`. -/
theorem _root_.IsUnit.rightMaurerCartan_const_mul {c : 𝔸} (hc : IsUnit c) :
    rightMaurerCartan 𝕜 (fun y ↦ c * O y) x =
      mulLeftRight 𝕜 𝔸 c c⁻¹ʳ ∘L rightMaurerCartan 𝕜 O x := by
  let := hc.invertible
  have hd : fderiv 𝕜 (fun y ↦ c * O y) x = c • fderiv 𝕜 O x :=
    fderiv_const_smul_of_invertible (f := O) c
  ext v
  simp [hd, Ring.inverse_mul (.inl hc), mul_assoc]

/-- If `φ` is differentiable at `y` and `O` is differentiable at `φ y`, then pulling back the
right Maurer–Cartan form gives `(O ∘ φ);y = (O;φ y) ∘ dφ(y)`. -/
theorem _root_.DifferentiableAt.rightMaurerCartan_comp {E' : Type*} [AddCommGroup E']
    [Module 𝕜 E'] [TopologicalSpace E'] [ContinuousAdd E'] [ContinuousSMul 𝕜 E']
    {φ : E' → E} {y : E'} (hO : DifferentiableAt 𝕜 O (φ y))
    (hφ : DifferentiableAt 𝕜 φ y) :
    rightMaurerCartan 𝕜 (O ∘ φ) y = rightMaurerCartan 𝕜 O (φ y) ∘L fderiv 𝕜 φ y := by
  ext v
  simp [rightMaurerCartan_apply, fderiv_comp y hO hφ]

end Topological

variable {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- Right Maurer–Cartan form of a weighted sum in a normed algebra divided by a nonzero
weighted scalar sum, with both families of weights fixed. -/
theorem rightMaurerCartan_inv_smul_sum
    {I J : Type*} [Fintype I] [Fintype J] (a : I → 𝕜) (b : J → 𝕜)
    (p_c : I → E → 𝕜)
    (P_c : J → E → 𝔸) {s : E}
    (hp_diff : ∀ k, DifferentiableAt 𝕜 (p_c k) s)
    (hP_diff : ∀ k, DifferentiableAt 𝕜 (P_c k) s)
    (hp_ne : (∑ k : I, p_c k s * a k) ≠ 0) (v : E) :
    rightMaurerCartan 𝕜
        (fun t ↦ (∑ k : I, p_c k t * a k)⁻¹ • (∑ k : J, b k • P_c k t)) s v =
      ((∑ k : I, p_c k s * a k)⁻¹ • (∑ k : J, b k • fderiv 𝕜 (P_c k) s v) +
        (-((∑ k : I, p_c k s * a k) ^ 2)⁻¹ * (∑ k : I, a k * fderiv 𝕜 (p_c k) s v)) •
          (∑ k : J, b k • P_c k s)) *
        ((∑ k : I, p_c k s * a k)⁻¹ • (∑ k : J, b k • P_c k s))⁻¹ʳ := by
  rw [(hasFDerivAt_inv_smul_sum a b p_c P_c hp_diff hP_diff hp_ne).rightMaurerCartan_apply]
  simp only [add_apply, smul_apply, smulRight_apply, sum_apply, ContinuousLinearMap.comp_apply,
    toSpanSingleton_apply, smul_eq_mul, neg_mul, neg_smul, mul_neg]
  rw [mul_comm (∑ x : I, a x * fderiv 𝕜 (p_c x) s v)]

variable {O O' : E → 𝔸} {x : E}

/-- For two maps differentiable at `x` with `O' x` a unit, the right Maurer–Cartan form of
the product is the form of `O` plus the form of `O'` acted on by
`v ↦ O x * v * Ring.inverse (O x)`. This uses the totalized inverse even for singular `O x`. -/
theorem rightMaurerCartan_mul (hO : DifferentiableAt 𝕜 O x) (hO' : DifferentiableAt 𝕜 O' x)
    (hO'x : IsUnit (O' x)) :
    rightMaurerCartan 𝕜 (fun y ↦ O y * O' y) x =
      rightMaurerCartan 𝕜 O x + mulLeftRight 𝕜 𝔸 (O x) (O x)⁻¹ʳ ∘L rightMaurerCartan 𝕜 O' x := by
  ext v
  simp [fderiv_fun_mul' hO hO', Ring.inverse_mul (.inr hO'x), add_mul, mul_assoc,
    Ring.mul_inverse_cancel_left _ _ hO'x]
  abel

/-- **Dilations.** If `O (c • y) = O y` for `y` near `x`, then the right Maurer–Cartan form of `O`
at `c • x` is `c⁻¹` times the form at `x`. In particular the form of a map that is homogeneous of
degree `0` is homogeneous of degree `-1`. -/
theorem rightMaurerCartan_smul_of_eventuallyEq {c : 𝕜} (hc : c ≠ 0)
    (h : (fun y ↦ O (c • y)) =ᶠ[𝓝 x] O) :
    rightMaurerCartan 𝕜 O (c • x) = c⁻¹ • rightMaurerCartan 𝕜 O x := by
  have hd : fderiv 𝕜 O x = c • fderiv 𝕜 O (c • x) := by rw [← h.fderiv_eq, fderiv_comp_smul]
  have hx : O (c • x) = O x := h.self_of_nhds
  ext v
  rw [smul_apply, rightMaurerCartan_apply, rightMaurerCartan_apply, hd, hx, smul_apply,
    smul_mul_assoc, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Regularity.** On an open set where `O` is `C^m` with invertible values, the right
Maurer–Cartan form of `O` is `C^k` for `k + 1 ≤ m`. -/
theorem contDiffOn_rightMaurerCartan [HasSummableGeomSeries 𝔸] {k m : ℕ∞ω} {s : Set E}
    (hO : ContDiffOn 𝕜 m O s) (hs : IsOpen s) (hunit : ∀ y ∈ s, IsUnit (O y))
    (hkm : k + 1 ≤ m) : ContDiffOn 𝕜 k (rightMaurerCartan 𝕜 O) s := by
  have hinv : ContDiffOn 𝕜 k (fun y ↦ (O y)⁻¹ʳ) s := fun y hy ↦ by
    obtain ⟨u, hu⟩ := hunit y hy
    exact (contDiffAt_ringInverse 𝕜 u).comp_contDiffWithinAt_of_eq y
      (hO.of_le (le_self_add.trans hkm) y hy) hu.symm
  rw [rightMaurerCartan_def]
  exact ((mul 𝕜 𝔸).flip.contDiff.comp_contDiffOn hinv).clm_comp (hO.fderiv_of_isOpen hs hkm)

/-- The right Maurer–Cartan form of a one-parameter square-zero perturbation. -/
theorem _root_.DifferentiableAt.rightMaurerCartan_one_add_smul_const {φ : E → 𝕜} {p : E} {N : 𝔸}
    (hφ : DifferentiableAt 𝕜 φ p) (hN : N * N = 0) :
    rightMaurerCartan 𝕜 (fun q ↦ 1 + φ q • N) p = (fderiv 𝕜 φ p).smulRight N := by
  have hz : (φ p • N) * (φ p • N) = 0 := by simp [hN]
  have hf : HasFDerivAt (fun q ↦ 1 + φ q • N) (fderiv 𝕜 φ p |>.smulRight N) p := by
    simpa using (hasFDerivAt_const (1 : 𝔸) p).fun_add (hφ.hasFDerivAt.smul_const N)
  let u : 𝔸ˣ := ⟨1 + φ p • N, 1 - φ p • N, one_add_mul_one_sub_of_mul_self_eq_zero hz,
    one_sub_mul_one_add_of_mul_self_eq_zero hz⟩
  have hinv : (1 + φ p • N)⁻¹ʳ = 1 - φ p • N := Ring.inverse_unit u
  ext v
  rw [rightMaurerCartan_apply, hf.fderiv, hinv, smulRight_apply]
  simp [mul_sub, hN]

/-- **Continuous-time `q`-Lax equation**: suppose `B₁` and `B₂` are differentiable
at `s`, and `B₁ s` and `B₂ s` are invertible. If `A t * B₁ t = B₂ t * C` near `s`
for a constant `C`, the derivative of `A` at `s` is determined by `A s` and the right
Maurer–Cartan forms of `B₁` and `B₂`. -/
theorem _root_.DifferentiableAt.hasFDerivAt_of_eventuallyEq_mul_right
    {A B₁ B₂ : E → 𝔸} {C : 𝔸}
    {s : E}
    (hB : DifferentiableAt 𝕜 B₁ s)
    (hB₂ : DifferentiableAt 𝕜 B₂ s) (hBu : IsUnit (B₁ s)) (hB₂u : IsUnit (B₂ s))
    (hhor : ∀ᶠ t in 𝓝 s, A t * B₁ t = B₂ t * C) :
    HasFDerivAt A
      ((mul 𝕜 𝔸).flip (A s) ∘L rightMaurerCartan 𝕜 B₂ s -
        mul 𝕜 𝔸 (A s) ∘L rightMaurerCartan 𝕜 B₁ s) s := by
  have hprod := (hB₂.mul_const C).hasFDerivAt.congr_of_eventuallyEq hhor
  have hA := hprod.of_mul_right_of_mul_eq_one hB.hasFDerivAt (Ring.mul_inverse_cancel _ hBu)
  refine hA.congr_fderiv ?_
  ext v
  have hval : C = (B₂ s)⁻¹ʳ * (A s * B₁ s) := by
    rw [hhor.self_of_nhds, Ring.inverse_mul_cancel_left _ _ hB₂u]
  have hC : C * (B₁ s)⁻¹ʳ = (B₂ s)⁻¹ʳ * A s := by
    rw [hval, mul_assoc, Ring.mul_inverse_cancel_right _ _ hBu]
  simp only [sub_apply, comp_apply, flip_apply, mul_apply',
    fderiv_mul_const' hB₂, smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul, sub_mul, mul_assoc, hC, rightMaurerCartan_apply]

/-- The directional form of the continuous-time Lax equation. -/
theorem _root_.DifferentiableAt.fderiv_apply_eq_rightMaurerCartan_apply_mul_sub_mul
    {A B₁ B₂ : E → 𝔸} {C : 𝔸}
    {s : E}
    (hB : DifferentiableAt 𝕜 B₁ s)
    (hB₂ : DifferentiableAt 𝕜 B₂ s) (hBu : IsUnit (B₁ s)) (hB₂u : IsUnit (B₂ s))
    (hhor : ∀ᶠ t in 𝓝 s, A t * B₁ t = B₂ t * C) (v : E) :
    fderiv 𝕜 A s v =
      rightMaurerCartan 𝕜 B₂ s v * A s - A s * rightMaurerCartan 𝕜 B₁ s v := by
  simpa only [sub_apply, comp_apply, flip_apply, mul_apply'] using
    DFunLike.congr_fun (hB.hasFDerivAt_of_eventuallyEq_mul_right hB₂ hBu hB₂u hhor).fderiv v

/-- If `φ` is differentiable at `u` and the two frames are differentiable with unit values at
`φ u`, a horizontal equation for the pulled-back families near `u` yields the `q`-Lax equation
with the pulled-back right Maurer–Cartan forms of `B₁` and `B₂`. -/
theorem _root_.DifferentiableAt.hasFDerivAt_comp_of_eventuallyEq_mul_right
    {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {A B₁ B₂ : E → 𝔸} {φ : E' → E} {C : 𝔸} {u : E'}
    (hB : DifferentiableAt 𝕜 B₁ (φ u))
    (hB₂ : DifferentiableAt 𝕜 B₂ (φ u)) (hφ : DifferentiableAt 𝕜 φ u)
    (hBu : IsUnit (B₁ (φ u))) (hB₂u : IsUnit (B₂ (φ u)))
    (hhor : ∀ᶠ w in 𝓝 u, A (φ w) * B₁ (φ w) = B₂ (φ w) * C) :
    HasFDerivAt (A ∘ φ)
      (((mul 𝕜 𝔸).flip (A (φ u)) ∘L rightMaurerCartan 𝕜 B₂ (φ u) -
        mul 𝕜 𝔸 (A (φ u)) ∘L rightMaurerCartan 𝕜 B₁ (φ u)) ∘L fderiv 𝕜 φ u) u := by
  have hd := DifferentiableAt.hasFDerivAt_of_eventuallyEq_mul_right (A := A ∘ φ)
    (B₁ := B₁ ∘ φ) (B₂ := B₂ ∘ φ)
    (hB.comp u hφ) (hB₂.comp u hφ) hBu hB₂u hhor
  refine hd.congr_fderiv ?_
  rw [hB₂.rightMaurerCartan_comp hφ, hB.rightMaurerCartan_comp hφ]
  ext v
  simp only [comp_apply, sub_apply, Function.comp_apply]

/-- Directional Lax equation after pulling back both frames along a differentiable map. -/
theorem _root_.DifferentiableAt.fderiv_comp_apply_eq_rightMaurerCartan_apply_mul_sub_mul
    {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {A B₁ B₂ : E → 𝔸} {φ : E' → E} {C : 𝔸} {u : E'}
    (hB : DifferentiableAt 𝕜 B₁ (φ u))
    (hB₂ : DifferentiableAt 𝕜 B₂ (φ u)) (hφ : DifferentiableAt 𝕜 φ u)
    (hBu : IsUnit (B₁ (φ u))) (hB₂u : IsUnit (B₂ (φ u)))
    (hhor : ∀ᶠ w in 𝓝 u, A (φ w) * B₁ (φ w) = B₂ (φ w) * C) (v : E') :
    fderiv 𝕜 (A ∘ φ) u v =
      (rightMaurerCartan 𝕜 B₂ (φ u) ∘L fderiv 𝕜 φ u) v * A (φ u) -
        A (φ u) * (rightMaurerCartan 𝕜 B₁ (φ u) ∘L fderiv 𝕜 φ u) v := by
  simpa only [sub_apply, comp_apply, flip_apply, mul_apply'] using
    DFunLike.congr_fun
      (hB.hasFDerivAt_comp_of_eventuallyEq_mul_right hB₂ hφ hBu hB₂u hhor).fderiv v

section Inverse

/-- For `O` differentiable at `x` and unit-valued near `x`, its inverse satisfies
`(O⁻¹);x = -Ad(O⁻¹)(O;x)`. -/
theorem rightMaurerCartan_ringInverse
    (hO : DifferentiableAt 𝕜 O x) (hu : ∀ᶠ y in 𝓝 x, IsUnit (O y)) :
    rightMaurerCartan 𝕜 (fun y ↦ (O y)⁻¹ʳ) x =
      -(mulLeftRight 𝕜 𝔸 (O x)⁻¹ʳ (O x) ∘L rightMaurerCartan 𝕜 O x) := by
  have hOx := hu.self_of_nhds
  ext v
  have h := (hO.hasFDerivAt.ringInverse_of_eventually_isUnit hu).fderiv
  rw [rightMaurerCartan_apply, h, Ring.inverse_inverse hOx]
  simp [mul_assoc, Ring.inverse_mul_cancel _ hOx]

/-- The right Maurer–Cartan form is differentiable at a point where the frame and its
derivative are differentiable and the frame takes unit values nearby. -/
theorem _root_.DifferentiableAt.rightMaurerCartan (hO : DifferentiableAt 𝕜 O x)
    (hdO : DifferentiableAt 𝕜 (fderiv 𝕜 O) x) (hu : ∀ᶠ y in 𝓝 x, IsUnit (O y)) :
    DifferentiableAt 𝕜 (TauCeti.rightMaurerCartan 𝕜 O) x := by
  have hi := (hO.hasFDerivAt.ringInverse_of_eventually_isUnit hu).differentiableAt
  rw [rightMaurerCartan_def]
  fun_prop (disch := assumption)

/-- For the right Maurer–Cartan form `Ω` of a locally unit-valued frame with differentiable
derivative and symmetric second derivative, `∂ᵥΩ(w) − ∂𝓌Ω(v) = [Ω(v), Ω(w)]`.
The derivatives are taken after evaluating the form on `w` and `v`, respectively. -/
theorem _root_.IsSymmSndFDerivAt.fderiv_rightMaurerCartan_apply_sub_swap
    (hs : IsSymmSndFDerivAt 𝕜 O x) (hO : DifferentiableAt 𝕜 O x)
    (hdO : DifferentiableAt 𝕜 (fderiv 𝕜 O) x)
    (hu : ∀ᶠ y in 𝓝 x, IsUnit (O y)) (v w : E) :
    fderiv 𝕜 (fun y ↦ rightMaurerCartan 𝕜 O y w) x v -
      fderiv 𝕜 (fun y ↦ rightMaurerCartan 𝕜 O y v) x w =
      ⁅rightMaurerCartan 𝕜 O x v, rightMaurerCartan 𝕜 O x w⁆ := by
  have hi := hO.hasFDerivAt.ringInverse_of_eventually_isUnit hu
  have hd (u : E) : HasFDerivAt (fun y ↦ fderiv 𝕜 O y u)
      ((fderiv 𝕜 (fderiv 𝕜 O) x).flip u) x := by
    simpa using hdO.hasFDerivAt.clm_apply (hasFDerivAt_const u x)
  simp only [rightMaurerCartan_apply, fun u ↦ ((hd u).fun_mul' hi).fderiv]
  simp [hs w v, Ring.lie_def, mul_assoc]
  abel

/-- For a locally unit-valued frame of class at least `minSmoothness 𝕜 2` at the point,
the right Maurer–Cartan form satisfies
`∂ᵥΩ(w) − ∂𝓌Ω(v) = [Ω(v), Ω(w)]`.
The derivatives are taken after evaluating the form on `w` and `v`, respectively. -/
theorem _root_.ContDiffAt.fderiv_rightMaurerCartan_apply_sub_swap {n : ℕ∞ω}
    (hO : ContDiffAt 𝕜 n O x) (hn : minSmoothness 𝕜 2 ≤ n)
    (hu : ∀ᶠ y in 𝓝 x, IsUnit (O y)) (v w : E) :
    fderiv 𝕜 (fun y ↦ rightMaurerCartan 𝕜 O y w) x v -
      fderiv 𝕜 (fun y ↦ rightMaurerCartan 𝕜 O y v) x w =
      ⁅rightMaurerCartan 𝕜 O x v, rightMaurerCartan 𝕜 O x w⁆ := by
  have hn2 : (2 : ℕ∞ω) ≤ n := le_minSmoothness.trans hn
  exact (hO.isSymmSndFDerivAt hn).fderiv_rightMaurerCartan_apply_sub_swap
    (hO.differentiableAt (zero_lt_two.trans_le hn2).ne')
    (hO.hasFDerivAt_fderiv hn2).differentiableAt hu v w

/-- For the right Maurer–Cartan form `Ω` of a locally unit-valued frame with differentiable
derivative and symmetric second derivative, `∂ᵥΩ(w) − ∂𝓌Ω(v) = [Ω(v), Ω(w)]`.
The derivative of the form-valued map is evaluated on `v, w` and `w, v`, respectively. -/
theorem _root_.IsSymmSndFDerivAt.fderiv_rightMaurerCartan_sub_swap
    (hs : IsSymmSndFDerivAt 𝕜 O x) (hO : DifferentiableAt 𝕜 O x)
    (hdO : DifferentiableAt 𝕜 (fderiv 𝕜 O) x)
    (hu : ∀ᶠ y in 𝓝 x, IsUnit (O y)) (v w : E) :
    fderiv 𝕜 (rightMaurerCartan 𝕜 O) x v w - fderiv 𝕜 (rightMaurerCartan 𝕜 O) x w v =
      ⁅rightMaurerCartan 𝕜 O x v, rightMaurerCartan 𝕜 O x w⁆ := by
  have hω := hO.rightMaurerCartan hdO hu
  rw [← fderiv_clm_apply_const_apply hω w v, ← fderiv_clm_apply_const_apply hω v w]
  exact hs.fderiv_rightMaurerCartan_apply_sub_swap hO hdO hu v w

/-- For a locally unit-valued frame of class at least `minSmoothness 𝕜 2` at the point,
the right Maurer–Cartan form satisfies
`∂ᵥΩ(w) − ∂𝓌Ω(v) = [Ω(v), Ω(w)]`.
The derivative of the form-valued map is evaluated on `v, w` and `w, v`, respectively. -/
theorem _root_.ContDiffAt.fderiv_rightMaurerCartan_sub_swap {n : ℕ∞ω}
    (hO : ContDiffAt 𝕜 n O x) (hn : minSmoothness 𝕜 2 ≤ n)
    (hu : ∀ᶠ y in 𝓝 x, IsUnit (O y)) (v w : E) :
    fderiv 𝕜 (rightMaurerCartan 𝕜 O) x v w - fderiv 𝕜 (rightMaurerCartan 𝕜 O) x w v =
      ⁅rightMaurerCartan 𝕜 O x v, rightMaurerCartan 𝕜 O x w⁆ := by
  have hn2 : (2 : ℕ∞ω) ≤ n := le_minSmoothness.trans hn
  exact (hO.isSymmSndFDerivAt hn).fderiv_rightMaurerCartan_sub_swap
    (hO.differentiableAt (zero_lt_two.trans_le hn2).ne')
    (hO.hasFDerivAt_fderiv hn2).differentiableAt hu v w

end Inverse

/-- Over an `IsRCLikeNormedField 𝕜`, the relative product of differentiable unit-valued maps
with equal right Maurer–Cartan
forms is constant on a preconnected open set. -/
theorem _root_.IsOpen.ringInverse_mul_eq_of_rightMaurerCartan_eq [IsRCLikeNormedField 𝕜]
    {U : Set E} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hO : DifferentiableOn 𝕜 O U) (hO' : DifferentiableOn 𝕜 O' U)
    (hO_unit : ∀ y ∈ U, IsUnit (O y)) (hO'_unit : ∀ y ∈ U, IsUnit (O' y))
    (h : ∀ y ∈ U, rightMaurerCartan 𝕜 O y = rightMaurerCartan 𝕜 O' y)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) : (O' x)⁻¹ʳ * O x = (O' y)⁻¹ʳ * O y := by
  have h₂ (z : E) (hz : z ∈ U) (v : E) :
      fderiv 𝕜 O' z v = rightMaurerCartan 𝕜 O z v * O' z :=
    (h z hz).symm ▸ IsUnit.fderiv_apply_eq_rightMaurerCartan_apply_mul (hO'_unit z hz) v
  simpa only [mul_one] using hU.ringInverse_mul_mul_eq_of_frame_and_lax_eqs
    (A := fun _ ↦ (1 : 𝔸)) hUc (differentiableOn_const _) hO hO' hO'_unit
    (fun z hz ↦ IsUnit.fderiv_apply_eq_rightMaurerCartan_apply_mul (hO_unit z hz))
    h₂ (fun z _ v ↦ by simp) hx hy

/-- **Uniqueness from the right Maurer–Cartan form** over an `IsRCLikeNormedField 𝕜`.
Two differentiable unit-valued maps on a
connected open set with the same right Maurer–Cartan form and the same value at a point agree on
that set. -/
theorem _root_.IsOpen.eqOn_of_rightMaurerCartan_eq [IsRCLikeNormedField 𝕜]
    {U : Set E} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hO : DifferentiableOn 𝕜 O U) (hO' : DifferentiableOn 𝕜 O' U)
    (hO_unit : ∀ y ∈ U, IsUnit (O y)) (hO'_unit : ∀ y ∈ U, IsUnit (O' y))
    (h : ∀ y ∈ U, rightMaurerCartan 𝕜 O y = rightMaurerCartan 𝕜 O' y)
    {x₀ : E} (hx₀ : x₀ ∈ U) (hinit : O x₀ = O' x₀) :
    Set.EqOn O O' U := by
  intro y hy
  have hy' := hU.ringInverse_mul_eq_of_rightMaurerCartan_eq hUc hO hO' hO_unit hO'_unit h hy hx₀
  rw [hinit, Ring.inverse_mul_cancel _ (hO'_unit x₀ hx₀)] at hy'
  calc O y = O' y * ((O' y)⁻¹ʳ * O y) := by
        rw [Ring.mul_inverse_cancel_left _ _ (hO'_unit y hy)]
    _ = O' y := by rw [hy', mul_one]

end TauCeti
