/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Holder.Normed
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Complex.Pompeiu.Holder.Operator
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# The normalized disc of a Hölder source

Let `F` be a complex normed space and `T h(w) = π⁻¹ ∫ (w - z)⁻¹ h(z) dz` the Cauchy transform
(`TauCeti.cauchyTransform`), which satisfies `\bar∂ T h = h`. For a first jet `ξ ∈ F` and a source
`h : ℂ → F`, the **normalized disc**

`u_{ξ, h}(w) = w ξ + T h(w) - T h(0) - w ∂ₛ(T h)(0)`    (`TauCeti.NormalizedDisc.discMap`)

has centre `u(0) = 0`, and its subtracted terms are holomorphic, so `\bar∂ u = \bar∂ T h = h`
(`TauCeti.NormalizedDisc.conjWirtingerDeriv_discMap`); when `h(0) = 0` its first jet is
`∂ₛu(0) = ξ`. Pseudoholomorphic discs with a prescribed centre and first jet are sought in this
form, the equation `\bar∂ u = K(u) ℓ(Du)` becoming a fixed-point equation for the source
(`TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Existence`). This file collects the linear theory
of the normalized disc that the fixed-point argument uses.

The sources are the `1/2`-Hölder functions supported in the closed unit disc
(`TauCeti.NormalizedDisc.Source`), a Banach space. For `F` finite dimensional, the Cauchy
transform gains a derivative in Hölder norm: its derivative on the unit disc is a bounded operator
`TauCeti.NormalizedDisc.derivOp` from sources to `1/2`-Hölder fields of real-linear maps. Hence,
on the unit disc,

* the derivative of `u_{ξ, f}` is bounded by `‖ξ‖ + 2 ‖D‖ ‖f‖`, where `D` is that operator
  (`TauCeti.NormalizedDisc.norm_fderiv_discMap_le`), and so `u_{ξ, f}` is Lipschitz with this
  constant (`TauCeti.NormalizedDisc.norm_discMap_sub_le`) and bounded by it
  (`TauCeti.NormalizedDisc.norm_discMap_le_add`);
* the discs of two sources, and their derivatives, differ by at most `2 ‖D‖ ‖f - g‖`
  (`TauCeti.NormalizedDisc.norm_discMap_sub_discMap_le`,
  `TauCeti.NormalizedDisc.norm_fderiv_discMap_sub_le`).

The disc is jointly real linear in the first jet and the source
(`TauCeti.NormalizedDisc.discMap_add`, `TauCeti.NormalizedDisc.discMap_smul`), and on the unit
disc it is a bounded operator `(ξ, f) ↦ u_{ξ, f}` with values in the `1/2`-Hölder functions
(`TauCeti.NormalizedDisc.discValueL`). Together with `derivOp`, this makes the disc and its
derivative smooth functions of `(ξ, f)` in the Hölder norms, which is what turns smooth dependence
of the source on parameters into smooth dependence of the disc.

## References

* A. Nijenhuis and W. B. Woolf, *Some integration problems in almost-complex and complex
  manifolds*, Ann. of Math. (2) 77 (1963), 424–489.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
-/

public noncomputable section

open Complex Metric Set Function
open scoped NNReal BoundedContinuousFunction

namespace TauCeti.NormalizedDisc

/-! ### Hölder bounds on the unit disc -/

/-- The centre of the unit disc. -/
def centre : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩

theorem coe_centre : (centre : ℂ) = 0 := (rfl)

/-- A pointwise bound `M` and a Lipschitz bound `L` on the unit disc give a `1/2`-Hölder bound
with constant `L + 2 M`. -/
theorem holderWith_of_norm_le {E : Type*} [NormedAddCommGroup E]
    {φ : closedBall (0 : ℂ) 1 → E} {L M : ℝ} (hM : ∀ z, ‖φ z‖ ≤ M)
    (hL : ∀ z w, ‖φ z - φ w‖ ≤ L * ‖(z : ℂ) - w‖) :
    HolderWith (L.toNNReal + 2 * M.toNNReal) (2⁻¹ : ℝ≥0) φ := by
  have hLip : LipschitzWith L.toNNReal φ := LipschitzWith.of_dist_le_mul fun z w ↦ by
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact (hL z w).trans (by gcongr; exact Real.le_coe_toNNReal L)
  exact holderOnWith_univ.mp (hLip.lipschitzOnWith.holderOnWith_of_norm_le
    (fun z _ ↦ (hM z).trans (Real.le_coe_toNNReal M)) two_inv_lt_one.le)

/-- A `1/2`-Hölder field on the unit disc with pointwise bound `M` and Lipschitz bound `L` has
norm at most `3 M + L`. -/
theorem norm_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) E) {L M : ℝ} (hL0 : 0 ≤ L)
    (hM0 : 0 ≤ M) (hM : ∀ z, ‖φ z‖ ≤ M) (hL : ∀ z w, ‖φ z - φ w‖ ≤ L * ‖(z : ℂ) - w‖) :
    ‖φ‖ ≤ 3 * M + L := by
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith hM0 hM
    (holderWith_of_norm_le hM hL)).trans ?_
  push_cast [Real.coe_toNNReal _ hL0, Real.coe_toNNReal _ hM0]
  linarith

/-! ### The normalized disc of a source -/

section DiscMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The disc `w ↦ w ξ + T h(w) - T h(0) - w ∂ₛ(T h)(0)` with source `h`. Its centre is `0`, and
the subtracted terms are holomorphic, so its conjugate Wirtinger derivative is that of `T h`. -/
def discMap (ξ : F) (h : ℂ → F) (w : ℂ) : F :=
  w • ξ + cauchyTransform h w - cauchyTransform h 0 - w • fderiv ℝ (cauchyTransform h) 0 1

theorem discMap_apply (ξ : F) (h : ℂ → F) (w : ℂ) :
    discMap ξ h w =
      w • ξ + cauchyTransform h w - cauchyTransform h 0 - w • fderiv ℝ (cauchyTransform h) 0 1 :=
  (rfl)

theorem discMap_zero (ξ : F) (h : ℂ → F) : discMap ξ h 0 = 0 := by
  simp [discMap]

/-- Changing the first jet of the disc of a source from `ξ'` to `ξ` adds `w (ξ - ξ')`. -/
theorem discMap_sub_discMap (ξ ξ' : F) (h : ℂ → F) (w : ℂ) :
    discMap ξ h w - discMap ξ' h w = w • (ξ - ξ') := by
  simp only [discMap, smul_sub]
  abel

theorem hasFDerivAt_discMap (ξ : F) {h : ℂ → F} {z : ℂ}
    (hT : DifferentiableAt ℝ (cauchyTransform h) z) :
    HasFDerivAt (discMap ξ h)
      ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ + fderiv ℝ (cauchyTransform h) z -
        (ContinuousLinearMap.id ℝ ℂ).smulRight (fderiv ℝ (cauchyTransform h) 0 1)) z :=
  ((((hasFDerivAt_id z).smul_const ξ).add hT.hasFDerivAt).sub_const _).sub
    ((hasFDerivAt_id z).smul_const _)

/-- The terms of the disc other than `T h` are complex linear in `w`, so the disc has the
conjugate Wirtinger derivative of `T h`. -/
theorem conjWirtingerDeriv_discMap (ξ : F) {h : ℂ → F} {z : ℂ}
    (hT : DifferentiableAt ℝ (cauchyTransform h) z) :
    conjWirtingerDeriv (discMap ξ h) z 1 = conjWirtingerDeriv (cauchyTransform h) z 1 := by
  rw [conjWirtingerDeriv_apply, conjWirtingerDeriv_apply, (hasFDerivAt_discMap ξ hT).fderiv]
  congr 1
  simp only [add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul, smul_eq_mul, mul_one, smul_add, smul_sub, smul_smul,
    I_mul_I, neg_one_smul]
  abel

theorem norm_id_smulRight_le (a : F) :
    ‖(ContinuousLinearMap.id ℝ ℂ).smulRight a‖ ≤ ‖a‖ :=
  (ContinuousLinearMap.norm_smulRight_le _ a).trans
    (mul_le_of_le_one_left (norm_nonneg a) ContinuousLinearMap.norm_id_le)

variable (F) in
/-- The sources: `1/2`-Hölder functions supported in the unit disc. -/
abbrev Source := supportedHolderSubmodule (Y := F) (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1)

end DiscMap

/-! ### Derivative and Lipschitz bounds -/

section DiscBounds

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable (F) in
/-- The derivative of the Cauchy transform on the unit disc, as a bounded operator from sources
to `1/2`-Hölder fields of real-linear maps. -/
def derivOp : Source F →L[ℝ] HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) (ℂ →L[ℝ] F) :=
  cauchyDerivativeCLM (inv_pos.2 two_pos) two_inv_lt_one zero_le_one zero_le_one

theorem derivOp_apply (f : Source F) (z : closedBall (0 : ℂ) 1) :
    derivOp F f z = fderiv ℝ (cauchyTransform ⇑f.val) z := by
  rw [funext (cauchyTransform_apply _)]
  exact cauchyDerivativeCLM_apply (inv_pos.2 two_pos) two_inv_lt_one zero_le_one zero_le_one f z

theorem differentiableAt_cauchyTransform (f : Source F) (z : ℂ) :
    DifferentiableAt ℝ (cauchyTransform ⇑f.val) z :=
  (contDiff_cauchyTransform_of_mem_supportedHolderSubmodule (inv_pos.2 two_pos) two_inv_lt_one
      zero_le_one f.property).differentiable
    one_ne_zero z

theorem fderiv_discMap (ξ : F) (f : Source F) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    fderiv ℝ (discMap ξ ⇑f.val) z =
      (ContinuousLinearMap.id ℝ ℂ).smulRight ξ + derivOp F f ⟨z, hz⟩ -
        (ContinuousLinearMap.id ℝ ℂ).smulRight (derivOp F f centre 1) := by
  rw [(hasFDerivAt_discMap ξ (differentiableAt_cauchyTransform f z)).fderiv,
    derivOp_apply, derivOp_apply, coe_centre]

theorem differentiableAt_discMap (ξ : F) (f : Source F) (z : ℂ) :
    DifferentiableAt ℝ (discMap ξ ⇑f.val) z :=
  (hasFDerivAt_discMap ξ (differentiableAt_cauchyTransform f z)).differentiableAt

/-- The disc of a source is `C¹`, since the Cauchy transform of a Hölder source is. -/
theorem contDiff_discMap (ξ : F) (f : Source F) : ContDiff ℝ 1 (discMap ξ ⇑f.val) := by
  have hTC := contDiff_cauchyTransform_of_mem_supportedHolderSubmodule (inv_pos.2 two_pos)
    two_inv_lt_one zero_le_one f.property
  exact (((contDiff_id.smul contDiff_const).add hTC).sub contDiff_const).sub
    (contDiff_id.smul contDiff_const)

theorem norm_derivOp_apply_le (f : Source F) (z : closedBall (0 : ℂ) 1) :
    ‖derivOp F f z‖ ≤ ‖derivOp F‖ * ‖f‖ :=
  ((derivOp F f).norm_apply_le _).trans ((derivOp F).le_opNorm f)

theorem norm_derivOp_apply_one_le (f : Source F) (z : closedBall (0 : ℂ) 1) :
    ‖derivOp F f z 1‖ ≤ ‖derivOp F‖ * ‖f‖ :=
  ((derivOp F f z).le_opNorm 1).trans (by rw [norm_one, mul_one]; exact norm_derivOp_apply_le f z)

theorem norm_derivOp_sub_smulRight_le (f : Source F) (z : closedBall (0 : ℂ) 1) :
    ‖derivOp F f z - (ContinuousLinearMap.id ℝ ℂ).smulRight (derivOp F f centre 1)‖ ≤
      2 * ‖derivOp F‖ * ‖f‖ :=
  (norm_sub_le _ _).trans <| by
    linarith [norm_derivOp_apply_le f z, norm_id_smulRight_le (derivOp F f centre 1),
      norm_derivOp_apply_one_le f centre]

/-- On the unit disc the derivative of the disc is bounded by `‖ξ‖ + 2 ‖D‖ ‖f‖`. -/
theorem norm_fderiv_discMap_le (ξ : F) (f : Source F) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖fderiv ℝ (discMap ξ ⇑f.val) z‖ ≤ ‖ξ‖ + 2 * ‖derivOp F‖ * ‖f‖ := by
  rw [fderiv_discMap ξ f hz, add_sub_assoc]
  exact (norm_add_le _ _).trans <| add_le_add (norm_id_smulRight_le ξ)
    (norm_derivOp_sub_smulRight_le f ⟨z, hz⟩)

/-- On the unit disc the derivatives of the discs of two sources differ by at most
`2 ‖D‖ ‖f - g‖`. -/
theorem norm_fderiv_discMap_sub_le (ξ : F) (f g : Source F) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖fderiv ℝ (discMap ξ ⇑f.val) z - fderiv ℝ (discMap ξ ⇑g.val) z‖ ≤
      2 * ‖derivOp F‖ * ‖f - g‖ := by
  have heq : fderiv ℝ (discMap ξ ⇑f.val) z - fderiv ℝ (discMap ξ ⇑g.val) z =
      derivOp F (f - g) ⟨z, hz⟩ -
        (ContinuousLinearMap.id ℝ ℂ).smulRight (derivOp F (f - g) centre 1) := by
    rw [fderiv_discMap ξ f hz, fderiv_discMap ξ g hz]
    ext w
    simp only [map_sub, HolderSpace.sub_apply, add_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_sub]
    abel
  rw [heq]
  exact norm_derivOp_sub_smulRight_le (f - g) ⟨z, hz⟩

/-- The disc is `(‖ξ‖ + 2 ‖D‖ ‖f‖)`-Lipschitz on the unit disc. -/
theorem norm_discMap_sub_le (ξ : F) (f : Source F) {z w : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hw : w ∈ closedBall (0 : ℂ) 1) :
    ‖discMap ξ ⇑f.val z - discMap ξ ⇑f.val w‖ ≤ (‖ξ‖ + 2 * ‖derivOp F‖ * ‖f‖) * ‖z - w‖ :=
  (convex_closedBall 0 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ differentiableAt_discMap ξ f x)
    (fun _ hx ↦ norm_fderiv_discMap_le ξ f hx) hw hz

/-- On the unit disc the difference of the discs of two sources is `2 ‖D‖ ‖f - g‖`-Lipschitz. -/
theorem norm_discMap_sub_discMap_sub_le (ξ : F) (f g : Source F) {z w : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hw : w ∈ closedBall (0 : ℂ) 1) :
    ‖(discMap ξ ⇑f.val z - discMap ξ ⇑g.val z) - (discMap ξ ⇑f.val w - discMap ξ ⇑g.val w)‖ ≤
      2 * ‖derivOp F‖ * ‖f - g‖ * ‖z - w‖ := by
  have hd : ∀ x ∈ closedBall (0 : ℂ) 1,
      DifferentiableAt ℝ (fun y ↦ discMap ξ ⇑f.val y - discMap ξ ⇑g.val y) x := fun x _ ↦
    (differentiableAt_discMap ξ f x).sub (differentiableAt_discMap ξ g x)
  refine (convex_closedBall 0 1).norm_image_sub_le_of_norm_fderiv_le hd (fun x hx ↦ ?_) hw hz
  rw [fderiv_fun_sub (differentiableAt_discMap ξ f x) (differentiableAt_discMap ξ g x)]
  exact norm_fderiv_discMap_sub_le ξ f g hx

/-- On the unit disc the discs of two sources differ by at most `2 ‖D‖ ‖f - g‖`. -/
theorem norm_discMap_sub_discMap_le (ξ : F) (f g : Source F) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖discMap ξ ⇑f.val z - discMap ξ ⇑g.val z‖ ≤ 2 * ‖derivOp F‖ * ‖f - g‖ := by
  have h := norm_discMap_sub_discMap_sub_le ξ f g hz centre.property
  rw [coe_centre, discMap_zero, discMap_zero, sub_zero, sub_zero, sub_zero] at h
  rw [mem_closedBall, dist_zero_right] at hz
  exact h.trans (mul_le_of_le_one_right (by positivity) hz)

/-- A small source gives a disc of norm at most `2` on the unit disc. -/
theorem norm_discMap_le {ξ : F} (hξ : ‖ξ‖ ≤ 1) {f : Source F}
    (hf : 2 * ‖derivOp F‖ * ‖f‖ ≤ 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖discMap ξ ⇑f.val z‖ ≤ 2 := by
  have h := norm_discMap_sub_le ξ f hz centre.property
  rw [coe_centre, discMap_zero, sub_zero, sub_zero] at h
  rw [mem_closedBall, dist_zero_right] at hz
  exact h.trans (by nlinarith [norm_nonneg z])


/-! ### Linearity and the value operator -/

omit [FiniteDimensional ℂ F] in
private theorem hasCompactSupport_source (f : Source F) : HasCompactSupport ⇑f.val :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz ↦
    mem_supportedHolderSubmodule_iff.mp f.property z hz

/-- The disc of a source is additive in the first jet and the source. -/
theorem discMap_add (ξ ξ' : F) (f g : Source F) (w : ℂ) :
    discMap (ξ + ξ') ⇑(f + g).val w = discMap ξ ⇑f.val w + discMap ξ' ⇑g.val w := by
  have hT : cauchyTransform ⇑(f + g).val = cauchyTransform ⇑f.val + cauchyTransform ⇑g.val :=
    cauchyTransform_add f.val.continuous (hasCompactSupport_source f) g.val.continuous
      (hasCompactSupport_source g)
  have hD : fderiv ℝ (cauchyTransform ⇑(f + g).val) 0 =
      fderiv ℝ (cauchyTransform ⇑f.val) 0 + fderiv ℝ (cauchyTransform ⇑g.val) 0 := by
    rw [hT]
    exact fderiv_add (differentiableAt_cauchyTransform f 0) (differentiableAt_cauchyTransform g 0)
  simp only [discMap]
  rw [hD, hT]
  simp only [Pi.add_apply, add_apply, smul_add]
  abel

/-- The disc of a source is homogeneous in the first jet and the source. -/
theorem discMap_smul (c : ℝ) (ξ : F) (f : Source F) (w : ℂ) :
    discMap (c • ξ) ⇑(c • f).val w = c • discMap ξ ⇑f.val w := by
  have hT : cauchyTransform ⇑(c • f).val = c • cauchyTransform ⇑f.val :=
    cauchyTransform_smul c ⇑f.val
  have hD :
      fderiv ℝ (cauchyTransform ⇑(c • f).val) 0 = c • fderiv ℝ (cauchyTransform ⇑f.val) 0 := by
    rw [hT]
    exact fderiv_const_smul (differentiableAt_cauchyTransform f 0) c
  simp only [discMap]
  rw [hD, hT]
  simp only [Pi.smul_apply, smul_apply, smul_sub, smul_add, smul_comm c w]

/-- On the unit disc the disc of a source is bounded by `‖ξ‖ + 2 ‖D‖ ‖f‖`. -/
theorem norm_discMap_le_add (ξ : F) (f : Source F) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : ‖discMap ξ ⇑f.val z‖ ≤ ‖ξ‖ + 2 * ‖derivOp F‖ * ‖f‖ := by
  have h := norm_discMap_sub_le ξ f hz centre.property
  rw [coe_centre, discMap_zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.1 hz))

/-- The disc `u_{ξ, f}` of a source on the unit disc, as a `1/2`-Hölder function. -/
private def discValue (ξ : F) (f : Source F) : HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) F :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z : closedBall (0 : ℂ) 1 ↦ discMap ξ ⇑f.val z)
      ((continuous_iff_continuousAt.2 fun z ↦
        (differentiableAt_discMap ξ f z).continuousAt).comp continuous_subtypeVal)
      _ fun z ↦ norm_discMap_le_add ξ f z.property)
    (by
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      exact ⟨_, holderWith_of_norm_le (fun z ↦ norm_discMap_le_add ξ f z.property)
        fun z w ↦ norm_discMap_sub_le ξ f z.property w.property⟩)

private theorem discValue_apply (ξ : F) (f : Source F) (z : closedBall (0 : ℂ) 1) :
    discValue ξ f z = discMap ξ ⇑f.val z := by
  rw [discValue, HolderSpace.ofBoundedContinuousFunction_apply,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]

variable (F) in
/-- The disc `u_{ξ, f}` of a source on the unit disc, as a bounded operator in the first jet and
the source with values in the `1/2`-Hölder functions. -/
def discValueL : F × Source F →L[ℝ] HolderSpace (2⁻¹ : ℝ≥0) (closedBall (0 : ℂ) 1) F :=
  LinearMap.mkContinuous
    { toFun q := discValue q.1 q.2
      map_add' q q' := HolderSpace.ext fun z ↦ by
        rw [HolderSpace.add_apply, discValue_apply, discValue_apply, discValue_apply]
        exact discMap_add q.1 q'.1 q.2 q'.2 z
      map_smul' c q := HolderSpace.ext fun z ↦ by
        rw [HolderSpace.smul_apply, discValue_apply, discValue_apply]
        exact discMap_smul c q.1 q.2 z }
    (4 * (1 + 2 * ‖derivOp F‖)) fun q ↦ by
      have hD : 0 ≤ ‖derivOp F‖ := (derivOp F).opNorm_nonneg
      set M := ‖q.1‖ + 2 * ‖derivOp F‖ * ‖q.2‖
      have hM0 : 0 ≤ M := by positivity
      refine (norm_le_of_lipschitz (discValue q.1 q.2) (L := M) (M := M) hM0 hM0
        (fun z ↦ (discValue_apply q.1 q.2 z).symm ▸ norm_discMap_le_add q.1 q.2 z.property)
        fun z w ↦ ?_).trans ?_
      · rw [discValue_apply, discValue_apply]
        exact norm_discMap_sub_le q.1 q.2 z.property w.property
      · nlinarith [norm_fst_le q, norm_snd_le q, norm_nonneg q.1, norm_nonneg q.2]

theorem discValueL_apply (q : F × Source F) (z : closedBall (0 : ℂ) 1) :
    discValueL F q z = discMap q.1 ⇑q.2.val z := by
  rw [discValueL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, discValue_apply]

end DiscBounds

end TauCeti.NormalizedDisc
