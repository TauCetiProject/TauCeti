/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.ContinuousMap.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Topology.Instances.AddCircle.Lift
import TauCeti.Topology.Order.IntermediateValue

/-!
# Derivatives of lifts of circle maps

A map of the circle `AddCircle T` of degree one is described by a lift `F : ℝ → ℝ` with
`F (x + T) = F x + T` (see `TauCeti.Topology.Instances.AddCircle.Lift`). The derivative of a
differentiable lift is `T`-periodic, so for `T ≠ 0` a lift with continuous positive derivative has
derivative bounded between two positive constants. Its inverse is again a lift, with derivative
the reciprocal of `F'`. A bound on the derivative of a lift is a Lipschitz constant of the circle
map for the quotient metric.

## Main declarations

* `AddCircle.periodic_of_hasDerivAt_of_lift`: the derivative of a lift, or more generally of any
  `F` with `F (x + T) = F x + c`, is `T`-periodic.
* `AddCircle.iteratedFDeriv_lift_add_zsmul`: the iterated derivatives of positive order of a
  continuous lift of a map `AddCircle p → AddCircle q` are `p`-periodic.
* `AddCircle.derivOfLift`: the derivative `F'` of a lift, as a continuous complex function on the
  circle; it is smooth when `F'` is (`AddCircle.contDiff_derivOfLift`).
* `AddCircle.hasDerivAt_add_mul_sub`, `AddCircle.one_sub_add_mul_pos`: for a weight
  `c ∈ [0, 1]`, the interpolation `x ↦ x + c * (F x - x)` between the identity and a lift `F`
  with `F' > 0` (again a lift, `AddCircle.add_mul_sub_add_period`) has positive derivative.
* `AddCircle.exists_pos_le_deriv_le_of_lift`: a lift with continuous positive derivative has
  derivative in some interval `[c, M]` with `0 < c`.
* `AddCircle.exists_lift_inverse`: a lift with nonzero increment and nowhere vanishing derivative
  has an inverse lift `G` with derivative `G' y = (F' (G y))⁻¹`.
* `AddCircle.exists_inverse_of_lift`: the inverse map of a circle map whose lift has derivative
  in `[c, M]`, `0 < c`, with a lift whose derivative lies in `[M⁻¹, c⁻¹]`.
* `AddCircle.lipschitzWith_of_lift`: a lift with derivative bounded by `C` in norm gives a
  `C`-Lipschitz map of the circle; in particular a lift with derivative in `[0, M]` gives an
  `M`-Lipschitz map (`AddCircle.lipschitzWith_toNNReal_of_lift`).
-/

public section

open scoped ContDiff

namespace AddCircle

variable {T : ℝ} {F F' : ℝ → ℝ}

/-- The derivative `F'` of a function `F` with `F (x + T) = F x + c`, such as a lift (`c = T`), is
`T`-periodic. For the derivative `deriv F`, without a differentiability hypothesis, see
`TauCeti.periodic_deriv_of_apply_add_eq_add`. -/
theorem periodic_of_hasDerivAt_of_lift {c : ℝ} (hF : ∀ x, HasDerivAt F (F' x) x)
    (hper : ∀ x, F (x + T) = F x + c) : Function.Periodic F' T :=
  funext (fun x ↦ (hF x).deriv) ▸ TauCeti.periodic_deriv_of_apply_add_eq_add hper

/-- The iterated derivatives of positive order of a continuous lift `F` of a circle map
`f : AddCircle p → AddCircle q` are `p`-periodic: `F (· + j • p)` differs from `F` by a
constant. -/
theorem iteratedFDeriv_lift_add_zsmul {p q : ℝ} {f : AddCircle p → AddCircle q}
    (hF : Continuous F) (hfF : ∀ x : ℝ, f x = F x) {m : ℕ} (hm : m ≠ 0) (j : ℤ) (v : ℝ) :
    iteratedFDeriv ℝ m F (v + j • p) = iteratedFDeriv ℝ m F v := by
  obtain ⟨k, hk⟩ := exists_int_forall_eq_add_mul_of_lift (T := q) (F₁ := fun v ↦ F (v + j • p))
    (by fun_prop) hF fun v ↦ by rw [← hfF, ← hfF, coe_add, coe_zsmul, coe_period, smul_zero,
      add_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hshift : (fun v ↦ F (v + j • p)) = fun v ↦ F v + k * q := funext hk
  rw [← iteratedFDeriv_comp_add_right, hshift, TauCeti.iteratedFDeriv_succ_add_const]

/-- The derivative `F'` of a lift `F`, `F (x + T) = F x + T`, regarded as a continuous complex
function on the circle; it is well defined since `F'` is `T`-periodic
(`AddCircle.periodic_of_hasDerivAt_of_lift`). -/
noncomputable def derivOfLift (hF : ∀ x, HasDerivAt F (F' x) x)
    (hper : ∀ x, F (x + T) = F x + T) (hF'c : Continuous F') : C(AddCircle T, ℂ) where
  toFun z := ((periodic_of_hasDerivAt_of_lift hF hper).lift z : ℂ)
  continuous_toFun :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 (Complex.continuous_ofReal.comp hF'c)

@[simp]
theorem derivOfLift_coe (hF : ∀ x, HasDerivAt F (F' x) x) (hper : ∀ x, F (x + T) = F x + T)
    (hF'c : Continuous F') (x : ℝ) : derivOfLift hF hper hF'c x = F' x :=
  (rfl)

/-- A function on the circle which agrees with the derivative `F'` of a lift on every point of
`ℝ` is `AddCircle.derivOfLift`. -/
theorem eq_derivOfLift_of_coe (hF : ∀ x, HasDerivAt F (F' x) x)
    (hper : ∀ x, F (x + T) = F x + T) (hF'c : Continuous F') {f' : AddCircle T → ℂ}
    (hf' : ∀ x : ℝ, f' x = F' x) : f' = derivOfLift hF hper hF'c := funext fun y ↦ by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [hf', derivOfLift_coe]

/-- The derivative of a lift with `0 < c ≤ F'` does not vanish on the circle. -/
theorem derivOfLift_ne_zero (hF : ∀ x, HasDerivAt F (F' x) x) (hper : ∀ x, F (x + T) = F x + T)
    {c : ℝ} (hc : 0 < c) (hcF : ∀ x, c ≤ F' x) (hF'c : Continuous F') (y : AddCircle T) :
    derivOfLift hF hper hF'c y ≠ 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [derivOfLift_coe, Complex.ofReal_ne_zero]
  exact (hc.trans_le (hcF x)).ne'

/-- The derivative of a lift with smooth derivative is a smooth function on the circle. -/
theorem contDiff_derivOfLift (hF : ∀ x, HasDerivAt F (F' x) x)
    (hper : ∀ x, F (x + T) = F x + T) (hF' : ContDiff ℝ ∞ F') (hF'c : Continuous F') :
    ContDiff ℝ ∞ fun x : ℝ ↦ derivOfLift hF hper hF'c x := by
  simp only [derivOfLift_coe]
  exact Complex.ofRealCLM.contDiff.comp hF'

/-- The interpolation `x ↦ x + c * (F x - x)` between the identity and `F` has derivative
`1 - c + c * F'` wherever `F` has derivative `F'`. -/
theorem hasDerivAt_add_mul_sub {f' x : ℝ} (hF : HasDerivAt F f' x) (c : ℝ) :
    HasDerivAt (fun y ↦ y + c * (F y - y)) (1 - c + c * f') x :=
  ((hasDerivAt_id' x).add ((hF.sub (hasDerivAt_id' x)).const_mul c)).congr_deriv (by ring)

/-- For a weight `c ∈ [0, 1]` and a positive derivative `f'` of a lift, the derivative
`1 - c + c * f'` of the interpolating lift (`AddCircle.hasDerivAt_add_mul_sub`) is positive. -/
theorem one_sub_add_mul_pos {c f' : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hf' : 0 < f') :
    0 < 1 - c + c * f' := by
  rcases hc₁.lt_or_eq with hc₁ | rfl
  · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hc₀ hf'.le)
  · simpa using hf'

/-- For a nonzero period, a lift with continuous positive derivative has derivative bounded
above and below by positive constants. -/
theorem exists_pos_le_deriv_le_of_lift (hT : T ≠ 0) (hF : ∀ x, HasDerivAt F (F' x) x)
    (hper : ∀ x, F (x + T) = F x + T) (hF' : Continuous F') (hpos : ∀ x, 0 < F' x) :
    ∃ c M : ℝ, 0 < c ∧ (∀ x, c ≤ F' x) ∧ ∀ x, F' x ≤ M := by
  have hK := (periodic_of_hasDerivAt_of_lift hF hper).compact_of_continuous hT hF'
  obtain ⟨_, ⟨x₀, rfl⟩, hmin⟩ := hK.exists_isLeast (Set.range_nonempty F')
  obtain ⟨M, hM⟩ := hK.isBounded.bddAbove
  exact ⟨F' x₀, M, hpos x₀, fun x ↦ hmin ⟨x, rfl⟩, fun x ↦ hM ⟨x, rfl⟩⟩

/-- Rolle's theorem gives injectivity in either orientation. The inverse of a surjective
lift then exchanges the source and target shifts. -/
private theorem exists_lift_inverse_of_surjective {p q : ℝ} (hF : ∀ x, HasDerivAt F (F' x) x)
    (hper : ∀ x, F (x + p) = F x + q) (hne : ∀ x, F' x ≠ 0) (hs : Function.Surjective F) :
    ∃ G : ℝ → ℝ, Function.LeftInverse G F ∧ Function.RightInverse G F ∧
      (∀ y, G (y + q) = G y + p) ∧ ∀ y, HasDerivAt G (F' (G y))⁻¹ y := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt
  have hsep {x y : ℝ} (hlt : x < y) (hxy : F x = F y) : False := by
    obtain ⟨z, -, hz⟩ := exists_hasDerivAt_eq_zero hlt hFc.continuousOn hxy (fun z _ ↦ hF z)
    exact hne z hz
  have hinj : Function.Injective F := fun _ _ hxy ↦
    le_antisymm (le_of_not_gt fun h ↦ hsep h hxy.symm) (le_of_not_gt fun h ↦ hsep h hxy)
  let e := Equiv.ofBijective F ⟨hinj, hs⟩
  have hFG : Function.RightInverse e.symm F := e.rightInverse_symm
  refine ⟨e.symm, e.leftInverse_symm, hFG, fun y ↦ hinj ?_, fun y ↦ ?_⟩
  · rw [hFG _, hper, hFG _]
  · exact HasDerivAt.of_local_left_inverse
      (Continuous.continuous_symm_of_orderTopology (e := e) hFc).continuousAt
      (hF _) (hne _) (Filter.Eventually.of_forall hFG)

/-- **The inverse of a lift.** If `F (x + p) = F x + q` with `q ≠ 0` and `F'` never vanishes,
then `F` is a bijection of `ℝ`. Its inverse `G` satisfies `G (y + q) = G y + p` and has derivative
`G' y = (F' (G y))⁻¹`. -/
theorem exists_lift_inverse {p q : ℝ} (hq : q ≠ 0) (hF : ∀ x, HasDerivAt F (F' x) x)
    (hper : ∀ x, F (x + p) = F x + q) (hne : ∀ x, F' x ≠ 0) :
    ∃ G : ℝ → ℝ, Function.LeftInverse G F ∧ Function.RightInverse G F ∧
      (∀ y, G (y + q) = G y + p) ∧ ∀ y, HasDerivAt G (F' (G y))⁻¹ y := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt
  exact exists_lift_inverse_of_surjective hF hper hne (hFc.surjective_of_forall_add_eq_add hq hper)

/-- **The inverse of a circle map with a lift.** Suppose `φ` has a lift `F` with
`F (x + p) = F x + q` and derivative `0 < c ≤ F' ≤ M`. Then `φ` has a left inverse `ψ` lifted by
the inverse `G` of `F`. Its derivative `G' = (F' ∘ G)⁻¹` lies between `M⁻¹` and `c⁻¹`.
The uniform lower bound ensures surjectivity of `F` even when both periods vanish. -/
theorem exists_inverse_of_lift {p q : ℝ} {φ : AddCircle p → AddCircle q} {c M : ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hper : ∀ x, F (x + p) = F x + q)
    (hφ : ∀ x : ℝ, φ x = F x) (hc : 0 < c) (hcF : ∀ x, c ≤ F' x) (hMF : ∀ x, F' x ≤ M) :
    ∃ (ψ : AddCircle q → AddCircle p) (G : ℝ → ℝ), Function.LeftInverse ψ φ ∧
      Function.LeftInverse G F ∧ Function.RightInverse G F ∧ (∀ y, G (y + q) = G y + p) ∧
      (∀ y : ℝ, ψ y = G y) ∧ (∀ y, HasDerivAt G (F' (G y))⁻¹ y) ∧
      (∀ y, M⁻¹ ≤ (F' (G y))⁻¹) ∧ ∀ y, (F' (G y))⁻¹ ≤ c⁻¹ := by
  have hpos (x : ℝ) : 0 < F' x := hc.trans_le (hcF x)
  have hd : Differentiable ℝ F := fun x ↦ (hF x).differentiableAt
  have hs : Function.Surjective F := by
    intro y
    have hbound := mul_sub_le_image_sub_of_le_deriv hd (C := c)
      (fun x ↦ by rw [(hF x).deriv]; exact hcF x)
    let r := |y - F 0| / c
    have hr : 0 ≤ r := by unfold r; positivity
    have he : c * r = |y - F 0| := mul_div_cancel₀ _ hc.ne'
    refine intermediate_value_univ (-r) r hd.continuous ?_
    constructor
    · linarith [hbound (neg_nonpos.2 hr), neg_abs_le (y - F 0)]
    · linarith [hbound hr, le_abs_self (y - F 0)]
  obtain ⟨G, hGF, hFG, hperG, hG⟩ :=
    exists_lift_inverse_of_surjective hF hper (fun x ↦ (hpos x).ne') hs
  obtain ⟨ψ, hψφ, hψ⟩ : ∃ ψ : AddCircle q → AddCircle p,
      Function.LeftInverse ψ φ ∧ ∀ y : ℝ, ψ y = G y := by
    rcases eq_or_ne q 0 with rfl | hq
    · have h := Function.periodic_with_period_zero (fun y ↦ (G y : AddCircle p))
      refine ⟨h.lift, ?_, fun _ ↦ rfl⟩
      intro x
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [hφ]
      exact congrArg (fun z : ℝ ↦ (z : AddCircle p)) (hGF x)
    · exact ⟨(homeomorphOfLift φ hq hGF.injective hd.continuous hper hφ).symm,
        homeomorphOfLift_symm_apply_apply hq hGF.injective hd.continuous hper hφ,
        homeomorphOfLift_symm_coe hq hGF.injective hd.continuous hper hφ hFG⟩
  exact ⟨ψ, G, hψφ, hGF, hFG, hperG, hψ, hG, fun y ↦ inv_anti₀ (hpos _) (hMF _),
    fun y ↦ inv_anti₀ hc (hcF _)⟩

/-- **A bound on the derivative of a lift is a Lipschitz constant.** If the lift `F` of `φ`,
`φ x = F x`, has derivative bounded by `C` in norm, then `φ` is `C`-Lipschitz for the quotient
metric of the circle. -/
theorem lipschitzWith_of_lift {φ : AddCircle T → AddCircle T} (hF : ∀ x, HasDerivAt F (F' x) x)
    (hφ : ∀ x : ℝ, φ x = F x) {C : NNReal} (hC : ∀ x, ‖F' x‖₊ ≤ C) : LipschitzWith C φ := by
  have hL : LipschitzWith C F := lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hF x).differentiableAt) fun x ↦ (hF x).deriv ▸ hC x
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  -- Shift `y` by the multiple `k T` of the period which realizes the distance from `x` to `y`.
  set k := round (T⁻¹ * (x - y))
  have hk : ((k * T : ℝ) : AddCircle T) = 0 := by
    rw [← zsmul_eq_mul, coe_zsmul, coe_period, smul_zero]
  have hdist : dist (x : AddCircle T) y = |x - (y + k * T)| := by
    rw [dist_eq_norm, ← coe_sub, norm_eq, sub_add_eq_sub_sub]
  have hy : ((y : ℝ) : AddCircle T) = ((y + k * T : ℝ) : AddCircle T) := by
    rw [coe_add, hk, add_zero]
  calc dist (φ x) (φ y) = ‖((F x - F (y + k * T) : ℝ) : AddCircle T)‖ := by
        rw [dist_eq_norm, hy, hφ, hφ, coe_sub]
    _ ≤ ‖F x - F (y + k * T)‖ := QuotientAddGroup.norm_mk_le_norm
    _ ≤ C * |x - (y + k * T)| := by
        simpa only [dist_eq_norm, Real.norm_eq_abs] using hL.dist_le_mul x (y + k * T)
    _ = C * dist (x : AddCircle T) y := by rw [hdist]

/-- A map of the circle with lift `F`, `φ x = F x`, and derivative `0 ≤ F' ≤ M` is
`M`-Lipschitz for the quotient metric of the circle. -/
theorem lipschitzWith_toNNReal_of_lift {φ : AddCircle T → AddCircle T} {M : ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hφ : ∀ x : ℝ, φ x = F x) (h0F : ∀ x, 0 ≤ F' x)
    (hMF : ∀ x, F' x ≤ M) : LipschitzWith M.toNNReal φ :=
  lipschitzWith_of_lift hF hφ fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (h0F x)]
    exact (hMF x).trans (Real.le_coe_toNNReal M)

end AddCircle
