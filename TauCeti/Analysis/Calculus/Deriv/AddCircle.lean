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
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Derivatives of lifts of circle maps

A map of the circle `AddCircle T` of degree one is described by a lift `F : ℝ → ℝ` with
`F (x + T) = F x + T` (see `TauCeti.Topology.Instances.AddCircle.Lift`). The derivative of a
differentiable lift is `T`-periodic, so a lift with continuous positive derivative, the lift of an
orientation-preserving `C¹` diffeomorphism, has derivative bounded between two positive
constants, and its inverse is again a lift, with derivative the reciprocal of `F'`. A bound on
the derivative of a lift is a Lipschitz constant of the circle map for the quotient metric.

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
* `AddCircle.exists_lift_inverse`: a lift with positive derivative has an inverse `G`, which is
  again a lift, with derivative `G' y = (F' (G y))⁻¹`.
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

variable [hT : Fact (0 < T)]

/-- A lift with continuous positive derivative has derivative bounded above and below by
positive constants: a `C¹` lift of an orientation-preserving diffeomorphism of the circle has
derivative in some `[c, M]` with `0 < c`. -/
theorem exists_pos_le_deriv_le_of_lift (hF : ∀ x, HasDerivAt F (F' x) x)
    (hper : ∀ x, F (x + T) = F x + T) (hF' : Continuous F') (hpos : ∀ x, 0 < F' x) :
    ∃ c M : ℝ, 0 < c ∧ (∀ x, c ≤ F' x) ∧ ∀ x, F' x ≤ M := by
  have hK := (periodic_of_hasDerivAt_of_lift hF hper).compact_of_continuous hT.out.ne' hF'
  obtain ⟨_, ⟨x₀, rfl⟩, hmin⟩ := hK.exists_isLeast (Set.range_nonempty F')
  obtain ⟨M, hM⟩ := hK.isBounded.bddAbove
  exact ⟨F' x₀, M, hpos x₀, fun x ↦ hmin ⟨x, rfl⟩, fun x ↦ hM ⟨x, rfl⟩⟩

/-- **The inverse of a lift.** A lift `F` with `F (x + T) = F x + T` and positive derivative `F'`
is a bijection of `ℝ`. Its inverse `G` is again a lift, `G (y + T) = G y + T`, and it is
differentiable with `G' y = (F' (G y))⁻¹`. So the inverse of an orientation-preserving
diffeomorphism of the circle with lift `F` has the lift `G`. -/
theorem exists_lift_inverse (hF : ∀ x, HasDerivAt F (F' x) x) (hper : ∀ x, F (x + T) = F x + T)
    (hpos : ∀ x, 0 < F' x) :
    ∃ G : ℝ → ℝ, Function.LeftInverse G F ∧ Function.RightInverse G F ∧
      (∀ y, G (y + T) = G y + T) ∧ ∀ y, HasDerivAt G (F' (G y))⁻¹ y := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt
  have hmono : StrictMono F := strictMono_of_hasDerivAt_pos hF hpos
  have hshift (k : ℤ) : F (k * T) = F 0 + k * T := by
    simpa using lift_add_int_mul hper 0 k
  have htop : Filter.Tendsto F Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨⌈(b - F 0) / T⌉ * T, fun x hx ↦ ?_⟩
    have h : (b - F 0) / T * T ≤ ⌈(b - F 0) / T⌉ * T :=
      mul_le_mul_of_nonneg_right (Int.le_ceil _) hT.out.le
    rw [div_mul_cancel₀ _ hT.out.ne'] at h
    linarith [hmono.monotone hx, hshift ⌈(b - F 0) / T⌉]
  have hbot : Filter.Tendsto F Filter.atBot Filter.atBot := by
    refine Filter.tendsto_atBot_atBot.2 fun b ↦ ⟨⌊(b - F 0) / T⌋ * T, fun x hx ↦ ?_⟩
    have h : ⌊(b - F 0) / T⌋ * T ≤ (b - F 0) / T * T :=
      mul_le_mul_of_nonneg_right (Int.floor_le _) hT.out.le
    rw [div_mul_cancel₀ _ hT.out.ne'] at h
    linarith [hmono.monotone hx, hshift ⌊(b - F 0) / T⌋]
  set e := StrictMono.orderIsoOfSurjective F hmono (hFc.surjective htop hbot)
  have hFG (y : ℝ) : F (e.symm y) = y := by
    simpa only [e, StrictMono.coe_orderIsoOfSurjective] using e.apply_symm_apply y
  refine ⟨e.symm, fun x ↦ StrictMono.orderIsoOfSurjective_symm_apply_self F hmono _ x, hFG,
    fun y ↦ hmono.injective ?_, fun y ↦ ?_⟩
  · rw [hFG, hper, hFG]
  · exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hF _) (hpos _).ne'
      (Filter.Eventually.of_forall hFG)

/-- **The inverse of a circle map with a lift.** Let `φ` have the lift `F`, `φ x = F x` with
`F (x + T) = F x + T`, and derivative `0 < c ≤ F' ≤ M`. Then `φ` has a left inverse `ψ` with the
lift `G`, the inverse of `F` (`AddCircle.exists_lift_inverse`). The derivative
`G' = (F' ∘ G)⁻¹` lies between `M⁻¹` and `c⁻¹`. -/
theorem exists_inverse_of_lift {φ : AddCircle T → AddCircle T} {c M : ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hper : ∀ x, F (x + T) = F x + T)
    (hφ : ∀ x : ℝ, φ x = F x) (hc : 0 < c) (hcF : ∀ x, c ≤ F' x) (hMF : ∀ x, F' x ≤ M) :
    ∃ (ψ : AddCircle T → AddCircle T) (G : ℝ → ℝ), Function.LeftInverse ψ φ ∧
      Function.LeftInverse G F ∧ Function.RightInverse G F ∧ (∀ y, G (y + T) = G y + T) ∧
      (∀ y : ℝ, ψ y = G y) ∧ (∀ y, HasDerivAt G (F' (G y))⁻¹ y) ∧
      (∀ y, M⁻¹ ≤ (F' (G y))⁻¹) ∧ ∀ y, (F' (G y))⁻¹ ≤ c⁻¹ := by
  have hpos (x : ℝ) : 0 < F' x := hc.trans_le (hcF x)
  have hmono : StrictMono F := strictMono_of_hasDerivAt_pos hF hpos
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt
  obtain ⟨G, hGF, hFG, hperG, hG⟩ := exists_lift_inverse hF hper hpos
  have hper1 (x : ℝ) : F (x + T) = F x + (1 : ℤ) * T := by simpa using hper x
  set e := homeomorphOfLift φ hT.out.ne' (d := 1) rfl hmono.injective hFc hper1 hφ
  have hψφ : Function.LeftInverse e.symm φ :=
    homeomorphOfLift_symm_apply_apply hT.out.ne' rfl hmono.injective hFc hper1 hφ
  refine ⟨e.symm, G, hψφ, hGF, hFG, hperG, fun y ↦ ?_, hG, fun y ↦ inv_anti₀ (hpos _) (hMF _),
    fun y ↦ inv_anti₀ hc (hcF _)⟩
  calc e.symm y = e.symm (φ (G y)) := by rw [hφ, hFG y]
    _ = G y := hψφ _

omit hT in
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

omit hT in
/-- A map of the circle with lift `F`, `φ x = F x`, and derivative `0 ≤ F' ≤ M` is
`M`-Lipschitz for the quotient metric of the circle. -/
theorem lipschitzWith_toNNReal_of_lift {φ : AddCircle T → AddCircle T} {M : ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hφ : ∀ x : ℝ, φ x = F x) (h0F : ∀ x, 0 ≤ F' x)
    (hMF : ∀ x, F' x ≤ M) : LipschitzWith M.toNNReal φ :=
  lipschitzWith_of_lift hF hφ fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (h0F x)]
    exact (hMF x).trans (Real.le_coe_toNNReal M)

end AddCircle
