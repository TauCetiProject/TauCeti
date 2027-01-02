/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Derivatives of products and inverses

`HasFDerivAt.smul_of_tvs` gives the product rule for a scalar function times a function into a
normed space when the domain is a topological vector space, not necessarily normable, and
`HasFDerivAt.mul_of_tvs` the one for functions into a commutative normed algebra. A scalar factor
with values in a normed division algebra which is differentiable and nonzero at a point preserves
and reflects differentiability there (`DifferentiableAt.fun_smul_iff_of_tvs`).

If a family `f` of elements of a normed algebra has locally constant square `f y * f y = c`, then
differentiating the square shows that every derivative of `f` anticommutes with `f`:
`f x * df(x) v + df(x) v * f x = 0` (`TauCeti.mul_fderiv_add_fderiv_mul_eq_zero`). For a family of
almost complex structures, `J(y)² = -1`, this says that `dJ(y) v` anticommutes with `J(y)`, that
is, the derivatives of `J` are tangent to the space of almost complex structures.

For a family `f` that is unit-valued near `x`, `HasFDerivAt.ringInverse_of_eventually_isUnit`
gives the derivative `v ↦ -(f x)⁻¹ʳ * df(x) v * (f x)⁻¹ʳ` of `y ↦ (f y)⁻¹ʳ`.
Under `HasSummableGeomSeries`, the unit group is open, so `HasFDerivAt.ringInverse` only
requires that `f x` is a unit.

A differentiable product with a differentiable right factor determines differentiability of
the left factor at a point where the right factor has a right inverse
(`HasFDerivAt.of_mul_right_of_mul_eq_one`).

Finally, `TauCeti.norm_fderiv_mul_le` states the product rule as a bound on the norm of the
derivative: `‖d(f g)(x)‖ ≤ ‖f x‖ ‖dg(x)‖ + ‖df(x)‖ ‖g x‖`.
-/

public section

open scoped Topology

/-- The product rule for `c • f` on a topological vector space, without a norm on the domain. The
scalar function `c` may take values in a normed algebra over the base field. -/
theorem HasFDerivAt.smul_of_tvs {𝕜 E F 𝕜' : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] [Module 𝕜' F]
    [IsBoundedSMul 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {c : E → 𝕜'} {c' : E →L[𝕜] 𝕜'} {f : E → F}
    {f' : E →L[𝕜] F} {x : E} (hc : HasFDerivAt c c' x) (hf : HasFDerivAt f f' x) :
    HasFDerivAt (c • f) (c x • f' + c'.smulRight (f x)) x := by
  -- Pair the remainders, since `HasFDerivAt.prodMk` needs a normed domain.
  have hp : HasFDerivAt (fun y ↦ (c y, f y)) (c'.prod f') x :=
    .of_isLittleOTVS (hc.isLittleOTVS.prodMk hf.isLittleOTVS)
  have h := (isBoundedBilinearMap_smul.hasFDerivAt (𝕜 := 𝕜) (c x, f x)).comp x hp
  rw [Function.comp_def] at h
  rw [Pi.smul_def']
  refine h.congr_fderiv ?_
  ext v
  simp [IsBoundedBilinearMap.deriv_apply]

/-- Multiplying by a scalar function with values in a normed division algebra over the base field,
differentiable and nonzero at `x`, preserves and reflects differentiability at `x`, also on a
topological vector space. -/
theorem DifferentiableAt.fun_smul_iff_of_tvs {𝕜 E F 𝕜' : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedDivisionRing 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [Module 𝕜' F] [IsBoundedSMul 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {a : E → 𝕜'} {f : E → F} {x : E}
    (ha : DifferentiableAt 𝕜 a x) (h₀ : a x ≠ 0) :
    DifferentiableAt 𝕜 (fun y ↦ a y • f y) x ↔ DifferentiableAt 𝕜 f x := by
  simp_rw [← Pi.smul_apply']
  refine ⟨fun h ↦ ?_, fun hf ↦ (ha.hasFDerivAt.smul_of_tvs hf.hasFDerivAt).differentiableAt⟩
  have hinv : DifferentiableAt 𝕜 (fun y ↦ (a y)⁻¹) x :=
    DifferentiableAt.comp x (g := Inv.inv) (differentiableAt_inv h₀) ha
  refine (hinv.hasFDerivAt.smul_of_tvs h.hasFDerivAt).differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [ha.continuousAt.eventually_ne h₀] with y hy
  exact (inv_smul_smul₀ hy _).symm

/-- The product rule for functions on a topological vector space, without a norm on the domain. -/
theorem HasFDerivAt.mul_of_tvs {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] {f g : E → 𝔸} {f' g' : E →L[𝕜] 𝔸} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (f * g) (f x • g' + g x • f') x := by
  have h := hf.smul_of_tvs hg
  simp only [smul_eq_mul] at h
  refine h.congr_fderiv ?_
  ext
  simp [mul_comm]

namespace TauCeti

variable {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- **Derivatives of a family with locally constant square anticommute with it.** If
`f y * f y = c` for all `y` near `x`, then `f x * df(x) v + df(x) v * f x = 0` for every `v`. No
differentiability is needed: where `f` is not differentiable its derivative is zero. -/
theorem mul_fderiv_add_fderiv_mul_eq_zero {f : E → 𝔸} {x : E} {c : 𝔸}
    (h : ∀ᶠ y in 𝓝 x, f y * f y = c) (v : E) :
    f x * fderiv 𝕜 f x v + fderiv 𝕜 f x v * f x = 0 := by
  by_cases hf : DifferentiableAt 𝕜 f x
  · -- The square has derivative `f x • df + df <• f x` by the product rule, and `0` since it is
    -- locally constant.
    have hsq := hf.hasFDerivAt.mul' hf.hasFDerivAt
    have hc : HasFDerivAt (f * f) (0 : E →L[𝕜] 𝔸) x :=
      (hasFDerivAt_const c x).congr_of_eventuallyEq (h.mono fun y hy ↦ hy)
    simpa using congrArg (fun L : E →L[𝕜] 𝔸 ↦ L v) (hsq.unique hc)
  · simp [fderiv_zero_of_not_differentiableAt hf]

/-- **The product rule as a norm bound.** The derivative of `y ↦ f y * g y` at `x` has norm at
most `‖f x‖ ‖dg(x)‖ + ‖df(x)‖ ‖g x‖`. -/
theorem norm_fderiv_mul_le {f g : E → 𝔸} {x : E} (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x) :
    ‖fderiv 𝕜 (fun y ↦ f y * g y) x‖ ≤ ‖f x‖ * ‖fderiv 𝕜 g x‖ + ‖fderiv 𝕜 f x‖ * ‖g x‖ := by
  rw [fderiv_fun_mul' hf hg]
  refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_smul_le _ _) ?_)
  -- The second term is `v ↦ df(x) v * g x`.
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  calc ‖fderiv 𝕜 f x v * g x‖ ≤ ‖fderiv 𝕜 f x v‖ * ‖g x‖ := norm_mul_le _ _
    _ ≤ ‖fderiv 𝕜 f x‖ * ‖g x‖ * ‖v‖ := by
      rw [mul_right_comm]
      gcongr
      exact (fderiv 𝕜 f x).le_opNorm v

end TauCeti

open scoped Ring RightActions

open Filter Asymptotics in
/-- If the derivatives of `A * B` and `B` at `s` are `P′` and `B′` and `B s * C = 1`, then
the derivative of `A` at `s` sends `v` to `(P′ v - A s * B′ v) * C`. -/
theorem HasFDerivAt.of_mul_right_of_mul_eq_one {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {A B : E → 𝔸} {P' B' : E →L[𝕜] 𝔸} {s : E}
    (h : HasFDerivAt (fun t ↦ A t * B t) P' s) (hB : HasFDerivAt B B' s)
    {C : 𝔸} (hC : B s * C = 1) : HasFDerivAt A ((P' - A s • B') <• C) s := by
  let G := fun t ↦ (A t * B t - A s * B t) * C
  have hg : HasFDerivAt G ((P' - A s • B') <• C) s :=
    (h.sub (hB.const_mul (A s))).mul_const' C
  have hzero : G s = 0 := by simp [G]
  have hG : G = (fun t ↦ A t - A s) * (fun t ↦ B t * C) := funext fun t ↦ by
    simp only [G, Pi.mul_apply, sub_mul, mul_assoc]
  -- The second factor in `G t` tends to one, so `G` is asymptotically equivalent to `A - A s`.
  have he : G ~[𝓝 s] (fun t ↦ A t - A s) := by
    have ht : Tendsto (fun t ↦ B t * C) (𝓝 s) (𝓝 1) := by
      simpa only [hC] using hB.continuousAt.tendsto.mul_const C
    rw [hG]
    exact (IsEquivalent.refl (u := fun t ↦ A t - A s)).mul_of_tendsto_one ht
  have hgo := hg.differentiableAt.isBigO_sub
  simp only [hzero, sub_zero] at hgo
  refine hasFDerivAt_iff_isLittleO.mpr ?_
  have hder := hg.isLittleO
  simp only [hzero, sub_zero] at hder
  simpa only [Pi.sub_def, sub_add_sub_cancel] using
    (he.symm.isLittleO.trans_isBigO hgo).add hder

open Filter ContinuousLinearMap in
/-- If `f` has derivative `f'` at `x` and `f y` is a unit for `y` near `x`, then
`y ↦ (f y)⁻¹ʳ` has derivative `v ↦ -(f x)⁻¹ʳ * f' v * (f x)⁻¹ʳ` at `x`.
The normed algebra need not satisfy `HasSummableGeomSeries`. -/
theorem HasFDerivAt.ringInverse_of_eventually_isUnit {𝕜 E 𝔸 : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] {f : E → 𝔸} {f' : E →L[𝕜] 𝔸} {x : E}
    (hf : HasFDerivAt f f' x) (hu : ∀ᶠ y in 𝓝 x, IsUnit (f y)) :
    HasFDerivAt (fun y ↦ (f y)⁻¹ʳ)
      (-(mulLeftRight 𝕜 𝔸 (f x)⁻¹ʳ (f x)⁻¹ʳ ∘L f')) x := by
  have hprod := (hasFDerivAt_const (𝕜 := 𝕜) (1 : 𝔸) x).congr_of_eventuallyEq
    (hu.mono fun y hy ↦ Ring.inverse_mul_cancel _ hy)
  have hinv := hprod.of_mul_right_of_mul_eq_one hf (Ring.mul_inverse_cancel _ hu.self_of_nhds)
  refine hinv.congr_fderiv ?_
  ext v
  simp only [smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_sub, smul_eq_mul,
    neg_mul, neg_apply, comp_apply, mulLeftRight_apply, mul_assoc]

/-- **The derivative of the inverse along a family.** If `f` has derivative `f'` at `x` and
`f x` is a unit, then `y ↦ (f y)⁻¹ʳ` has derivative `v ↦ -(f x)⁻¹ʳ * f' v * (f x)⁻¹ʳ` at `x`. -/
theorem HasFDerivAt.ringInverse {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    [HasSummableGeomSeries 𝔸] {f : E → 𝔸} {f' : E →L[𝕜] 𝔸} {x : E} (hf : HasFDerivAt f f' x)
    (hx : IsUnit (f x)) :
    HasFDerivAt (fun y ↦ (f y)⁻¹ʳ)
      (-(ContinuousLinearMap.mulLeftRight 𝕜 𝔸 (f x)⁻¹ʳ (f x)⁻¹ʳ ∘L f')) x :=
  hf.ringInverse_of_eventually_isUnit (hf.continuousAt.eventually (Units.isOpen.eventually_mem hx))

open ContinuousLinearMap in
/-- Inverting a unit-valued solution exchanges the two coefficients in the Lax equation. -/
theorem DifferentiableAt.fderiv_ringInverse_apply_eq_mul_sub_mul
    {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] {A : E → 𝔸} {X Y : 𝔸} {s : E}
    (hA : DifferentiableAt 𝕜 A s) (hAu : ∀ᶠ t in 𝓝 s, IsUnit (A t)) (v : E)
    (hlax : fderiv 𝕜 A s v = X * A s - A s * Y) :
    fderiv 𝕜 (fun t ↦ (A t)⁻¹ʳ) s v = Y * (A s)⁻¹ʳ - (A s)⁻¹ʳ * X := by
  have h := congrArg (fun L : E →L[𝕜] 𝔸 ↦ L v)
    (hA.hasFDerivAt.ringInverse_of_eventually_isUnit hAu).fderiv
  rw [h]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, mulLeftRight_apply, hlax, mul_sub,
    sub_mul, mul_assoc, Ring.mul_inverse_cancel _ hAu.self_of_nhds, mul_one]
  rw [Ring.inverse_mul_cancel_left _ _ hAu.self_of_nhds]
  abel
