/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Derivatives of products and inverses

`HasFDerivAt.mul_of_tvs` gives the product rule for functions into a commutative normed
algebra when the domain is a topological vector space, not necessarily normable.

If a family `f` of elements of a normed algebra has locally constant square `f y * f y = c`, then
differentiating the square shows that every derivative of `f` anticommutes with `f`:
`f x * df(x) v + df(x) v * f x = 0` (`TauCeti.mul_fderiv_add_fderiv_mul_eq_zero`). For a family of
almost complex structures, `J(y)² = -1`, this says that `dJ(y) v` anticommutes with `J(y)`, that
is, the derivatives of `J` are tangent to the space of almost complex structures.

The file also records the chain rule for `Ring.inverse` along a family: where `f x` is a unit,
`y ↦ (f y)⁻¹ʳ` has derivative `v ↦ -(f x)⁻¹ʳ * df(x) v * (f x)⁻¹ʳ`
(`HasFDerivAt.ringInverse`). Mathlib has the derivative of `Ring.inverse` itself and the
differentiability of the composite, but not the composite's derivative.
`HasFDerivAt.ringInverse_of_eventually_isUnit` proves the same derivative formula when
`f` is unit-valued near `x` without assuming `HasSummableGeomSeries`.
`DifferentiableAt.differentiableAt_and_fderiv_eq_of_eventuallyEq_mul_right` gives the derivative of
the left factor when the product agrees locally with a differentiable family and the right
factor is differentiable at the point and has a right inverse there.

A differentiable product with a differentiable right factor determines differentiability of
the left factor at a point where the right factor has a right inverse
(`HasFDerivAt.of_mul_right_of_mul_eq_one`).

Finally, `TauCeti.norm_fderiv_mul_le` states the product rule as a bound on the norm of the
derivative: `‖d(f g)(x)‖ ≤ ‖f x‖ ‖dg(x)‖ + ‖df(x)‖ ‖g x‖`.
-/

public section

open scoped Topology

/-- The product rule for functions on a topological vector space, without a norm on the domain. -/
theorem HasFDerivAt.mul_of_tvs {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸] {f g : E → 𝔸} {f' g' : E →L[𝕜] 𝔸} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (f * g) (f x • g' + g x • f') x := by
  -- Pair the maps via the two inclusions, since `HasFDerivAt.prodMk` needs a normed domain.
  have hp : HasFDerivAt (fun y ↦ (f y, g y)) (f'.prod g') x := by
    have hl := (hasFDerivAt_prodMk_left (f x) (0 : 𝔸)).comp x hf
    have hr := (hasFDerivAt_prodMk_right (0 : 𝔸) (g x)).comp x hg
    have h := hl.fun_add hr
    simp only [Function.comp_apply, Prod.mk_add_mk, zero_add, add_zero] at h
    exact h.congr_fderiv (by ext <;> simp)
  refine ((hasFDerivAt_fst.mul hasFDerivAt_snd).comp x hp).congr_fderiv ?_
  ext
  simp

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

namespace DifferentiableAt

open Filter ContinuousLinearMap in
/-- A local equation `A * B = D` with differentiable `B` and `D` determines differentiability
and the derivative of `A` at a point where `B` has a right inverse. -/
theorem differentiableAt_and_fderiv_eq_of_eventuallyEq_mul_right {𝕜 E 𝔸 : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] {A B D : E → 𝔸} {s : E}
    (hD : DifferentiableAt 𝕜 D s) (hB : DifferentiableAt 𝕜 B s)
    {C : 𝔸} (hC : B s * C = 1)
    (heq : ∀ᶠ t in 𝓝 s, A t * B t = D t) :
    DifferentiableAt 𝕜 A s ∧
      ∀ v, fderiv 𝕜 A s v = (fderiv 𝕜 D s v - A s * fderiv 𝕜 B s v) * C := by
  have hprod := hD.hasFDerivAt.congr_of_eventuallyEq heq
  have hA := hprod.of_mul_right_of_mul_eq_one hB.hasFDerivAt hC
  refine ⟨hA.differentiableAt, fun v ↦ ?_⟩
  rw [hA.fderiv, smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    sub_apply, smul_apply, smul_eq_mul]

end DifferentiableAt

/-- **The derivative of the inverse along a family.** If `f` has derivative `f'` at `x` and
`f x` is a unit, then `y ↦ (f y)⁻¹ʳ` has derivative `v ↦ -(f x)⁻¹ʳ * f' v * (f x)⁻¹ʳ` at `x`. -/
theorem HasFDerivAt.ringInverse {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    [HasSummableGeomSeries 𝔸] {f : E → 𝔸} {f' : E →L[𝕜] 𝔸} {x : E} (hf : HasFDerivAt f f' x)
    (hx : IsUnit (f x)) :
    HasFDerivAt (fun y ↦ (f y)⁻¹ʳ)
      (-(ContinuousLinearMap.mulLeftRight 𝕜 𝔸 (f x)⁻¹ʳ (f x)⁻¹ʳ ∘L f')) x := by
  obtain ⟨u, hu⟩ := hx
  have hinv := hasFDerivAt_ringInverse (𝕜 := 𝕜) u
  rw [hu] at hinv
  simpa [← hu, Ring.inverse_unit, Function.comp_def] using hinv.comp x hf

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
  obtain ⟨hi, hder⟩ := DifferentiableAt.differentiableAt_and_fderiv_eq_of_eventuallyEq_mul_right
    (hasFDerivAt_const (𝕜 := 𝕜) (1 : 𝔸) x).differentiableAt hf.differentiableAt
    (Ring.mul_inverse_cancel _ hu.self_of_nhds)
    (hu.mono fun y hy ↦ Ring.inverse_mul_cancel _ hy)
  refine hi.hasFDerivAt.congr_fderiv ?_
  ext v
  simpa only [fderiv_const_apply, zero_apply, zero_sub, neg_mul, neg_apply,
    ContinuousLinearMap.comp_apply, mulLeftRight_apply, hf.fderiv, mul_assoc] using hder v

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
