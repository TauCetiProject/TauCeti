/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic

/-!
# Differentiation of holomorphic functions on an open set

`HolomorphicFunctions.derivCLM U` sends a holomorphic function on the open set `U` to its
complex derivative, again a holomorphic function on `U`. It is a continuous complex-linear
endomorphism of `holomorphicFunctions U` for the compact-open topology: if holomorphic
functions converge locally uniformly on `U`, so do their derivatives. This is Weierstrass's
theorem on derivatives, Mathlib's `TendstoLocallyUniformlyOn.deriv`.

The derivative is computed from the zero extension, and is characterised by
`HolomorphicFunctions.derivCLM_eq_iff`: `derivCLM U f = g` exactly when `g` is the derivative
of `f` at every point of `U`. Differentiation obeys the Leibniz rule, commutes with
restriction to a smaller open set, satisfies the chain rule for precomposition, and its
powers compute iterated derivatives.

The compact-open topology is essential here: on the unit disc `zⁿ / n` tends to zero uniformly,
while the derivatives `zⁿ⁻¹` have supremum one on the whole disc.

## References

* A. Rainer, *Advanced Complex Analysis* (lecture notes, TU Wien, 2025), §11, equation (11.2)
  and Exercises 19–20, p. 25.
-/

public section

namespace TauCeti.HolomorphicFunctions

open Filter Set Topology TopologicalSpace

variable {U V : Opens ℂ}

/-- Near a point of `U`, the zero extension agrees with every function agreeing with `f` on
`U`. -/
private theorem extend_eventuallyEq {f : holomorphicFunctions U} {g : ℂ → ℂ}
    (hg : ∀ z : U, g z = f.val z) {z : ℂ} (hz : z ∈ U) : extend f =ᶠ[𝓝 z] g := by
  filter_upwards [U.isOpen.mem_nhds hz] with w hw
  rw [extend_apply _ ⟨w, hw⟩, hg ⟨w, hw⟩]

/-- The complex derivative of a holomorphic function on `U`, as a continuous complex-linear
endomorphism of `holomorphicFunctions U` for the compact-open topology. -/
noncomputable def derivCLM (U : Opens ℂ) :
    holomorphicFunctions U →L[ℂ] holomorphicFunctions U where
  toFun f := of U (deriv (extend f)) ((differentiableOn_extend f).deriv U.isOpen)
  map_add' f g := by
    apply Subtype.ext
    ext z
    have hf := (differentiableOn_extend f).differentiableAt (U.isOpen.mem_nhds z.property)
    have hg := (differentiableOn_extend g).differentiableAt (U.isOpen.mem_nhds z.property)
    simp [extend_add, deriv_add hf hg]
  map_smul' c f := by
    apply Subtype.ext
    ext z
    have h : extend (c • f) =ᶠ[𝓝 (z : ℂ)] c • extend f :=
      extend_eventuallyEq (fun w => by simp) z.property
    simp [h.deriv_eq, deriv_const_smul_field]
  cont := by
    refine continuous_iff_continuousAt.mpr fun f => tendsto_iff_tendstoLocallyUniformlyOn.mpr ?_
    have h := (tendsto_iff_tendstoLocallyUniformlyOn.mp (tendsto_id (x := 𝓝 f))).deriv
      (Eventually.of_forall differentiableOn_extend) U.isOpen
    exact (h.congr fun g z hz => (extend_of _ hz).symm).congr_right fun z hz =>
      (extend_of _ hz).symm

/-- The value of the derivative at a point of `U` is the derivative of the zero extension. -/
@[simp]
theorem derivCLM_apply (f : holomorphicFunctions U) (z : U) :
    (derivCLM U f).val z = deriv (extend f) z :=
  of_apply _ _ z

/-- On `U`, the zero extension of the derivative is the derivative of the zero extension. -/
@[simp]
theorem extend_derivCLM (f : holomorphicFunctions U) {z : ℂ} (hz : z ∈ U) :
    extend (derivCLM U f) z = deriv (extend f) z :=
  extend_of _ hz

/-- At every point of `U`, the zero extension of `f` has derivative given by `derivCLM U f`. -/
theorem hasDerivAt_extend (f : holomorphicFunctions U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (extend f) (extend (derivCLM U f) z) z := by
  rw [extend_derivCLM f hz]
  exact ((differentiableOn_extend f).differentiableAt (U.isOpen.mem_nhds hz)).hasDerivAt

/-- The derivative is the unique holomorphic function on `U` whose values are the derivatives
of `f` at the points of `U`. -/
theorem derivCLM_eq_iff {f g : holomorphicFunctions U} :
    derivCLM U f = g ↔ ∀ z : U, HasDerivAt (extend f) (g.val z) z := by
  refine ⟨?_, fun h => Subtype.ext <| ContinuousMap.ext fun z => ?_⟩
  · rintro rfl z
    simpa only [extend_apply] using hasDerivAt_extend f z.property
  · rw [derivCLM_apply, (h z).deriv]

/-- The derivative may be computed from any ambient holomorphic representative. -/
@[simp]
theorem derivCLM_of (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U) :
    derivCLM U (of U g hg) = of U (deriv g) (hg.deriv U.isOpen) :=
  derivCLM_eq_iff.mpr fun z => by
    rw [of_apply]
    exact ((hg.differentiableAt (U.isOpen.mem_nhds z.property)).hasDerivAt).congr_of_eventuallyEq
      (extend_eventuallyEq (fun w => (of_apply g hg w).symm) z.property)

/-- Constant functions have derivative zero. -/
@[simp]
theorem derivCLM_algebraMap (c : ℂ) :
    derivCLM U (algebraMap ℂ (holomorphicFunctions U) c) = 0 :=
  derivCLM_eq_iff.mpr fun z =>
    (hasDerivAt_const (z : ℂ) c).congr_of_eventuallyEq
      (extend_algebraMap_eventuallyEq z.property c)

/-- The constant function one has derivative zero. -/
@[simp]
theorem derivCLM_one : derivCLM U 1 = 0 := by
  simpa using derivCLM_algebraMap (U := U) 1

/-- The coordinate function has derivative one. -/
@[simp]
theorem derivCLM_coordinate : derivCLM U (coordinate U) = 1 :=
  derivCLM_eq_iff.mpr fun z => by
    simpa using (hasDerivAt_id (z : ℂ)).congr_of_eventuallyEq
      (extend_eventuallyEq (f := coordinate U) (fun w => (coordinate_apply w).symm) z.property)

/-- The Leibniz rule. -/
@[simp]
theorem derivCLM_mul (f g : holomorphicFunctions U) :
    derivCLM U (f * g) = derivCLM U f * g + f * derivCLM U g :=
  derivCLM_eq_iff.mpr fun z => by
    have h := (hasDerivAt_extend f z.property).mul (hasDerivAt_extend g z.property)
    simp only [extend_apply] at h
    rw [extend_mul]
    simpa using h

/-- Differentiation commutes with restriction to a smaller open set. -/
@[simp]
theorem derivCLM_restrict (h : V ≤ U) (f : holomorphicFunctions U) :
    derivCLM V (restrict h f) = restrict h (derivCLM U f) :=
  derivCLM_eq_iff.mpr fun z => by
    rw [← extend_apply, extend_restrict h _ z.property]
    refine (hasDerivAt_extend f (h z.property)).congr_of_eventuallyEq ?_
    filter_upwards [V.isOpen.mem_nhds z.property] with w hw
    exact extend_restrict h f hw

/-- The chain rule for precomposition along a holomorphic map from `U` into `V`. -/
theorem derivCLM_comp (f : holomorphicFunctions U) (hf : MapsTo (extend f) U V)
    (g : holomorphicFunctions V) :
    derivCLM U (comp f hf g) = comp f hf (derivCLM V g) * derivCLM U f :=
  derivCLM_eq_iff.mpr fun z => by
    have hfz := hasDerivAt_extend f z.property
    have hgz := hasDerivAt_extend g (hf z.property)
    rw [← extend_apply, extend_mul, Pi.mul_apply, extend_comp f hf _ z.property]
    refine (hgz.comp (z : ℂ) hfz).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds z.property] with w hw
    exact extend_comp f hf g hw

/-- The `n`-th power of the derivative computes the `n`-th iterated derivative of the zero
extension at the points of `U`. -/
theorem derivCLM_pow_apply (n : ℕ) (f : holomorphicFunctions U) (z : U) :
    ((derivCLM U ^ n) f).val z = iteratedDeriv n (extend f) z := by
  rw [FunLike.coe_pow_eq_iterate]
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, iteratedDeriv_succ']
    exact Filter.EventuallyEq.iteratedDeriv_eq n
      (extend_eventuallyEq (fun w => (derivCLM_apply f w).symm) z.property)

end TauCeti.HolomorphicFunctions
