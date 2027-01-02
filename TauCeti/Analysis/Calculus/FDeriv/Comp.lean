/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Tactic.Abel
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Derivatives under composition and changes of coordinates

By the chain rule, the differential of `f ∘ φ` at `b` is the differential of `f` at `φ b`
precomposed with that of `φ` at `b`. When the latter is invertible, one vanishes exactly when the
other does, so criticality does not depend on the coordinates. When `φ` is `C¹`, its differential
is locally bounded, so near a point the differential of `f ∘ φ` is at most a fixed multiple of that
of `f`, and estimates bounding a function by its differential survive changes of coordinates. If
moreover the differential of `φ` has a continuous right inverse at the point, as for a submersion,
the differential of `f` is near the point at most a fixed multiple of that of `f ∘ φ`, so estimates
bounding a function from above by its differential, such as Łojasiewicz's gradient inequality,
pass from `f` to `f ∘ φ`.

If a map `φ` fixes a point `x` and `f ∘ φ = ψ ∘ f` near `x`, then the chain rule applied to both
sides shows that the derivatives intertwine as well: `f' ∘ φ' = ψ' ∘ f'`, where `f'`, `φ'` and `ψ'`
are the derivatives of `f` at `x`, of `φ` at `x` and of `ψ` at `f x`. For instance, the
linearization of a map commuting with a symmetry at a symmetric point commutes with the linearized
symmetry, so the symmetry preserves its kernel and its range. In the case `ψ = id`, where `φ`
preserves the germ of `f`, the derivative of `f` is unchanged by precomposition with that of `φ`.

For precomposition with an affine change of variables `w ↦ c + a • w`, or with the
multiplication `w ↦ c • w` by a fixed scalar `c` of a division semiring `𝕜'` over which the domain
`E` is a module, the chain rule holds as an identity between values of `fderiv` for every `f`,
differentiable or not: if `f` is not differentiable at the image `c + a • w`, respectively
`c • w`, of the point `w`, both sides are `0`, the value of `fderiv` at points of
nondifferentiability. For the latter, the map `w ↦ c • w` must be continuous and commute with the
scalars `𝕜`; for instance, for `f` on `ℂ`,
`fderiv ℝ (fun w ↦ f (c * w)) w v = fderiv ℝ f (c * w) (c * v)`.

## Main results

* `HasFDerivAt.comp_eq_comp_of_eventuallyEq`: the derivative of an equivariant map at a fixed point
  intertwines the derivatives of the symmetries.
* `HasFDerivAt.comp_eq_of_eventuallyEq`: invariance of a germ at a fixed point implies invariance
  of its derivative.
* `HasFDerivAt.injective_of_eventuallyEq_id`: a map with a differentiable local left inverse has
  injective derivative.
* `HasFDerivAt.comp_self_of_apply_eq`: at a fixed point `x` of `f`, the second iterate `f ∘ f` has
  derivative `f' ∘ f'`.
* `HasFDerivAt.iterate_two_mul_of_iterate`: at a fixed point `x` of `f^[n]`, where `f^[n]` has
  derivative `f'`, the iterate `f^[2 * n]` has derivative `f' ∘ f'`.
* `TauCeti.differentiableAt_iterate`: an iterate is differentiable at a point where the map is
  differentiable along its orbit.
* `TauCeti.differentiableAt_iterate_iterate_apply`: every iterate is differentiable at every point
  of an orbit along which the map is differentiable.
* `TauCeti.fderiv_comp_eq_zero_iff_of_isInvertible`: `b` is a critical point of `f ∘ φ` exactly
  when `φ b` is a critical point of `f`, if the differential of `φ` at `b` is invertible.
* `TauCeti.fderiv_comp_ne_zero_of_eventually_comp_eq_id`: a change of coordinates `T` with a
  differentiable local right inverse keeps the differential of a function nonzero.
* `TauCeti.ker_fderiv_comp_of_injective`: postcomposing `f` with a map whose differential at
  `f x` is injective does not change the kernel of the differential of `f` at `x`.
* `TauCeti.exists_norm_fderiv_comp_le_mul_norm_fderiv`: near a point where `φ` is `C¹`, the
  differential of `f ∘ φ` is at most a fixed multiple of that of `f`.
* `TauCeti.exists_norm_fderiv_le_mul_norm_fderiv_comp`: conversely, if moreover the differential
  of `φ` there has a continuous right inverse, the differential of `f` is at most a fixed multiple
  of that of `f ∘ φ`.
* `TauCeti.eventually_fderiv_eq_zero_iff_of_eventuallyEq_comp`: hence near such a point `y` is a
  critical point of `f ∘ φ` exactly when `φ y` is a critical point of `f`.
* `ContinuousLinearMap.fderiv_comp_right_of_rightInverse`,
  `ContinuousLinearMap.fderiv_comp_left_of_leftInverse`: the chain rule for precomposition with a
  split surjection and postcomposition with a split injection, with no differentiability
  assumption.
* `TauCeti.fderiv_uncurry_comp_add_apply`, `TauCeti.fderiv_uncurry_comp_sub_apply`: the
  derivative of a travelling wave `(t, x) ↦ A (x + t)` or `(t, x) ↦ A (x - t)` along `v` is
  `(v₁ + v₂) A'(x + t)`, respectively `(v₂ - v₁) A'(x - t)`, for every `A`.
* `ContinuousLinearMap.hasFDerivAt_comp_left_iff_of_isEmbedding`,
  `ContinuousLinearMap.comp_comp_eq_of_hasFDerivAt_comp_left`: postcomposition with an embedding
  `Φ` turns the derivatives of `k` into those of `Φ ∘ k`, and every derivative of `Φ ∘ k` arises
  this way when `Φ` is a split injection.
* `ContinuousLinearMap.hasFDerivAt_of_comp_right_of_rightInverse`,
  `ContinuousLinearMap.hasFDerivAt_comp_right_iff_of_rightInverse`: for a split surjection `g` with
  right inverse `s`, defined on a topological additive group, a derivative `D` of `h ∘ g` at `x`
  gives the derivative `D ∘ s` of `h` at `g x`, and `h ∘ g` has derivative `h' ∘ g` at `x` exactly
  when `h` has derivative `h'` at `g x`.
* `ContinuousLinearMap.differentiableAt_comp_right_iff_of_rightInverse`: for the same `g`, `h ∘ g`
  is differentiable at `x` exactly when `h` is differentiable at `g x`.
* `DifferentiableAt.surjective_fderiv_of_comp`: if `g ∘ f` has surjective derivative at `x`, then
  `g` has surjective derivative at `f x`, so `g` is a submersion at `f x` as soon as its restriction
  along one map `f`, for instance to a slice of a product, is a submersion at `x`.
* `TauCeti.norm_fderiv_comp_smul`, `TauCeti.norm_fderiv_comp_smul_sub`: precomposition with
  `w ↦ a • w` scales the norm of a Fréchet derivative, and the distance between two of them, by
  `|a|`.
* `TauCeti.fderiv_comp_add_smul`: `fderiv 𝕜` of `w ↦ f (c + a • w)` at `w` is `a` times
  `fderiv 𝕜 f (c + a • w)`, for every `f`.
* `TauCeti.fderivWithin_comp_add_smul`: the same identity for derivatives within sets, when
  `w ↦ c + a • w` maps `s` into `t` and `f` is differentiable within `t` at `c + a • w`.
* `TauCeti.fderiv_comp_neg`: the derivative of the reflection `w ↦ f (-w)` at `z` is minus the
  derivative of `f` at `-z`, for every `f`.
* `TauCeti.fderiv_comp_smul_apply`: `fderiv 𝕜 (fun w ↦ f (c • w)) x v` equals
  `fderiv 𝕜 f (c • x) (c • v)`, for every `f` and a scalar `c` of a division semiring `𝕜'` over
  which `E` is a module, with each `w ↦ c • w` continuous and commuting with `𝕜`.
* `TauCeti.fderiv_comp_inv_apply`, `TauCeti.norm_fderiv_comp_inv`: for a map `u` out of a normed
  field `𝕜'` over `𝕜` and `w ≠ 0`, the derivative of `w ↦ u w⁻¹` at `w` is the derivative of `u`
  at `w⁻¹` precomposed with multiplication by `-(w ^ 2)⁻¹`, and its norm is that of `fderiv 𝕜 u w⁻¹`
  divided by `‖w‖ ^ 2`, with no differentiability assumption on `u`.
-/

public section

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Derivatives of equivariant maps.** If `φ` fixes `x` and `f ∘ φ = ψ ∘ f` near `x`, then the
derivative `f'` of `f` at `x` intertwines the derivative `φ'` of `φ` at `x` with the derivative
`ψ'` of `ψ` at `f x`: `f' ∘ φ' = ψ' ∘ f'`. -/
theorem _root_.HasFDerivAt.comp_eq_comp_of_eventuallyEq {f : E → F} {f' : E →L[𝕜] F}
    {φ : E → E} {φ' : E →L[𝕜] E} {ψ : F → F} {ψ' : F →L[𝕜] F} {x : E} (hf : HasFDerivAt f f' x)
    (hφ : HasFDerivAt φ φ' x) (hψ : HasFDerivAt ψ ψ' (f x)) (hfix : φ x = x)
    (h : f ∘ φ =ᶠ[nhds x] ψ ∘ f) : f'.comp φ' = ψ'.comp f' := by
  have hfφ : HasFDerivAt f f' (φ x) := by rwa [hfix]
  exact (hfφ.comp x hφ).unique ((hψ.comp x hf).congr_of_eventuallyEq h)

/-- If a map fixes `x` and preserves the germ of `f` there, its derivative preserves the
derivative of `f` by precomposition. -/
theorem _root_.HasFDerivAt.comp_eq_of_eventuallyEq {f : E → F} {f' : E →L[𝕜] F}
    {φ : E → E} {φ' : E →L[𝕜] E} {x : E} (hf : HasFDerivAt f f' x)
    (hφ : HasFDerivAt φ φ' x) (hfix : φ x = x)
    (hinv : f ∘ φ =ᶠ[nhds x] f) : f'.comp φ' = f' :=
  (hf.comp_eq_comp_of_eventuallyEq hφ (hasFDerivAt_id _) hfix hinv).trans f'.id_comp

/-- If `g ∘ f` is the identity near `x` and `g` is differentiable at `f x`, the derivative of `f`
at `x` is injective. -/
theorem _root_.HasFDerivAt.injective_of_eventuallyEq_id {f : E → F} {g : F → E}
    {f' : E →L[𝕜] F} {g' : F →L[𝕜] E} {x : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' (f x)) (hgf : g ∘ f =ᶠ[nhds x] id) : Function.Injective f' := by
  have hcomp := ((hg.comp x hf).congr_of_eventuallyEq hgf.symm).unique (hasFDerivAt_id x)
  exact Function.LeftInverse.injective fun a => by
    simpa using congrArg (fun L : E →L[𝕜] E => L a) hcomp

/-- **The chain rule for a second iterate at a fixed point.** If `f` fixes `x` and has derivative
`f'` there, then `f ∘ f` has derivative `f' ∘ f'` at `x`. This is the case `n = 2` of
`HasFDerivAt.iterate`, written with composition rather than iterates and powers. -/
theorem _root_.HasFDerivAt.comp_self_of_apply_eq {f : E → E} {f' : E →L[𝕜] E} {x : E}
    (hf : HasFDerivAt f f' x) (hx : f x = x) : HasFDerivAt (f ∘ f) (f' ∘L f') x :=
  (hx.symm ▸ hf).comp x hf

/-- **The chain rule for a doubled iterate at a periodic point.** If `f^[n]` fixes `x` and has
derivative `f'` there, then `f^[2 * n]` has derivative `f' ∘ f'` at `x`. -/
theorem _root_.HasFDerivAt.iterate_two_mul_of_iterate {f : E → E} {f' : E →L[𝕜] E} {x : E}
    {n : ℕ} (hf : HasFDerivAt f^[n] f' x) (hx : f^[n] x = x) :
    HasFDerivAt f^[2 * n] (f' ∘L f') x := by
  rw [two_mul, Function.iterate_add]
  exact hf.comp_self_of_apply_eq hx

/-- **Iterates are differentiable along differentiable orbits.** If `f` is differentiable at the
first `n` points `f^[j] x`, `j < n`, of the orbit of `x`, then `f^[n]` is differentiable at `x`.
Unlike `DifferentiableAt.iterate`, the point `x` need not be fixed. -/
theorem differentiableAt_iterate {f : E → E} {x : E} :
    ∀ {n : ℕ}, (∀ j < n, DifferentiableAt 𝕜 f (f^[j] x)) → DifferentiableAt 𝕜 f^[n] x
  | 0, _ => differentiableAt_id
  | n + 1, h => by
    rw [Function.iterate_succ']
    exact (h n (by omega)).comp x (differentiableAt_iterate fun j hj ↦ h j (by omega))

/-- **Iterates are differentiable along a differentiable orbit.** If `f` is differentiable at every
point `f^[j] x` of the orbit of `x`, then every iterate `f^[k]` is differentiable at every point
`f^[i] x` of that orbit. -/
theorem differentiableAt_iterate_iterate_apply {f : E → E} {x : E}
    (h : ∀ j, DifferentiableAt 𝕜 f (f^[j] x)) (k i : ℕ) : DifferentiableAt 𝕜 f^[k] (f^[i] x) :=
  differentiableAt_iterate fun j _ ↦ by rw [← Function.iterate_add_apply]; exact h (j + i)

/-- **Criticality does not depend on the coordinates.** If `f` is differentiable at `φ b` and
the differential of `φ` at `b` is invertible, then `b` is a critical
point of `f ∘ φ` exactly when `φ b` is a critical point of `f`. -/
theorem fderiv_comp_eq_zero_iff_of_isInvertible {f : E → G} {φ : F → E} {b : F}
    (hf : DifferentiableAt 𝕜 f (φ b)) (hinv : (fderiv 𝕜 φ b).IsInvertible) :
    fderiv 𝕜 (f ∘ φ) b = 0 ↔ fderiv 𝕜 f (φ b) = 0 := by
  have hφ := differentiableAt_of_isInvertible_fderiv hinv
  obtain ⟨e, he⟩ := hinv
  -- The differential of `f ∘ φ` at `b` is that of `f` at `φ b` precomposed with the equivalence
  -- `e`, so one vanishes exactly when the other does.
  rw [fderiv_comp (x := b) hf hφ, ← he]
  exact ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff _ e

/-- **A coordinate change with a local right inverse keeps a differential nonzero.** If `T` is
differentiable at `c`, and `S` is differentiable at `T c` with `S (T c) = c` and `T ∘ S = id` near
`T c`, then a function `H` with nonzero differential at `T c` gives `H ∘ T` a nonzero differential
at `c`. Indeed `H = (H ∘ T) ∘ S` near `T c`. -/
theorem fderiv_comp_ne_zero_of_eventually_comp_eq_id {H : F → G} {T : E → F} {S : F → E} {c : E}
    (hT : DifferentiableAt 𝕜 T c) (hS : DifferentiableAt 𝕜 S (T c)) (hST : S (T c) = c)
    (hTS : (fun d ↦ T (S d)) =ᶠ[nhds (T c)] id) (hH : fderiv 𝕜 H (T c) ≠ 0) :
    fderiv 𝕜 (fun x ↦ H (T x)) c ≠ 0 := by
  have hHd : DifferentiableAt 𝕜 H (T c) := by
    by_contra h
    exact hH (fderiv_zero_of_not_differentiableAt h)
  have hHT : DifferentiableAt 𝕜 (fun x ↦ H (T x)) (S (T c)) := by
    rw [hST]
    exact hHd.comp c hT
  have hHS : H =ᶠ[nhds (T c)] fun d ↦ H (T (S d)) := hTS.mono fun d hd ↦ by
    simp only [hd, id]
  intro h0
  apply hH
  rw [hHS.fderiv_eq, fderiv_fun_comp (T c) hHT hS, hST, h0, ContinuousLinearMap.zero_comp]

/-- **Reparametrizing the values keeps the kernel.** If `g` is differentiable at `f x` with
injective differential there, the differential of `g ∘ f` at `x` has the same kernel as that of
`f`. -/
theorem ker_fderiv_comp_of_injective {g : F → G} {f : E → F} {x : E}
    (hg : DifferentiableAt 𝕜 g (f x)) (hD : Function.Injective (fderiv 𝕜 g (f x)))
    (hf : DifferentiableAt 𝕜 f x) : (fderiv 𝕜 (g ∘ f) x).ker = (fderiv 𝕜 f x).ker := by
  rw [fderiv_comp x hg hf]
  exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 hD)

/-- **A change of coordinates distorts the differential by a locally bounded factor.** If `g`
agrees near `x` with `f ∘ φ`, where `φ` is differentiable near `x` with derivative continuous at
`x`, and `f` is differentiable at `φ y` for `y` near `x`, then near `x` the differential of `g` at
`y` has norm at most a fixed multiple of that of `f` at `φ y`. -/
theorem exists_norm_fderiv_comp_le_mul_norm_fderiv {f : E → G} {φ : F → E} {g : F → G} {x : F}
    (hg : g =ᶠ[nhds x] f ∘ φ) (hφ : ∀ᶠ y in nhds x, DifferentiableAt 𝕜 φ y)
    (hφ' : ContinuousAt (fderiv 𝕜 φ) x) (hf : ∀ᶠ y in nhds x, DifferentiableAt 𝕜 f (φ y)) :
    ∃ K > 0, ∀ᶠ y in nhds x, ‖fderiv 𝕜 g y‖ ≤ K * ‖fderiv 𝕜 f (φ y)‖ := by
  refine ⟨‖fderiv 𝕜 φ x‖ + 1, by positivity, ?_⟩
  filter_upwards [hg.eventuallyEq_nhds, hφ, hf,
    hφ'.norm.eventually (eventually_le_nhds (lt_add_one _))] with y hgy hφy hfy hKy
  rw [hgy.fderiv_eq, fderiv_comp y hfy hφy]
  calc ‖fderiv 𝕜 f (φ y) ∘L fderiv 𝕜 φ y‖ ≤ ‖fderiv 𝕜 f (φ y)‖ * ‖fderiv 𝕜 φ y‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖fderiv 𝕜 φ x‖ + 1) * ‖fderiv 𝕜 f (φ y)‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hKy (norm_nonneg _)

/-- **A submersive change of coordinates distorts the differential by a locally bounded factor.**
If `g` agrees near `x` with `f ∘ φ`, where `φ` is differentiable near `x` with derivative continuous
at `x` and having a continuous right inverse `R` there, then near `x` the differential of `f` at
`φ y` has norm at most a fixed multiple of that of `g` at `y`. No differentiability of `f` is
needed: where `f` is not differentiable at `φ y`, its differential there is `0`. This is the
reverse of `TauCeti.exists_norm_fderiv_comp_le_mul_norm_fderiv`. -/
theorem exists_norm_fderiv_le_mul_norm_fderiv_comp {f : E → G} {φ : F → E} {g : F → G} {x : F}
    {R : E →L[𝕜] F} (hg : g =ᶠ[nhds x] f ∘ φ) (hφ : ∀ᶠ y in nhds x, DifferentiableAt 𝕜 φ y)
    (hφ' : ContinuousAt (fderiv 𝕜 φ) x) (hR : fderiv 𝕜 φ x ∘L R = .id 𝕜 E) :
    ∃ K > 0, ∀ᶠ y in nhds x, ‖fderiv 𝕜 f (φ y)‖ ≤ K * ‖fderiv 𝕜 g y‖ := by
  refine ⟨2 * ‖R‖ + 1, by positivity, ?_⟩
  -- Near `x`, `fderiv 𝕜 φ y` stays within `1 / (2 ‖R‖)` of `fderiv 𝕜 φ x`.
  have hδ : ∀ᶠ y in nhds x, ‖fderiv 𝕜 φ y - fderiv 𝕜 φ x‖ * ‖R‖ ≤ 1 / 2 := by
    have h : Filter.Tendsto (fun y ↦ ‖fderiv 𝕜 φ y - fderiv 𝕜 φ x‖ * ‖R‖) (nhds x) (nhds 0) := by
      simpa using ((hφ'.sub (continuousAt_const (y := fderiv 𝕜 φ x))).norm.tendsto.mul_const ‖R‖)
    exact h.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hg.eventuallyEq_nhds, hφ, hδ] with y hgy hφy hδy
  by_cases hfy : DifferentiableAt 𝕜 f (φ y)
  swap
  · rw [fderiv_zero_of_not_differentiableAt hfy, norm_zero]
    positivity
  rw [hgy.fderiv_eq, fderiv_comp y hfy hφy]
  -- Write `A = fderiv 𝕜 f (φ y)` and `L = fderiv 𝕜 φ y`. Then `A = (A ∘ L - A ∘ (L - L₀)) ∘ R`
  -- with `L₀ = fderiv 𝕜 φ x`, so `‖A‖ ≤ (‖A ∘ L‖ + ‖A‖ / (2 ‖R‖)) ‖R‖`.
  set A := fderiv 𝕜 f (φ y)
  set L := fderiv 𝕜 φ y
  have hA : A = (A ∘L L - A ∘L (L - fderiv 𝕜 φ x)) ∘L R := by
    rw [ContinuousLinearMap.comp_sub, sub_sub_cancel, ContinuousLinearMap.comp_assoc, hR,
      ContinuousLinearMap.comp_id]
  have h₁ : ‖A‖ ≤ (‖A ∘L L‖ + ‖A‖ * ‖L - fderiv 𝕜 φ x‖) * ‖R‖ := by
    conv_lhs => rw [hA]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg R))
    linarith [ContinuousLinearMap.opNorm_comp_le A (L - fderiv 𝕜 φ x)]
  nlinarith [norm_nonneg A, norm_nonneg R, norm_nonneg (A ∘L L)]

/-- **Critical points correspond under a submersive change of coordinates.** If `g` agrees near `x`
with `f ∘ φ`, where `φ` is differentiable near `x` with derivative continuous at `x` and having a
continuous right inverse `R` there, and `f` is differentiable near `φ x`, then near `x` the point
`y` is a critical point of `g` exactly when `φ y` is a critical point of `f`. -/
theorem eventually_fderiv_eq_zero_iff_of_eventuallyEq_comp {f : E → G} {φ : F → E} {g : F → G}
    {x : F} {R : E →L[𝕜] F} (hg : g =ᶠ[nhds x] f ∘ φ) (hφ : ∀ᶠ y in nhds x, DifferentiableAt 𝕜 φ y)
    (hφ' : ContinuousAt (fderiv 𝕜 φ) x) (hR : fderiv 𝕜 φ x ∘L R = .id 𝕜 E)
    (hf : ∀ᶠ y in nhds (φ x), DifferentiableAt 𝕜 f y) :
    ∀ᶠ y in nhds x, fderiv 𝕜 g y = 0 ↔ fderiv 𝕜 f (φ y) = 0 := by
  obtain ⟨K, -, hK⟩ := exists_norm_fderiv_le_mul_norm_fderiv_comp hg hφ hφ' hR
  have hφx : ContinuousAt φ x := hφ.self_of_nhds.continuousAt
  filter_upwards [hK, hg.eventuallyEq_nhds, hφ, hφx.eventually hf] with y hKy hgy hφy hfy
  have hcomp : fderiv 𝕜 g y = fderiv 𝕜 f (φ y) ∘L fderiv 𝕜 φ y := by
    rw [hgy.fderiv_eq, fderiv_comp y hfy hφy]
  refine ⟨fun h ↦ norm_le_zero_iff.1 ?_, fun h ↦ by rw [hcomp, h, ContinuousLinearMap.zero_comp]⟩
  simpa [h] using hKy

/-- Precomposing a function between real normed spaces with scalar multiplication scales the
norm of its Fréchet derivative by the absolute value of the scalar. -/
theorem norm_fderiv_comp_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (a : ℝ) (x : E) :
    ‖fderiv ℝ (fun y ↦ f (a • y)) x‖ = |a| * ‖fderiv ℝ f (a • x)‖ := by
  rw [_root_.fderiv_comp_smul a, norm_smul, Real.norm_eq_abs]

/-- Precomposing two functions between real normed spaces with the same scalar multiplication
scales the distance between their Fréchet derivatives, at any two points, by the absolute value of
the scalar. -/
theorem norm_fderiv_comp_smul_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E → F) (a : ℝ) (x y : E) :
    ‖fderiv ℝ (fun z ↦ f (a • z)) x - fderiv ℝ (fun z ↦ g (a • z)) y‖ =
      |a| * ‖fderiv ℝ f (a • x) - fderiv ℝ g (a • y)‖ := by
  rw [_root_.fderiv_comp_smul, _root_.fderiv_comp_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]

/-- **The chain rule for an affine change of variables.** `fderiv 𝕜` of `w ↦ f (c + a • w)` at
`w` is `a` times `fderiv 𝕜 f (c + a • w)`. Like `fderiv_comp_smul`, this holds for every `f`: if
`f` is not differentiable at `c + a • w`, both sides are `0`. -/
theorem fderiv_comp_add_smul (f : E → F) (c : E) (a : 𝕜) (w : E) :
    fderiv 𝕜 (fun w ↦ f (c + a • w)) w = a • fderiv 𝕜 f (c + a • w) := by
  rw [_root_.fderiv_comp_smul (f := fun y ↦ f (c + y)), fderiv_comp_add_left]

/-- **The chain rule for an affine change of variables within a set.** If `w ↦ c + a • w` maps
`s` into `t`, `s` has unique derivatives at `w` and `f` is differentiable within `t` at
`c + a • w`, then the derivative within `s` of `w ↦ f (c + a • w)` at `w` is `a` times the
derivative within `t` of `f` at `c + a • w`. -/
theorem fderivWithin_comp_add_smul {f : E → F} {s t : Set E} {c : E} {a : 𝕜} {w : E}
    (hf : DifferentiableWithinAt 𝕜 f t (c + a • w)) (hs : Set.MapsTo (fun w ↦ c + a • w) s t)
    (hw : UniqueDiffWithinAt 𝕜 s w) :
    fderivWithin 𝕜 (fun w ↦ f (c + a • w)) s w = a • fderivWithin 𝕜 f t (c + a • w) := by
  have hg : HasFDerivAt (fun w : E ↦ c + a • w) (a • ContinuousLinearMap.id 𝕜 E) w :=
    ((hasFDerivAt_id w).const_smul a).const_add c
  refine (fderivWithin_comp w hf hg.differentiableAt.differentiableWithinAt hs hw).trans ?_
  rw [hg.hasFDerivWithinAt.fderivWithin hw, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id]

/-- The derivative of the reflection `w ↦ f (-w)` at `z` is minus the derivative of `f` at `-z`.
Like `fderiv_comp_smul`, this holds for every `f`. -/
theorem fderiv_comp_neg (f : E → F) (z : E) :
    fderiv 𝕜 (fun w ↦ f (-w)) z = -fderiv 𝕜 f (-z) := by
  simpa only [neg_one_smul] using _root_.fderiv_comp_smul (f := f) (x := z) (-1 : 𝕜)

/-- **The chain rule for precomposition with a scalar multiplication.** Let `𝕜'` be a division
semiring and `E` a `𝕜'`-module such that multiplication `w ↦ c • w` by each fixed scalar `c : 𝕜'`
is continuous and commutes with the action of `𝕜`. Then `fderiv 𝕜 (fun w ↦ f (c • w)) x` sends `v`
to `fderiv 𝕜 f (c • x) (c • v)`. Multiplication by `c` is `𝕜`-linear and, unless `c = 0`,
invertible, so this holds for every `f`, with no norm or additive inverses on `𝕜'`: if `f` is not
differentiable at `c • x`, both sides are `0`, the value of `fderiv` at points of
nondifferentiability. When `𝕜' = 𝕜` and the action is the given normed-space action, this is the
pointwise form of `fderiv_comp_smul`; for `𝕜 = ℝ` and `𝕜' = ℂ` it computes the real `fderiv` of
`w ↦ f (c * w)` on `ℂ`, and for `𝕜' = ℝ≥0` it covers nonnegative dilations. -/
theorem fderiv_comp_smul_apply {𝕜' : Type*} [DivisionSemiring 𝕜'] [Module 𝕜' E]
    [ContinuousConstSMul 𝕜' E] [SMulCommClass 𝕜' 𝕜 E] (f : E → F) (c : 𝕜') (x v : E) :
    fderiv 𝕜 (fun w ↦ f (c • w)) x v = fderiv 𝕜 f (c • x) (c • v) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have h := (ContinuousLinearEquiv.smulLeft (R₁ := 𝕜) (Units.mk0 c hc)).comp_right_fderiv
      (f := f) (x := x)
    simpa [Function.comp_def] using DFunLike.congr_fun h v

section CompInv

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']

/-- The derivative of `w ↦ u w⁻¹` at `w ≠ 0` is the derivative of `u` at `w⁻¹` precomposed with
multiplication by `-(w ^ 2)⁻¹`. -/
theorem fderiv_comp_inv_apply {u : 𝕜' → F} {w : 𝕜'} (hw : w ≠ 0) (h : 𝕜') :
    fderiv 𝕜 (fun w ↦ u w⁻¹) w h = fderiv 𝕜 u w⁻¹ (-(w ^ 2)⁻¹ * h) := by
  by_cases hu : DifferentiableAt 𝕜 u w⁻¹
  · have hinv : HasFDerivAt (fun w : 𝕜' ↦ w⁻¹)
        ((ContinuousLinearMap.smulRight (1 : 𝕜' →L[𝕜'] 𝕜') (-(w ^ 2)⁻¹)).restrictScalars 𝕜) w :=
      (hasDerivAt_inv hw).hasFDerivAt.restrictScalars 𝕜
    have hv : HasFDerivAt (fun w ↦ u w⁻¹) ((fderiv 𝕜 u w⁻¹).comp
        ((ContinuousLinearMap.smulRight (1 : 𝕜' →L[𝕜'] 𝕜') (-(w ^ 2)⁻¹)).restrictScalars 𝕜)) w :=
      hu.hasFDerivAt.comp w hinv
    rw [hv.fderiv]
    simp [mul_comm]
  · -- `u` is `w ↦ u w⁻¹` precomposed with the inversion, so neither map is differentiable.
    have hv : ¬DifferentiableAt 𝕜 (fun w ↦ u w⁻¹) w := fun hv ↦ hu <| by
      have hinv : DifferentiableAt 𝕜 (fun w : 𝕜' ↦ w⁻¹) w⁻¹ :=
        ((hasDerivAt_inv (inv_ne_zero hw)).hasFDerivAt.restrictScalars 𝕜).differentiableAt
      rw [← inv_inv w] at hv
      simpa [Function.comp_def] using hv.comp w⁻¹ hinv
    simp [fderiv_zero_of_not_differentiableAt hu, fderiv_zero_of_not_differentiableAt hv]

/-- The operator norm of the derivative of `w ↦ u w⁻¹` at `w ≠ 0` is that of the derivative of `u`
at `w⁻¹`, divided by `‖w‖ ^ 2`: the derivative of the inversion multiplies every vector by
`-(w ^ 2)⁻¹`, which scales all norms by the same factor. -/
theorem norm_fderiv_comp_inv {u : 𝕜' → F} {w : 𝕜'} (hw : w ≠ 0) :
    ‖fderiv 𝕜 (fun w ↦ u w⁻¹) w‖ = ‖fderiv 𝕜 u w⁻¹‖ / ‖w‖ ^ 2 := by
  have hc0 : -(w ^ 2)⁻¹ ≠ 0 := by simp [hw]
  have hc : ‖-(w ^ 2)⁻¹‖ = (‖w‖ ^ 2)⁻¹ := by rw [norm_neg, norm_inv, norm_pow]
  rw [div_eq_mul_inv, ← hc]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_) ?_
  · rw [fderiv_comp_inv_apply hw, mul_assoc, ← norm_mul]
    exact (fderiv 𝕜 u w⁻¹).le_opNorm _
  · -- Every value of `fderiv u w⁻¹` is a value of the derivative of `w ↦ u w⁻¹`.
    have hle : ‖fderiv 𝕜 u w⁻¹‖ ≤ ‖fderiv 𝕜 (fun w ↦ u w⁻¹) w‖ * ‖-(w ^ 2)⁻¹‖⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
      have h' := fderiv_comp_inv_apply (𝕜 := 𝕜) (u := u) hw ((-(w ^ 2)⁻¹)⁻¹ * h)
      rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul] at h'
      rw [← h', mul_assoc, ← norm_inv, ← norm_mul]
      exact (fderiv 𝕜 (fun w ↦ u w⁻¹) w).le_opNorm _
    calc ‖fderiv 𝕜 u w⁻¹‖ * ‖-(w ^ 2)⁻¹‖
        ≤ ‖fderiv 𝕜 (fun w ↦ u w⁻¹) w‖ * ‖-(w ^ 2)⁻¹‖⁻¹ * ‖-(w ^ 2)⁻¹‖ := by gcongr
      _ = ‖fderiv 𝕜 (fun w ↦ u w⁻¹) w‖ := by field_simp

end CompInv

section CompRight

variable {E F G : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- For a continuous linear map `g` with a continuous linear right inverse `s`, where the domain
of `g` is a topological additive group, if `h ∘ g` has derivative `D` at `x`, then `h` has
derivative `D ∘ s` at `g x`. -/
theorem _root_.ContinuousLinearMap.hasFDerivAt_of_comp_right_of_rightInverse (g : G →L[𝕜] E)
    (s : E →L[𝕜] G) (hgs : Function.RightInverse s g) {h : E → F} {D : G →L[𝕜] F} {x : G}
    (hD : HasFDerivAt (h ∘ g) D x) : HasFDerivAt h (D.comp s) (g x) := by
  -- Compose with the affine section `u ↦ s u + (x - s (g x))` of `g`, which sends `g x` to `x`.
  have hc : HasFDerivAt (fun y ↦ (h ∘ g) (y + (x - s (g x)))) D (s (g x)) :=
    (hasFDerivAt_comp_add_right _).mpr (by simpa using hD)
  simpa [Function.comp_def, hgs _] using hc.comp_continuousLinearMap s (g x)

/-- For a continuous linear map `g` with a continuous linear right inverse `s`, where the domain
of `g` is a topological additive group, `h ∘ g` has derivative `h' ∘ g` at `x` exactly when `h` has
derivative `h'` at `g x`. -/
theorem _root_.ContinuousLinearMap.hasFDerivAt_comp_right_iff_of_rightInverse (g : G →L[𝕜] E)
    (s : E →L[𝕜] G) (hgs : Function.RightInverse s g) {h : E → F} {h' : E →L[𝕜] F} {x : G} :
    HasFDerivAt (h ∘ g) (h'.comp g) x ↔ HasFDerivAt h h' (g x) := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ hd.comp_continuousLinearMap g x⟩
  have he : (h'.comp g).comp s = h' := by
    ext v
    simp [hgs _]
  exact he ▸ g.hasFDerivAt_of_comp_right_of_rightInverse s hgs hd

/-- For a continuous linear map `g` with a continuous linear right inverse `s`, where the domain
of `g` is a topological additive group, `h ∘ g` is differentiable at `x` exactly when `h` is
differentiable at `g x`. -/
theorem _root_.ContinuousLinearMap.differentiableAt_comp_right_iff_of_rightInverse (g : G →L[𝕜] E)
    (s : E →L[𝕜] G) (hgs : Function.RightInverse s g) {h : E → F} {x : G} :
    DifferentiableAt 𝕜 (h ∘ g) x ↔ DifferentiableAt 𝕜 h (g x) :=
  ⟨fun hd ↦ (g.hasFDerivAt_of_comp_right_of_rightInverse s hgs hd.hasFDerivAt).differentiableAt,
    fun hd ↦ hd.comp_continuousLinearMap g x⟩

/-- For a continuous linear map `g` with a continuous linear right inverse `s`, the derivative of
`h ∘ g` at `x` is the derivative of `h` at `g x` composed with `g`, for every `h` (no
differentiability assumption). The domain of `g` is a topological vector space, and `h` takes
values in a Hausdorff topological vector space. -/
theorem _root_.ContinuousLinearMap.fderiv_comp_right_of_rightInverse [ContinuousSMul 𝕜 G]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [T2Space F] (g : G →L[𝕜] E) (s : E →L[𝕜] G)
    (hgs : Function.RightInverse s g) (h : E → F) (x : G) :
    fderiv 𝕜 (h ∘ g) x = (fderiv 𝕜 h (g x)).comp g := by
  by_cases hd : DifferentiableAt 𝕜 h (g x)
  · exact (hd.hasFDerivAt.comp_continuousLinearMap g x).fderiv
  · have hnd := mt (g.differentiableAt_comp_right_iff_of_rightInverse s hgs).mp hd
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
    simp

end CompRight

section TravellingWave

/-- The derivative of a left-moving wave `(t, x) ↦ A (x + t)` along `v` is
`(v₁ + v₂) A'(x + t)`, for every `A`: if `A` is not differentiable at `x + t`, both sides are
`0`. -/
theorem fderiv_uncurry_comp_add_apply (A : 𝕜 → F) (t x : 𝕜) (v : 𝕜 × 𝕜) :
    fderiv 𝕜 (Function.uncurry fun s y ↦ A (y + s)) (t, x) v = (v.1 + v.2) • deriv A (x + t) := by
  have h := (ContinuousLinearMap.snd 𝕜 𝕜 𝕜 + .fst 𝕜 𝕜 𝕜).fderiv_comp_right_of_rightInverse
    (.inr 𝕜 𝕜 𝕜) (fun _ ↦ by simp) A (t, x)
  have hfun : (Function.uncurry fun s y ↦ A (y + s)) = A ∘ ⇑(ContinuousLinearMap.snd 𝕜 𝕜 𝕜 +
      .fst 𝕜 𝕜 𝕜) := by
    ext ⟨s, y⟩; simp
  rw [hfun, h]
  simp [fderiv_eq_smul_deriv, add_smul, add_comm]

/-- The derivative of a right-moving wave `(t, x) ↦ A (x - t)` along `v` is
`(v₂ - v₁) A'(x - t)`, for every `A`: if `A` is not differentiable at `x - t`, both sides are
`0`. -/
theorem fderiv_uncurry_comp_sub_apply (A : 𝕜 → F) (t x : 𝕜) (v : 𝕜 × 𝕜) :
    fderiv 𝕜 (Function.uncurry fun s y ↦ A (y - s)) (t, x) v = (v.2 - v.1) • deriv A (x - t) := by
  have h := (ContinuousLinearMap.snd 𝕜 𝕜 𝕜 - .fst 𝕜 𝕜 𝕜).fderiv_comp_right_of_rightInverse
    (.inr 𝕜 𝕜 𝕜) (fun _ ↦ by simp) A (t, x)
  have hfun : (Function.uncurry fun s y ↦ A (y - s)) = A ∘ ⇑(ContinuousLinearMap.snd 𝕜 𝕜 𝕜 -
      .fst 𝕜 𝕜 𝕜) := by
    ext ⟨s, y⟩; simp
  rw [hfun, h]
  simp [fderiv_eq_smul_deriv, sub_smul]

end TravellingWave

section SurjectiveComp

variable {E F G : Type*}
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [ContinuousAdd G] [ContinuousSMul 𝕜 G]
  [T2Space G]

/-- If `g ∘ f` has surjective derivative at `x`, then `g` has surjective derivative at `f x`. -/
theorem _root_.DifferentiableAt.surjective_fderiv_of_comp {g : F → G} {f : E → F} {x : E}
    (hg : DifferentiableAt 𝕜 g (f x)) (hf : DifferentiableAt 𝕜 f x)
    (h : Function.Surjective (fderiv 𝕜 (g ∘ f) x)) : Function.Surjective (fderiv 𝕜 g (f x)) := by
  rw [(hg.hasFDerivAt.comp x hf.hasFDerivAt).fderiv, ContinuousLinearMap.coe_comp] at h
  exact h.of_comp

end SurjectiveComp

/-- For a continuous linear map `Φ` with a continuous linear left inverse `Ψ`, the derivative of
`Φ ∘ k` at `y` is `Φ` composed with the derivative of `k` at `y`, for every `k` (no
differentiability assumption). -/
theorem _root_.ContinuousLinearMap.fderiv_comp_left_of_leftInverse {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Φ : E →L[𝕜] F) (Ψ : F →L[𝕜] E) (hΨΦ : Function.LeftInverse Ψ Φ) (k : X → E) (y : X) :
    fderiv 𝕜 (Φ ∘ k) y = Φ.comp (fderiv 𝕜 k y) := by
  by_cases hd : DifferentiableAt 𝕜 k y
  · rw [fderiv_comp y Φ.differentiableAt hd, Φ.fderiv]
  · have hnd : ¬ DifferentiableAt 𝕜 (Φ ∘ k) y := fun hd' ↦ hd (by
      have : k = Ψ ∘ (Φ ∘ k) := by
        funext u
        simp [hΨΦ _]
      rw [this]
      exact Ψ.differentiableAt.comp y hd')
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
    simp

/-- For a continuous linear map `Φ` that is an embedding, `Φ ∘ k` has derivative `Φ ∘ k'` at `y`
exactly when `k` has derivative `k'` at `y`. -/
theorem _root_.ContinuousLinearMap.hasFDerivAt_comp_left_iff_of_isEmbedding {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (Φ : E →L[𝕜] F) (hΦ : Topology.IsEmbedding Φ)
    {k : X → E} {k' : X →L[𝕜] E} {y : X} :
    HasFDerivAt (Φ ∘ k) (Φ.comp k') y ↔ HasFDerivAt k k' y :=
  ⟨fun h ↦ HasFDerivAt.of_comp_of_isEmbedding (hΦ.isInducing.continuousAt_iff.mpr h.continuousAt)
    Φ.hasFDerivAt hΦ h .rfl, fun h ↦ Φ.hasFDerivAt.comp y h⟩

/-- For a continuous linear map `Φ` with a continuous linear left inverse `Ψ`, every derivative
`D` of `Φ ∘ k` takes values in the range of `Φ`: it is `Φ` composed with the derivative `Ψ ∘ D`
of `k`. -/
theorem _root_.ContinuousLinearMap.comp_comp_eq_of_hasFDerivAt_comp_left {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Φ : E →L[𝕜] F) (Ψ : F →L[𝕜] E) (hΨΦ : Function.LeftInverse Ψ Φ) {k : X → E}
    {D : X →L[𝕜] F} {y : X} (hD : HasFDerivAt (Φ ∘ k) D y) : Φ.comp (Ψ.comp D) = D := by
  rw [← hD.fderiv, Φ.fderiv_comp_left_of_leftInverse Ψ hΨΦ k y]
  ext v
  simp [hΨΦ _]

end TauCeti

namespace ContinuousLinearMap

open Function
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁]
  [NormedAddCommGroup G₂] [NormedSpace 𝕜 G₂]

/-- A critical point of a map yields a critical point of its slice along a level set of a
functional `φ`. Precisely, let `(φ, ρ)` be jointly injective on `F`, let `γ` parametrize a family of
points along which `φ ∘ f` is locally constant, and let `φ ∘ Df` be nonzero at `γ z`. If
`ρ ∘ f ∘ γ` has surjective derivative at `z`, then `Df` is surjective at `γ z`; equivalently, if
`γ z` is critical for `f`, then `z` is critical for the slice `ρ ∘ f ∘ γ`. -/
theorem surjective_fderiv_of_surjective_fderiv_comp {f : E → F} {γ : G₁ → E} {z : G₁} {c : 𝕜}
    (φ : F →L[𝕜] 𝕜) (ρ : F →L[𝕜] G₂) (hφρ : Injective fun w ↦ (φ w, ρ w))
    (hγ : DifferentiableAt 𝕜 γ z) (hf : DifferentiableAt 𝕜 f (γ z))
    (hconst : (fun w ↦ φ (f (γ w))) =ᶠ[𝓝 z] fun _ ↦ c)
    (hne : ∃ v, φ (fderiv 𝕜 f (γ z) v) ≠ 0)
    (hs : Surjective (fderiv 𝕜 (fun w ↦ ρ (f (γ w))) z)) : Surjective (fderiv 𝕜 f (γ z)) := by
  set T : G₁ →L[𝕜] E := fderiv 𝕜 γ z
  set A : E →L[𝕜] F := fderiv 𝕜 f (γ z)
  have hT : HasFDerivAt γ T z := hγ.hasFDerivAt
  have hA : HasFDerivAt f A (γ z) := hf.hasFDerivAt
  have hGd : HasFDerivAt (fun w ↦ ρ (f (γ w))) (ρ.comp (A.comp T)) z :=
    ρ.hasFDerivAt.comp z (hA.comp z hT)
  have hzero : ∀ w : G₁, φ (A (T w)) = 0 := by
    have hd : HasFDerivAt (fun w ↦ φ (f (γ w))) (φ.comp (A.comp T)) z :=
      φ.hasFDerivAt.comp z (hA.comp z hT)
    have hzero' : φ.comp (A.comp T) = 0 :=
      (hd.congr_of_eventuallyEq hconst.symm).unique (hasFDerivAt_const c z)
    intro w
    simpa using congrArg (fun B : G₁ →L[𝕜] 𝕜 ↦ B w) hzero'
  have hker : ∀ y, φ y = 0 → ∃ u, A u = y := by
    intro y hy
    obtain ⟨w, hw⟩ := hs (ρ y)
    rw [hGd.fderiv] at hw
    refine ⟨T w, hφρ ?_⟩
    exact Prod.ext (by simp only [hzero w, hy]) hw
  obtain ⟨v, hv⟩ := hne
  intro w
  obtain ⟨u, hu⟩ := hker (w - (φ w / φ (A v)) • A v) (by simp [div_mul_cancel₀ _ hv])
  refine ⟨u + (φ w / φ (A v)) • v, ?_⟩
  rw [map_add, map_smul, hu]
  abel

end ContinuousLinearMap
