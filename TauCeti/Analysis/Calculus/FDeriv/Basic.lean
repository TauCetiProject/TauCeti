/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Differentiability criteria

The derivative `fderiv 𝕜 f` is totalized: it is `0` where `f` is not differentiable. So a
nonzero derivative certifies differentiability, as `differentiableAt_of_deriv_ne_zero` does for
functions of one variable. Likewise, two differentiable independent linear combinations of two
scalar functions recover both functions as differentiable.

## Main results

* `TauCeti.differentiableAt_of_fderiv_ne_zero`: a function is differentiable wherever its
  derivative does not vanish.
* `TauCeti.differentiableAt_of_fderiv_surjective`: a function is differentiable wherever its
  derivative is surjective.
* `ContinuousLinearMap.surjective_fderiv_of_surjective`: a surjective continuous linear map has
  surjective derivative at every point, so it is a submersion.
* `TauCeti.differentiableAt_and_of_differentiableAt_comb`: if two combinations `a F + b G` and
  `c F + d G` with `a d - b c ≠ 0` are differentiable at a point, so are `F` and `G`.
* `Asymptotics.IsBigO.hasFDerivWithinAt_zero`, `Asymptotics.IsBigO.hasFDerivAt_zero`: a function
  dominated near a point by a function with zero value and zero derivative there has zero
  derivative there as well.
* `TauCeti.hasFDerivWithinAt_zero_of_isLittleO`: a function which vanishes on `s ∩ A` and is
  `o(y - x)` along `s \ A` at a point `x` of `s` has zero derivative at `x` within `s`.
* `HasFDerivWithinAt.congr_of_isLittleO_sub`: a function which agrees to first order at a point with
  a differentiable function has the same derivative there.
* `LipschitzWith.eNorm_fderiv_le`: a `C`-Lipschitz function has derivative of extended norm at
  most `C`, restating Mathlib's `norm_fderiv_le_of_lipschitz` for the extended norm.
* `TauCeti.norm_fderiv_le_of_forall_norm_sub_le`: a bound `‖f (x + h) - f x‖ ≤ ‖h‖ K` for all
  small `h` bounds the derivative of `f` at `x` by `K`.
* `ContinuousAt.eventually_differentiableAt_of_isInvertible_fderiv`: a function whose derivative
  is continuous and invertible at a point is differentiable near that point.
* `TauCeti.fderiv_eq_of_eqOn`: two functions differentiable at a point of a set with unique
  derivatives there, and agreeing on that set, have the same derivative at that point.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*}

section Topological

variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {x : E}

/-- A function is differentiable wherever its totalized derivative does not vanish. -/
theorem differentiableAt_of_fderiv_ne_zero (h : fderiv 𝕜 f x ≠ 0) : DifferentiableAt 𝕜 f x := by
  by_contra hnd
  exact h (fderiv_zero_of_not_differentiableAt hnd)

/-- A function is differentiable wherever its totalized derivative is surjective. -/
theorem differentiableAt_of_fderiv_surjective (h : Function.Surjective (fderiv 𝕜 f x)) :
    DifferentiableAt 𝕜 f x := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · exact Subsingleton.elim (fun _ ↦ f x) f ▸ differentiableAt_const (f x)
  contrapose h
  rw [fderiv_zero_of_not_differentiableAt h]
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  exact fun hs ↦ hv (by simpa using (hs v).choose_spec.symm)

end Topological

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x : E}

/-- If two combinations `a F + b G` and `c F + d G` with `a d - b c ≠ 0` are differentiable at a
point, then so are `F` and `G`: they are recovered by inverting the coefficient matrix. -/
theorem differentiableAt_and_of_differentiableAt_comb {F G : E → 𝕜} {a b c d : 𝕜}
    (hdet : a * d - b * c ≠ 0) (hA : DifferentiableAt 𝕜 (fun y ↦ a * F y + b * G y) x)
    (hB : DifferentiableAt 𝕜 (fun y ↦ c * F y + d * G y) x) :
    DifferentiableAt 𝕜 F x ∧ DifferentiableAt 𝕜 G x := by
  have hi : (a * d - b * c) * (a * d - b * c)⁻¹ = 1 := mul_inv_cancel₀ hdet
  constructor
  · have : F = fun y ↦ (d / (a * d - b * c)) * (a * F y + b * G y) +
        (-b / (a * d - b * c)) * (c * F y + d * G y) := by
      funext y
      simp only [div_eq_mul_inv]
      linear_combination (-(F y)) * hi
    rw [this]
    exact (hA.const_mul _).add (hB.const_mul _)
  · have : G = fun y ↦ (-c / (a * d - b * c)) * (a * F y + b * G y) +
        (a / (a * d - b * c)) * (c * F y + d * G y) := by
      funext y
      simp only [div_eq_mul_inv]
      linear_combination (-(G y)) * hi
    rw [this]
    exact (hA.const_mul _).add (hB.const_mul _)

/-- A bound `‖f (x + h) - f x‖ ≤ ‖h‖ K` for all `‖h‖ ≤ δ`, with `δ > 0`, bounds the derivative of
`f` at `x` by `K`. -/
theorem norm_fderiv_le_of_forall_norm_sub_le {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {f : E → G} {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hf : ∀ h : E, ‖h‖ ≤ δ → ‖f (x + h) - f x‖ ≤ ‖h‖ * K) : ‖fderiv 𝕜 f x‖ ≤ K := by
  refine norm_fderiv_le_of_lip' 𝕜 hK ?_
  filter_upwards [Metric.ball_mem_nhds x hδ] with z hz
  have := hf (z - x) (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hz).le)
  rw [add_sub_cancel] at this
  linarith

/-- Two functions differentiable at a point `x ∈ s`, where `s` has unique derivatives, and agreeing
on `s` have the same derivative at `x`. Unlike `Filter.EventuallyEq.fderiv_eq`, the functions need
only agree on `s`, not on a neighbourhood of `x`. -/
theorem fderiv_eq_of_eqOn {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f g : E → G}
    {s : Set E} (hs : UniqueDiffWithinAt 𝕜 s x) (hx : x ∈ s) (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x) (hfg : Set.EqOn f g s) : fderiv 𝕜 f x = fderiv 𝕜 g x := by
  rw [← hf.fderivWithin hs, fderivWithin_congr' hfg hx, hg.fderivWithin hs]

end TauCeti

section Domination

open scoped Topology

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : E → F} {g : E → G} {s : Set E} {x : E}

/-- **Domination preserves zero first jets.** If `f = O(g)` near `x` within a set `s` containing
`x`, and `g` has value `0` and derivative `0` at `x` within `s`, then `f` has derivative `0` at `x`
within `s`. -/
theorem Asymptotics.IsBigO.hasFDerivWithinAt_zero (h : f =O[𝓝[s] x] g)
    (hg : HasFDerivWithinAt g (0 : E →L[𝕜] G) s x) (hgx : g x = 0) (hx : x ∈ s) :
    HasFDerivWithinAt f (0 : E →L[𝕜] F) s x := by
  have hfx : f x = 0 := by
    obtain ⟨C, hC⟩ := h.bound
    simpa [hgx] using hC.self_of_nhdsWithin hx
  rw [hasFDerivWithinAt_iff_isLittleO] at hg ⊢
  simp only [hfx, hgx, sub_zero, zero_apply] at hg ⊢
  exact h.trans_isLittleO hg

/-- **Domination preserves zero first jets.** If `f = O(g)` near `x`, and `g` has value `0` and
derivative `0` at `x`, then `f` has derivative `0` at `x`. -/
theorem Asymptotics.IsBigO.hasFDerivAt_zero (h : f =O[𝓝 x] g)
    (hg : HasFDerivAt g (0 : E →L[𝕜] G) x) (hgx : g x = 0) : HasFDerivAt f (0 : E →L[𝕜] F) x := by
  rw [← hasFDerivWithinAt_univ] at hg ⊢
  exact (nhdsWithin_univ x ▸ h).hasFDerivWithinAt_zero hg hgx (Set.mem_univ x)

open Asymptotics Filter in
/-- A map vanishing on `s ∩ A` which is `o(y - x)` along `s \ A` at a point `x` of `s` has
derivative zero at `x` within `s`. -/
theorem TauCeti.hasFDerivWithinAt_zero_of_isLittleO {A : Set E} (hx : x ∈ s)
    (h0 : ∀ y ∈ s ∩ A, f y = 0) (hf : f =o[𝓝[s \ A] x] fun y ↦ y - x) :
    HasFDerivWithinAt f (0 : E →L[𝕜] F) s x := by
  have hs : f =o[𝓝[s] x] fun y ↦ y - x := by
    rw [← Set.inter_union_sdiff s A, nhdsWithin_union]
    refine ((isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl).sup hf
    filter_upwards [self_mem_nhdsWithin] with y hy using (h0 y hy).symm
  have hfx : f x = 0 := hs.isBigO.eq_zero_imp.self_of_nhdsWithin hx (sub_self x)
  simpa [hasFDerivWithinAt_iff_isLittleO, hfx] using hs

open Asymptotics in
/-- A function `f₁` which agrees with `f` up to `o(y - x)` at `x` within `s`, and has the same value
at `x`, has the same derivative as `f` at `x` within `s`. If `x ∈ s`, the equality of the values
follows from the first condition by `Asymptotics.eq_of_isLittleO_sub`. -/
theorem HasFDerivWithinAt.congr_of_isLittleO_sub {f₁ : E → F} {f' : E →L[𝕜] F}
    (hf : HasFDerivWithinAt f f' s x) (h : (fun y ↦ f y - f₁ y) =o[𝓝[s] x] fun y ↦ y - x)
    (hx : f₁ x = f x) : HasFDerivWithinAt f₁ f' s x := by
  refine hasFDerivWithinAt_iff_isLittleO.2
    (((hasFDerivWithinAt_iff_isLittleO.1 hf).sub h).congr_left fun y ↦ ?_)
  rw [hx]
  abel

end Domination

/-- **A surjective linear map is a submersion**: its derivative, the map itself, is surjective at
every point. -/
theorem ContinuousLinearMap.surjective_fderiv_of_surjective {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {A : E →L[𝕜] F} (hA : Function.Surjective A) (x : E) :
    Function.Surjective (fderiv 𝕜 A x) := by
  rwa [A.fderiv]

open scoped Topology in
/-- A function on a Banach space whose derivative is continuous and invertible at `x` is
differentiable near `x`: the derivative stays invertible near `x`, and an invertible derivative
certifies differentiability. -/
theorem ContinuousAt.eventually_differentiableAt_of_isInvertible_fderiv {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (hc : ContinuousAt (fderiv 𝕜 f) x) (hinv : (fderiv 𝕜 f x).IsInvertible) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y :=
  (hc.eventually hinv.eventually_nhds).mono fun _ h ↦ differentiableAt_of_isInvertible_fderiv h

/-- A `C`-Lipschitz function has derivative of extended norm at most `C` everywhere. -/
theorem LipschitzWith.eNorm_fderiv_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {f : G → H} {C : NNReal} (hf : LipschitzWith C f) {x : G} : ‖fderiv 𝕜 f x‖ₑ ≤ C := by
  rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
  exact norm_fderiv_le_of_lipschitz 𝕜 hf
