/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Variational.FirstVariation
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Differentiating the minimizer of a family of strongly convex functions

Let `g : Λ × W → ℝ` be a family of functions of the weights `w : W`, indexed by a parameter
`l : Λ`, and let `w : Λ → W` pick a minimizer of each slice `g (l, ·)`. Suppose that `W` is a real
Hilbert space, `Λ` is a Banach space, and the slices `g (l', ·)` for `l'` near `l` are
`μ`-strongly convex with `μ > 0`. If `g` is `C²` at `(l, w l)`, then the minimizer is
differentiable at `l`; if moreover the outer objective `E` is differentiable at `(l, w l)`, the
derivative of `l ↦ E (l, w l)` (the hypergradient of a bilevel problem) has a closed form.

The *stationarity map* `TauCeti.stationarityMap g` is the derivative of `g` in the weights. Every
local minimizer of a slice is a zero of it. Conversely, at a point where `g` is differentiable, a
zero of it is a critical point of the slice, hence the minimizer when the slice is strongly convex.
Its derivative in the weights is the weight Hessian `H` of `g`, which strong convexity bounds below,
`μ ‖v‖² ≤ H v v`; for `μ > 0` this makes `H` coercive, hence invertible by Lax--Milgram with
`‖H⁻¹‖ ≤ μ⁻¹`. The implicit function theorem applied to the stationarity map then gives a
differentiable branch of zeros; each of them is a critical point of a strongly convex slice,
hence its minimizer, so the branch is `w`.

## Main definitions

* `TauCeti.stationarityMap g`: the derivative of `g` in the weights, as a function on `Λ × W`.
* `TauCeti.implicitHypergradient g E w l`: the linear map `∂ₗE - ∂_wE ∘ H⁻¹ ∘ M` on `Λ`, where
  `H` and `M` are the derivatives of the stationarity map in the weights and in the parameter,
  all evaluated at `(l, w)`, and `H⁻¹` is the totalized inverse `ContinuousLinearMap.inverse`.

## Main results

* `TauCeti.hasFDerivAt_fderiv_slice_stationarityMap`: the second derivative of a slice is the
  weight derivative of the stationarity map.
* `StrongConvexOn.le_spatialFDeriv_stationarityMap_apply_self`: the weight Hessian of a
  `μ`-strongly convex slice satisfies `μ ‖u‖² ≤ H u u`.
* `TauCeti.isInvertible_spatialFDeriv_stationarityMap`,
  `TauCeti.norm_inverse_spatialFDeriv_stationarityMap_le`: for `μ > 0` it is invertible, with
  inverse of norm at most `μ⁻¹`.
* `TauCeti.hasFDerivAt_argmin_of_strongConvexOn`: the minimizer has derivative `-H⁻¹ ∘ M`.
* `TauCeti.hasFDerivAt_comp_argmin_of_strongConvexOn`: the outer objective along the minimizer
  has derivative `TauCeti.implicitHypergradient g E (w l) l`.
* `IsLocalMin.implicitHypergradient_self`: for the inner objective itself the formula reduces to
  the parameter component of its joint derivative at the frozen minimizer (the envelope theorem).

## References

* S. Ghadimi and M. Wang, *Approximation methods for bilevel programming*, arXiv:1802.02246,
  2018, Lemma 2.1.
* R. Grazzi, L. Franceschi, M. Pontil and S. Salzo, *On the iteration complexity of hypergradient
  computation*, ICML 2020, arXiv:2006.16218, Corollary A.1.
-/

public section

noncomputable section

open Filter Set ContinuousLinearMap
open scoped Topology

namespace TauCeti

section Definitions

variable {𝕜 Λ W Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The stationarity map of a parametrized family `g : Λ × W → 𝕜`: at `(l, w)` it is the
derivative of `g` in the weights, `spatialFDeriv g w l`. Local minimizers of the slices `g (l, ·)`
are zeros of it. -/
def stationarityMap (g : Λ × W → 𝕜) (p : Λ × W) : StrongDual 𝕜 W :=
  spatialFDeriv g p.2 p.1

theorem stationarityMap_def (g : Λ × W → 𝕜) :
    stationarityMap g = fun p ↦ spatialFDeriv (𝕜 := 𝕜) g p.2 p.1 :=
  (rfl)

@[simp]
theorem stationarityMap_apply (g : Λ × W → 𝕜) (l : Λ) (w : W) :
    stationarityMap g (l, w) = spatialFDeriv g w l :=
  (rfl)

/-- **The second derivative of a slice is the weight Hessian.** If `g` is differentiable at
`(l, y)` for every `y` near `v` and the stationarity map is differentiable at `(l, v)`, then the
derivative of the slice `g (l, ·)` has derivative `spatialFDeriv (stationarityMap g) v l` at `v`.
No convexity is needed. -/
theorem hasFDerivAt_fderiv_slice_stationarityMap {g : Λ × W → 𝕜} {l : Λ} {v : W}
    (hd : ∀ᶠ y in 𝓝 v, DifferentiableAt 𝕜 g (l, y))
    (hS : DifferentiableAt 𝕜 (stationarityMap g) (l, v)) :
    HasFDerivAt (fderiv 𝕜 fun y ↦ g (l, y)) (spatialFDeriv (𝕜 := 𝕜) (stationarityMap g) v l) v :=
  (hasFDerivAt_timeSlice hS).congr_of_eventuallyEq (hd.mono fun _ hy ↦ fderiv_timeSlice hy)

/-- The implicit hypergradient of the outer objective `E` for the inner objective `g` at
`(l, w)`: the linear map `∂ₗE - ∂_wE ∘ H⁻¹ ∘ M` on `Λ`, where `∂ₗE` and `∂_wE` are the parameter
and weight components of the joint derivative of `E`, `H = ∂_w (stationarityMap g)` is the weight
Hessian of `g` and `M = ∂ₗ (stationarityMap g)` its mixed second derivative, all evaluated at
`(l, w)`, and `H⁻¹` is the totalized inverse `ContinuousLinearMap.inverse` (zero when `H` is not
invertible). When `W` is a real Hilbert space, `Λ` is a Banach space, the slices of `g` near `l` are
uniformly strongly convex with minimizers `w l'`, `g` is `C²` at `(l, w l)` and `E` is
differentiable there, it is the derivative of `l ↦ E (l, w l)`
(`TauCeti.hasFDerivAt_comp_argmin_of_strongConvexOn`). -/
def implicitHypergradient (g : Λ × W → 𝕜) (E : Λ × W → Y) (w : W) (l : Λ) : Λ →L[𝕜] Y :=
  fderiv 𝕜 E (l, w) ∘L .inl 𝕜 Λ W -
    spatialFDeriv (𝕜 := 𝕜) E w l ∘L ((spatialFDeriv (𝕜 := 𝕜) (stationarityMap g) w l).inverse ∘L
      (fderiv 𝕜 (stationarityMap g) (l, w) ∘L .inl 𝕜 Λ W))

theorem implicitHypergradient_def (g : Λ × W → 𝕜) (E : Λ × W → Y) (w : W) (l : Λ) :
    implicitHypergradient g E w l =
      fderiv 𝕜 E (l, w) ∘L .inl 𝕜 Λ W -
        spatialFDeriv (𝕜 := 𝕜) E w l ∘L ((spatialFDeriv (𝕜 := 𝕜) (stationarityMap g) w l).inverse ∘L
          (fderiv 𝕜 (stationarityMap g) (l, w) ∘L .inl 𝕜 Λ W)) :=
  (rfl)

/-- If the outer objective is stationary in the weights at `(l, w)`, the implicit hypergradient is
the parameter component `fderiv 𝕜 E (l, w) ∘L .inl 𝕜 Λ W` of the joint derivative of `E` there.
When `E` is differentiable at `(l, w)`, this is the derivative of `E (·, w)` at `l`. -/
theorem implicitHypergradient_of_spatialFDeriv_eq_zero {g : Λ × W → 𝕜} {E : Λ × W → Y} {w : W}
    {l : Λ} (hE : spatialFDeriv (𝕜 := 𝕜) E w l = 0) :
    implicitHypergradient g E w l = fderiv 𝕜 E (l, w) ∘L .inl 𝕜 Λ W := by
  rw [implicitHypergradient_def, hE, zero_comp, sub_zero]

end Definitions

section Normed

variable {Λ W : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {g : Λ × W → ℝ} {l : Λ} {v : W} {μ : ℝ} {U : Set W}

/-- At a local minimizer of the slice `g (l, ·)`, the stationarity map vanishes. No
differentiability is needed: where `g` is not differentiable, both sides are zero. -/
theorem _root_.IsLocalMin.stationarityMap_eq_zero (h : IsLocalMin (fun u ↦ g (l, u)) v) :
    stationarityMap g (l, v) = 0 := by
  by_cases hg : DifferentiableAt ℝ g (l, v)
  · rw [stationarityMap_apply, ← fderiv_timeSlice hg, h.fderiv_eq_zero]
  · rw [stationarityMap_apply, spatialFDeriv_def, fderiv_zero_of_not_differentiableAt hg,
      zero_comp]

/-- **Envelope theorem.** At a local minimizer of the slice `g (l, ·)`, the implicit
hypergradient of the inner objective itself is the parameter component
`fderiv ℝ g (l, v) ∘L .inl ℝ Λ W` of the joint derivative of `g` at the frozen minimizer. When `g`
is differentiable at `(l, v)`, this is the derivative of `g (·, v)` at `l`. -/
theorem _root_.IsLocalMin.implicitHypergradient_self (h : IsLocalMin (fun u ↦ g (l, u)) v) :
    implicitHypergradient g g v l = fderiv ℝ g (l, v) ∘L .inl ℝ Λ W :=
  implicitHypergradient_of_spatialFDeriv_eq_zero h.stationarityMap_eq_zero

/-- **The weight Hessian of a strongly convex slice is bounded below.** If the slice `g (l, ·)` is
`μ`-strongly convex on a neighbourhood `U` of `v`, `g` is differentiable at `(l, y)` for `y` near
`v` and its stationarity map is differentiable at `(l, v)`, then `μ ‖u‖² ≤ H u u` for the weight
Hessian `H = spatialFDeriv (𝕜 := ℝ) (stationarityMap g) v l`. For `μ > 0`, `H` is coercive. -/
theorem _root_.StrongConvexOn.le_spatialFDeriv_stationarityMap_apply_self
    (hg : StrongConvexOn U μ fun u ↦ g (l, u)) (hU : U ∈ 𝓝 v)
    (hd : ∀ᶠ y in 𝓝 v, DifferentiableAt ℝ g (l, y))
    (hS : DifferentiableAt ℝ (stationarityMap g) (l, v)) (u : W) :
    μ * ‖u‖ ^ 2 ≤ spatialFDeriv (𝕜 := ℝ) (stationarityMap g) v l u u := by
  have hH := hasFDerivAt_fderiv_slice_stationarityMap hd hS
  have h := hg.le_fderiv_fderiv_self hU
    (hd.mono fun _ hy ↦ (hasFDerivAt_timeSlice hy).differentiableAt) hH.differentiableAt u
  rwa [hH.fderiv] at h

/-- Under the hypotheses of `StrongConvexOn.le_spatialFDeriv_stationarityMap_apply_self` with
`μ > 0`, the totalized inverse `ContinuousLinearMap.inverse` of the weight Hessian has norm at
most `μ⁻¹`. This bound alone does not assert that the Hessian is invertible; on a real Hilbert
space it is (`TauCeti.isInvertible_spatialFDeriv_stationarityMap`), and then this is a bound on
its genuine inverse. -/
theorem norm_inverse_spatialFDeriv_stationarityMap_le (hμ : 0 < μ)
    (hg : StrongConvexOn U μ fun u ↦ g (l, u)) (hU : U ∈ 𝓝 v)
    (hd : ∀ᶠ y in 𝓝 v, DifferentiableAt ℝ g (l, y))
    (hS : DifferentiableAt ℝ (stationarityMap g) (l, v)) :
    ‖(spatialFDeriv (𝕜 := ℝ) (stationarityMap g) v l).inverse‖ ≤ μ⁻¹ :=
  norm_inverse_le_of_mul_norm_sq_le hμ (hg.le_spatialFDeriv_stationarityMap_apply_self hU hd hS)

end Normed

section Hilbert

variable {Λ W Y : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {g : Λ × W → ℝ} {E : Λ × W → Y} {l : Λ} {v : W} {w : Λ → W} {μ : ℝ} {U : Set W}

/-- **The weight Hessian of a strongly convex slice is invertible.** On a real Hilbert space, if
the slice `g (l, ·)` is `μ`-strongly convex with `μ > 0` on a neighbourhood `U` of `v`, `g` is
differentiable at `(l, y)` for `y` near `v` and the stationarity map is differentiable at
`(l, v)`, then the weight Hessian at `(l, v)` is invertible as a map into the dual, by
Lax--Milgram. -/
theorem isInvertible_spatialFDeriv_stationarityMap (hμ : 0 < μ)
    (hg : StrongConvexOn U μ fun u ↦ g (l, u)) (hU : U ∈ 𝓝 v)
    (hd : ∀ᶠ y in 𝓝 v, DifferentiableAt ℝ g (l, y))
    (hS : DifferentiableAt ℝ (stationarityMap g) (l, v)) :
    (spatialFDeriv (𝕜 := ℝ) (stationarityMap g) v l).IsInvertible :=
  IsCoercive.isInvertible ⟨μ, hμ, fun u ↦ by
    simpa only [mul_assoc, ← sq] using hg.le_spatialFDeriv_stationarityMap_apply_self hU hd hS u⟩

/-- **Derivative of a strongly convex argmin.** Let `W` be a real Hilbert space and `Λ` a Banach
space, and let `μ > 0`. Suppose that for every `l'` near `l` the slice `g (l', ·)` is `μ`-strongly
convex and `w l'` minimizes it. If `g` is `C²` at `(l, w l)`, then `w` has derivative `-H⁻¹ ∘ M` at
`l`, where `H` and `M` are the derivatives of the stationarity map in the weights and in the
parameter at `(l, w l)`. The Hessian `H` is invertible there
(`TauCeti.isInvertible_spatialFDeriv_stationarityMap`). -/
theorem hasFDerivAt_argmin_of_strongConvexOn [CompleteSpace Λ] (hμ : 0 < μ)
    (hg : ∀ᶠ l' in 𝓝 l, StrongConvexOn univ μ fun u ↦ g (l', u))
    (hw : ∀ᶠ l' in 𝓝 l, IsMinOn (fun u ↦ g (l', u)) univ (w l'))
    (hg2 : ContDiffAt ℝ 2 g (l, w l)) :
    HasFDerivAt w (-((spatialFDeriv (𝕜 := ℝ) (stationarityMap g) (w l) l).inverse ∘L
      (fderiv ℝ (stationarityMap g) (l, w l) ∘L .inl ℝ Λ W))) l := by
  have h1 : ContDiffAt ℝ 1 (stationarityMap g) (l, w l) := by
    rw [stationarityMap_def]
    exact hg2.spatialFDeriv (by norm_num)
  have hS := h1.hasStrictFDerivAt_fderiv one_ne_zero
  have hd := hg2.eventually_differentiableAt (by norm_num)
  have hinv := isInvertible_spatialFDeriv_stationarityMap hμ hg.self_of_nhds univ_mem
    ((Continuous.prodMk_right l).continuousAt.eventually hd) hS.differentiableAt
  rw [spatialFDeriv_def] at hinv ⊢
  -- The implicit function theorem gives a differentiable branch `ψ` of zeros of the stationarity
  -- map through `(l, w l)`.
  set ψ := hS.implicitFunctionOfProdDomain hinv
  have hgraph : Tendsto (fun l' ↦ (l', ψ l')) (𝓝 l) (𝓝 (l, w l)) :=
    tendsto_id.prodMk_nhds (hS.tendsto_implicitFunctionOfProdDomain hinv)
  -- Each point of the branch is a critical point of a strongly convex slice, hence its minimizer.
  have heq : w =ᶠ[𝓝 l] ψ := by
    filter_upwards [hS.eventually_apply_implicitFunctionOfProdDomain hinv, hgraph.eventually hd,
      hg, hw] with l' hψ hdl' hgl' hwl'
    have hcrit := hasFDerivAt_timeSlice hdl'
    rw [← stationarityMap_apply, hψ, (hw.self_of_nhds.isLocalMin univ_mem).stationarityMap_eq_zero]
      at hcrit
    have hs := hgl'.strictConvexOn hμ
    exact hs.eq_of_isMinOn hwl' (hs.convexOn.isMinOn_of_hasFDerivWithinAt_of_forall_apply_sub_nonneg
      (mem_univ _) hcrit.hasFDerivWithinAt (by simp)) (mem_univ _) (mem_univ _)
  rw [← neg_comp]
  exact (hS.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.congr_of_eventuallyEq
    heq

/-- **Hypergradient of a strongly convex inner problem.** Under the hypotheses of
`TauCeti.hasFDerivAt_argmin_of_strongConvexOn`, if moreover the outer objective `E`, with values
in a real normed space, is differentiable at `(l, w l)`, then `l' ↦ E (l', w l')` has derivative
`implicitHypergradient g E (w l) l = ∂ₗE - ∂_wE ∘ H⁻¹ ∘ M` at `l`. -/
theorem hasFDerivAt_comp_argmin_of_strongConvexOn [CompleteSpace Λ] (hμ : 0 < μ)
    (hg : ∀ᶠ l' in 𝓝 l, StrongConvexOn univ μ fun u ↦ g (l', u))
    (hw : ∀ᶠ l' in 𝓝 l, IsMinOn (fun u ↦ g (l', u)) univ (w l'))
    (hg2 : ContDiffAt ℝ 2 g (l, w l)) (hE : DifferentiableAt ℝ E (l, w l)) :
    HasFDerivAt (fun l' ↦ E (l', w l')) (implicitHypergradient g E (w l) l) l := by
  rw [implicitHypergradient_def, sub_eq_add_neg, ← comp_neg, spatialFDeriv_def E]
  exact HasFDerivAt.superposition (A := fun l' u ↦ E (l', u)) hE.hasFDerivAt
    (hasFDerivAt_argmin_of_strongConvexOn hμ hg hw hg2)

end Hilbert

end TauCeti
