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
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Differentiating the minimizer of a family of strongly convex functions

Let `g : Λ × W → ℝ` be a family of functions of the weights `w : W`, indexed by a parameter
`l : Λ`, and let `w : Λ → W` pick a minimizer of each slice `g (l, ·)`. When every slice is
`μ`-strongly convex with `μ > 0` and `W` is a real Hilbert space, the minimizer is
differentiable wherever `g` is `C²`, and the derivative of an outer objective
`l ↦ E (l, w l)` (the hypergradient of a bilevel problem) has a closed form.

The minimizers are the zeros of the *stationarity map* `TauCeti.stationarityMap g`, the
derivative of `g` in the weights. Its derivative in the weights is the weight Hessian `H` of `g`,
which strong convexity makes coercive, `μ ‖v‖² ≤ H v v`, hence invertible by Lax--Milgram with
`‖H⁻¹‖ ≤ μ⁻¹`. The implicit function theorem applied to the stationarity map then gives a
differentiable branch of zeros; each of them is a critical point of a strongly convex slice,
hence its minimizer, so the branch is `w`.

## Main definitions

* `TauCeti.stationarityMap g`: the derivative of `g` in the weights, as a function on `Λ × W`.
* `TauCeti.implicitHypergradient g E w l`: the functional `∂ₗE - ∂_wE ∘ H⁻¹ ∘ M` on `Λ`, where
  `H` and `M` are the derivatives of the stationarity map in the weights and in the parameter,
  all evaluated at `(l, w)`.

## Main results

* `TauCeti.le_spatialFDeriv_stationarityMap_apply_self`: the weight Hessian of a strongly convex
  slice is coercive.
* `TauCeti.isInvertible_spatialFDeriv_stationarityMap`,
  `TauCeti.norm_inverse_spatialFDeriv_stationarityMap_le`: it is invertible, with inverse of norm
  at most `μ⁻¹`.
* `TauCeti.hasFDerivAt_argmin_of_strongConvexOn`: the minimizer has derivative `-H⁻¹ ∘ M`.
* `TauCeti.hasFDerivAt_comp_argmin_of_strongConvexOn`: the outer objective along the minimizer
  has derivative `TauCeti.implicitHypergradient g E (w l) l`.
* `TauCeti.implicitHypergradient_self_of_isLocalMin`: for the inner objective itself the formula
  reduces to the parameter derivative at the frozen minimizer (the envelope theorem).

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

variable {𝕜 Λ W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The stationarity map of a parametrized family `g : Λ × W → 𝕜`: at `(l, w)` it is the
derivative of `g` in the weights, `spatialFDeriv g w l`. Minimizers of the slices `g (l, ·)` are
zeros of it. -/
def stationarityMap (g : Λ × W → 𝕜) (p : Λ × W) : StrongDual 𝕜 W :=
  spatialFDeriv g p.2 p.1

theorem stationarityMap_def (g : Λ × W → 𝕜) :
    stationarityMap g = fun p ↦ spatialFDeriv (𝕜 := 𝕜) g p.2 p.1 :=
  (rfl)

@[simp]
theorem stationarityMap_apply (g : Λ × W → 𝕜) (l : Λ) (w : W) :
    stationarityMap g (l, w) = spatialFDeriv g w l :=
  (rfl)

/-- The implicit hypergradient of the outer objective `E` for the inner objective `g` at
`(l, w)`: the functional `∂ₗE - ∂_wE ∘ H⁻¹ ∘ M` on `Λ`, where `H = ∂_w (stationarityMap g)` is
the weight Hessian of `g` and `M = ∂ₗ (stationarityMap g)` its mixed second derivative, all
evaluated at `(l, w)`. At a minimizer of a strongly convex slice it is the derivative of
`l ↦ E (l, w l)` (`TauCeti.hasFDerivAt_comp_argmin_of_strongConvexOn`). -/
def implicitHypergradient (g E : Λ × W → 𝕜) (w : W) (l : Λ) : StrongDual 𝕜 Λ :=
  fderiv 𝕜 E (l, w) ∘L .inl 𝕜 Λ W -
    spatialFDeriv (𝕜 := 𝕜) E w l ∘L ((spatialFDeriv (𝕜 := 𝕜) (stationarityMap g) w l).inverse ∘L
      (fderiv 𝕜 (stationarityMap g) (l, w) ∘L .inl 𝕜 Λ W))

theorem implicitHypergradient_def (g E : Λ × W → 𝕜) (w : W) (l : Λ) :
    implicitHypergradient g E w l =
      fderiv 𝕜 E (l, w) ∘L .inl 𝕜 Λ W -
        spatialFDeriv (𝕜 := 𝕜) E w l ∘L ((spatialFDeriv (𝕜 := 𝕜) (stationarityMap g) w l).inverse ∘L
          (fderiv 𝕜 (stationarityMap g) (l, w) ∘L .inl 𝕜 Λ W)) :=
  (rfl)

/-- If the outer objective is stationary in the weights at `(l, w)`, the implicit hypergradient is
its parameter derivative there. -/
theorem implicitHypergradient_of_spatialFDeriv_eq_zero {g E : Λ × W → 𝕜} {w : W} {l : Λ}
    (hE : spatialFDeriv (𝕜 := 𝕜) E w l = 0) :
    implicitHypergradient g E w l = fderiv 𝕜 E (l, w) ∘L .inl 𝕜 Λ W := by
  rw [implicitHypergradient_def, hE, zero_comp, sub_zero]

end Definitions

section Normed

variable {Λ W : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {g : Λ × W → ℝ} {l : Λ} {v : W} {μ : ℝ}

/-- At a local minimizer of the slice `g (l, ·)`, the stationarity map vanishes. No
differentiability is needed: where `g` is not differentiable, both sides are zero. -/
theorem stationarityMap_eq_zero_of_isLocalMin (h : IsLocalMin (fun u ↦ g (l, u)) v) :
    stationarityMap g (l, v) = 0 := by
  by_cases hg : DifferentiableAt ℝ g (l, v)
  · rw [stationarityMap_apply, ← fderiv_timeSlice hg, h.fderiv_eq_zero]
  · rw [stationarityMap_apply, spatialFDeriv_def, fderiv_zero_of_not_differentiableAt hg,
      zero_comp]

/-- **Envelope theorem.** At a local minimizer of the slice `g (l, ·)`, the implicit
hypergradient of the inner objective itself is its parameter derivative at the frozen
minimizer. -/
theorem implicitHypergradient_self_of_isLocalMin (h : IsLocalMin (fun u ↦ g (l, u)) v) :
    implicitHypergradient g g v l = fderiv ℝ g (l, v) ∘L .inl ℝ Λ W :=
  implicitHypergradient_of_spatialFDeriv_eq_zero (stationarityMap_eq_zero_of_isLocalMin h)

/-- **The weight Hessian of a strongly convex slice is coercive.** If the slice `g (l, ·)` is
`μ`-strongly convex, `g` is differentiable near `(l, v)` and its stationarity map is
differentiable at `(l, v)`, then `μ ‖u‖² ≤ H u u` for the weight Hessian
`H = spatialFDeriv (𝕜 := ℝ) (stationarityMap g) v l`. -/
theorem le_spatialFDeriv_stationarityMap_apply_self
    (hg : StrongConvexOn univ μ fun u ↦ g (l, u))
    (hd : ∀ᶠ q in 𝓝 (l, v), DifferentiableAt ℝ g q)
    (hS : DifferentiableAt ℝ (stationarityMap g) (l, v)) (u : W) :
    μ * ‖u‖ ^ 2 ≤ spatialFDeriv (𝕜 := ℝ) (stationarityMap g) v l u u := by
  -- Near `v`, the derivative of the slice is the slice of the stationarity map.
  have hd' : ∀ᶠ y in 𝓝 v, DifferentiableAt ℝ g (l, y) :=
    (Continuous.prodMk_right l).continuousAt.eventually hd
  have heq : fderiv ℝ (fun y ↦ g (l, y)) =ᶠ[𝓝 v] fun y ↦ stationarityMap g (l, y) :=
    hd'.mono fun y hy ↦ fderiv_timeSlice hy
  have hH : HasFDerivAt (fderiv ℝ fun y ↦ g (l, y))
      (spatialFDeriv (𝕜 := ℝ) (stationarityMap g) v l) v :=
    (hasFDerivAt_timeSlice hS).congr_of_eventuallyEq heq
  have h := hg.le_fderiv_fderiv_self univ_mem
    (hd'.mono fun y hy ↦ (hasFDerivAt_timeSlice hy).differentiableAt) hH.differentiableAt u
  rwa [hH.fderiv] at h

/-- The weight Hessian of a `μ`-strongly convex slice with `μ > 0` has inverse of norm at most
`μ⁻¹`. -/
theorem norm_inverse_spatialFDeriv_stationarityMap_le (hμ : 0 < μ)
    (hg : StrongConvexOn univ μ fun u ↦ g (l, u))
    (hd : ∀ᶠ q in 𝓝 (l, v), DifferentiableAt ℝ g q)
    (hS : DifferentiableAt ℝ (stationarityMap g) (l, v)) :
    ‖(spatialFDeriv (𝕜 := ℝ) (stationarityMap g) v l).inverse‖ ≤ μ⁻¹ :=
  norm_inverse_le_of_mul_norm_sq_le hμ (le_spatialFDeriv_stationarityMap_apply_self hg hd hS)

end Normed

section Hilbert

variable {Λ W : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {g E : Λ × W → ℝ} {l : Λ} {v : W} {w : Λ → W} {μ : ℝ}

/-- **The weight Hessian of a strongly convex slice is invertible.** On a real Hilbert space, if
the slice `g (l, ·)` is `μ`-strongly convex with `μ > 0`, then the weight Hessian at `(l, v)` is
invertible as a map into the dual, by Lax--Milgram. -/
theorem isInvertible_spatialFDeriv_stationarityMap (hμ : 0 < μ)
    (hg : StrongConvexOn univ μ fun u ↦ g (l, u))
    (hd : ∀ᶠ q in 𝓝 (l, v), DifferentiableAt ℝ g q)
    (hS : DifferentiableAt ℝ (stationarityMap g) (l, v)) :
    (spatialFDeriv (𝕜 := ℝ) (stationarityMap g) v l).IsInvertible :=
  IsCoercive.isInvertible ⟨μ, hμ, fun u ↦ by
    simpa only [mul_assoc, ← sq] using le_spatialFDeriv_stationarityMap_apply_self hg hd hS u⟩

/-- **Derivative of a strongly convex argmin.** Let `W` be a real Hilbert space and `Λ` a Banach
space, let every slice `g (l', ·)` be `μ`-strongly convex with `μ > 0`, and let `w l'` minimize
`g (l', ·)` for every `l'`. If `g` is `C²` at `(l, w l)`, then `w` has derivative `-H⁻¹ ∘ M` at
`l`, where `H` and `M` are the derivatives of the stationarity map in the weights and in the
parameter at `(l, w l)`. The Hessian `H` is invertible there
(`TauCeti.isInvertible_spatialFDeriv_stationarityMap`). -/
theorem hasFDerivAt_argmin_of_strongConvexOn [CompleteSpace Λ] (hμ : 0 < μ)
    (hg : ∀ l', StrongConvexOn univ μ fun u ↦ g (l', u))
    (hw : ∀ l', IsMinOn (fun u ↦ g (l', u)) univ (w l')) (hg2 : ContDiffAt ℝ 2 g (l, w l)) :
    HasFDerivAt w (-((spatialFDeriv (𝕜 := ℝ) (stationarityMap g) (w l) l).inverse ∘L
      (fderiv ℝ (stationarityMap g) (l, w l) ∘L .inl ℝ Λ W))) l := by
  have hS : HasStrictFDerivAt (stationarityMap g) (fderiv ℝ (stationarityMap g) (l, w l))
      (l, w l) := by
    have h : ContDiffAt ℝ 1 (stationarityMap g) (l, w l) := by
      rw [stationarityMap_def]
      exact hg2.spatialFDeriv (by norm_num)
    exact h.hasStrictFDerivAt (h.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hd : ∀ᶠ q in 𝓝 (l, w l), DifferentiableAt ℝ g q :=
    (hg2.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have hinv := isInvertible_spatialFDeriv_stationarityMap hμ (hg l) hd hS.differentiableAt
  rw [spatialFDeriv_def] at hinv ⊢
  -- The implicit function theorem gives a differentiable branch `ψ` of zeros of the stationarity
  -- map through `(l, w l)`.
  set ψ := hS.implicitFunctionOfProdDomain hinv
  have hgraph : Tendsto (fun l' ↦ (l', ψ l')) (𝓝 l) (𝓝 (l, w l)) :=
    tendsto_id.prodMk_nhds (hS.tendsto_implicitFunctionOfProdDomain hinv)
  -- Each point of the branch is a critical point of a strongly convex slice, hence its minimizer.
  have heq : w =ᶠ[𝓝 l] ψ := by
    filter_upwards [hgraph.eventually (hS.eventually_apply_eq_iff_implicitFunctionOfProdDomain
      hinv), hgraph.eventually hd] with l' hψ hdl'
    have hzero : stationarityMap g (l', ψ l') = 0 := by
      rw [hψ.2 rfl, stationarityMap_eq_zero_of_isLocalMin ((hw l).isLocalMin univ_mem)]
    have hcrit := hasFDerivAt_timeSlice hdl'
    rw [← stationarityMap_apply, hzero] at hcrit
    have key := (hg l').add_add_le_of_hasFDerivWithinAt (mem_univ _) (mem_univ (w l'))
      hcrit.hasFDerivWithinAt
    have hmin := hw l' (mem_univ (ψ l'))
    simp only [zero_apply, add_zero, mem_ofPred_eq] at key hmin
    have hsq : ‖w l' - ψ l'‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm hsq (by positivity))))
  have h := (hS.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt
  rw [← neg_comp]
  exact h.congr_of_eventuallyEq heq

/-- **Hypergradient of a strongly convex inner problem.** Under the hypotheses of
`TauCeti.hasFDerivAt_argmin_of_strongConvexOn`, if moreover the outer objective `E` is
differentiable at `(l, w l)`, then `l' ↦ E (l', w l')` has derivative
`implicitHypergradient g E (w l) l = ∂ₗE - ∂_wE ∘ H⁻¹ ∘ M` at `l`. -/
theorem hasFDerivAt_comp_argmin_of_strongConvexOn [CompleteSpace Λ] (hμ : 0 < μ)
    (hg : ∀ l', StrongConvexOn univ μ fun u ↦ g (l', u))
    (hw : ∀ l', IsMinOn (fun u ↦ g (l', u)) univ (w l')) (hg2 : ContDiffAt ℝ 2 g (l, w l))
    (hE : DifferentiableAt ℝ E (l, w l)) :
    HasFDerivAt (fun l' ↦ E (l', w l')) (implicitHypergradient g E (w l) l) l := by
  rw [implicitHypergradient_def, sub_eq_add_neg, ← comp_neg, spatialFDeriv_def E]
  exact HasFDerivAt.superposition (A := fun l' u ↦ E (l', u)) hE.hasFDerivAt
    (hasFDerivAt_argmin_of_strongConvexOn hμ hg hw hg2)

end Hilbert

end TauCeti
