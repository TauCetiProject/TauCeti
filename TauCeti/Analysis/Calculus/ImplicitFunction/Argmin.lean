/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Calculus.ParametricFDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.NumericalAnalysis.Galerkin.WellPosedness

/-!
# Differentiating the minimizer of a family of strongly convex functions

Let `g : Λ × W → ℝ` be a family of functions of the weights `w ∈ W`, indexed by a parameter
`l ∈ Λ`, each `μ`-strongly convex in the weights with `μ > 0`, and let `w : Λ → W` pick a minimizer
of each slice `v ↦ g (l, v)`. The weight derivative `TauCeti.stationarityMap g (l, v)` of `g` is
a continuous linear functional on `W` which vanishes at the minimizers. Its derivative in the
weights is the weight Hessian `H`, and its derivative in the parameter is the mixed block `M`.

The strong convexity makes the Hessian coercive, `μ ‖v‖ ^ 2 ≤ H v v`, so on a Banach space `W`
it is invertible with `‖H⁻¹‖ ≤ 1 / μ` by the Lax–Milgram lemma
(`ContinuousLinearMap.bijective_of_coercive`). On a Hilbert space the same fact for the Hessian
as an operator on `W` is `StrongConvexOn.isInvertible_hessianOperator`. Differentiating the
stationarity equation `stationarityMap g (l, w l) = 0` then gives the derivative
`w′ = -H⁻¹ ∘ M` of the minimizer, and for an outer objective `E` differentiable at `(l, w l)`
the derivative of `l ↦ E (l, w l)` is
`TauCeti.implicitHypergradient g E (w l) l = ∂_l E - ∂_w E ∘ H⁻¹ ∘ M`, the hypergradient of a
bilevel problem.

The hypotheses are weaker than those of the implicit function theorem: the parameter space need
not be complete, and it suffices that `g` be differentiable near `(l, w l)` and its weight
derivative differentiable at `(l, w l)`, which holds when `g` is `C²` there
(`ContDiffAt.differentiableAt_stationarityMap`). This is because strong convexity
bounds the distance to the minimizer by `1 / μ` times the stationarity residual
(`StrongConvexOn.mul_norm_sub_le_of_isMinOn`), as the contraction estimate does for the fixed
point in `TauCeti.hasFDerivAt_fixedPointMap`.

## Main definitions

* `TauCeti.stationarityMap g`: the weight derivative `(l, v) ↦ ∂_w g (l, v)`.
* `TauCeti.implicitHypergradient g E v l`: the implicit hypergradient
  `∂_l E - ∂_w E ∘ (∂²_ww g)⁻¹ ∘ ∂²_lw g`, all at `(l, v)`.

## Main results

* `StrongConvexOn.le_spatialFDeriv_stationarityMap_self`: the weight Hessian of a strongly convex
  slice is coercive.
* `StrongConvexOn.isInvertible_spatialFDeriv_stationarityMap`: on a Banach space it is
  invertible.
* `StrongConvexOn.norm_inverse_spatialFDeriv_stationarityMap_le`: its inverse has norm at most
  `1 / μ`.
* `TauCeti.hasFDerivAt_argmin_of_strongConvexOn`: the minimizer has derivative `-H⁻¹ ∘ M`.
* `TauCeti.hasFDerivAt_comp_argmin_of_strongConvexOn`: for `E` differentiable at `(l, w l)`, the
  outer objective along the minimizer has derivative `TauCeti.implicitHypergradient g E (w l) l`.

## References

* S. Ghadimi and M. Wang, *Approximation methods for bilevel programming*, arXiv:1802.02246,
  2018, Lemma 2.1 (in `ℝⁿ`, through the implicit function theorem).
* R. Grazzi, L. Franceschi, M. Pontil and S. Salzo, *On the iteration complexity of hypergradient
  computation*, ICML 2020, arXiv:2006.16218, Corollary A.1.
-/

public section

open Filter Set ContinuousLinearMap
open scoped Topology

namespace TauCeti

variable {Λ W Y : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The *stationarity map* of a family `g : Λ × W → ℝ`: the weight derivative
`(l, v) ↦ ∂_w g (l, v)`, a continuous linear functional on `W`. It vanishes at the local
minimizers of the slices `v ↦ g (l, v)`. Where `g` is not jointly differentiable it takes the
junk value `0`. -/
noncomputable def stationarityMap (g : Λ × W → ℝ) (p : Λ × W) : StrongDual ℝ W :=
  spatialFDeriv (𝕜 := ℝ) g p.2 p.1

theorem stationarityMap_def (g : Λ × W → ℝ) (p : Λ × W) :
    stationarityMap g p = spatialFDeriv (𝕜 := ℝ) g p.2 p.1 :=
  (rfl)

@[simp]
theorem stationarityMap_apply (g : Λ × W → ℝ) (p : Λ × W) (v : W) :
    stationarityMap g p v = fderiv ℝ g p (0, v) := by
  rw [stationarityMap_def, spatialFDeriv_apply]

variable {g : Λ × W → ℝ} {l : Λ} {x : W}

/-- The stationarity map vanishes at a local minimizer of a slice. Where `g` is not jointly
differentiable this holds because the stationarity map takes the junk value `0`. -/
theorem _root_.IsLocalMin.stationarityMap_eq_zero (hmin : IsLocalMin (fun v ↦ g (l, v)) x) :
    stationarityMap g (l, x) = 0 := by
  by_cases hg : DifferentiableAt ℝ g (l, x)
  · exact hmin.hasFDerivAt_eq_zero (hasFDerivAt_timeSlice hg)
  · rw [stationarityMap_def, spatialFDeriv_def, fderiv_zero_of_not_differentiableAt hg,
      zero_comp]

/-- If `g` is `C²` at a point, so that its weight derivative is `C¹` there, then the
stationarity map is differentiable at that point. -/
theorem _root_.ContDiffAt.differentiableAt_stationarityMap {p : Λ × W} {n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g p) (hn : 2 ≤ n) : DifferentiableAt ℝ (stationarityMap g) p :=
  (hg.spatialFDeriv (m := 1) (by simpa [one_add_one_eq_two] using hn)).differentiableAt one_ne_zero

/-- The *implicit hypergradient* of an outer objective `E` for the inner family `g` at `(l, v)`:
`∂_l E - ∂_w E ∘ (∂²_ww g)⁻¹ ∘ ∂²_lw g`, where `∂²_ww g` and `∂²_lw g` are the weight and
parameter derivatives of `TauCeti.stationarityMap g`, all evaluated at `(l, v)`. Its value is
meaningful only where `∂²_ww g (l, v)` is invertible. -/
noncomputable def implicitHypergradient (g : Λ × W → ℝ) (E : Λ × W → Y) (v : W) (l : Λ) :
    Λ →L[ℝ] Y :=
  fderiv ℝ E (l, v) ∘L .inl ℝ Λ W -
    spatialFDeriv (𝕜 := ℝ) E v l ∘L
      ((spatialFDeriv (𝕜 := ℝ) (stationarityMap g) v l).inverse ∘L
        (fderiv ℝ (stationarityMap g) (l, v) ∘L .inl ℝ Λ W))

theorem implicitHypergradient_def (g : Λ × W → ℝ) (E : Λ × W → Y) (v : W) (l : Λ) :
    implicitHypergradient g E v l =
      fderiv ℝ E (l, v) ∘L .inl ℝ Λ W -
        spatialFDeriv (𝕜 := ℝ) E v l ∘L
          ((spatialFDeriv (𝕜 := ℝ) (stationarityMap g) v l).inverse ∘L
            (fderiv ℝ (stationarityMap g) (l, v) ∘L .inl ℝ Λ W)) :=
  (rfl)

end TauCeti

open TauCeti

variable {Λ W Y : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {g : Λ × W → ℝ} {l : Λ} {x : W} {μ : ℝ} {U : Set W}

/-- **Coercivity of the weight Hessian.** If the slice `v ↦ g (l, v)` is `μ`-strongly convex on
a neighbourhood of `x`, `g` is differentiable near `(l, x)` along the slice and its stationarity
map is differentiable at `(l, x)`, then the weight Hessian satisfies
`μ ‖v‖ ^ 2 ≤ ∂²_ww g (l, x) v v`. -/
theorem StrongConvexOn.le_spatialFDeriv_stationarityMap_self
    (hg : StrongConvexOn U μ fun v ↦ g (l, v)) (hU : U ∈ 𝓝 x)
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g (l, y))
    (hs : DifferentiableAt ℝ (stationarityMap g) (l, x)) (v : W) :
    μ * ‖v‖ ^ 2 ≤ spatialFDeriv (𝕜 := ℝ) (stationarityMap g) x l v v := by
  have heq : fderiv ℝ (fun v ↦ g (l, v)) =ᶠ[𝓝 x] fun y ↦ stationarityMap g (l, y) :=
    hd.mono fun _ hy ↦ fderiv_timeSlice hy
  have hH : HasFDerivAt (fderiv ℝ fun v ↦ g (l, v))
      (spatialFDeriv (𝕜 := ℝ) (stationarityMap g) x l) x :=
    (hasFDerivAt_timeSlice hs).congr_of_eventuallyEq heq
  rw [← hH.fderiv]
  exact hg.le_fderiv_fderiv_self hU
    (hd.mono fun _ hy ↦ (hasFDerivAt_timeSlice hy).differentiableAt) hH.differentiableAt v

/-- If the slice `v ↦ g (l, v)` is `μ`-strongly convex near `x` with `μ > 0` and `g` is
differentiable near `(l, x)` along the slice, then the inverse of the weight Hessian has norm at
most `1 / μ`. Neither completeness nor differentiability of the stationarity map is needed: where
the Hessian is not invertible, its inverse takes the junk value `0`. -/
theorem StrongConvexOn.norm_inverse_spatialFDeriv_stationarityMap_le (hμ : 0 < μ)
    (hg : StrongConvexOn U μ fun v ↦ g (l, v)) (hU : U ∈ 𝓝 x)
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g (l, y)) :
    ‖(spatialFDeriv (𝕜 := ℝ) (stationarityMap g) x l).inverse‖ ≤ μ⁻¹ := by
  by_cases hs : DifferentiableAt ℝ (stationarityMap g) (l, x)
  swap
  · rw [spatialFDeriv_def, fderiv_zero_of_not_differentiableAt hs, zero_comp, inverse_zero,
      norm_zero]
    exact inv_nonneg.2 hμ.le
  by_cases hinv : (spatialFDeriv (𝕜 := ℝ) (stationarityMap g) x l).IsInvertible
  swap
  · rw [inverse_of_not_isInvertible hinv, norm_zero]
    exact inv_nonneg.2 hμ.le
  have hc := hg.le_spatialFDeriv_stationarityMap_self hU hd hs
  -- The inf-sup bound `μ ‖v‖ ≤ ‖H v‖` of the coercive Hessian, applied to `v = H⁻¹ ℓ`.
  refine opNorm_le_bound _ (inv_nonneg.2 hμ.le) fun ℓ ↦ ?_
  rw [inv_mul_eq_div]
  exact norm_le_of_infSup _ hμ (infSup_of_coercive _ hμ hc).1 (hinv.self_apply_inverse ℓ)

variable [CompleteSpace W]

/-- On a Banach space, if the slice `v ↦ g (l, v)` is `μ`-strongly convex near `x` with `μ > 0`,
`g` is differentiable near `(l, x)` along the slice and its stationarity map is differentiable at
`(l, x)`, then the weight Hessian is invertible as a map into the dual. -/
theorem StrongConvexOn.isInvertible_spatialFDeriv_stationarityMap (hμ : 0 < μ)
    (hg : StrongConvexOn U μ fun v ↦ g (l, v)) (hU : U ∈ 𝓝 x)
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g (l, y))
    (hs : DifferentiableAt ℝ (stationarityMap g) (l, x)) :
    (spatialFDeriv (𝕜 := ℝ) (stationarityMap g) x l).IsInvertible :=
  isInvertible_iff_bijective.2
    (bijective_of_coercive _ hμ (hg.le_spatialFDeriv_stationarityMap_self hU hd hs))

namespace TauCeti

variable {w : Λ → W}

/-- **Derivative of a strongly convex minimizer.** Let the slices `v ↦ g (l', v)` be
`μ`-strongly convex with `μ > 0` and minimized at `w l'` for `l'` near `l`, let `g` be
differentiable near `(l, w l)` and its stationarity map differentiable at `(l, w l)`. Then `w` is
differentiable at `l`, with derivative `-H⁻¹ ∘ M`, where `H` and `M` are the weight Hessian and
the mixed block of `g` at `(l, w l)`. -/
theorem hasFDerivAt_argmin_of_strongConvexOn (hμ : 0 < μ)
    (hg : ∀ᶠ l' in 𝓝 l, StrongConvexOn univ μ fun v ↦ g (l', v))
    (hw : ∀ᶠ l' in 𝓝 l, IsMinOn (fun v ↦ g (l', v)) univ (w l'))
    (hd : ∀ᶠ p in 𝓝 (l, w l), DifferentiableAt ℝ g p)
    (hs : DifferentiableAt ℝ (stationarityMap g) (l, w l)) :
    HasFDerivAt w (-((spatialFDeriv (𝕜 := ℝ) (stationarityMap g) (w l) l).inverse ∘L
      (fderiv ℝ (stationarityMap g) (l, w l) ∘L .inl ℝ Λ W))) l := by
  set x := w l
  set H := spatialFDeriv (𝕜 := ℝ) (stationarityMap g) x l
  set M := fderiv ℝ (stationarityMap g) (l, x) ∘L .inl ℝ Λ W
  set D := -(H.inverse ∘L M)
  have hdl : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g (l, y) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hd
  have hinv : H.IsInvertible :=
    hg.self_of_nhds.isInvertible_spatialFDeriv_stationarityMap hμ univ_mem hdl hs
  have hzero : stationarityMap g (l, x) = 0 :=
    ((hw.self_of_nhds).isLocalMin univ_mem).stationarityMap_eq_zero
  have hD : M + H ∘L D = 0 := by
    rw [comp_neg, ← comp_assoc, hinv.self_comp_inverse, id_comp]
    exact add_neg_cancel M
  -- The affine predictor `u` has zero stationarity residual to first order.
  let u : Λ → W := fun l' ↦ x + D (l' - l)
  have hu : HasFDerivAt u D l := by
    simpa only [u, Function.comp_apply, comp_id] using
      (D.hasFDerivAt.comp l (hasFDerivAt_sub_const l)).const_add x
  have hut : u l = x := by simp [u]
  have hstep : HasFDerivAt (fun l' ↦ stationarityMap g (l', u l'))
      (0 : Λ →L[ℝ] StrongDual ℝ W) l := by
    have h : HasFDerivAt (stationarityMap g) (fderiv ℝ (stationarityMap g) (l, x)) (l, u l) :=
      hut.symm ▸ hs.hasFDerivAt
    refine (HasFDerivAt.superposition (A := fun l' v ↦ stationarityMap g (l', v)) h hu)
      |>.congr_fderiv ?_
    rw [← spatialFDeriv_def]
    exact hD
  -- Strong convexity bounds the distance from the predictor to the minimizer by the residual.
  have hnear : ∀ᶠ l' in 𝓝 l, StrongConvexOn univ μ (fun v ↦ g (l', v)) ∧
      IsMinOn (fun v ↦ g (l', v)) univ (w l') ∧ DifferentiableAt ℝ g (l', u l') := by
    have ht : Tendsto (fun l' ↦ (l', u l')) (𝓝 l) (𝓝 (l, x)) := by
      simpa [hut] using (continuousAt_id.prodMk hu.continuousAt).tendsto
    exact hg.and (hw.and (ht.eventually hd))
  refine .of_isLittleO (Asymptotics.IsBigO.trans_isLittleO ?_ hstep.isLittleO)
  refine .of_bound μ⁻¹ (hnear.mono fun l' ⟨hgl, hwl, hdl'⟩ ↦ ?_)
  have h := hgl.mul_norm_sub_le_of_isMinOn (mem_univ _) (mem_univ _) hwl
    (hasFDerivAt_timeSlice hdl').hasFDerivWithinAt
  simp only [hut, hzero, sub_zero, zero_apply]
  rw [← div_eq_inv_mul, le_div_iff₀' hμ]
  simpa [u, sub_sub, stationarityMap_def] using h

/-- The derivative of a strongly convex minimizer, as an equation for `fderiv`. -/
theorem fderiv_argmin_of_strongConvexOn (hμ : 0 < μ)
    (hg : ∀ᶠ l' in 𝓝 l, StrongConvexOn univ μ fun v ↦ g (l', v))
    (hw : ∀ᶠ l' in 𝓝 l, IsMinOn (fun v ↦ g (l', v)) univ (w l'))
    (hd : ∀ᶠ p in 𝓝 (l, w l), DifferentiableAt ℝ g p)
    (hs : DifferentiableAt ℝ (stationarityMap g) (l, w l)) :
    fderiv ℝ w l = -((spatialFDeriv (𝕜 := ℝ) (stationarityMap g) (w l) l).inverse ∘L
      (fderiv ℝ (stationarityMap g) (l, w l) ∘L .inl ℝ Λ W)) :=
  (hasFDerivAt_argmin_of_strongConvexOn hμ hg hw hd hs).fderiv

/-- **The implicit hypergradient.** Under the hypotheses of
`TauCeti.hasFDerivAt_argmin_of_strongConvexOn`, if the outer objective `E` is differentiable at
`(l, w l)`, then `l' ↦ E (l', w l')` has derivative
`TauCeti.implicitHypergradient g E (w l) l = ∂_l E - ∂_w E ∘ H⁻¹ ∘ M` at `l`. -/
theorem hasFDerivAt_comp_argmin_of_strongConvexOn {E : Λ × W → Y} (hμ : 0 < μ)
    (hg : ∀ᶠ l' in 𝓝 l, StrongConvexOn univ μ fun v ↦ g (l', v))
    (hw : ∀ᶠ l' in 𝓝 l, IsMinOn (fun v ↦ g (l', v)) univ (w l'))
    (hd : ∀ᶠ p in 𝓝 (l, w l), DifferentiableAt ℝ g p)
    (hs : DifferentiableAt ℝ (stationarityMap g) (l, w l))
    (hE : DifferentiableAt ℝ E (l, w l)) :
    HasFDerivAt (fun l' ↦ E (l', w l')) (implicitHypergradient g E (w l) l) l := by
  refine (HasFDerivAt.superposition (A := fun l' v ↦ E (l', v)) hE.hasFDerivAt
    (hasFDerivAt_argmin_of_strongConvexOn hμ hg hw hd hs)).congr_fderiv ?_
  rw [implicitHypergradient_def, ← spatialFDeriv_def, comp_neg, sub_eq_add_neg]

end TauCeti
