/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Mixed derivatives of a parametric map

For a map `F : P × E → F'` with the minimum smoothness needed for symmetric second derivatives,
differentiating its spatial Jacobian in a parameter direction at `p₀` is the spatial derivative
of its velocity in that direction at `p₀`. This is the mixed-partial identity needed to identify the
derivative of a parametric-family pullback with a Lie bracket. Over `ℝ` or `ℂ`, the required
smoothness is `C²`;
over a general nontrivially normed field, it is analyticity.

## Main definitions

* `spatialFDeriv`: the spatial Jacobian of a parametric map.
* `timeFDeriv`: the parameter velocity at a specified parameter value.

## Main results

* `hasDerivAt_parameterCurve`: the parameter velocity differentiates the corresponding parameter
  curve.
* `DifferentiableAt.timeFDeriv_lift`: a linear image of the parameter velocity of a
  reparametrized curve is the derivative of the curve scaled by the derivative of the time map.
* `timeFDeriv_uncurry_mul`: the time derivative of a product from a joint derivative of the
  first factor and the product, and a parameter-curve derivative of the second factor.
* `hasFDerivAt_timeSlice`: the spatial Jacobian differentiates the corresponding fixed-parameter
  slice.
* `hasFDerivAt_timeSlice_of_differentiableWithinAt`: on a product with open spatial factor, the
  spatial part of the within derivative differentiates the fixed-parameter slice.
* `fderiv_timeSlice`: the derivative of a fixed-parameter slice is its spatial Jacobian.
* `LipschitzWith.norm_spatialFDeriv_le`: a `q`-Lipschitz slice has spatial Jacobian of norm at
  most `q`, also at points of non-differentiability.
* `ContDiffOn.spatialFDeriv_of_isOpen`: the spatial derivative of a jointly `C^(n+1)` map is `C^n`.
* `ContDiffOn.fderiv_timeSlice_of_uniqueDiffOn_prod_isOpen`: the derivative of the fixed-parameter
  slice is `C^m` when the joint map is `C^n` with `m + 1 ≤ n`, including parameter boundaries.
* `TauCeti.norm_iteratedFDeriv_spatialFDeriv`: spatial derivative jets have the norms of
  the next jets of the fixed-parameter slice.
* `TauCeti.norm_iteratedFDeriv_prodMk_spatialFDeriv`: pairing a slice with its spatial derivative
  gives the maximum norm of two adjacent jets.
* `TauCeti.hasDerivAt_parameterCurve_uncurry`, `TauCeti.hasDerivAt_timeSlice_uncurry`: the same
  for a curried function `u`, as directional derivatives of `uncurry u`.
* `TauCeti.hasDerivAt_comp_prodMk`: the chain rule along a curve `s ↦ F (s, γ s)`.
* `DifferentiableAt.hasDerivAt_comp_diag`: differentiation along the diagonal from both slices.
* `TauCeti.hasFDerivAt_apply_snd_fst`: the derivative of `(x, (t, e)) ↦ F t x`, in terms of the
  parameter velocity and the derivative of the slice `F t`.
* `ContDiffAt.deriv_parameterCurve_eventuallyEq_timeFDeriv`: near a point, the derivatives of the
  parameter curves are the parameter-velocity field.
* `ContDiffAt.differentiableAt_timeFDeriv`: the parameter-velocity field of a jointly `C²` map is
  differentiable, and `ContDiffAt.differentiableAt_deriv_snd` is the same statement for the
  partial derivative in a scalar second variable, differentiated in a normed first variable.
* `ContDiffAt.eventually_fderiv_comp`, `ContDiffAt.deriv_fderiv_comp`: for a family `g s`
  composed with a fixed map `h`, the differentials `d(g s ∘ h)_x` near the parameter `t`, and their
  parameter derivative at `t`, are those of `g s` at `h x`, composed with `Dh(x)`.
* `TauCeti.hasFDerivWithinAt_fderivWithin_slice`: mixed derivatives within a product of sets
  accumulated by their interiors, such as the ranges of models with corners.
* `TauCeti.hasFDerivAt_fderivWithin_slice`: the special case with an unrestricted normed parameter.
* `TauCeti.hasFDerivAt_spatialFDeriv`: mixed derivatives for a normed parameter space.
* `hasDerivAt_spatialFDeriv`: the spatial Jacobian differentiates to the spatial derivative of the
  parameter velocity.
* `TauCeti.fderiv_fderiv_slice_piLp_apply_comm`: the same for a coordinate of a map into a finite
  `L^p` product, differentiated before the parameter derivative is taken.
* `TauCeti.hasDerivAt_fderivWithin_slice`: the case of a scalar parameter of mixed derivatives
  within a set.
* `deriv_spatialFDeriv_apply`: the parameter derivative of the spatial Jacobian equals the
  derivative of the parameter-velocity field.
* `deriv_deriv_comm`: for a map of two scalar variables, the two iterated partial derivatives
  agree.
* `TauCeti.contDiffAt_deriv_slice_left`, `TauCeti.contDiff_deriv_slice_left`: the partial
  derivative in the first variable of a `C^(n+1)` map is `C^n`.
* `TauCeti.contDiffWithinAt_deriv_slice_left`: the same within a set.
* `TauCeti.deriv_deriv_slice_left`: **symmetry of the mixed partial derivatives**, the derivative
  in the second variable of the partial derivative in the first variable is the mixed second
  derivative in the directions `(1, 0)` and `(0, 1)`.

## References

* Sébastien Gouëzel, `Mathlib/Analysis/Calculus/FDeriv/Symmetric.lean`, theorem
  `ContDiffAt.isSymmSndFDerivAt`.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

noncomputable section

open Filter ContinuousLinearMap
open scoped ContDiff Topology

variable {𝕜 E F' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- Applying a differentiable family of continuous linear maps to a constant vector. -/
private theorem HasDerivAt.clm_apply_const {t : 𝕜} {c : 𝕜 → E →L[𝕜] F'}
    {c' : E →L[𝕜] F'} (hc : HasDerivAt c c' t) (u : E) :
    HasDerivAt (fun s => c s u) (c' u) t := by
  simpa only [map_zero, add_zero] using hc.clm_apply (hasDerivAt_const t u)

section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Applying a differentiable family of continuous linear maps to a constant vector. -/
private theorem HasFDerivAt.clm_apply_const {c : E → F' →L[𝕜] G}
    {c' : E →L[𝕜] F' →L[𝕜] G} {x : E} (hc : HasFDerivAt c c' x) (u : F') :
    HasFDerivAt (fun y => c y u) (c'.flip u) x := by
  simpa only [ContinuousLinearMap.comp_zero, zero_add] using
    hc.clm_apply (hasFDerivAt_const (x := x) u)

end

section Spatial

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]

/-- The spatial Jacobian of a parametric map at `x`, as a function of a normed-space
parameter. If `F` is not differentiable at `(t, x)`, its value at `t` is the junk value `0`. -/
def spatialFDeriv (F : P × E → F') (x : E) (t : P) : E →L[𝕜] F' :=
  (fderiv 𝕜 F (t, x)).comp (ContinuousLinearMap.inr 𝕜 P E)

/-- The spatial derivative as the restriction of the full derivative to the spatial factor. -/
theorem spatialFDeriv_def (F : P × E → F') (x : E) (t : P) :
    spatialFDeriv (𝕜 := 𝕜) F x t =
      (fderiv 𝕜 F (t, x)).comp (ContinuousLinearMap.inr 𝕜 P E) :=
  (rfl)

/-- The spatial derivative, as a function of the parameter. -/
theorem spatialFDeriv_eq (F : P × E → F') (x : E) :
    spatialFDeriv (𝕜 := 𝕜) F x = fun t =>
      (fderiv 𝕜 F (t, x)).comp (ContinuousLinearMap.inr 𝕜 P E) :=
  (rfl)

@[simp]
theorem spatialFDeriv_apply (F : P × E → F') (x : E) (t : P) (w : E) :
    spatialFDeriv (𝕜 := 𝕜) F x t w = fderiv 𝕜 F (t, x) (0, w) :=
  (rfl)

end Spatial

/-- The parameter velocity of a parametric map at `(t, x)`. If `F` is not differentiable there,
this is the junk value `0`. -/
def timeFDeriv (F : 𝕜 × E → F') (t : 𝕜) (x : E) : F' :=
  fderiv 𝕜 F (t, x) (1, 0)

@[simp]
theorem timeFDeriv_apply (F : 𝕜 × E → F') (t : 𝕜) (x : E) :
    timeFDeriv F t x = fderiv 𝕜 F (t, x) (1, 0) :=
  (rfl)

/-- The parameter velocity, as a function of the spatial variable. -/
theorem timeFDeriv_eq (F : 𝕜 × E → F') (t : 𝕜) :
    timeFDeriv F t = fun x => fderiv 𝕜 F (t, x) (1, 0) :=
  (rfl)

/-- The parameter velocity is the derivative of the parameter curve `fun s ↦ F (s, x)`. -/
theorem hasDerivAt_parameterCurve {F : 𝕜 × E → F'} {t : 𝕜} {x : E}
    (hF : DifferentiableAt 𝕜 F (t, x)) :
    HasDerivAt (fun s => F (s, x)) (timeFDeriv F t x) t := by
  simpa only [timeFDeriv_apply, Function.comp_def, ContinuousLinearMap.inl_apply] using
    hF.hasFDerivAt.comp_hasDerivAt t (hasFDerivAt_prodMk_left t x).hasDerivAt

/-- If the linear image of a parameter curve agrees locally with a reparametrized curve,
its velocity is the velocity of that curve scaled by the derivative of the time map. -/
theorem DifferentiableAt.timeFDeriv_lift {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [Module 𝕜 G] [ContinuousAdd G] [ContinuousSMul 𝕜 G] [T2Space G]
    {F : 𝕜 × E → F'} {s : 𝕜} {k : E} {D : G} {L : F' →L[𝕜] G}
    {C : 𝕜 → G} {τ : 𝕜 → 𝕜} {τ' : 𝕜} (hF : DifferentiableAt 𝕜 F (s, k))
    (hτ : HasDerivAt τ τ' s) (hC : HasDerivAt C D (τ s))
    (heq : ∀ᶠ r in 𝓝 s, L (F (r, k)) = C (τ r)) :
    L (timeFDeriv F s k) = τ' • D := by
  have hleft := L.comp_hasFDerivAt (hasDerivAt_parameterCurve hF).hasFDerivAt
  have hright := hC.hasFDerivAt.comp s hτ.hasFDerivAt
  simpa only [ContinuousLinearMap.comp_apply, toSpanSingleton_apply, one_smul] using
    hleft.hasDerivAt.unique (hright.congr_of_eventuallyEq heq).hasDerivAt

/-- The time derivative of a product of two parametric maps. The second factor need only
have a derivative along the parameter curve, provided the product is jointly differentiable. -/
theorem timeFDeriv_uncurry_mul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    {f g : 𝕜 → E → A} {t : 𝕜} {x : E} {g' : A}
    (hf : DifferentiableAt 𝕜 (Function.uncurry f) (t, x))
    (hfg : DifferentiableAt 𝕜 (Function.uncurry fun t x ↦ f t x * g t x) (t, x))
    (hg : HasDerivAt (fun s ↦ g s x) g' t) :
    timeFDeriv (Function.uncurry fun t x ↦ f t x * g t x) t x =
      timeFDeriv (Function.uncurry f) t x * g t x + f t x * g' :=
  (hasDerivAt_parameterCurve hfg).unique ((hasDerivAt_parameterCurve hf).mul hg)

/-- The spatial Jacobian is the derivative of the fixed-parameter slice `fun y ↦ F (t, y)`. -/
theorem hasFDerivAt_timeSlice {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {t : P} {x : E}
    (hF : DifferentiableAt 𝕜 F (t, x)) :
    HasFDerivAt (fun y => F (t, y)) (spatialFDeriv (𝕜 := 𝕜) F x t) x := by
  rw [spatialFDeriv_def]
  exact hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

/-- On an open spatial factor, differentiation of a fixed-parameter slice is the spatial
part of the derivative within the product set. -/
theorem hasFDerivAt_timeSlice_of_differentiableWithinAt
    {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {S : Set P} {U : Set E} {t : P} {x : E}
    (ht : t ∈ S) (hx : x ∈ U) (hU : IsOpen U)
    (hF : DifferentiableWithinAt 𝕜 F (S ×ˢ U) (t, x)) :
    HasFDerivAt (fun y ↦ F (t, y))
      ((fderivWithin 𝕜 F (S ×ˢ U) (t, x)).comp (ContinuousLinearMap.inr 𝕜 P E)) x :=
  (hF.hasFDerivWithinAt.comp x (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
    (fun _ hy ↦ ⟨ht, hy⟩)).hasFDerivAt (hU.mem_nhds hx)

/-- The derivative of the fixed-parameter slice `fun y ↦ F (t, y)` is its spatial Jacobian. -/
theorem fderiv_timeSlice {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {t : P} {x : E}
    (hF : DifferentiableAt 𝕜 F (t, x)) :
    fderiv 𝕜 (fun y => F (t, y)) x = spatialFDeriv (𝕜 := 𝕜) F x t :=
  TauCeti.fderiv_slice_right hF

/-- The spatial derivative of a family with a `q`-Lipschitz slice `fun y ↦ F (t, y)` has norm at
most `q` at every point. Where joint differentiability fails, the spatial derivative is zero. -/
theorem LipschitzWith.norm_spatialFDeriv_le {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {t : P} {q : NNReal} (hL : LipschitzWith q fun y ↦ F (t, y)) (x : E) :
    ‖spatialFDeriv (𝕜 := 𝕜) F x t‖ ≤ q := by
  by_cases hF : DifferentiableAt 𝕜 F (t, x)
  · exact (hasFDerivAt_timeSlice hF).le_of_lipschitz hL
  · simp [spatialFDeriv_def, fderiv_zero_of_not_differentiableAt hF]

section SpatialSlice

variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- With the first parameter fixed, differentiate a spatial differential applied to a
moving vector by differentiating both the differential and the vector. -/
theorem DifferentiableAt.hasDerivAt_fderiv_apply_zero_mk
    {q v : ℝ × ℝ → E} {P : ℝ × E → F'} {p : ℝ × ℝ}
    (hq : DifferentiableAt ℝ q p) (hv : DifferentiableAt ℝ v p)
    (hP : DifferentiableAt ℝ (fun x ↦ fderiv ℝ P (p.1, x)) (q p)) :
    HasDerivAt (fun r ↦ fderiv ℝ P (p.1, q (p.1, r)) (0, v (p.1, r)))
      (fderiv ℝ (fun x ↦ fderiv ℝ P (p.1, x)) (q p) (fderiv ℝ q p (0, 1)) (0, v p) +
        fderiv ℝ P (p.1, q p) (0, fderiv ℝ v p (0, 1))) p.2 := by
  obtain ⟨s, t⟩ := p
  have hPq := hP.hasFDerivAt.comp_hasDerivAt t (TauCeti.hasDerivAt_slice_right hq)
  have hv' := (hasDerivAt_const t (0 : ℝ)).prodMk (TauCeti.hasDerivAt_slice_right hv)
  simpa only [Function.comp_apply, Prod.mk.eta] using hPq.clm_apply hv'

end SpatialSlice

/-- Where the second-variable slice is locally `c • f`, its differential agrees with the
spatial differential of the full map, including the factor `c`. -/
theorem DifferentiableAt.fderiv_apply_zero_mk_of_eventuallyEq_smul
    {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {s : P} {k : E} {f : E → F'} {c : 𝕜}
    (hF : DifferentiableAt 𝕜 F (s, k))
    (heq : (fun l ↦ F (s, l)) =ᶠ[𝓝 k] c • f) (a : E) :
    fderiv 𝕜 F (s, k) (0, a) = c • fderiv 𝕜 f k a := by
  rw [hF.fderiv_apply_zero_mk, heq.fderiv_eq, fderiv_const_smul_field,
    Pi.smul_apply, smul_apply]

/-- The derivative of a spatial differential evaluated on a fixed vector scales by the
constant relating the two slices near the point. -/
theorem Filter.Eventually.fderiv_fderiv_slice_apply_zero_mk_of_eventuallyEq_smul
    {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {s : P} {k : E} {f : E → F'} {c : 𝕜}
    (hF : ∀ᶠ l in 𝓝 k, DifferentiableAt 𝕜 F (s, l))
    (hDF : DifferentiableAt 𝕜 (fun l ↦ fderiv 𝕜 F (s, l)) k)
    (heq : (fun l ↦ F (s, l)) =ᶠ[𝓝 k] c • f) (a v : E) :
    fderiv 𝕜 (fun l ↦ fderiv 𝕜 F (s, l)) k a (0, v) =
      c • fderiv 𝕜 (fun l ↦ fderiv 𝕜 f l v) k a := by
  have hnear : (fun l ↦ fderiv 𝕜 F (s, l) (0, v)) =ᶠ[𝓝 k]
      c • (fun l ↦ fderiv 𝕜 f l v) := by
    filter_upwards [hF, heq.eventuallyEq_nhds] with l hl hel
    exact hl.fderiv_apply_zero_mk_of_eventuallyEq_smul hel v
  rw [← TauCeti.fderiv_clm_apply_const_apply hDF (0, v) a, hnear.fderiv_eq,
    fderiv_const_smul_field, Pi.smul_apply, smul_apply]

/-- A jointly `Cⁿ` map with `1 ≤ n` is differentiable at nearby points of its
second-variable slice. -/
theorem ContDiffAt.eventually_differentiableAt_timeSlice
    {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {s : P} {k : E} {n : ℕ∞ω} (hF : ContDiffAt 𝕜 n F (s, k))
    (hn : 1 ≤ n) :
    ∀ᶠ l in 𝓝 k, DifferentiableAt 𝕜 F (s, l) := by
  have hs : ContinuousAt (fun l : E ↦ (s, l)) k :=
    continuousAt_const.prodMk continuousAt_id
  exact hs.eventually (hF.eventually_differentiableAt hn)

namespace TauCeti

section SpatialRegularity

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]

/-- A fixed-parameter slice inherits pointwise smoothness on an open joint domain. -/
theorem _root_.ContDiffOn.contDiffAt_timeSlice {n : ℕ∞ω} {f : P × E → F'}
    {W : Set (P × E)} (hf : ContDiffOn 𝕜 n f W) (hW : IsOpen W)
    {t : P} {p : E} (hz : (t, p) ∈ W) :
    ContDiffAt 𝕜 n (fun q ↦ f (t, q)) p :=
  (hf.contDiffAt (hW.mem_nhds hz)).fun_comp p (contDiff_prodMk_right t).contDiffAt

/-- Spatial differentiation loses one derivative at a point. -/
theorem _root_.ContDiffAt.spatialFDeriv {m n : ℕ∞ω} {f : P × E → F'}
    {z : P × E} (hf : ContDiffAt 𝕜 n f z) (hmn : m + 1 ≤ n) :
    ContDiffAt 𝕜 m (fun w ↦ spatialFDeriv (𝕜 := 𝕜) f w.2 w.1) z := by
  simp only [spatialFDeriv_def]
  exact (hf.fderiv_right hmn).clm_comp contDiffAt_const

/-- Spatial differentiation loses one derivative on an open joint domain. -/
theorem _root_.ContDiffOn.spatialFDeriv_of_isOpen {m n : ℕ∞ω} {f : P × E → F'}
    {W : Set (P × E)} (hf : ContDiffOn 𝕜 n f W) (hW : IsOpen W) (hmn : m + 1 ≤ n) :
    ContDiffOn 𝕜 m (fun z ↦ spatialFDeriv (𝕜 := 𝕜) f z.2 z.1) W := by
  simp only [spatialFDeriv_def]
  exact (hf.fderiv_of_isOpen hW hmn).clm_comp contDiffOn_const

/-- The fixed-parameter slice derivative is `C^m` on a product of a parameter set with unique
derivatives and an open spatial set, when the joint map is `C^n` and `m + 1 ≤ n`. -/
theorem _root_.ContDiffOn.fderiv_timeSlice_of_uniqueDiffOn_prod_isOpen
    {m n : ℕ∞ω} {f : P × E → F'} {S : Set P} {U : Set E}
    (hf : ContDiffOn 𝕜 n f (S ×ˢ U)) (hS : UniqueDiffOn 𝕜 S) (hU : IsOpen U)
    (hmn : m + 1 ≤ n) :
    ContDiffOn 𝕜 m (fun z ↦ fderiv 𝕜 (fun y ↦ f (z.1, y)) z.2) (S ×ˢ U) := by
  have h₁ : 1 ≤ n := le_trans (by simp) hmn
  refine ((hf.fderivWithin (hS.prod hU.uniqueDiffOn) hmn).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr 𝕜 P E))).congr ?_
  intro z hz
  exact (hasFDerivAt_timeSlice_of_differentiableWithinAt hz.1 hz.2 hU
    (hf.differentiableOn (zero_lt_one.trans_le h₁).ne' z hz)).fderiv

/-- The spatial derivative's `k`-th jet norm is the fixed-parameter slice's next jet norm. -/
theorem norm_iteratedFDeriv_spatialFDeriv {k : ℕ} {f : P × E → F'}
    {t : P} {p : E} (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt 𝕜 f (t, q)) :
    ‖iteratedFDeriv 𝕜 k (fun q ↦ spatialFDeriv (𝕜 := 𝕜) f q t) p‖ =
      ‖iteratedFDeriv 𝕜 (k + 1) (fun q ↦ f (t, q)) p‖ := by
  have heq : (fun q ↦ spatialFDeriv (𝕜 := 𝕜) f q t) =ᶠ[𝓝 p]
      fderiv 𝕜 (fun q ↦ f (t, q)) := hf.mono fun _ hq ↦ (fderiv_timeSlice hq).symm
  rw [(heq.iteratedFDeriv 𝕜 k).eq_of_nhds, norm_iteratedFDeriv_fderiv]

/-- Pairing a slice with its spatial derivative gives the maximum of adjacent jet norms.
Only the slice is required to be smooth; joint differentiability is needed near the point
solely to identify the spatial derivative. -/
theorem norm_iteratedFDeriv_prodMk_spatialFDeriv {k : ℕ} {n : ℕ∞ω} {f : P × E → F'}
    {t : P} {p : E} (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt 𝕜 f (t, q))
    (hslice : ContDiffAt 𝕜 n (fun q ↦ f (t, q)) p) (hkn : (k : ℕ∞ω) + 1 ≤ n) :
    ‖iteratedFDeriv 𝕜 k (fun q ↦ (f (t, q), spatialFDeriv (𝕜 := 𝕜) f q t)) p‖ =
      max ‖iteratedFDeriv 𝕜 k (fun q ↦ f (t, q)) p‖
        ‖iteratedFDeriv 𝕜 (k + 1) (fun q ↦ f (t, q)) p‖ := by
  have heq : (fun q ↦ spatialFDeriv (𝕜 := 𝕜) f q t) =ᶠ[𝓝 p]
      fderiv 𝕜 (fun q ↦ f (t, q)) := hf.mono fun _ hq ↦ (fderiv_timeSlice hq).symm
  rw [iteratedFDeriv_prodMk (hslice.of_le (le_self_add.trans hkn))
    ((hslice.fderiv_right hkn).congr_of_eventuallyEq heq) le_rfl,
    ContinuousMultilinearMap.opNorm_prod, norm_iteratedFDeriv_spatialFDeriv hf]

/-- On an open joint domain, the paired slice has the maximum of two adjacent jet norms. -/
theorem _root_.ContDiffOn.norm_iteratedFDeriv_prodMk_spatialFDeriv
    {k : ℕ} {f : P × E → F'} {W : Set (P × E)}
    (hf : ContDiffOn 𝕜 (k + 1) f W) (hW : IsOpen W) {t : P} {p : E}
    (hz : (t, p) ∈ W) :
    ‖iteratedFDeriv 𝕜 k (fun q ↦ (f (t, q), spatialFDeriv (𝕜 := 𝕜) f q t)) p‖ =
      max ‖iteratedFDeriv 𝕜 k (fun q ↦ f (t, q)) p‖
        ‖iteratedFDeriv 𝕜 (k + 1) (fun q ↦ f (t, q)) p‖ := by
  apply TauCeti.norm_iteratedFDeriv_prodMk_spatialFDeriv
    (hslice := hf.contDiffAt_timeSlice hW hz) (hkn := le_rfl)
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    (hW.mem_nhds hz)] with q hq
  exact (hf.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)

end SpatialRegularity

/-- For a function `u` of a scalar parameter and a spatial variable, the derivative of the
parameter curve `s ↦ u s x` is the derivative of `uncurry u` in the direction `(1, 0)`. This is
`hasDerivAt_parameterCurve` for `uncurry u`, with the parameter velocity unfolded. -/
theorem hasDerivAt_parameterCurve_uncurry {u : 𝕜 → E → F'} {t : 𝕜} {x : E}
    (hu : DifferentiableAt 𝕜 (Function.uncurry u) (t, x)) :
    HasDerivAt (fun s ↦ u s x) (fderiv 𝕜 (Function.uncurry u) (t, x) (1, 0)) t := by
  simpa only [Function.uncurry_apply_pair, timeFDeriv_apply] using hasDerivAt_parameterCurve hu

/-- For a function `u` of a parameter and a scalar spatial variable, the derivative of the
fixed-parameter slice `u t` is the derivative of `uncurry u` in the direction `(0, 1)`. This is
`hasFDerivAt_timeSlice` for `uncurry u`, with the spatial Jacobian applied to `1`. -/
theorem hasDerivAt_timeSlice_uncurry {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {u : P → 𝕜 → F'} {t : P} {x : 𝕜} (hu : DifferentiableAt 𝕜 (Function.uncurry u) (t, x)) :
    HasDerivAt (u t) (fderiv 𝕜 (Function.uncurry u) (t, x) (0, 1)) x := by
  simpa only [Function.uncurry_apply_pair, spatialFDeriv_apply] using
    (hasFDerivAt_timeSlice hu).hasDerivAt

/-- **The chain rule along a curve.** If `F` is differentiable at `(t, γ t)` and `γ` has velocity
`v` at `t`, then `s ↦ F (s, γ s)` has derivative the parameter velocity of `F` plus its spatial
Jacobian applied to `v`. -/
theorem hasDerivAt_comp_prodMk {F : 𝕜 × E → F'} {γ : 𝕜 → E} {v : E} {t : 𝕜}
    (hF : DifferentiableAt 𝕜 F (t, γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ F (s, γ s))
      (timeFDeriv F t (γ t) + spatialFDeriv (𝕜 := 𝕜) F (γ t) t v) t := by
  refine (hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hγ)).congr_deriv ?_
  rw [timeFDeriv_apply, spatialFDeriv_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- The derivative along the diagonal is the sum of the derivatives of the two slices. -/
theorem _root_.DifferentiableAt.hasDerivAt_comp_diag {F : 𝕜 × 𝕜 → F'} {t : 𝕜} {a b : F'}
    (hF : DifferentiableAt 𝕜 F (t, t))
    (ha : HasDerivAt (fun s ↦ F (s, t)) a t) (hb : HasDerivAt (fun s ↦ F (t, s)) b t) :
    HasDerivAt (fun s ↦ F (s, s)) (a + b) t := by
  have hleft := (hasDerivAt_parameterCurve hF).unique ha
  have hright := (hasFDerivAt_timeSlice hF).hasDerivAt.unique hb
  simpa only [id_eq, hleft, hright] using hasDerivAt_comp_prodMk hF (hasDerivAt_id t)

/-- A scalar function `F(t, x)` of a parameter and a point, viewed as a function of
`(x, (t, e))` that ignores the extra coordinate `e`, has derivative
`(δx, δt, δe) ↦ ∂_t F(t, x) δt + d(F t)(x) δx` where it is differentiable. -/
theorem hasFDerivAt_apply_snd_fst {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {F : 𝕜 → E → 𝕜} {t : 𝕜} {x : E}
    (hF : DifferentiableAt 𝕜 (Function.uncurry F) (t, x)) (e : G) :
    HasFDerivAt (fun y : E × (𝕜 × G) ↦ F y.2.1 y.1)
      (timeFDeriv (Function.uncurry F) t x • (fst 𝕜 𝕜 G).comp (snd 𝕜 E (𝕜 × G)) +
        (fderiv 𝕜 (F t) x).comp (fst 𝕜 E (𝕜 × G))) (x, (t, e)) := by
  have hpair : HasFDerivAt (fun y : E × (𝕜 × G) ↦ (y.2.1, y.1))
      (((fst 𝕜 𝕜 G).comp (snd 𝕜 E (𝕜 × G))).prod (fst 𝕜 E (𝕜 × G))) (x, (t, e)) :=
    hasFDerivAt_snd.fst.prodMk hasFDerivAt_fst
  have hspatial : spatialFDeriv (Function.uncurry F) x t = fderiv 𝕜 (F t) x :=
    (fderiv_timeSlice hF).symm
  refine (hF.hasFDerivAt.comp (x, (t, e)) hpair).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  -- Split `(δt, δx)` into its time and space components.
  have hsplit : ((w.2.1, w.1) : 𝕜 × E) = w.2.1 • ((1 : 𝕜), (0 : E)) + (0, w.1) := by simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [hsplit, map_add, map_smul, ← timeFDeriv_apply, ← spatialFDeriv_apply, hspatial]
  simp [mul_comm]

private theorem exists_hasFDerivWithinAt_fderivWithin_nhds
    {F : E → F'} {s : Set E} {x : E} (hF : ContDiffWithinAt 𝕜 2 F s x) (hx : x ∈ s) :
    ∃ u, IsOpen u ∧ x ∈ u ∧ ∀ y ∈ s ∩ u,
      HasFDerivWithinAt F (fderivWithin 𝕜 F s y) s y := by
  obtain ⟨u, hu, hxu, hFu⟩ := hF.contDiffOn' (m := 1 + 1) (by norm_num) (by simp)
  rw [Set.insert_eq_of_mem hx] at hFu
  refine ⟨u, hu, hxu, fun y hy ↦ ?_⟩
  exact (((hFu.differentiableOn (by simp)) y hy).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin s (hu.mem_nhds hy.2))).hasFDerivWithinAt

/-- **Mixed derivatives within a product set.** If `F` is sufficiently smooth within
`r ×ˢ s` at `(p, x)`, both sets have unique derivatives, and both points belong to their
sets and to the closures of the interiors, the two orders of slice differentiation agree.

Over `ℝ` or `ℂ` the required smoothness is `C²`. The ranges of models with corners satisfy
the set hypotheses. -/
theorem hasFDerivWithinAt_fderivWithin_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {r : Set P} {s : Set E} {p : P} {x : E}
    (hF : ContDiffWithinAt 𝕜 (minSmoothness 𝕜 2) F (r ×ˢ s) (p, x))
    (hr : UniqueDiffOn 𝕜 r) (hp : p ∈ closure (interior r)) (h'p : p ∈ r)
    (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ closure (interior s)) (h'x : x ∈ s) :
    HasFDerivWithinAt (fun q ↦ fderivWithin 𝕜 (fun y ↦ F (q, y)) s x)
      (fderivWithin 𝕜 (fun y ↦ fderivWithin 𝕜 (fun q ↦ F (q, y)) r p) s x).flip r p := by
  set S : Set (P × E) := r ×ˢ s
  have hS : UniqueDiffOn 𝕜 S := hr.prod hs
  have hpx : (p, x) ∈ S := ⟨h'p, h'x⟩
  have hpx' : (p, x) ∈ closure (interior S) := by
    simp only [S, interior_prod_eq, closure_prod_eq]
    exact ⟨hp, hx⟩
  set D := fderivWithin 𝕜 F S
  have h2 : (1 : WithTop ℕ∞) + 1 ≤ minSmoothness 𝕜 2 :=
    le_trans (by norm_num) le_minSmoothness
  obtain ⟨u, hu, hxu, hdiff⟩ := exists_hasFDerivWithinAt_fderivWithin_nhds
    (hF.of_le le_minSmoothness) hpx
  have hD : HasFDerivWithinAt D (fderivWithin 𝕜 D S (p, x)) S (p, x) :=
    ((hF.fderivWithin_right (m := 1) hS h2 hpx).differentiableWithinAt
      one_ne_zero).hasFDerivWithinAt
  have hsymm := hF.isSymmSndFDerivWithinAt le_rfl hS hpx' hpx
  -- Near `p`, the spatial derivative of the slice through `(q, x)` is read off from `D (q, x)`.
  have hslice : (fun q ↦ fderivWithin 𝕜 (fun y ↦ F (q, y)) s x) =ᶠ[𝓝[r] p]
      fun q ↦ (D (q, x)).comp (inr 𝕜 P E) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hu.mem_nhds hxu))] with q hqr hq
    exact ((hdiff (q, x) ⟨⟨hqr, h'x⟩, hq⟩).comp x
      (hasFDerivAt_prodMk_right q x).hasFDerivWithinAt
      (fun y hy ↦ ⟨hqr, hy⟩)).fderivWithin (hs x h'x)
  have hleft : HasFDerivWithinAt (fun q ↦ (D (q, x)).comp (inr 𝕜 P E))
      (((compL 𝕜 E (P × E) F').flip (inr 𝕜 P E)).comp
        ((fderivWithin 𝕜 D S (p, x)).comp (inl 𝕜 P E))) r p :=
    ((compL 𝕜 E (P × E) F').flip (inr 𝕜 P E)).hasFDerivAt.comp_hasFDerivWithinAt p
      (hD.comp p (hasFDerivAt_prodMk_left p x).hasFDerivWithinAt fun _ hq ↦
        Set.mk_mem_prod hq h'x)
  -- Near `x` in `s`, the parameter derivative at `p` is read off from `D (p, y)`.
  have hvel : (fun y ↦ fderivWithin 𝕜 (fun q ↦ F (q, y)) r p) =ᶠ[𝓝[s] x]
      fun y ↦ (D (p, y)).comp (inl 𝕜 P E) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hu.mem_nhds hxu))] with y hy hyu
    exact ((hdiff (p, y) ⟨⟨h'p, hy⟩, hyu⟩).comp p
      (hasFDerivAt_prodMk_left p y).hasFDerivWithinAt
      (fun _ hq ↦ Set.mk_mem_prod hq hy)).fderivWithin (hr p h'p)
  have hright : HasFDerivWithinAt (fun y ↦ (D (p, y)).comp (inl 𝕜 P E))
      (((compL 𝕜 P (P × E) F').flip (inl 𝕜 P E)).comp
        ((fderivWithin 𝕜 D S (p, x)).comp (inr 𝕜 P E))) s x :=
    ((compL 𝕜 P (P × E) F').flip (inl 𝕜 P E)).hasFDerivAt.comp_hasFDerivWithinAt x
      (hD.comp x (hasFDerivAt_prodMk_right p x).hasFDerivWithinAt fun _ hy ↦
        Set.mk_mem_prod h'p hy)
  rw [hvel.fderivWithin_eq (mem_of_mem_nhdsWithin h'x hvel), hright.fderivWithin (hs x h'x)]
  refine (hleft.congr_of_eventuallyEq hslice
    (mem_of_mem_nhdsWithin h'p hslice)).congr_fderiv ?_
  ext h w
  simpa using hsymm (h, 0) (0, w)

/-- Differentiating a spatial slice in a normed-space parameter commutes with taking
the spatial derivative within its domain. -/
theorem hasFDerivAt_fderivWithin_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {s : Set E} {p : P} {x : E}
    (hF : ContDiffWithinAt 𝕜 (minSmoothness 𝕜 2) F (Set.univ ×ˢ s) (p, x))
    (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ closure (interior s)) (h'x : x ∈ s) :
    HasFDerivAt (fun q ↦ fderivWithin 𝕜 (fun y ↦ F (q, y)) s x)
      (fderivWithin 𝕜 (fun y ↦ fderiv 𝕜 (fun q ↦ F (q, y)) p) s x).flip p := by
  simpa only [fderivWithin_univ, hasFDerivWithinAt_univ] using
    hasFDerivWithinAt_fderivWithin_slice hF uniqueDiffOn_univ (by simp) (Set.mem_univ p) hs hx h'x

/-- For a jointly sufficiently smooth map with a normed parameter space, differentiating the
spatial derivative in the parameter is the spatial derivative of the parameter derivative.
The derivative in each argument is taken with the other argument fixed. -/
theorem hasFDerivAt_spatialFDeriv {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {p : P} {x : E}
    (hF : ContDiffAt 𝕜 (minSmoothness 𝕜 2) F (p, x)) :
    HasFDerivAt (fun q ↦ fderiv 𝕜 (fun y ↦ F (q, y)) x)
      (fderiv 𝕜 (fun y ↦ fderiv 𝕜 (fun q ↦ F (q, y)) p) x).flip p := by
  have h := hasFDerivAt_fderivWithin_slice (𝕜 := 𝕜) (F := F) (s := Set.univ) (p := p) (x := x)
    (by rwa [Set.univ_prod_univ, contDiffWithinAt_univ]) uniqueDiffOn_univ (by simp)
    (Set.mem_univ x)
  simpa only [fderivWithin_univ] using h

/-- The parameter derivative of a jointly `C²` map, applied to a fixed direction, is
spatially differentiable. Its derivative is evaluation of the spatial derivative of the
parameter-derivative family at that direction. -/
theorem hasFDerivAt_parameterFDeriv_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {p : P} {x : E} (hF : ContDiffAt 𝕜 2 F (p, x)) (h : P) :
    HasFDerivAt (fun y ↦ fderiv 𝕜 (fun q ↦ F (q, y)) p h)
      ((fderiv 𝕜 (fun y ↦ fderiv 𝕜 (fun q ↦ F (q, y)) p) x).flip h) x := by
  have hswap : ContDiffAt 𝕜 2 (Function.uncurry fun y q ↦ F (q, y)) (x, p) :=
    hF.comp (x, p) (contDiffAt_snd.prodMk contDiffAt_fst)
  exact ((hswap.fderiv (m := 1) contDiffAt_const (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply_const h

/-- **Mixed partial derivatives commute.** For a map of two variables with the minimum smoothness
needed for symmetric second derivatives, differentiating in the second variable in the direction
`v` and then in the first variable in the direction `h` agrees with differentiating in the
opposite order. -/
theorem fderiv_fderiv_slice_apply_comm {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {F : P × E → F'} {p : P} {x : E} (hF : ContDiffAt 𝕜 (minSmoothness 𝕜 2) F (p, x)) (h : P)
    (v : E) :
    fderiv 𝕜 (fun q ↦ fderiv 𝕜 (fun y ↦ F (q, y)) x v) p h =
      fderiv 𝕜 (fun y ↦ fderiv 𝕜 (fun q ↦ F (q, y)) p h) x v := by
  rw [((hasFDerivAt_spatialFDeriv hF).clm_apply_const v).fderiv,
    (hasFDerivAt_parameterFDeriv_apply (hF.of_le le_minSmoothness) h).fderiv]
  simp only [ContinuousLinearMap.flip_apply]

/-- **Mixed partial derivatives of a coordinate commute.** For a map `F` into a finite `L^p`
product with the minimum smoothness needed for symmetric second derivatives, differentiating the
coordinate `i` of `F` in the second variable in the direction `v` and then in the first variable
in the direction `h` is the derivative in the direction `v` of the coordinate `i` of the
derivative of `F` in the first variable in the direction `h`. -/
theorem fderiv_fderiv_slice_piLp_apply_comm {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace 𝕜 (β i)] {r : ENNReal} [Fact (1 ≤ r)]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] {F : P × E → PiLp r β} {p : P} {x : E}
    (hF : ContDiffAt 𝕜 (minSmoothness 𝕜 2) F (p, x)) (i : ι) (h : P) (v : E) :
    fderiv 𝕜 (fun q ↦ fderiv 𝕜 (fun y ↦ F (q, y) i) x v) p h =
      fderiv 𝕜 (fun y ↦ fderiv 𝕜 (fun q ↦ F (q, y)) p h i) x v := by
  have hi : ContDiffAt 𝕜 (minSmoothness 𝕜 2) (fun qy ↦ F qy i) (p, x) :=
    (PiLp.proj (𝕜 := 𝕜) r β i).contDiff.contDiffAt.comp (g := fun y : PiLp r β ↦ y i) _ hF
  rw [fderiv_fderiv_slice_apply_comm hi h v]
  -- Near `x`, the parameter derivative of the coordinate is the coordinate of the derivative.
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt 𝕜 1 F (p, y) :=
    (continuous_const.prodMk continuous_id : Continuous fun y : E ↦ (p, y)).continuousAt.eventually
      ((hF.of_le (le_minSmoothness.trans' (by norm_num))).eventually (by simp))
  have heq : (fun y ↦ fderiv 𝕜 (fun q ↦ F (q, y) i) p h) =ᶠ[𝓝 x]
      fun y ↦ fderiv 𝕜 (fun q ↦ F (q, y)) p h i := by
    filter_upwards [hev] with y hy
    exact ((hy.differentiableAt one_ne_zero).hasFDerivAt_slice_fst.differentiableAt :
      DifferentiableAt 𝕜 (fun q ↦ F (q, y)) p).fderiv_piLp_apply i h
  rw [heq.fderiv_eq]

/-- **Mixed derivatives within a set, scalar parameter.** The case `P = 𝕜` of
`hasFDerivAt_fderivWithin_slice`, with the parameter derivative written as `deriv`. -/
theorem hasDerivAt_fderivWithin_slice {F : 𝕜 × E → F'} {s : Set E} {t : 𝕜} {x : E}
    (hF : ContDiffWithinAt 𝕜 (minSmoothness 𝕜 2) F (Set.univ ×ˢ s) (t, x))
    (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ closure (interior s)) (h'x : x ∈ s) :
    HasDerivAt (fun r ↦ fderivWithin 𝕜 (fun y ↦ F (r, y)) s x)
      (fderivWithin 𝕜 (fun y ↦ _root_.deriv (fun r ↦ F (r, y)) t) s x) t := by
  refine (hasFDerivAt_fderivWithin_slice hF hs hx h'x).hasDerivAt.congr_deriv ?_
  -- The parameter derivatives `y ↦ ∂ᵣ F (r, y)` at `t` vary differentiably with `y` in `s`.
  have hswap : ContDiffWithinAt 𝕜 (minSmoothness 𝕜 2) (Function.uncurry fun y r ↦ F (r, y))
      (s ×ˢ Set.univ) (x, t) :=
    hF.comp (x, t) (contDiffWithinAt_snd.prodMk contDiffWithinAt_fst)
      fun z hz ↦ Set.mk_mem_prod (Set.mem_univ z.2) hz.1
  have hdiff : DifferentiableWithinAt 𝕜 (fun y ↦ fderiv 𝕜 (fun r ↦ F (r, y)) t) s x := by
    simpa only [fderivWithin_univ] using
      ((hswap.fderivWithin (m := 1) contDiffWithinAt_const uniqueDiffOn_univ
        (le_trans (by norm_num) le_minSmoothness) h'x (fun _ _ ↦ Set.mem_univ _)
        ).differentiableWithinAt one_ne_zero)
  simp only [← fderiv_apply_one_eq_deriv]
  rw [fderivWithin_clm_apply (hs x h'x) hdiff (differentiableWithinAt_const _)]
  simp

end TauCeti

namespace ContDiffAt

/-- Near `x`, the derivative of each parameter curve is the parameter-velocity field. -/
theorem deriv_parameterCurve_eventuallyEq_timeFDeriv {F : 𝕜 × E → F'} {t : 𝕜} {x : E}
    (hF : ContDiffAt 𝕜 1 F (t, x)) :
    (fun y ↦ _root_.deriv (fun s ↦ F (s, y)) t) =ᶠ[nhds x] timeFDeriv F t := by
  obtain ⟨w, hw, hFw⟩ := hF.contDiffOn (m := 1) le_rfl (by simp)
  have hdiff : ∀ᶠ z in nhds ((t, x) : 𝕜 × E), DifferentiableAt 𝕜 F z :=
    (hFw.differentiableOn one_ne_zero).eventually_differentiableAt hw
  have hsnd : ∀ᶠ y in nhds x, DifferentiableAt 𝕜 F (t, y) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hdiff
  filter_upwards [hsnd] with y hy
  exact (hasDerivAt_parameterCurve hy).deriv

/-- For a jointly `C²` parametric map, the parameter-velocity field is differentiable in the
spatial variable. -/
theorem differentiableAt_timeFDeriv {F : 𝕜 × E → F'} {t : 𝕜} {x : E}
    (hF : ContDiffAt 𝕜 2 F (t, x)) : DifferentiableAt 𝕜 (timeFDeriv F t) x := by
  rw [timeFDeriv_eq]
  exact ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).comp x
    (differentiableAt_const t |>.prodMk differentiableAt_id) |>.clm_apply
      (differentiableAt_const (1, 0))

/-- For a `C²` map at `(t, x)` with a scalar second factor, the partial derivative in the
second variable at `x` is differentiable in the first variable at `t`. -/
theorem differentiableAt_deriv_snd {g : E × 𝕜 → F'} {t : E} {x : 𝕜}
    (hg : ContDiffAt 𝕜 2 g (t, x)) :
    DifferentiableAt 𝕜 (fun s ↦ _root_.deriv (fun r ↦ g (s, r)) x) t :=
  ((hg.contDiffAt_deriv_snd (m := 1) le_rfl).differentiableAt one_ne_zero).comp
    (f := fun s ↦ (s, x)) t
    (differentiableAt_id.prodMk (differentiableAt_const x))

/-- **The chain rule for a family composed with a fixed map.** If `g` is jointly `C^n` at
`(t, h x)` with `1 ≤ n` and `h` is differentiable at `x`, then for all parameters `s` near `t` the
differential of `y ↦ g s (h y)` at `x` is that of `g s` at `h x`, composed with `Dh(x)`. -/
theorem eventually_fderiv_comp {P G : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {g : P → G → F'} {h : E → G} {t : P} {x : E}
    {n : ℕ∞ω} (hg : ContDiffAt 𝕜 n (Function.uncurry g) (t, h x)) (hh : DifferentiableAt 𝕜 h x)
    (hn : 1 ≤ n) :
    ∀ᶠ s in 𝓝 t, fderiv 𝕜 (fun y ↦ g s (h y)) x = (fderiv 𝕜 (g s) (h x)).comp (fderiv 𝕜 h x) := by
  have hev := (hg.of_le hn).eventually (by simp)
  have hcont : ContinuousAt (fun s : P ↦ (s, h x)) t := by fun_prop
  filter_upwards [hcont.eventually hev] with s hs
  exact fderiv_comp x
    ((hs.comp (h x) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero) hh

/-- **The parameter derivative of the differential of a family composed with a fixed map.** If `g`
is jointly `C²` at `(t, h x)` and `h` is differentiable at `x`, then the parameter derivative of
`s ↦ d(g s ∘ h)_x` at `t` is that of `s ↦ d(g s)_{h x}`, composed with `Dh(x)`. -/
theorem deriv_fderiv_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {g : 𝕜 → G → F'} {h : E → G} {t : 𝕜} {x : E}
    (hg : ContDiffAt 𝕜 2 (Function.uncurry g) (t, h x)) (hh : DifferentiableAt 𝕜 h x) :
    _root_.deriv (fun s ↦ fderiv 𝕜 (fun y ↦ g s (h y)) x) t =
      (_root_.deriv (fun s ↦ fderiv 𝕜 (g s) (h x)) t).comp (fderiv 𝕜 h x) := by
  have hD : DifferentiableAt 𝕜 (fun s ↦ fderiv 𝕜 (g s) (h x)) t := by
    have h1 := hg.fderiv_slice (m := 1) (by norm_num)
    have h2 : ContDiffAt 𝕜 1 (fun s : 𝕜 ↦ fderiv 𝕜 (g s) (h x)) t :=
      h1.comp (f := fun s : 𝕜 ↦ (s, h x)) t (by fun_prop)
    exact h2.differentiableAt one_ne_zero
  have hev : (fun s ↦ fderiv 𝕜 (fun y ↦ g s (h y)) x) =ᶠ[𝓝 t]
      fun s ↦ (fderiv 𝕜 (g s) (h x)).comp (fderiv 𝕜 h x) :=
    hg.eventually_fderiv_comp hh (by norm_num)
  rw [hev.deriv_eq]
  simpa using (hD.hasDerivAt.clm_comp (hasDerivAt_const t (fderiv 𝕜 h x))).deriv

end ContDiffAt

/-- At `t`, the spatial Jacobian has derivative the spatial derivative of the parameter velocity. -/
theorem hasDerivAt_spatialFDeriv {F : 𝕜 × E → F'} {t : 𝕜} {x : E}
    (hF : ContDiffAt 𝕜 (minSmoothness 𝕜 2) F (t, x)) :
    HasDerivAt (spatialFDeriv (𝕜 := 𝕜) F x) (fderiv 𝕜 (timeFDeriv F t) x) t := by
  have hSlice := (TauCeti.hasFDerivAt_spatialFDeriv hF).hasDerivAt
  have hcurve := (hF.of_le (le_trans (by norm_num) le_minSmoothness))
    |>.deriv_parameterCurve_eventuallyEq_timeFDeriv
  have hTime := (TauCeti.hasFDerivAt_parameterFDeriv_apply
    (hF.of_le le_minSmoothness) 1).congr_of_eventuallyEq
    (f₁ := timeFDeriv F t) (by
      simpa only [← fderiv_apply_one_eq_deriv] using
        hcurve.symm)
  have hnear : ∀ᶠ z in 𝓝 (t, x), DifferentiableAt 𝕜 F z :=
    ((hF.of_le (le_trans (by norm_num) le_minSmoothness)).eventually (by simp)).mono fun _ hz ↦
        hz.differentiableAt one_ne_zero
  have hSpatial := hSlice.congr_of_eventuallyEq (f₁ := spatialFDeriv (𝕜 := 𝕜) F x) (by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hnear] with s hs
    exact (fderiv_timeSlice hs).symm)
  simpa only [flip_apply, hTime.fderiv] using hSpatial

/-- If `W` is the parameter velocity of a jointly smooth family `G` at time `t` near `x`, then the
parameter derivative of the spatial Jacobian of `G` at `x` is the derivative of `W` at `x`. -/
theorem ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt {G : 𝕜 × E → F'}
    {W : E → F'} {t : 𝕜} {x : E} (hG : ContDiffAt 𝕜 (minSmoothness 𝕜 2) G (t, x))
    (hvel : ∀ᶠ z in 𝓝 x, HasDerivAt (fun u ↦ G (u, z)) (W z) t) :
    HasDerivAt (fun u ↦ fderiv 𝕜 (fun z ↦ G (u, z)) x) (fderiv 𝕜 W x) t := by
  have h := TauCeti.hasDerivAt_fderivWithin_slice (F := G) (s := Set.univ) (t := t) (x := x)
    (by rwa [Set.univ_prod_univ, contDiffWithinAt_univ]) uniqueDiffOn_univ (by simp)
    (Set.mem_univ x)
  simp only [fderivWithin_univ] at h
  have hW : (fun y ↦ _root_.deriv (fun r ↦ G (r, y)) t) =ᶠ[𝓝 x] W :=
    hvel.mono fun z hz ↦ hz.deriv
  rwa [hW.fderiv_eq] at h

/-- For a sufficiently smooth parametric map, the parameter derivative of its spatial Jacobian,
applied to `w`, is the spatial derivative of its parameter-velocity field applied to `w`. -/
theorem deriv_spatialFDeriv_apply {F : 𝕜 × E → F'} {t : 𝕜} {x w : E}
    (hF : ContDiffAt 𝕜 (minSmoothness 𝕜 2) F (t, x)) :
    _root_.deriv (fun s => spatialFDeriv (𝕜 := 𝕜) F x s w) t =
      fderiv 𝕜 (timeFDeriv F t) x w := by
  exact ((hasDerivAt_spatialFDeriv hF).clm_apply_const w).deriv

/-- **Iterated partial derivatives of a map of two scalar variables commute.** For a map
`g : 𝕜 × 𝕜 → F'` which is smooth enough at `(t, x)` for its second derivative to be symmetric,
differentiating the second partial derivative in the first variable gives the same value as
differentiating the first partial derivative in the second variable. -/
theorem deriv_deriv_comm {g : 𝕜 × 𝕜 → F'} {t x : 𝕜}
    (hg : ContDiffAt 𝕜 (minSmoothness 𝕜 2) g (t, x)) :
    _root_.deriv (fun s => _root_.deriv (fun r => g (s, r)) x) t =
      _root_.deriv (fun r => _root_.deriv (fun s => g (s, r)) t) x := by
  obtain ⟨w, hw, hgw⟩ :=
    hg.contDiffOn (m := 1) (le_trans (by norm_num) le_minSmoothness) (by simp)
  have hdiff : ∀ᶠ z in 𝓝 ((t, x) : 𝕜 × 𝕜), DifferentiableAt 𝕜 g z :=
    (hgw.differentiableOn one_ne_zero).eventually_differentiableAt hw
  have hfst : ∀ᶠ s in 𝓝 t, DifferentiableAt 𝕜 g (s, x) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hdiff
  have h₁ : (fun s => _root_.deriv (fun r => g (s, r)) x) =ᶠ[𝓝 t]
      fun s => spatialFDeriv (𝕜 := 𝕜) g x s 1 := by
    filter_upwards [hfst] with s hs
    rw [← fderiv_timeSlice hs, fderiv_apply_one_eq_deriv]
  have h₂ := (hg.of_le (le_trans (by norm_num) le_minSmoothness))
    |>.deriv_parameterCurve_eventuallyEq_timeFDeriv
  rw [h₁.deriv_eq, h₂.deriv_eq, deriv_spatialFDeriv_apply hg, fderiv_apply_one_eq_deriv]

namespace TauCeti

/-- If `u` is `C^(n+1)` at `(a, b)`, then its partial derivative in the first variable along the
vertical line through `a` is `C^n` at `b`. -/
theorem contDiffAt_deriv_slice_left {n : ℕ∞ω} {u : 𝕜 × E → F'} {a : 𝕜} {b : E}
    (hu : ContDiffAt 𝕜 (n + 1) u (a, b)) :
    ContDiffAt 𝕜 n (fun y ↦ _root_.deriv (fun s ↦ u (s, y)) a) b := by
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (hu.of_le le_add_self).deriv_parameterCurve_eventuallyEq_timeFDeriv
  rw [timeFDeriv_eq]
  exact ((hu.fderiv_right le_rfl).comp b (contDiff_prodMk_right a).contDiffAt).clm_apply
    contDiffAt_const

/-- If `u` is `C^(n+1)`, then its partial derivative in the first variable along every vertical
line is `C^n`. -/
theorem contDiff_deriv_slice_left {n : ℕ∞ω} {u : 𝕜 × E → F'} (hu : ContDiff 𝕜 (n + 1) u)
    (a : 𝕜) : ContDiff 𝕜 n (fun y ↦ _root_.deriv (fun s ↦ u (s, y)) a) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_deriv_slice_left hu.contDiffAt

/-- **The parameter derivative loses one derivative, within a set.** If `G` is `C^n` on `ℝ × s` at
`(t, u₀)`, then the parameter derivative `u ↦ ∂ᵣ G (r, u)` at `r = t` is `C^m` within `s` at `u₀`,
for `m + 1 ≤ n`. -/
theorem contDiffWithinAt_deriv_slice_left {m n : ℕ∞ω} {G : 𝕜 × E → F'} {s : Set E} {t : 𝕜}
    {u₀ : E} (hG : ContDiffWithinAt 𝕜 n G (Set.univ ×ˢ s) (t, u₀)) (hu₀ : u₀ ∈ s)
    (hmn : m + 1 ≤ n) :
    ContDiffWithinAt 𝕜 m (fun u ↦ _root_.deriv (fun r ↦ G (r, u)) t) s u₀ := by
  have h := ContDiffWithinAt.fderivWithin_apply (f := fun u r ↦ G (r, u)) (g := fun _ ↦ t)
    (k := fun _ ↦ (1 : 𝕜)) (t := Set.univ)
    (hG.comp (u₀, t) (contDiffWithinAt_snd.prodMk contDiffWithinAt_fst)
      fun z hz ↦ Set.mk_mem_prod (Set.mem_univ z.2) hz.1)
    contDiffWithinAt_const contDiffWithinAt_const uniqueDiffOn_univ hmn hu₀
    fun _ _ ↦ Set.mem_univ _
  simpa only [fderivWithin_univ, fderiv_apply_one_eq_deriv] using h

/-- **Symmetry of the mixed partial derivatives.** Near a point where `u` is `C²` (`C^ω` over a
field other than `ℝ` or `ℂ`), the derivative in the second variable of the partial derivative of
`u` in the first variable is the second derivative of `u` in the directions `(1, 0)` and
`(0, 1)`. -/
theorem deriv_deriv_slice_left {n : ℕ∞ω} {u : 𝕜 × 𝕜 → F'} {a t : 𝕜}
    (hu : ContDiffAt 𝕜 n u (a, t)) (hn : minSmoothness 𝕜 2 ≤ n) :
    _root_.deriv (fun r ↦ _root_.deriv (fun s ↦ u (s, r)) a) t =
      fderiv 𝕜 (fderiv 𝕜 u) (a, t) (1, 0) (0, 1) := by
  have h2 : ContDiffAt 𝕜 2 u (a, t) := hu.of_le (le_minSmoothness.trans hn)
  have hD : DifferentiableAt 𝕜 (fderiv 𝕜 u) (a, t) :=
    (h2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h := hasDerivAt_fderiv_apply_snd hD ((1 : 𝕜), (0 : 𝕜))
  rw [(h.congr_of_eventuallyEq
      (h2.of_le one_le_two).deriv_parameterCurve_eventuallyEq_timeFDeriv).deriv,
    hu.isSymmSndFDerivAt hn]

end TauCeti
