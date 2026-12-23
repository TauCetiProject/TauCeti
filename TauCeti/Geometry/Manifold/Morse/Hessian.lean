/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Calculus.SecondDerivative
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Index
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.ExtChartAt.Comp
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.CoordChange
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The critical Hessian on a manifold

The Hessian of a real function `f` at a critical point `x` of a manifold is a symmetric bilinear
form on the tangent space `TangentSpace I x`. Here it is defined as the second derivative of the
coordinate expression of `f` in the preferred extended chart at `x`; the tangent space at `x` is
the model vector space, so this is a continuous bilinear map on `TangentSpace I x`.

Away from critical points this second derivative depends on the chart (on a Riemannian manifold,
on the connection), because the second-order chain rule carries a first-order term. At a critical
point that term vanishes. The central result of this file is that, on a boundaryless manifold,
the critical Hessian of a `C²` function is then the pull-back of the Hessian computed in *any*
chart of the `C²` maximal atlas along the manifold derivative of that chart. In particular
nondegeneracy and the Morse index of a critical point may be computed in any such chart, and the
Morse index is the negative index of inertia of the critical Hessian.

## Main declarations

* `TauCeti.criticalHessian`: the Hessian at a point, as a bilinear form on its tangent space.
* `TauCeti.criticalHessian_apply_eq_fderiv_fderiv` and `TauCeti.fderiv_fderiv_comp_chartAt_symm`:
  the critical Hessian evaluated in the preferred chart via model-space casts (and on a manifold
  modelled on a real normed space).
* `TauCeti.criticalHessian_apply_eq_of_mem_maximalAtlas`: at a critical point the critical Hessian
  is the Hessian in an arbitrary chart of the maximal atlas, composed with the chart derivative.
* `TauCeti.toQuadraticMap_toBilinForm_criticalHessian_eq_comp_partialDiffeomorph`: at a critical
  point the critical Hessian is the Hessian of the coordinate expression in a partial
  diffeomorphism onto a normed space, such as a Darboux chart, composed with its derivative.
* `TauCeti.criticalHessian_apply_self_eq_hessianQuadraticForm_comp_symm` and
  `TauCeti.manifoldMorseIndex_eq_morseIndex_comp_symm`: at a critical point the critical Hessian,
  evaluated on a tangent vector, and the Morse index are those of the coordinate expression in such
  a partial diffeomorphism.
* `TauCeti.ker_criticalHessian_eq_comap_of_mem_maximalAtlas` and
  `TauCeti.finrank_ker_criticalHessian_eq_of_mem_maximalAtlas`: at a critical point the kernel of
  the critical Hessian is the preimage, under the chart derivative, of the kernel of the Hessian in
  any chart, so the two kernels have the same dimension.
* `ContMDiffAt.eventually_lt_of_criticalHessian_pos`: a positive-definite critical Hessian
  gives a strict local minimum for a `C²` function at an interior critical point of a
  finite-dimensional manifold.
* `ContMDiffAt.criticalHessian_self_nonneg_of_isLocalMin` and
  `ContMDiffAt.criticalHessian_self_nonpos_of_isLocalMax`: the necessary sign tests at an interior
  local extremum, without a metric or finite-dimensionality assumption.
* `IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_eq_finrank_of_isLocalMax`: at a
  nondegenerate interior local maximum the Morse index is the dimension.
* `TauCeti.IsMorse.apply_lt_of_forall_manifoldMorseIndex_eq_finrank`: a Morse function on a
  compact boundaryless manifold with a single critical point of index `dim M` has a strict maximum
  there.
* `TauCeti.criticalHessian_apply_swap`: the critical Hessian of a `C²` function is symmetric.
* `TauCeti.criticalHessian_apply_eq_mvfderiv`: at a critical point, differentiating `df(Y)`
  computes the Hessian against the value of the vector field `Y`.
* `TauCeti.mvfderiv_mvfderiv_extend_eq_criticalHessian`: at any interior point, differentiating
  `df(W)` along `v`, for `W` the vector field with constant coordinates `w` in the preferred chart,
  computes the Hessian `criticalHessian I f x v w`.
* `TauCeti.criticalHessian_mfderiv_apply_eq_zero`: the critical Hessian vanishes on directions
  tangent to a family of critical points.
* `TauCeti.criticalHessian_comp_apply`: the second-order chain rule at a critical point, for a
  `C²` map between boundaryless manifolds. `TauCeti.toQuadraticMap_toBilinForm_criticalHessian_comp`
  states it as an equality of quadratic forms precomposed with `dφ`.
* `TauCeti.criticalHessian_comp_snd_apply`: the critical Hessian of `(x, v) ↦ q v` on `M × V` is the
  second derivative of `q` on the second components.
  Its kernel is described by `TauCeti.criticalHessian_comp_snd_apply_eq_zero_iff`.
* `TauCeti.criticalHessian_mfderiv_eq_zero` and `TauCeti.range_mfderiv_le_radical_criticalHessian`:
  tangent vectors to a family of critical points lie in the kernel of the critical Hessian, which is
  the radical of its quadratic form (`TauCeti.radical_toQuadraticMap_toBilinForm_criticalHessian`).
* `TauCeti.isManifoldNondegenerateCriticalPoint_iff_criticalHessian`: an intrinsic
  characterization of nondegenerate critical points.
* `TauCeti.isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas` and
  `TauCeti.manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas`: nondegeneracy and the Morse index
  in an arbitrary chart.
* `TauCeti.eventually_manifoldMorseIndex_le`: the Morse index is lower semicontinuous on the
  critical set, read off from `TauCeti.eventually_morseIndex_le` in the preferred chart.
* `TauCeti.isMorseOn_iff_of_mem_maximalAtlas`: being Morse on a subset of a chart source, read in
  that chart.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_eq_zero_iff` and
  `TauCeti.manifoldMorseIndex_eq_finrank_iff`: definiteness
  tests for the extreme indices.
* `Module.Basis.criticalHessianMatrix`: the Gram matrix of the critical Hessian in a
  tangent-space basis, with determinant, inertia, and definiteness comparisons
  (`Module.Basis.criticalHessianMatrix_posDef_iff` and
  `Module.Basis.neg_criticalHessianMatrix_posDef_iff`).
* `TauCeti.exists_negDef_subspace_finrank_eq_manifoldMorseIndex`: the Morse
  index is attained by a negative-definite tangent subspace.
* `TauCeti.exists_posDef_subspace_finrank_eq_manifoldMorseIndex_neg`: the Morse index of `-f` is
  attained by a positive-definite tangent subspace.

## References

* The strict minimum test is adapted from Giada Franz's formalization in
  `riccardobrasca/ColdingMinicozziTheory`,
  `ForTauCeti/Geometry/Manifold/Riemannian/Hessian/SecondDerivativeTest.lean`.
* J. Milnor, *Morse Theory*, Princeton University Press, 1963, §2.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 1.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f g : M → ℝ} {x : M}

/-- The **critical Hessian** of a real function `f` at a point `x` of a manifold: the second
derivative at `extChartAt I x x` of the coordinate expression of `f` in the preferred extended
chart, as a bilinear form on the tangent space at `x`.

Like `TauCeti.manifoldMorseIndex`, the definition makes sense at every point and carries no
regularity hypotheses. At a critical point of a `C²` function on a manifold without boundary it is
intrinsic: `TauCeti.criticalHessian_apply_eq_of_mem_maximalAtlas` computes it in an arbitrary chart
there. At a noncritical point it depends on the preferred chart, and on a manifold with boundary
or corners it may also depend on the chart inverse outside `range I`. -/
def criticalHessian (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x).symm)) (extChartAt I x x)

/-- The critical Hessian is the second derivative of the preferred coordinate expression. -/
theorem criticalHessian_def :
    criticalHessian I f x = fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x).symm)) (extChartAt I x x) :=
  (rfl)

/-- Evaluating the critical Hessian on tangent vectors evaluates the second derivative of the
preferred coordinate expression on their model-space casts. -/
theorem criticalHessian_apply_eq_fderiv_fderiv (v w : TangentSpace I x) :
    criticalHessian I f x v w =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x).symm)) (extChartAt I x x)
        (tangentSpaceCastModel I x v) (tangentSpaceCastModel I x w) := by
  rw [criticalHessian_def]
  -- `tangentSpaceCastModel I x` is the identity on the model space `E`.
  rfl

/-- **The strict second derivative test at an interior point.** On a finite-dimensional
manifold, a function which is `C²` at an interior critical point with positive-definite critical
Hessian has a strict local minimum there. No Riemannian metric is required. -/
theorem _root_.ContMDiffAt.eventually_lt_of_criticalHessian_pos [FiniteDimensional ℝ E]
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hx : I.IsInteriorPoint x)
    (hcrit : mvfderiv I f x = 0)
    (hpos : ∀ v : TangentSpace I x, v ≠ 0 → 0 < criticalHessian I f x v v) :
    ∀ᶠ y in 𝓝[≠] x, f x < f y := by
  let φ := extChartAt I x
  let g := f ∘ φ.symm
  have hg : ContDiffAt ℝ 2 g (φ x) :=
    hf.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx
  have hd : fderiv ℝ g (φ x) = 0 :=
    fderiv_comp_extChartAt_symm_eq_zero_of_mem_criticalPoints (mem_criticalPoints.2 hcrit)
  have hpos' (v : E) (hv : v ≠ 0) : 0 < fderiv ℝ (fderiv ℝ g) (φ x) v v := by
    have h := hpos ((tangentSpaceCastModel I x).symm v)
      ((tangentSpaceCastModel I x).symm.toLinearEquiv.map_ne_zero_iff.mpr hv)
    simpa only [criticalHessian_apply_eq_fderiv_fderiv,
      ContinuousLinearEquiv.apply_symm_apply] using h
  have hmin := hg.eventually_lt_of_fderiv_eq_zero_of_fderiv_fderiv_pos hd hpos'
  filter_upwards [(I.tendsto_extChartAt_nhdsNE x).eventually hmin,
    (comp_extChartAt_symm_comp_extChartAt_eventuallyEq (I := I) f x).filter_mono
      nhdsWithin_le_nhds] with y hy heq
  simp only [g, φ, Function.comp_apply] at hy heq
  rw [heq] at hy
  simpa only [g, φ, Function.comp_apply, extChartAt_to_inv] using hy

/-- On a manifold modelled on a real normed space, the second derivative in the preferred chart is
the critical Hessian. -/
theorem fderiv_fderiv_comp_chartAt_symm {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    {u : N → ℝ} {y : N} (v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ (chartAt E y).symm)) (chartAt E y y) v w =
      criticalHessian 𝓘(ℝ, E) u y v w := by
  have h : fderiv ℝ (fderiv ℝ (u ∘ (chartAt E y).symm)) (chartAt E y y) =
      criticalHessian 𝓘(ℝ, E) u y := by
    rw [criticalHessian_def, TauCeti.extChartAt_model_symm_eq_chartAt_symm,
      TauCeti.extChartAt_model_apply_eq_chartAt_apply]
  -- `criticalHessian` is a form on `TangentSpace 𝓘(ℝ, E) y`, which is `E` by definition.
  exact congr($h v w)

/-- The diagonal of the critical Hessian is the Hessian quadratic form of the preferred coordinate
expression. -/
theorem criticalHessian_apply_self (v : TangentSpace I x) :
    criticalHessian I f x v v =
      hessianQuadraticForm (f ∘ (extChartAt I x).symm) (extChartAt I x x) v :=
  (hessianQuadraticForm_apply (f ∘ (extChartAt I x).symm) (extChartAt I x x) v).symm

/-- The quadratic form of the critical Hessian is the Hessian quadratic form of the preferred
coordinate expression. -/
theorem toQuadraticMap_toBilinForm_criticalHessian :
    (criticalHessian I f x).toBilinForm.toQuadraticMap =
      hessianQuadraticForm (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  QuadraticMap.ext criticalHessian_apply_self

/-- The Morse index is the negative index of inertia of the critical Hessian. -/
theorem manifoldMorseIndex_eq_sigNeg_criticalHessian :
    manifoldMorseIndex I f x = sigNeg (criticalHessian I f x).toBilinForm.toQuadraticMap := by
  rw [manifoldMorseIndex_def, morseIndex_def, toQuadraticMap_toBilinForm_criticalHessian]
  -- The two sides differ only in reading the model space `E` as `TangentSpace I x`.
  rfl

/-- The critical Hessian depends only on the germ of the function. -/
theorem criticalHessian_congr_of_eventuallyEq (hfg : f =ᶠ[𝓝 x] g) :
    criticalHessian I f x = criticalHessian I g x := by
  have hchart : (extChartAt I x).symm (extChartAt I x x) = x := by simp
  have hfg' : f ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)] g ∘ (extChartAt I x).symm :=
    (hchart ▸ hfg).comp_tendsto (continuousAt_extChartAt_symm (I := I) x)
  rw [criticalHessian_def, criticalHessian_def, hfg'.fderiv.fderiv_eq]

/-- Negating the function negates the critical Hessian. -/
@[simp]
theorem criticalHessian_neg : criticalHessian I (-f) x = -criticalHessian I f x := by
  have hfun : (-f) ∘ (extChartAt I x).symm = -(f ∘ (extChartAt I x).symm) := rfl
  have hfd : fderiv ℝ (-(f ∘ (extChartAt I x).symm)) = -fderiv ℝ (f ∘ (extChartAt I x).symm) :=
    funext fun _ ↦ fderiv_neg
  rw [criticalHessian_def, criticalHessian_def, hfun, hfd, fderiv_neg]
  -- The two sides differ only in reading the model space `E` as `TangentSpace I x`.
  rfl

/-- The critical Hessian of a constant function vanishes. -/
@[simp]
theorem criticalHessian_const (c : ℝ) : criticalHessian I (fun _ : M ↦ c) x = 0 := by
  have h : fderiv ℝ (fderiv ℝ (fun _ : E ↦ c)) (extChartAt I x x) = 0 := by simp
  -- The two sides differ only in reading the model space `E` as `TangentSpace I x`.
  exact h

/-- Scaling the function scales the critical Hessian. No regularity of `f` is needed. -/
@[simp]
theorem criticalHessian_const_smul (c : ℝ) :
    criticalHessian I (c • f) x = c • criticalHessian I f x := by
  have hfun : (c • f) ∘ (extChartAt I x).symm = c • (f ∘ (extChartAt I x).symm) := rfl
  rw [criticalHessian_def, criticalHessian_def, hfun]
  -- The two sides differ only in reading the model space `E` as `TangentSpace I x`.
  exact fderiv_fderiv_const_smul c _ _

/-- Adding a constant to the function does not change the critical Hessian. -/
@[simp]
theorem criticalHessian_add_const (c : ℝ) :
    criticalHessian I (fun y ↦ f y + c) x = criticalHessian I f x := by
  have hfd : fderiv ℝ ((fun y ↦ f y + c) ∘ (extChartAt I x).symm) =
      fderiv ℝ (f ∘ (extChartAt I x).symm) :=
    funext fun _ ↦ fderiv_add_const (f := f ∘ (extChartAt I x).symm) c
  rw [criticalHessian_def, criticalHessian_def, hfd]

/-- **The critical Hessian is additive** on functions whose coordinate expressions in the preferred
chart at `x` are `C²` at the chart image of `x`. -/
theorem criticalHessian_add (hf : ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x))
    (hg : ContDiffAt ℝ 2 (g ∘ (extChartAt I x).symm) (extChartAt I x x)) :
    criticalHessian I (f + g) x = criticalHessian I f x + criticalHessian I g x := by
  have hfun : (f + g) ∘ (extChartAt I x).symm =
      f ∘ (extChartAt I x).symm + g ∘ (extChartAt I x).symm := rfl
  rw [criticalHessian_def, criticalHessian_def, criticalHessian_def, hfun,
    fderiv_fderiv_add hf hg]
  -- The two sides differ only in reading the model space `E` as `TangentSpace I x`.
  rfl

/-- At an interior local minimum of a `C¹` function, the critical Hessian is nonnegative
on the diagonal. No metric, finite dimensionality, or global smooth atlas is required. -/
theorem _root_.ContMDiffAt.criticalHessian_self_nonneg_of_isLocalMin
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) (hx : I.IsInteriorPoint x) (hmin : IsLocalMin f x)
    (v : TangentSpace I x) : 0 ≤ criticalHessian I f x v v := by
  rw [criticalHessian_apply_eq_fderiv_fderiv, ← hessianQuadraticForm_apply]
  exact hf.hessianQuadraticForm_comp_extChartAt_symm_nonneg hx hmin
    (tangentSpaceCastModel I x v)

/-- At an interior local maximum of a `C¹` function, the critical Hessian is nonpositive
on the diagonal. No metric, finite dimensionality, or global smooth atlas is required. -/
theorem _root_.ContMDiffAt.criticalHessian_self_nonpos_of_isLocalMax
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) (hx : I.IsInteriorPoint x) (hmax : IsLocalMax f x)
    (v : TangentSpace I x) : criticalHessian I f x v v ≤ 0 := by
  have h : 0 ≤ criticalHessian I (-f) x v v :=
    hf.neg.criticalHessian_self_nonneg_of_isLocalMin hx hmax.neg v
  simpa only [criticalHessian_neg, neg_apply, neg_nonneg] using h

/-- **At a nondegenerate interior local maximum the Morse index is the dimension.** At a
nondegenerate critical point `x` of a `C¹` function `f` which is an interior local maximum, the
Morse index of `f` is the dimension of the model space: `-f` has a local minimum there, so its
index vanishes, and the two indices add to the dimension. -/
theorem IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_eq_finrank_of_isLocalMax
    (h : IsManifoldNondegenerateCriticalPoint I f x) (hf : ContMDiffAt I 𝓘(ℝ) 1 f x)
    (hx : I.IsInteriorPoint x) (hmax : IsLocalMax f x) :
    manifoldMorseIndex I f x = Module.finrank ℝ E := by
  have h₀ := manifoldMorseIndex_eq_zero_of_isLocalMin (f := -f) hf.neg hx hmax.neg
  have := h.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  omega

/-- **A Morse function with a single critical point of top index has a strict maximum there.** Let
`f` be a Morse function on a compact manifold with a boundaryless model, and `b` a point such that
every critical point of index `dim M` is `b`. Then `f x < f b` for every `x ≠ b`: a global maximum
is a nondegenerate local maximum, so its index is `dim M`. -/
theorem IsMorse.apply_lt_of_forall_manifoldMorseIndex_eq_finrank [I.Boundaryless] [CompactSpace M]
    {b : M} (hf : IsMorse I f)
    (huniq : ∀ x : criticalPoints I f, manifoldMorseIndex I f x = Module.finrank ℝ E → (x : M) = b)
    (hx : x ≠ b) : f x < f b := by
  -- Every global maximum is a critical point of index `dim M`, hence equal to `b`.
  have hmax {y : M} (hy : ∀ z, f z ≤ f y) : y = b := by
    have hcrit : y ∈ criticalPoints I f :=
      IsLocalMax.mem_criticalPoints (.of_forall hy) BoundarylessManifold.isInteriorPoint
    refine huniq ⟨y, hcrit⟩ ?_
    exact (hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit)).manifoldMorseIndex_eq_finrank_of_isLocalMax
        (hf.contMDiff.contMDiffAt.of_le (by norm_cast)) BoundarylessManifold.isInteriorPoint
        (.of_forall hy)
  obtain ⟨m, -, hm⟩ :=
    isCompact_univ.exists_isMaxOn ⟨b, mem_univ b⟩ hf.contMDiff.continuous.continuousOn
  have hb : ∀ z, f z ≤ f b := hmax (fun z ↦ hm (mem_univ z)) ▸ fun z ↦ hm (mem_univ z)
  exact (hb x).lt_of_ne fun h ↦ hx (hmax fun z ↦ h ▸ hb z)

/-- The Morse index of `-f` is the positive inertia index of the critical Hessian of `f`. -/
theorem manifoldMorseIndex_neg_eq_sigPos_criticalHessian :
    manifoldMorseIndex I (-f) x = sigPos (criticalHessian I f x).toBilinForm.toQuadraticMap := by
  have hneg : (-criticalHessian I f x).toBilinForm = -(criticalHessian I f x).toBilinForm := by
    ext v w
    simp only [ContinuousLinearMap.toBilinForm_apply, neg_apply, LinearMap.neg_apply]
  rw [manifoldMorseIndex_eq_sigNeg_criticalHessian, criticalHessian_neg, hneg,
    LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg]

/-- On a normed space with its self-model, the critical Hessian is the second derivative. -/
@[simp]
theorem criticalHessian_modelSpace {g : E → ℝ} {v : E} :
    criticalHessian 𝓘(ℝ, E) g v = fderiv ℝ (fderiv ℝ g) v := by
  simp only [criticalHessian_def, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, id_eq]
  -- The two sides differ only in reading `E` as the tangent space `TangentSpace 𝓘(ℝ, E) v`.
  rfl

/-- On a normed space with its self-model, the quadratic form of the critical Hessian is the
Hessian quadratic form. -/
theorem toQuadraticMap_toBilinForm_criticalHessian_modelSpace {g : E → ℝ} {v : E} :
    (criticalHessian 𝓘(ℝ, E) g v).toBilinForm.toQuadraticMap = hessianQuadraticForm g v := by
  rw [toQuadraticMap_toBilinForm_criticalHessian]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, id_eq]
  -- The two sides differ only in reading `E` as the tangent space `TangentSpace 𝓘(ℝ, E) v`.
  rfl

/-- At a nondegenerate critical point the critical Hessian is invertible as a map to the dual of
the tangent space. -/
theorem IsManifoldNondegenerateCriticalPoint.isInvertible_criticalHessian
    (h : IsManifoldNondegenerateCriticalPoint I f x) : (criticalHessian I f x).IsInvertible :=
  ((isManifoldNondegenerateCriticalPoint_iff I).mp h).isInvertible

/-- On a nonzero model space, the critical Hessian at a nondegenerate critical point is nonzero:
a critical point with vanishing Hessian is degenerate. -/
theorem IsManifoldNondegenerateCriticalPoint.criticalHessian_ne_zero [Nontrivial E]
    (h : IsManifoldNondegenerateCriticalPoint I f x) : criticalHessian I f x ≠ 0 := fun h0 ↦ by
  have hinv := h.isInvertible_criticalHessian
  rw [h0, ContinuousLinearMap.isInvertible_zero_iff] at hinv
  -- `TangentSpace I x` is by definition the model space `E`.
  exact not_subsingleton E hinv.1

/-- On a finite-dimensional model space, an injective critical Hessian is invertible as a map to
the dual of the tangent space. -/
theorem criticalHessian_isInvertible_of_injective [FiniteDimensional ℝ E]
    (h : Injective (criticalHessian I f x)) : (criticalHessian I f x).IsInvertible :=
  ContinuousLinearMap.isInvertible_of_injective h

/-! ### Matrix and subspace descriptions -/

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the critical Hessian of `f` in a basis of the tangent space. -/
noncomputable def _root_.Module.Basis.criticalHessianMatrix
    (b : Module.Basis ι ℝ (TangentSpace I x)) (f : M → ℝ) : Matrix ι ι ℝ :=
  (criticalHessian I f x).toBilinForm.toMatrix b

/-- The entries of the critical Hessian matrix are its values on basis vectors. -/
@[simp]
theorem _root_.Module.Basis.criticalHessianMatrix_apply
    (b : Module.Basis ι ℝ (TangentSpace I x)) (i j : ι) :
    b.criticalHessianMatrix f i j = criticalHessian I f x (b i) (b j) :=
  LinearMap.BilinForm.toMatrix_apply _ _ _ _

/-- The critical Hessian matrix depends only on the germ of the function. -/
theorem _root_.Module.Basis.criticalHessianMatrix_congr_of_eventuallyEq
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hfg : f =ᶠ[𝓝 x] g) : b.criticalHessianMatrix f = b.criticalHessianMatrix g := by
  rw [Module.Basis.criticalHessianMatrix, Module.Basis.criticalHessianMatrix,
    criticalHessian_congr_of_eventuallyEq hfg]

/-- Negating the function negates its critical Hessian matrix. -/
@[simp]
theorem _root_.Module.Basis.criticalHessianMatrix_neg
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    b.criticalHessianMatrix (-f) = -b.criticalHessianMatrix f := by
  ext i j
  simp only [Module.Basis.criticalHessianMatrix_apply, criticalHessian_neg, neg_apply,
    Matrix.neg_apply]

/-- Critical Hessian matrices in two tangent-space bases are related by congruence. -/
theorem _root_.Module.Basis.criticalHessianMatrix_changeBasis
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι ℝ (TangentSpace I x)) (c : Module.Basis κ ℝ (TangentSpace I x)) :
    Matrix.transpose (b.toMatrix c) * b.criticalHessianMatrix f * b.toMatrix c =
      c.criticalHessianMatrix f :=
  LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c (criticalHessian I f x).toBilinForm

/-- The critical Hessian is recovered from its matrix by the usual coordinate formula. -/
theorem _root_.Module.Basis.criticalHessian_eq_dotProduct_criticalHessianMatrix_mulVec
    (b : Module.Basis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    criticalHessian I f x v w =
      dotProduct (b.repr v) ((b.criticalHessianMatrix f).mulVec (b.repr w)) :=
  (criticalHessian I f x).toBilinForm.apply_eq_dotProduct_toMatrix_mulVec b v w

/-- The negative inertia index of the critical Hessian matrix is the manifold Morse index. -/
theorem _root_.Module.Basis.sigNeg_toQuadraticForm_criticalHessianMatrix
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    sigNeg (b.criticalHessianMatrix f).toQuadraticForm' = manifoldMorseIndex I f x := by
  rw [Module.Basis.criticalHessianMatrix, LinearMap.BilinForm.sigNeg_toMatrix,
    manifoldMorseIndex_eq_sigNeg_criticalHessian]

/-- The critical Hessian is invertible exactly when its matrix in any basis has nonzero
determinant. -/
theorem _root_.Module.Basis.criticalHessian_isInvertible_iff_det_ne_zero
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    (criticalHessian I f x).IsInvertible ↔ (b.criticalHessianMatrix f).det ≠ 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x) := b.finiteDimensional_of_finite
  rw [Module.Basis.criticalHessianMatrix, ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b]
  exact ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm

end Matrix

section Subspace

variable [FiniteDimensional ℝ E]

/-- Restricting the critical Hessian to a tangent subspace cannot increase its negative inertia
index. -/
theorem _root_.Submodule.sigNeg_restrict_criticalHessian_le_manifoldMorseIndex
    (W : Submodule ℝ (TangentSpace I x)) :
    sigNeg ((criticalHessian I f x).toBilinForm.toQuadraticMap.restrict W) ≤
      manifoldMorseIndex I f x := by
  rw [manifoldMorseIndex_eq_sigNeg_criticalHessian]
  exact QuadraticForm.sigNeg_restrict_le _ _

/-- A tangent subspace on which the critical Hessian is negative definite has dimension at most
the Morse index. -/
theorem finrank_le_manifoldMorseIndex_of_negDef_criticalHessian
    {W : Submodule ℝ (TangentSpace I x)}
    (hW : ((-(criticalHessian I f x).toBilinForm.toQuadraticMap).restrict W).PosDef) :
    Module.finrank ℝ W ≤ manifoldMorseIndex I f x := by
  rw [manifoldMorseIndex_eq_sigNeg_criticalHessian]
  exact le_sigNeg_of_negDef _ hW

omit [FiniteDimensional ℝ E] in
/-- There is a negative-definite tangent subspace whose dimension is the Morse index. -/
theorem exists_negDef_subspace_finrank_eq_manifoldMorseIndex :
    ∃ W : Submodule ℝ (TangentSpace I x),
      Module.finrank ℝ W = manifoldMorseIndex I f x ∧
        ((-(criticalHessian I f x).toBilinForm.toQuadraticMap).restrict W).PosDef := by
  rw [manifoldMorseIndex_eq_sigNeg_criticalHessian]
  exact QuadraticForm.exists_submodule_finrank_eq_sigNeg_and_negDef _

/-- A tangent subspace on which the critical Hessian is positive definite has dimension at most
the Morse index of `-f`. -/
theorem finrank_le_manifoldMorseIndex_neg_of_posDef_criticalHessian
    {W : Submodule ℝ (TangentSpace I x)}
    (hW : ((criticalHessian I f x).toBilinForm.toQuadraticMap.restrict W).PosDef) :
    Module.finrank ℝ W ≤ manifoldMorseIndex I (-f) x := by
  rw [manifoldMorseIndex_neg_eq_sigPos_criticalHessian]
  exact le_sigPos_of_posDef _ hW

omit [FiniteDimensional ℝ E] in
/-- There is a positive-definite tangent subspace whose dimension is the Morse index of `-f`. -/
theorem exists_posDef_subspace_finrank_eq_manifoldMorseIndex_neg :
    ∃ W : Submodule ℝ (TangentSpace I x),
      Module.finrank ℝ W = manifoldMorseIndex I (-f) x ∧
        ((criticalHessian I f x).toBilinForm.toQuadraticMap.restrict W).PosDef := by
  rw [manifoldMorseIndex_neg_eq_sigPos_criticalHessian]
  exact QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef _

/-- A tangent subspace on which the critical Hessian is positive definite has dimension at most the
dimension of the manifold minus the Morse index. -/
theorem finrank_add_manifoldMorseIndex_le_of_posDef_criticalHessian
    {W : Submodule ℝ (TangentSpace I x)}
    (hW : ((criticalHessian I f x).toBilinForm.toQuadraticMap.restrict W).PosDef) :
    Module.finrank ℝ W + manifoldMorseIndex I f x ≤ Module.finrank ℝ E := by
  have h := finrank_le_manifoldMorseIndex_neg_of_posDef_criticalHessian hW
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := (criticalHessian I f x).toBilinForm.toQuadraticMap)
  rw [manifoldMorseIndex_neg_eq_sigPos_criticalHessian] at h
  rw [manifoldMorseIndex_eq_sigNeg_criticalHessian]
  have : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  lia

omit [FiniteDimensional ℝ E] in
/-- At a nondegenerate critical point there is a positive-definite tangent subspace of dimension
the dimension of the manifold minus the Morse index. For a space that is not finite, the dimension
is `0` by convention and the index is `0`. -/
theorem IsManifoldNondegenerateCriticalPoint.exists_posDef_subspace_finrank_add_index_eq
    (h : IsManifoldNondegenerateCriticalPoint I f x) :
    ∃ W : Submodule ℝ (TangentSpace I x),
      Module.finrank ℝ W + manifoldMorseIndex I f x = Module.finrank ℝ E ∧
        ((criticalHessian I f x).toBilinForm.toQuadraticMap.restrict W).PosDef := by
  obtain ⟨W, hWrank, hW⟩ := exists_posDef_subspace_finrank_eq_manifoldMorseIndex_neg (I := I)
    (f := f) (x := x)
  exact ⟨W, hWrank ▸ h.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank, hW⟩

end Subspace

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- At a nondegenerate critical point the Morse index vanishes exactly when the critical Hessian is
positive definite. -/
theorem IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_eq_zero_iff
    (h : IsManifoldNondegenerateCriticalPoint I f x) :
    manifoldMorseIndex I f x = 0 ↔ ∀ v ≠ 0, 0 < criticalHessian I f x v v := by
  rw [manifoldMorseIndex_def, ← ((isManifoldNondegenerateCriticalPoint_iff I).mp
    h).hessianQuadraticForm_posDef_iff_morseIndex_eq_zero]
  simp only [QuadraticMap.PosDef, hessianQuadraticForm_apply]
  -- The two sides differ only in reading the model space `E` as `TangentSpace I x`.
  rfl

/-- The Morse index is the dimension exactly when the critical Hessian is negative definite. -/
theorem manifoldMorseIndex_eq_finrank_iff :
    manifoldMorseIndex I f x = Module.finrank ℝ E ↔ ∀ v ≠ 0, criticalHessian I f x v v < 0 := by
  rw [manifoldMorseIndex_def, ← neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank]
  simp only [QuadraticMap.PosDef, neg_apply, hessianQuadraticForm_apply, neg_pos]
  -- The two sides differ only in reading the model space `E` as `TangentSpace I x`.
  rfl

end FiniteDimensional

section Prod

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The critical Hessian of `q ∘ Prod.snd` at a point `(x, y)` is the second derivative of `q` at
`y` on the second components. -/
theorem criticalHessian_comp_snd_apply {q : V → ℝ} {y : V} (hq : ContDiffAt ℝ 2 q y) (x : M)
    (v w : TangentSpace (I.prod 𝓘(ℝ, V)) (x, y)) :
    criticalHessian (I.prod 𝓘(ℝ, V)) (q ∘ Prod.snd) (x, y) v w =
      fderiv ℝ (fderiv ℝ q) y v.2 w.2 := by
  have hcomp : (q ∘ Prod.snd) ∘ (extChartAt (I.prod 𝓘(ℝ, V)) (x, y)).symm = q ∘ Prod.snd := by
    ext p
    -- The second component of the product chart of `M × V` is the identity chart of `V`.
    simp only [extChartAt_prod, PartialEquiv.prod_symm, extChartAt_model_space_eq_id,
      Function.comp_apply, PartialEquiv.prod_coe, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      id_eq]
  rw [criticalHessian_def, hcomp]
  have hsnd : (extChartAt (I.prod 𝓘(ℝ, V)) (x, y) (x, y)).2 = y := by simp
  have key := fderiv_fderiv_comp_apply (φ := Prod.snd)
    (b := extChartAt (I.prod 𝓘(ℝ, V)) (x, y) (x, y)) (hsnd ▸ hq) contDiff_snd.contDiffAt v w
  refine key.trans ?_
  have hfst : fderiv ℝ (Prod.snd : E × V → V) = fun _ ↦ ContinuousLinearMap.snd ℝ E V :=
    funext fun _ ↦ fderiv_snd
  have hd : fderiv ℝ (fderiv ℝ (Prod.snd : E × V → V)) = 0 := by
    rw [hfst]
    exact funext fun z ↦ congrFun (fderiv_fun_const (ContinuousLinearMap.snd ℝ E V)) z
  simp only [fderiv_snd, hd, hsnd, ContinuousLinearMap.coe_snd', Pi.zero_apply]
  exact (congrArg (fderiv ℝ (fderiv ℝ q) y v.2 w.2 + ·) (map_zero (fderiv ℝ q y))).trans
    (add_zero _)

/-- A tangent vector at `(x, y)` lies in the kernel of the critical Hessian of `q ∘ Prod.snd`
exactly when its second component lies in the kernel of the second derivative of `q` at `y`. -/
theorem criticalHessian_comp_snd_apply_eq_zero_iff {q : V → ℝ} {y : V} (hq : ContDiffAt ℝ 2 q y)
    (x : M) (v : TangentSpace (I.prod 𝓘(ℝ, V)) (x, y)) :
    criticalHessian (I.prod 𝓘(ℝ, V)) (q ∘ Prod.snd) (x, y) v = 0 ↔
      fderiv ℝ (fderiv ℝ q) y v.2 = 0 := by
  refine ⟨fun hv ↦ ContinuousLinearMap.ext fun w ↦ ?_, fun hv ↦ ContinuousLinearMap.ext fun u ↦ ?_⟩
  · exact (criticalHessian_comp_snd_apply hq x v ((0 : E), w)).symm.trans congr($hv (0, w))
  · exact (criticalHessian_comp_snd_apply hq x v u).trans congr($hv u.2)

end Prod

/-- At every interior point, critical or not, differentiating `df(W)` along `v`, where
`W = FiberBundle.extend E w` is the vector field with constant coordinates `w` in the preferred
chart at `x`, gives `criticalHessian I f x v w`. -/
theorem mvfderiv_mvfderiv_extend_eq_criticalHessian [IsManifold I 1 M]
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hx : I.IsInteriorPoint x) (v w : TangentSpace I x) :
    mvfderiv I (fun y ↦ mvfderiv I f y (FiberBundle.extend E w y)) x v =
      criticalHessian I f x v w := by
  have hDg : DifferentiableAt ℝ (fderiv ℝ (f ∘ (extChartAt I x).symm)) (extChartAt I x x) :=
    ((hf.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx).fderiv_right
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  -- Near `x`, `df(extend w)` is the coordinate expression of `df` along `w`, read in the chart.
  rw [(Manifold.mvfderiv_extend_eventuallyEq f hx w).mvfderiv_eq,
    mvfderiv_comp_apply_of_differentiableAt (hDg.clm_apply (differentiableAt_const w))
      (mdifferentiableAt_extChartAt (mem_chart_source H x)),
    mvfderiv_apply_of_eventuallyEq_extChartAt EventuallyEq.rfl, criticalHessian_def]
  -- `v` is a tangent vector at `x`, which is by definition a vector of the model space `E`.
  exact fderiv_clm_apply_const_apply hDg w v

/-! ### Boundaryless manifolds: symmetry and chart independence -/

section Boundaryless

variable [I.Boundaryless]

/-- The critical Hessian of a function which is `C²` at `x` is symmetric. -/
theorem criticalHessian_apply_swap (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (v w : TangentSpace I x) :
    criticalHessian I f x v w = criticalHessian I f x w v :=
  hf.contDiffAt_comp_extChartAt_symm.isSymmSndFDerivAt (by simp) v w

/-- The bilinear form of the critical Hessian of a function which is `C²` at `x` is symmetric. -/
theorem isSymm_toBilinForm_criticalHessian (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    (criticalHessian I f x).toBilinForm.IsSymm :=
  ContinuousLinearMap.isSymm_toBilinForm_iff.mpr (criticalHessian_apply_swap hf)
/-- The radical of the quadratic form of the critical Hessian of a `C²` function is the kernel of
the critical Hessian: by symmetry, a tangent vector is orthogonal to every vector exactly when it
is a null vector orthogonal to every vector. -/
theorem radical_toQuadraticMap_toBilinForm_criticalHessian (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    (criticalHessian I f x).toBilinForm.toQuadraticMap.radical =
      (criticalHessian I f x).ker := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  rw [LinearMap.BilinForm.radical_toQuadraticMap _ ⟨criticalHessian_apply_swap hf⟩]
  ext v
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, ContinuousLinearMap.ext_iff,
    ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe, LinearMap.zero_apply,
    zero_apply]

/-- A nondegenerate critical point on a boundaryless manifold is a point where the function is
`C²`, its differential vanishes, and its critical Hessian is invertible. -/
theorem isManifoldNondegenerateCriticalPoint_iff_criticalHessian :
    IsManifoldNondegenerateCriticalPoint I f x ↔
      ContMDiffAt I 𝓘(ℝ) 2 f x ∧ mvfderiv I f x = 0 ∧ (criticalHessian I f x).IsInvertible := by
  have hsmooth :=
    contMDiffAt_iff_contDiffAt_comp_extChartAt_symm (I := I) (f := f) (x := x) (n := 2)
  rw [isManifoldNondegenerateCriticalPoint_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hf, hcrit, hinv⟩ ↦ ?_⟩
  · have hf := hsmooth.2 h.contDiffAt
    refine ⟨hf, ?_, h.isInvertible⟩
    rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
    exact h.fderiv_eq_zero
  · refine ⟨hsmooth.1 hf, ?_, hinv⟩
    rwa [← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]

/-- On a finite-dimensional boundaryless manifold, a critical point of a function which is `C²`
there is nondegenerate as soon as its critical Hessian is nondegenerate: the only tangent vector `a`
with `Hess f(x)(a, b) = 0` for every `b` is `a = 0`. -/
theorem IsManifoldNondegenerateCriticalPoint.of_nondegenerate_criticalHessian
    [FiniteDimensional ℝ E] (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hcrit : x ∈ criticalPoints I f)
    (h : ∀ a, (∀ b, criticalHessian I f x a b = 0) → a = 0) :
    IsManifoldNondegenerateCriticalPoint I f x :=
  isManifoldNondegenerateCriticalPoint_iff_criticalHessian.2 ⟨hf,
    TauCeti.mem_criticalPoints.1 hcrit, criticalHessian_isInvertible_of_injective
      ((injective_iff_map_eq_zero _).2 fun a ha ↦ h a fun b ↦ by simp [ha])⟩

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the critical Hessian of a `C²` function is symmetric. -/
theorem _root_.Module.Basis.criticalHessianMatrix_isSymm
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) : (b.criticalHessianMatrix f).IsSymm := by
  rw [Module.Basis.criticalHessianMatrix,
    (criticalHessian I f x).toBilinForm.isSymm_toMatrix_iff_isSymm b]
  exact ⟨criticalHessian_apply_swap hf⟩

/-- The matrix of the critical Hessian of a `C²` function is positive definite exactly when the
critical Hessian is positive definite. -/
theorem _root_.Module.Basis.criticalHessianMatrix_posDef_iff
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    (b.criticalHessianMatrix f).PosDef ↔ ∀ v ≠ 0, 0 < criticalHessian I f x v v := by
  simp only [Matrix.posDef_iff_dotProduct_mulVec, star_trivial, Matrix.isHermitian_iff_isSymm,
    b.criticalHessianMatrix_isSymm hf, true_and]
  refine ⟨fun h v hv ↦ ?_, fun h c hc ↦ ?_⟩
  · rw [b.criticalHessian_eq_dotProduct_criticalHessianMatrix_mulVec]
    exact h ((not_congr FunLike.coe_zero_iff).mpr (b.repr.map_ne_zero_iff.mpr hv))
  · have hpos := h _ (b.equivFun.symm.map_ne_zero_iff.mpr hc)
    rwa [b.criticalHessian_eq_dotProduct_criticalHessianMatrix_mulVec, ← b.equivFun_apply,
      b.equivFun.apply_symm_apply] at hpos

/-- The negated matrix of the critical Hessian of a `C²` function is positive definite exactly when
the critical Hessian is negative definite. -/
theorem _root_.Module.Basis.neg_criticalHessianMatrix_posDef_iff
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    (-b.criticalHessianMatrix f).PosDef ↔ ∀ v ≠ 0, criticalHessian I f x v v < 0 := by
  have hf' : ContMDiffAt I 𝓘(ℝ) 2 (-f) x := contDiff_neg.contMDiff.contMDiffAt.comp x hf
  rw [← b.criticalHessianMatrix_neg, b.criticalHessianMatrix_posDef_iff hf']
  simp only [criticalHessian_neg, neg_apply, neg_pos]

/-- In a tangent-space basis, nondegeneracy of a critical point is equivalent to `C²` regularity,
vanishing differential, and a nonzero determinant of the critical Hessian matrix. -/
theorem _root_.Module.Basis.isManifoldNondegenerateCriticalPoint_iff_det_criticalHessianMatrix
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    IsManifoldNondegenerateCriticalPoint I f x ↔
      ContMDiffAt I 𝓘(ℝ) 2 f x ∧ mvfderiv I f x = 0 ∧ (b.criticalHessianMatrix f).det ≠ 0 := by
  rw [isManifoldNondegenerateCriticalPoint_iff_criticalHessian,
    b.criticalHessian_isInvertible_iff_det_ne_zero]

end Matrix

/-- At a critical point, differentiating `df(Y)` in a tangent direction computes the critical
Hessian against `Y x`. The derivative of the vector field contributes nothing because `df = 0`.
In particular this expression depends only on the value of `Y` at the point. -/
theorem criticalHessian_apply_eq_mvfderiv [IsManifold I 2 M]
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hcrit : mvfderiv I f x = 0)
    {Y : (y : M) → TangentSpace I y}
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x)
    (v : TangentSpace I x) :
    criticalHessian I f x v (Y x) = mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x v := by
  -- In the preferred chart, the field is a differentiable map into the model vector space.
  let ψ := extChartAt I x
  let g := f ∘ ψ.symm
  let V : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) I ψ.symm Y (range I)
  have hg : ContDiffAt ℝ 2 g (ψ x) := hf.contDiffAt_comp_extChartAt_symm
  have hDg : DifferentiableAt ℝ (fderiv ℝ g) (ψ x) :=
    (hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hV : DifferentiableAt ℝ V (ψ x) := hY.differentiableAt_mpullbackWithin_extChartAt_symm
  -- The first-order chain rule identifies the coordinate directional derivative with `df(Y)`.
  have heq : (fun z ↦ fderiv ℝ g z (V z)) =ᶠ[𝓝 (ψ x)]
      (fun y ↦ mvfderiv I f y (Y y)) ∘ ψ.symm := by
    simpa only [g, V, ψ, ModelWithCorners.Boundaryless.range_eq_univ, nhdsWithin_univ,
      fderivWithin_univ] using
      eventuallyEq_fderivWithin_chart_apply_mpullbackWithin (U := Y) (f := f)
  -- Differentiating once more leaves only `D²g`: the term involving `DV` is multiplied by `Dg=0`.
  have hzero : fderiv ℝ g (ψ x) = 0 := by
    rwa [← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
  rw [criticalHessian_def, TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm, ← heq.fderiv_eq,
    fderiv_clm_apply hDg hV]
  have hVx : V (ψ x) = Y x := VectorField.mpullbackWithin_extChartAt_symm_self Y x
  simp only [hzero, ContinuousLinearMap.zero_comp, zero_add, hVx]
  exact (ContinuousLinearMap.flip_apply (fderiv ℝ (fderiv ℝ g) (ψ x)) v (Y x)).symm

section Tangent

variable {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold I 2 M]

/-- **The critical Hessian vanishes along the critical set.** If a map `γ`, differentiable at `s`,
sends every point near `s` to a critical point of a function `f` which is `C²` at `γ s`, then the
critical Hessian of `f` at `γ s` vanishes on the image of the derivative of `γ`. -/
theorem criticalHessian_mfderiv_apply_eq_zero {γ : S → M} {s : S}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ s)) (hγ : MDifferentiableAt J I γ s)
    (hcrit : ∀ᶠ t in 𝓝 s, γ t ∈ criticalPoints I f) (u : TangentSpace J s)
    (w : TangentSpace I (γ s)) :
    criticalHessian I f (γ s) (mfderiv J I γ s u) w = 0 := by
  -- Extend `w` to a vector field `Y`; then the Hessian against `w` differentiates `df(Y)`.
  let Y := FiberBundle.extend E w
  have hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) (γ s) :=
    FiberBundle.mdifferentiableAt_extend I E w
  have hH := criticalHessian_apply_eq_mvfderiv hf (mem_criticalPoints.mp hcrit.self_of_nhds) hY
    (mfderiv J I γ s u)
  rw [show Y (γ s) = w from FiberBundle.extend_apply_self E w] at hH
  have hφ : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ mvfderiv I f y (Y y)) (γ s) :=
    ((hf.contMDiffAt_mvfderiv_apply (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero).comp
      (γ s) hY
  -- The function `df(Y)` vanishes along `γ`, so its derivative kills the tangent directions.
  have hzero : (fun y ↦ mvfderiv I f y (Y y)) ∘ γ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
    hcrit.mono fun t ht ↦ by
      simp only [comp_apply, mem_criticalPoints.mp ht, zero_apply]
  rw [hH, ← mvfderiv_comp_apply s hφ hγ, hzero.mvfderiv_eq, mvfderiv_const, zero_apply]

/-- **The critical Hessian vanishes along the critical set**, in the second argument. -/
theorem criticalHessian_apply_mfderiv_eq_zero {γ : S → M} {s : S}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ s)) (hγ : MDifferentiableAt J I γ s)
    (hcrit : ∀ᶠ t in 𝓝 s, γ t ∈ criticalPoints I f) (u : TangentSpace J s)
    (w : TangentSpace I (γ s)) :
    criticalHessian I f (γ s) w (mfderiv J I γ s u) = 0 := by
  rw [criticalHessian_apply_swap hf]
  exact criticalHessian_mfderiv_apply_eq_zero hf hγ hcrit u w

end Tangent
section Family

variable {F G S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace S] [ChartedSpace G S] [IsManifold I 1 M]
  {i : S → M} {s : S}

/-- **The critical Hessian vanishes along a family of critical points.** If a differentiable map
`i` sends every point near `s` to a critical point of a function `f` which is `C²` at `i s`, then
every tangent vector to `i` at `s` lies in the kernel of the critical Hessian at `i s`. -/
theorem criticalHessian_mfderiv_eq_zero (hf : ContMDiffAt I 𝓘(ℝ) 2 f (i s))
    (hi : MDifferentiableAt J I i s) (hcrit : ∀ᶠ t in 𝓝 s, i t ∈ criticalPoints I f)
    (u : TangentSpace J s) : criticalHessian I f (i s) (mfderiv J I i s u) = 0 := by
  set ψ := extChartAt I (i s)
  set g := f ∘ ψ.symm
  have hg : ContDiffAt ℝ 2 g (ψ (i s)) := hf.contDiffAt_comp_extChartAt_symm
  have hDg : DifferentiableAt ℝ (fderiv ℝ g) (ψ (i s)) :=
    (hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hψ : MDifferentiableAt I 𝓘(ℝ, E) ψ (i s) :=
    mdifferentiableAt_extChartAt (mem_chart_source H (i s))
  have hψi : MDifferentiableAt J 𝓘(ℝ, E) (ψ ∘ i) s := hψ.comp s hi
  -- The coordinate differential of `f` vanishes at the chart image of every nearby `i t`.
  have hzero : fderiv ℝ g ∘ ψ ∘ i =ᶠ[𝓝 s] fun _ ↦ 0 := by
    have hsrc : ∀ᶠ t in 𝓝 s, i t ∈ ψ.source :=
      hi.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (i s))
    have hdiff : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ g (ψ (i t)) :=
      hψi.continuousAt.eventually
        ((hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp))
    filter_upwards [hcrit, hsrc, hdiff] with t ht hts htd
    exact (mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero hts htd).1
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 ht)
  -- Differentiating this identity at `s` gives `D²g ∘ d(ψ ∘ i) = 0`, and `dψ` is the identity.
  have hcomp := (hDg.hasFDerivAt.hasMFDerivAt.comp s hψi.hasMFDerivAt).mfderiv
  have hψi' : mfderiv J 𝓘(ℝ, E) (ψ ∘ i) s = mfderiv J I i s := by
    rw [mfderiv_comp s hψ hi, mfderiv_extChartAt_self]
    exact ContinuousLinearMap.id_comp _
  rw [hzero.mfderiv_eq, mfderiv_const, hψi'] at hcomp
  exact (congr($hcomp u)).symm

/-- The tangent directions of a family of critical points lie in the radical of the critical
Hessian. -/
theorem range_mfderiv_le_radical_criticalHessian (hf : ContMDiffAt I 𝓘(ℝ) 2 f (i s))
    (hi : MDifferentiableAt J I i s) (hcrit : ∀ᶠ t in 𝓝 s, i t ∈ criticalPoints I f) :
    (mfderiv J I i s).range ≤
      (criticalHessian I f (i s)).toBilinForm.toQuadraticMap.radical := by
  rw [radical_toQuadraticMap_toBilinForm_criticalHessian hf]
  rintro _ ⟨u, rfl⟩
  exact criticalHessian_mfderiv_eq_zero hf hi hcrit u

end Family

section Comp

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace M'] [ChartedSpace H' M']
  {φ : M' → M} {y : M'}

/-- **The second-order chain rule at a critical point.** If `x = φ y` is a critical point of a
function `f` which is `C²` there, and `φ` is `C²` at `y`, then the critical Hessian of `f ∘ φ` at
`y` is the critical Hessian of `f` at `x` evaluated on the images of the tangent vectors under the
derivative of `φ`. The first-order term of the chain rule vanishes because `df = 0` at `x`. No
condition is put on the derivative of `φ`, which may fail to be injective or surjective. Naming
the image point `x` lets the result be stated where `φ y` is only propositionally equal to it. -/
theorem criticalHessian_comp_apply {x : M} (hφx : φ y = x) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hφ : ContMDiffAt I' I 2 φ y) (hcrit : x ∈ criticalPoints I f) (u w : TangentSpace I' y) :
    criticalHessian I' (f ∘ φ) y u w =
      criticalHessian I f x (mfderiv I' I φ y u) (mfderiv I' I φ y w) := by
  subst hφx
  have hφd : MDifferentiableAt I' I φ y := hφ.mdifferentiableAt two_ne_zero
  have hy : writtenInExtChartAt I' I y φ (extChartAt I' y y) = extChartAt I (φ y) (φ y) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source y)
  -- Near the chart image of `y`, the coordinate expression of `f ∘ φ` factors through the
  -- coordinate expression of `φ` in the charts at `y` and `φ y`.
  have heq := hφd.continuousAt.comp_comp_extChartAt_symm_eventuallyEq (I := I') (I' := I) f
  have hcrit' : fderiv ℝ (f ∘ (extChartAt I (φ y)).symm)
      (writtenInExtChartAt I' I y φ (extChartAt I' y y)) = 0 := by
    rw [hy, ← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
    exact mem_criticalPoints.mp hcrit
  have key := fderiv_fderiv_comp_apply_of_fderiv_eq_zero
    (hy ▸ hf.contDiffAt_comp_extChartAt_symm) hφ.contDiffAt_writtenInExtChartAt hcrit' u w
  rw [criticalHessian_def, heq.fderiv.fderiv_eq]
  refine key.trans ?_
  rw [hy, hφd.mfderiv_eq_fderiv_extChartAt_conj rfl]
  -- `writtenInExtChartAt` is by definition `φ` read in the extended charts at `y` and `φ y`.
  rfl

/-- **The second-order chain rule as quadratic forms.** If `φ y` is a critical point of a
function `f` which is `C²` there, and `φ` is `C²` at `y`, then the quadratic form of the critical
Hessian of `f ∘ φ` at `y` is that of `f` at `φ y` precomposed with `dφ_y`. No condition is put on
`dφ_y`. -/
theorem toQuadraticMap_toBilinForm_criticalHessian_comp (hf : ContMDiffAt I 𝓘(ℝ) 2 f (φ y))
    (hφ : ContMDiffAt I' I 2 φ y) (hcrit : φ y ∈ criticalPoints I f) :
    (criticalHessian I' (f ∘ φ) y).toBilinForm.toQuadraticMap =
      (criticalHessian I f (φ y)).toBilinForm.toQuadraticMap.comp
        (mfderiv I' I φ y : TangentSpace I' y →ₗ[ℝ] TangentSpace I (φ y)) := by
  ext u
  simp [criticalHessian_comp_apply rfl hf hφ hcrit]

end Comp

section PartialDiffeomorph

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}

/-- **The critical Hessian read through a partial diffeomorphism onto a normed space.** If `f` is
`C²` and critical at a point `x` of the source of a `C²` partial diffeomorphism `κ` onto a normed
space `F`, the quadratic form of the critical Hessian of `f` at `x` is the Hessian quadratic form
of the coordinate expression `f ∘ κ⁻¹` at `κ x`, precomposed with `dκ_x`. -/
theorem toQuadraticMap_toBilinForm_criticalHessian_eq_comp_partialDiffeomorph
    {κ : PartialDiffeomorph I 𝓘(ℝ, F) M F n} (hn : 2 ≤ n) (hx : x ∈ κ.source)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hfx : mvfderiv I f x = 0) :
    (criticalHessian I f x).toBilinForm.toQuadraticMap =
      (hessianQuadraticForm (f ∘ κ.symm) (κ x)).comp
        (mfderiv I 𝓘(ℝ, F) κ x : TangentSpace I x →ₗ[ℝ] TangentSpace 𝓘(ℝ, F) (κ x)) := by
  have hn0 : n ≠ 0 := fun h ↦ by simp [h] at hn
  have hκ : ContMDiffAt I 𝓘(ℝ, F) 2 κ x :=
    (κ.contMDiffOn.contMDiffAt (κ.open_source.mem_nhds hx)).of_le hn
  have hcrit : κ x ∈ criticalPoints 𝓘(ℝ, F) (f ∘ κ.symm) := by
    rw [mem_criticalPoints, mvfderiv_eq_fderiv,
      κ.fderiv_comp_symm_eq_zero hn0 hx (hf.mdifferentiableAt two_ne_zero) hfx,
      ContinuousLinearMap.zero_comp]
  -- Near `x`, `f` is its coordinate expression read through `κ`.
  have hfe : f =ᶠ[𝓝 x] (f ∘ κ.symm) ∘ κ :=
    eventually_of_mem (κ.open_source.mem_nhds hx) fun y hy ↦ by simp [κ.left_inv hy]
  rw [criticalHessian_congr_of_eventuallyEq hfe, toQuadraticMap_toBilinForm_criticalHessian_comp
    (contMDiffAt_iff_contDiffAt.2 (κ.contDiffAt_comp_symm hn hx hf)) hκ hcrit,
    toQuadraticMap_toBilinForm_criticalHessian_modelSpace]
  -- The two sides differ only in the coercions of `dκ_x` to a linear map: both compose the
  -- Hessian form on `F` with `dκ_x`, whose codomain `TangentSpace 𝓘(ℝ, F) (κ x)` is `F` by
  -- definition, but through different instance paths, so no rewriting lemma matches them.
  rfl

/-- **The critical Hessian evaluated through a partial diffeomorphism.** If `f` is `C²` and
critical at a point `x` of the source of a `C²` partial diffeomorphism `κ` onto a normed space `F`,
the critical Hessian of `f` at `x` evaluated twice on `v` is the Hessian quadratic form of the
coordinate expression `f ∘ κ⁻¹` at `κ x` evaluated on `dκ_x v`. -/
theorem criticalHessian_apply_self_eq_hessianQuadraticForm_comp_symm
    {κ : PartialDiffeomorph I 𝓘(ℝ, F) M F n} (hn : 2 ≤ n) (hx : x ∈ κ.source)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hfx : mvfderiv I f x = 0) (v : TangentSpace I x) :
    criticalHessian I f x v v = hessianQuadraticForm (f ∘ κ.symm) (κ x) (mvfderiv I κ x v) := by
  have h₁ : criticalHessian I f x v v = ((hessianQuadraticForm (f ∘ κ.symm) (κ x)).comp
      (mfderiv I 𝓘(ℝ, F) κ x : TangentSpace I x →ₗ[ℝ] TangentSpace 𝓘(ℝ, F) (κ x))) v := by
    simpa using congr($(toQuadraticMap_toBilinForm_criticalHessian_eq_comp_partialDiffeomorph
      hn hx hf hfx) v)
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply κ x v, NormedSpace.fromTangentSpace_apply]
  exact h₁.trans (QuadraticMap.comp_apply _ _ _)

/-- **The Morse index through a partial diffeomorphism.** If `f` is `C²` and critical at a point
`x` of the source of a `C²` partial diffeomorphism `κ` onto a normed space `F`, the Morse index of
`f` at `x` is the Morse index of the coordinate expression `f ∘ κ⁻¹` at `κ x`. -/
theorem manifoldMorseIndex_eq_morseIndex_comp_symm [FiniteDimensional ℝ E]
    {κ : PartialDiffeomorph I 𝓘(ℝ, F) M F n} (hn : 2 ≤ n) (hx : x ∈ κ.source)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hfx : mvfderiv I f x = 0) :
    manifoldMorseIndex I f x = morseIndex (f ∘ κ.symm) (κ x) := by
  have hn0 : n ≠ 0 := fun h ↦ by simp [h] at hn
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [manifoldMorseIndex_eq_sigNeg_criticalHessian,
    toQuadraticMap_toBilinForm_criticalHessian_eq_comp_partialDiffeomorph hn hx hf hfx,
    morseIndex_def]
  exact QuadraticForm.sigNeg_comp_of_surjective _ (κ.isInvertible_mfderiv hn0 hx).surjective

end PartialDiffeomorph

section Chart

variable {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 2 M)
  (hx : x ∈ e.source)
include he hx

/-- The transition from the preferred chart at `x` to a chart `e` of the maximal atlas is `C²` at
the chart image of `x`, with the invertible manifold derivative of `e` as its derivative there,
and every preferred coordinate expression factors through it near that point. The coordinate
expression in `e` of a function which is `C²` at `x` is `C²` at the image of that point. -/
private theorem exists_transition :
    ∃ φ : E → E, φ (extChartAt I x x) = e.extend I x ∧ ContDiffAt ℝ 2 φ (extChartAt I x x) ∧
      fderiv ℝ φ (extChartAt I x x) = mvfderiv I (e.extend I) x ∧
      (fderiv ℝ φ (extChartAt I x x)).IsInvertible ∧
      (∀ f : M → ℝ, f ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)]
        (f ∘ (e.extend I).symm) ∘ φ) ∧
      ∀ f : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 f x →
        ContDiffAt ℝ 2 (f ∘ (e.extend I).symm) (φ (extChartAt I x x)) := by
  have hD := (TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm (I := I) (f := e.extend I)
    (x := x)).symm
  have hφx : (e.extend I ∘ (extChartAt I x).symm) (extChartAt I x x) = e.extend I x := by simp
  refine ⟨e.extend I ∘ (extChartAt I x).symm, hφx, contDiffAt_extend_comp_extChartAt_symm he hx,
    hD, isInvertible_fderiv_extend_comp_extChartAt_symm
      (IsManifold.maximalAtlas_subset_of_le (by norm_num) he) hx, fun f ↦ ?_,
    fun f hf ↦ hφx ▸ (contMDiffAt_iff_contDiffAt_comp_extend_symm he hx).mp hf⟩
  rw [comp_assoc]
  exact (extend_symm_comp_extend_comp_extChartAt_symm_eventuallyEq hx).fun_comp f |>.symm

/-- **The critical Hessian in an arbitrary chart.** At a critical point of a `C²` function on a
boundaryless manifold, the critical Hessian is the Hessian of the coordinate expression in any
chart `e` of the `C²` maximal atlas, evaluated on the images of the tangent vectors under the
derivative of `e`. In particular it does not depend on the choice of chart. -/
theorem criticalHessian_apply_eq_of_mem_maximalAtlas (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hcrit : mvfderiv I f x = 0) (v w : TangentSpace I x) :
    criticalHessian I f x v w =
      fderiv ℝ (fderiv ℝ (f ∘ (e.extend I).symm)) (e.extend I x)
        (mvfderiv I (e.extend I) x v) (mvfderiv I (e.extend I) x w) := by
  obtain ⟨φ, hφx, hφ, hDφ, -, hfg, hreg⟩ := exists_transition he hx
  have key := fderiv_fderiv_comp_apply_of_fderiv_eq_zero (hreg f hf) hφ
    (hφx ▸ (mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
      (IsManifold.maximalAtlas_subset_of_le (by norm_num) he) hx).mp hcrit) v w
  rw [← (hfg f).fderiv.fderiv_eq, hDφ, hφx] at key
  exact key

/-- At a critical point of a `C²` function on a boundaryless manifold, the derivative of a chart `e`
of the `C²` maximal atlas is an isometry from the critical Hessian to the Hessian of the coordinate
expression in `e`. -/
private theorem exists_isometryEquiv_criticalHessian (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hcrit : mvfderiv I f x = 0) :
    ∃ ι : (criticalHessian I f x).toBilinForm.IsometryEquiv
        (fderiv ℝ (fderiv ℝ (f ∘ (e.extend I).symm)) (e.extend I x)).toBilinForm,
      (ι : TangentSpace I x ≃ₗ[ℝ] E).toLinearMap = (mvfderiv I (e.extend I) x).toLinearMap := by
  obtain ⟨D, hD⟩ :=
    isInvertible_mvfderiv_extend (IsManifold.maximalAtlas_subset_of_le (by norm_num) he) hx
  have hH (u t : TangentSpace I x) : criticalHessian I f x u t =
      fderiv ℝ (fderiv ℝ (f ∘ (e.extend I).symm)) (e.extend I x) (D u) (D t) := by
    rw [criticalHessian_apply_eq_of_mem_maximalAtlas he hx hf hcrit, ← hD]
    simp only [ContinuousLinearEquiv.coe_coe]
  refine ⟨⟨D.toLinearEquiv, fun u t ↦ (hH u t).symm⟩, ?_⟩
  rw [← hD]
  exact (D.toLinearMap_toContinuousLinearMap).symm

/-- **The kernel of the critical Hessian in an arbitrary chart.** At a critical point of a `C²`
function on a boundaryless manifold, a tangent vector lies in the kernel of the critical Hessian
exactly when its image under the derivative of a chart `e` of the `C²` maximal atlas lies in the
kernel of the Hessian of the coordinate expression in `e`. -/
theorem ker_criticalHessian_eq_comap_of_mem_maximalAtlas (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hcrit : mvfderiv I f x = 0) :
    (criticalHessian I f x).ker =
      (fderiv ℝ (fderiv ℝ (f ∘ (e.extend I).symm)) (e.extend I x)).ker.comap
        (mvfderiv I (e.extend I) x).toLinearMap := by
  obtain ⟨ι, hι⟩ := exists_isometryEquiv_criticalHessian he hx hf hcrit
  rw [← ContinuousLinearMap.ker_toBilinForm, ← ContinuousLinearMap.ker_toBilinForm, ← ι.map_ker,
    ← hι]
  exact (Submodule.comap_map_eq_of_injective ι.toLinearEquiv.injective _).symm

/-- **The dimension of the kernel of the critical Hessian in an arbitrary chart.** At a critical
point of a `C²` function on a boundaryless manifold, the kernel of the critical Hessian has the
dimension of the kernel of the Hessian of the coordinate expression in any chart `e` of the `C²`
maximal atlas. -/
theorem finrank_ker_criticalHessian_eq_of_mem_maximalAtlas (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hcrit : mvfderiv I f x = 0) :
    Module.finrank ℝ (criticalHessian I f x).ker =
      Module.finrank ℝ (fderiv ℝ (fderiv ℝ (f ∘ (e.extend I).symm)) (e.extend I x)).ker := by
  obtain ⟨ι, -⟩ := exists_isometryEquiv_criticalHessian he hx hf hcrit
  rw [← ContinuousLinearMap.ker_toBilinForm, ← ContinuousLinearMap.ker_toBilinForm, ← ι.map_ker,
    LinearEquiv.finrank_map_eq]

/-- **Nondegeneracy in an arbitrary chart.** On a boundaryless manifold, `x` is a nondegenerate
critical point of `f` exactly when the coordinate expression of `f` in any chart `e` of the `C²`
maximal atlas has a nondegenerate critical point at the image of `x`. -/
theorem isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas :
    IsManifoldNondegenerateCriticalPoint I f x ↔
      IsNondegenerateCriticalPoint (f ∘ (e.extend I).symm) (e.extend I x) := by
  have hsmooth := contMDiffAt_iff_contDiffAt_comp_extend_symm (f := f) he hx
  by_cases hf : ContMDiffAt I 𝓘(ℝ) 2 f x
  · obtain ⟨φ, hφx, hφ, -, hinv, hfg, hreg⟩ := exists_transition he hx
    rw [isManifoldNondegenerateCriticalPoint_iff, ← hφx,
      ← isNondegenerateCriticalPoint_comp_iff (hreg f hf) hφ hinv]
    exact ⟨fun h ↦ h.congr_of_eventuallyEq (hfg f), fun h ↦ h.congr_of_eventuallyEq (hfg f).symm⟩
  · exact iff_of_false (fun h ↦ hf h.contMDiffAt) fun h ↦ hf (hsmooth.mpr h.contDiffAt)

omit hx in
/-- A nondegenerate critical point of the coordinate expression in the target of a chart of the
`C²` maximal atlas gives a nondegenerate critical point at its inverse image. -/
theorem isManifoldNondegenerateCriticalPoint_symm_of_mem_maximalAtlas
    {v : E} (hv : v ∈ (e.extend I).target)
    (h : IsNondegenerateCriticalPoint (f ∘ (e.extend I).symm) v) :
    IsManifoldNondegenerateCriticalPoint I f ((e.extend I).symm v) := by
  have hs : (e.extend I).symm v ∈ e.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using (e.extend I).map_target hv
  apply (isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he hs).mpr
  simpa only [(e.extend I).right_inv hv] using h

/-- **The Morse index in an arbitrary chart.** At a critical point of a `C²` function on a
boundaryless manifold, the Morse index is the Morse index of the coordinate expression in any chart
`e` of the `C²` maximal atlas. -/
theorem manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hcrit : mvfderiv I f x = 0) :
    manifoldMorseIndex I f x = morseIndex (f ∘ (e.extend I).symm) (e.extend I x) := by
  obtain ⟨φ, hφx, hφ, -, hinv, hfg, hreg⟩ := exists_transition he hx
  rw [manifoldMorseIndex_def, morseIndex_congr_of_eventuallyEq (hfg f),
    morseIndex_comp (hreg f hf) hφ (hφx ▸ (mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
      (IsManifold.maximalAtlas_subset_of_le (by norm_num) he) hx).mp hcrit) hinv, hφx]

omit hx in
/-- At a nondegenerate critical point in a chart's target, the coordinate Morse index equals
the manifold Morse index at its inverse image. -/
theorem manifoldMorseIndex_symm_eq_morseIndex_of_mem_maximalAtlas
    {v : E} (hv : v ∈ (e.extend I).target)
    (h : IsNondegenerateCriticalPoint (f ∘ (e.extend I).symm) v) :
    manifoldMorseIndex I f ((e.extend I).symm v) =
      morseIndex (f ∘ (e.extend I).symm) v := by
  have hs : (e.extend I).symm v ∈ e.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using (e.extend I).map_target hv
  have hnd := isManifoldNondegenerateCriticalPoint_symm_of_mem_maximalAtlas he hv h
  rw [manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas he hs hnd.contMDiffAt
    (mem_criticalPoints.1 hnd.mem_criticalPoints), (e.extend I).right_inv hv]

omit hx in
/-- **Morse in a chart.** On a boundaryless manifold, a function `f` smooth at every point of a
subset `s` of the source of a chart `e` of the `C²` maximal atlas is Morse on `s` exactly when its
coordinate expression `f ∘ (e.extend I).symm` has only nondegenerate critical points on
`e.extend I '' s`. -/
theorem isMorseOn_iff_of_mem_maximalAtlas {s : Set M} (hf : ∀ x ∈ s, ContMDiffAt I 𝓘(ℝ) ∞ f x)
    (hs : s ⊆ e.source) :
    IsMorseOn I f s ↔
      HasNondegenerateCriticalPointsOn (f ∘ (e.extend I).symm) (e.extend I '' s) := by
  have he₁ : e ∈ IsManifold.maximalAtlas I 1 M := IsManifold.maximalAtlas_subset_of_le (by simp) he
  -- Criticality and nondegeneracy at a point of `s` may be read in the chart `e`.
  have hcrit {x : M} (hx : x ∈ s) :
      x ∈ criticalPoints I f ↔ fderiv ℝ (f ∘ (e.extend I).symm) (e.extend I x) = 0 :=
    mem_criticalPoints.trans (mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero he₁ (hs hx))
  rw [isMorseOn_iff_criticalPoints, hasNondegenerateCriticalPointsOn_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun x hx ↦ (hf x hx).contMDiffWithinAt, fun x hx hx₀ ↦ ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩ hx₀
    exact (isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he (hs hx)).1
      (h.2 x hx ((hcrit hx).2 hx₀))
  · exact (isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he (hs hx)).2
      (h (mem_image_of_mem _ hx) ((hcrit hx).1 hx₀))

end Chart

/-- **The critical Hessian in the tangent coordinates of a chart.** Let `x` be a critical point
of a `C²` function `f` in the source of the preferred chart at `x₀`. On the tangent vectors at `x`
whose coordinates in the canonical tangent-bundle trivialization at `x₀` are `a` and `b`, the
critical Hessian is the second derivative at `x` of the coordinate expression of `f` in the
preferred extended chart at `x₀`, applied to `a` and `b`. -/
theorem criticalHessian_trivializationAt_symm_apply [IsManifold I 2 M] {x₀ : M}
    (hx : x ∈ (chartAt H x₀).source) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hcrit : mvfderiv I f x = 0) (a b : E) :
    criticalHessian I f x ((trivializationAt E (TangentSpace I) x₀).symm x a)
        ((trivializationAt E (TangentSpace I) x₀).symm x b) =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ x) a b := by
  set t := trivializationAt E (TangentSpace I) x₀
  have hxt : x ∈ t.baseSet := by simpa [t] using hx
  -- The derivative of the preferred chart at `x₀` undoes the inverse trivialization at `x₀`.
  have hcoord (c : E) : mvfderiv I (extChartAt I x₀) x (t.symm x c) = c := by
    have h : t.continuousLinearMapAt ℝ x (t.symm x c) = c := by
      rw [← Bundle.Trivialization.symmL_apply (R := ℝ) t hxt]
      exact t.continuousLinearMapAt_symmL hxt c
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hx] at h
    rwa [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  rw [criticalHessian_apply_eq_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀) hx hf
    hcrit, ← extChartAt, hcoord, hcoord]

/-- **The Morse index is lower semicontinuous on the critical set.** On a boundaryless manifold,
if `f` is `C²` at `x`, then at every critical point of `f` near `x` the Morse index is at least
the Morse index at `x`. The point `x` need not be critical, nor nondegenerate. -/
theorem eventually_manifoldMorseIndex_le [IsManifold I 2 M]
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    ∀ᶠ y in 𝓝 x, y ∈ criticalPoints I f → manifoldMorseIndex I f x ≤ manifoldMorseIndex I f y := by
  -- Both indices are read in the preferred chart at `x`: at `x` by definition, and at nearby
  -- critical points because there the Morse index may be computed in any chart.
  set e := chartAt H x
  have he : e ∈ IsManifold.maximalAtlas I 2 M := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ e.source := mem_chart_source H x
  have hg := (contMDiffAt_iff_contDiffAt_comp_extend_symm he hx).1 hf
  have hcont : ContinuousAt (e.extend I) x := e.continuousAt_extend hx
  filter_upwards [hcont.eventually (eventually_morseIndex_le hg),
    hcont.eventually (hg.eventually (by simp)), e.open_source.mem_nhds hx]
    with y hidx hreg hy hcrit
  rw [manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas he hy
    ((contMDiffAt_iff_contDiffAt_comp_extend_symm he hy).2 hreg) (mem_criticalPoints.1 hcrit)]
  simpa only [manifoldMorseIndex_def, extChartAt] using hidx

end Boundaryless

end TauCeti
