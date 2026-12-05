/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Orientation.Euclidean
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import TauCeti.Geometry.Manifold.VectorField.ZeroIndex
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Circle.Loop
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Complex.NondegenerateZeroDegree
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The degree of a vector field around a nondegenerate zero of a surface

Let `X` be a vector field on an oriented Riemannian surface `M` with a nondegenerate zero `p`, and
let `(t₀, t₁)` be a frame which is continuous at `p` and positively oriented at `p`.
Read through an orientation-preserving parametrization `g` with `g 0 = p`, consider any
continuous circle-valued loop on a sufficiently small circle about `0` satisfying the formula

`ζ ↦ ⟪t₀, X / ‖X‖⟫ + ⟪t₁, X / ‖X‖⟫ i` at `g (r ζ)`.

Every such loop has degree `TauCeti.zeroSign I X p`, the sign of the determinant of the
derivative of `X` at `p` (`TauCeti.eventually_degree_toBasedLoop_eq_zeroSign`). So the index of a
nondegenerate zero, defined by the sign of the Jacobian, is the winding number of the field around
the zero, measured by any such loop in a positively oriented frame.

The proof reads the frame coefficients `c = ⟪t₀, X⟫ + ⟪t₁, X⟫ i` of `X` along `g` as a map of the
plane vanishing at `0`. In the chart `φ` at `p` they are `A y (U (φ y))`, where `U` is the
coordinate field of `X` and `A y` reads a vector of the trivialization at `p` in the frame at `y`.
Since `U` vanishes at `φ p`, only the continuity of the frame enters the derivative
(`HasFDerivWithinAt.clm_apply_of_eq_zero`): `c ∘ g` has at `0` the derivative `A p ∘ dU ∘ dg`,
whose determinant is `det dU` times the determinant of `dg` read in the frame at `p`. The second
factor is positive, because `g` preserves orientation and the frame is positively oriented. The
planar theorem `HasFDerivAt.eventually_degree_toBasedLoop_eq_sign_det` then computes the degree of
the direction loops of `c ∘ g`. These are the loops above: such a loop is `c / ‖X‖` along the
circle and has norm one, which forces `‖c‖ = ‖X‖` there.

This is the step of Chern's proof of the Gauss–Bonnet theorem that identifies the integral of the
angle form around a zero of `X`, `-2π` times the degree of this loop
(`TauCeti.integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_two_pi_mul_degree`), with `-2π` times
the index `TauCeti.zeroSign I X p` that the Poincaré–Hopf theorem sums
(`TauCeti.IsMorse.finsum_sign_det_vectorFieldChartDerivative_mgradient`).

## Main results

* `TauCeti.eventually_degree_toBasedLoop_eq_zeroSign`: around a nondegenerate zero `p` of a
  vector field on an oriented Riemannian surface, the loops of directions of the field in a
  positively oriented frame, whenever these continuous circle-valued loops exist, have
  degree `zeroSign I X p`.

## References

* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §6 (the index of a nondegenerate zero is the sign of the determinant).
* S.-S. Chern, *A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds*, Ann. of Math. 45 (1944), 747–752.
* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer, 2018, Chapter 9.
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! ### Frame coefficients near a point -/

variable (t : Fin 2 → (x : M) → TangentSpace I x) (p : M)

/-- The frame coefficients `⟪t₀ y, v⟫ + ⟪t₁ y, v⟫ i` of a vector `v` of the trivialization of the
tangent bundle at `p`, read at `y`. -/
private def frameCoeff (y : M) : E →L[ℝ] ℂ :=
  ((innerSL ℝ (t 0 y)).smulRight (1 : ℂ) + (innerSL ℝ (t 1 y)).smulRight Complex.I).comp
    ((trivializationAt E (TangentSpace I) p).symmL ℝ y)

omit [FiniteDimensional ℝ E] in
private theorem frameCoeff_apply (y : M) (v : E) :
    frameCoeff t p y v = (inner ℝ (t 0 y) ((trivializationAt E (TangentSpace I) p).symmL ℝ y v) :
      ℂ) + inner ℝ (t 1 y) ((trivializationAt E (TangentSpace I) p).symmL ℝ y v) * Complex.I := by
  simp [frameCoeff, Complex.real_smul]

variable {t p}

omit [FiniteDimensional ℝ E] in
/-- At `p` itself the trivialization at `p` is the identity, so `frameCoeff t p p` gives the
frame coefficients at `p`. -/
private theorem frameCoeff_self_apply (v : E) :
    frameCoeff t p p v = (inner ℝ (t 0 p) v : ℂ) + inner ℝ (t 1 p) v * Complex.I := by
  have h₁ := DFunLike.congr_fun (TangentBundle.symmL_trivializationAt_eq_core (I := I)
    (mem_chart_source H p)) v
  have h₂ : tangentCoordChange I p p p v = v := tangentCoordChange_self (mem_extChartAt_source p)
  rw [frameCoeff_apply, h₁.trans h₂]

/-- A frame continuous at `p` has frame coefficients continuous at `p`. -/
private theorem continuousAt_frameCoeff
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (ht : ∀ i, ContinuousAt (fun x ↦ (t i x : TangentBundle I M)) p) :
    ContinuousAt (frameCoeff t p) p := by
  set T := trivializationAt E (TangentSpace I) p
  have hpT : p ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  -- The vector fields with constant coordinates `v` in `T` are continuous at `p`.
  have hsymm (v : E) : ContinuousAt (fun y ↦ (T.symmL ℝ y v : TangentBundle I M)) p := by
    refine (T.continuousAt_symm_prodMk_left hpT (v := v)).congr ?_
    filter_upwards [T.open_baseSet.mem_nhds hpT] with y hy
    rw [T.symmL_apply hy, T.mk_symm hy]
  refine continuousAt_clm_apply.2 fun v ↦ ?_
  simp only [frameCoeff_apply]
  exact (Complex.continuous_ofReal.continuousAt.comp ((ht 0).inner_bundle (hsymm v))).add
    ((Complex.continuous_ofReal.continuousAt.comp ((ht 1).inner_bundle (hsymm v))).mul
      continuousAt_const)

omit [FiniteDimensional ℝ E] in
/-- On the chart at `p`, `frameCoeff t p y` reads the coordinate field of `X` at `y` back as the
frame coefficients of `X y`. -/
private theorem frameCoeff_mpullback_extChartAt_symm [I.Boundaryless]
    (X : (x : M) → TangentSpace I x) {y : M} (hy : y ∈ (chartAt H p).source) :
    frameCoeff t p y
        (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X (extChartAt I p y)) =
      (inner ℝ (t 0 y) (X y) : ℂ) + inner ℝ (t 1 y) (X y) * Complex.I := by
  have hy' : y ∈ (extChartAt I p).source := by rwa [extChartAt_source]
  have hUy : VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X (extChartAt I p y) =
      tangentCoordChange I y p y (X y) := by
    rw [VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv X hy'
      (by simp [I.range_eq_univ]), (hasMFDerivAt_extChartAt hy).mfderiv,
      mfderiv_chartAt_eq_tangentCoordChange hy]
    -- The two sides differ only in reading the tangent spaces as the model space `E`.
    rfl
  -- The trivialization at `p` inverts the derivative of the chart at `p`.
  have hTy : (trivializationAt E (TangentSpace I) p).symmL ℝ y
      (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X (extChartAt I p y)) = X y := by
    rw [hUy]
    exact (DFunLike.congr_fun (TangentBundle.symmL_trivializationAt_eq_core (I := I) hy) _).trans
      ((tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy'⟩,
        mem_extChartAt_source y⟩).trans (tangentCoordChange_self (mem_extChartAt_source y)))
  exact (frameCoeff_apply t p y _).trans (by rw [hTy])

/-- **The derivative of the frame coefficients at a zero.** Let `X` vanish at `p` and be
differentiable there, let `t` be a frame continuous at `p`, and let `γ` be differentiable at `x₀`
with `γ x₀ = p`. Then the frame coefficients `⟪t₀, X⟫ + ⟪t₁, X⟫ i` along `γ` have at `x₀` the
derivative `frameCoeff t p p ∘ dU ∘ dφ ∘ dγ`, for the coordinate field `U` of `X` in the chart
`φ` at `p`. -/
private theorem hasFDerivAt_frameCoeff_comp [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {X : (x : M) → TangentSpace I x}
    (hX : MDifferentiableAt I I.tangent (fun x ↦ (X x : TangentBundle I M)) p) (hXp : X p = 0)
    (ht : ∀ i, ContinuousAt (fun x ↦ (t i x : TangentBundle I M)) p) {γ : F → M} {x₀ : F}
    (hγ : MDifferentiableAt 𝓘(ℝ, F) I γ x₀) (hγ₀ : γ x₀ = p) :
    HasFDerivAt
      (fun w ↦ (inner ℝ (t 0 (γ w)) (X (γ w)) : ℂ) + inner ℝ (t 1 (γ w)) (X (γ w)) * Complex.I)
      ((frameCoeff t p p).comp
        ((fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X)
          (extChartAt I p p)).comp
            ((mfderiv I 𝓘(ℝ, E) (extChartAt I p) p).comp (mfderiv 𝓘(ℝ, F) I γ x₀)))) x₀ := by
  subst hγ₀
  set φ := extChartAt I (γ x₀)
  set U := VectorField.mpullback 𝓘(ℝ, E) I φ.symm X with hUdef
  -- The coordinate field `U` of `X` is differentiable at `φ p`, where it vanishes.
  have hU : HasFDerivAt U (fderiv ℝ U (φ (γ x₀))) (φ (γ x₀)) := by
    have h := hX.differentiableAt_mpullbackWithin_extChartAt_symm
    rw [I.range_eq_univ, VectorField.mpullbackWithin_univ] at h
    exact h.hasFDerivAt
  have hU₀ : U (φ (γ x₀)) = 0 := by
    rw [hUdef, VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv X (mem_extChartAt_source _)
      (by simp [I.range_eq_univ]), hXp]
    exact map_zero _
  have hφγ : HasFDerivAt (fun w ↦ φ (γ w))
      ((mfderiv I 𝓘(ℝ, E) φ (γ x₀)).comp (mfderiv 𝓘(ℝ, F) I γ x₀)) x₀ :=
    hasMFDerivAt_iff_hasFDerivAt.1 <|
      (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H _)).hasMFDerivAt.comp x₀
        hγ.hasMFDerivAt
  -- At a zero of `U`, the variation of the frame coefficients does not contribute.
  have h := (HasFDerivWithinAt.clm_apply_of_eq_zero (s := univ)
    ((continuousAt_frameCoeff ht).comp hγ.continuousAt).continuousWithinAt
    (HasFDerivAt.comp (g := U) (f := fun w ↦ φ (γ w)) x₀ hU hφγ).hasFDerivWithinAt
    hU₀).hasFDerivAt univ_mem
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuousAt.preimage_mem_nhds (chart_source_mem_nhds H (γ x₀))] with w hw
  exact (frameCoeff_mpullback_extChartAt_symm X hw).symm

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- A unit complex number given by the frame coordinates of the direction `v / ‖v‖` of a vector
`v` is the direction `c / ‖c‖` of its frame coordinates `c = ⟪t₀, v⟫ + ⟪t₁, v⟫ i`; in particular
`‖c‖ = ‖v‖`. -/
private theorem eq_frameCoeff_div_norm {y : M} {v : TangentSpace I y} {z : ℂ} (hz : ‖z‖ = 1)
    (h : z = inner ℝ (t 0 y) (‖v‖⁻¹ • v) + inner ℝ (t 1 y) (‖v‖⁻¹ • v) * Complex.I) :
    z = ((inner ℝ (t 0 y) v : ℂ) + inner ℝ (t 1 y) v * Complex.I) /
      ‖(inner ℝ (t 0 y) v : ℂ) + inner ℝ (t 1 y) v * Complex.I‖ := by
  set c : ℂ := (inner ℝ (t 0 y) v : ℂ) + inner ℝ (t 1 y) v * Complex.I
  have hzc : z = c / ‖v‖ := by
    rw [h]
    simp only [c, real_inner_smul_right]
    push_cast
    ring
  have hv : ‖v‖ ≠ 0 := fun h ↦ by simp [hzc, h] at hz
  rw [hzc, norm_div, Complex.norm_real, norm_norm, div_eq_one_iff_eq hv] at hz
  rw [hzc, hz]

/-! ### The degree around a nondegenerate zero -/

/-- **The sign of the derivative of the frame coefficients.** Let the frame `t` be
positively oriented at `p`, and let `D : ℝ² ≃ T_p M` preserve orientation. If `Dh = D ∘ e` for the
identification `e` of `ℂ` with `ℝ²` by `Complex.orthonormalBasisOneI`, then for every
endomorphism `K` of the model space, `frameCoeff t p p ∘ K ∘ Dh` has determinant of the sign of
`det K`. -/
private theorem sign_det_frameCoeff_comp (o : Manifold.Orientation I M (Fin 2))
    (hor : 0 < riemannianVolumeForm o p ![t 0 p, t 1 p])
    (D : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] TangentSpace I p)
    (hD : Orientation.map (Fin 2) D.toLinearEquiv
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation = o.orientationAt p)
    (K : E →L[ℝ] E) {Dh : ℂ →L[ℝ] E}
    (hDh : ∀ w, Dh w = D (Complex.orthonormalBasisOneI.repr w)) :
    SignType.sign ((frameCoeff t p p).comp (K.comp Dh)).det =
      SignType.sign (LinearMap.det (K : E →ₗ[ℝ] E)) := by
  classical
  let := o.fact_finrank_tangentSpace p
  let B : ℂ ≃ₗ[ℝ] E := Complex.orthonormalBasisOneI.repr.toLinearEquiv.trans D.toLinearEquiv
  let N := (frameCoeff t p p : E →ₗ[ℝ] ℂ) ∘ₗ (B : ℂ →ₗ[ℝ] E)
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map D.toLinearEquiv
  have hb : b.orientation = o.orientationAt p := by
    simpa [b, Module.Basis.orientation_map] using hD
  have hvol : 0 < (o.orientationAt p).areaForm (D (Complex.orthonormalBasisOneI.repr 1))
      (D (Complex.orthonormalBasisOneI.repr Complex.I)) := by
    have he : ![D (Complex.orthonormalBasisOneI.repr 1),
        D (Complex.orthonormalBasisOneI.repr Complex.I)] = b := by
      ext i : 1
      fin_cases i
      · simpa [b, EuclideanSpace.basisFun_apply] using
          congrArg D (Complex.orthonormalBasisOneI.repr_self 0)
      · simpa [b, EuclideanSpace.basisFun_apply] using
          congrArg D (Complex.orthonormalBasisOneI.repr_self 1)
    rw [Orientation.areaForm_to_volumeForm, he]
    exact Orientation.volumeForm_apply_pos_iff.2 hb
  have hNpos : 0 < LinearMap.det (N : ℂ →ₗ[ℝ] ℂ) := by
    have h := (o.orientationAt p).areaForm_mul_areaForm (t 0 p) (t 1 p)
      (D (Complex.orthonormalBasisOneI.repr 1))
      (D (Complex.orthonormalBasisOneI.repr Complex.I))
    have htpos : 0 < (o.orientationAt p).areaForm (t 0 p) (t 1 p) := by
      simpa [Orientation.areaForm_to_volumeForm, riemannianVolumeForm_apply] using hor
    have hdet : LinearMap.det (N : ℂ →ₗ[ℝ] ℂ) =
        (o.orientationAt p).areaForm (t 0 p) (t 1 p) *
          (o.orientationAt p).areaForm (D (Complex.orthonormalBasisOneI.repr 1))
            (D (Complex.orthonormalBasisOneI.repr Complex.I)) := by
      rw [h, ← LinearMap.det_toMatrix Complex.basisOneI]
      simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply]
      simp [Complex.coe_basisOneI_repr, Complex.coe_basisOneI, N, B,
        frameCoeff_self_apply]
      -- B uses the tangent-space instances; evaluation agrees definitionally with D ∘ repr.
      rfl
    rw [hdet]
    exact mul_pos htpos hvol
  have hL : (((frameCoeff t p p).comp (K.comp Dh)) : ℂ →ₗ[ℝ] ℂ) =
      N ∘ₗ ((B.symm : E →ₗ[ℝ] ℂ) ∘ₗ (K : E →ₗ[ℝ] E) ∘ₗ (B : ℂ →ₗ[ℝ] E)) := by
    ext w
    -- Expose evaluation of N = A ∘ B through the linear-map coercions to cancel B ∘ B⁻¹.
    change (frameCoeff t p p) (K (Dh w)) =
      (frameCoeff t p p) (B (B.symm (K (B w))))
    rw [B.apply_symm_apply, hDh]
    rfl
  have hconj := LinearMap.det_conj (K : E →ₗ[ℝ] E) B.symm
  simp only [LinearEquiv.symm_symm] at hconj
  rw [ContinuousLinearMap.det, hL, LinearMap.det_comp,
    hconj, sign_mul, sign_pos hNpos, one_mul]

/-- **The degree of a vector field around a nondegenerate zero is its index.** Let `o` orient a
surface `M` with a continuous Riemannian metric, and let `X` be a vector field with a
nondegenerate zero `p`, `zeroDet I X p ≠ 0`. Let `(t₀, t₁)` be a frame continuous at `p`, and
positively oriented at `p`, and let `g : ℝ² → M` preserve orientation at `0` with
`g 0 = p`. Then for every small `r > 0`, every loop `d` of directions of `X` in the frame `t` along
the circle of radius `r`,

`d ζ = ⟪t₀, X / ‖X‖⟫ + ⟪t₁, X / ‖X‖⟫ i` at `g (r ζ)`,

where `ℂ` is identified with `ℝ²` by `Complex.orthonormalBasisOneI`, has degree
`zeroSign I X p`. This conclusion is conditional on the existence of `d`. Such loops exist
for small `r` when `g` is continuous on a neighborhood of `0`, `X` and `t` are continuous near
`p`, and `t` is orthonormal there, since a nondegenerate zero is isolated
(`TauCeti.eventually_ne_zero_of_zeroDet_ne_zero`). -/
theorem eventually_degree_toBasedLoop_eq_zeroSign [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (o : Manifold.Orientation I M (Fin 2)) {X : (x : M) → TangentSpace I x} (hXp : X p = 0)
    (hdet : zeroDet I X p ≠ 0) (ht : ∀ i, ContinuousAt (fun x ↦ (t i x : TangentBundle I M)) p)
    (hor : 0 < riemannianVolumeForm o p ![t 0 p, t 1 p])
    {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg₀ : g 0 = p) (hg : Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace 2) o g 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ d : C(Circle, Circle), (∀ ζ : Circle,
      (d ζ : ℂ) = inner ℝ (t 0 (g (Complex.orthonormalBasisOneI.repr (r * ζ))))
          (‖X (g (Complex.orthonormalBasisOneI.repr (r * ζ)))‖⁻¹ •
            X (g (Complex.orthonormalBasisOneI.repr (r * ζ)))) +
        inner ℝ (t 1 (g (Complex.orthonormalBasisOneI.repr (r * ζ))))
          (‖X (g (Complex.orthonormalBasisOneI.repr (r * ζ)))‖⁻¹ •
            X (g (Complex.orthonormalBasisOneI.repr (r * ζ)))) * Complex.I) →
      Circle.degree d.toBasedLoop = zeroSign I X p := by
  subst hg₀
  set e := Complex.orthonormalBasisOneI.repr
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (by simpa using o.card_eq.symm)
  have hX := mdifferentiableAt_of_zeroDet_ne_zero hdet
  -- `g ∘ e` has derivative `D ∘ e` at `0`, where `D` preserves orientation.
  obtain ⟨D, hDc, hDo⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).1 hg
  rw [Manifold.Orientation.orientationAt_euclideanSpace] at hDo
  have hge : HasMFDerivAt 𝓘(ℝ, ℂ) I (fun w ↦ g (e w)) 0
      ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g 0).comp
        (e.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) := by
    have h : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g (e 0) := by
      rw [map_zero]
      exact mdifferentiableAt_of_isInvertible_mfderiv hg.isInvertible_mfderiv
    have h' := h.hasMFDerivAt.comp 0 e.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
    rwa [map_zero] at h'
  -- The frame coefficients `c` of `X` along `g ∘ e` vanish at `0`, with derivative `L` there.
  set Dh : ℂ →L[ℝ] E := (mfderiv I 𝓘(ℝ, E) (extChartAt I (g 0)) (g 0)).comp
    (mfderiv 𝓘(ℝ, ℂ) I (fun w ↦ g (e w)) 0)
  set L : ℂ →L[ℝ] ℂ := (frameCoeff t (g 0) (g 0)).comp
    ((fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I (g 0)).symm X)
      (extChartAt I (g 0) (g 0))).comp Dh)
  have hc : HasFDerivAt (fun w ↦ (inner ℝ (t 0 (g (e w))) (X (g (e w))) : ℂ) +
      inner ℝ (t 1 (g (e w))) (X (g (e w))) * Complex.I) L 0 :=
    hasFDerivAt_frameCoeff_comp hX hXp ht hge.mdifferentiableAt (by rw [map_zero])
  have hc₀ : (inner ℝ (t 0 (g (e 0))) (X (g (e 0))) : ℂ) +
      inner ℝ (t 1 (g (e 0))) (X (g (e 0))) * Complex.I = 0 := by
    rw [map_zero, hXp]
    simp
  -- `det L` has the sign of `zeroDet I X (g 0)`.
  have hDh (w : ℂ) : Dh w = D (e w) := by
    simp only [Dh, mfderiv_extChartAt_self, hge.mfderiv, ← hDc]
    -- `id ∘ D ∘ e` applied to `w`; the composition lemmas do not fire through the tangent-space
    -- instances of `TangentSpace I (g 0)`, which is the model space `E` by definition.
    rfl
  have hsign : SignType.sign L.det = SignType.sign (zeroDet I X (g 0)) := by
    rw [sign_det_frameCoeff_comp o hor D hDo _ hDh,
      zeroDet_eq_det_vectorFieldChartDerivative, vectorFieldChartDerivative_def]
  have hL₀ : L.det ≠ 0 := by
    rwa [← sign_ne_zero, hsign, sign_ne_zero]
  -- By the planar theorem, small direction loops of `c` have degree `sign (det L)`. The loop `d`
  -- is `c / ‖X‖` along the circle, and it has norm one, so `‖c‖ = ‖X‖` there and `d = c / ‖c‖`.
  filter_upwards [hc.eventually_degree_toBasedLoop_eq_sign_det hc₀ hL₀] with r hr d hd
  rw [zeroSign_eq_sign hdet, ← hsign]
  refine hr d fun ζ ↦ ?_
  rw [zero_add]
  exact eq_frameCoeff_div_norm (Circle.norm_coe (d ζ)) (hd ζ)

end TauCeti
