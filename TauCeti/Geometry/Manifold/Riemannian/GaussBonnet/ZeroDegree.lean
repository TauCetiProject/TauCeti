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
import TauCeti.Analysis.Complex.NondegenerateZeroDegree
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Manifold.VectorField.Chart.Riemannian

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

The frame coefficients `c = ⟪t₀, X⟫ + ⟪t₁, X⟫ i` of `X`, composed with `g`, form a map of
the plane vanishing at `0`. The metric-pairing product rule at a zero
(`MDifferentiableAt.inner_bundle_of_eq_zero` and
`MDifferentiableAt.mvfderiv_inner_bundle_apply_of_eq_zero`) gives the derivative of `c ∘ g` as
`A ∘ DX ∘ dg`, where `DX = TauCeti.vectorFieldChartDerivative I X p` and
`A v = ⟪t₀ p, v⟫ + ⟪t₁ p, v⟫ i`. Only continuity of the frame and metric enters this rule.
The determinant is `det DX` times the determinant of `dg` read in the frame at `p`. The second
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

variable {t : Fin 2 → (x : M) → TangentSpace I x} {p : M}

/-- Combine the two metric-pairing derivatives at a zero into the complex coefficient map
used by the planar degree theorem. -/
private theorem hasFDerivAt_frame_pairing_comp [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {X : (x : M) → TangentSpace I x}
    (hX : MDifferentiableAt I I.tangent (fun x ↦ (X x : TangentBundle I M)) p) (hXp : X p = 0)
    (ht : ∀ i, ContinuousAt (fun x ↦ (t i x : TangentBundle I M)) p)
    {γ : ℂ → M} (hγ : MDifferentiableAt 𝓘(ℝ, ℂ) I γ 0) (hγ₀ : γ 0 = p) :
    let L : ℂ →L[ℝ] ℂ :=
      ((innerSL ℝ (t 0 p)).smulRight (1 : ℂ) +
        (innerSL ℝ (t 1 p)).smulRight Complex.I).comp
          ((vectorFieldChartDerivative I X p).toContinuousLinearMap.comp
            (mfderiv 𝓘(ℝ, ℂ) I γ 0))
    HasFDerivAt
      (fun w ↦ (inner ℝ (t 0 (γ w)) (X (γ w)) : ℂ) + inner ℝ (t 1 (γ w)) (X (γ w)) * Complex.I)
      L 0 := by
  subst hγ₀
  have h (i : Fin 2) := hX.inner_bundle_of_eq_zero hXp (ht i)
  have hd (i : Fin 2) : HasFDerivAt ((fun y ↦ inner ℝ (X y) (t i y)) ∘ γ)
      ((mvfderiv I (fun y ↦ inner ℝ (X y) (t i y)) (γ 0)).comp
        (mfderiv 𝓘(ℝ, ℂ) I γ 0) : ℂ →L[ℝ] ℝ) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1 ((h i).hasMFDerivAt.comp 0 hγ.hasMFDerivAt)
  have hc := (Complex.ofRealCLM.hasFDerivAt.comp 0 (hd 0)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp 0 (hd 1)).mul_const Complex.I)
  dsimp only
  -- The tangent-space module instances reduce to those of the model spaces.
  convert! hc using 1
  · ext w
    simp only [Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply, real_inner_comm]
  · ext w
    -- Expose evaluation through the tangent-space module instances.
    change (inner ℝ (t 0 (γ 0)) _ : ℝ) • (1 : ℂ) +
      inner ℝ (t 1 (γ 0)) _ • Complex.I =
      (mvfderiv I (fun y ↦ inner ℝ (X y) (t 0 y)) (γ 0) _ : ℂ) +
        Complex.I * mvfderiv I (fun y ↦ inner ℝ (X y) (t 1 y)) (γ 0) _
    simp only [Complex.real_smul, mul_one]
    rw [hX.mvfderiv_inner_bundle_apply_of_eq_zero hXp (ht 0),
      hX.mvfderiv_inner_bundle_apply_of_eq_zero hXp (ht 1), mul_comm Complex.I]
    rfl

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

/-- Positivity of the frame-coefficient determinant used in the zero-index comparison. -/
private theorem det_framePairing_comp_pos (o : Manifold.Orientation I M (Fin 2))
    (hor : 0 < riemannianVolumeForm o p ![t 0 p, t 1 p])
    (D : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] TangentSpace I p)
    (hD : Orientation.map (Fin 2) D.toLinearEquiv
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation = o.orientationAt p) :
    let B : ℂ ≃ₗ[ℝ] E := Complex.orthonormalBasisOneI.repr.toLinearEquiv.trans D.toLinearEquiv
    let A := (innerSL ℝ (t 0 p)).smulRight (1 : ℂ) +
      (innerSL ℝ (t 1 p)).smulRight Complex.I
    0 < LinearMap.det (A.toLinearMap ∘ₗ (B : ℂ →ₗ[ℝ] E)) := by
  classical
  let := o.fact_finrank_tangentSpace p
  let B : ℂ ≃ₗ[ℝ] E := Complex.orthonormalBasisOneI.repr.toLinearEquiv.trans D.toLinearEquiv
  let A := (innerSL ℝ (t 0 p)).smulRight (1 : ℂ) +
    (innerSL ℝ (t 1 p)).smulRight Complex.I
  let N := A.toLinearMap ∘ₗ (B : ℂ →ₗ[ℝ] E)
  -- Name the map in the conclusion before rewriting through its tangent-space instances.
  change 0 < LinearMap.det N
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
    simp only [Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
    -- Evaluate the coefficient map through the model/tangent-space module instances.
    change (A (B 1)).re * (A (B Complex.I)).im -
      (A (B Complex.I)).re * (A (B 1)).im = _
    have hA (v : E) : A v = (inner ℝ (t 0 p) v : ℂ) +
        inner ℝ (t 1 p) v * Complex.I := by
      -- The coefficient map uses the tangent-space module instance.
      change (inner ℝ (t 0 p) v : ℝ) • (1 : ℂ) +
        inner ℝ (t 1 p) v • Complex.I = _
      simp [Complex.real_smul]
    simp [hA, B]
    rfl
  rw [hdet]
  exact mul_pos htpos hvol

/-- **The sign of the derivative of the frame coefficients.** Let the frame `t` be
positively oriented at `p`, and let `D : ℝ² ≃ T_p M` preserve orientation. If `Dh = D ∘ e` for the
identification `e` of `ℂ` with `ℝ²` by `Complex.orthonormalBasisOneI`, then for every
endomorphism `K` of the model space, the map
`w ↦ ⟪t₀ p, K (Dh w)⟫ + ⟪t₁ p, K (Dh w)⟫ i` has determinant of the sign of `det K`. -/
private theorem sign_det_frameCoeff_comp (o : Manifold.Orientation I M (Fin 2))
    (hor : 0 < riemannianVolumeForm o p ![t 0 p, t 1 p])
    (D : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] TangentSpace I p)
    (hD : Orientation.map (Fin 2) D.toLinearEquiv
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation = o.orientationAt p)
    (K : E →L[ℝ] E) {Dh : ℂ →L[ℝ] E}
    (hDh : ∀ w, Dh w = D (Complex.orthonormalBasisOneI.repr w)) :
    SignType.sign (((innerSL ℝ (t 0 p)).smulRight (1 : ℂ) +
      (innerSL ℝ (t 1 p)).smulRight Complex.I).comp (K.comp Dh)).det =
      SignType.sign (LinearMap.det (K : E →ₗ[ℝ] E)) := by
  classical
  let B : ℂ ≃ₗ[ℝ] E := Complex.orthonormalBasisOneI.repr.toLinearEquiv.trans D.toLinearEquiv
  let A := (innerSL ℝ (t 0 p)).smulRight (1 : ℂ) +
    (innerSL ℝ (t 1 p)).smulRight Complex.I
  let N := A.toLinearMap ∘ₗ (B : ℂ →ₗ[ℝ] E)
  have hNpos : 0 < LinearMap.det N := det_framePairing_comp_pos o hor D hD
  have hL : ((A.comp (K.comp Dh)) : ℂ →ₗ[ℝ] ℂ) =
      N ∘ₗ ((B.symm : E →ₗ[ℝ] ℂ) ∘ₗ (K : E →ₗ[ℝ] E) ∘ₗ (B : ℂ →ₗ[ℝ] E)) := by
    ext w
    -- Expose evaluation of N = A ∘ B through the linear-map coercions to cancel B ∘ B⁻¹.
    change A (K (Dh w)) = A (B (B.symm (K (B w))))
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
  set Dh := mfderiv 𝓘(ℝ, ℂ) I (fun w ↦ g (e w)) 0
  set L : ℂ →L[ℝ] ℂ := ((innerSL ℝ (t 0 (g 0))).smulRight (1 : ℂ) +
    (innerSL ℝ (t 1 (g 0))).smulRight Complex.I).comp
    ((vectorFieldChartDerivative I X (g 0)).toContinuousLinearMap.comp Dh)
  have hc : HasFDerivAt (fun w ↦ (inner ℝ (t 0 (g (e w))) (X (g (e w))) : ℂ) +
      inner ℝ (t 1 (g (e w))) (X (g (e w))) * Complex.I) L 0 :=
    hasFDerivAt_frame_pairing_comp hX hXp ht hge.mdifferentiableAt (by rw [map_zero])
  have hc₀ : (inner ℝ (t 0 (g (e 0))) (X (g (e 0))) : ℂ) +
      inner ℝ (t 1 (g (e 0))) (X (g (e 0))) * Complex.I = 0 := by
    rw [map_zero, hXp]
    simp
  -- `det L` has the sign of `zeroDet I X (g 0)`.
  have hDh (w : ℂ) : Dh w = D (e w) := by
    simp only [Dh, hge.mfderiv, ← hDc]
    -- `D ∘ e` applied to `w`; the composition lemmas do not fire through the tangent-space
    -- instances of `TangentSpace I (g 0)`, which is the model space `E` by definition.
    rfl
  have hsign : SignType.sign L.det = SignType.sign (zeroDet I X (g 0)) := by
    rw [sign_det_frameCoeff_comp o hor D hDo _ hDh,
      zeroDet_eq_det_vectorFieldChartDerivative]
    rfl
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
