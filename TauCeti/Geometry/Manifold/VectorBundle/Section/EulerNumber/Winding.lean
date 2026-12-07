/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Orientation
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Orientation.Euclidean
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.VectorBundle.Section.EulerNumber
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Circle.Loop
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Complex.NondegenerateZeroDegree
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization.Inner
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The winding number of a section of a plane bundle around a transverse zero

Let `V → M` be a real plane bundle with a continuous Riemannian metric and an orientation `o`, over
a surface `M` oriented by `oM`, and let `σ` be a section of `V` with a transverse zero `p`. Read
`σ` in a frame `(t₀, t₁)` of `V` which is continuous at `p` and a positively oriented orthonormal
basis of the fibre at `p`, along a circle of small radius `r` about `p` in an orientation-preserving
parametrization `g` of `M` with `g 0 = p`. The loop of directions of `σ` in that frame,

`ζ ↦ ⟪t₀, σ / ‖σ‖⟫ + ⟪t₁, σ / ‖σ‖⟫ i` at `g (r ζ)`,

has degree the local index of `σ` at `p`
(`TauCeti.VectorBundleOrientation.eventually_degree_toBasedLoop_eq_sectionIndex`): the winding
number of a section around a transverse zero, measured in a positive frame, is the index with which
the zero enters the Euler number
(`TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sign`).

Chern's computation of the curvature integral of a Hermitian line over a closed surface expresses
that integral through these winding numbers, read in the unit frames `(e, J e)`
(`CovariantDerivative.IsHermitianLine.`
`integralTopForm_lineCurvatureForm_eq_neg_two_pi_mul_sum_degree`);
at transverse zeros this identifies them with the local indices whose sum is the Euler number
`⟨e(V), [M]⟩`.

The proof follows the case of vector fields
(`TauCeti.eventually_degree_toBasedLoop_eq_zeroSign`). The frame coordinates
`c = ⟪t₀, σ⟫ + ⟪t₁, σ⟫ i` of `σ`, composed with `g`, form a map of the plane vanishing at `0`. By
the product rule at a zero (`MDifferentiableAt.hasFDerivAt_inner_add_inner_mul_I_comp_of_eq_zero`)
its derivative there is `A ∘ D ∘ dg`, where `D : T_p M ≃ V_p` is the linearization of `σ` at `p` and
`A` is the complex coordinate of `V_p` in the frame. Since `dg` and `A` preserve orientations, the
determinant of `A ∘ D ∘ dg` is positive exactly when `D` carries the orientation of `T_p M` to
`o p`, that is (`TauCeti.VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_one`)
exactly when the local index of `σ` at `p` is `1`. The planar theorem
`HasFDerivAt.eventually_degree_toBasedLoop_eq_sign_det` then computes the degree of the direction
loops of `c ∘ g`.

## Main results

* `TauCeti.VectorBundleOrientation.eventually_degree_toBasedLoop_eq_sectionIndex`: around a
  transverse zero, the loops of directions of a section in a positively oriented frame have degree
  the local index of the section.

## References

* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §6 (the index of a nondegenerate zero is the sign of the determinant).
* S.-S. Chern, *A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds*, Ann. of Math. 45 (1944), 747–752.
-/

public section

noncomputable section

open Bundle Filter Module Set Topology
open scoped Manifold RealInnerProductSpace

namespace TauCeti.VectorBundleOrientation

variable {X M : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [TopologicalSpace M] [ChartedSpace X M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type}
  [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContinuousRiemannianBundle F V] {σ : Π x, V x} {t : Fin 2 → Π x, V x} {p : M}

omit [IsContinuousRiemannianBundle F V] in
/-- **The sign of the derivative of the frame coordinates.** At a zero `p = g 0` of `σ` with
invertible linearization `D`, let `g : ℝ² → M` preserve orientation at `0` and let `b` be an
orthonormal basis of `V p` inducing `o p`. A real-linear map `L` of `ℂ` which is `D ∘ dg`, read
through `Complex.orthonormalBasisOneI` on the source and the complex coordinate of `b` on the
target, has nonzero determinant, of the sign of the local index of `σ` at `p`. -/
private theorem sign_det_eq_sectionIndex [FiniteDimensional ℝ X] [T2Space M]
    [IsManifold 𝓘(ℝ, X) 1 M] (hX : finrank ℝ X = 2)
    (o : VectorBundleOrientation F V (Fin 2)) (hF : finrank ℝ F = 2)
    (oM : Manifold.Orientation 𝓘(ℝ, X) M (Fin 2))
    (hσ : Continuous fun x ↦ TotalSpace.mk' F x (σ x)) (hσp : σ p = 0)
    (hσd : MDifferentiableAt 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (σ x)) p)
    (D : TangentSpace 𝓘(ℝ, X) p ≃L[ℝ] V p)
    (hD : (D : TangentSpace 𝓘(ℝ, X) p →L[ℝ] V p) = sectionLinearization (F := F) 𝓘(ℝ, X) id σ p)
    (b : OrthonormalBasis (Fin 2) ℝ (V p)) (hbo : b.toBasis.orientation = o p)
    {g : EuclideanSpace ℝ (Fin 2) → M} (hg₀ : g 0 = p)
    (hg : Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace 2) oM g 0)
    {L : ℂ →L[ℝ] ℂ} (hL : ∀ w, L w = (Complex.isometryOfOrthonormal b).symm
      (D (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, X) g 0
        (Complex.orthonormalBasisOneI.repr w)))) :
    L.det ≠ 0 ∧ (SignType.sign L.det : ℤ) =
      o.sectionIndex (n := 1) hF (oM.toHomologicalOrientation hX) hσ p := by
  subst hg₀
  have := FiniteDimensional.of_finrank_eq_succ (n := 1) hF
  have := VectorBundle.finiteDimensional ℝ F V (g 0)
  set e := Complex.orthonormalBasisOneI.repr
  obtain ⟨Dg, hDgc, hDgo⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).1 hg
  rw [Manifold.Orientation.orientationAt_euclideanSpace] at hDgo
  -- `L` is the composite of the linear equivalences `e`, `Dg`, `D` and the complex coordinate of
  -- `b`; the tangent spaces are the model spaces by definition, so read `Dg` and `D` between them.
  let Dg' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] X := Dg.toLinearEquiv
  let D' : X ≃ₗ[ℝ] V (g 0) := D.toLinearEquiv
  let Lₑ : ℂ ≃ₗ[ℝ] ℂ := e.toLinearEquiv.trans (Dg'.trans
    (D'.trans (Complex.isometryOfOrthonormal b).symm.toLinearEquiv))
  have hLₑ : (L : ℂ →ₗ[ℝ] ℂ) = Lₑ := LinearMap.ext fun w ↦ by
    rw [ContinuousLinearMap.coe_coe, hL, ← hDgc]
    rfl
  -- `Lₑ` carries the standard orientation of `ℂ` to the image under the complex coordinate of `b`
  -- of the image under `D` of the orientation of `T_p M`.
  have he : Complex.orientation.map (Fin 2) e.toLinearEquiv =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := by
    rw [Complex.orientation, ← Complex.toBasis_orthonormalBasisOneI,
      ← Module.Basis.orientation_map]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, EuclideanSpace.basisFun_apply]
  have hmap : Complex.orientation.map (Fin 2) Lₑ =
      (((oM.orientationAt (g 0)).map (Fin 2) D.toLinearEquiv)).map (Fin 2)
        (Complex.isometryOfOrthonormal b).symm.toLinearEquiv := by
    simp only [Lₑ]
    rw [Orientation.map_trans, Orientation.map_trans, Orientation.map_trans, he]
    exact congrArg _ (congrArg _ hDgo)
  rcases Orientation.eq_or_eq_neg ((oM.orientationAt (g 0)).map (Fin 2) D.toLinearEquiv)
    (o (g 0)) (by rw [Nat.card_fin, VectorBundle.finrank_eq ℝ F V (g 0), hF]) with ho | ho
  · -- `D` preserves the orientations: the local index is `1` and `det L > 0`.
    have hpos : 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) := by
      rw [hLₑ, ← Orientation.map_eq_iff_det_pos Complex.orientation Lₑ (by simp), hmap, ho, ← hbo,
        Complex.map_isometryOfOrthonormal_symm_orientation]
    rw [ContinuousLinearMap.det, sign_pos hpos, SignType.coe_one,
      sectionIndex_toHomologicalOrientation_eq_one hX o hF oM hσ hσp hσd D hD ho]
    exact ⟨hpos.ne', rfl⟩
  · -- `D` reverses the orientations: the local index is `-1` and `det L < 0`.
    have hneg : LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) < 0 := by
      rw [hLₑ, ← Orientation.map_eq_neg_iff_det_neg Complex.orientation Lₑ (by simp), hmap, ho,
        Orientation.map_neg, ← hbo, Complex.map_isometryOfOrthonormal_symm_orientation]
    rw [ContinuousLinearMap.det, sign_neg hneg, SignType.coe_neg_one,
      sectionIndex_toHomologicalOrientation_eq_neg_one hX o hF oM hσ hσp hσd D hD ho]
    exact ⟨hneg.ne, rfl⟩

/-- **The winding number of a section around a transverse zero is its local index.** Let `V` be
an oriented real plane bundle with a continuous Riemannian metric over a surface oriented by
`oM`, and let `σ` be a continuous section of `V` vanishing at `p`, differentiable there with
surjective linearization. Let `(t₀, t₁)` be a frame continuous at `p` which at `p` is an
orthonormal basis `b` of `V p` inducing the orientation `o p`, and let `g : ℝ² → M` preserve
orientation at `0` with `g 0 = p`. Then for every small `r > 0`, every loop `d` of directions of
`σ` in the frame `t` along the circle of radius `r`,

`d ζ = ⟪t₀, σ / ‖σ‖⟫ + ⟪t₁, σ / ‖σ‖⟫ i` at `g (r ζ)`,

where `ℂ` is identified with `ℝ²` by `Complex.orthonormalBasisOneI`, has degree the local index of
`σ` at `p`. -/
theorem eventually_degree_toBasedLoop_eq_sectionIndex [FiniteDimensional ℝ X] [T2Space M]
    [IsManifold 𝓘(ℝ, X) 1 M] (hX : finrank ℝ X = 2)
    (o : VectorBundleOrientation F V (Fin 2)) (hF : finrank ℝ F = 2)
    (oM : Manifold.Orientation 𝓘(ℝ, X) M (Fin 2))
    (hσ : Continuous fun x ↦ TotalSpace.mk' F x (σ x)) (hσp : σ p = 0)
    (hσd : MDifferentiableAt 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (σ x)) p)
    (hreg : Function.Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id σ p))
    (ht : ∀ i, ContinuousAt (fun x ↦ TotalSpace.mk' F x (t i x)) p)
    (b : OrthonormalBasis (Fin 2) ℝ (V p)) (hbt : ∀ i, b i = t i p)
    (hbo : b.toBasis.orientation = o p)
    {g : EuclideanSpace ℝ (Fin 2) → M} (hg₀ : g 0 = p)
    (hg : Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace 2) oM g 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ d : C(Circle, Circle), (∀ ζ : Circle,
      (d ζ : ℂ) = ⟪t 0 (g (Complex.orthonormalBasisOneI.repr (r * ζ))),
          ‖σ (g (Complex.orthonormalBasisOneI.repr (r * ζ)))‖⁻¹ •
            σ (g (Complex.orthonormalBasisOneI.repr (r * ζ)))⟫ +
        ⟪t 1 (g (Complex.orthonormalBasisOneI.repr (r * ζ))),
          ‖σ (g (Complex.orthonormalBasisOneI.repr (r * ζ)))‖⁻¹ •
            σ (g (Complex.orthonormalBasisOneI.repr (r * ζ)))⟫ * Complex.I) →
      Circle.degree d.toBasedLoop =
        o.sectionIndex (n := 1) hF (oM.toHomologicalOrientation hX) hσ p := by
  subst hg₀
  set e := Complex.orthonormalBasisOneI.repr
  have := FiniteDimensional.of_finrank_eq_succ (n := 1) hF
  -- The linearization of `σ` at its zero is an isomorphism `D : T_p M ≃ V_p`.
  obtain ⟨D, hD⟩ : ∃ D : TangentSpace 𝓘(ℝ, X) (g 0) ≃L[ℝ] V (g 0),
      (D : TangentSpace 𝓘(ℝ, X) (g 0) →L[ℝ] V (g 0)) =
        sectionLinearization (F := F) 𝓘(ℝ, X) id σ (g 0) :=
    exists_continuousLinearEquiv_eq_sectionLinearization_of_surjective (hX.trans hF.symm) hreg
  -- `g ∘ e` has derivative `dg ∘ e` at `0`.
  have hge : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, X) (fun w ↦ g (e w)) 0
      ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, X) g 0).comp
        (e.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) := by
    have h : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, X) g (e 0) := by
      rw [map_zero]
      exact mdifferentiableAt_of_isInvertible_mfderiv hg.isInvertible_mfderiv
    have h' := h.hasMFDerivAt.comp 0 e.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
    rwa [map_zero] at h'
  -- The frame coordinates of `σ` along `g ∘ e` vanish at `0`, with derivative `L` there.
  set A := (innerSL ℝ (t 0 (g 0))).smulRight (1 : ℂ) + (innerSL ℝ (t 1 (g 0))).smulRight Complex.I
  set L : ℂ →L[ℝ] ℂ := A.comp ((sectionLinearization (F := F) 𝓘(ℝ, X) id σ (g 0)).comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, X) (fun w ↦ g (e w)) 0))
  have hc : HasFDerivAt (fun w ↦ (⟪t 0 (g (e w)), σ (g (e w))⟫ : ℂ) +
      ⟪t 1 (g (e w)), σ (g (e w))⟫ * Complex.I) L 0 :=
    hσd.hasFDerivAt_inner_add_inner_mul_I_comp_of_eq_zero hσp ht hge.mdifferentiableAt
      (by rw [map_zero])
  have hc₀ : (⟪t 0 (g (e 0)), σ (g (e 0))⟫ : ℂ) + ⟪t 1 (g (e 0)), σ (g (e 0))⟫ * Complex.I = 0 := by
    rw [map_zero, hσp]
    simp
  -- At `p`, the frame coordinate `A` is the complex coordinate of the orthonormal basis `b`, so
  -- `det L` has the sign of the local index.
  have hA (v : V (g 0)) : A v = (Complex.isometryOfOrthonormal b).symm v := by
    simp [A, Complex.isometryOfOrthonormal_symm_apply, ← hbt, Complex.real_smul,
      OrthonormalBasis.repr_apply_apply]
  obtain ⟨hL₀, hsign⟩ := sign_det_eq_sectionIndex hX o hF oM hσ hσp hσd D hD b hbo rfl hg
    (L := L) fun w ↦ by
    -- `L w` is `A (D (dg (e w)))`; the composition lemmas do not fire through the tangent-space
    -- instances, so the composite is unfolded by `change`.
    change A (sectionLinearization (F := F) 𝓘(ℝ, X) id σ (g 0)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, X) (fun w ↦ g (e w)) 0 w)) = _
    rw [hge.mfderiv, ← hD, hA]
    rfl
  -- By the planar theorem, small direction loops of the frame coordinates have degree
  -- `sign (det L)`; the loop `d` is such a direction loop.
  filter_upwards [hc.eventually_degree_toBasedLoop_eq_sign_det hc₀ hL₀] with r hr d hd
  rw [hr d fun ζ ↦ by
      rw [zero_add]
      exact eq_inner_add_inner_mul_I_div_norm_of_norm_eq_one (Circle.norm_coe (d ζ)) (hd ζ),
    hsign]

end TauCeti.VectorBundleOrientation
