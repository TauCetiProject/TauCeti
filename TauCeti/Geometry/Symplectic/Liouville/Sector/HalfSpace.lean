/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Radial.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Sector.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Sector.Inclusion
import TauCeti.Geometry.Symplectic.Liouville.Ball
import TauCeti.Geometry.Symplectic.Liouville.Sector.Completion

/-!
# Half-spaces of a symplectic vector space are Liouville sectors

Let `ω` be a linear symplectic form on `V = ℝⁿ⁺¹`, with its radial primitive
`λₓ(v) = ω(x, v) / 2` and Liouville field `x / 2`. The half-space `{x | 0 ≤ x⁰}` with the
restricted forms is a Liouville sector
(`TauCeti.SymplecticForm.isLiouvilleSector_halfSpace`). The Liouville field is tangent to the
boundary `{x⁰ = 0}`, and the linear function `F(x) = ω(e₀, x)`, where `e₀` is the inward unit
vector, is a `½`-defining function
(`TauCeti.SymplecticForm.isSectorDefiningFunction_halfSpace`): it is `½`-linear since it is
linear, and its Hamiltonian vector field, `ω(X_F, ·) = dF`, is the constant vector field `e₀`,
which points inwards. The inclusion of the half-space into `V` is an inclusion of Liouville sectors
(`TauCeti.SymplecticForm.isLiouvilleSectorInclusion_halfSpace`).

For the plane with coordinates `(x, y)` and `ω = dx ∧ dy` this is the half-plane `{0 ≤ x}`, with the
defining function `F = y`
(`TauCeti.SymplecticForm.isSectorDefiningFunction_halfPlane`). The function `-y`, whose Hamiltonian
vector field is `-∂_x`, is not a defining function
(`TauCeti.SmoothTwoForm.IsSectorDefiningFunction.not_neg`).

## Main definitions

* `TauCeti.SymplecticForm.halfSpaceForm`, `TauCeti.SymplecticForm.halfSpacePrimitive`,
  `TauCeti.halfSpaceLiouvilleField`: the restrictions to the half-space of `ω`, of
  its radial primitive and of the radial field `x / 2`.

## Main results

* `TauCeti.SymplecticForm.isSectorDefiningFunction_halfSpace`: `ω(e₀, x)` is a `½`-defining
  function.
* `TauCeti.SymplecticForm.isLiouvilleSector_halfSpace`: the half-space is a Liouville sector.
* `TauCeti.SymplecticForm.isLiouvilleSectorInclusion_halfSpace`: the inclusion of the half-space
  into the vector space is an inclusion of Liouville sectors.
* `TauCeti.SymplecticForm.isSectorDefiningFunction_halfPlane`: `y` is a `½`-defining function of
  the half-plane `{0 ≤ x}`.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Definition 2.4 and the paragraph after it for defining
  functions and inclusions, Definition 2.26 for the value `½`, and Example 2.27 for the half-plane.
-/

public section

noncomputable section

open Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {n : ℕ}

/-! ### The radial field of the half-space -/

/-- The restriction to the half-space of the radial vector field `x / 2`, which is the Liouville
field of the restricted primitive (`TauCeti.SymplecticForm.interior_halfSpaceForm`). -/
def halfSpaceLiouvilleField (x : EuclideanHalfSpace (n + 1)) : TangentSpace (𝓡∂ (n + 1)) x :=
  ((2⁻¹ : ℝ) • x.val : EuclideanSpace ℝ (Fin (n + 1)))

/-- The radial field of the half-space is `x / 2`. -/
@[simp]
theorem halfSpaceLiouvilleField_apply (x : EuclideanHalfSpace (n + 1)) :
    halfSpaceLiouvilleField x = ((2⁻¹ : ℝ) • x.val : EuclideanSpace ℝ (Fin (n + 1))) :=
  (rfl)

/-- The radial field `x / 2` is tangent to the boundary of the half-space. -/
theorem halfSpaceLiouvilleField_mem_boundaryTangentSpace {x : EuclideanHalfSpace (n + 1)}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1))) :
    halfSpaceLiouvilleField x ∈ boundaryTangentSpace ⟨x, hx⟩ := by
  have h0 : x.val 0 = 0 := by
    simpa using (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (mem_chart_source _ x)).1 hx
  rw [mem_boundaryTangentSpace_iff_proj, halfSpaceLiouvilleField_apply]
  simp [h0]

/-! ### The restriction of a linear symplectic form -/

namespace SymplecticForm

variable (ω : SymplecticForm (EuclideanSpace ℝ (Fin (n + 1))))

/-- The restriction of a linear symplectic form to the half-space `{x | 0 ≤ x⁰}`. -/
def halfSpaceForm : SmoothTwoForm (𝓡∂ (n + 1)) (EuclideanHalfSpace (n + 1)) :=
  SmoothForm.mpullback _ (𝓡∂ (n + 1)).contMDiff ω.constSmooth

/-- The restriction of the radial primitive `λₓ(v) = ω(x, v) / 2` to the half-space
`{x | 0 ≤ x⁰}`. -/
def halfSpacePrimitive : SmoothForm (𝓡∂ (n + 1)) (EuclideanHalfSpace (n + 1)) ℝ 1 :=
  SmoothForm.mpullback _ (𝓡∂ (n + 1)).contMDiff ω.radialPrimitive

/-- The restricted form is the constant form `ω`: the differential of the inclusion of the
half-space is the identity. -/
theorem eval₂_halfSpaceForm (x : EuclideanHalfSpace (n + 1))
    (v w : TangentSpace (𝓡∂ (n + 1)) x) : ω.halfSpaceForm.eval₂ x v w = ω v w := by
  rw [halfSpaceForm, SmoothForm.eval₂_mpullback, eval₂_constSmooth_mfderiv_eq,
    mvfderiv_modelWithCorners_apply, mvfderiv_modelWithCorners_apply]

/-- The restricted form is the constant form `ω`, in the normal form of
`TauCeti.SmoothBundleForm.eval₂_apply`. -/
@[simp]
theorem halfSpaceForm_apply (x : EuclideanHalfSpace (n + 1))
    (v w : TangentSpace (𝓡∂ (n + 1)) x) : ω.halfSpaceForm.val x ![v, w] = ω v w := by
  rw [← SmoothBundleForm.eval₂_apply, eval₂_halfSpaceForm]

/-- The restricted primitive is `λₓ(v) = ω(x, v) / 2`. -/
@[simp]
theorem halfSpacePrimitive_apply (x : EuclideanHalfSpace (n + 1))
    (v : TangentSpace (𝓡∂ (n + 1)) x) : ω.halfSpacePrimitive.val x ![v] = 2⁻¹ * ω x.val v := by
  rw [halfSpacePrimitive, SmoothForm.coe_mpullback, mpullback_apply_one,
    mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply, mvfderiv_modelWithCorners_apply,
    radialPrimitive_apply, modelWithCornersEuclideanHalfSpace_apply]
  exact congrArg (2⁻¹ * ω x.val ·) (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) x.val v)

/-- The Liouville field of the restricted primitive is the radial field `x / 2`. -/
theorem interior_halfSpaceForm :
    RoughForm.interior halfSpaceLiouvilleField ω.halfSpaceForm.val =
      ω.halfSpacePrimitive.val := by
  rw [halfSpaceForm, halfSpacePrimitive, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
    ← ω.constSmooth_interior_two_inv_smul]
  refine (mpullback_interior _ _ _ _ fun x ↦ ?_).symm
  rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply, mvfderiv_modelWithCorners_apply,
    modelWithCornersEuclideanHalfSpace_apply]
  exact (NormedSpace.fromTangentSpace_symm_apply _ _).trans (halfSpaceLiouvilleField_apply x)

/-- **A half-space of a symplectic vector space is a Liouville manifold-with-boundary.** -/
theorem isLiouvilleManifoldWithBoundary_halfSpace :
    IsLiouvilleManifoldWithBoundary ω.halfSpaceForm ω.halfSpacePrimitive := by
  have hd (x : EuclideanHalfSpace (n + 1)) (v : TangentSpace (𝓡∂ (n + 1)) x) :
      mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) (𝓡∂ (n + 1)) x v =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((𝓡∂ (n + 1)) x)).symm v := by
    rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply, mvfderiv_modelWithCorners_apply]
  refine (ω.isLiouvilleCompletion_closedBall one_pos).isLiouvilleManifoldWithBoundary_mpullback
    ω.constSmooth_interior_two_inv_smul _ (fun x ↦ ?_)
    (𝓡∂ (n + 1)).isClosedEmbedding.tendsto_cocompact (.of_forall fun x hx v hv ↦ ?_)
  · rw [funext (hd x)]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((𝓡∂ (n + 1)) x)).symm.bijective
  · rw [hd, modelWithCornersEuclideanHalfSpace_apply] at hv
    have hv' : v = halfSpaceLiouvilleField x :=
      ((NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) x.val v).symm.trans hv).trans
        (halfSpaceLiouvilleField_apply x).symm
    rw [hv']
    exact halfSpaceLiouvilleField_mem_boundaryTangentSpace hx

/-- **A defining function of a half-space.** On the boundary of the half-space `{x | 0 ≤ x⁰}`, the
linear function `x ↦ ω(e₀, x)`, where `e₀` is the inward unit vector, is a `½`-defining function
for `ω` and the Liouville field `x / 2`: its Hamiltonian vector field is `e₀`. -/
theorem isSectorDefiningFunction_halfSpace :
    ω.halfSpaceForm.IsSectorDefiningFunction halfSpaceLiouvilleField 2⁻¹ fun q ↦
      ω (EuclideanSpace.single 0 1) q.val.val := by
  let ℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    (ω.toBilinForm (EuclideanSpace.single 0 1)).toContinuousLinearMap
  have hℓ (v : EuclideanSpace ℝ (Fin (n + 1))) : ℓ v = ω (EuclideanSpace.single 0 1) v := by
    rw [LinearMap.coe_toContinuousLinearMap']
  have hω := ω.isLiouvilleManifoldWithBoundary_halfSpace.isNondegenerate
  refine (SmoothTwoForm.isSectorDefiningFunction_comp_subtypeVal_iff (F := ℓ ∘ 𝓡∂ (n + 1)) hω
    (.of_forall fun x hx ↦ halfSpaceLiouvilleField_mem_boundaryTangentSpace hx)
    fun x _ ↦ (ℓ.contMDiff.comp (𝓡∂ (n + 1)).contMDiff).contMDiffAt).2
    ⟨.of_forall fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · rw [ℓ.mvfderiv_comp_modelWithCorners_apply, halfSpaceLiouvilleField_apply, map_smul,
      smul_eq_mul, Function.comp_apply, modelWithCornersEuclideanHalfSpace_apply]
  let e₀ : TangentSpace (𝓡∂ (n + 1)) x :=
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))
  have hX : ω.halfSpaceForm.hamiltonianVectorField (ℓ ∘ 𝓡∂ (n + 1)) x = e₀ :=
    (SmoothTwoForm.hamiltonianVectorField_eq_iff_of_isInvertible_flat
      (hω.isInvertible_flat x)).2 fun w ↦
        ((ω.eval₂_halfSpaceForm x e₀ w).trans (hℓ w).symm).trans
          (ℓ.mvfderiv_comp_modelWithCorners_apply x w).symm
  rw [hX]
  exact isOutwardPointing_neg_single_zero hx

/-- **A half-space of a symplectic vector space is a Liouville sector.** -/
theorem isLiouvilleSector_halfSpace :
    IsLiouvilleSector ω.halfSpaceForm ω.halfSpacePrimitive where
  toIsLiouvilleManifoldWithBoundary := ω.isLiouvilleManifoldWithBoundary_halfSpace
  exists_isSectorDefiningFunction :=
    ⟨_, ω.interior_halfSpaceForm, 2⁻¹, by positivity, _, ω.isSectorDefiningFunction_halfSpace⟩

/-- **The inclusion of a half-space into the symplectic vector space is an inclusion of Liouville
sectors**, with primitive `0`. It is not a local diffeomorphism at the boundary points of the
half-space, which are interior points of the vector space. -/
theorem isLiouvilleSectorInclusion_halfSpace :
    IsLiouvilleSectorInclusion ω.halfSpacePrimitive ω.radialPrimitive (𝓡∂ (n + 1)) 0 :=
  have h := ω.isLiouvilleManifoldWithBoundary_halfSpace
  isLiouvilleSectorInclusion_of_isNondegenerate h.isNondegenerate h.mextDeriv_eq rfl
    (𝓡∂ (n + 1)).contMDiff (𝓡∂ (n + 1)).isClosedEmbedding contMDiff_const .zero
    (by rw [mextDeriv_ofFunction_zero, add_zero, halfSpacePrimitive, SmoothForm.coe_mpullback])

/-- **The coordinate `y` is a `½`-defining function of the half-plane `{0 ≤ x}`** in the plane with
coordinates `(x, y)` and the symplectic form `dx ∧ dy`, the one with `ω(∂_x, ∂_y) = 1`. -/
theorem isSectorDefiningFunction_halfPlane (ω : SymplecticForm (EuclideanSpace ℝ (Fin (1 + 1))))
    (hω : ω (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = 1) :
    ω.halfSpaceForm.IsSectorDefiningFunction halfSpaceLiouvilleField 2⁻¹ fun q ↦ q.val.val 1 := by
  -- `x = x⁰ e₀ + x¹ e₁`, so `ω(e₀, x) = x¹`.
  have h (x : EuclideanSpace ℝ (Fin (1 + 1))) : ω (EuclideanSpace.single 0 1) x = x 1 := by
    have hx : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp
    have := ω.apply_smul_add_smul (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      1 0 (x 0) (x 1)
    rwa [one_smul, zero_smul, add_zero, ← hx, hω, one_mul, zero_mul, sub_zero, mul_one] at this
  simpa only [h] using ω.isSectorDefiningFunction_halfSpace

end SymplecticForm

end TauCeti
