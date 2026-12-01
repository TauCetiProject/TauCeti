/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.SpecialOrthogonal
public import TauCeti.Geometry.Symplectic.Coadjoint.Orbit
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
import TauCeti.Geometry.Symplectic.Manifold.Rescale
import TauCeti.Geometry.Manifold.Degree.Integral

/-!
# The coadjoint orbits of `SO(3)` as spheres with their area forms

Identify the dual of the Lie algebra of `SO(3)` with `ℝ³`, the vector `m` giving the functional
`ν_m` (`TauCeti.specialOrthogonalThreeDualEquiv`), so that the coadjoint action of `SO(3)` is the
rotation of `ℝ³` (`TauCeti.coadjointRepresentation_specialOrthogonalThreeDualEquiv`). Fix `r ≠ 0`
and a point `x₀` of the unit sphere `S² ⊂ ℝ³`, and let `ν = ν_(r x₀)`. Its coadjoint orbit carries
two symplectic structures:

* the intrinsic one, the homogeneous manifold `SO(3) ⧸ SO(3)_ν` with the Kirillov–Kostant–Souriau
  form `ω_ν` (`Module.Dual.coadjointOrbitForm`, in
  `TauCeti.Geometry.Symplectic.Coadjoint.Orbit`);
* the unit sphere `S²` with the multiple `r σ` of its area form `σ_x(v, w) = x ⬝ (v × w)`
  (`TauCeti.sphereAreaForm`), which takes the KKS values on the rotation fields
  (`TauCeti.mul_eval₂_sphereAreaForm_sphereRotationAction`), the sphere parametrizing the orbit by
  `x ↦ ν_(r x)` (`TauCeti.range_soThreeDualEquiv_smul_sphere`).

This file identifies them. The map `[g] ↦ g x₀` is a diffeomorphism
`SO(3) ⧸ SO(3)_ν ≃ S²` (`TauCeti.coadjointOrbitSphereDiffeomorph`): the stabilizer of `ν` is the
group of rotations fixing `x₀`, and `SO(3)` acts transitively on `S²`. It pulls `r σ` back to `ω_ν`
(`TauCeti.mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm`), so it is a
symplectomorphism `(SO(3) ⧸ SO(3)_ν, ω_ν) ≃ (S², r σ)`; it is equivariant, and it carries the
orbit map `[g] ↦ Ad*_g ν` to `x ↦ ν_(r x)`. Pulled back to `SO(3)`, both forms evaluate on the
generators `ξ_G, η_G` of left multiplication at `g` to `ν_(r g x₀)(⁅ξ, η⁆)`, which determines them.

Consequently the KKS area of the coadjoint orbit, oriented so that the diffeomorphism preserves the
outward-normal orientation of `S²`, is `4π r`
(`TauCeti.integralTopForm_coadjointOrbitForm_specialOrthogonalThreeDualEquiv_smul`): for `r > 0`
the coadjoint sphere of radius `r` has KKS area `4π r`, not its Euclidean area `4π r²`.

## Main definitions

* `TauCeti.coadjointOrbitSphereDiffeomorph`: the diffeomorphism `[g] ↦ g x₀` from the coadjoint
  orbit of `ν_(r x₀)` onto `S²`.

## Main results

* `TauCeti.coe_coadjointOrbitSphereDiffeomorph_mk`,
  `TauCeti.coadjointOrbitSphereDiffeomorph_symm_apply_eq_mk`,
  `TauCeti.coe_coadjointOrbitSphereDiffeomorph_smul`: its values, its inverse and its
  equivariance.
* `TauCeti.specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph`: it intertwines
  the orbit map `[g] ↦ Ad*_g ν` with `x ↦ ν_(r x)`.
* `TauCeti.mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm`: it pulls `r σ` back to
  the KKS form.
* `TauCeti.integralTopForm_coadjointOrbitForm_specialOrthogonalThreeDualEquiv_smul`: the KKS area
  of the coadjoint orbit of `ν_(r x₀)` is `4π r`.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition, Springer,
  1999, Sections 14.2 and 14.6 (the coadjoint orbits of `SO(3)` and their KKS form).
-/

public section

noncomputable section

open Function Metric Module Matrix WithLp TauCeti.Lie
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Matrix.l2OpNormedAlgebraReal finrank_euclideanSpace_fin_succ_fact

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : ℝ³) 1

/-- The rotation group `SO(3)`. -/
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- The coadjoint stabilizers in `SO(3)`. -/
local notation "Stab" => Representation.stabilizer (coadjointRepresentation ℝ I₃ SO₃)

/-! ### The orbit map `g ↦ g x` of a point of the sphere -/

/-- The linear map `A ↦ A v` from the matrices to `ℝ³`. -/
private def mulVecCLM (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ³ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap ∘L
    LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℝ ℝ (A := ℝ)).flip v)

private theorem mulVecCLM_apply (v : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    mulVecCLM v A = toLp 2 (A *ᵥ v) := by
  simp only [mulVecCLM, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearEquiv.coe_coe,
    PiLp.coe_symm_continuousLinearEquiv, LinearMap.flip_apply, mulVecBilin_apply]

/-- The rotation `g x` of a point `x` of the unit sphere by `g ∈ SO(3)`. -/
private def rotate (x : S²) (g : SO₃) : S² :=
  ⟨toLp 2 ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (x : ℝ³)), by
    -- An orthogonal matrix preserves the dot product.
    have hg := star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
      (Matrix.specialUnitaryGroup_le_unitaryGroup g.property) (ofLp (x : ℝ³)) (ofLp (x : ℝ³))
    rw [star_trivial, star_trivial] at hg
    rw [EuclideanSpace.toLp_mem_sphere_zero_one_iff, hg,
      ← EuclideanSpace.toLp_mem_sphere_zero_one_iff, toLp_ofLp]
    exact x.property⟩

private theorem coe_rotate (x : S²) (g : SO₃) :
    (rotate x g : ℝ³) = toLp 2 ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (x : ℝ³)) :=
  (rfl)

/-- The orbit map `g ↦ g x` of a point of the sphere is smooth: read in `ℝ³`, it is the linear map
`A ↦ A x` of the inclusion of `g` into the matrices. -/
private theorem contMDiff_rotate (x : S²) : ContMDiff I₃ (𝓡 2) ∞ (rotate x) := by
  have hL : ContMDiff I₃ 𝓘(ℝ, ℝ³) ∞ (mulVecCLM (ofLp (x : ℝ³)) ∘ Subtype.val : SO₃ → ℝ³) :=
    (mulVecCLM _).contDiff.contMDiff.comp Matrix.specialUnitaryGroup.contMDiff_val
  have h := hL.codRestrict_sphere (n := 2) fun g ↦ by
    rw [Function.comp_apply, mulVecCLM_apply]
    exact (rotate x g).property
  convert h using 1
  funext g
  ext1
  rw [coe_rotate, Set.val_codRestrict_apply, Function.comp_apply, mulVecCLM_apply]

private theorem rotate_one (x : S²) : rotate x 1 = x := by
  ext1
  rw [coe_rotate, OneMemClass.coe_one, one_mulVec, toLp_ofLp]

/-- The orbit map of a point of the sphere is equivariant: `(g h) x = g (h x)`. -/
private theorem rotate_mul (x : S²) (g h : SO₃) : rotate x (g * h) = rotate (rotate x h) g := by
  ext1
  rw [coe_rotate, coe_rotate, coe_rotate, ofLp_toLp, Submonoid.coe_mul, mulVec_mulVec]

/-- The rotation generated by `ξ ∈ 𝔰𝔬(3)` moves `g x` with the velocity `A (g x)`, where `A` is
the skew-symmetric matrix of `ξ`: the orbit map `g ↦ g x` carries the right-invariant vector field
of `ξ` to the rotation field of `A` on `S²`. -/
private theorem mfderiv_rotate_fundamentalVectorField (x : S²) (g : SO₃)
    (ξ : GroupLieAlgebra I₃ SO₃) :
    mfderiv I₃ (𝓡 2) (rotate x) g (fundamentalVectorField I₃ ξ g) =
      sphereRotationAction (specialOrthogonalLieAlgebraEquiv (Fin 3) ξ) (rotate x g) := by
  apply injective_mvfderiv_subtypeVal_sphere (n := 2) (rotate x g)
  have hrot := (contMDiff_rotate x).mdifferentiable (by simp)
  have hι : MDifferentiable (𝓡 2) 𝓘(ℝ, ℝ³) ((↑) : S² → ℝ³) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero
  have hmul : MDifferentiable I₃ I₃ (fun h : SO₃ ↦ h • g) :=
    (contMDiff_mul_right (I := I₃) (n := ∞)).mdifferentiable (by simp)
  rw [mvfderiv_sphereRotationAction_apply, coe_specialOrthogonalLieAlgebraEquiv_apply,
    coe_rotate, ofLp_toLp, ← mvfderiv_comp_apply_of_eq g (hι _) (hrot g) rfl,
    fundamentalVectorField_apply,
    ← mvfderiv_comp_apply_of_eq 1 ((hι.comp hrot) _) (hmul 1) (one_smul SO₃ g)]
  -- Read in `ℝ³`, the map `h ↦ (h g) x` is the linear map `A ↦ A (g x)` of the inclusion of `h`.
  have hcomp : (((↑) : S² → ℝ³) ∘ rotate x) ∘ (fun h : SO₃ ↦ h • g) =
      mulVecCLM ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (x : ℝ³)) ∘ Subtype.val := by
    funext h
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, coe_rotate, mulVecCLM_apply,
      smul_eq_mul, Submonoid.coe_mul, mulVec_mulVec]
  rw [hcomp, ContinuousLinearMap.mvfderiv_comp_apply _
    ((Matrix.specialUnitaryGroup.contMDiff_val).mdifferentiableAt (by simp)), mulVecCLM_apply]

/-- **The orbit map of `x₀` pulls `r σ` back to the left-invariant Kirillov form of `ν_(r x₀)`.**
On the generators `ξ_G, η_G` of left multiplication at `g`, both forms take the value
`ν_(r g x₀)(⁅ξ, η⁆)`: the left-hand side because `r σ` is the KKS form on rotations, the right-hand
side because `g ↦ Ad*_g ν` is an equivariant moment map of the Kirillov form. -/
private theorem mpullback_rotate_smul_sphereAreaForm (r : ℝ) (x₀ : S²) :
    SmoothForm.mpullback (rotate x₀) (contMDiff_rotate x₀) (r • sphereAreaForm) =
      (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).leftInvariantKirillovForm := by
  refine SmoothBundleForm.ext_eval₂ fun g v w ↦ ?_
  -- Write `v` and `w` as the generators `ξ_G(g)` and `η_G(g)` of left multiplication.
  obtain ⟨ξ, rfl⟩ := (bijective_mulRightInvariantVectorField (I := I₃) g).2 v
  obtain ⟨η, rfl⟩ := (bijective_mulRightInvariantVectorField (I := I₃) g).2 w
  dsimp only
  -- The Kirillov form side: `g ↦ Ad*_g ν` is an equivariant moment map, so its cocycle vanishes.
  have hK := SmoothTwoForm.momentCocycle_eq_zero_iff.1 ((specialOrthogonalThreeDualEquiv
    (r • ofLp (x₀ : ℝ³))).isEquivariantMomentMap_leftInvariantKirillovForm.momentCocycle_eq_zero
      g) ξ η
  simp only [InfinitesimalAction.fundamental_apply,
    fundamentalVectorField_eq_mulRightInvariantVectorField] at hK
  -- The sphere side: the generators go to rotation fields, on which `r σ` is the KKS form.
  rw [SmoothForm.eval₂_mpullback, hK, ← fundamentalVectorField_eq_mulRightInvariantVectorField ξ,
    ← fundamentalVectorField_eq_mulRightInvariantVectorField η,
    mfderiv_rotate_fundamentalVectorField, mfderiv_rotate_fundamentalVectorField,
    coadjointRepresentation_specialOrthogonalThreeDualEquiv,
    specialOrthogonalThreeDualEquiv_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LieEquiv.coe_toLinearEquiv, LieEquiv.map_lie, ← Dual.kksForm_mk, mulVec_smul,
    ← ofLp_toLp 2 ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (x₀ : ℝ³)), ← coe_rotate,
    ← mul_eval₂_sphereAreaForm_sphereRotationAction, SmoothForm.eval₂_smul, smul_eq_mul]

/-! ### The orbit map of the coadjoint orbit -/

variable {r : ℝ} (hr : r ≠ 0) (x₀ : S²)

include hr in
/-- The coadjoint stabilizer of `ν_(r x₀)` fixes `x₀`. -/
private theorem rotate_eq_self_of_mem_stabilizer {k : SO₃}
    (hk : k ∈ Stab (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³)))) : rotate x₀ k = x₀ := by
  rw [mem_stabilizer_coadjointRepresentation_specialOrthogonalThreeDualEquiv_iff, mulVec_smul] at hk
  ext1
  rw [coe_rotate, smul_right_injective _ hr hk, toLp_ofLp]

/-- **The coadjoint orbit of `ν_(r x₀)` as the sphere**, as a map: the coset of `g` in
`SO(3) ⧸ SO(3)_ν` goes to the rotated point `g x₀` of `S²`. It is well defined because the
stabilizer of `ν_(r x₀)` fixes `x₀` for `r ≠ 0`. -/
private def coadjointOrbitSphereMap :
    SO₃ ⧸ Stab (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))) → S² :=
  Quotient.lift (s := QuotientGroup.leftRel _) (rotate x₀) fun g h hgh ↦ by
    rw [← mul_inv_cancel_left g h, rotate_mul,
      rotate_eq_self_of_mem_stabilizer hr x₀ (QuotientGroup.leftRel_apply.1 hgh)]

private theorem coadjointOrbitSphereMap_mk (g : SO₃) :
    coadjointOrbitSphereMap hr x₀ g = rotate x₀ g :=
  (rfl)

private theorem coadjointOrbitSphereMap_comp_mk :
    coadjointOrbitSphereMap hr x₀ ∘ QuotientGroup.mk = rotate x₀ :=
  (rfl)

private theorem contMDiff_coadjointOrbitSphereMap :
    ContMDiff 𝓘(ℝ, Subgroup.QuotientModelSpace I₃
        (Stab (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))))) (𝓡 2) ∞
      (coadjointOrbitSphereMap hr x₀) :=
  ((Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation _).contMDiff_comp_iff
    QuotientGroup.mk_surjective le_rfl).1 (contMDiff_rotate x₀)

private theorem mpullback_coadjointOrbitSphereMap :
    SmoothForm.mpullback (coadjointOrbitSphereMap hr x₀) (contMDiff_coadjointOrbitSphereMap hr x₀)
        (r • sphereAreaForm) =
      (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).coadjointOrbitForm := by
  have hπ := (Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation
    (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³)))).contMDiff
  rw [Dual.eq_coadjointOrbitForm_iff _ hπ, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ (contMDiff_rotate x₀) (coadjointOrbitSphereMap_comp_mk hr x₀),
    mpullback_rotate_smul_sphereAreaForm]

private theorem bijective_coadjointOrbitSphereMap :
    Bijective (coadjointOrbitSphereMap hr x₀) := by
  refine ⟨fun y z hyz ↦ ?_, fun y ↦ ?_⟩
  · -- If `g x₀ = h x₀`, then `g⁻¹ h` fixes `x₀`, hence `ν_(r x₀)`.
    induction y using QuotientGroup.induction_on with | H g =>
    induction z using QuotientGroup.induction_on with | H h =>
    rw [coadjointOrbitSphereMap_mk, coadjointOrbitSphereMap_mk] at hyz
    have hfix : rotate x₀ (g⁻¹ * h) = x₀ := by
      rw [rotate_mul, ← hyz, ← rotate_mul, inv_mul_cancel, rotate_one]
    refine QuotientGroup.eq.2
      (mem_stabilizer_coadjointRepresentation_specialOrthogonalThreeDualEquiv_iff.2 ?_)
    rw [mulVec_smul, ← ofLp_toLp 2 (((g⁻¹ * h : SO₃) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ _),
      ← coe_rotate, hfix]
  · -- `ν_(r y)` lies in the coadjoint orbit of `ν_(r x₀)`, the sphere of radius `|r|`.
    have hone (x : S²) : ofLp (x : ℝ³) ⬝ᵥ ofLp (x : ℝ³) = 1 :=
      EuclideanSpace.toLp_mem_sphere_zero_one_iff.1 (by rw [toLp_ofLp]; exact x.property)
    have hy : r • ofLp (y : ℝ³) ⬝ᵥ r • ofLp (y : ℝ³) =
        r • ofLp (x₀ : ℝ³) ⬝ᵥ r • ofLp (x₀ : ℝ³) := by
      simp only [smul_dotProduct, dotProduct_smul, hone]
    obtain ⟨g, hg⟩ :=
      specialOrthogonalThreeDualEquiv_mem_range_coadjointRepresentation_iff.2 hy
    dsimp only at hg
    rw [coadjointRepresentation_specialOrthogonalThreeDualEquiv,
      specialOrthogonalThreeDualEquiv.injective.eq_iff, mulVec_smul] at hg
    refine ⟨g, Subtype.ext ?_⟩
    rw [coadjointOrbitSphereMap_mk, coe_rotate, smul_right_injective _ hr hg, toLp_ofLp]

private theorem isLocalDiffeomorph_coadjointOrbitSphereMap :
    IsLocalDiffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace I₃
        (Stab (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))))) (𝓡 2) ∞
      (coadjointOrbitSphereMap hr x₀) := fun y ↦ by
  have hν : specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³)) ≠ 0 := by
    rw [Ne, LinearEquiv.map_eq_zero_iff, smul_eq_zero, not_or, ← toLp_eq_zero 2 (V := Fin 3 → ℝ),
      toLp_ofLp]
    exact ⟨hr, ne_zero_of_mem_unit_sphere x₀⟩
  -- The differential is injective because `Ψ` pulls the nondegenerate form `r σ` back to the
  -- nondegenerate KKS form, and both manifolds have dimension `2`.
  refine isLocalDiffeomorphAt_of_injective_mfderiv (s := Set.univ)
    (contMDiff_coadjointOrbitSphereMap hr x₀).contMDiffOn isOpen_univ (Set.mem_univ y)
    BoundarylessManifold.isInteriorPoint (by simp)
    ((((isSymplectic_sphereAreaForm.isNondegenerate.smul r hr).isNondegenerate_mpullback_iff
      (contMDiff_coadjointOrbitSphereMap hr x₀)).1
      (mpullback_coadjointOrbitSphereMap hr x₀ ▸
        (Dual.isSymplectic_coadjointOrbitForm _).isNondegenerate)).2 y) ?_
  rw [finrank_quotientModelSpace_stabilizer_specialOrthogonalGroup hν, finrank_euclideanSpace_fin]

/-! ### The diffeomorphism -/

/-- **The coadjoint orbit of `SO(3)` through `ν_(r x₀)` is the sphere.** For `r ≠ 0` and
`x₀ ∈ S²`, the map `[g] ↦ g x₀` is a diffeomorphism from the homogeneous coadjoint orbit
`SO(3) ⧸ SO(3)_ν` of `ν = ν_(r x₀)` onto the unit sphere `S²`. It pulls `r σ` back to the
Kirillov–Kostant–Souriau form of `ν`
(`TauCeti.mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm`), and the orbit map
`[g] ↦ Ad*_g ν` becomes `x ↦ ν_(r x)`
(`TauCeti.specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph`). -/
def coadjointOrbitSphereDiffeomorph :
    Diffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace I₃
        (Stab (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))))) (𝓡 2)
      (SO₃ ⧸ Stab (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³)))) S² ∞ :=
  (isLocalDiffeomorph_coadjointOrbitSphereMap hr x₀).diffeomorphOfBijective
    (bijective_coadjointOrbitSphereMap hr x₀)

private theorem coe_coadjointOrbitSphereDiffeomorph :
    ⇑(coadjointOrbitSphereDiffeomorph hr x₀) = coadjointOrbitSphereMap hr x₀ :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- The diffeomorphism sends the coset of `g` to the rotated point `g x₀`. -/
@[simp]
theorem coe_coadjointOrbitSphereDiffeomorph_mk (g : SO₃) :
    (coadjointOrbitSphereDiffeomorph hr x₀ g : ℝ³) =
      toLp 2 ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (x₀ : ℝ³)) := by
  rw [coe_coadjointOrbitSphereDiffeomorph, coadjointOrbitSphereMap_mk, coe_rotate]

/-- The inverse of the diffeomorphism sends the rotated point `g x₀` to the coset of `g`. -/
theorem coadjointOrbitSphereDiffeomorph_symm_apply_eq_mk {g : SO₃} {y : S²}
    (hy : (y : ℝ³) = toLp 2 ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (x₀ : ℝ³))) :
    (coadjointOrbitSphereDiffeomorph hr x₀).symm y = g := by
  have hy' : y = coadjointOrbitSphereDiffeomorph hr x₀ g :=
    Subtype.ext (by rw [hy, coe_coadjointOrbitSphereDiffeomorph_mk])
  rw [hy', Diffeomorph.symm_apply_apply]

/-- The diffeomorphism is equivariant: it sends `h • y` to the rotation of its value at `y` by
`h`. -/
theorem coe_coadjointOrbitSphereDiffeomorph_smul (h : SO₃)
    (y : SO₃ ⧸ Stab (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³)))) :
    (coadjointOrbitSphereDiffeomorph hr x₀ (h • y) : ℝ³) =
      toLp 2 ((h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        ofLp (coadjointOrbitSphereDiffeomorph hr x₀ y : ℝ³)) := by
  induction y using QuotientGroup.induction_on with | H g =>
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, coe_coadjointOrbitSphereDiffeomorph_mk,
    coe_coadjointOrbitSphereDiffeomorph_mk, ofLp_toLp, Submonoid.coe_mul, mulVec_mulVec]

/-- **The diffeomorphism intertwines the orbit maps into `𝔰𝔬(3)*`.** The point `y` of the coadjoint
orbit is the functional `ν_(r x)` of its image `x` in `S²`: the orbit map `[g] ↦ Ad*_g ν` becomes
the parametrization `x ↦ ν_(r x)` of the coadjoint sphere of radius `|r|`. -/
theorem specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph
    (y : SO₃ ⧸ Stab (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³)))) :
    specialOrthogonalThreeDualEquiv (r • ofLp (coadjointOrbitSphereDiffeomorph hr x₀ y : ℝ³)) =
      (coadjointRepresentation ℝ I₃ SO₃).orbitMap
        (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))) y := by
  induction y using QuotientGroup.induction_on with | H g =>
  rw [Representation.orbitMap_mk, coadjointRepresentation_specialOrthogonalThreeDualEquiv,
    coe_coadjointOrbitSphereDiffeomorph_mk, ofLp_toLp, mulVec_smul]

/-- **The coadjoint orbit of `SO(3)` through `ν_(r x₀)` is the sphere with `r σ`.** The
diffeomorphism `[g] ↦ g x₀` pulls the multiple `r σ` of the area form of `S²` back to the
Kirillov–Kostant–Souriau form of `ν_(r x₀)`: it is a symplectomorphism
`(SO(3) ⧸ SO(3)_ν, ω_ν) ≃ (S², r σ)`. -/
theorem mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm :
    SmoothForm.mpullback (coadjointOrbitSphereDiffeomorph hr x₀)
        (coadjointOrbitSphereDiffeomorph hr x₀).contMDiff (r • sphereAreaForm) =
      (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).coadjointOrbitForm := by
  rw [SmoothForm.mpullback_congr _ (contMDiff_coadjointOrbitSphereMap hr x₀)
    (coe_coadjointOrbitSphereDiffeomorph hr x₀), mpullback_coadjointOrbitSphereMap]

/-- **The Kirillov–Kostant–Souriau area of the coadjoint sphere is `4π r`.** Orient the coadjoint
orbit `SO(3) ⧸ SO(3)_ν` of `ν = ν_(r x₀)` by an orientation `o` for which the diffeomorphism
`[g] ↦ g x₀` onto `S²`, with its outward-normal orientation, preserves orientation, for instance
the pulled-back orientation `TauCeti.Manifold.Orientation.pullback`. Then the KKS form of `ν`
integrates to `4π r` over the orbit. For `r > 0` this is the KKS area of the coadjoint sphere of
radius `r`, not its Euclidean area `4π r²`. -/
theorem integralTopForm_coadjointOrbitForm_specialOrthogonalThreeDualEquiv_smul
    (o : Manifold.Orientation 𝓘(ℝ, Subgroup.QuotientModelSpace I₃
      (Stab (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))))) _ (Fin 2))
    (ho : ∀ y, Manifold.Orientation.IsOrientationPreservingAt o
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
      (coadjointOrbitSphereDiffeomorph hr x₀) y) :
    integralTopForm o
        (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).coadjointOrbitForm.val =
      4 * Real.pi * r := by
  have hc : IsCompact (_root_.tsupport (α := EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ)
      (r • sphereAreaForm).val) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)
  have : PreconnectedSpace S² := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one) |>.toPreconnectedSpace
  have hpre : (coadjointOrbitSphereDiffeomorph hr x₀ ⁻¹' {x₀}).ncard = 1 := by
    rw [Set.ncard_preimage_of_injective_subset_range (f := coadjointOrbitSphereDiffeomorph hr x₀)
      (coadjointOrbitSphereDiffeomorph hr x₀).injective (by simp), Set.ncard_singleton]
  -- Change variables along the diffeomorphism, whose fibres are single points.
  rw [← mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm hr x₀,
    SmoothForm.coe_mpullback, (coadjointOrbitSphereDiffeomorph hr
      x₀).isLocalDiffeomorph.integralTopForm_mpullback_eq_ncard_mul
      o _ (by simp) (coadjointOrbitSphereDiffeomorph hr x₀).toHomeomorph.isProperMap ho x₀
      ((r • sphereAreaForm).isSmoothForm.integrableTopForm hc
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis), hpre, Nat.cast_one, one_mul,
    integralTopForm_smul_sphereAreaForm]

end TauCeti
