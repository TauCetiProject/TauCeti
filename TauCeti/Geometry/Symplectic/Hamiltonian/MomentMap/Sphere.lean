/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
public import TauCeti.Geometry.Manifold.Instances.Sphere.AxisRotation
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Fiber
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Vertex
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Sphere.Connected

/-!
# The rotating two-sphere as a symplectic toric manifold

The unit circle `Circle ⊆ ℂ` acts on the unit sphere `S² ⊆ ℝ³` by rotating about the first
coordinate axis: `z • x = axisRotate z x` fixes the height `x₀` and multiplies `x₁ + i x₂` by `z`
(`TauCeti.SphereRotation.coe_smul`). The action and its smoothness are scoped instances in the
namespace `TauCeti.SphereRotation`, in `TauCeti.Geometry.Manifold.Instances.Sphere.AxisRotation`.
With the area form `σ_x(v, w) = x ⬝ (v × w)` of the sphere (`TauCeti.sphereAreaForm`), this is the
simplest symplectic toric manifold, of dimension `2` with a circle acting, and the standard test
of the toric theory.

* The rotations preserve `σ` (`TauCeti.SphereRotation.mpullback_smul_sphereAreaForm`), because a
  rotation preserves the triple product (`TauCeti.dotProduct_cross_axisRotate`).
* Read in `ℝ³`, the fundamental vector field of an element `ξ` of the Lie algebra of the circle is
  the rotation field `x ↦ (s e₀) × x`, where `s = Im (ι_* ξ)` is the imaginary part of the image of
  `ξ` under the derivative of the inclusion `ι : Circle → ℂ`
  (`TauCeti.SphereRotation.mvfderiv_coe_fundamentalVectorField`). This is the Hamiltonian vector
  field of the negated height `x ↦ -s x₀`, in the convention
  `ι_{X_f} σ = -df` (`TauCeti.mvfderiv_hamiltonianVectorField_sphereAreaForm`).
* So the **negated height** is the moment map: `μ(x)(ξ) = -x₀ Im (ι_* ξ)`
  (`TauCeti.SphereRotation.momentMap`, `TauCeti.SphereRotation.momentMap_apply`), whose
  component along the generator of `t ↦ exp (t i)` is `-x₀`
  (`TauCeti.SphereRotation.momentMap_apply_mfderiv_circleExp`). The rotations with this moment
  map are Hamiltonian torus data (`TauCeti.SphereRotation.hamiltonianTorusData_momentMap`).

The general theorems on symplectic toric manifolds then apply, and match the direct computation
of the action.

* **Fixed points and stabilizers.** A rotation other than the identity fixes exactly the two poles
  `±e₀`, the points of height `±1` (`TauCeti.SphereRotation.smul_eq_self_iff`,
  `TauCeti.SphereRotation.mem_fixedPoints_iff`). Every other point has trivial stabilizer
  (`TauCeti.SphereRotation.stabilizer_eq_bot_iff`), and the action is effective.
* **The moment polytope.** The image of the moment map is the segment from `-ℓ` to `ℓ`, where
  `ℓ = Im ∘ ι_*` (`TauCeti.SphereRotation.range_momentMap`), by the convexity theorem of
  Atiyah and Guillemin–Sternberg. The fixed points map onto its two endpoints
  (`TauCeti.SphereRotation.image_momentMap_fixedPoints`), which are exactly the extreme points of
  the moment polytope (`TauCeti.SphereRotation.extremePoints_convexHull_range_momentMap`).
* **Fibres.** Two points have the same moment image exactly when one is a rotation of the other
  (`TauCeti.SphereRotation.momentMap_eq_momentMap_iff`): points of equal height differ by a
  rotation (`TauCeti.SphereRotation.exists_smul_eq_iff`). So the fibres over the interior of the
  segment are free orbits, circles of latitude, and the fibres over its endpoints are the poles.

## Main definitions

* `TauCeti.SphereRotation.momentMap`: the height moment map `μ(x)(ξ) = -x₀ Im (ι_* ξ)`.

## Main results

* `TauCeti.SphereRotation.hamiltonianTorusData_momentMap`: the rotations of `S²` about an axis are
  a Hamiltonian circle action with the negated height as moment map.
* `TauCeti.SphereRotation.range_momentMap`: the moment polytope is a segment.
* `TauCeti.SphereRotation.extremePoints_convexHull_range_momentMap`: its extreme points are the
  images `±ℓ` of the poles.
* `TauCeti.SphereRotation.momentMap_eq_momentMap_iff`: the fibres of the moment map are orbits.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 22.2, 27.2 and 28.1 (the height function on `S²` as the moment map of
  the rotations, and `S²` as a symplectic toric manifold with moment polytope a segment).
-/

public section

noncomputable section

open Metric Module Set Matrix WithLp
open scoped Manifold ContDiff

namespace TauCeti.SphereRotation

attribute [local instance] finrank_real_complex_fact' finrank_euclideanSpace_fin_succ_fact

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : ℝ³) 1

/-- The inclusion of the unit sphere into `ℝ³`. -/
local notation "ι" => ((↑) : S² → ℝ³)

/-- The functional `ξ ↦ Im (ι_* ξ)` on the Lie algebra of the circle, where `ι_* ξ` is the image of
`ξ` under the derivative at `1` of the inclusion `Circle → ℂ`. -/
local notation "ℓ" =>
  ContinuousLinearMap.toLinearMap (Complex.imCLM ∘L mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1)

/-! ### Invariance of the area form -/

/-- The derivative of a rotation of the sphere, read in `ℝ³`, is the rotation itself. -/
private theorem mvfderiv_coe_mfderiv_smul (z : Circle) (x : S²) (v : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) ι (z • x) (mfderiv (𝓡 2) (𝓡 2) (fun y : S² ↦ z • y) x v) =
      axisRotate z (mvfderiv (𝓡 2) ι x v) := by
  have hι : MDifferentiable (𝓡 2) 𝓘(ℝ, ℝ³) ι :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero
  have hrot : MDifferentiable (𝓡 2) (𝓡 2) fun y : S² ↦ z • y :=
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (n := ∞) z).mdifferentiable (by simp)
  have hcomp : ι ∘ (fun y : S² ↦ z • y) = axisRotateCLM z ∘ ι := by
    funext y
    simp
  rw [← mvfderiv_comp_apply_of_eq x (hι _) (hrot x) rfl, hcomp,
    ContinuousLinearMap.mvfderiv_comp_apply _ (hι x), coe_axisRotateCLM]

/-- **The rotations preserve the area form of the sphere**: `z^* σ = σ` for every `z ∈ Circle`,
since rotations preserve the triple product `x ⬝ (v × w)`. -/
theorem mpullback_smul_sphereAreaForm (z : Circle) :
    SmoothForm.mpullback (fun x : S² ↦ z • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) z) sphereAreaForm = sphereAreaForm := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, eval₂_sphereAreaForm, eval₂_sphereAreaForm,
    mvfderiv_coe_mfderiv_smul, mvfderiv_coe_mfderiv_smul, coe_smul]
  exact dotProduct_cross_axisRotate (Circle.norm_coe z) _ _ _

/-! ### The fundamental vector fields and the moment map -/

/-- Read in `ℝ³`, the fundamental vector field of an element `ξ` of the Lie algebra of the circle
is the rotation field `x ↦ (s e₀) × x` about the first axis, at the angular speed
`s = Im (ι_* ξ)`, where `ι_* ξ` is the image of `ξ` under the derivative at `1` of the inclusion
`Circle → ℂ`. -/
theorem mvfderiv_coe_fundamentalVectorField (ξ : GroupLieAlgebra (𝓡 1) Circle) (x : S²) :
    mvfderiv (𝓡 2) ι x (fundamentalVectorField (𝓡 2) ξ x) =
      toLp 2 (![(mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 ξ).im, 0, 0] ⨯₃
        ofLp (x : ℝ³)) := by
  have hι : MDifferentiable (𝓡 2) 𝓘(ℝ, ℝ³) ι :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero
  have horbit : MDifferentiable (𝓡 1) (𝓡 2) fun z : Circle ↦ z • x :=
    (ContMDiffSMul.contMDiff_smul_const (I := 𝓡 1) (I' := 𝓡 2) (n := ∞) x).mdifferentiable
      (by simp)
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) 1 :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  -- Read in `ℝ³`, the orbit map of `x` is the inclusion of the circle followed by the affine map
  -- `w ↦ axisRotate w x`, whose linear part multiplies `x₁ + i x₂` by `w`.
  set L : ℂ →L[ℝ] ℝ³ :=
    axisPlaneInclusion ∘L (ContinuousLinearMap.mul ℝ ℂ).flip ⟨(x : ℝ³) 1, (x : ℝ³) 2⟩
  have haff : (fun w : ℂ ↦ axisRotate w x) = fun w ↦ axisRotate 0 x + L w := by
    funext w
    ext i
    fin_cases i <;> simp [L] <;> ring
  have hderiv (w : ℂ) : HasFDerivAt (fun w : ℂ ↦ axisRotate w x) L w :=
    haff ▸ L.hasFDerivAt.const_add _
  have hcomp : ι ∘ (fun z : Circle ↦ z • x) =
      (fun w : ℂ ↦ axisRotate w x) ∘ fun z : Circle ↦ (z : ℂ) := by
    funext z
    simp
  rw [fundamentalVectorField_apply, ← mvfderiv_comp_apply_of_eq 1 (hι _) (horbit 1) (one_smul _ x),
    hcomp, mvfderiv_comp_apply_of_differentiableAt (hderiv _).differentiableAt hcoe,
    (hderiv _).fderiv]
  have hre := re_mvfderiv_coe_circle ξ
  generalize mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 ξ = c at hre ⊢
  ext i
  fin_cases i <;> simp [L, cross_apply, hre] <;> ring

variable (x : S²)

/-- **The height moment map** of the rotations of the sphere about the first axis:
`μ(x)(ξ) = -x₀ Im (ι_* ξ)`, where `ι_* ξ` is the image of `ξ` under the derivative at `1` of the
inclusion `Circle → ℂ`. Along the generator of `t ↦ exp (t i)` it is `-x₀`
(`TauCeti.SphereRotation.momentMap_apply_mfderiv_circleExp`). -/
def momentMap : Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  -((x : ℝ³) 0 • ℓ)

/-- The height moment map is minus the height times the functional `ℓ = Im ∘ ι_*`. -/
theorem momentMap_def : momentMap x = -((x : ℝ³) 0 • ℓ) :=
  (rfl)

/-- The value of the height moment map on `ξ` is `-x₀ Im (ι_* ξ)`. -/
theorem momentMap_apply (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    momentMap x ξ = -(x : ℝ³) 0 * (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 ξ).im := by
  simp [momentMap_def]

/-- **The moment map along the generator of the rotations** `t ↦ exp (t i)` is the
negated height `-x₀`. -/
@[simp]
theorem momentMap_apply_mfderiv_circleExp :
    momentMap x (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)) = -(x : ℝ³) 0 := by
  refine (momentMap_apply x _).trans ?_
  rw [mvfderiv_coe_mfderiv_circleExp, Complex.I_im, mul_one]

variable {x}

/-- The height moment map is invariant under the rotations. -/
@[simp]
theorem momentMap_smul (z : Circle) : momentMap (z • x) = momentMap x := by
  rw [momentMap_def, momentMap_def, coe_smul_apply_zero]

/-- Two points have the same moment image exactly when they have the same height. -/
private theorem momentMap_eq_momentMap_iff_apply_zero_eq {y : S²} :
    momentMap x = momentMap y ↔ (x : ℝ³) 0 = (y : ℝ³) 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [momentMap_def, momentMap_def, h]⟩
  simpa using congr($h (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)))

/-- **The negated height is a moment map of the rotations**: the fundamental vector field of `ξ` is
the Hamiltonian vector field of `x ↦ μ(x)(ξ) = -x₀ Im (ι_* ξ)` for the area form of the sphere. -/
theorem isMomentMap_momentMap :
    sphereAreaForm.IsMomentMap (InfinitesimalAction.fundamental (𝓡 1) Circle (𝓡 2) S²)
      momentMap := by
  refine SmoothTwoForm.isMomentMap_iff.2 fun ξ ↦ ?_
  set s := (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 ξ).im
  -- The component `μ_ξ` is the function `y ↦ y ⬝ (-s e₀)`.
  have hμ : (fun y : S² ↦ momentMap y ξ) = fun y : S² ↦ ofLp (y : ℝ³) ⬝ᵥ ![-s, 0, 0] := by
    funext y
    simp [momentMap_apply, s, dotProduct, Fin.sum_univ_three]
  have hX : InfinitesimalAction.fundamental (𝓡 1) Circle (𝓡 2) S² ξ =
      sphereAreaForm.hamiltonianVectorField fun y : S² ↦ ofLp (y : ℝ³) ⬝ᵥ ![-s, 0, 0] := by
    funext y
    refine injective_mvfderiv_subtypeVal_sphere y ?_
    rw [InfinitesimalAction.fundamental_apply, mvfderiv_coe_fundamentalVectorField,
      mvfderiv_hamiltonianVectorField_sphereAreaForm]
    -- `(s e₀) × y = y × (-s e₀)`.
    rw [show ![-s, 0, 0] = -![s, 0, 0] by simp, map_neg, cross_anticomm]
  rw [hμ, hX]
  refine ⟨?_, SmoothTwoForm.IsNondegenerate.isHamiltonianVectorField_hamiltonianVectorField
    isSymplectic_sphereAreaForm.isNondegenerate _⟩
  have hlin : (fun y : S² ↦ ofLp (y : ℝ³) ⬝ᵥ ![-s, 0, 0]) =
      fun y : S² ↦ inner ℝ (toLp 2 ![-s, 0, 0]) (y : ℝ³) := by
    funext y
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  rw [hlin]
  exact (contMDiff_inner_coe_sphere _).of_le le_top

/-- **The rotating sphere is a Hamiltonian circle space**: the rotations of `S²` about the first
axis preserve the area form, and the negated height `μ(x)(ξ) = -x₀ Im (ι_* ξ)` is an invariant
moment map of them. -/
theorem hamiltonianTorusData_momentMap : sphereAreaForm.HamiltonianTorusData momentMap :=
  SmoothTwoForm.hamiltonianTorusData_iff.2
    ⟨mpullback_smul_sphereAreaForm, isMomentMap_momentMap, fun z _ ↦ momentMap_smul z⟩

/-! ### The sphere as a symplectic toric manifold -/

/-- The dimension of the sphere is twice that of the circle. -/
private theorem finrank_eq_two_mul_finrank :
    finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 * finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
  simp

/-- **The fibres of the height moment map are the orbits**: two points of the sphere have the same
moment image exactly when one is a rotation of the other. -/
theorem momentMap_eq_momentMap_iff {y : S²} : momentMap x = momentMap y ↔ ∃ z : Circle, z • x = y :=
  hamiltonianTorusData_momentMap.apply_eq_apply_iff_exists_smul_eq isSymplectic_sphereAreaForm
    finrank_eq_two_mul_finrank x y

/-- **Points of equal height differ by a rotation**: two points of the sphere have the same height
exactly when one is a rotation of the other about the first axis. -/
theorem exists_smul_eq_iff {y : S²} : (∃ z : Circle, z • x = y) ↔ (x : ℝ³) 0 = (y : ℝ³) 0 := by
  rw [← momentMap_eq_momentMap_iff, momentMap_eq_momentMap_iff_apply_zero_eq]

/-- The north pole `e₀` of the sphere. -/
private def northPole : S² :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The south pole `-e₀` of the sphere. -/
private def southPole : S² :=
  ⟨-EuclideanSpace.single 0 1, by simp⟩

/-- **The fixed points map onto the endpoints `±ℓ`**: the moment images of the two poles are
`-ℓ` and `ℓ`, where `ℓ = Im ∘ ι_*`. -/
theorem image_momentMap_fixedPoints : momentMap '' MulAction.fixedPoints Circle S² = {ℓ, -ℓ} := by
  have hneg (f : Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)) : (-1 : ℝ) • f = -f :=
    neg_one_smul ℝ f
  ext ν
  simp only [mem_image, mem_fixedPoints_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases abs_eq (zero_le_one' ℝ) |>.1 hy with h | h
    · exact .inr (by rw [momentMap_def, h, one_smul])
    · exact .inl (by rw [momentMap_def, h, hneg, neg_neg])
  · rintro (rfl | rfl)
    · exact ⟨southPole, by simp [southPole], by simp [momentMap_def, southPole, hneg]⟩
    · exact ⟨northPole, by simp [northPole], by simp [momentMap_def, northPole]⟩

/-- **The moment polytope of the rotating sphere is a segment**: the image of the height moment
map is the segment from `-ℓ` to `ℓ`, where `ℓ = Im ∘ ι_*`. -/
theorem range_momentMap : range momentMap = segment ℝ (-ℓ) ℓ := by
  rw [isMomentMap_momentMap.range_eq_convexHull_image_fixedPoints isSymplectic_sphereAreaForm
      mpullback_smul_sphereAreaForm, image_momentMap_fixedPoints, convexHull_pair, segment_symm]

/-- **The vertices of the moment polytope are the images of the poles**: the extreme points of the
moment polytope of the rotating sphere are its two endpoints `±ℓ`. -/
theorem extremePoints_convexHull_range_momentMap :
    (convexHull ℝ (range momentMap)).extremePoints ℝ = {ℓ, -ℓ} := by
  rw [← (isMomentMap_momentMap.bijOn_fixedPoints_extremePoints_convexHull_range
    isSymplectic_sphereAreaForm mpullback_smul_sphereAreaForm finrank_eq_two_mul_finrank).image_eq,
    image_momentMap_fixedPoints]

end TauCeti.SphereRotation
