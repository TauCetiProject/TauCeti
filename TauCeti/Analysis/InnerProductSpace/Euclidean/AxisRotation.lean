/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import TauCeti.RepresentationTheory.SU2.RotationTorus
import Mathlib.Topology.Algebra.Star.Unitary
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# The rotations of `ℝ³` about an axis

Write `e₀, e₁, e₂` for the standard basis of `ℝ³`. The **rotations about the first axis**,
`TauCeti.axisRotationGroup`, are the special orthogonal transformations fixing `e₀`, a copy of
`SO(2)` inside `SO(3)`. Such a `g` turns the plane `⟨e₁, e₂⟩`: if `g e₁ = a e₁ + b e₂`, then
`a² + b² = 1` and `g e₂ = -b e₁ + a e₂`, because `g e₂` is a unit vector orthogonal to `e₀` and
`g e₁`, and `det g = 1` (computed with `Matrix.det_fin_three`) fixes its sign. So `g` is determined
by its **angle** `a + b i`, a unit complex number, and `g ↦ a + b i` is a continuous homomorphism
`TauCeti.axisRotationAngle : SO(2) → U(1)` (`TauCeti.axisRotation_apply_one`,
`TauCeti.axisRotation_apply_two`, `TauCeti.continuous_axisRotationAngle`).

The `Spinᶜ(3)` lift of these rotations is `TauCeti.axisSpinCLift`, in
`TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.AxisRotation`.

## Main definitions

* `TauCeti.axisRotationGroup`: the rotations of `ℝ³` fixing `e₀`, a copy of `SO(2)`.
* `TauCeti.axisRotationAngle`: the angle `SO(2) → U(1)` of a rotation about the first axis.
* `TauCeti.axisPlaneInclusion`: the plane `⟨e₁, e₂⟩` as the complex line `ℂ`,
  `w ↦ Re w e₁ + Im w e₂`.
* `TauCeti.axisRotate w`: the map of `ℝ³` fixing `x₀` and multiplying `x₁ + i x₂` by the complex
  number `w`, the rotation about the first axis by `w` when `‖w‖ = 1`.
* `TauCeti.axisRotateCLM w`: the map `axisRotate w` as a continuous linear map.
* `TauCeti.axisClutching`: the circle of rotations about the first axis, as a continuous
  homomorphism to matrix `SO(3)`.

## Main results

* `TauCeti.axisRotation_apply_zero`, `TauCeti.axisRotation_apply_one`,
  `TauCeti.axisRotation_apply_two`: a rotation about the first axis fixes the `e₀`-coordinate and
  turns the `e₁`- and `e₂`-coordinates by its angle.
* `TauCeti.continuous_axisRotationAngle`: the angle is continuous.
* `TauCeti.range_axisPlaneInclusion`, `TauCeti.axisRotation_axisPlaneInclusion`: the image of
  `axisPlaneInclusion` is the plane orthogonal to `e₀`, on which a rotation about the first axis
  is multiplication by its angle.
* `TauCeti.axisRotate_mul`, `TauCeti.norm_axisRotate`, `TauCeti.axisRotate_eq_self_iff`,
  `TauCeti.contDiff_axisRotate`: the maps `axisRotate w` compose by multiplying the complex
  numbers, preserve the norm when `‖w‖ = 1`, fix exactly the points whose `x₁ + i x₂` is fixed by
  `w`, and depend smoothly on `(w, x)`.
* `TauCeti.dotProduct_cross_axisRotate`: a rotation about the first axis preserves the triple
  product `x ⬝ (a × b)`.
* `TauCeti.axisRotation_apply_eq_axisRotate`: a rotation about the first axis is `axisRotate` by
  its angle.
* `TauCeti.axisRotationAngle_surjective`: every unit complex number is the angle of a rotation about
  the first axis.
-/

public section

noncomputable section

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **The rotations of `ℝ³` about the first coordinate axis**: the orthogonal transformations
fixing the first standard basis vector `e₀` and of determinant `1`, a copy of `SO(2)`. -/
def axisRotationGroup : Subgroup (unitary (ℝ³ →L[ℝ] ℝ³)) :=
  MulAction.stabilizer _ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ⊓ specialOrthogonalGroup ℝ³

/-- The rotations about the first axis are the stabilizer of `e₀` in `SO(3)`. -/
theorem axisRotationGroup_def :
    axisRotationGroup =
      MulAction.stabilizer _ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ⊓
        specialOrthogonalGroup ℝ³ :=
  (rfl)

/-- An orthogonal transformation is a rotation about the first axis exactly when it fixes `e₀` and
has determinant `1`. -/
theorem mem_axisRotationGroup_iff {g : unitary (ℝ³ →L[ℝ] ℝ³)} :
    g ∈ axisRotationGroup ↔
      (g : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 0 1) = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∧
        (g : ℝ³ →L[ℝ] ℝ³).det = 1 := by
  rw [axisRotationGroup_def, Subgroup.mem_inf, mem_specialOrthogonalGroup_iff,
    MulAction.mem_stabilizer_iff, Submonoid.smul_def, ContinuousLinearMap.smul_def]

/-- The rotations about the first axis form a topological group, for the operator norm topology. -/
instance : IsTopologicalGroup axisRotationGroup :=
  have : ContinuousStar (ℝ³ →L[ℝ] ℝ³) := NormedStarGroup.to_continuousStar (E := ℝ³ →L[ℝ] ℝ³)
  have : IsTopologicalGroup (unitary (ℝ³ →L[ℝ] ℝ³)) := inferInstance
  inferInstance

section Coordinates

variable {g : unitary (ℝ³ →L[ℝ] ℝ³)}

/-- The real inner product of `ℝ³` in coordinates. -/
private theorem inner_eq_coord (x y : ℝ³) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The coordinates of the images of `e₁` and `e₂` under a rotation about the first axis: the
images lie in the plane `⟨e₁, e₂⟩`, and if `g e₁ = (0, a, b)` then `a² + b² = 1` and
`g e₂ = (0, -b, a)`. -/
private theorem axisRotation_coords (hg : g ∈ axisRotationGroup) :
    (g : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 1 1) 0 = 0 ∧
      (g : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 2 1) 0 = 0 ∧
      (g : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 1 1) 1 ^ 2 +
        (g : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 1 1) 2 ^ 2 = 1 ∧
      (g : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 2 1) 1 =
        -(g : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 1 1) 2 ∧
      (g : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 2 1) 2 =
        (g : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 1 1) 1 := by
  obtain ⟨h0, hdet⟩ := mem_axisRotationGroup_iff.1 hg
  set G := (g : ℝ³ →L[ℝ] ℝ³)
  have hi : ∀ x y, inner ℝ (G x) (G y) = inner ℝ x y := Unitary.inner_map_map g
  have h10 : G (EuclideanSpace.single 1 1) 0 = 0 := by
    simpa [h0, inner_eq_coord] using hi (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
  have h20 : G (EuclideanSpace.single 2 1) 0 = 0 := by
    simpa [h0, inner_eq_coord] using hi (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1)
  have h11 := hi (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
  have h22 := hi (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1)
  have h12 := hi (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  rw [inner_eq_coord, inner_eq_coord] at h11 h22 h12
  simp only [h10, h20, PiLp.single_apply] at h11 h22 h12
  norm_num at h11 h22 h12
  have hd := hdet
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three] at hd
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, h0] at hd
  norm_num [h10, h20] at hd
  refine ⟨h10, h20, by linear_combination h11, ?_, ?_⟩
  · linear_combination (-G (EuclideanSpace.single 1 1) 2) * hd +
      G (EuclideanSpace.single 1 1) 1 * h12 - G (EuclideanSpace.single 2 1) 1 * h11
  · linear_combination G (EuclideanSpace.single 1 1) 1 * hd +
      G (EuclideanSpace.single 1 1) 2 * h12 - G (EuclideanSpace.single 2 1) 2 * h11

/-- The coordinates of `g v` for a rotation `g` about the first axis with `g e₁ = (0, a, b)`. -/
private theorem axisRotation_apply_coords (hg : g ∈ axisRotationGroup)
    (v : ℝ³) :
    (g : ℝ³ →L[ℝ] ℝ³) v 0 = v 0 ∧
      (g : ℝ³ →L[ℝ] ℝ³) v 1 =
        (g : ℝ³ →L[ℝ] ℝ³)
            (EuclideanSpace.single 1 1) 1 * v 1 -
          (g : ℝ³ →L[ℝ] ℝ³)
            (EuclideanSpace.single 1 1) 2 * v 2 ∧
      (g : ℝ³ →L[ℝ] ℝ³) v 2 =
        (g : ℝ³ →L[ℝ] ℝ³)
            (EuclideanSpace.single 1 1) 2 * v 1 +
          (g : ℝ³ →L[ℝ] ℝ³)
            (EuclideanSpace.single 1 1) 1 * v 2 := by
  obtain ⟨h10, h20, -, h21, h22⟩ := axisRotation_coords hg
  have h0 := (mem_axisRotationGroup_iff.1 hg).1
  set G := (g : ℝ³ →L[ℝ] ℝ³)
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp
  rw [hv]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h10, h20, h21,
    h22]
  norm_num
  constructor <;> ring

/-- The angle `a + b i` of a rotation about the first axis with `g e₁ = (0, a, b)`, as a point of
the circle. -/
private def angle (g : axisRotationGroup) : Circle :=
  ⟨⟨(g : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 1 1) 1,
    (g : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 1 1) 2⟩,
    by
      simp [Submonoid.unitSphere, Complex.norm_def, Complex.normSq_mk]
      linear_combination (axisRotation_coords g.property).2.2.1⟩

private theorem coe_angle (g : axisRotationGroup) :
    (angle g : ℂ) =
      ⟨(g : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 1 1) 1,
        (g : ℝ³ →L[ℝ] ℝ³)
          (EuclideanSpace.single 1 1) 2⟩ :=
  rfl

/-- **The angle of a rotation about the first axis**: the unit complex number `a + b i`, where
`g e₁ = a e₁ + b e₂`. The rotation turns the plane `⟨e₁, e₂⟩`, oriented by `(e₁, e₂)`, by this
angle (`TauCeti.axisRotation_apply_one`, `TauCeti.axisRotation_apply_two`). -/
def axisRotationAngle : axisRotationGroup →* Circle where
  toFun := angle
  map_one' := Circle.ext (by rw [coe_angle]; exact Complex.ext (by simp) (by simp))
  map_mul' g h := by
    obtain ⟨-, hg1, hg2⟩ := axisRotation_apply_coords g.property
      ((h : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 1 1))
    refine Circle.ext ?_
    rw [Circle.coe_mul, coe_angle, coe_angle, coe_angle]
    refine Complex.ext ?_ ?_
    · simp [ContinuousLinearMap.mul_def, hg1]
    · simp only [Subgroup.coe_mul, Submonoid.coe_mul, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, hg2, Complex.mul_im]
      ring

/-- The real part of the angle of `g` is the `e₁`-coordinate of `g e₁`. -/
theorem re_axisRotationAngle (g : axisRotationGroup) :
    (axisRotationAngle g : ℂ).re =
      (g : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 1 1) 1 :=
  (rfl)

/-- The imaginary part of the angle of `g` is the `e₂`-coordinate of `g e₁`. -/
theorem im_axisRotationAngle (g : axisRotationGroup) :
    (axisRotationAngle g : ℂ).im =
      (g : ℝ³ →L[ℝ] ℝ³) (EuclideanSpace.single 1 1) 2 :=
  (rfl)

/-- A rotation about the first axis fixes the `e₀`-coordinate (index `0`). -/
@[simp]
theorem axisRotation_apply_zero (g : axisRotationGroup) (v : ℝ³) :
    (g : ℝ³ →L[ℝ] ℝ³) v 0 = v 0 :=
  (axisRotation_apply_coords g.property v).1

/-- **A rotation about the first axis turns the plane `⟨e₁, e₂⟩` by its angle `z`**, read on the
`e₁`-coordinate (index `1`): `(g v)₁ = Re z v₁ - Im z v₂`. -/
theorem axisRotation_apply_one (g : axisRotationGroup) (v : ℝ³) :
    (g : ℝ³ →L[ℝ] ℝ³) v 1 =
      (axisRotationAngle g : ℂ).re * v 1 - (axisRotationAngle g : ℂ).im * v 2 :=
  (axisRotation_apply_coords g.property v).2.1

/-- **A rotation about the first axis turns the plane `⟨e₁, e₂⟩` by its angle `z`**, read on the
`e₂`-coordinate (index `2`): `(g v)₂ = Im z v₁ + Re z v₂`. -/
theorem axisRotation_apply_two (g : axisRotationGroup) (v : ℝ³) :
    (g : ℝ³ →L[ℝ] ℝ³) v 2 =
      (axisRotationAngle g : ℂ).im * v 1 + (axisRotationAngle g : ℂ).re * v 2 :=
  (axisRotation_apply_coords g.property v).2.2

end Coordinates

/-- **The angle of a rotation about the first axis is continuous.** -/
@[fun_prop]
theorem continuous_axisRotationAngle : Continuous axisRotationAngle := by
  have hre : Continuous fun g : axisRotationGroup ↦ (axisRotationAngle g : ℂ).re := by
    simp only [re_axisRotationAngle]
    fun_prop
  have him : Continuous fun g : axisRotationGroup ↦ (axisRotationAngle g : ℂ).im := by
    simp only [im_axisRotationAngle]
    fun_prop
  have hc : Continuous fun g : axisRotationGroup ↦ (axisRotationAngle g : ℂ) :=
    (Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk him)).congr fun g ↦
      Complex.ext (by simp) (by simp)
  exact continuous_induced_rng.2 hc

/-! ### The plane orthogonal to the axis as a complex line -/

/-- **The plane `⟨e₁, e₂⟩` as a complex line**: the real linear inclusion `ℂ → ℝ³`,
`w ↦ Re w e₁ + Im w e₂`. Its image is the plane orthogonal to `e₀`
(`TauCeti.range_axisPlaneInclusion`), and a rotation about the first axis acts on it as
multiplication by its angle (`TauCeti.axisRotation_axisPlaneInclusion`). -/
def axisPlaneInclusion : ℂ →L[ℝ] ℝ³ :=
  Complex.reCLM.smulRight (EuclideanSpace.single 1 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 2 1)

/-- The `e₀`-coordinate of `axisPlaneInclusion w` vanishes. -/
@[simp]
theorem axisPlaneInclusion_apply_zero (w : ℂ) : axisPlaneInclusion w 0 = 0 := by
  simp [axisPlaneInclusion]

/-- The `e₁`-coordinate of `axisPlaneInclusion w` is `Re w`. -/
@[simp]
theorem axisPlaneInclusion_apply_one (w : ℂ) : axisPlaneInclusion w 1 = w.re := by
  simp [axisPlaneInclusion]

/-- The `e₂`-coordinate of `axisPlaneInclusion w` is `Im w`. -/
@[simp]
theorem axisPlaneInclusion_apply_two (w : ℂ) : axisPlaneInclusion w 2 = w.im := by
  simp [axisPlaneInclusion]

/-- `axisPlaneInclusion` sends `1` to `e₁`. -/
@[simp]
theorem axisPlaneInclusion_one : axisPlaneInclusion 1 = EuclideanSpace.single 1 1 := by
  simp [axisPlaneInclusion]

/-- `axisPlaneInclusion` sends `i` to `e₂`. -/
@[simp]
theorem axisPlaneInclusion_I : axisPlaneInclusion Complex.I = EuclideanSpace.single 2 1 := by
  simp [axisPlaneInclusion]

/-- A vector of `ℝ³` with vanishing `e₀`-coordinate is `axisPlaneInclusion` of its `e₁`- and
`e₂`-coordinates. -/
theorem axisPlaneInclusion_eq_of_apply_zero {v : ℝ³} (hv : v 0 = 0) :
    axisPlaneInclusion ⟨v 1, v 2⟩ = v := by
  ext i
  fin_cases i <;> simp [hv]

/-- `axisPlaneInclusion` is injective. -/
theorem axisPlaneInclusion_injective : Function.Injective axisPlaneInclusion :=
  fun w w' h ↦ Complex.ext
    (by simpa using congrArg (fun v : ℝ³ ↦ v 1) h) (by simpa using congrArg (fun v : ℝ³ ↦ v 2) h)

/-- **The image of `axisPlaneInclusion` is the plane orthogonal to the first axis.** -/
theorem range_axisPlaneInclusion :
    LinearMap.range (axisPlaneInclusion : ℂ →ₗ[ℝ] ℝ³) =
      (ℝ ∙ EuclideanSpace.single (0 : Fin 3) (1 : ℝ))ᗮ := by
  ext v
  rw [LinearMap.mem_range, Submodule.mem_orthogonal_singleton_iff_inner_right,
    EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul, ContinuousLinearMap.coe_coe]
  refine ⟨?_, fun hv ↦ ⟨_, axisPlaneInclusion_eq_of_apply_zero (by simpa using hv)⟩⟩
  rintro ⟨w, rfl⟩
  simp

/-- **A rotation about the first axis turns the plane `⟨e₁, e₂⟩` by its angle**: on the image of
`axisPlaneInclusion` it is multiplication by `axisRotationAngle g`. -/
theorem axisRotation_axisPlaneInclusion (g : axisRotationGroup) (w : ℂ) :
    (g : ℝ³ →L[ℝ] ℝ³) (axisPlaneInclusion w) = axisPlaneInclusion (axisRotationAngle g * w) := by
  ext i
  fin_cases i
  · simp
  · simp [axisRotation_apply_one]
  · simp [axisRotation_apply_two]
    ring

/-! ### The map multiplying the plane `⟨e₁, e₂⟩` by a complex number -/

/-- The map of `ℝ³` that fixes the coordinate `x₀` and multiplies the point `x₁ + i x₂` of the
plane `⟨e₁, e₂⟩` by the complex number `w`. It is a rotation only when `‖w‖ = 1`: then it is the
rotation about the first coordinate axis by `w`, which preserves norms (`TauCeti.norm_axisRotate`).
-/
def axisRotate (w : ℂ) (x : ℝ³) : ℝ³ :=
  !₂[x 0, w.re * x 1 - w.im * x 2, w.im * x 1 + w.re * x 2]

/-- The map `axisRotate w` fixes the coordinate `x₀`. -/
@[simp]
theorem axisRotate_apply_zero (w : ℂ) (x : ℝ³) : axisRotate w x 0 = x 0 := by
  simp [axisRotate]

/-- The coordinate `x₁` of `axisRotate w x` is the real part of `w (x₁ + i x₂)`. -/
@[simp]
theorem axisRotate_apply_one (w : ℂ) (x : ℝ³) :
    axisRotate w x 1 = w.re * x 1 - w.im * x 2 := by
  simp [axisRotate]

/-- The coordinate `x₂` of `axisRotate w x` is the imaginary part of `w (x₁ + i x₂)`. -/
@[simp]
theorem axisRotate_apply_two (w : ℂ) (x : ℝ³) :
    axisRotate w x 2 = w.im * x 1 + w.re * x 2 := by
  simp [axisRotate]

/-- The map `axisRotate 1` is the identity. -/
@[simp]
theorem axisRotate_one (x : ℝ³) : axisRotate 1 x = x := by
  ext i
  fin_cases i <;> simp

/-- The maps `axisRotate w` compose by multiplying their complex numbers. -/
theorem axisRotate_mul (w w' : ℂ) (x : ℝ³) :
    axisRotate (w * w') x = axisRotate w (axisRotate w' x) := by
  ext i
  fin_cases i <;> simp <;> ring

/-- A rotation by a unit complex number preserves the norm. -/
theorem norm_axisRotate {w : ℂ} (hw : ‖w‖ = 1) (x : ℝ³) : ‖axisRotate w x‖ = ‖x‖ := by
  have hw' := Complex.re_sq_add_im_sq_of_mem_sphere (mem_sphere_zero_iff_norm.2 hw)
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    axisRotate_apply_zero, axisRotate_apply_one, axisRotate_apply_two]
  congr 1
  linear_combination (x 1 ^ 2 + x 2 ^ 2) * hw'

/-- The map `axisRotate w` fixes `x` exactly when `w` fixes the point `x₁ + i x₂`. -/
theorem axisRotate_eq_self_iff {w : ℂ} {x : ℝ³} :
    axisRotate w x = x ↔ w * ⟨x 1, x 2⟩ = ⟨x 1, x 2⟩ := by
  rw [Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im]
  constructor
  · intro h
    exact ⟨(axisRotate_apply_one w x).symm.trans congr($h 1),
      by linarith [(axisRotate_apply_two w x).symm.trans congr($h 2)]⟩
  · rintro ⟨h₁, h₂⟩
    ext i
    fin_cases i <;> simp <;> linarith

/-- The map `(w, x) ↦ axisRotate w x` is jointly smooth. -/
theorem contDiff_axisRotate {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : ℂ × ℝ³ ↦ axisRotate p.1 p.2 := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  have hx (j : Fin 3) : ContDiff ℝ n fun p : ℂ × ℝ³ ↦ p.2 j :=
    (contDiff_piLp_apply (p := 2)).comp contDiff_snd
  have hre : ContDiff ℝ n fun p : ℂ × ℝ³ ↦ p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ n fun p : ℂ × ℝ³ ↦ p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  fin_cases i
  · simpa using hx 0
  · simpa using (hre.mul (hx 1)).sub (him.mul (hx 2))
  · simpa using (him.mul (hx 1)).add (hre.mul (hx 2))

/-- The map `axisRotate w` as a continuous real-linear map of `ℝ³`. -/
def axisRotateCLM (w : ℂ) : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := axisRotate w
      map_add' x y := by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' c x := by
        ext i
        fin_cases i <;> simp <;> ring }

/-- The continuous linear map `axisRotateCLM w` is `axisRotate w`. -/
@[simp]
theorem coe_axisRotateCLM (w : ℂ) : ⇑(axisRotateCLM w) = axisRotate w :=
  (rfl)

open _root_.Matrix in
/-- **A rotation about the first axis preserves the triple product** `x ⬝ (a × b)`. -/
theorem dotProduct_cross_axisRotate {w : ℂ} (hw : ‖w‖ = 1) (x a b : ℝ³) :
    dotProduct (WithLp.ofLp (axisRotate w x))
        (crossProduct (WithLp.ofLp (axisRotate w a)) (WithLp.ofLp (axisRotate w b))) =
      dotProduct (WithLp.ofLp x) (crossProduct (WithLp.ofLp a) (WithLp.ofLp b)) := by
  have hw' := Complex.re_sq_add_im_sq_of_mem_sphere (mem_sphere_zero_iff_norm.2 hw)
  simp only [dotProduct, cross_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
    axisRotate_apply_one, axisRotate_apply_two, axisRotate_apply_zero, Fin.sum_univ_three,
    cons_val_zero, cons_val_one, cons_val]
  linear_combination
    (x 0 * (a 1 * b 2 - a 2 * b 1) + x 1 * (a 2 * b 0 - a 0 * b 2) +
      x 2 * (a 0 * b 1 - a 1 * b 0)) * hw'

/-- **A rotation about the first axis is the rotation by its angle**: `g v = axisRotate z v` for
the angle `z = axisRotationAngle g`. -/
theorem axisRotation_apply_eq_axisRotate (g : axisRotationGroup) (v : ℝ³) :
    (g : ℝ³ →L[ℝ] ℝ³) v = axisRotate (axisRotationAngle g) v := by
  ext i
  fin_cases i
  · simp
  · simp [axisRotation_apply_one]
  · simp [axisRotation_apply_two]

/-- **Every unit complex number is the angle of a rotation about the first axis**, namely of
`axisRotate z`. -/
theorem axisRotationAngle_surjective : Function.Surjective axisRotationAngle := by
  intro z
  have hz : ‖(z : ℂ)‖ = 1 := z.norm_coe
  let e : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
    { toFun := axisRotateCLM z
      invFun := axisRotateCLM (z : ℂ)⁻¹
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv x := by simp [← axisRotate_mul]
      right_inv x := by simp [← axisRotate_mul]
      norm_map' x := norm_axisRotate hz x }
  let g : unitary (ℝ³ →L[ℝ] ℝ³) := Unitary.linearIsometryEquiv.symm e
  have hg : (g : ℝ³ →L[ℝ] ℝ³) = axisRotateCLM z := by
    rw [Unitary.coe_symm_linearIsometryEquiv_apply]
    -- The isometry `e` has underlying map `axisRotateCLM z` by construction.
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  have hdet : (axisRotateCLM z).det = 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun _ ℝ).toBasis,
      Matrix.det_fin_three]
    have := Complex.re_sq_add_im_sq_of_mem_sphere (mem_sphere_zero_iff_norm.2 hz)
    simp [LinearMap.toMatrix_apply]
    linarith
  refine ⟨⟨g, mem_axisRotationGroup_iff.2 ⟨?_, hg ▸ hdet⟩⟩, Circle.ext (Complex.ext ?_ ?_)⟩
  · rw [hg]
    ext i
    fin_cases i <;> simp
  · simp [re_axisRotationAngle, hg]
  · simp [im_axisRotationAngle, hg]

end TauCeti

namespace TauCeti

/-- Positive complex rotation in coordinates 1 and 2, fixing the real axis. -/
def axisClutching : Circle →ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  (Matrix.specialUnitaryReindexContinuousMulEquiv ℝ
      (Equiv.swap (0 : Fin 3) 2)).toContinuousMonoidHom.comp
    ⟨SU2.rotationTorusHom, SU2.continuous_rotationTorusHom⟩

end TauCeti

namespace Circle

open Matrix

/-- The matrix of the axial circle action. -/
theorem coe_axisClutching (z : Circle) :
    (TauCeti.axisClutching z : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, 0; 0, (z : ℂ).re, -(z : ℂ).im; 0, (z : ℂ).im, (z : ℂ).re] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.axisClutching, Matrix.reindex_apply, Equiv.swap_apply_def]

/-- The axial action uses multiplication by the circle element in the complex plane. -/
theorem axisClutching_mulVec (z : Circle) (x : Fin 3 → ℝ) :
    (TauCeti.axisClutching z : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x =
      ![x 0, (z : ℂ).re * x 1 - (z : ℂ).im * x 2,
        (z : ℂ).im * x 1 + (z : ℂ).re * x 2] := by
  rw [coe_axisClutching]
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp
  ring

/-- Every point of the real axis is fixed, including the two unit poles. -/
@[simp high]
theorem axisClutching_pole (z : Circle) (r : ℝ) :
    (TauCeti.axisClutching z : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 0 r = Pi.single 0 r := by
  rw [axisClutching_mulVec]
  ext i
  fin_cases i <;> simp

/-- The matrix action agrees with the existing Euclidean axis rotation. -/
theorem axisClutching_eq_axisRotate (z : Circle) (x : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ((TauCeti.axisClutching z : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp) =
      TauCeti.axisRotate (z : ℂ) x := by
  rw [axisClutching_mulVec]
  ext i
  fin_cases i <;>
    simp [TauCeti.axisRotate_apply_zero, TauCeti.axisRotate_apply_one,
      TauCeti.axisRotate_apply_two]

end Circle
