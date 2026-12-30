/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Symplectic.Liouville.Linear.Primitive
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

/-!
# The radial Liouville structure of a symplectic vector space

Let `ω` be a linear symplectic form on a finite-dimensional real vector space `V`, regarded as the
constant symplectic form `TauCeti.SymplecticForm.constSmooth ω` on `V`. Its **radial primitive**
(`TauCeti.SymplecticForm.radialPrimitive`) is the smooth one-form

`λₓ(v) = ω(x, v) / 2`,

the one-form `TauCeti.SymplecticForm.linearPrimitive` of the linear field `x / 2`, with `dλ = ω`
(`TauCeti.SymplecticForm.mextDeriv_radialPrimitive`). Its Liouville field is half the position
field, `ι_Z ω = λ` for `Z(x) = x / 2`
(`TauCeti.SymplecticForm.constSmooth_interior_two_inv_smul`).

## Main definitions

* `TauCeti.SymplecticForm.radialPrimitive`: the one-form `λₓ(v) = ω(x, v) / 2`.

## Main results

* `TauCeti.SymplecticForm.mextDeriv_radialPrimitive`: `dλ = ω`; as smooth forms,
  `TauCeti.SymplecticForm.mextDerivₗ_radialPrimitive`.
* `TauCeti.SymplecticForm.constSmooth_interior_two_inv_smul`: `ι_Z ω = λ` for `Z(x) = x / 2`.
* `TauCeti.SymplecticForm.mpullback_radialPrimitive`: linear symplectic maps preserve `λ`.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.5 (the radial Liouville vector field of a symplectic vector space).
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

/-- The **radial primitive** `λₓ(v) = ω(x, v) / 2` of a linear symplectic form `ω`, as a smooth
one-form on `V`. Its exterior derivative is the constant form `ω`
(`TauCeti.SymplecticForm.mextDeriv_radialPrimitive`). -/
def radialPrimitive : SmoothForm 𝓘(ℝ, V) V ℝ 1 :=
  ω.linearPrimitive ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ V)

/-- The one-form of the linear field `x / 2` is the radial primitive. -/
@[simp]
theorem linearPrimitive_two_inv_smul_id :
    ω.linearPrimitive ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ V) = ω.radialPrimitive :=
  (rfl)

/-- The radial primitive evaluates as `λₓ(v) = ω(x, v) / 2`. -/
@[simp]
theorem radialPrimitive_apply (x : V) (v : TangentSpace 𝓘(ℝ, V) x) :
    ω.radialPrimitive.val x ![v] = 2⁻¹ * ω x v := by
  rw [← linearPrimitive_two_inv_smul_id, linearPrimitive_apply]
  -- `v` lives in `TangentSpace 𝓘(ℝ, V) x`, which blocks `rw`/`simp` with `map_smul₂`.
  exact (LinearMap.map_smul₂ ω.toBilinForm _ x v).trans (smul_eq_mul _ _)

/-- **The radial primitive is a primitive**: `dλ = ω`. -/
@[simp]
theorem mextDeriv_radialPrimitive : mextDeriv ω.radialPrimitive.val = ω.constSmooth.val := by
  rw [← linearPrimitive_two_inv_smul_id]
  exact isLinearLiouvilleField_two_inv_smul_id.mextDeriv_linearPrimitive

/-- **The radial primitive is a primitive**, as smooth forms: `dλ = ω`. -/
@[simp]
theorem mextDerivₗ_radialPrimitive : mextDerivₗ 𝓘(ℝ, V) 1 ω.radialPrimitive = ω.constSmooth :=
  Subtype.ext ((mextDerivₗ_apply (I := 𝓘(ℝ, V)) 1 _).trans ω.mextDeriv_radialPrimitive)

/-- **Linear symplectic maps preserve the radial primitive.** A continuous linear map `R` with
`ω(R v, R w) = ω(v, w)` pulls `λₓ(v) = ω(x, v) / 2` back to itself, since
`λ_{R x}(R v) = ω(R x, R v) / 2 = ω(x, v) / 2`. -/
theorem mpullback_radialPrimitive (R : V →L[ℝ] V) (hR : ∀ v w, ω (R v) (R w) = ω v w) :
    SmoothForm.mpullback R R.contMDiff ω.radialPrimitive = ω.radialPrimitive := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  rw [hv, SmoothForm.mpullback_apply_one, radialPrimitive_apply, radialPrimitive_apply,
    R.mfderiv_eq]
  exact congrArg (2⁻¹ * ·) (hR x (v 0))

/-- The Liouville field of the radial primitive is half the position field:
`ι_Z ω = λ` for `Z(x) = x / 2`. -/
theorem constSmooth_interior_two_inv_smul :
    RoughForm.interior (I := 𝓘(ℝ, V)) (fun x : V ↦ (2⁻¹ : ℝ) • x) ω.constSmooth.val =
      ω.radialPrimitive.val := by
  simpa only [smul_apply, ContinuousLinearMap.id_apply, linearPrimitive_two_inv_smul_id] using
    ω.constSmooth_interior_continuousLinearMap ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ V)

end SymplecticForm

end TauCeti
