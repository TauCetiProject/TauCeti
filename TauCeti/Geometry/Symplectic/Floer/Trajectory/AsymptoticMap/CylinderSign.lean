/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.AsymptoticMap.Orientation
public import TauCeti.LinearAlgebra.Determinant.Sign

/-!
# The sign of a rigid Floer cylinder of index zero

Let `D_u : W^{1,p}(ℝ × S¹) → Lᵖ(ℝ × S¹)` be the linearized Floer operator along a map `u` of the
cylinder with fixed asymptotics, for Floer data `(J, K_s, K_t)` that may depend on `s`, as for a
continuation cylinder. When `D_u` is bijective, a solution `u` of the Floer equation is isolated,
and the determinant line of `D_u` is the determinant line of the zero spaces, which is the line of
scalars. So it has a canonical orientation, that of the scalar `1`. The **sign** of `u`, for a
continuous orientation `o` of the operators along all maps with the same ends, is `1` if `o` agrees
with the canonical orientation at `u`, and `-1` if it does not
(`TauCeti.SymplecticForm.AsymptoticMap.cylinderSign`). It is the sign `Module.Ray.detLineSign` of
the orientation `o u`, as an integer unit.

This is the counterpart, for cylinders of index zero, of the sign
`TauCeti.SymplecticForm.AsymptoticMap.floerSign` of a Floer trajectory of index one, where the
kernel of `D_u` is spanned by the infinitesimal translation.

## Main definitions

* `TauCeti.SymplecticForm.AsymptoticMap.cylinderSign o v`: the sign of the map `v`.

## Main results

* `TauCeti.SymplecticForm.AsymptoticMap.coe_cylinderSign`: for bijective `D_u` the sign is the sign
  of the orientation of the determinant line.
* `TauCeti.SymplecticForm.AsymptoticMap.cylinderSign_neg`: for bijective `D_u` the opposite
  orientation gives the opposite sign.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on continuation maps.
-/

public section

noncomputable section

open Function
open scoped ENNReal

namespace TauCeti.SymplecticForm.AsymptoticMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {H₀ H₁ : ℝ → V → ℝ} {x₀ x₁ : ℝ → V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {u : AsymptoticMap ω H₀ H₁ x₀ x₁}

open Classical in
/-- The **sign** of a map `v` of the cylinder for a continuous orientation `o` of the linearized
Floer operators of the data `(J, K_s, K_t)`: `1` if `v` is an asymptotic map at which `o` has sign
`1`, that is, `D_v` is bijective and `o` is the orientation of the scalar `1`, and `-1` otherwise.
It is meant for maps with bijective `D_v`; for other maps it takes the junk value `-1`. -/
def cylinderSign (o : CylinderOrientation ω J Ks Kt H₀ H₁ x₀ x₁ p) (v : ℝ × ℝ → V) : ℤˣ :=
  if ∃ u : AsymptoticMap ω H₀ H₁ x₀ x₁, ⇑u = v ∧ Module.Ray.detLineSign (o u) = 1 then 1 else -1

/-- The sign of an asymptotic map is `1` exactly when the orientation of its determinant line has
sign `1`. -/
theorem cylinderSign_eq_one_iff (o : CylinderOrientation ω J Ks Kt H₀ H₁ x₀ x₁ p) :
    cylinderSign o u = 1 ↔ Module.Ray.detLineSign (o u) = 1 := by
  classical
  rw [cylinderSign, ite_eq_left_iff]
  refine ⟨fun h ↦ ?_, fun h h' ↦ (h' ⟨u, rfl, h⟩).elim⟩
  obtain ⟨u', hu, ho⟩ := not_not.1 fun hne ↦ absurd (h hne) (by decide)
  exact DFunLike.coe_injective hu ▸ ho

/-- **The sign is the sign of the orientation of the determinant line**, if the linearized operator
is bijective. -/
theorem coe_cylinderSign (o : CylinderOrientation ω J Ks Kt H₀ H₁ x₀ x₁ p)
    (h : Bijective (ω.floerSobolevOperator p
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u)) :
    ((cylinderSign o u : ℤˣ) : ℤ) = (Module.Ray.detLineSign (o u) : ℤ) := by
  have h0 : Module.Ray.detLineSign (o u) ≠ 0 := fun h0 ↦
    (Module.Ray.detLineSign_eq_zero_iff _).1 h0 h
  have hiff := cylinderSign_eq_one_iff (u := u) o
  generalize Module.Ray.detLineSign (o u) = s at *
  rcases Int.units_eq_one_or (cylinderSign o u) with hs | hs <;> rw [hs] at hiff ⊢ <;>
    revert s <;> decide

/-- The opposite orientation gives the opposite sign to a map with bijective linearized
operator. -/
theorem cylinderSign_neg (o : CylinderOrientation ω J Ks Kt H₀ H₁ x₀ x₁ p)
    (h : Bijective (ω.floerSobolevOperator p
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u)) :
    cylinderSign (-o) u = -cylinderSign o u := by
  refine Units.ext ?_
  rw [Units.val_neg, coe_cylinderSign (-o) h, coe_cylinderSign o h,
    DetLineFamilyOrientation.neg_apply, Module.Ray.detLineSign_neg]
  exact SignType.coe_neg _

end TauCeti.SymplecticForm.AsymptoticMap
