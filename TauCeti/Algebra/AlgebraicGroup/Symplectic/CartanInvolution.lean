/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution.Subgroup
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.PointsIso
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Cartan

/-!
# The Cartan involution of the symplectic group

Inverse transpose `g ↦ (g⁻¹)ᵀ` preserves the symplectic group `Sp₂ₘ`. On `Sp₂ₘ` it is the inner
automorphism given by any symplectic multiple of `J`, for example by `-J`. Over `ℝ` it is a Cartan
involution: its twisted real form is the compact group `Sp₂ₘ(ℂ) ∩ U(2m)`.

## Main definitions

* `TauCeti.Symplectic.inverseTransposeCoordinateIso`: inverse transpose on `Sp₂ₘ`, in coordinates.

## Main results

* `TauCeti.Symplectic.coe_pointsMulEquiv_comp_inverseTransposeCoordinateIso`: its action on points.
* `TauCeti.Symplectic.innerConjugationIso_eq_inverseTransposeCoordinateIso`: it is conjugation by
  every symplectic multiple of `J`.
* `TauCeti.Symplectic.isCartanInvolution_inverseTransposeCoordinateIso`: over `ℝ` it is a Cartan
  involution.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §§1 and 6.

The construction and its proofs follow the case of the special linear group in
`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CartanInvolution`.
-/

public section

open CategoryTheory WithConv Matrix

namespace TauCeti.Symplectic

universe u w

section GeneralRing

variable {R : Type u} [CommRing R] {m : ℕ}

/-- **The symplectic Hopf ideal is stable under inverse transpose**: the inverse transpose of a
symplectic matrix is symplectic. -/
theorem comapOfSurjective_inverseTransposeCoordinateIso_definingHopfIdeal :
    (definingHopfIdeal R m).comapOfSurjective
        (GeneralLinear.inverseTransposeCoordinateIso R (m + m)).hom.hom
        (ConcreteCategory.bijective_of_isIso
          (GeneralLinear.inverseTransposeCoordinateIso R (m + m)).hom).2 =
      definingHopfIdeal R m := by
  rw [GeneralLinear.comapOfSurjective_inverseTransposeCoordinateIso_eq_iff]
  intro A _ _ g hg
  rw [ConstantForm.hopfIdealPointsSubgroup_definingHopfIdeal, ConstantForm.mem_pointsSubgroup_iff,
    JFin_map] at hg ⊢
  have hg' := GLSymplecticFin.mem_iff'.1
    ((GLSymplecticFin m A).inv_mem (GLSymplecticFin.mem_iff.2 hg))
  rwa [Matrix.GeneralLinearGroup.coe_inverseTranspose, Matrix.transpose_transpose]

variable (R m) in
/-- **Inverse transpose on `Sp₂ₘ`.** The coordinate Hopf-algebra automorphism of `Sp₂ₘ` induced by
the inverse-transpose automorphism `g ↦ (g⁻¹)ᵀ` of `GL₂ₘ`. -/
noncomputable def inverseTransposeCoordinateIso :
    coordinateHopfAlgebra R m ≅ coordinateHopfAlgebra R m :=
  GeneralLinear.inverseTransposeQuotientIso (definingHopfIdeal R m)
    comapOfSurjective_inverseTransposeCoordinateIso_definingHopfIdeal

/-- Unfolding `TauCeti.Symplectic.inverseTransposeCoordinateIso`. -/
theorem inverseTransposeCoordinateIso_def :
    inverseTransposeCoordinateIso R m =
      GeneralLinear.inverseTransposeQuotientIso (definingHopfIdeal R m)
        comapOfSurjective_inverseTransposeCoordinateIso_definingHopfIdeal :=
  (rfl)

/-- Inverse transpose on `Sp₂ₘ` is an involution. -/
@[reassoc (attr := simp)]
theorem inverseTransposeCoordinateIso_hom_comp_self :
    (inverseTransposeCoordinateIso R m).hom ≫ (inverseTransposeCoordinateIso R m).hom =
      𝟙 (coordinateHopfAlgebra R m) :=
  inverseTransposeCoordinateIso_def (R := R) (m := m) ▸
    GeneralLinear.inverseTransposeQuotientIso_hom_comp_self _ _

/-- Inverse transpose on `Sp₂ₘ` is its own inverse. -/
@[simp]
theorem inverseTransposeCoordinateIso_symm :
    (inverseTransposeCoordinateIso R m).symm = inverseTransposeCoordinateIso R m :=
  inverseTransposeCoordinateIso_def (R := R) (m := m) ▸
    GeneralLinear.inverseTransposeQuotientIso_symm _ _

/-- Inverse transpose on `Sp₂ₘ` sends the class of a coordinate function of `GL₂ₘ` to the class of
its inverse transpose. -/
@[simp↓]
theorem inverseTransposeCoordinateIso_hom_mk (x : GeneralLinear.coordinateHopfAlgebra R (m + m)) :
    (inverseTransposeCoordinateIso R m).hom.hom
        (Ideal.Quotient.mk (definingHopfIdeal R m).toIdeal x) =
      Ideal.Quotient.mk (definingHopfIdeal R m).toIdeal
        ((GeneralLinear.inverseTransposeCoordinateIso R (m + m)).hom.hom x) := by
  rw [inverseTransposeCoordinateIso_def, GeneralLinear.inverseTransposeQuotientIso_hom_mk]

/-- The inverse of inverse transpose on `Sp₂ₘ` is inverse transpose. -/
@[simp]
theorem inverseTransposeCoordinateIso_inv :
    (inverseTransposeCoordinateIso R m).inv = (inverseTransposeCoordinateIso R m).hom :=
  congrArg Iso.hom (inverseTransposeCoordinateIso_symm (R := R) (m := m))

/-- The inverse of inverse transpose on `Sp₂ₘ` sends the class of a coordinate function of `GL₂ₘ` to
the class of its inverse transpose. -/
@[simp↓]
theorem inverseTransposeCoordinateIso_inv_mk (y : GeneralLinear.coordinateHopfAlgebra R (m + m)) :
    (inverseTransposeCoordinateIso R m).inv.hom
        (Ideal.Quotient.mk (definingHopfIdeal R m).toIdeal y) =
      Ideal.Quotient.mk (definingHopfIdeal R m).toIdeal
        ((GeneralLinear.inverseTransposeCoordinateIso R (m + m)).hom.hom y) := by
  rw [inverseTransposeCoordinateIso_inv, inverseTransposeCoordinateIso_hom_mk]

variable {A : Type w} [CommRing A] [Algebra R A]

/-- The matrix of a point of `Sp₂ₘ` is the matrix of its restriction to `O(GL₂ₘ)`. -/
private theorem coe_pointsMulEquiv_toConv (φ : coordinateHopfAlgebra R m →ₐ[R] A) :
    (pointsMulEquiv R m (A := A) (toConv φ) : GL (Fin (m + m)) A) =
      GeneralLinear.pointsMulEquiv (m + m)
        (toConv (φ.comp (Ideal.Quotient.mkₐ R (definingHopfIdeal R m).toIdeal))) := by
  rw [← pointsMulEquiv_coe, CommHopfAlgCat.quotientPointsHom_apply, ofConv_toConv]
  exact congrArg _ (ofConv_injective (AlgHom.ext fun x ↦
    congrArg φ (CommHopfAlgCat.mkQuotient_apply _ _ x)))

/-- **Inverse transpose on `Sp₂ₘ`, on points.** Precomposing an algebra-valued point of `Sp₂ₘ` with
the inverse-transpose coordinate automorphism replaces its matrix `g` by `(g⁻¹)ᵀ`. -/
@[simp]
theorem coe_pointsMulEquiv_comp_inverseTransposeCoordinateIso
    (φ : coordinateHopfAlgebra R m →ₐ[R] A) :
    (pointsMulEquiv R m (A := A) (toConv (φ.comp ((inverseTransposeCoordinateIso R m).hom.hom :
        coordinateHopfAlgebra R m →ₐ[R] coordinateHopfAlgebra R m))) : GL (Fin (m + m)) A) =
      Matrix.GeneralLinearGroup.inverseTranspose
        (pointsMulEquiv R m (A := A) (toConv φ) : GL (Fin (m + m)) A) := by
  rw [coe_pointsMulEquiv_toConv, coe_pointsMulEquiv_toConv,
    ← GeneralLinear.pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso, ofConv_toConv]
  exact congrArg _ (ofConv_injective (AlgHom.ext fun x ↦
    congrArg φ (inverseTransposeCoordinateIso_hom_mk x)))

/-- **On `Sp₂ₘ`, inner conjugation by a symplectic multiple of `Jₘ` is inverse transpose**:
`J g J⁻¹ = (g⁻¹)ᵀ` for every symplectic matrix `g`. This applies to `Jₘ` and to `-Jₘ`. -/
theorem innerConjugationIso_eq_inverseTransposeCoordinateIso
    {j : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R R)}
    {c : R} (hj : ((pointsMulEquiv R m (A := R) j : GL (Fin (m + m)) R) :
      Matrix (Fin (m + m)) (Fin (m + m)) R) = c • JFin m R) :
    (coordinateHopfAlgebra R m).innerConjugationIso j = inverseTransposeCoordinateIso R m := by
  refine Iso.ext <| CommHopfAlgCat.hom_ext_of_apply_points (fun A ↦ pointsMulEquiv R m (A := A))
    (fun A ↦ (pointsMulEquiv R m (A := A)).injective) fun A x ↦ Subtype.ext ?_
  rw [coe_pointsMulEquiv_comp_inverseTransposeCoordinateIso,
    CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]
  refine (congrArg (fun y ↦ (pointsMulEquiv R m (A := A) y).val)
    (HopfAlgebra.comp_pointConjugationAlgHom j x)).trans ?_
  rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  refine GLSymplecticFin.mul_mul_inv_eq_inverseTranspose (c := algebraMap R A c) ?_
    (Subtype.property _)
  rw [pointsMulEquiv_mapValue, GLSymplecticFin.coe_map, ← JFin_map m (algebraMap R A),
    ← Matrix.map_smul' _ _ _ (map_mul _), ← hj]
  ext i k
  rw [Matrix.GeneralLinearGroup.map_apply, Matrix.map_apply, AlgHom.coe_toRingHom,
    Algebra.ofId_apply]

end GeneralRing

section Real

variable {m : ℕ}

/-- **The twisted real points of inverse transpose on `Sp₂ₘ` are the unitary symplectic
matrices.** -/
theorem mem_twistedRealPoints_inverseTransposeCoordinateIso_iff
    (p : coordinateHopfAlgebra ℝ m →ₐ[ℝ] ℂ) :
    p ∈ twistedRealPoints (inverseTransposeCoordinateIso ℝ m) ↔
      ((pointsMulEquiv ℝ m (A := ℂ) (toConv p) : GL (Fin (m + m)) ℂ) :
        Matrix (Fin (m + m)) (Fin (m + m)) ℂ) ∈ Matrix.unitaryGroup (Fin (m + m)) ℂ := by
  rw [inverseTransposeCoordinateIso_def,
    GeneralLinear.mem_twistedRealPoints_inverseTransposeQuotientIso_iff,
    ← coe_pointsMulEquiv_toConv, mem_unitarySubgroup_GL_iff_mem_unitaryGroup]

/-- **Inverse transpose is a Cartan involution of `Sp₂ₘ` over `ℝ`**: its twisted real form is the
compact group `Sp₂ₘ(ℂ) ∩ U(2m)`. -/
theorem isCartanInvolution_inverseTransposeCoordinateIso :
    IsCartanInvolution (inverseTransposeCoordinateIso ℝ m) :=
  inverseTransposeCoordinateIso_def (R := ℝ) (m := m) ▸
    GeneralLinear.isCartanInvolution_inverseTransposeQuotientIso _ _

end Real

end TauCeti.Symplectic
