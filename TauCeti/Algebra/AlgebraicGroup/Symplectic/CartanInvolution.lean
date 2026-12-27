/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution.Subgroup
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic

/-!
# The Cartan involution of the symplectic group

Inverse transpose `g ↦ (g⁻¹)ᵀ` preserves the symplectic group `Sp₂ₘ`. On `Sp₂ₘ` it is the inner
automorphism given by the matrix `-J`, and over `ℝ` it is a Cartan involution: its twisted real form
is the compact group `Sp₂ₘ(ℂ) ∩ U(2m)`.

## Main definitions

* `TauCeti.Symplectic.inverseTransposeCoordinateIso`: inverse transpose on `Sp₂ₘ`, in coordinates.

## Main results

* `TauCeti.Symplectic.coe_pointsMulEquiv_comp_inverseTransposeCoordinateIso`: its action on points.
* `TauCeti.Symplectic.innerConjugationIso_eq_inverseTransposeCoordinateIso`: it is conjugation by
  `-J`.
* `TauCeti.Symplectic.isCartanInvolution_inverseTransposeCoordinateIso`: over `ℝ` it is a Cartan
  involution.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §§1 and 6.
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
    congrArg φ (GeneralLinear.inverseTransposeQuotientIso_hom_mk _ _ x)))

/-- Conjugation by `-Jₘ` is inverse transpose on symplectic matrices. -/
private theorem mul_mul_inv_eq_inverseTranspose {a g : GL (Fin (m + m)) A}
    (ha : a.val = -JFin m A) (hg : g ∈ GLSymplecticFin m A) :
    a * g * a⁻¹ = Matrix.GeneralLinearGroup.inverseTranspose g := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Units.ext ?_
  have hinv : (g⁻¹.val)ᵀ * g.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_inverseTranspose, ha,
    Matrix.neg_mul, Matrix.mul_neg, neg_inj]
  nth_rw 2 [← GLSymplecticFin.mem_iff'.1 hg]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- **On `Sp₂ₘ`, inner conjugation by `-Jₘ` is inverse transpose**: `J g J⁻¹ = (g⁻¹)ᵀ` for every
symplectic matrix `g`. -/
theorem innerConjugationIso_eq_inverseTransposeCoordinateIso
    {j : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R R)}
    (hj : ((pointsMulEquiv R m (A := R) j : GL (Fin (m + m)) R) :
      Matrix (Fin (m + m)) (Fin (m + m)) R) = -JFin m R) :
    (coordinateHopfAlgebra R m).innerConjugationIso j = inverseTransposeCoordinateIso R m := by
  -- Both coordinate automorphisms are determined by their action on the universal point.
  apply Iso.ext
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  refine (AlgHom.id_comp _).symm.trans (Eq.trans ?_ (AlgHom.id_comp _))
  apply toConv_injective
  apply (pointsMulEquiv R m (A := coordinateHopfAlgebra R m)).injective
  apply Subtype.ext
  rw [coe_pointsMulEquiv_comp_inverseTransposeCoordinateIso,
    CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]
  refine (congrArg (fun x ↦ (pointsMulEquiv R m (A := coordinateHopfAlgebra R m) x).val)
    (HopfAlgebra.comp_pointConjugationAlgHom j
      (toConv (AlgHom.id R (coordinateHopfAlgebra R m))))).trans ?_
  rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  refine mul_mul_inv_eq_inverseTranspose ?_ (Subtype.property _)
  rw [pointsMulEquiv_mapValue, GLSymplecticFin.coe_map]
  ext i k
  rw [Matrix.GeneralLinearGroup.map_apply]
  refine (congrArg _ (congrFun (congrFun hj i) k)).trans ?_
  rw [Matrix.neg_apply, Matrix.neg_apply, map_neg]
  exact congrArg Neg.neg (congrFun (congrFun (JFin_map m
    (algebraMap R (coordinateHopfAlgebra R m))) i) k)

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
  rw [inverseTransposeCoordinateIso,
    GeneralLinear.mem_twistedRealPoints_inverseTransposeQuotientIso_iff,
    ← coe_pointsMulEquiv_toConv, mem_unitarySubgroup_GL_iff_mem_unitaryGroup]

/-- **Inverse transpose is a Cartan involution of `Sp₂ₘ` over `ℝ`**: its twisted real form is the
compact group `Sp₂ₘ(ℂ) ∩ U(2m)`. -/
theorem isCartanInvolution_inverseTransposeCoordinateIso :
    IsCartanInvolution (inverseTransposeCoordinateIso ℝ m) :=
  GeneralLinear.isCartanInvolution_inverseTransposeQuotientIso _ _

end Real

end TauCeti.Symplectic
