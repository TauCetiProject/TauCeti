/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Similitude
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.RingTheory.AdjoinRoot.FaithfullyFlat

/-!
# Similitudes of a quadratic form as scalar multiples of isometries

Let `q` be a quadratic form on `Rⁿ`, over any commutative ring `R`. A unit `s` scales `q` by `s²`,
so for a point `h` of the orthogonal group scheme `O(q)` the pair `(s h, s²)` is a point of the
similitude group scheme `GO(q)` (`TauCeti.QuadraticSimilitude`). A similitude has this form exactly
when its multiplier is a square, so every similitude does after a faithfully flat extension of the
value algebra, adjoining a square root of its multiplier. Nothing is assumed of `q` or of `2`.

## Main definitions

* `TauCeti.QuadraticSimilitude.scalarMulPoints`: the homomorphism `(s, h) ↦ (s h, s²)` on points.

## Main results

* `TauCeti.QuadraticSimilitude.exists_eq_scalarMulPoints`: a similitude with multiplier `s²` is
  `(s h, s²)` for a point `h` of `O(q)`.
* `TauCeti.QuadraticSimilitude.pointsMulEquiv_mapValue_of_eq_scalarMulPoints`: multiplication by
  scalars is natural in the value algebra.
* `TauCeti.QuadraticSimilitude.exists_faithfullyFlat_eq_scalarMulPoints`: every similitude is a
  scalar multiple of an isometry after a faithfully flat extension.

## References

* M.-A. Knus, A. Merkurjev, M. Rost, J.-P. Tignol, *The Book of Involutions* (1998), Chapter III,
  for similitudes and their multipliers.

The construction adapts the one for the similitudes of a constant matrix,
`TauCeti.ConstantFormSimilitude.scalarMulPoints` and
`TauCeti.ConstantFormSimilitude.exists_scalarMulPoints_eq` in
`TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.ScalarIsogeny`, to quadratic forms.
-/

public section

open CategoryTheory Matrix WithConv

namespace TauCeti.QuadraticSimilitude

universe u w

section Points

variable (R : Type u) [CommRing R] (n : ℕ) (q : QuadraticForm R (Fin n → R))
  (A : Type w) [CommRing A] [Algebra R A]

/-- **Multiplication by scalars, on points**: the homomorphism `Aˣ × O(q)(A) → GO(q)(A)`,
`(s, h) ↦ (s h, s²)`. -/
noncomputable def scalarMulPoints :
    Aˣ × QuadraticOrthogonal.pointsSubgroup R n q A →* pointsSubgroup R n q A :=
  (((GeneralLinearGroup.scalar (Fin n)).noncommCoprod
      (QuadraticOrthogonal.pointsSubgroup R n q A).subtype
      fun s h ↦ (commute_iff_eq _ _).mpr (GeneralLinearGroup.scalar_commute s h.val)).prod
    ((powMonoidHom 2).comp (MonoidHom.fst _ _))).codRestrict (pointsSubgroup R n q A) fun p ↦ by
      rw [mem_pointsSubgroup_iff]
      intro x
      rw [MonoidHom.prod_apply, MonoidHom.noncommCoprod_apply, Subgroup.subtype_apply,
        GeneralLinearGroup.coe_scalar_mul, smul_mulVec, QuadraticMap.map_smul,
        (QuadraticOrthogonal.mem_pointsSubgroup_iff _).mp p.2.property, MonoidHom.comp_apply,
        MonoidHom.coe_fst, powMonoidHom_apply, Units.val_pow_eq_pow_val, smul_eq_mul, pow_two]

/-- The similitude attached to `(s, h)` is `(s h, s²)`. -/
@[simp]
theorem coe_scalarMulPoints (p : Aˣ × QuadraticOrthogonal.pointsSubgroup R n q A) :
    (scalarMulPoints R n q A p : GL (Fin n) A × Aˣ) =
      (GeneralLinearGroup.scalar (Fin n) p.1 * p.2, p.1 ^ 2) := by
  rw [scalarMulPoints, MonoidHom.codRestrict_apply, Subtype.coe_mk, MonoidHom.prod_apply,
    MonoidHom.noncommCoprod_apply, Subgroup.subtype_apply, MonoidHom.comp_apply,
    MonoidHom.coe_fst, powMonoidHom_apply]

variable {R n q A}

/-- **A similitude whose multiplier is a square is a scalar multiple of an isometry.** -/
theorem exists_eq_scalarMulPoints {p : pointsSubgroup R n q A} {s : Aˣ}
    (hs : (p : GL (Fin n) A × Aˣ).2 = s ^ 2) :
    ∃ h : QuadraticOrthogonal.pointsSubgroup R n q A, p = scalarMulPoints R n q A (s, h) := by
  have hs' : (↑s⁻¹ * ↑s⁻¹ * ↑(s ^ 2) : A) = 1 := by
    rw [← Units.val_mul, ← Units.val_mul, Units.val_eq_one]
    group
  refine ⟨⟨GeneralLinearGroup.scalar (Fin n) s⁻¹ * (p : GL (Fin n) A × Aˣ).1, ?_⟩,
    Subtype.ext (Prod.ext ?_ ?_)⟩
  · rw [QuadraticOrthogonal.mem_pointsSubgroup_iff]
    intro x
    rw [GeneralLinearGroup.coe_scalar_mul, smul_mulVec, QuadraticMap.map_smul,
      (mem_pointsSubgroup_iff R n q _).mp p.property, hs, smul_eq_mul, ← mul_assoc, hs', one_mul]
  · rw [coe_scalarMulPoints, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  · rw [coe_scalarMulPoints]
    exact hs

variable {B : Type*} [CommRing B] [Algebra R B] {φ : A →ₐ[R] B}
  {p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n q) (CommAlgCat.of R A)}

/-- Multiplication by scalars is natural in the value algebra. -/
theorem pointsMulEquiv_mapValue_of_eq_scalarMulPoints (φ : A →ₐ[R] B) {s : Aˣ}
    {h : HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.coordinateHopfAlgebra R n q)
      (CommAlgCat.of R A)}
    (hp : pointsMulEquiv R n q (A := A) p =
      scalarMulPoints R n q A (s, QuadraticOrthogonal.pointsMulEquiv R n q A h)) :
    pointsMulEquiv R n q (A := B) (AlgHom.mapValue (H := coordinateHopfAlgebra R n q) φ p) =
      scalarMulPoints R n q B (Units.map (φ : A →* B) s, QuadraticOrthogonal.pointsMulEquiv R n q B
        (AlgHom.mapValue (H := QuadraticOrthogonal.coordinateHopfAlgebra R n q) φ h)) := by
  rw [pointsMulEquiv_mapValue, hp]
  apply Subtype.ext
  rw [coe_pointsSubgroupMap, coe_scalarMulPoints, coe_scalarMulPoints,
    QuadraticOrthogonal.coe_pointsMulEquiv_mapValue]
  refine Prod.ext ?_ (map_pow _ _ 2)
  rw [Prod.map_fst, map_mul, GeneralLinearGroup.map_scalar, AlgHom.toRingHom_toMonoidHom]

/-- If the similitude `(g, c)` becomes `(s h, s²)` over `B`, the matrix `g` becomes `s h`. -/
theorem map_fst_pointsMulEquiv_of_eq_scalarMulPoints {s : Bˣ}
    {h : QuadraticOrthogonal.pointsSubgroup R n q B}
    (hp : pointsMulEquiv R n q (A := B) (AlgHom.mapValue (H := coordinateHopfAlgebra R n q) φ p) =
      scalarMulPoints R n q B (s, h)) :
    GeneralLinearGroup.map (φ : A →+* B) (pointsMulEquiv R n q (A := A) p : GL (Fin n) A × Aˣ).1 =
      GeneralLinearGroup.scalar (Fin n) s * (h : GL (Fin n) B) := by
  have hp' := congrArg (fun g : pointsSubgroup R n q B ↦ (g : GL (Fin n) B × Bˣ).1) hp
  rwa [pointsMulEquiv_mapValue, coe_pointsSubgroupMap, coe_scalarMulPoints, Prod.map_fst] at hp'

/-- If the similitude `(g, c)` becomes `(s h, s²)` over `B`, the multiplier `c` becomes `s²`. -/
theorem map_snd_pointsMulEquiv_of_eq_scalarMulPoints {s : Bˣ}
    {h : QuadraticOrthogonal.pointsSubgroup R n q B}
    (hp : pointsMulEquiv R n q (A := B) (AlgHom.mapValue (H := coordinateHopfAlgebra R n q) φ p) =
      scalarMulPoints R n q B (s, h)) :
    Units.map (φ : A →* B) (pointsMulEquiv R n q (A := A) p : GL (Fin n) A × Aˣ).2 = s ^ 2 := by
  have hp' := congrArg (fun g : pointsSubgroup R n q B ↦ (g : GL (Fin n) B × Bˣ).2) hp
  rwa [pointsMulEquiv_mapValue, coe_pointsSubgroupMap, coe_scalarMulPoints, Prod.map_snd] at hp'

variable (p) in
/-- **After a faithfully flat extension, every similitude is a scalar multiple of an isometry.** -/
theorem exists_faithfullyFlat_eq_scalarMulPoints :
    ∃ (B : Type w) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra A B) (_ : IsScalarTower R A B)
      (_ : Module.FaithfullyFlat A B) (s : Bˣ)
      (h : HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.coordinateHopfAlgebra R n q)
        (CommAlgCat.of R B)),
      pointsMulEquiv R n q (A := B) (AlgHom.mapValue (H := coordinateHopfAlgebra R n q)
          (IsScalarTower.toAlgHom R A B) p) =
        scalarMulPoints R n q B (s, QuadraticOrthogonal.pointsMulEquiv R n q B h) := by
  obtain ⟨B, _, _, _, _, r, hr⟩ := exists_faithfullyFlat_finitePresentation_pow_eq
    ((pointsMulEquiv R n q (A := A) p : GL (Fin n) A × Aˣ).2 : A) two_ne_zero
  obtain ⟨s, rfl⟩ := (isUnit_pow_iff two_ne_zero).mp (hr ▸ (Units.isUnit _).map (algebraMap A B))
  let _ : Algebra R B := .compHom B (algebraMap R A)
  have : IsScalarTower R A B := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨h, hh⟩ := exists_eq_scalarMulPoints (s := s)
    (p := pointsMulEquiv R n q (A := B) (AlgHom.mapValue (H := coordinateHopfAlgebra R n q)
      (IsScalarTower.toAlgHom R A B) p)) (by
        rw [pointsMulEquiv_mapValue, coe_pointsSubgroupMap, Prod.map_snd,
          ← AlgHom.toRingHom_toMonoidHom, IsScalarTower.coe_toAlgHom]
        exact Units.ext hr.symm)
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, s,
    (QuadraticOrthogonal.pointsMulEquiv R n q B).symm h, by rw [MulEquiv.apply_symm_apply, hh]⟩

end Points

end TauCeti.QuadraticSimilitude
