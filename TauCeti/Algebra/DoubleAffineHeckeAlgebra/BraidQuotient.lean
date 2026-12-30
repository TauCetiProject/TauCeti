/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.RingQuot
public import TauCeti.Algebra.DoubleAffineHeckeAlgebra.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.DoubleAffine
import TauCeti.Algebra.Group.Units.Basic

/-!
# The double affine Hecke algebra as a braid group algebra quotient

`braidQuotientEquiv` identifies the cyclic GL algebra with a quotient of the group algebra
of `TauCeti.DoubleAffineBraidExtension`. We specialize the wrap generator to `q⁻¹` and
impose the Hecke polynomial on `v Uᵢ`, where `Uᵢ` is the group crossing. The central
crossing factor therefore specializes to `v⁻² t`.

* Take `v = 1` for the integral presentation with arbitrary units `q, t`.
* Take `t = v²` to kill the extra central generator, recovering the ordinary double affine
  braid quotient with `Uᵢ Xᵢ Uᵢ = Xᵢ₊₁` and `Tᵢ = v Uᵢ` as in I. G. Macdonald,
  *Affine Hecke Algebras and Orthogonal Polynomials*, §§3.4–3.5, 4.7.

The maps use the universal properties of `PresentedGroup`, `MonoidAlgebra`, `RingQuot`
and `TauCeti.DoubleAffineHeckeAlgebra.lift`. The Laurent coordinates and rotation are
preserved in both directions, including the single-coordinate quantum torus.
-/

public section

noncomputable section

namespace TauCeti.DoubleAffineHeckeAlgebra

open DoubleAffineBraidExtension (Letter gen Relations rescale)
open DoubleAffineBraidExtension.Letter

variable {k A : Type*} [CommRing k] [Semiring A] [Algebra k A] {q t : kˣ} {n : ℕ}

namespace CyclicData

variable (d : CyclicData k A q t n) (v : kˣ)

private def assignment : Letter n → Aˣ
  | Letter.X i => d.X i
  | Letter.T i => d.T i
  | rot => d.π
  | Z => Units.map (algebraMap k A).toMonoidHom q⁻¹
  | S => Units.map (algebraMap k A).toMonoidHom t

private theorem assignment_relations : Relations d.assignment where
  central_Z _ := Commute.units_val_iff.mp (Algebra.commute_algebraMap_left _ _)
  central_S _ := Commute.units_val_iff.mp (Algebra.commute_algebraMap_left _ _)
  commute_X := d.commute_X
  braid := d.braid
  distant := d.distant
  cross i := by
    apply Units.ext
    simp only [assignment, Units.val_mul, Units.coe_map, RingHom.coe_toMonoidHom, d.cross]
  cross_distant := d.cross_distant
  cyclic_X := d.cyclic_X
  wrap_X := by
    apply Units.ext
    simp only [assignment, Units.val_mul, Units.coe_map, RingHom.coe_toMonoidHom, d.wrap_X]
  cyclic_T := d.cyclic_T
  wrap_T := d.wrap_T

/-- The braid representation associated to cyclic data, sending crossings to `v⁻¹ Tᵢ`. -/
def braidHom : DoubleAffineBraidExtension n →* Aˣ :=
  DoubleAffineBraidExtension.lift (d.assignment_relations.rescale_of_commute
    (Units.map (algebraMap k A).toMonoidHom v⁻¹) fun _ ↦
      Commute.units_val_iff.mp (Algebra.commute_algebraMap_left _ _))

private theorem braidHom_gen (a : Letter n) :
    d.braidHom v (gen a) = rescale (Units.map (algebraMap k A).toMonoidHom v⁻¹) d.assignment a := by
  rw [braidHom, DoubleAffineBraidExtension.lift_gen]

/-- The Laurent coordinates are unchanged. -/
@[simp]
theorem braidHom_X (i : Fin (n + 1)) : d.braidHom v (gen (Letter.X i)) = d.X i := by
  simp only [braidHom_gen, DoubleAffineBraidExtension.rescale_X, assignment]

/-- The normalization on a finite crossing. -/
@[simp]
theorem braidHom_T (i : Fin n) :
    d.braidHom v (gen (Letter.T i)) = Units.map (algebraMap k A).toMonoidHom v⁻¹ * d.T i := by
  simp only [braidHom_gen, DoubleAffineBraidExtension.rescale_T, assignment]

/-- The rotation is unchanged. -/
@[simp]
theorem braidHom_rot : d.braidHom v (gen rot) = d.π := by
  simp only [braidHom_gen, DoubleAffineBraidExtension.rescale_rot, assignment]

/-- The wrap acts by `q⁻¹`. -/
@[simp]
theorem braidHom_Z : d.braidHom v (gen Z) = Units.map (algebraMap k A).toMonoidHom q⁻¹ := by
  simp only [braidHom_gen, DoubleAffineBraidExtension.rescale_Z, assignment]

/-- The central crossing factor acts by `v⁻² t`, hence trivially for `t = v²`. -/
@[simp]
theorem braidHom_S :
    d.braidHom v (gen S) = Units.map (algebraMap k A).toMonoidHom (v⁻¹ ^ 2 * t) := by
  simp only [braidHom_gen, DoubleAffineBraidExtension.rescale_S, assignment, map_mul, map_pow]

end CyclicData

variable (q t : kˣ) (n : ℕ) (v : kˣ)

open MonoidAlgebra (of)

/-- The two central specializations and the Hecke relation on the scaled crossing. -/
inductive BraidRel : MonoidAlgebra k (DoubleAffineBraidExtension n) →
    MonoidAlgebra k (DoubleAffineBraidExtension n) → Prop
  /-- Specialize the central translation. -/
  | wrap : BraidRel (of k _ (gen Z)) (algebraMap k _ (↑q⁻¹ : k))
  /-- Specialize the extra central factor. -/
  | crossing : BraidRel (of k _ (gen S)) (algebraMap k _ (↑(v⁻¹ ^ 2 * t) : k))
  /-- Impose `(v Uᵢ - t)(v Uᵢ + 1) = 0`. -/
  | quadratic (i : Fin n) :
      BraidRel ((algebraMap k _ v * of k _ (gen (T i))) ^ 2)
        (algebraMap k _ ((t : k) - 1) * (algebraMap k _ v * of k _ (gen (T i))) +
          algebraMap k _ t)

/-- The specialized Hecke quotient of the extended braid group algebra. -/
abbrev BraidQuotient := RingQuot (BraidRel q t n v)

/-- The unit in the Hecke quotient represented by a braid letter. -/
def braidUnit (a : Letter n) : (BraidQuotient q t n v)ˣ :=
  ((RingQuot.mkAlgHom k (BraidRel q t n v)).toMonoidHom.comp
    (of k _)).toHomUnits (gen a)

/-- The underlying value of a braid generator is its monomial class. -/
theorem val_braidUnit (a : Letter n) :
    ↑(braidUnit q t n v a) = RingQuot.mkAlgHom k (BraidRel q t n v) (of k _ (gen a)) := by
  simp only [braidUnit, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, RingHom.coe_toMonoidHom,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- The quotient retains the group relations. -/
theorem braidUnit_relations : Relations (braidUnit q t n v) :=
  (DoubleAffineBraidExtension.relations n).map
    ((RingQuot.mkAlgHom k (BraidRel q t n v)).toMonoidHom.comp (of k _)).toHomUnits

/-- The wrap parameter in the quotient. -/
@[simp]
theorem braidUnit_Z :
    braidUnit q t n v Z = Units.map (algebraMap k (BraidQuotient q t n v)).toMonoidHom q⁻¹ := by
  apply Units.ext
  rw [val_braidUnit, RingQuot.mkAlgHom_rel k (.wrap), AlgHom.commutes]
  simp

/-- The crossing parameter in the quotient. -/
@[simp]
theorem braidUnit_S :
    braidUnit q t n v S =
      Units.map (algebraMap k (BraidQuotient q t n v)).toMonoidHom (v⁻¹ ^ 2 * t) := by
  apply Units.ext
  rw [val_braidUnit, RingQuot.mkAlgHom_rel k (.crossing), AlgHom.commutes]
  simp

/-- The finite Hecke relation in the cyclic normalization. -/
theorem braidUnit_quadratic (i : Fin n) :
    (algebraMap k _ v * (braidUnit q t n v (T i) : BraidQuotient q t n v)) ^ 2 =
      algebraMap k _ ((t : k) - 1) * (algebraMap k _ v * ↑(braidUnit q t n v (T i))) +
        algebraMap k _ t := by
  simpa only [val_braidUnit, map_pow, map_mul, map_add, AlgHom.commutes] using
    RingQuot.mkAlgHom_rel k (s := BraidRel q t n v) (.quadratic i)

local notation "B" => BraidQuotient q t n v
local notation "H" => DoubleAffineHeckeAlgebra k q t n
local notation "U" => braidUnit q t n v
local notation "D" => generators q t n

private theorem scaled_relations :
    Relations (rescale (Units.map (algebraMap k B).toMonoidHom v) U) :=
  (braidUnit_relations q t n v).rescale_of_commute _ fun _ ↦
    Commute.units_val_iff.mp (Algebra.commute_algebraMap_left _ _)

open DoubleAffineBraidExtension (rescale_X rescale_T rescale_S rescale_Z rescale_rot)

private def quotientData : CyclicData k B q t n :=
  let w := Units.map (algebraMap k B).toMonoidHom v
  let f := rescale w U
  have h : Relations f := scaled_relations q t n v
  have hs : f S = Units.map (algebraMap k B).toMonoidHom t := by
    simp only [f, w, rescale_S, braidUnit_S, ← map_pow, ← map_mul, inv_pow, mul_inv_cancel_left]
  have hz : f Z = Units.map (algebraMap k B).toMonoidHom q⁻¹ := by
    simp only [f, rescale_Z, braidUnit_Z]
  { X := fun i ↦ f (X i)
    T := fun i ↦ f (T i)
    π := f rot
    commute_X := h.commute_X
    quadratic i := by
      simpa only [f, w, rescale_T, Units.val_mul, Units.coe_map, RingHom.coe_toMonoidHom,
        pow_two] using braidUnit_quadratic q t n v i
    braid := h.braid
    distant := h.distant
    cross i := by
      simpa only [hs, Units.val_mul, Units.coe_map, RingHom.coe_toMonoidHom] using
        congrArg Units.val (h.cross i)
    cross_distant := h.cross_distant
    cyclic_X := h.cyclic_X
    wrap_X := by
      simpa only [hz, Units.val_mul, Units.coe_map, RingHom.coe_toMonoidHom] using
        congrArg Units.val h.wrap_X
    cyclic_T := h.cyclic_T
    wrap_T := h.wrap_T }

private def evalBraid : MonoidAlgebra k (DoubleAffineBraidExtension n) →ₐ[k] H :=
  MonoidAlgebra.lift k H _ ((Units.coeHom H).comp ((D).braidHom v))

private theorem evalBraid_gen (a : Letter n) :
    evalBraid q t n v (of k _ (gen a)) = ↑((D).braidHom v (gen a)) := by
  rw [evalBraid, MonoidAlgebra.lift_of, MonoidHom.comp_apply, Units.coeHom_apply]

private theorem evalBraid_rel ⦃x y⦄ (h : BraidRel q t n v x y) :
    evalBraid q t n v x = evalBraid q t n v y := by
  cases h
  case wrap => simp only [evalBraid_gen, CyclicData.braidHom_Z, Units.coe_map,
    RingHom.coe_toMonoidHom, AlgHom.commutes]
  case crossing => simp only [evalBraid_gen, CyclicData.braidHom_S, Units.coe_map,
    RingHom.coe_toMonoidHom, AlgHom.commutes]
  case quadratic i =>
    simp only [map_pow, map_mul, map_add, AlgHom.commutes, evalBraid_gen, CyclicData.braidHom_T,
      Units.val_mul, Units.coe_map, RingHom.coe_toMonoidHom]
    rw [← mul_assoc, map_mul_eq_one _ v.mul_inv, one_mul, pow_two, (D).quadratic]

private def fromBraid : B →ₐ[k] H :=
  RingQuot.liftAlgHom k ⟨evalBraid q t n v, evalBraid_rel q t n v⟩

private theorem fromBraid_unit (a : Letter n) :
    fromBraid q t n v ((U) a) = ↑((D).braidHom v (gen a)) := by
  rw [fromBraid, val_braidUnit, RingQuot.liftAlgHom_mkAlgHom_apply, evalBraid_gen]

private theorem lift_quotientData_X (i : Fin (n + 1)) :
    lift (quotientData q t n v) ((D).X i) = (U) (X i) := by
  rw [lift_X]
  simp only [quotientData, rescale_X]

private theorem lift_quotientData_T (i : Fin n) :
    lift (quotientData q t n v) ((D).T i) = algebraMap k B v * ↑((U) (T i)) := by
  rw [lift_T]
  simp only [quotientData, rescale_T, Units.val_mul, Units.coe_map, RingHom.coe_toMonoidHom]

private theorem lift_quotientData_rot :
    lift (quotientData q t n v) (D).π = (U) rot := by
  rw [lift_π]
  simp only [quotientData, rescale_rot]

variable {q t n v} in
/-- Maps out of the braid quotient are determined by their values on the Laurent
coordinates, finite crossings and rotation. The two central values are forced. -/
@[ext high]
theorem braidQuotient_hom_ext {F G : B →ₐ[k] A}
    (hX : ∀ i, F ((U) (X i)) = G ((U) (X i)))
    (hT : ∀ i, F ((U) (T i)) = G ((U) (T i)))
    (hπ : F ((U) rot) = G ((U) rot)) : F = G := by
  have h (a : Letter n) : F ((U) a) = G ((U) a) := by
    cases a
    case X i => exact hX i
    case T i => exact hT i
    case rot => exact hπ
    case Z => simp
    case S => simp
  apply RingQuot.ringQuot_ext' k
  apply (MonoidAlgebra.lift k A _).symm.injective
  apply DoubleAffineBraidExtension.hom_ext
  intro a
  simpa only [val_braidUnit, MonoidAlgebra.lift_symm_apply, AlgHom.comp_apply,
    MonoidAlgebra.of_apply] using h a

private theorem fromBraid_comp_lift :
    (fromBraid q t n v).comp (lift (quotientData q t n v)) = AlgHom.id k H := by
  apply hom_ext
  · intro i
    simp only [AlgHom.comp_apply, lift_quotientData_X, fromBraid_unit, CyclicData.braidHom_X,
      AlgHom.id_apply]
  · intro i
    simp only [AlgHom.comp_apply, lift_quotientData_T, map_mul, AlgHom.commutes,
      fromBraid_unit, CyclicData.braidHom_T, Units.val_mul, Units.coe_map,
      RingHom.coe_toMonoidHom, AlgHom.id_apply]
    rw [← mul_assoc, map_mul_eq_one _ v.mul_inv, one_mul]
  · simp only [AlgHom.comp_apply, lift_quotientData_rot, fromBraid_unit, CyclicData.braidHom_rot,
      AlgHom.id_apply]

private theorem lift_comp_fromBraid :
    (lift (quotientData q t n v)).comp (fromBraid q t n v) = AlgHom.id k B := by
  apply braidQuotient_hom_ext
  · intro i
    simp only [AlgHom.comp_apply, fromBraid_unit, CyclicData.braidHom_X, lift_quotientData_X,
      AlgHom.id_apply]
  · intro i
    simp only [AlgHom.comp_apply, fromBraid_unit, CyclicData.braidHom_T, Units.val_mul,
      Units.coe_map, RingHom.coe_toMonoidHom, map_mul, AlgHom.commutes, lift_quotientData_T,
      AlgHom.id_apply]
    rw [← mul_assoc, map_mul_eq_one _ v.inv_mul, one_mul]
  · simp only [AlgHom.comp_apply, fromBraid_unit, CyclicData.braidHom_rot, lift_quotientData_rot,
      AlgHom.id_apply]

/-- The braid quotient and the cyclic GL double affine Hecke algebra are isomorphic.
The map fixes Laurent coordinates and rotation and sends a crossing to `v⁻¹ Tᵢ`. -/
def braidQuotientEquiv : B ≃ₐ[k] H :=
  AlgEquiv.ofAlgHom (fromBraid q t n v) (lift (quotientData q t n v))
    (fromBraid_comp_lift q t n v) (lift_comp_fromBraid q t n v)

/-- On braid generators the equivalence is the representation of the canonical cyclic data. -/
@[simp]
theorem braidQuotientEquiv_braidUnit (a : Letter n) :
    braidQuotientEquiv q t n v ((U) a) = ↑((D).braidHom v (gen a)) := by
  rw [braidQuotientEquiv, AlgEquiv.ofAlgHom_apply, fromBraid_unit]

/-- The inverse takes Laurent coordinates to the corresponding braid classes. -/
@[simp]
theorem braidQuotientEquiv_symm_X (i : Fin (n + 1)) :
    (braidQuotientEquiv q t n v).symm ((D).X i) = (U) (X i) := by
  rw [braidQuotientEquiv, AlgEquiv.ofAlgHom_symm_apply, lift_quotientData_X]

/-- The inverse takes a Hecke generator to the scaled braid crossing. -/
@[simp]
theorem braidQuotientEquiv_symm_T (i : Fin n) :
    (braidQuotientEquiv q t n v).symm ((D).T i) = algebraMap k B v * ↑((U) (T i)) := by
  rw [braidQuotientEquiv, AlgEquiv.ofAlgHom_symm_apply, lift_quotientData_T]

/-- The inverse preserves rotation. -/
@[simp]
theorem braidQuotientEquiv_symm_π :
    (braidQuotientEquiv q t n v).symm (D).π = (U) rot := by
  rw [braidQuotientEquiv, AlgEquiv.ofAlgHom_symm_apply, lift_quotientData_rot]

/-- Integral powers of braid letters act by the corresponding powers of the representation. -/
@[simp]
theorem braidQuotientEquiv_zpow_braidUnit (a : Letter n) (m : ℤ) :
    braidQuotientEquiv q t n v ↑((U) a ^ m) = ↑((D).braidHom v (gen a) ^ m) :=
  Units.map_val_zpow (braidQuotientEquiv_braidUnit q t n v a) m

/-- Inverse braid letters act by the inverse units of the representation. -/
@[simp]
theorem braidQuotientEquiv_inv_braidUnit (a : Letter n) :
    braidQuotientEquiv q t n v ↑((U) a)⁻¹ = ↑((D).braidHom v (gen a))⁻¹ := by
  simpa only [zpow_neg_one] using braidQuotientEquiv_zpow_braidUnit q t n v a (-1)

/-- The inverse equivalence preserves integral powers of Laurent coordinates. -/
@[simp]
theorem braidQuotientEquiv_symm_zpow_X (i : Fin (n + 1)) (m : ℤ) :
    (braidQuotientEquiv q t n v).symm ↑((D).X i ^ m) = ↑((U) (X i) ^ m) :=
  Units.map_val_zpow (braidQuotientEquiv_symm_X q t n v i) m

/-- Integral powers of a Hecke generator correspond to powers of the scaled crossing. -/
@[simp]
theorem braidQuotientEquiv_symm_zpow_T (i : Fin n) (m : ℤ) :
    (braidQuotientEquiv q t n v).symm ↑((D).T i ^ m) =
      ↑((Units.map (algebraMap k B).toMonoidHom v * (U) (T i)) ^ m) := by
  apply Units.map_val_zpow
  rw [braidQuotientEquiv_symm_T, Units.val_mul, Units.coe_map, RingHom.coe_toMonoidHom]

/-- The inverse equivalence preserves integral powers of the rotation. -/
@[simp]
theorem braidQuotientEquiv_symm_zpow_π (m : ℤ) :
    (braidQuotientEquiv q t n v).symm ↑((D).π ^ m) = ↑((U) rot ^ m) :=
  Units.map_val_zpow (braidQuotientEquiv_symm_π q t n v) m

/-- The inverse equivalence preserves inverse Laurent coordinates. -/
@[simp]
theorem braidQuotientEquiv_symm_inv_X (i : Fin (n + 1)) :
    (braidQuotientEquiv q t n v).symm ↑((D).X i)⁻¹ = ↑((U) (X i))⁻¹ := by
  simpa only [zpow_neg_one] using braidQuotientEquiv_symm_zpow_X q t n v i (-1)

/-- The inverse Hecke generator corresponds to the inverse crossing scaled by `v⁻¹`. -/
@[simp]
theorem braidQuotientEquiv_symm_inv_T (i : Fin n) :
    (braidQuotientEquiv q t n v).symm ↑((D).T i)⁻¹ =
      ↑((U) (T i))⁻¹ * algebraMap k B (↑v⁻¹ : k) := by
  simpa only [zpow_neg_one, mul_inv_rev, ← map_inv, Units.val_mul, Units.coe_map,
    RingHom.coe_toMonoidHom] using braidQuotientEquiv_symm_zpow_T q t n v i (-1)

/-- The inverse equivalence preserves the inverse rotation. -/
@[simp]
theorem braidQuotientEquiv_symm_inv_π :
    (braidQuotientEquiv q t n v).symm ↑(D).π⁻¹ = ↑((U) rot)⁻¹ := by
  simpa only [zpow_neg_one] using braidQuotientEquiv_symm_zpow_π q t n v (-1)

/-- At the square parameter the unscaled crossings obey the ordinary braid
Bernstein relation, with no central factor. -/
theorem braidUnit_cross_sq (i : Fin n) :
    braidUnit q (v ^ 2) n v (T i) * braidUnit q (v ^ 2) n v (X i.castSucc) *
      braidUnit q (v ^ 2) n v (T i) = braidUnit q (v ^ 2) n v (X i.succ) := by
  rw [(braidUnit_relations q (v ^ 2) n v).cross, braidUnit_S, inv_pow, inv_mul_cancel,
    map_one, one_mul]

end TauCeti.DoubleAffineHeckeAlgebra
