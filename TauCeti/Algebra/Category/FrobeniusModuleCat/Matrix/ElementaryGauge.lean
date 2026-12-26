/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Category
public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Elementary rational gauges for matrix difference systems

The diagonal gauge with entry `(X - a)^m` at coordinate `i` acts by
`G(qX) A G(X)⁻¹`. For fixed `i` and `a` these transformations compose by adding
exponents. Their determinant multiplier is `((qX - a)/(X - a))^m`.

## Main results

* `TauCeti.RatFunc.elementaryGaugeTransform_elementaryGaugeTransform` adds exponents.
* `TauCeti.RatFunc.det_elementaryGaugeTransform` computes the determinant.
* `TauCeti.RatFunc.elementaryGaugeTransforms_eq_gauge_matrix` gives the single product gauge.
* `TauCeti.RatFunc.elementaryGaugeTransforms_perm` shows that finite compositions do
  not depend on the ordering. Negating the exponents inverts the composition.
-/

public noncomputable section

open Matrix TauCeti Matrix.GeneralLinearGroup

namespace TauCeti.RatFunc

open _root_.Polynomial

variable {K : Type*} [Field K] {n : ℕ} (i : Fin n) (q : Kˣ) (a : K) (m : ℤ)
  (A : GL (Fin n) (RatFunc K))

local notation "D" => Matrix.GeneralLinearGroup.diagonal

local notation "U" => polyUnit (_root_.Polynomial.X - _root_.Polynomial.C a)
  (_root_.Polynomial.X_sub_C_ne_zero a)

/-- The gauge transform `G(qX) A G(X)⁻¹` of `A`, where `G` is diagonal with `(X - a)^m`
in coordinate `i` and ones elsewhere. -/
def elementaryGaugeTransform : GL (Fin n) (RatFunc K) :=
  (MatrixDifferenceSystem.gauge
    (σ := (rescale q).toRingHom) ⟨n, A⟩ (D (Pi.mulSingle i (U ^ m)))).matrix

/-- The elementary transform is the matrix of the diagonal gauge on the difference system. -/
theorem elementaryGaugeTransform_eq_gauge_matrix :
    elementaryGaugeTransform i q a m A =
      (MatrixDifferenceSystem.gauge
        (σ := (rescale q).toRingHom) ⟨n, A⟩ (D (Pi.mulSingle i (U ^ m)))).matrix := by rfl

/-- The elementary transform is `G(qX) * A * G(X)⁻¹`, where the two diagonal matrices
have entries `(qX - a)^m` and `(X - a)^m` at `i` and ones elsewhere. -/
theorem elementaryGaugeTransform_eq_diagGL_mul_mul_inv :
    elementaryGaugeTransform i q a m A =
      D (Pi.mulSingle i (Units.map (rescale q : RatFunc K →* RatFunc K) (U ^ m))) * A *
        (D (Pi.mulSingle i (U ^ m)))⁻¹ := by
  rw [elementaryGaugeTransform_eq_gauge_matrix, MatrixDifferenceSystem.gauge_matrix,
    RingHom.unitsMap_mapMatrix_diagGL]
  -- Both coercions to monoid homomorphisms evaluate by applying the same algebra equivalence.
  have h : ((rescale q).toRingHom : RatFunc K →* RatFunc K) =
      (rescale q : RatFunc K →* RatFunc K) :=
    MonoidHom.ext fun _ ↦ rfl
  let f := Units.map (rescale q : RatFunc K →* RatFunc K)
  rw [h, ← Pi.mulSingle_op (fun _ : Fin n ↦ f) (fun _ ↦ map_one f)]
  -- The diagonal entries reduce to the pointwise map on units on both sides.
  rfl

@[simp] theorem elementaryGaugeTransform_zero : elementaryGaugeTransform i q a 0 A = A := by
  simp [elementaryGaugeTransform_eq_diagGL_mul_mul_inv]

/-- Successive transformations at the same coordinate and point add their exponents. -/
@[simp] theorem elementaryGaugeTransform_elementaryGaugeTransform (m' : ℤ) :
    elementaryGaugeTransform i q a m (elementaryGaugeTransform i q a m' A) =
      elementaryGaugeTransform i q a (m + m') A := by
  simp only [elementaryGaugeTransform_eq_diagGL_mul_mul_inv, _root_.zpow_add, map_mul,
    Pi.mulSingle_mul, _root_.mul_inv_rev, mul_assoc]

/-- The determinant acquires the factor `((qX - a)/(X - a))^m`. -/
theorem det_elementaryGaugeTransform :
    (elementaryGaugeTransform i q a m A).val.det =
      ((_root_.RatFunc.C (q : K) * _root_.RatFunc.X - _root_.RatFunc.C a) /
        (_root_.RatFunc.X - _root_.RatFunc.C a)) ^ m * A.val.det := by
  rw [elementaryGaugeTransform_eq_diagGL_mul_mul_inv, ← val_det_apply, map_mul, map_mul,
    map_inv, det_diagGL_mulSingle, det_diagGL_mulSingle, div_zpow]
  simp [Units.coe_map, coe_polyUnit, _root_.RatFunc.algebraMap_X, _root_.RatFunc.algebraMap_C,
    div_eq_mul_inv, val_det_apply]
  ring

/-- Elementary diagonal transformations commute, even if the coordinates or points
coincide. The two rescalings may be different. -/
theorem elementaryGaugeTransform_commute (j : Fin n) (r : Kˣ) (b : K) (l : ℤ) :
    Function.Commute (elementaryGaugeTransform i q a m) (elementaryGaugeTransform j r b l) := by
  intro B
  have hc (x y : Fin n → (RatFunc K)ˣ) : Commute (D x) (D y) := (Commute.all x y).map D
  simp only [elementaryGaugeTransform_eq_diagGL_mul_mul_inv]
  rw [← mul_assoc, ← mul_assoc, (hc _ _).inv_left.inv_right.right_comm,
    ← mul_assoc, ← mul_assoc, (hc _ _).eq]

section List

variable {ι : Type*} (i : ι → Fin n) (q : Kˣ) (a : ι → K) (m : ι → ℤ) (l : List ι)
  (A : GL (Fin n) (RatFunc K))

/-- Apply the indexed elementary gauges, with the rightmost transformation acting first.
Indices may occur repeatedly. -/
def elementaryGaugeTransforms : GL (Fin n) (RatFunc K) :=
  l.foldr (fun j ↦ elementaryGaugeTransform (i j) q (a j) (m j)) A

@[simp] theorem elementaryGaugeTransforms_nil :
    elementaryGaugeTransforms i q a m [] A = A := by rfl

@[simp] theorem elementaryGaugeTransforms_cons (j : ι) :
    elementaryGaugeTransforms i q a m (j :: l) A =
      elementaryGaugeTransform (i j) q (a j) (m j) (elementaryGaugeTransforms i q a m l A) := by rfl

@[simp] theorem elementaryGaugeTransforms_append (l' : List ι) :
    elementaryGaugeTransforms i q a m (l ++ l') A =
      elementaryGaugeTransforms i q a m l (elementaryGaugeTransforms i q a m l' A) := by
  exact List.foldr_append

local notation "V(" j ")" => polyUnit (_root_.Polynomial.X - _root_.Polynomial.C (a j))
  (_root_.Polynomial.X_sub_C_ne_zero (a j))

/-- The composite is a single gauge by the product of the elementary diagonal frames. -/
theorem elementaryGaugeTransforms_eq_gauge_matrix :
    elementaryGaugeTransforms i q a m l A =
      (MatrixDifferenceSystem.gauge (σ := (rescale q).toRingHom) ⟨n, A⟩
        (D (l.map fun j ↦ Pi.mulSingle (i j) (V(j) ^ m j)).prod)).matrix := by
  let G := fun s : List ι ↦ D (s.map fun j ↦ Pi.mulSingle (i j) (V(j) ^ m j)).prod
  let σ := Units.map ((rescale q).toRingHom.mapMatrix (m := Fin n) :
    Matrix (Fin n) (Fin n) (RatFunc K) →* Matrix (Fin n) (Fin n) (RatFunc K))
  rw [MatrixDifferenceSystem.gauge_matrix]
  -- Gauging preserves the size, so all products are in the same general linear group.
  change _ = σ (G l) * A * (G l)⁻¹
  induction l with
  | nil => simp [G]
  | cons j l ih =>
    rw [elementaryGaugeTransforms_cons, ih, elementaryGaugeTransform_eq_gauge_matrix,
      MatrixDifferenceSystem.gauge_matrix]
    let g := D (Pi.mulSingle (i j) (V(j) ^ m j))
    -- Read the matrix of the tail gauge at the unchanged size `n`.
    change σ g * (σ (G l) * A * (G l)⁻¹) * g⁻¹ = _
    have he : G (j :: l) = g * G l := by
      simp only [G, g, List.map_cons, List.prod_cons, map_mul]
    rw [he, map_mul, _root_.mul_inv_rev]
    simp only [mul_assoc]

/-- In the product gauge, rescale each diagonal factor on the left and divide by
the unscaled product on the right. -/
theorem elementaryGaugeTransforms_eq_diagGL_mul_mul_inv :
    elementaryGaugeTransforms i q a m l A =
      D (l.map fun j ↦ Pi.mulSingle (i j)
        (Units.map (rescale q : RatFunc K →* RatFunc K) (V(j) ^ m j))).prod * A *
        (D (l.map fun j ↦ Pi.mulSingle (i j) (V(j) ^ m j)).prod)⁻¹ := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [elementaryGaugeTransforms_cons, elementaryGaugeTransform_eq_diagGL_mul_mul_inv,
      ih, List.map_cons, List.prod_cons, map_mul, _root_.mul_inv_rev, mul_assoc]

/-- The order of the modifications is immaterial, without any separation assumption. -/
theorem elementaryGaugeTransforms_perm {l l' : List ι} (h : l.Perm l') :
    elementaryGaugeTransforms i q a m l A = elementaryGaugeTransforms i q a m l' A := by
  let f := fun j ↦ elementaryGaugeTransform (i j) q (a j) (m j)
  let _ : LeftCommutative f := ⟨fun _ _ B ↦ elementaryGaugeTransform_commute _ _ _ _ _ _ _ _ B⟩
  exact h.foldr_eq (f := f) A

@[simp] theorem elementaryGaugeTransforms_zero :
    elementaryGaugeTransforms i q a 0 l A = A := by
  induction l <;> simp [*]

/-- An elementary transformation commutes with any finite composition of elementary gauges. -/
theorem elementaryGaugeTransforms_commute (j : Fin n) (r : Kˣ) (b : K) (e : ℤ) :
    Function.Commute (elementaryGaugeTransforms i q a m l) (elementaryGaugeTransform j r b e) := by
  intro B
  unfold elementaryGaugeTransforms
  exact List.foldr_hom _ fun _ _ ↦ elementaryGaugeTransform_commute ..

/-- Right division by a diagonal frame commutes with the finite transformation.
This transports the divided-column regularity test for another modification. -/
theorem elementaryGaugeTransforms_mul_diagGL_inv (d : Fin n → (RatFunc K)ˣ) :
    elementaryGaugeTransforms i q a m l (A * (D d)⁻¹) =
      elementaryGaugeTransforms i q a m l A * (D d)⁻¹ := by
  rw [elementaryGaugeTransforms_eq_diagGL_mul_mul_inv,
    elementaryGaugeTransforms_eq_diagGL_mul_mul_inv, ← mul_assoc]
  exact ((Commute.all d _).map D).inv_left.inv_right.right_comm _

/-- Composing finite modifications adds the exponents at each index, even with repetitions. -/
theorem elementaryGaugeTransforms_add (m' : ι → ℤ) :
    elementaryGaugeTransforms i q a (m + m') l A =
      elementaryGaugeTransforms i q a m l (elementaryGaugeTransforms i q a m' l A) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [elementaryGaugeTransforms_cons, Pi.add_apply, ih]
    rw [elementaryGaugeTransforms_commute, elementaryGaugeTransform_elementaryGaugeTransform]

/-- Negating the exponents undoes the entire list, without reordering it. -/
@[simp] theorem elementaryGaugeTransforms_neg_elementaryGaugeTransforms :
    elementaryGaugeTransforms i q a (-m) l (elementaryGaugeTransforms i q a m l A) = A := by
  rw [← elementaryGaugeTransforms_add, neg_add_cancel, elementaryGaugeTransforms_zero]

@[simp] theorem elementaryGaugeTransforms_elementaryGaugeTransforms_neg :
    elementaryGaugeTransforms i q a m l (elementaryGaugeTransforms i q a (-m) l A) = A := by
  rw [← elementaryGaugeTransforms_add, add_neg_cancel, elementaryGaugeTransforms_zero]

/-- The determinant multiplier is the product of the elementary multipliers. -/
theorem det_elementaryGaugeTransforms :
    (elementaryGaugeTransforms i q a m l A).val.det =
      (l.map fun j ↦ ((_root_.RatFunc.C (q : K) * _root_.RatFunc.X - _root_.RatFunc.C (a j)) /
        (_root_.RatFunc.X - _root_.RatFunc.C (a j))) ^ m j).prod * A.val.det := by
  induction l with
  | nil => simp
  | cons j l ih => simp [det_elementaryGaugeTransform, ih, mul_assoc]

end List

end TauCeti.RatFunc
