/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DoubleAffineHeckeAlgebra.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.ExtendedAffine
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.Group.Units.Basic

/-!
# The commuting `Y`-elements of the type-A double affine Hecke algebra

Let `d` be a family of units `X 0, …, X n`, `T 0, …, T (n - 1)` and `π` of a `k`-algebra `A`
satisfying the relations of the cyclic presentation of the double affine Hecke algebra of
`GL (n + 1)` (`TauCeti.DoubleAffineHeckeAlgebra.CyclicData`). With `ω = π⁻¹`, the normalized
`Y`-elements of `d` are
`Y i = t ^ (i - n) T i ⋯ T (n - 1) ω (T 0)⁻¹ ⋯ (T (i - 1))⁻¹` for `0 ≤ i ≤ n`.

The units `T` and `π` satisfy the relations of the extended affine braid group of `GL (n + 1)`, so
they form a `TauCeti.CyclicBraidData` in the group `Aˣ`, and `Y i` is `t ^ (i - n)` times its
element `TauCeti.CyclicBraidData.Y`. The cross relation, the distant commutations and the pairwise
commutation of the `Y i` follow from those of the extended affine braid group. They use neither the
quadratic relations nor any relation involving the `X`'s. For `n = 0` there is a single element
`Y 0 = ω`.

## Main definitions

* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.toCyclicBraidData`: the images `T` and `π`
  of the extended affine braid generators in `Aˣ`.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y`: the normalized `Y`-elements.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.unitY`: the same elements as units.

## Main results

* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_eq_algebraMap_mul_prod_mul_inv_mul_prod`:
  `Y i` through ordered products of units.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_eq_algebraMap_mul`: `Y i` is `t ^ (i - n)` times
  the Cherednik element of these data, coerced from `Aˣ` to `A`.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_zero`,
  `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_last`: the two ends,
  `Y 0 = t ^ (-n) T 0 ⋯ T (n - 1) π⁻¹` and `Y n = π⁻¹ (T 0)⁻¹ ⋯ (T (n - 1))⁻¹`.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.isUnit_Y`: the `Y`-elements are invertible.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_cross`:
  `(T i)⁻¹ Y i (T i)⁻¹ = t⁻¹ Y (i + 1)`.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.commute_T_Y`: `T j` commutes with `Y i` unless
  `j + 1 = i` or `j = i`.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_commute`: the `Y`-elements pairwise commute.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.commute_unitY`,
  `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.unitY_cross`,
  `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.commute_T_unitY`: the same relations for the units.
* `TauCeti.DoubleAffineHeckeAlgebra.lift_Y`: the universal property `lift d` maps the
  `Y`-elements of the generators to those of `d`, with integral powers in
  `TauCeti.DoubleAffineHeckeAlgebra.lift_zpow_unitY`.
* `TauCeti.DoubleAffineHeckeAlgebra.hom_ext_X_zero_Y_zero`: a map out of the algebra is determined
  by its values on `X 0`, `Y 0` and the finite Hecke generators.

## References

* I. G. Macdonald, *Affine Hecke algebras and orthogonal polynomials*, Cambridge Tracts in
  Mathematics 157, Cambridge University Press, 2003, §§3.4–3.5, §§4.6–4.7.
-/

public section

noncomputable section

namespace TauCeti.DoubleAffineHeckeAlgebra.CyclicData

variable {k A : Type*} [CommRing k] [Semiring A] [Algebra k A] {q t : kˣ} {n : ℕ}

/-- The normalized `Y`-element
`Y i = t ^ (i - n) T i ⋯ T (n - 1) π⁻¹ (T 0)⁻¹ ⋯ (T (i - 1))⁻¹`, with increasing products. -/
def Y (d : CyclicData k A q t n) (i : Fin (n + 1)) : A :=
  algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) *
    ((List.finRange n).filter (fun j => i.val ≤ j.val)).foldl
      (fun a j => a * (d.T j : A)) 1 * ((d.π⁻¹ : Aˣ) : A) *
    ((List.finRange n).filter (fun j => j.val < i.val)).foldl
      (fun a j => a * (((d.T j)⁻¹ : Aˣ) : A)) 1

/-- The defining formula of `CyclicData.Y`. -/
theorem Y_def (d : CyclicData k A q t n) (i : Fin (n + 1)) :
    d.Y i = algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) *
      ((List.finRange n).filter (fun j => i.val ≤ j.val)).foldl
        (fun a j => a * (d.T j : A)) 1 * ((d.π⁻¹ : Aˣ) : A) *
      ((List.finRange n).filter (fun j => j.val < i.val)).foldl
        (fun a j => a * (((d.T j)⁻¹ : Aˣ) : A)) 1 := (rfl)

variable (d : CyclicData k A q t n)

/-! ### The extended affine braid group -/

/-- The units `T` and `π` satisfy the relations of the extended affine braid group of
`GL (n + 1)`. -/
def toCyclicBraidData : CyclicBraidData Aˣ n where
  T := d.T
  comm i j h := d.distant i j h
  braid := d.braid
  π := d.π
  cyclic i j h := mul_inv_eq_iff_eq_mul.2 (d.cyclic_T i j h)
  wrap i j hi hj := mul_inv_eq_iff_eq_mul.2 (d.wrap_T i j hi hj)

/-- The braid generators of `CyclicData.toCyclicBraidData` are the units `T`. -/
@[simp]
theorem toCyclicBraidData_T : d.toCyclicBraidData.T = d.T := (rfl)

/-- The rotation of `CyclicData.toCyclicBraidData` is `π`. -/
@[simp]
theorem toCyclicBraidData_π : d.toCyclicBraidData.π = d.π := (rfl)

/-! ### Product formulas -/

/-- Express `Y i` using ordered products of units on either side of `π⁻¹`. -/
theorem Y_eq_algebraMap_mul_prod_mul_inv_mul_prod (i : Fin (n + 1)) :
    d.Y i = algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) *
      (↑(((List.finRange n).filter fun j => i.val ≤ j.val).map d.T).prod : A) *
      ((d.π⁻¹ : Aˣ) : A) *
      (↑(((List.finRange n).filter fun j => j.val < i.val).map fun j => (d.T j)⁻¹).prod : A) := by
  rw [Y, Units.val_list_prod_map, Units.val_list_prod_map, List.prod_eq_foldl, List.prod_eq_foldl,
    List.foldl_map, List.foldl_map]

/-- **The normalized `Y`-elements and the extended affine braid group.** `Y i` is `t ^ (i - n)`
times the element `TauCeti.CyclicBraidData.Y` of the units `T` and `π`. -/
theorem Y_eq_algebraMap_mul (i : Fin (n + 1)) :
    d.Y i = algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) * (d.toCyclicBraidData.Y i : A) := by
  rw [Y_eq_algebraMap_mul_prod_mul_inv_mul_prod, CyclicBraidData.Y_def,
    CyclicBraidData.braidHom_prodSigmaIco, CyclicBraidData.invBraidHom_prodSigmaIco,
    toCyclicBraidData_T, toCyclicBraidData_π]
  simp only [Units.val_mul, mul_assoc]

/-- The first element `Y 0 = t ^ (-n) T 0 ⋯ T (n - 1) π⁻¹`. -/
theorem Y_zero :
    d.Y 0 = algebraMap k A (↑(t ^ (-(n : ℤ))) : k) * (↑((List.finRange n).map d.T).prod : A) *
      ((d.π⁻¹ : Aˣ) : A) := by
  rw [Y_eq_algebraMap_mul, CyclicBraidData.Y_zero, CyclicBraidData.braidHom_prodSigmaIco]
  simp [mul_assoc]

/-- The last element `Y n = π⁻¹ (T 0)⁻¹ ⋯ (T (n - 1))⁻¹`. -/
theorem Y_last :
    d.Y (Fin.last n) =
      ((d.π⁻¹ : Aˣ) : A) * (↑((List.finRange n).map fun j => (d.T j)⁻¹).prod : A) := by
  rw [Y_eq_algebraMap_mul, CyclicBraidData.Y_last, CyclicBraidData.invBraidHom_prodSigmaIco]
  simp

/-- The normalized `Y`-element as a unit, with inverse available for negative powers. -/
def unitY (i : Fin (n + 1)) : Aˣ :=
  Units.map (algebraMap k A : k →* A) (t ^ ((i.val : ℤ) - n)) * d.toCyclicBraidData.Y i

/-- The defining formula of `CyclicData.unitY`. -/
theorem unitY_def (i : Fin (n + 1)) :
    d.unitY i = Units.map (algebraMap k A : k →* A) (t ^ ((i.val : ℤ) - n)) *
      d.toCyclicBraidData.Y i := (rfl)

/-- The value of the unit `unitY i` is `Y i`. -/
@[simp]
theorem val_unitY (i : Fin (n + 1)) : (d.unitY i : A) = d.Y i := by
  rw [Y_eq_algebraMap_mul, unitY_def, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass]

/-- Every normalized `Y`-element is invertible. -/
theorem isUnit_Y (i : Fin (n + 1)) : IsUnit (d.Y i) :=
  ⟨d.unitY i, d.val_unitY i⟩

/-! ### The relations -/

/-- **The cross relation for the normalized `Y`-elements.** For `i < n`,
`(T i)⁻¹ Y i (T i)⁻¹ = t⁻¹ Y (i + 1)`. -/
theorem Y_cross (i : Fin n) :
    (((d.T i)⁻¹ : Aˣ) : A) * d.Y i.castSucc * (((d.T i)⁻¹ : Aˣ) : A) =
      algebraMap k A (↑(t⁻¹) : k) * d.Y i.succ := by
  have hexp : (i : ℤ) - n = -1 + (((i + 1 : ℕ) : ℤ) - n) := by
    push_cast
    ring
  have hc : algebraMap k A (↑(t⁻¹) : k) * algebraMap k A (↑(t ^ (((i + 1 : ℕ) : ℤ) - n)) : k) =
      algebraMap k A (↑(t ^ ((i : ℤ) - n)) : k) := by
    rw [hexp, zpow_add, zpow_neg_one, Units.val_mul, map_mul]
  have hscalar (x : A) := (Algebra.commute_algebraMap_right
    (↑(t ^ ((i : ℤ) - n)) : k) x).left_comm
  rw [Y_eq_algebraMap_mul, Y_eq_algebraMap_mul, Fin.val_succ, Fin.val_castSucc,
    ← mul_assoc (algebraMap k A (↑(t⁻¹) : k)), hc]
  simp only [CyclicBraidData.Y_succ, toCyclicBraidData_T, Units.val_mul, mul_assoc, hscalar]

/-- **Distant commutation.** `T j` commutes with `Y i` unless `j + 1 = i` or `j = i`. -/
theorem commute_T_Y {i : Fin (n + 1)} {j : Fin n} (h1 : j.castSucc ≠ i) (h2 : j.succ ≠ i) :
    Commute (d.T j : A) (d.Y i) := by
  have h := d.toCyclicBraidData.commute_T_Y (i := i) (j := j) (by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega)
  rw [toCyclicBraidData_T] at h
  rw [Y_eq_algebraMap_mul]
  exact (Algebra.commute_algebraMap_right _ _).mul_right h.units_val

/-- **The `Y`-elements commute.** -/
theorem Y_commute (i j : Fin (n + 1)) : d.Y i * d.Y j = d.Y j * d.Y i := by
  have h := (d.toCyclicBraidData.commute_Y i j).units_val
  rw [Y_eq_algebraMap_mul, Y_eq_algebraMap_mul]
  have hc (r : k) (x : A) : Commute (algebraMap k A r) x := Algebra.commute_algebraMap_left r x
  exact ((hc _ _).mul_left ((hc _ _).symm.mul_right h)).eq

/-- **The `Y`-elements commute**, as units. -/
theorem commute_unitY (i j : Fin (n + 1)) : Commute (d.unitY i) (d.unitY j) :=
  Commute.units_val_iff.mp (by rw [val_unitY, val_unitY]; exact d.Y_commute i j)

/-- **The cross relation for the normalized `Y`-elements**, as units:
`(T i)⁻¹ Y i (T i)⁻¹ = t⁻¹ Y (i + 1)`. -/
theorem unitY_cross (i : Fin n) :
    (d.T i)⁻¹ * d.unitY i.castSucc * (d.T i)⁻¹ =
      Units.map (algebraMap k A : k →* A) t⁻¹ * d.unitY i.succ :=
  Units.ext (by simpa using d.Y_cross i)

/-- **Distant commutation**, as units: `T j` commutes with `Y i` unless `j + 1 = i` or
`j = i`. -/
theorem commute_T_unitY {i : Fin (n + 1)} {j : Fin n} (h1 : j.castSucc ≠ i) (h2 : j.succ ≠ i) :
    Commute (d.T j) (d.unitY i) :=
  Commute.units_val_iff.mp (by rw [val_unitY]; exact d.commute_T_Y h1 h2)

end TauCeti.DoubleAffineHeckeAlgebra.CyclicData

namespace TauCeti.DoubleAffineHeckeAlgebra

variable {k A : Type*} [CommRing k] [Semiring A] [Algebra k A] {q t : kˣ} {n : ℕ}
  (d : CyclicData k A q t n)

/-- The universal property maps the `Y`-elements of the generators to those of `d`. -/
@[simp]
theorem lift_Y (i : Fin (n + 1)) : lift d ((generators q t n).Y i) = d.Y i := by
  rw [CyclicData.Y_eq_algebraMap_mul_prod_mul_inv_mul_prod,
    CyclicData.Y_eq_algebraMap_mul_prod_mul_inv_mul_prod,
    map_mul, map_mul, map_mul, AlgHom.commutes, lift_inv_π]
  simp only [Units.val_list_prod_map, map_list_prod, List.map_map, Function.comp_def, lift_T,
    lift_inv_T]

/-- The universal property maps integral powers of the `Y`-elements of the generators to those
of `d`. -/
@[simp]
theorem lift_zpow_unitY (i : Fin (n + 1)) (m : ℤ) :
    lift d ↑((generators q t n).unitY i ^ m) = ↑(d.unitY i ^ m) :=
  Units.map_val_zpow (by rw [CyclicData.val_unitY, CyclicData.val_unitY, lift_Y]) m

/-- The universal property maps the inverse `Y`-elements of the generators to those of `d`. -/
@[simp]
theorem lift_inv_unitY (i : Fin (n + 1)) :
    lift d ↑((generators q t n).unitY i)⁻¹ = ↑(d.unitY i)⁻¹ := by
  simpa only [zpow_neg_one] using lift_zpow_unitY d i (-1)

/-- An algebra map out of the double affine Hecke algebra is determined by its values on the
finite Hecke generators and on the two elements `X 0` and `Y 0`. -/
theorem hom_ext_X_zero_Y_zero {F G : DoubleAffineHeckeAlgebra k q t n →ₐ[k] A}
    (hX : F ((generators q t n).X 0) = G ((generators q t n).X 0))
    (hY : F ((generators q t n).Y 0) = G ((generators q t n).Y 0))
    (hT : ∀ i, F ((generators q t n).T i) = G ((generators q t n).T i)) : F = G := by
  apply hom_ext _ hT
  · let P := Units.map (algebraMap k (DoubleAffineHeckeAlgebra k q t n) : k →* _) (t ^ (-(n : ℤ))) *
      ((List.finRange n).map (generators q t n).T).prod
    have hP : F ↑P = G ↑P := by
      simp only [P, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, map_mul, AlgHom.commutes,
        Units.val_list_prod_map, map_list_prod, List.map_map, Function.comp_def, hT]
    have hY' : (generators q t n).Y 0 = ↑P * ↑(generators q t n).π⁻¹ := by
      rw [CyclicData.Y_zero]
      simp [P]
    rw [hY', map_mul, map_mul, hP] at hY
    have hinv := (P.isUnit.map G).mul_left_cancel hY
    have := Units.map_val_zpow (g := F) (v := Units.map (G : _ →* A) (generators q t n).π⁻¹)
      (by simpa using hinv) (-1)
    simpa using this
  · intro i
    induction i using Fin.induction with
    | zero => exact hX
    | succ i ih =>
      apply (t.isUnit.map (algebraMap k A)).mul_left_cancel
      have h (E : DoubleAffineHeckeAlgebra k q t n →ₐ[k] A) :=
        congrArg E ((generators q t n).cross i)
      simp only [map_mul, AlgHom.commutes] at h
      rw [← h, ← h, hT, ih]

end TauCeti.DoubleAffineHeckeAlgebra
