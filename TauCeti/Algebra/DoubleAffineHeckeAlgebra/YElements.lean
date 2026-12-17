/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.FinRange
public import TauCeti.Algebra.DoubleAffineHeckeAlgebra.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.ExtendedAffine
import TauCeti.Algebra.BigOperators.Group.List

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

* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.toCyclicBraidData`: the units `T` and `π` as
  generators of the extended affine braid group.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y`: the normalized `Y`-elements.

## Main results

* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_eq_prod`: `Y i` through ordered products of units.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_eq_algebraMap_mul`: `Y i` is `t ^ (i - n)` times
  the element `Y i` of the extended affine braid group.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_zero`,
  `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_last`: the two ends,
  `Y 0 = t ^ (-n) T 0 ⋯ T (n - 1) π⁻¹` and `Y n = π⁻¹ (T 0)⁻¹ ⋯ (T (n - 1))⁻¹`.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.isUnit_Y`: the `Y`-elements are invertible.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_cross`:
  `(T i)⁻¹ Y i (T i)⁻¹ = t⁻¹ Y (i + 1)`.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.commute_T_Y`: `T j` commutes with `Y i` unless
  `j = i - 1` or `j = i`.
* `TauCeti.DoubleAffineHeckeAlgebra.CyclicData.Y_commute`: the `Y`-elements pairwise commute.
* `TauCeti.DoubleAffineHeckeAlgebra.lift_Y`: the universal property `lift d` maps the
  `Y`-elements of the generators to those of `d`.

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
theorem Y_eq_prod (i : Fin (n + 1)) :
    d.Y i = algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) *
      (↑(((List.finRange n).filter fun j => i.val ≤ j.val).map d.T).prod : A) *
      ((d.π⁻¹ : Aˣ) : A) *
      (↑(((List.finRange n).filter fun j => j.val < i.val).map fun j => (d.T j)⁻¹).prod : A) := by
  have hfold (l : List (Fin n)) (f : Fin n → Aˣ) :
      l.foldl (fun a j => a * (f j : A)) 1 = ((l.map f).prod : Aˣ) := by
    rw [List.foldl_mul_eq_mul_prod_map, one_mul, ← Units.coeHom_apply, map_list_prod,
      List.map_map]
    simp only [Function.comp_def, Units.coeHom_apply]
  rw [Y, hfold, hfold]

/-- The image of `σ a ⋯ σ (n - 1)` is the product of the `T j` with `a ≤ j`. -/
private theorem braidHom_prodSigmaIco (a : ℕ) :
    d.toCyclicBraidData.braidHom (BraidGroup.prodSigmaIco a n) =
      (((List.finRange n).filter fun j => a ≤ j.val).map d.T).prod := by
  rw [BraidGroup.prodSigmaIco_eq_prod_filter_finRange, map_list_prod, List.map_map]
  simp [Function.comp_def]

/-- The image of `σ 0 ⋯ σ (b - 1)` under `σ j ↦ (T j)⁻¹` is the product of the `(T j)⁻¹` with
`j < b`. -/
private theorem invBraidHom_prodSigmaIco (b : ℕ) :
    d.toCyclicBraidData.invBraidHom (BraidGroup.prodSigmaIco 0 b) =
      (((List.finRange n).filter fun j => j.val < b).map fun j => (d.T j)⁻¹).prod := by
  rw [BraidGroup.prodSigmaIco_eq_prod_filter_finRange, map_list_prod, List.map_map]
  simp [Function.comp_def]

/-- **The normalized `Y`-elements and the extended affine braid group.** `Y i` is `t ^ (i - n)`
times the element `TauCeti.CyclicBraidData.Y` of the units `T` and `π`. -/
theorem Y_eq_algebraMap_mul (i : Fin (n + 1)) :
    d.Y i = algebraMap k A (↑(t ^ ((i.val : ℤ) - n)) : k) * (d.toCyclicBraidData.Y i : A) := by
  rw [Y_eq_prod, CyclicBraidData.Y_def, braidHom_prodSigmaIco, invBraidHom_prodSigmaIco,
    toCyclicBraidData_π]
  simp only [Units.val_mul, mul_assoc]

/-- The first element `Y 0 = t ^ (-n) T 0 ⋯ T (n - 1) π⁻¹`. -/
theorem Y_zero :
    d.Y 0 = algebraMap k A (↑(t ^ (-(n : ℤ))) : k) * (↑((List.finRange n).map d.T).prod : A) *
      ((d.π⁻¹ : Aˣ) : A) := by
  rw [Y_eq_algebraMap_mul, CyclicBraidData.Y_zero, braidHom_prodSigmaIco]
  simp [mul_assoc]

/-- The last element `Y n = π⁻¹ (T 0)⁻¹ ⋯ (T (n - 1))⁻¹`. -/
theorem Y_last :
    d.Y (Fin.last n) =
      ((d.π⁻¹ : Aˣ) : A) * (↑((List.finRange n).map fun j => (d.T j)⁻¹).prod : A) := by
  rw [Y_eq_algebraMap_mul, CyclicBraidData.Y_last, invBraidHom_prodSigmaIco]
  simp

/-- Every normalized `Y`-element is invertible. -/
theorem isUnit_Y (i : Fin (n + 1)) : IsUnit (d.Y i) := by
  rw [Y_eq_algebraMap_mul]
  exact ((Units.isUnit _).map (algebraMap k A)).mul (Units.isUnit _)

/-! ### The relations -/

/-- **The cross relation for the normalized `Y`-elements.** For `i < n`,
`(T i)⁻¹ Y i (T i)⁻¹ = t⁻¹ Y (i + 1)`. -/
theorem Y_cross (i : Fin n) :
    (((d.T i)⁻¹ : Aˣ) : A) * d.Y i.castSucc * (((d.T i)⁻¹ : Aˣ) : A) =
      algebraMap k A (↑(t⁻¹) : k) * d.Y i.succ := by
  have hc : algebraMap k A (↑(t⁻¹) : k) * algebraMap k A (↑(t ^ (((i + 1 : ℕ) : ℤ) - n)) : k) =
      algebraMap k A (↑(t ^ ((i : ℤ) - n)) : k) := by
    rw [← map_mul, ← Units.val_mul, ← zpow_neg_one, ← zpow_add]
    congr 3
    push_cast
    ring
  have hscalar (x : A) := (Algebra.commute_algebraMap_right
    (↑(t ^ ((i : ℤ) - n)) : k) x).left_comm
  rw [Y_eq_algebraMap_mul, Y_eq_algebraMap_mul, Fin.val_succ, Fin.val_castSucc,
    CyclicBraidData.Y_succ, toCyclicBraidData_T, ← mul_assoc (algebraMap k A (↑(t⁻¹) : k)), hc]
  simp only [Units.val_mul, mul_assoc, hscalar]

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

end TauCeti.DoubleAffineHeckeAlgebra.CyclicData

namespace TauCeti.DoubleAffineHeckeAlgebra

variable {k A : Type*} [CommRing k] [Semiring A] [Algebra k A] {q t : kˣ} {n : ℕ}
  (d : CyclicData k A q t n)

/-- The universal property maps the `Y`-elements of the generators to those of `d`. -/
@[simp]
theorem lift_Y (i : Fin (n + 1)) : lift d ((generators q t n).Y i) = d.Y i := by
  -- `lift d` maps an ordered product of generator units to the product of their images.
  have key (l : List (Fin n)) {f : Fin n → (DoubleAffineHeckeAlgebra k q t n)ˣ}
      {g : Fin n → Aˣ} (h : ∀ j, lift d (f j : DoubleAffineHeckeAlgebra k q t n) = g j) :
      lift d (↑(l.map f).prod) = ↑(l.map g).prod := by
    induction l with
    | nil => simp
    | cons j l ih => simp [map_mul, h, ih]
  rw [CyclicData.Y_eq_prod, CyclicData.Y_eq_prod, map_mul, map_mul, map_mul, AlgHom.commutes,
    key _ (lift_T d), lift_inv_π, key _ (lift_inv_T d)]

end TauCeti.DoubleAffineHeckeAlgebra
