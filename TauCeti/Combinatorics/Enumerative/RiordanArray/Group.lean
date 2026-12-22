/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Combinatorics.Enumerative.RiordanArray.Basic
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic

/-!
# The Riordan group

Let `R` be a commutative ring. The pairs `(d, h)` of power series over `R` with `d(0)` a unit,
`h(0) = 0` and `h'(0)` a unit form the *Riordan group*, with product
`(d, h) (e, g) = (d · e(h), g(h))`. It is defined here as the semidirect product of the units of
`R⟦X⟧` by the opposite of the composition group `TauCeti.FormalCoordinate R`, which acts by
substitution. The opposite appears because the product of formal coordinates `φ * ψ` is the
composite `φ(ψ)`. The map to the Riordan arrays is injective and turns the group law into the
product of lower triangular matrices.

## Main definitions

* `TauCeti.riordanAction R`: the action of formal coordinates on the units of `R⟦X⟧` by
  substitution.
* `TauCeti.RiordanGroup R`: the Riordan group, with the components `TauCeti.RiordanGroup.d` and
  `TauCeti.RiordanGroup.h` and the constructor `TauCeti.RiordanGroup.mk`.
* `TauCeti.RiordanGroup.toMatrix`: the Riordan array of an element.
* `TauCeti.RiordanGroup.appellSubgroup`, `TauCeti.RiordanGroup.lagrangeSubgroup`,
  `TauCeti.RiordanGroup.bellSubgroup`: the subgroups of the elements `(d, t)`, `(1, h)` and
  `(d, t d)`.
* `TauCeti.RiordanGroup.appellEquiv`: the isomorphism `u ↦ (u, t)` from the units of `R⟦X⟧` to the
  Appell subgroup.
* `TauCeti.RiordanGroup.lagrangeHom`: the injective homomorphism `h ↦ (1, r)` from the formal
  coordinates, where `r` is the compositional inverse of `h`.

## Main results

* `TauCeti.RiordanGroup.d_mul`, `TauCeti.RiordanGroup.h_mul`: the product law.
* `TauCeti.RiordanGroup.h_inv`, `TauCeti.RiordanGroup.d_inv_mul_subst`: the inverse of `(d, h)` is
  `(1 / d(r), r)`, where `r` is the compositional inverse of `h`.
* `TauCeti.RiordanGroup.toMatrix_mul`, `TauCeti.RiordanGroup.toMatrix_one`,
  `TauCeti.RiordanGroup.toMatrix_injective`: the faithful matrix representation.
* `TauCeti.RiordanGroup.submatrix_toMatrix_mul`: the upper left `N × N` blocks multiply as the
  elements do.
* `TauCeti.RiordanGroup.range_lagrangeHom`: `lagrangeHom` maps onto the Lagrange subgroup.
* `TauCeti.RiordanGroup.exists_mem_appellSubgroup_mul_mem_lagrangeSubgroup`,
  `TauCeti.RiordanGroup.exists_mem_appellSubgroup_mul_mem_bellSubgroup`: every element is the
  product of an Appell element and a Lagrange element, and of an Appell element and a Bell element.

## References

* L. Shapiro, R. Sprugnoli, P. Barry, G.-S. Cheon, T.-X. He, D. Merlini, W. Wang,
  *The Riordan Group and Applications*, Springer, 2022, Sections 3.2 and 3.3.

The definitions and most proofs are adapted from B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), file `COMB/RiordanArray/Basic.lean`.
-/

public section

open PowerSeries Finset

namespace TauCeti

/-- The action of the opposite of the group of formal coordinates on the units of `R⟦X⟧` by
substitution: `h` acts by `d ↦ d(h)`. -/
noncomputable def riordanAction (R : Type*) [CommRing R] :
    (FormalCoordinate R)ᵐᵒᵖ →* MulAut R⟦X⟧ˣ where
  toFun h := Units.mapEquiv h.unop.substAlgEquiv.toMulEquiv
  map_one' := by
    ext u
    simp
  map_mul' h g := by
    ext u
    simp [FormalCoordinate.subst_subst]

/-- The Riordan action is substitution. -/
@[simp]
theorem val_riordanAction_apply {R : Type*} [CommRing R] (h : (FormalCoordinate R)ᵐᵒᵖ)
    (u : R⟦X⟧ˣ) : (riordanAction R h u : R⟦X⟧) = (u : R⟦X⟧).subst h.unop.toPowerSeries :=
  h.unop.substAlgEquiv_apply u

/-- The **Riordan group** over `R` (Shapiro et al., Theorem 3.2): the pairs `(d, h)` with `d(0)` a
unit, `h(0) = 0` and `h'(0)` a unit, with the product `(d, h) (e, g) = (d · e(h), g(h))`. It is the
semidirect product of the units of `R⟦X⟧` by the opposite of the group of formal coordinates. -/
abbrev RiordanGroup (R : Type*) [CommRing R] :=
  R⟦X⟧ˣ ⋊[riordanAction R] (FormalCoordinate R)ᵐᵒᵖ

namespace RiordanGroup

variable {R : Type*} [CommRing R]

/-! ### Components -/

/-- The first component `d` of `(d, h)`. -/
def d (x : RiordanGroup R) : R⟦X⟧ :=
  x.left

/-- The second component `h` of `(d, h)`. -/
def h (x : RiordanGroup R) : R⟦X⟧ :=
  x.right.unop.toPowerSeries

/-- The first component is the factor in the units of `R⟦X⟧`. -/
theorem d_def (x : RiordanGroup R) : x.d = x.left :=
  (rfl)

/-- The second component is the series of the formal coordinate. -/
theorem h_def (x : RiordanGroup R) : x.h = x.right.unop.toPowerSeries :=
  (rfl)

/-- The element `(d, h)` of the Riordan group, for `d(0)` a unit, `h(0) = 0` and `h'(0)` a
unit. -/
noncomputable def mk (d h : R⟦X⟧) (hd : IsUnit (constantCoeff d)) (hh₀ : constantCoeff h = 0)
    (hh₁ : IsUnit (coeff 1 h)) : RiordanGroup R :=
  ⟨(isUnit_iff_constantCoeff.mpr hd).unit, MulOpposite.op ⟨h, hh₀, hh₁⟩⟩

/-- The first component of `RiordanGroup.mk d h`. -/
@[simp]
theorem d_mk (d h : R⟦X⟧) (hd : IsUnit (constantCoeff d)) (hh₀ : constantCoeff h = 0)
    (hh₁ : IsUnit (coeff 1 h)) : (mk d h hd hh₀ hh₁).d = d :=
  (rfl)

/-- The second component of `RiordanGroup.mk d h`. -/
@[simp]
theorem h_mk (d h : R⟦X⟧) (hd : IsUnit (constantCoeff d)) (hh₀ : constantCoeff h = 0)
    (hh₁ : IsUnit (coeff 1 h)) : (mk d h hd hh₀ hh₁).h = h :=
  (rfl)

/-- The first component of an element is a unit of `R⟦X⟧`. -/
theorem isUnit_d (x : RiordanGroup R) : IsUnit x.d :=
  x.left.isUnit

/-- The first component of an element has a unit constant coefficient. -/
theorem isUnit_constantCoeff_d (x : RiordanGroup R) : IsUnit (constantCoeff x.d) :=
  isUnit_iff_constantCoeff.mp x.isUnit_d

/-- The second component of an element has zero constant coefficient. -/
@[simp]
theorem constantCoeff_h (x : RiordanGroup R) : constantCoeff x.h = 0 :=
  x.right.unop.constantCoeff_toPowerSeries

/-- The second component of an element has a unit linear coefficient. -/
theorem isUnit_coeff_one_h (x : RiordanGroup R) : IsUnit (coeff 1 x.h) :=
  x.right.unop.isUnit_coeff_one

/-- The second component of an element can be substituted into any power series. -/
theorem hasSubst_h (x : RiordanGroup R) : HasSubst x.h :=
  x.right.unop.hasSubst

/-- An element of the Riordan group is determined by its components. -/
@[ext]
theorem ext {x y : RiordanGroup R} (hd : x.d = y.d) (hh : x.h = y.h) : x = y :=
  SemidirectProduct.ext (Units.ext hd) (MulOpposite.unop_injective (FormalCoordinate.ext hh))

/-! ### The group law -/

/-- The product law (Shapiro et al., (3.1.2)), first component: that of `(d, h) (e, g)` is
`d · e(h)`. -/
@[simp]
theorem d_mul (x y : RiordanGroup R) : (x * y).d = x.d * y.d.subst x.h := by
  simp [d_def, h_def]

/-- The product law (Shapiro et al., (3.1.2)), second component: that of `(d, h) (e, g)` is
`g(h)`. -/
@[simp]
theorem h_mul (x y : RiordanGroup R) : (x * y).h = y.h.subst x.h := by
  simp [h_def]

/-- The first component of the identity `(1, t)`. -/
@[simp]
theorem d_one : (1 : RiordanGroup R).d = 1 := by
  simp [d_def]

/-- The second component of the identity `(1, t)`. -/
@[simp]
theorem h_one : (1 : RiordanGroup R).h = X := by
  simp [h_def]

/-- The second component of the inverse of `(d, h)` is the compositional inverse of `h`
(Shapiro et al., Theorem 3.8). -/
theorem h_inv (x : RiordanGroup R) : x⁻¹.h = x.h.substInvOfIsUnit x.isUnit_coeff_one_h :=
  x.right.unop.toPowerSeries_inv

/-- The compositional inverse is a right inverse: `h(r) = t` for `(d, h)⁻¹ = (e, r)`. -/
@[simp]
theorem h_subst_h_inv (x : RiordanGroup R) : x.h.subst x⁻¹.h = X := by
  rw [← h_mul, inv_mul_cancel, h_one]

/-- The compositional inverse is a left inverse: `r(h) = t` for `(d, h)⁻¹ = (e, r)`. -/
@[simp]
theorem h_inv_subst_h (x : RiordanGroup R) : x⁻¹.h.subst x.h = X := by
  rw [← h_mul, mul_inv_cancel, h_one]

/-- If `(d, h)⁻¹ = (e, r)`, then `e · d(r) = 1`, that is `(d, h)⁻¹ = (1 / d(r), r)` (Shapiro et al.,
Theorem 3.8). -/
theorem d_inv_mul_subst (x : RiordanGroup R) : x⁻¹.d * x.d.subst x⁻¹.h = 1 := by
  rw [← d_mul, inv_mul_cancel, d_one]

/-! ### The matrix representation -/

/-- The matrix of an element `(d, h)` of the Riordan group, the Riordan array `(d, h)`. -/
noncomputable def toMatrix (x : RiordanGroup R) : Matrix ℕ ℕ R :=
  riordanArray x.d x.h

/-- The matrix of `(d, h)` is the Riordan array `(d, h)`. -/
theorem toMatrix_def (x : RiordanGroup R) : x.toMatrix = riordanArray x.d x.h :=
  (rfl)

/-- The matrix of an element of the Riordan group is lower triangular. -/
theorem toMatrix_eq_zero_of_lt (x : RiordanGroup R) {n k : ℕ} (hnk : n < k) :
    x.toMatrix n k = 0 :=
  riordanArray_eq_zero_of_lt x.d x.constantCoeff_h hnk

/-- The diagonal entries of the matrix of an element of the Riordan group are units. -/
theorem isUnit_toMatrix_self (x : RiordanGroup R) (n : ℕ) : IsUnit (x.toMatrix n n) := by
  rw [toMatrix_def, riordanArray_self x.d x.constantCoeff_h]
  exact x.isUnit_constantCoeff_d.mul (x.isUnit_coeff_one_h.pow n)

/-- The matrix of a product is the product of the matrices. The sums are finite because the
matrices are lower triangular. -/
theorem toMatrix_mul (x y : RiordanGroup R) (n k : ℕ) :
    (x * y).toMatrix n k = ∑ j ∈ range (n + 1), x.toMatrix n j * y.toMatrix j k := by
  simp only [toMatrix_def, d_mul, h_mul]
  exact (sum_riordanArray_mul_riordanArray _ _ _ x.constantCoeff_h n k).symm

/-- The matrix of the identity `(1, t)` is the identity matrix. -/
@[simp]
theorem toMatrix_one : (1 : RiordanGroup R).toMatrix = 1 := by
  ext n k
  rw [toMatrix_def, riordanArray_apply, d_one, h_one, one_mul, coeff_X_pow, Matrix.one_apply]

/-- An element of the Riordan group is determined by its matrix: column `0` is `d` and column `1`
is `d h`. -/
theorem toMatrix_injective : Function.Injective (toMatrix : RiordanGroup R → Matrix ℕ ℕ R) := by
  intro x y hxy
  have hd : x.d = y.d := by
    ext n
    simpa [toMatrix_def] using congrFun₂ hxy n 0
  refine ext hd (y.isUnit_d.mul_left_cancel ?_)
  ext n
  simpa [toMatrix_def, riordanArray_apply, hd] using congrFun₂ hxy n 1

/-- **Truncation** (Shapiro et al., Section 3.3): the upper left `N × N` blocks of the matrices
multiply as the elements of the Riordan group do. -/
theorem submatrix_toMatrix_mul (N : ℕ) (x y : RiordanGroup R) :
    (x * y).toMatrix.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) =
      x.toMatrix.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) *
        y.toMatrix.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, toMatrix_mul]
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ x.toMatrix i l * y.toMatrix l j) N]
  refine sum_subset (range_subset_range.mpr i.isLt) fun l _ hl ↦ ?_
  rw [x.toMatrix_eq_zero_of_lt (by simpa using hl), zero_mul]

/-! ### The Appell subgroup -/

variable (R) in
/-- The **Appell subgroup**, the elements `(d, t)`: the kernel of the projection to the second
factor (Shapiro et al., Section 3.2). -/
noncomputable def appellSubgroup : Subgroup (RiordanGroup R) :=
  SemidirectProduct.rightHom.ker

/-- The Appell subgroup consists of the elements `(d, t)`. -/
@[simp]
theorem mem_appellSubgroup {x : RiordanGroup R} : x ∈ appellSubgroup R ↔ x.h = X := by
  rw [appellSubgroup, MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right, h_def,
    ← FormalCoordinate.toPowerSeries_one, ← FormalCoordinate.ext_iff, MulOpposite.unop_eq_one_iff]

/-- The Appell subgroup is normal (Shapiro et al., Theorem 3.6). -/
instance normal_appellSubgroup : (appellSubgroup R).Normal :=
  MonoidHom.normal_ker _

/-- The first component of the element `(u, t)` of a unit `u`. -/
@[simp]
theorem d_inl (u : R⟦X⟧ˣ) : RiordanGroup.d (SemidirectProduct.inl u : RiordanGroup R) = u := by
  rw [d_def, SemidirectProduct.left_inl]

/-- The second component of the element `(u, t)` of a unit `u`. -/
@[simp]
theorem h_inl (u : R⟦X⟧ˣ) : RiordanGroup.h (SemidirectProduct.inl u : RiordanGroup R) = X := by
  simp [h_def]

/-- The matrix of `(u, t)` is the Toeplitz matrix of the coefficients of `u`. -/
theorem toMatrix_inl (u : R⟦X⟧ˣ) (n k : ℕ) :
    RiordanGroup.toMatrix (SemidirectProduct.inl u : RiordanGroup R) n k =
      if k ≤ n then coeff (n - k) (u : R⟦X⟧) else 0 := by
  rw [toMatrix_def, riordanArray_apply, d_inl, h_inl, coeff_mul_X_pow']

variable (R) in
/-- The isomorphism `u ↦ (u, t)` from the units of `R⟦X⟧` to the Appell subgroup. -/
noncomputable def appellEquiv : R⟦X⟧ˣ ≃* appellSubgroup R :=
  (MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
    (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)

/-- The Appell element of a unit `u` is `(u, t)`. -/
@[simp]
theorem coe_appellEquiv_apply (u : R⟦X⟧ˣ) :
    (appellEquiv R u : RiordanGroup R) = SemidirectProduct.inl u :=
  (rfl)

/-- The inverse Appell isomorphism recovers the first component as a power series. -/
@[simp]
theorem coe_appellEquiv_symm_apply (x : appellSubgroup R) :
    ((appellEquiv R).symm x : R⟦X⟧) = (x : RiordanGroup R).d := by
  obtain ⟨u, rfl⟩ := (appellEquiv R).surjective x
  simp

/-! ### The Lagrange subgroup -/

variable (R) in
/-- The **Lagrange subgroup**, the elements `(1, h)`: the range of the second factor (Shapiro et
al., Section 3.2). -/
noncomputable def lagrangeSubgroup : Subgroup (RiordanGroup R) :=
  SemidirectProduct.inr.range

/-- The Lagrange subgroup consists of the elements `(1, h)`. -/
@[simp]
theorem mem_lagrangeSubgroup {x : RiordanGroup R} : x ∈ lagrangeSubgroup R ↔ x.d = 1 := by
  rw [lagrangeSubgroup, MonoidHom.mem_range, d_def, Units.val_eq_one]
  refine ⟨?_, fun hx ↦ ⟨x.right, SemidirectProduct.ext ?_ ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact SemidirectProduct.left_inr y
  · rw [SemidirectProduct.left_inr, hx]
  · rw [SemidirectProduct.right_inr]

variable (R) in
/-- The homomorphism `φ ↦ (1, r)` from the composition group of formal coordinates, where `r` is
the compositional inverse of `φ`. The map `φ ↦ (1, φ)` reverses products. -/
noncomputable def lagrangeHom : FormalCoordinate R →* RiordanGroup R :=
  SemidirectProduct.inr.comp (MulEquiv.inv' (FormalCoordinate R)).toMonoidHom

/-- The homomorphism `lagrangeHom` through the second factor of the semidirect product. -/
theorem lagrangeHom_apply (φ : FormalCoordinate R) :
    lagrangeHom R φ = SemidirectProduct.inr (MulOpposite.op φ⁻¹) :=
  (rfl)

/-- The first component of `lagrangeHom R φ` is `1`. -/
@[simp]
theorem d_lagrangeHom (φ : FormalCoordinate R) : (lagrangeHom R φ).d = 1 := by
  simp [d_def, lagrangeHom_apply]

/-- The second component of `lagrangeHom R φ` is the compositional inverse of `φ`. -/
@[simp]
theorem h_lagrangeHom (φ : FormalCoordinate R) :
    (lagrangeHom R φ).h = φ.toPowerSeries.substInvOfIsUnit φ.isUnit_coeff_one := by
  rw [h_def, lagrangeHom_apply, SemidirectProduct.right_inr, MulOpposite.unop_op,
    FormalCoordinate.toPowerSeries_inv]

/-- The homomorphism `lagrangeHom` is injective. -/
theorem lagrangeHom_injective : Function.Injective (lagrangeHom R) :=
  SemidirectProduct.inr_injective.comp (MulEquiv.inv' _).injective

/-- The range of `lagrangeHom` is the Lagrange subgroup, which is thus isomorphic to the group of
formal coordinates under composition (Shapiro et al., Section 3.2). -/
theorem range_lagrangeHom : (lagrangeHom R).range = lagrangeSubgroup R := by
  rw [lagrangeHom, MonoidHom.range_comp]
  simp [lagrangeSubgroup, MonoidHom.range_eq_map]

/-- Every element factors as `(d, h) = (d, t) (1, h)`, an Appell element times a Lagrange element
(Shapiro et al., Theorem 3.7). -/
theorem exists_mem_appellSubgroup_mul_mem_lagrangeSubgroup (x : RiordanGroup R) :
    ∃ a ∈ appellSubgroup R, ∃ b ∈ lagrangeSubgroup R, a * b = x :=
  ⟨SemidirectProduct.inl x.left, by simp, SemidirectProduct.inr x.right,
    ⟨x.right, rfl⟩, SemidirectProduct.inl_left_mul_inr_right x⟩

/-! ### The Bell subgroup -/

variable (R) in
/-- The **Bell subgroup**, the elements `(d, t d)` (Shapiro et al., Section 3.2). -/
noncomputable def bellSubgroup : Subgroup (RiordanGroup R) where
  carrier := {x | x.h = X * x.d}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [h_mul, d_mul, hy, subst_mul x.hasSubst_h, subst_X x.hasSubst_h, hx, mul_assoc]
  inv_mem' {x} hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    have h1 : x⁻¹.h * x.d.subst x⁻¹.h = X := by
      rw [← x.h_subst_h_inv, hx, subst_mul x⁻¹.hasSubst_h, subst_X x⁻¹.hasSubst_h]
    calc x⁻¹.h = x⁻¹.h * (x⁻¹.d * x.d.subst x⁻¹.h) := by rw [d_inv_mul_subst, mul_one]
      _ = x⁻¹.h * x.d.subst x⁻¹.h * x⁻¹.d := by ring
      _ = X * x⁻¹.d := by rw [h1]

/-- The Bell subgroup consists of the elements `(d, t d)`. -/
@[simp]
theorem mem_bellSubgroup {x : RiordanGroup R} : x ∈ bellSubgroup R ↔ x.h = X * x.d :=
  Iff.rfl

/-- Every element factors as `(d, h) = (t d / h, t) (h / t, h)`, an Appell element times a Bell
element. -/
theorem exists_mem_appellSubgroup_mul_mem_bellSubgroup (x : RiordanGroup R) :
    ∃ a ∈ appellSubgroup R, ∃ b ∈ bellSubgroup R, a * b = x := by
  let b : RiordanGroup R := ⟨x.right.unop.unitsEquiv, x.right⟩
  have hb : b.h = x.h := by simp only [h_def, b]
  refine ⟨x * b⁻¹, ?_, b, ?_, inv_mul_cancel_right x b⟩
  · rw [mem_appellSubgroup, h_mul, ← hb, h_inv_subst_h]
  · rw [mem_bellSubgroup, hb, h_def, d_def]
    exact x.right.unop.X_mul_val_unitsEquiv.symm

end RiordanGroup

end TauCeti
