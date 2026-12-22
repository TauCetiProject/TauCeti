/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

/-!
# Cartan exponents at a place

The determinant records the sum of the Cartan exponents. For an integral matrix, order zero
of the determinant forces every exponent to vanish. A one-coordinate diagonal factor
contributes one signed exponent. In compatible frames this describes how a change of
basis transfers a Smith type between two places.
-/

public noncomputable section

open Matrix

namespace TauCeti.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

/-- The sum of the Cartan exponents at a place is the order of the determinant. -/
theorem sum_cartanExponents_eq_ord_det (P : Place K F) (g : GL (Fin n) F) :
    ∑ i, g.cartanExponents P.integers i = P.ord (g : Matrix (Fin n) (Fin n) F).det := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  have ht1 : P.ord t = 1 := P.isUniformizer_iff_ord_eq_one.mp ht
  have ht0 := ht.ne_zero
  obtain ⟨ϖ, hϖ, hπ⟩ := P.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer ht
  obtain ⟨u, hu⟩ := g.exists_unit_det_eq_mul_zpow_sum_cartanExponents hϖ hπ
  have hu_ne : ((u : P.integers) : F) ≠ 0 := fun h ↦ u.ne_zero (Subtype.ext h)
  have hu0 : P.ord ((u : P.integers) : F) = 0 :=
    (P.isUnit_iff_ord_eq_zero hu_ne).mp u.isUnit
  rw [hu]
  simp [ValuationSubring.algebraMap_apply, P.ord_mul hu_ne (zpow_ne_zero _ ht0),
    hu0, P.ord_zpow, ht1]

/-- An integral matrix with unit determinant has trivial Cartan exponents at the place. -/
theorem cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero
    (P : Place K F) (g : GL (Fin n) F)
    (hmem : ∀ i j, (g : Matrix (Fin n) (Fin n) F) i j ∈ P.integers)
    (hord : P.ord (g : Matrix (Fin n) (Fin n) F).det = 0) :
    g.cartanExponents P.integers = 0 := by
  rw [Matrix.GeneralLinearGroup.cartanExponents_eq_zero_iff]
  refine P.integers.exists_map_eq_of_valuation_le_one_of_valuation_det_eq_one
    (fun i j ↦ (P.integers.valuation_le_one_iff _).mpr (hmem i j)) ?_
  let d : P.integers := ⟨g.val.det, P.mem_integers_iff_ord_nonneg.mpr hord.ge⟩
  exact (P.integers.valuation_eq_one_iff d).mp ((P.isUnit_iff_ord_eq_zero g.det_ne_zero).mpr hord)

open Matrix.GeneralLinearGroup

variable (P : Place K F) (i : Fin n) (x : Fˣ)

local notation "D" => Matrix.GeneralLinearGroup.diagonal

/-- A diagonal matrix with one integral factor and all other entries one is integral. -/
theorem diagGL_mulSingle_mem_integers (hx : 0 ≤ P.ord x) (j k : Fin n) :
    (D (Pi.mulSingle i x)).val j k ∈ P.integers := by
  change Matrix.diagonal (fun l ↦ (((Pi.mulSingle i x : Fin n → Fˣ) l) : F)) j k ∈ P.integers
  have hm : (x : F) ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hx
  by_cases h : j = k
  · subst k
    rw [Matrix.diagonal_apply_eq]
    by_cases hj : j = i
    · simpa [hj] using hm
    simp [Pi.mulSingle_eq_of_ne hj]
  simp [h]

/-- A diagonal change in one coordinate by a local unit has trivial Smith type. -/
theorem cartanExponents_diagGL_mulSingle_of_ord_eq_zero (hx : P.ord x = 0) :
    (D (Pi.mulSingle i x)).cartanExponents P.integers = 0 := by
  apply P.cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero
  · exact P.diagGL_mulSingle_mem_integers i x hx.ge
  · rwa [← val_det_apply, det_diagGL_mulSingle]

/-- The choice of diagonal position does not change the Smith type. -/
theorem cartanExponents_diagGL_mulSingle_eq (j : Fin n) :
    (D (Pi.mulSingle i x)).cartanExponents P.integers =
      (D (Pi.mulSingle j x)).cartanExponents P.integers := by
  have he := permutationGL_mul_diagGL_mulSingle (Equiv.swap i j) i x
  rw [Equiv.swap_apply_left, ← map_permutationGL (algebraMap P.integers F)] at he
  rw [← cartanExponents_mul_map_left (permutationGL (Equiv.swap i j)), he,
    cartanExponents_mul_map_right]

/-- A single diagonal factor contributes its order as the first exponent for a pole
and the last exponent for a zero. All other exponents vanish. -/
theorem cartanExponents_diagGL_mulSingle :
    (D (Pi.mulSingle i x)).cartanExponents P.integers = fun j ↦
      if (P.ord x < 0 ∧ j.val = 0) ∨ (0 ≤ P.ord x ∧ j.val + 1 = n) then P.ord x else 0 := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  obtain ⟨ϖ, hϖ, hπ⟩ := P.exists_irreducible_algebraMap_eq_mk0_of_isUniformizer ht
  let π := Units.mk0 t ht.ne_zero
  let m := P.ord x
  let k : Fin n := ⟨if m < 0 then 0 else n - 1, by have := i.isLt; split <;> omega⟩
  let a : Fin n → ℤ := fun j ↦ if j = k then m else 0
  have ha : Monotone a := by
    intro b c h
    simp only [a, k, Fin.ext_iff]
    split_ifs <;> omega
  have hu : P.ord ((x / π ^ m : Fˣ) : F) = 0 := by
    rw [Units.val_div_eq_div_val, P.ord_div x.ne_zero (Units.ne_zero _), Units.val_zpow_eq_zpow_val,
      P.ord_zpow, show P.ord π = 1 from P.isUniformizer_iff_ord_eq_one.mp ht, mul_one, sub_self]
  obtain ⟨u, h⟩ := (cartanExponents_eq_zero_iff _).mp
    (P.cartanExponents_diagGL_mulSingle_of_ord_eq_zero k _ hu)
  have he : D (Pi.mulSingle k x) = GeneralLinearGroup.map (algebraMap P.integers F) u *
      D (fun j ↦ π ^ a j) := by
    rw [h, ← map_mul]
    congr 1
    ext j : 1
    by_cases hj : j = k
    · simp [hj, a]
    simp [a, hj]
  rw [P.cartanExponents_diagGL_mulSingle_eq i x k, he, cartanExponents_mul_map_left,
    cartanExponents_diagGL_zpow hϖ hπ ha]
  funext j
  simp only [a, k, Fin.ext_iff, m]
  split_ifs <;> omega

variable (Q : Place K F) (y : Fˣ) (A : GL (Fin n) F)

/-- Two single-coordinate changes by local units preserve the Smith type. -/
theorem cartanExponents_diagGL_mulSingle_mul_mul_inv_of_ord_eq_zero
    (hx : P.ord x = 0) (hy : P.ord y = 0) :
    (D (Pi.mulSingle i y) * A * (D (Pi.mulSingle i x))⁻¹).cartanExponents P.integers =
      A.cartanExponents P.integers := by
  obtain ⟨u, hu⟩ := (cartanExponents_eq_zero_iff _).mp
    (P.cartanExponents_diagGL_mulSingle_of_ord_eq_zero i x hx)
  obtain ⟨v, hv⟩ := (cartanExponents_eq_zero_iff _).mp
    (P.cartanExponents_diagGL_mulSingle_of_ord_eq_zero i y hy)
  rw [← hu, ← hv, ← map_inv, cartanExponents_mul_map_right, cartanExponents_mul_map_left]

/-- A compatible factor at `P` moves to `Q` when its replacement has the same order there.
Assume the factors are units at the opposite places and the original matrix is regular
and invertible at `Q`. -/
theorem cartanExponents_diagGL_mulSingle_transfer
    (hx : Q.ord x = 0) (hy : P.ord y = 0)
    (he : P.ord x = Q.ord y)
    (hP : (A * (D (Pi.mulSingle i x))⁻¹).cartanExponents P.integers = 0)
    (hQ : A.cartanExponents Q.integers = 0) :
    let B := D (Pi.mulSingle i y) * A * (D (Pi.mulSingle i x))⁻¹
    B.cartanExponents P.integers = 0 ∧
      B.cartanExponents Q.integers = A.cartanExponents P.integers := by
  obtain ⟨u, hu⟩ := (cartanExponents_eq_zero_iff _).mp
    (Q.cartanExponents_diagGL_mulSingle_of_ord_eq_zero i x hx)
  obtain ⟨v, hv⟩ := (cartanExponents_eq_zero_iff _).mp
    (P.cartanExponents_diagGL_mulSingle_of_ord_eq_zero i y hy)
  obtain ⟨w, hw⟩ := (cartanExponents_eq_zero_iff _).mp hP
  obtain ⟨z, hz⟩ := (cartanExponents_eq_zero_iff _).mp hQ
  dsimp only
  constructor
  · rw [mul_assoc, ← hv, cartanExponents_mul_map_left, hP]
  · have hA : A.cartanExponents P.integers =
        (D (Pi.mulSingle i x)).cartanExponents P.integers := by
      rw [← eq_mul_inv_iff_mul_eq.mp hw, cartanExponents_mul_map_left]
    rw [hA, ← hz, ← hu, ← map_inv, cartanExponents_mul_map_right,
      cartanExponents_mul_map_right, hu]
    rw [Q.cartanExponents_diagGL_mulSingle, P.cartanExponents_diagGL_mulSingle, he]

/-- Dividing the distinguished column by `x` gives an integral isomorphism if the resulting
entries are integral and the determinant of the original matrix has the order of `x`. -/
theorem cartanExponents_mul_diagGL_mulSingle_inv_eq_zero
    (hd : P.ord A.val.det = P.ord x)
    (hi : ∀ j, A.val j i / x ∈ P.integers)
    (ho : ∀ j k, k ≠ i → A.val j k ∈ P.integers) :
    (A * (GeneralLinearGroup.diagonal (Pi.mulSingle i x))⁻¹).cartanExponents P.integers = 0 := by
  apply P.cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero
  · intro j k
    rw [← map_inv, GeneralLinearGroup.coe_mul]
    change (A.val * Matrix.diagonal (fun l ↦
      ((((Pi.mulSingle i x : Fin n → Fˣ)⁻¹) l) : F))) j k ∈ P.integers
    rw [Matrix.mul_diagonal]
    by_cases h : k = i
    · simpa [h, div_eq_mul_inv] using hi j
    simpa [h] using ho j k h
  · rw [← val_det_apply, map_mul, map_inv, det_diagGL_mulSingle, Units.val_mul,
      Units.val_inv_eq_inv_val, val_det_apply, P.ord_mul A.det_ne_zero (inv_ne_zero x.ne_zero),
      P.ord_inv, hd, add_neg_cancel]

end TauCeti.Place
