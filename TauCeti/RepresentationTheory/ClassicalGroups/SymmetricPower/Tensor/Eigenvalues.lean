/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Avoidance
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial
import TauCeti.GroupTheory.OrderOfElement.SignedPowers
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Distinct eigenvalues for a tensor with a binary symmetric power

The eigenvalues of `diag(y, y⁻¹) ⊗ Symᵈ(diag(x, x⁻¹))` are
`y^{1-2i} x^{d-2j}`, indexed by `i ∈ {0, 1}` and `0 ≤ j ≤ d`.
They are distinct if the order of `x` exceeds `2d` and `y` avoids the values
`±x^a` for `-d ≤ a ≤ d`. There are at most `4d + 2` forbidden values,
including in characteristic two, where the two signs coincide.

For two finite subfields of a common coefficient field, of cardinalities greater than
`4d + 3` and `2d + 1` respectively, we can choose such `x` in the second field and `y` in the first.
The two fields can have different cardinalities. The resulting operator on the tensor of the
standard representation and the quotient symmetric power has separable characteristic polynomial.
Its eigenbasis is obtained from `binaryFormMonomialBasis` through
`symPowerRepEquivPolynomialRep`. This gives regular semisimple elements in residual tensor
representations.

## References

* J. Newton and J. A. Thorne, *Symmetric power functoriality for Hilbert modular forms*,
  Ann. of Math. 203 (2026), proof of Lemma 5.8, arXiv:2212.03595v2, p. 44.
-/

public section

namespace TauCeti

variable {K : Type*} [CommRing K]

/-- The eigenvalues of the tensor of `diag(y, y⁻¹)` with the `d`-th symmetric power
of `diag(x, x⁻¹)`, with their natural two-row indexing. -/
def tensorSymPowerEigenvalues (d : ℕ) (x y : Kˣ) (a : Fin 2 × Fin (d + 1)) : Kˣ :=
  y ^ ((1 : ℤ) - 2 * (a.1 : ℕ)) * x ^ ((d : ℤ) - 2 * (a.2 : ℕ))

/-- The first row of tensor eigenvalues. -/
@[simp]
theorem tensorSymPowerEigenvalues_zero (d : ℕ) (x y : Kˣ) (j : Fin (d + 1)) :
    tensorSymPowerEigenvalues d x y (0, j) = y * x ^ ((d : ℤ) - 2 * (j : ℕ)) := by
  simp [tensorSymPowerEigenvalues]

/-- The second row of tensor eigenvalues. -/
@[simp]
theorem tensorSymPowerEigenvalues_one (d : ℕ) (x y : Kˣ) (j : Fin (d + 1)) :
    tensorSymPowerEigenvalues d x y (1, j) = y⁻¹ * x ^ ((d : ℤ) - 2 * (j : ℕ)) := by
  simp [tensorSymPowerEigenvalues]

variable [IsDomain K]

private theorem tensor_rows_ne {d : ℕ} (x y : Kˣ)
    (hy : ∀ a : ℤ, -(d : ℤ) ≤ a → a ≤ d → y ≠ x ^ a ∧ y ≠ -(x ^ a))
    (i j : Fin (d + 1)) :
    y * x ^ ((d : ℤ) - 2 * (i : ℕ)) ≠ y⁻¹ * x ^ ((d : ℤ) - 2 * (j : ℕ)) := by
  intro h
  have hs : y ^ 2 = (x ^ ((i : ℤ) - (j : ℤ))) ^ 2 := by
    calc
      y ^ 2 = (y * x ^ ((d : ℤ) - 2 * (i : ℕ))) *
          (y * (x ^ ((d : ℤ) - 2 * (i : ℕ)))⁻¹) := by
            rw [mul_mul_mul_comm, mul_inv_cancel, mul_one, pow_two]
      _ = (y⁻¹ * x ^ ((d : ℤ) - 2 * (j : ℕ))) *
          (y * (x ^ ((d : ℤ) - 2 * (i : ℕ)))⁻¹) := by rw [h]
      _ = (x ^ ((i : ℤ) - (j : ℤ))) ^ 2 := by
            rw [mul_mul_mul_comm, inv_mul_cancel, one_mul]
            group
  exact (Units.sq_eq_sq_iff_eq_or_eq_neg.mp hs).elim
    (hy _ (by omega) (by omega)).1 (hy _ (by omega) (by omega)).2

/-- The tensor eigenvalues are pairwise distinct when the symmetric-power slot has
sufficient order and the rank-two slot avoids the signed powers of bounded exponent. -/
theorem injective_tensorSymPowerEigenvalues (d : ℕ) (x y : Kˣ)
    (hx : 2 * d < orderOf x)
    (hy : ∀ a : ℤ, -(d : ℤ) ≤ a → a ≤ d → y ≠ x ^ a ∧ y ≠ -(x ^ a)) :
    Function.Injective (tensorSymPowerEigenvalues d x y) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  fin_cases i <;> fin_cases i'
  · have he : x ^ ((d : ℤ) - 2 * (j : ℕ)) = x ^ ((d : ℤ) - 2 * (j' : ℕ)) := by
      simpa [tensorSymPowerEigenvalues] using h
    exact Prod.ext rfl (injective_zpow_sub_two_mul d x hx he)
  · exact (tensor_rows_ne x y hy j j' (by simpa using h)).elim
  · exact (tensor_rows_ne x y hy j' j (by simpa using h.symm)).elim
  · have he : x ^ ((d : ℤ) - 2 * (j : ℕ)) = x ^ ((d : ℤ) - 2 * (j' : ℕ)) := by
      simpa [tensorSymPowerEigenvalues] using h
    exact Prod.ext rfl (injective_zpow_sub_two_mul d x hx he)

/-- In two finite subfields of a common field, of sizes greater than `4d + 3` and `2d + 1`
respectively, there are diagonal parameters whose tensor with the `d`-th binary symmetric power has
`2(d + 1)` distinct eigenvalues. The symmetric-power parameter is chosen in `F₂`,
and the rank-two parameter in `F₁`. -/
theorem exists_injective_tensorSymPowerEigenvalues (d : ℕ)
    {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [Field F₂] [Fintype F₂]
    (f₁ : F₁ →+* K) (f₂ : F₂ →+* K)
    (h₁ : 4 * d + 3 < Fintype.card F₁) (h₂ : 2 * d + 1 < Fintype.card F₂) :
    ∃ (x : F₂ˣ) (y : F₁ˣ), Function.Injective
      (tensorSymPowerEigenvalues d (Units.map f₂.toMonoidHom x) (Units.map f₁.toMonoidHom y)) := by
  classical
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic F₂ˣ)
  have hx' : orderOf (Units.map f₂.toMonoidHom x) = Fintype.card F₂ - 1 := by
    rw [orderOf_injective _ (Units.map_injective f₂.injective), hx,
      Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨y, hy⟩ := f₁.exists_unit_avoiding_signed_powers d (Units.map f₂.toMonoidHom x) h₁
  exact ⟨x, y, injective_tensorSymPowerEigenvalues d _ _ (by omega) hy⟩

section Operators

variable {k : Type} [CommRing k]

open scoped TensorProduct

/-- In a tensor basis, the tensor of `diag(y, y⁻¹)` and its binary symmetric-power
counterpart has exactly the eigenvalues `tensorSymPowerEigenvalues`. -/
theorem charpoly_tensor_symPower_diagGL (d : ℕ) (x y : kˣ) :
    (TensorProduct.map (stdRep k 2 (diagGL ![y, y⁻¹]))
      (symPowerRep k 2 d (diagGL ![x, x⁻¹]))).charpoly =
      ∏ a : Fin 2 × Fin (d + 1),
        (Polynomial.X - Polynomial.C (tensorSymPowerEigenvalues d x y a : k)) := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_symPower_diagGL (k := k) d
  apply LinearMap.charpoly_eq_prod_of_apply_eq_smul ((Pi.basisFun k (Fin 2)).tensorProduct b)
  rintro ⟨i, j⟩
  rw [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
    stdRep_diagGL_apply_basisFun, hb, TensorProduct.smul_tmul_smul]
  congr 1
  fin_cases i <;> simp [tensorSymPowerEigenvalues]

variable {k : Type} [Field k]

/-- Avoiding the signed powers makes the characteristic polynomial of the actual
standard-representation tensor symmetric-power operator separable. -/
theorem separable_charpoly_tensor_symPower_diagGL (d : ℕ) (x y : kˣ)
    (hx : 2 * d < orderOf x)
    (hy : ∀ a : ℤ, -(d : ℤ) ≤ a → a ≤ d → y ≠ x ^ a ∧ y ≠ -(x ^ a)) :
    (TensorProduct.map (stdRep k 2 (diagGL ![y, y⁻¹]))
      (symPowerRep k 2 d (diagGL ![x, x⁻¹]))).charpoly.Separable := by
  rw [charpoly_tensor_symPower_diagGL]
  exact Polynomial.separable_prod_X_sub_C_iff.mpr
    (Units.val_injective.comp (injective_tensorSymPowerEigenvalues d x y hx hy))

/-- Finite fields of sizes greater than `4d + 3` and `2d + 1` respectively supply a tensor
element with separable characteristic polynomial. The two diagonal matrices have determinant one.
Their parameters belong respectively to `F₁` and `F₂`, even when the fields have different sizes. -/
theorem exists_separable_charpoly_tensor_symPower_diagGL (d : ℕ)
    {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [Field F₂] [Fintype F₂]
    (f₁ : F₁ →+* k) (f₂ : F₂ →+* k)
    (h₁ : 4 * d + 3 < Fintype.card F₁) (h₂ : 2 * d + 1 < Fintype.card F₂) :
    ∃ (x : F₂ˣ) (y : F₁ˣ),
      (TensorProduct.map (stdRep k 2 (diagGL
        ![Units.map f₁.toMonoidHom y, (Units.map f₁.toMonoidHom y)⁻¹]))
        (symPowerRep k 2 d (diagGL
          ![Units.map f₂.toMonoidHom x, (Units.map f₂.toMonoidHom x)⁻¹]))).charpoly.Separable := by
  obtain ⟨x, y, hxy⟩ := exists_injective_tensorSymPowerEigenvalues d f₁ f₂ h₁ h₂
  refine ⟨x, y, ?_⟩
  rw [charpoly_tensor_symPower_diagGL]
  exact Polynomial.separable_prod_X_sub_C_iff.mpr (Units.val_injective.comp hxy)

end Operators

end TauCeti
