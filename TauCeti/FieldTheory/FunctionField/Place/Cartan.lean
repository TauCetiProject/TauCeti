/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Cartan exponents at a place

The determinant records the sum of the Cartan exponents. For an integral matrix, order zero
of the determinant forces every exponent to vanish.
-/

public noncomputable section

open TauCeti

namespace Matrix.GeneralLinearGroup

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

/-- A uniformizer yields an irreducible integer and a compatible unit of the field. -/
theorem _root_.TauCeti.Place.exists_irreducible_unit_of_isUniformizer
    (P : Place K F) {t : F}
    (ht : P.valuation.IsUniformizer t) :
    ∃ (ϖ : P.integers) (π : Fˣ), Irreducible ϖ ∧ algebraMap P.integers F ϖ = π ∧ (π : F) = t := by
  have ht1 := P.isUniformizer_iff_ord_eq_one.mp ht
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht1
  exact ⟨⟨t, P.mem_integers_iff_ord_nonneg.mpr (by omega)⟩, Units.mk0 t ht0,
    P.irreducible_of_isUniformizer ht, rfl, rfl⟩
/-- The sum of the Cartan exponents at a place is the order of the determinant. -/
theorem sum_cartanExponents_eq_ord_det (P : Place K F) (g : GL (Fin n) F) :
    ∑ i, g.cartanExponents P.integers i = P.ord (g : Matrix (Fin n) (Fin n) F).det := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  have ht1 : P.ord t = 1 := P.isUniformizer_iff_ord_eq_one.mp ht
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht1
  obtain ⟨ϖ, π, hϖ, hπ, htπ⟩ := P.exists_irreducible_unit_of_isUniformizer ht
  obtain ⟨u, hu⟩ :=
    Matrix.GeneralLinearGroup.exists_unit_det_eq_mul_zpow_sum_cartanExponents (R := P.integers)
      (ϖ := ϖ) (π := π) hϖ hπ g
  have hu_ne : ((u : P.integers) : F) ≠ 0 := fun h ↦ u.ne_zero (Subtype.ext h)
  have hu0 : P.ord ((u : P.integers) : F) = 0 :=
    (P.isUnit_iff_ord_eq_zero hu_ne).mp u.isUnit
  have hu_eq : algebraMap P.integers F u = ((u : P.integers) : F) := by
    rw [ValuationSubring.algebraMap_apply]
  rw [hu, hu_eq, htπ, P.ord_mul hu_ne (zpow_ne_zero _ ht0), hu0, zero_add, P.ord_zpow,
    ht1, mul_one]

/-- An integral matrix with unit determinant has trivial Cartan exponents at the place. -/
theorem cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero
    (P : Place K F) (g : GL (Fin n) F)
    (hmem : ∀ i j, (g : Matrix (Fin n) (Fin n) F) i j ∈ P.integers)
    (hord : P.ord (g : Matrix (Fin n) (Fin n) F).det = 0) :
    g.cartanExponents P.integers = 0 := by
  rw [Matrix.GeneralLinearGroup.cartanExponents_eq_zero_iff]
  refine P.integers.exists_map_eq_of_valuation_le_one_of_valuation_det_eq_one
    (fun i j ↦ (P.integers.valuation_le_one_iff _).mpr (hmem i j)) ?_
  have hne := ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  let d : P.integers := ⟨g.val.det, P.mem_integers_iff_ord_nonneg.mpr hord.ge⟩
  exact (P.integers.valuation_eq_one_iff d).mp ((P.isUnit_iff_ord_eq_zero hne).mpr hord)

end Matrix.GeneralLinearGroup
