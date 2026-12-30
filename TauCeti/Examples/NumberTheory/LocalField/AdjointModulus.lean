/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
public import TauCeti.NumberTheory.LocalField.AdjointModulus.ModularCharacter
public import TauCeti.NumberTheory.LocalField.AdjointModulus.UpperTriangular
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.RingTheory.LaurentSeries.LocalField
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Derived

/-!
# Examples of the adjoint modulus over a local field

Examples of the adjoint modulus `g ↦ |det Ad(g)|` (`TauCeti.LocalIntegration.adjointModulus`) and of
the modular character it computes, over a nonarchimedean local field `E` with residue field of order
`q` and uniformizer `ϖ`.

* The trivial group and the multiplicative group are commutative, so their modulus is `1`.
* `SL_n` has no nontrivial characters, so `SL_n(E)` is unimodular.
* The upper triangular subgroup of `GL₂(E)` has modular character `q⁻¹` at `diag(ϖ, 1)`, `q⁻²` at
  `diag(ϖ², 1)` and `q` at `diag(1, ϖ)`. These values separate `|det Ad|` from its inverse and fix
  the convention for the modular character. For `ℚ₃` and `𝔽₃((X))` the first two are `1/3` and
  `1/9`, in characteristic zero and in positive characteristic.

## Main declarations

* `TauCeti.LocalAdjointModulus.adjointModulus_trivialGroup`,
  `TauCeti.LocalAdjointModulus.adjointModulus_multiplicativeGroup`: the commutative examples.
* `TauCeti.LocalAdjointModulus.isMulRightInvariant_specialLinear`: `SL_n(E)` is unimodular.
* `TauCeti.LocalAdjointModulus.modularCharacter_diagonal_zpow`: the modular character of the upper
  triangular subgroup of `GL₂(E)` at `diag(ϖ ^ a, ϖ ^ b)`.
* `TauCeti.LocalAdjointModulus.modularCharacter_diagonal_uniformizer`: its values at `diag(ϖ, 1)`
  and `diag(ϖ², 1)`.
* `TauCeti.LocalAdjointModulus.modularCharacter_padic_three`,
  `TauCeti.LocalAdjointModulus.modularCharacter_laurentSeries_three`: the values over `ℚ₃` and
  `𝔽₃((X))`.
-/

public section

open MeasureTheory TauCeti.GeneralLinear ValuativeRel
open scoped LaurentPolynomial LaurentSeries NNReal TauCeti.PointTopology

universe u

namespace TauCeti.LocalAdjointModulus

open LocalIntegration

section Commutative

variable (k E : Type*) [CommRing k] [Field E] [Algebra k E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- The adjoint modulus of the trivial group is trivial. -/
theorem adjointModulus_trivialGroup : adjointModulus k k E = 1 :=
  adjointModulus_eq_one_of_isCocomm k k E

/-- The adjoint modulus of the multiplicative group is trivial. -/
theorem adjointModulus_multiplicativeGroup : adjointModulus k k[T;T⁻¹] E = 1 :=
  adjointModulus_eq_one_of_isCocomm k k[T;T⁻¹] E

end Commutative

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- **`SL_n(E)` is unimodular**, because `SL_n` has no nontrivial characters. -/
theorem isMulRightInvariant_specialLinear (n : ℕ)
    [MeasurableSpace (WithConv (SpecialLinear.coordinateHopfAlgebra E n →ₐ[E] E))]
    [BorelSpace (WithConv (SpecialLinear.coordinateHopfAlgebra E n →ₐ[E] E))]
    (μ : Measure (WithConv (SpecialLinear.coordinateHopfAlgebra E n →ₐ[E] E))) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant :=
  have : Subsingleton (GroupLike E (SpecialLinear.coordinateHopfAlgebra E n)) :=
    ⟨fun χ ψ ↦ (SpecialLinear.groupLike_eq_one E n χ).trans
      (SpecialLinear.groupLike_eq_one E n ψ).symm⟩
  isMulRightInvariant_of_subsingleton_groupLike μ

/-- The modular character of the upper triangular subgroup of `GL₂(E)` takes the value `q ^ (b - a)`
at `diag(ϖ ^ a, ϖ ^ b)`. -/
theorem modularCharacter_diagonal_zpow {ϖ : Eˣ} (hϖ : IsUniformizer E ϖ) (a b : ℤ) :
    Measure.modularCharacter
      (UpperTriangularGroup.diagonalHom ![ϖ ^ a, ϖ ^ b] : upperTriangularGroup (Fin 2) E) =
        (Nat.card 𝓀[E] : ℝ≥0) ^ (b - a) := by
  have hq : (Nat.card 𝓀[E] : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.card_pos (α := 𝓀[E])).ne'
  have h (m : ℤ) : (normalizedAbsoluteValue E ((ϖ ^ m : Eˣ) : E) : ℝ≥0) =
      (Nat.card 𝓀[E] : ℝ≥0) ^ (-m) :=
    NNReal.coe_injective <| by simpa using hϖ.coe_normalizedAbsoluteValue_zpow m
  rw [modularCharacter_upperTriangularGroup_eq_prod_zpow, UpperTriangularGroup.diag_diagonalHom,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h]
  rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ hq]
  congr 1
  simp only [Fin.val_zero, Fin.val_one]
  push_cast
  ring

/-- The modular character of the upper triangular subgroup of `GL₂(E)` takes the value `q⁻¹` at
`diag(ϖ, 1)` and `q⁻²` at `diag(ϖ², 1)`. -/
theorem modularCharacter_diagonal_uniformizer {ϖ : Eˣ} (hϖ : IsUniformizer E ϖ) :
    Measure.modularCharacter (UpperTriangularGroup.diagonalHom ![ϖ, 1] :
        upperTriangularGroup (Fin 2) E) = (Nat.card 𝓀[E] : ℝ≥0)⁻¹ ∧
      Measure.modularCharacter (UpperTriangularGroup.diagonalHom ![ϖ ^ 2, 1] :
        upperTriangularGroup (Fin 2) E) = ((Nat.card 𝓀[E] : ℝ≥0) ^ 2)⁻¹ := by
  have h₁ := modularCharacter_diagonal_zpow hϖ 1 0
  have h₂ := modularCharacter_diagonal_zpow hϖ 2 0
  rw [zpow_zero, zpow_one, zero_sub, zpow_neg_one] at h₁
  rw [zpow_zero, zpow_ofNat, zero_sub, zpow_neg, zpow_ofNat] at h₂
  exact ⟨h₁, h₂⟩

/-- Over `ℚ₃` the upper triangular subgroup of `GL₂` has modular character `1/3` at `diag(3, 1)` and
`1/9` at `diag(9, 1)`. -/
theorem modularCharacter_padic_three :
    Measure.modularCharacter (UpperTriangularGroup.diagonalHom ![padicPrimeUnit 3, 1] :
        upperTriangularGroup (Fin 2) ℚ_[3]) = 1 / 3 ∧
      Measure.modularCharacter (UpperTriangularGroup.diagonalHom ![padicPrimeUnit 3 ^ 2, 1] :
        upperTriangularGroup (Fin 2) ℚ_[3]) = 1 / 9 := by
  obtain ⟨h₁, h₂⟩ := modularCharacter_diagonal_uniformizer (isUniformizer_padicPrimeUnit 3)
  rw [h₁, h₂, Padic.natCard_residueField]
  norm_num

/-- Over `𝔽₃((X))` the upper triangular subgroup of `GL₂` has modular character `1/3` at
`diag(X, 1)` and `1/9` at `diag(X², 1)`. -/
theorem modularCharacter_laurentSeries_three :
    Measure.modularCharacter (UpperTriangularGroup.diagonalHom ![LaurentSeries.unitX, 1] :
        upperTriangularGroup (Fin 2) (ZMod 3)⸨X⸩) = 1 / 3 ∧
      Measure.modularCharacter (UpperTriangularGroup.diagonalHom ![LaurentSeries.unitX ^ 2, 1] :
        upperTriangularGroup (Fin 2) (ZMod 3)⸨X⸩) = 1 / 9 := by
  obtain ⟨h₁, h₂⟩ := modularCharacter_diagonal_uniformizer
    (LaurentSeries.isUniformizer_unitX (K := ZMod 3))
  rw [h₁, h₂, LaurentSeries.natCard_residueField, Nat.card_zmod]
  norm_num

end TauCeti.LocalAdjointModulus
