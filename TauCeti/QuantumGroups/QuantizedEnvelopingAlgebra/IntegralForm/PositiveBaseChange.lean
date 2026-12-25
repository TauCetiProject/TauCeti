/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.NegativeBaseChange

/-!
# The positive half of the specialized integral form

For a commutative `ℤ[v, v⁻¹]`-algebra `R` this file studies the algebra `R ⊗ U_A⁺`, its generators
`Eᵢ^(n)` and its map to the specialized integral form. The Chevalley involution, which sends
`Eᵢ^(n)` to `Fᵢ^(n)`, identifies it with `R ⊗ U_A⁻`, so that homomorphisms from `R ⊗ U_A⁺` with
given values on the `Eᵢ^(n)` can be constructed from the results on `R ⊗ U_A⁻`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.PositiveBaseChange`: the algebra `R ⊗ U_A⁺`.
* `TauCeti.QuantizedEnvelopingAlgebra.positiveDividedE`: the element `1 ⊗ Eᵢ^(n)`.
* `TauCeti.QuantizedEnvelopingAlgebra.positiveToForm`: the map `R ⊗ U_A⁺ → S ⊗ U_A`.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormPositiveEquivNegative`: the Chevalley involution
  `U_A⁺ ≃ U_A⁻`.
* `TauCeti.QuantizedEnvelopingAlgebra.positiveEquivNegative`: its base change
  `R ⊗ U_A⁺ ≃ R ⊗ U_A⁻`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.adjoin_range_positiveDividedE`: the `Eᵢ^(n)` generate
  `R ⊗ U_A⁺`.
* `TauCeti.QuantizedEnvelopingAlgebra.positive_algHom_ext`: homomorphisms from `R ⊗ U_A⁺` are
  determined by the images of the `Eᵢ^(n)`.
* `TauCeti.QuantizedEnvelopingAlgebra.existsUnique_positive_algHom_iff`: homomorphisms from
  `R ⊗ U_A⁺` with given values on the `Eᵢ^(n)` correspond to homomorphisms from `R ⊗ U_A⁻`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §§3.1, 31.1.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]

variable (D : CartanDatum ι X Y) (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K] (R : Type*) [CommRing R]
  [Algebra ℤ[T;T⁻¹] R]

/-- The positive half `R ⊗ U_A⁺` of the specialized integral form. -/
abbrev PositiveBaseChange : Type _ :=
  R ⊗[ℤ[T;T⁻¹]] integralFormPositive D (FractionRing ℤ[T;T⁻¹])

/-- The element `1 ⊗ Eᵢ^(n)` of `R ⊗ U_A⁺`. -/
noncomputable def positiveDividedE (i : ι) (n : ℕ) : PositiveBaseChange D R :=
  1 ⊗ₜ ⟨_, quantumDividedPower_e_mem_integralFormPositive (K := FractionRing ℤ[T;T⁻¹]) i n⟩

theorem positiveDividedE_def (i : ι) (n : ℕ) :
    positiveDividedE D R i n = 1 ⊗ₜ
      ⟨_, quantumDividedPower_e_mem_integralFormPositive (K := FractionRing ℤ[T;T⁻¹]) i n⟩ := (rfl)

@[simp]
theorem positiveDividedE_zero (i : ι) : positiveDividedE D R i 0 = 1 := by
  rw [positiveDividedE_def, Algebra.TensorProduct.one_def]
  exact congrArg _ (Subtype.ext (quantumDividedPower_zero _ _))

section ToForm

variable (S : Type*) [CommRing S] [Algebra ℤ[T;T⁻¹] S] [Algebra R S] [IsScalarTower ℤ[T;T⁻¹] R S]

/-- The map `R ⊗ U_A⁺ → S ⊗ U_A`. -/
noncomputable def positiveToForm : PositiveBaseChange D R →ₐ[R] IntegralFormBaseChange D S :=
  Algebra.TensorProduct.map (Algebra.ofId R S)
    (Subalgebra.inclusion (integralFormPositive_le_integralForm D (FractionRing ℤ[T;T⁻¹])))

@[simp]
theorem positiveToForm_tmul (r : R) (x : integralFormPositive D (FractionRing ℤ[T;T⁻¹])) :
    positiveToForm D R S (r ⊗ₜ x) = algebraMap R S r ⊗ₜ
      Subalgebra.inclusion (integralFormPositive_le_integralForm D (FractionRing ℤ[T;T⁻¹])) x := by
  simp [positiveToForm, Algebra.ofId_apply]

@[simp]
theorem positiveToForm_positiveDividedE (i : ι) (n : ℕ) :
    positiveToForm D R S (positiveDividedE D R i n) = specializedDividedE D S i n := by
  rw [positiveDividedE_def, positiveToForm_tmul, map_one, specializedDividedE_def,
    Subalgebra.inclusion_mk]

end ToForm

/-! ### The Chevalley involution -/

/-- The Chevalley involution as an isomorphism `U_A⁺ ≃ U_A⁻`. -/
noncomputable def integralFormPositiveEquivNegative :
    integralFormPositive D K ≃ₐ[ℤ[T;T⁻¹]] integralFormNegative D K :=
  (((chevalleyInvolution D (laurentParameter K)).restrictScalars ℤ[T;T⁻¹]).subalgebraMap _).trans
    (Subalgebra.equivOfEq _ _ (map_chevalleyInvolution_integralFormPositive D K))

@[simp]
theorem coe_integralFormPositiveEquivNegative (x : integralFormPositive D K) :
    (integralFormPositiveEquivNegative D K x : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      chevalleyInvolution D (laurentParameter K) x :=
  (rfl)

/-- The Chevalley involution as an isomorphism `R ⊗ U_A⁺ ≃ R ⊗ U_A⁻`. -/
noncomputable def positiveEquivNegative : PositiveBaseChange D R ≃ₐ[R] NegativeBaseChange D R :=
  Algebra.TensorProduct.congr AlgEquiv.refl
    (integralFormPositiveEquivNegative D (FractionRing ℤ[T;T⁻¹]))

@[simp]
theorem positiveEquivNegative_tmul (r : R)
    (x : integralFormPositive D (FractionRing ℤ[T;T⁻¹])) :
    positiveEquivNegative D R (r ⊗ₜ x) =
      r ⊗ₜ integralFormPositiveEquivNegative D (FractionRing ℤ[T;T⁻¹]) x := by
  simp [positiveEquivNegative]

@[simp]
theorem positiveEquivNegative_positiveDividedE (i : ι) (n : ℕ) :
    positiveEquivNegative D R (positiveDividedE D R i n) = negativeDividedF D R i n := by
  rw [positiveDividedE_def, positiveEquivNegative_tmul, negativeDividedF_def]
  exact congrArg (1 ⊗ₜ ·) (Subtype.ext (by simp))

@[simp]
theorem positiveEquivNegative_symm_negativeDividedF (i : ι) (n : ℕ) :
    (positiveEquivNegative D R).symm (negativeDividedF D R i n) = positiveDividedE D R i n := by
  rw [AlgEquiv.symm_apply_eq, positiveEquivNegative_positiveDividedE]

/-! ### Generation and homomorphisms -/

/-- The `Eᵢ^(n)` generate `R ⊗ U_A⁺`. -/
theorem adjoin_range_positiveDividedE :
    Algebra.adjoin R (Set.range fun p : ι × ℕ => positiveDividedE D R p.1 p.2) = ⊤ := by
  let φ : NegativeBaseChange D R →ₐ[R] PositiveBaseChange D R := (positiveEquivNegative D R).symm
  have hφ : φ.range = ⊤ := (AlgHom.range_eq_top φ).2 (positiveEquivNegative D R).symm.surjective
  have h := congrArg (Subalgebra.map φ) (adjoin_range_negativeDividedF D R)
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, hφ] at h
  simpa [φ, Function.comp_def] using h

variable {D R}

/-- Homomorphisms from `R ⊗ U_A⁺` that agree on the `Eᵢ^(n)` are equal. -/
theorem positive_algHom_ext {B : Type*} [Semiring B] [Algebra R B]
    {f g : PositiveBaseChange D R →ₐ[R] B}
    (h : ∀ i n, f (positiveDividedE D R i n) = g (positiveDividedE D R i n)) : f = g := by
  have h' : f.comp (positiveEquivNegative D R).symm.toAlgHom =
      g.comp (positiveEquivNegative D R).symm.toAlgHom :=
    negative_algHom_ext D R fun i n => by simpa using h i n
  ext x
  simpa using DFunLike.congr_fun h' (positiveEquivNegative D R x)

/-- There is a unique homomorphism from `R ⊗ U_A⁺` with given values on the `Eᵢ^(n)` exactly when
there is a unique homomorphism from `R ⊗ U_A⁻` with these values on the `Fᵢ^(n)`. -/
theorem existsUnique_positive_algHom_iff {B : Type*} [Semiring B] [Algebra R B] {b : ι → ℕ → B} :
    (∃! f : PositiveBaseChange D R →ₐ[R] B, ∀ i n, f (positiveDividedE D R i n) = b i n) ↔
      ∃! f : NegativeBaseChange D R →ₐ[R] B, ∀ i n, f (negativeDividedF D R i n) = b i n := by
  refine ⟨fun ⟨f, hf, _⟩ => ⟨f.comp (positiveEquivNegative D R).symm.toAlgHom, ?_, ?_⟩,
    fun ⟨f, hf, _⟩ => ⟨f.comp (positiveEquivNegative D R).toAlgHom, ?_, ?_⟩⟩
  · simpa using hf
  · exact fun g hg => negative_algHom_ext D R fun i n => by simpa [hf] using hg i n
  · simpa using hf
  · exact fun g hg => positive_algHom_ext fun i n => by simpa [hf] using hg i n

end TauCeti.QuantizedEnvelopingAlgebra
