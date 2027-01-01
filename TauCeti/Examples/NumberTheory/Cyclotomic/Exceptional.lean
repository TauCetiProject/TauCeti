/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Exceptional
public import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.Padics.Squares
import TauCeti.RingTheory.RootsOfUnity.Eighth

/-!
# Checks for exceptional fields

* `ℚ` is exceptional, but `ℚ(i)` is not: exceptionality does not pass to extensions.
* `ℚ(√-7)` is totally imaginary and exceptional, so exceptionality is not the existence of a real
  place.
* `ℚ(√-2)` is totally imaginary, does not contain `i`, and is not exceptional, so exceptionality is
  not the absence of `i`.
* A field of positive characteristic is not exceptional, and neither is `ℝ`, although complex
  conjugation inverts all its roots of unity: the real-place criterion needs a number field.
* `ℚ_2` and `ℚ_2(√2)` are exceptional, but `ℚ_2(√-2)` is not. Both quadratic extensions are totally
  ramified of discriminant `8` up to a unit, so exceptionality is not determined by the
  ramification.

Weibel's *K-book* (Chapter VI, the remarks following Proposition 2.3) counts `ℝ` among the
exceptional fields; under the definition, which asks for noncyclic Galois groups
`Gal(F(μ_{2^ν}) / F)` at large `ν`, it is not, as these groups have at most two elements.
-/

public section

open NumberField

namespace TauCeti.Examples.CyclotomicExceptional

example : IsExceptional ℚ := .rat

example : ¬ IsExceptional (CyclotomicField 4 ℚ) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  exact IsExceptional.not_of_sqrt_neg_one_mem (IsCyclotomicExtension.isSquare_neg_one ℚ _)

section SqrtNegSeven

/-- `-7` is not a square, so `QuadraticAlgebra ℚ (-7) 0` is the number field `ℚ(√-7)`. -/
local instance factNotIsSquareNegSeven : Fact (¬ IsSquare (-7 : ℤ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

example : IsTotallyComplex (QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0) :=
  QuadraticAlgebra.isTotallyComplex_iff.2 (by norm_num)

example : IsExceptional (QuadraticAlgebra ℚ ((-7 : ℤ) : ℚ) 0) := by
  refine IsExceptional.of_odd_discr ?_
  rw [QuadraticAlgebra.discr_eq_of_mod_four_eq_one
    (Int.prime_iff_natAbs_prime.2 (by exact Nat.prime_seven)).squarefree (by decide)]
  decide

end SqrtNegSeven

section SqrtNegTwo

/-- `-2` is not a square, so `QuadraticAlgebra ℚ (-2) 0` is the number field `ℚ(√-2)`. -/
local instance factNotIsSquareNegTwo : Fact (¬ IsSquare (-2 : ℚ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

example : IsTotallyComplex (QuadraticAlgebra ℚ (-2) 0) :=
  QuadraticAlgebra.isTotallyComplex_iff.2 (by norm_num)

/-- The element `√-2` of `ℚ(√-2)` is a square root of `-2`. -/
theorem isSquare_neg_two : IsSquare (-2 : QuadraticAlgebra ℚ (-2) 0) :=
  ⟨QuadraticAlgebra.omega, by rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap]; simp⟩

/-- The field `ℚ(√-2)` contains no square root of `-1`: it would give a primitive eighth root of
unity, of degree `4` over `ℚ`. -/
theorem not_isSquare_neg_one_sqrtNegTwo : ¬ IsSquare (-1 : QuadraticAlgebra ℚ (-2) 0) := fun h ↦ by
  obtain ⟨x, hx⟩ := h.exists_sq
  obtain ⟨s, hs⟩ := isSquare_neg_two.exists_sq
  have hζ := isPrimitiveRoot_one_add_div_of_sq_eq_neg_one_of_sq_eq_neg_two hx.symm hs.symm
  have h := hζ.lcm_totient_le_finrank_rat hζ
  rw [QuadraticAlgebra.finrank_eq_two] at h
  exact absurd h (by decide)

example : ¬ IsExceptional (QuadraticAlgebra ℚ (-2) 0) :=
  IsExceptional.not_of_sqrt_neg_two_mem isSquare_neg_two

end SqrtNegTwo

example : ¬ IsExceptional (ZMod 3) := IsExceptional.not_of_charP 3 three_ne_zero

/-- The cyclotomic extensions of `ℝ` embed in `ℂ`, so their Galois groups have at most two elements
and are cyclic. -/
example : ¬ IsExceptional ℝ := by
  intro h
  obtain ⟨ν, hν⟩ := h.eventually_not_isCyclic.exists
  have := IsCyclotomicExtension.isGalois {2 ^ ν} ℝ (CyclotomicField (2 ^ ν) ℝ)
  have := IsCyclotomicExtension.finiteDimensional {2 ^ ν} ℝ (CyclotomicField (2 ^ ν) ℝ)
  refine hν (isCyclic_of_natCard_le_two ?_)
  rw [IsGalois.card_aut_eq_finrank]
  exact (LinearMap.finrank_le_finrank_of_injective (f := (IsAlgClosed.lift :
    CyclotomicField (2 ^ ν) ℝ →ₐ[ℝ] ℂ).toLinearMap) (RingHom.injective _)).trans
    Complex.finrank_real_complex.le

section PadicTwo

/-- **`ℚ_2` is exceptional.** -/
theorem isExceptional_ratPadic_two : IsExceptional ℚ_[2] :=
  .of_irreducible_cyclotomic le_rfl (irreducible_cyclotomic_prime_pow_ratPadic 2 3)

/-- `2` is not a square in `ℚ_2`, as it has odd valuation. -/
theorem not_isSquare_two_ratPadic : ¬ IsSquare (2 : ℚ_[2]) :=
  Padic.not_isSquare_of_odd_valuation_of_norm_eq (y := (2 : ℕ)) (by simp) (by simp)

/-- `-2` is not a square in `ℚ_2`, as it has odd valuation. -/
theorem not_isSquare_neg_two_ratPadic : ¬ IsSquare (-2 : ℚ_[2]) :=
  Padic.not_isSquare_of_odd_valuation_of_norm_eq (y := (2 : ℕ)) (by simp) (by simp)

section Quadratic

variable {F : Type*} [Field F] [Algebra ℚ_[2] F]

/-- A quadratic extension of `ℚ_2` containing a square root of `2` or of `-2` contains no square
root of `-1`: it would contain a primitive eighth root of unity, of degree `4` over `ℚ_2`. -/
theorem not_isSquare_neg_one_of_finrank_eq_two (hF : Module.finrank ℚ_[2] F = 2)
    (h : IsSquare (2 : F) ∨ IsSquare (-2 : F)) : ¬ IsSquare (-1 : F) := fun h1 ↦ by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[2] F).injective
  have : IsCyclotomicExtension {4} F (CyclotomicField 4 F) :=
    CyclotomicField.isCyclotomicExtension 4 F
  have : FiniteDimensional ℚ_[2] F := .of_finrank_pos (by omega)
  have : FiniteDimensional F (CyclotomicField 4 F) :=
    IsCyclotomicExtension.finiteDimensional {4} F _
  have : FiniteDimensional ℚ_[2] (CyclotomicField 4 F) := .trans ℚ_[2] F _
  obtain ⟨ζ, hζ⟩ : ∃ ζ : CyclotomicField 4 F, IsPrimitiveRoot ζ (2 ^ 3) :=
    IsCyclotomicExtension.exists_isPrimitiveRoot_eight _ h
  have hle := hζ.lcm_totient_le_finrank hζ
    (by simpa only [Nat.lcm_self] using irreducible_cyclotomic_prime_pow_ratPadic 2 3)
  rw [← Module.finrank_mul_finrank ℚ_[2] F, hF,
    (IsCyclotomicExtension.finrank_four_eq_one_iff F _).2 h1] at hle
  exact absurd hle (by decide)

/-- For a quadratic extension `F` of `ℚ_2` the field `F(μ₄)` contains no primitive sixteenth root of
unity, as these have degree `8` over `ℚ_2`. -/
theorem not_isPrimitiveRoot_sixteen_of_finrank_eq_two (hF : Module.finrank ℚ_[2] F = 2)
    (E : Type*) [Field E] [Algebra F E] [IsCyclotomicExtension {4} F E] (ξ : E) :
    ¬ IsPrimitiveRoot ξ (2 ^ (3 + 1)) := fun hξ ↦ by
  let _ : Algebra ℚ_[2] E := ((algebraMap F E).comp (algebraMap ℚ_[2] F)).toAlgebra
  have : IsScalarTower ℚ_[2] F E := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[2] F := .of_finrank_pos (by omega)
  have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {4} F E
  have : FiniteDimensional ℚ_[2] E := .trans ℚ_[2] F E
  have hle := hξ.lcm_totient_le_finrank hξ
    (by simpa only [Nat.lcm_self] using irreducible_cyclotomic_prime_pow_ratPadic 2 4)
  rw [← Module.finrank_mul_finrank ℚ_[2] F E, hF] at hle
  have h4 := IsCyclotomicExtension.finrank_le_totient (n := 4) F E
  rw [show Nat.totient 4 = 2 by decide] at h4
  rw [show Nat.totient (Nat.lcm (2 ^ (3 + 1)) (2 ^ (3 + 1))) = 8 by decide] at hle
  omega

end Quadratic

section SqrtTwoPadic

/-- `2` is not a square in `ℚ_2`, so `QuadraticAlgebra ℚ_[2] 2 0` is the field `ℚ_2(√2)`. -/
local instance factNotIsSquareTwoPadic : Fact (¬ IsSquare (2 : ℚ_[2])) :=
  ⟨not_isSquare_two_ratPadic⟩

private theorem omega_mul_omega_sqrtTwoPadic :
    (QuadraticAlgebra.omega * QuadraticAlgebra.omega : QuadraticAlgebra ℚ_[2] 2 0) = 2 := by
  rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_ofNat, map_zero, zero_mul, add_zero]

/-- The element `√2` of `ℚ_2(√2)` is a square root of `2`. -/
theorem isSquare_two_sqrtTwoPadic : IsSquare (2 : QuadraticAlgebra ℚ_[2] 2 0) :=
  ⟨_, omega_mul_omega_sqrtTwoPadic.symm⟩

/-- Some automorphism of `ℚ_2(√2, μ₁₆) / ℚ_2(√2)` inverts the sixteenth roots of unity: an
automorphism over `ℚ_2` inverting them fixes `√2 = ζ₈ + ζ₈⁻¹`. -/
private theorem exists_apply_eq_inv_sqrtTwoPadic (L : Type*) [Field L]
    [Algebra (QuadraticAlgebra ℚ_[2] 2 0) L]
    [IsCyclotomicExtension {2 ^ 4} (QuadraticAlgebra ℚ_[2] 2 0) L] :
    ∃ σ : Gal(L/QuadraticAlgebra ℚ_[2] 2 0), ∀ x : L, x ^ 2 ^ 4 = 1 → σ x = x⁻¹ := by
  let F := QuadraticAlgebra ℚ_[2] 2 0
  let Ω := AlgebraicClosure F
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[2] F).injective
  have : Algebra.IsAlgebraic ℚ_[2] Ω := .trans ℚ_[2] F Ω
  have : Normal ℚ_[2] Ω := (inferInstance : IsAlgClosure ℚ_[2] Ω).normal
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (2 ^ 4)
  obtain ⟨σ, hσ⟩ := (hζ.exists_apply_eq_inv_iff_aeval_inv_of_normal (F := ℚ_[2])).2
    ((hζ.exists_apply_eq_inv_iff_aeval_inv _).1
      (isExceptional_ratPadic_two.exists_apply_eq_inv 4 (CyclotomicField (2 ^ 4) ℚ_[2])))
  -- The square of `ζ ^ 2 + ζ⁻¹ ^ 2` is `2`, so this element is `√2` or `-√2`, and `σ` fixes it.
  set t := algebraMap F Ω QuadraticAlgebra.omega with ht
  have h8 : ζ ^ 8 = -1 :=
    (hζ.pow (by norm_num) (by norm_num : 2 ^ 4 = 8 * 2)).eq_neg_one_of_two_right
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have hsq : t ^ 2 = (ζ ^ 2 + ζ⁻¹ ^ 2) ^ 2 := by
    rw [ht, ← map_pow, sq, omega_mul_omega_sqrtTwoPadic, map_ofNat]
    field_simp
    linear_combination -h8
  have hσt : σ t = t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h <;>
      simp only [h, map_neg, map_add, map_pow, map_inv₀, hσ ζ hζ.pow_eq_one, inv_inv, add_comm]
  have hσF : (σ : Ω →ₐ[ℚ_[2]] Ω).comp (IsScalarTower.toAlgHom ℚ_[2] F Ω) =
      IsScalarTower.toAlgHom ℚ_[2] F Ω := QuadraticAlgebra.algHom_ext hσt
  let τ : Gal(Ω/F) := .ofCommutes σ.toRingEquiv fun x ↦ DFunLike.congr_fun hσF x
  exact (hζ.exists_apply_eq_inv_iff_aeval_inv L).2
    (hζ.exists_apply_eq_inv_iff_aeval_inv_of_normal.1 ⟨τ, hσ⟩)

/-- **`ℚ_2(√2)` is exceptional.** The Galois group of `ℚ_2(√2, μ₁₆) / ℚ_2(√2)` has order `4` and
contains an automorphism inverting the sixteenth roots of unity. -/
theorem isExceptional_sqrtTwoPadic : IsExceptional (QuadraticAlgebra ℚ_[2] 2 0) := by
  let F := QuadraticAlgebra ℚ_[2] 2 0
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[2] F).injective
  have hF : Module.finrank ℚ_[2] F = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have h2 : IsSquare (2 : F) ∨ IsSquare (-2 : F) := .inl isSquare_two_sqrtTwoPadic
  let E := CyclotomicField 4 F
  have : IsCyclotomicExtension {4} F E := CyclotomicField.isCyclotomicExtension 4 F
  have : IsCyclotomicExtension {2 ^ 2} F E := CyclotomicField.isCyclotomicExtension 4 F
  let L := CyclotomicField (2 ^ 4) F
  have : IsGalois F L := IsCyclotomicExtension.isGalois {2 ^ 4} F L
  have : FiniteDimensional F L := IsCyclotomicExtension.finiteDimensional {2 ^ 4} F L
  obtain ⟨ζ, hζ⟩ : ∃ ζ : E, IsPrimitiveRoot ζ (2 ^ 3) :=
    IsCyclotomicExtension.exists_isPrimitiveRoot_eight E h2
  refine .of_not_isCyclic 4 L <| (IsCyclotomicExtension.not_isCyclic_aut_two_pow_iff F L).2
    ⟨exists_apply_eq_inv_sqrtTwoPadic L, ?_⟩
  rw [IsGalois.card_aut_eq_finrank,
    IsCyclotomicExtension.finrank_prime_pow_eq_finrank_mul_pow_sub (ν := 4) Nat.prime_two
      two_ne_zero (by norm_num) (by norm_num) hζ
      (not_isPrimitiveRoot_sixteen_of_finrank_eq_two hF E) L,
    IsCyclotomicExtension.finrank_four_eq_two (not_isSquare_neg_one_of_finrank_eq_two hF h2) E]
  norm_num

end SqrtTwoPadic

section SqrtNegTwoPadic

/-- `-2` is not a square in `ℚ_2`, so `QuadraticAlgebra ℚ_[2] (-2) 0` is the field `ℚ_2(√-2)`. -/
local instance factNotIsSquareNegTwoPadic : Fact (¬ IsSquare (-2 : ℚ_[2])) :=
  ⟨not_isSquare_neg_two_ratPadic⟩

/-- The element `√-2` of `ℚ_2(√-2)` is a square root of `-2`. -/
theorem isSquare_neg_two_sqrtNegTwoPadic : IsSquare (-2 : QuadraticAlgebra ℚ_[2] (-2) 0) :=
  ⟨QuadraticAlgebra.omega, by
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_neg, map_ofNat, map_zero, zero_mul,
      add_zero]⟩

example : ¬ IsExceptional (QuadraticAlgebra ℚ_[2] (-2) 0) :=
  IsExceptional.not_of_sqrt_neg_two_mem isSquare_neg_two_sqrtNegTwoPadic

end SqrtNegTwoPadic

end PadicTwo

end TauCeti.Examples.CyclotomicExceptional
