/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.PosSemidef
public import Mathlib.Data.PNat.Defs
import Mathlib.LinearAlgebra.Pi
import TauCeti.Data.Rat.NumDenDvd

/-!
# Fourier indices for genus-two Siegel forms

At a split cusp of fixed denominator bound `D`, the Fourier indices are the positive
semidefinite binary forms with all three coefficients in `D⁻¹ℤ`. This additive monoid includes
the zero and rank-one indices. Integral determinant-one changes of variables preserve the bound,
and a bound prime to `p` forces every coefficient denominator to be prime to `p`.

Zero extension identifies coefficient functions on the index monoid with functions on rational
binary forms that vanish outside it. This allows evaluation at the rational indices produced by
Hecke operators, using the same convention for any coefficient module.

## References

Calegari–Geraghty, *Minimal modularity lifting for nonregular symplectic representations*
(2020), §8.2, pp. 56–57 (internal pagination).
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti.SiegelModularForm

/-- Genus-two Fourier indices at denominator bound `D`, as an additive submonoid of rational
binary quadratic forms. -/
def fourierIndices (D : ℕ+) : AddSubmonoid (BinaryQuadraticForm ℚ) where
  carrier := {Q | Q.PosSemidef ∧ Q.a.den ∣ (D : ℕ) ∧ Q.b.den ∣ (D : ℕ) ∧ Q.c.den ∣ (D : ℕ)}
  zero_mem' := ⟨BinaryQuadraticForm.PosSemidef.zero, by simp⟩
  add_mem' {Q P} hQ hP := by
    obtain ⟨hQ, ha, hb, hc⟩ := hQ
    obtain ⟨hP, ha', hb', hc'⟩ := hP
    refine ⟨hQ.add hP, ?_, ?_, ?_⟩
    · simpa using (Rat.add_den_dvd_lcm Q.a P.a).trans (Nat.lcm_dvd ha ha')
    · simpa using (Rat.add_den_dvd_lcm Q.b P.b).trans (Nat.lcm_dvd hb hb')
    · simpa using (Rat.add_den_dvd_lcm Q.c P.c).trans (Nat.lcm_dvd hc hc')

/-- A Fourier index has nonnegative diagonal coefficients, nonpositive discriminant, and all
three reduced denominators dividing the bound. -/
@[simp low] theorem mem_fourierIndices {D : ℕ+} {Q : BinaryQuadraticForm ℚ} :
    Q ∈ fourierIndices D ↔
      (0 ≤ Q.a ∧ 0 ≤ Q.c ∧ Q.discrim ≤ 0) ∧
        Q.a.den ∣ (D : ℕ) ∧ Q.b.den ∣ (D : ℕ) ∧ Q.c.den ∣ (D : ℕ) :=
  (Q.posSemidef_iff).and Iff.rfl

/-- The denominator condition on a positive semidefinite Fourier index says that multiplying the
form by the bound gives an integral binary quadratic form. -/
theorem mem_fourierIndices_iff_exists_int {D : ℕ+} {Q : BinaryQuadraticForm ℚ} :
    Q ∈ fourierIndices D ↔
      Q.PosSemidef ∧
        ∃ P : BinaryQuadraticForm ℤ, ((D : ℕ) : ℚ) • Q = P.map (Int.castRingHom ℚ) := by
  have h (q : ℚ) : q.den ∣ (D : ℕ) ↔ ∃ m : ℤ, (D : ℕ) * q = (m : ℚ) := by
    simpa only [Int.natCast_dvd_natCast, Int.cast_natCast, mul_comm] using
      Rat.den_dvd_iff_exists_mul_intCast_eq q (D : ℕ)
  rw [mem_fourierIndices, ← Q.posSemidef_iff, h Q.a, h Q.b, h Q.c]
  apply Iff.and Iff.rfl
  simp only [BinaryQuadraticForm.ext_iff, BinaryQuadraticForm.smul_a', BinaryQuadraticForm.smul_b',
    BinaryQuadraticForm.smul_c', BinaryQuadraticForm.map_a, BinaryQuadraticForm.map_b,
    BinaryQuadraticForm.map_c, smul_eq_mul, Int.coe_castRingHom]
  exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ ↦ ⟨⟨a, b, c⟩, ha, hb, hc⟩,
    fun ⟨P, ha, hb, hc⟩ ↦ ⟨⟨P.a, ha⟩, ⟨P.b, hb⟩, ⟨P.c, hc⟩⟩⟩

/-- A bound prime to `p` makes the denominator of each Fourier-index coefficient prime to `p`. -/
theorem coprime_den_of_mem_fourierIndices {p : ℕ} {D : ℕ+} {Q : BinaryQuadraticForm ℚ}
    (hQ : Q ∈ fourierIndices D) (hD : p.Coprime (D : ℕ)) :
    p.Coprime Q.a.den ∧ p.Coprime Q.b.den ∧ p.Coprime Q.c.den := by
  obtain ⟨_, ha, hb, hc⟩ := mem_fourierIndices.mp hQ
  exact ⟨hD.of_dvd_right ha, hD.of_dvd_right hb, hD.of_dvd_right hc⟩

/-- A normalized change of variables by an integral determinant-one matrix preserves and
reflects admissibility at the same denominator bound. -/
@[simp] theorem mem_fourierIndices_normalizedAction_mapGL_iff {D : ℕ+}
    {Q : BinaryQuadraticForm ℚ} (γ : SL(2, ℤ)) :
    Q.normalizedAction (SpecialLinearGroup.mapGL ℚ γ) ∈ fourierIndices D ↔
      Q ∈ fourierIndices D := by
  have hdet : 0 < ((SpecialLinearGroup.mapGL ℚ γ).det : ℚ) := by simp
  simp only [mem_fourierIndices_iff_exists_int,
    BinaryQuadraticForm.posSemidef_normalizedAction_iff hdet]
  refine Iff.and Iff.rfl ?_
  have hγ : ∀ P : BinaryQuadraticForm ℚ,
      P.normalizedAction (SpecialLinearGroup.mapGL ℚ γ) =
        SpecialLinearGroup.map (Int.castRingHom ℚ) (SpecialLinearGroup.transpose γ)⁻¹ • P := by
    intro P
    rw [SpecialLinearGroup.mapGL, MonoidHom.comp_apply,
      BinaryQuadraticForm.normalizedAction_coe_specialLinearGroup, map_inv]
    -- Entrywise coefficient casting commutes definitionally with transposition.
    rfl
  rw [hγ, smul_comm]
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨SpecialLinearGroup.transpose γ • P, ?_⟩
    rw [← BinaryQuadraticForm.smul_map, ← hP, ← mul_smul, ← map_mul, mul_inv_cancel,
      map_one, one_smul]
  · rintro ⟨P, hP⟩
    exact ⟨(SpecialLinearGroup.transpose γ)⁻¹ • P, by rw [hP, BinaryQuadraticForm.smul_map]⟩

section Coefficients

variable (R : Type*) [Semiring R] (M : Type*) [AddCommMonoid M] [Module R M] (D : ℕ+)

/-- The submodule of functions on rational binary forms supported on the Fourier indices of
denominator bound `D`. -/
noncomputable def fourierCoefficientSubmodule : Submodule R (BinaryQuadraticForm ℚ → M) :=
  LinearMap.range <|
    Function.ExtendByZero.linearMap R M (Subtype.val : fourierIndices D → BinaryQuadraticForm ℚ)

/-- Membership in the Fourier coefficient submodule means vanishing at inadmissible indices. -/
@[simp] theorem mem_fourierCoefficientSubmodule {f : BinaryQuadraticForm ℚ → M} :
    f ∈ fourierCoefficientSubmodule R M D ↔ ∀ Q ∉ fourierIndices D, f Q = 0 := by
  have outside {Q : BinaryQuadraticForm ℚ} (hQ : Q ∉ fourierIndices D) :
      ¬∃ A : fourierIndices D, A.val = Q := by
    rw [← Set.mem_range, Subtype.range_val]
    exact hQ
  rw [fourierCoefficientSubmodule, LinearMap.mem_range]
  constructor
  · rintro ⟨g, rfl⟩ Q hQ
    exact Function.extend_apply' (f := Subtype.val) g (0 : BinaryQuadraticForm ℚ → M) Q (outside hQ)
  · intro hf
    refine ⟨fun Q ↦ f Q, funext fun Q ↦ ?_⟩
    by_cases hQ : Q ∈ fourierIndices D
    · exact Subtype.val_injective.extend_apply (fun (Q : fourierIndices D) ↦ f Q) 0 ⟨Q, hQ⟩
    · calc
        _ = 0 := Function.extend_apply' (f := Subtype.val) (fun A : fourierIndices D ↦ f A)
          (0 : BinaryQuadraticForm ℚ → M) Q (outside hQ)
        _ = f Q := (hf Q hQ).symm

/-- Zero extension identifies coefficient functions on the Fourier index monoid with the
corresponding supported functions on all rational binary forms. -/
noncomputable def extendFourierCoefficients :
    (fourierIndices D → M) ≃ₗ[R] fourierCoefficientSubmodule R M D :=
  LinearEquiv.ofInjective (Function.ExtendByZero.linearMap R M
    (Subtype.val : fourierIndices D → BinaryQuadraticForm ℚ)) fun f g h ↦ by
      funext Q
      simpa only [Function.ExtendByZero.linearMap_apply, Subtype.val_injective.extend_apply] using
        congrFun h Q.val

/-- Zero extension leaves every admissible coefficient unchanged. -/
@[simp] theorem extendFourierCoefficients_apply_coe (f : fourierIndices D → M)
    (Q : fourierIndices D) : (extendFourierCoefficients R M D f).val Q = f Q :=
  Subtype.val_injective.extend_apply f 0 Q

/-- The inverse of zero extension restricts a supported coefficient function to the Fourier
indices. -/
@[simp] theorem extendFourierCoefficients_symm_apply (f : fourierCoefficientSubmodule R M D)
    (Q : fourierIndices D) : (extendFourierCoefficients R M D).symm f Q = f.val Q := by
  rw [← extendFourierCoefficients_apply_coe R M D ((extendFourierCoefficients R M D).symm f) Q,
    LinearEquiv.apply_symm_apply]

/-- The extended coefficient at an inadmissible index is zero. -/
theorem extendFourierCoefficients_apply_of_not_mem (f : fourierIndices D → M)
    {Q : BinaryQuadraticForm ℚ} (hQ : Q ∉ fourierIndices D) :
    (extendFourierCoefficients R M D f).val Q = 0 :=
  (mem_fourierCoefficientSubmodule R M D).mp (extendFourierCoefficients R M D f).property Q hQ

end Coefficients

end TauCeti.SiegelModularForm
