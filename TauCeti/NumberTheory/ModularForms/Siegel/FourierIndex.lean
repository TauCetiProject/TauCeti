/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.PosSemidef
public import Mathlib.Data.PNat.Defs
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.LinearAlgebra.ExtendByZero
import Mathlib.Tactic.FieldSimp

/-!
# Fourier indices for genus-two Siegel forms

At a split cusp of fixed denominator bound `D`, the Fourier indices are the positive
semidefinite binary forms with all three coefficients in `D⁻¹ℤ`. This additive monoid includes
the zero and rank-one indices. Integral determinant-one changes of variables preserve the bound,
and a bound prime to `p` forces every coefficient denominator to be prime to `p`.

At fixed denominator bound, `fourierTriple` parametrizes these indices by integral exponents
`(m,r,n)` with nonnegative outer exponents and `r² ≤ 4mn`.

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

/-- An index admissible at one denominator bound is admissible at any multiple of that bound. -/
theorem fourierIndices_le {D E : ℕ+} (h : (D : ℕ) ∣ (E : ℕ)) :
    fourierIndices D ≤ fourierIndices E := by
  intro Q hQ
  obtain ⟨hpos, ha, hb, hc⟩ := mem_fourierIndices.mp hQ
  exact mem_fourierIndices.mpr ⟨hpos, ha.trans h, hb.trans h, hc.trans h⟩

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
  have hdet : 0 < (SpecialLinearGroup.mapGL ℚ γ : Matrix (Fin 2) (Fin 2) ℚ).det := by
    rw [← GeneralLinearGroup.val_det_apply, SpecialLinearGroup.det_mapGL]
    exact zero_lt_one
  simp only [mem_fourierIndices_iff_exists_int,
    BinaryQuadraticForm.posSemidef_normalizedAction_iff hdet]
  refine Iff.and Iff.rfl ?_
  rw [BinaryQuadraticForm.normalizedAction_mapGL, algebraMap_int_eq, smul_comm]
  simpa only [Set.mem_range, eq_comm] using
    BinaryQuadraticForm.smul_mem_range_map_iff (Int.castRingHom ℚ) γ.transpose⁻¹
      (((D : ℕ) : ℚ) • Q)

section Triples

variable (D : ℕ+)

/-- Rational form corresponding to the monomial with exponents `(m,r,n)` in the
coordinates scaled to denominator `D`. The middle exponent can have either sign. -/
def fourierTriple (t : ℕ × ℤ × ℕ) : BinaryQuadraticForm ℚ :=
  ⟨t.1 / ((D : ℕ) : ℚ), t.2.1 / ((D : ℕ) : ℚ), t.2.2 / ((D : ℕ) : ℚ)⟩

/-- The three rational coefficients in terms of the scaled exponents. -/
theorem fourierTriple_eq (m n : ℕ) (r : ℤ) :
    fourierTriple D (m, r, n) =
      ⟨m / ((D : ℕ) : ℚ), r / ((D : ℕ) : ℚ), n / ((D : ℕ) : ℚ)⟩ := (rfl)

/-- Distinct monomials at a fixed denominator give distinct forms. -/
theorem fourierTriple_injective : Function.Injective (fourierTriple D) := by
  have hd : ((D : ℕ) : ℚ) ≠ 0 := by exact_mod_cast D.ne_zero
  rintro ⟨m, r, n⟩ ⟨a, b, c⟩
  simp [fourierTriple_eq, BinaryQuadraticForm.ext_iff, div_left_inj₀ hd]

/-- The discriminant inequality is the only restriction on the scaled exponents. -/
@[simp] theorem fourierTriple_mem_fourierIndices (m n : ℕ) (r : ℤ) :
    fourierTriple D (m, r, n) ∈ fourierIndices D ↔ r ^ 2 ≤ 4 * (m : ℤ) * n := by
  have hd : 0 < ((D : ℕ) : ℚ) := by exact_mod_cast D.pos
  have den (z : ℤ) : ((z : ℚ) / (D : ℕ)).den ∣ (D : ℕ) :=
    (Rat.den_dvd_iff_exists_eq_intCast_div D.ne_zero).mpr ⟨z, rfl⟩
  have denNat (a : ℕ) : ((a : ℚ) / (D : ℕ)).den ∣ (D : ℕ) := by
    simpa using den a
  simp only [mem_fourierIndices, fourierTriple_eq, BinaryQuadraticForm.discrim_def,
    discrim, den, denNat, div_nonneg (Nat.cast_nonneg _) hd.le, true_and, and_true,
    sub_nonpos]
  field_simp
  norm_cast

/-- Every admissible rational index has a triple of integral exponents. -/
theorem exists_fourierTriple_of_mem_fourierIndices {Q : BinaryQuadraticForm ℚ}
    (hQ : Q ∈ fourierIndices D) : ∃ t, fourierTriple D t = Q := by
  obtain ⟨⟨ha, hc, _⟩, h₁, h₂, h₃⟩ := mem_fourierIndices.mp hQ
  obtain ⟨m, hm⟩ := (Rat.den_dvd_iff_exists_mul_natCast_eq ha _).mp h₁
  obtain ⟨r, hr⟩ := (Rat.den_dvd_iff_exists_eq_intCast_div D.ne_zero).mp h₂
  obtain ⟨n, hn⟩ := (Rat.den_dvd_iff_exists_mul_natCast_eq hc _).mp h₃
  have hd : ((D : ℕ) : ℚ) ≠ 0 := by exact_mod_cast D.ne_zero
  refine ⟨(m, r, n), ?_⟩
  rw [fourierTriple_eq]
  exact BinaryQuadraticForm.ext ((div_eq_iff hd).mpr hm.symm) hr.symm
    ((div_eq_iff hd).mpr hn.symm)

end Triples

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
  have hRange : Set.range (Subtype.val : fourierIndices D → BinaryQuadraticForm ℚ) =
      ↑(fourierIndices D) := Subtype.range_val
  simp only [fourierCoefficientSubmodule, Function.ExtendByZero.mem_range_linearMap_iff, hRange,
    SetLike.mem_coe]

/-- Enlarging the denominator bound by divisibility also enlarges the supported coefficient
submodule. -/
theorem fourierCoefficientSubmodule_le {E : ℕ+} (h : (D : ℕ) ∣ (E : ℕ)) :
    fourierCoefficientSubmodule R M D ≤ fourierCoefficientSubmodule R M E := by
  intro f hf
  exact (mem_fourierCoefficientSubmodule R M E).mpr fun Q hQ ↦
    (mem_fourierCoefficientSubmodule R M D).mp hf Q (fun hDQ ↦ hQ (fourierIndices_le h hDQ))

/-- Zero extension identifies coefficient functions on the Fourier index monoid with the
corresponding supported functions on all rational binary forms. -/
noncomputable def extendFourierCoefficients :
    (fourierIndices D → M) ≃ₗ[R] fourierCoefficientSubmodule R M D :=
  Function.ExtendByZero.linearEquivRange R Subtype.val_injective

/-- Zero extension leaves every admissible coefficient unchanged. -/
@[simp] theorem extendFourierCoefficients_apply_coe (f : fourierIndices D → M)
    (Q : fourierIndices D) : (extendFourierCoefficients R M D f).val Q = f Q :=
  (congrFun (Function.ExtendByZero.linearEquivRange_apply R Subtype.val_injective f) Q.val).trans
    (Function.ExtendByZero.linearMap_apply_of_injective R Subtype.val_injective f Q)

/-- The inverse of zero extension restricts a supported coefficient function to the Fourier
indices. -/
@[simp] theorem extendFourierCoefficients_symm_apply (f : fourierCoefficientSubmodule R M D)
    (Q : fourierIndices D) : (extendFourierCoefficients R M D).symm f Q = f.val Q :=
  Function.ExtendByZero.linearEquivRange_symm_apply R Subtype.val_injective f Q

/-- The extended coefficient at an inadmissible index is zero. -/
@[simp] theorem extendFourierCoefficients_apply_of_notMem (f : fourierIndices D → M)
    {Q : BinaryQuadraticForm ℚ} (hQ : Q ∉ fourierIndices D) :
    (extendFourierCoefficients R M D f).val Q = 0 :=
  (mem_fourierCoefficientSubmodule R M D).mp (extendFourierCoefficients R M D f).property Q hQ

/-- A linear map on coefficients commutes with zero extension at every rational index. -/
theorem extendFourierCoefficients_comp_apply {N : Type*} [AddCommMonoid N] [Module R N]
    (g : M →ₗ[R] N) (f : fourierIndices D → M) (Q : BinaryQuadraticForm ℚ) :
    (extendFourierCoefficients R N D (g ∘ f)).val Q =
      g ((extendFourierCoefficients R M D f).val Q) := by
  calc
    _ = Function.ExtendByZero.linearMap R N Subtype.val (g ∘ f) Q :=
      congrFun (Function.ExtendByZero.linearEquivRange_apply R Subtype.val_injective (g ∘ f)) Q
    _ = g (Function.ExtendByZero.linearMap R M Subtype.val f Q) :=
      (Function.ExtendByZero.apply_linearMap R (e := Subtype.val) g f Q).symm
    _ = _ := congrArg g
      (congrFun (Function.ExtendByZero.linearEquivRange_apply R Subtype.val_injective f) Q).symm

end Coefficients

end TauCeti.SiegelModularForm
