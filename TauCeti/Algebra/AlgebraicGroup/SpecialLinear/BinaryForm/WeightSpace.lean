/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RankOne.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Character
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# The weight spaces of the binary forms

Let `R_d` be the representation of `SL₂` on the binary forms of degree `d` over a commutative ring
`R` (`TauCeti.SpecialLinear.binaryForms`). The diagonal torus `{diag(t, t⁻¹)}` acts on the monomial
`xⁱ yʲ` through `tʲ⁻ⁱ`. So the weights of `R_d` lie between `-d` and `d`. The vectors of weight `d`
are the multiples of `yᵈ` and those of weight `-d` the multiples of `xᵈ`. Dually, the functionals
of weight `d` are the multiples of the functional `δ_{xᵈ}` reading off the coefficient of `xᵈ`.

`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Character` has the dimensions of the
weight spaces over a field. This file describes their elements.

## Main results

All of the following are in the namespace `TauCeti.SpecialLinear`.

* `mem_torusWeightSpace_mvPolynomial_iff`: a polynomial has weight `n` exactly when `j - i = n` for
  each of its monomials `xⁱ yʲ`.
* `torusWeightSpace_binaryForms_eq_bot`: the integers `n` with `d < |n|` are not weights of `R_d`.
* `mem_torusWeightSpace_binaryForms_iff`: the same description for the binary forms of degree `d`.
* `mem_torusWeightSpace_binaryForms_two_mul_sub_iff`: the binary forms of weight `2i - d` are the
  multiples of `xᵈ⁻ⁱ yⁱ`. The cases of the weights `d` and `-d` are
  `mem_torusWeightSpace_binaryForms_natCast_iff` and
  `mem_torusWeightSpace_binaryForms_neg_natCast_iff`.
* `lcoeff_comp_subtype_mem_torusWeightSpace`: the functional `δ_{xᵈ}` has weight `d`.
* `eq_zero_of_mem_torusWeightSpace_dual_binaryForms_of_apply_X_zero_pow_eq_zero`: a functional of
  weight `d` on `R_d` which vanishes at `xᵈ` is zero.
* `mem_torusWeightSpace_dual_binaryForms_natCast_iff`: the functionals of weight `d` on `R_d` are
  the multiples of `δ_{xᵈ}`.
* `torusWeightSpace_binaryFormsSocle_ne_bot`: over a field, `d` is a weight of the socle of `R_d`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), II.2.16.
-/

public section

open Module

namespace TauCeti.SpecialLinear

universe u

attribute [local instance] polynomialComodule Comodule.dual

variable {R : Type u} [CommRing R] {d : ℕ} {n : ℤ}

/-- **The weights of the monomials.** A polynomial function on the standard representation of `SL₂`
has weight `n` for the diagonal torus exactly when `j - i = n` for each of its monomials
`xⁱ yʲ`. -/
theorem mem_torusWeightSpace_mvPolynomial_iff {f : MvPolynomial (Fin 2) R} :
    f ∈ torusWeightSpace (R := R) (MvPolynomial (Fin 2) R) n ↔
      ∀ s ∈ f.support, (s 1 : ℤ) - s 0 = n := by
  rw [torusWeightSpace, DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace,
    corestrict_polynomialComodule_two_diagonalTorusCoordinateMap_eq_ofWeights,
    Comodule.mem_weightSpace_ofWeights_iff]
  refine forall_congr' fun s ↦ imp_congr (by simp) ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  exact congrFun (SplitTorus.weightCharacter_injective h) ⟨0⟩

/-- **The weights of the binary forms.** A binary form of degree `d` has weight `n` exactly when
`j - i = n` for each of its monomials `xⁱ yʲ`. -/
theorem mem_torusWeightSpace_binaryForms_iff {f : binaryForms R d} :
    f ∈ torusWeightSpace (R := R) (binaryForms R d) n ↔
      ∀ s ∈ (f : MvPolynomial (Fin 2) R).support, (s 1 : ℤ) - s 0 = n := by
  rw [torusWeightSpace_eq_comap_of_injective (Subcomodule.subtype_injective (binaryForms R d)),
    Submodule.mem_comap, Comodule.Hom.coe_toLinearMap, Subcomodule.subtype_apply]
  exact mem_torusWeightSpace_mvPolynomial_iff

/-- The monomials `xⁱ yʲ` of a binary form of degree `d` have `i + j = d`. -/
private theorem add_eq_of_mem_support {f : binaryForms R d} {s : Fin 2 →₀ ℕ}
    (hs : s ∈ (f : MvPolynomial (Fin 2) R).support) : s 0 + s 1 = d :=
  (mem_binaryForms.mp f.property).add_eq_of_mem_support hs

/-- **The weights of the binary forms** of degree `d` lie between `-d` and `d`. -/
theorem torusWeightSpace_binaryForms_eq_bot (hn : (d : ℤ) < |n|) :
    torusWeightSpace (R := R) (binaryForms R d) n = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
  by_contra hf₀
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr fun h ↦ hf₀ (Subtype.ext h)
  have h₁ := mem_torusWeightSpace_binaryForms_iff.mp hf s hs
  have h₂ := add_eq_of_mem_support hs
  rcases abs_cases n with h | h <;> omega

/-- **The weight spaces of the binary forms.** The vectors of weight `2i - d` in the binary forms of
degree `d` are the multiples of the monomial `xᵈ⁻ⁱ yⁱ`. For `i > d` only the zero vector has this
weight, and `binaryFormsMonomial R d i` is zero. -/
theorem mem_torusWeightSpace_binaryForms_two_mul_sub_iff {i : ℕ} {f : binaryForms R d} :
    f ∈ torusWeightSpace (R := R) (binaryForms R d) (2 * i - d) ↔
      ∃ c : R, f = c • binaryFormsMonomial R d i := by
  rcases lt_or_ge d i with hi | hi
  · have hm : binaryFormsMonomial R d i = 0 :=
      Subtype.ext (by
        rw [coe_binaryFormsMonomial, polynomialMonomial_of_lt hi, ZeroMemClass.coe_zero])
    rw [torusWeightSpace_binaryForms_eq_bot (by rw [lt_abs]; omega), hm]
    simp
  have hm : (binaryFormsMonomial R d i : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (Finsupp.single 0 (d - i) + Finsupp.single 1 i) 1 := by
    rw [coe_binaryFormsMonomial, polynomialMonomial_eq_monomial hi]
  refine ⟨fun hf ↦ ⟨(f : MvPolynomial (Fin 2) R).coeff
    (Finsupp.single 0 (d - i) + Finsupp.single 1 i), Subtype.ext ?_⟩, ?_⟩
  · rw [SetLike.val_smul, hm, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    refine MvPolynomial.eq_monomial_of_support_subset_singleton fun s hs ↦ Finsupp.ext fun j ↦ ?_
    have h₁ := mem_torusWeightSpace_binaryForms_iff.mp hf s hs
    have h₂ := add_eq_of_mem_support hs
    fin_cases j <;> simp <;> omega
  · rintro ⟨c, rfl⟩
    refine Submodule.smul_mem _ c (mem_torusWeightSpace_binaryForms_iff.mpr fun s hs ↦ ?_)
    rw [hm] at hs
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)]
    simp
    omega

/-- The vectors of weight `d` in the binary forms of degree `d` are the multiples of `yᵈ`. -/
theorem mem_torusWeightSpace_binaryForms_natCast_iff {f : binaryForms R d} :
    f ∈ torusWeightSpace (R := R) (binaryForms R d) d ↔
      ∃ c : R, f = c • ⟨MvPolynomial.X 1 ^ d, X_one_pow_mem_binaryForms⟩ := by
  have h : binaryFormsMonomial R d d = ⟨MvPolynomial.X 1 ^ d, X_one_pow_mem_binaryForms⟩ :=
    Subtype.ext (by rw [coe_binaryFormsMonomial, polynomialMonomial_self])
  rw [← h, ← mem_torusWeightSpace_binaryForms_two_mul_sub_iff]
  congr! 2
  omega

/-- The vectors of weight `-d` in the binary forms of degree `d` are the multiples of `xᵈ`. -/
theorem mem_torusWeightSpace_binaryForms_neg_natCast_iff {f : binaryForms R d} :
    f ∈ torusWeightSpace (R := R) (binaryForms R d) (-d) ↔
      ∃ c : R, f = c • ⟨MvPolynomial.X 0 ^ d, X_zero_pow_mem_binaryForms⟩ := by
  have h : binaryFormsMonomial R d 0 = ⟨MvPolynomial.X 0 ^ d, X_zero_pow_mem_binaryForms⟩ :=
    Subtype.ext (by rw [coe_binaryFormsMonomial, polynomialMonomial_zero_right])
  rw [← h, ← mem_torusWeightSpace_binaryForms_two_mul_sub_iff]
  congr! 2
  omega

/-- **The functional `δ_{xᵈ}` has weight `d`.** The functional on the binary forms of degree `d`
which reads off the coefficient of `xᵈ` is a vector of weight `d` of the dual representation. -/
theorem lcoeff_comp_subtype_mem_torusWeightSpace (d : ℕ) :
    (MvPolynomial.lcoeff R (Finsupp.single 0 d)).comp (SMulMemClass.subtype (binaryForms R d)) ∈
      torusWeightSpace (R := R) (Dual R (binaryForms R d)) d := by
  rw [mem_torusWeightSpace_dual_iff]
  intro m hm f hf
  by_contra h
  exact hm (by simpa using (mem_torusWeightSpace_binaryForms_iff.mp hf _
    (MvPolynomial.mem_support_iff.mpr h)).symm)

/-- A functional of weight `d` on the binary forms of degree `d` which vanishes at `xᵈ` is zero. -/
theorem eq_zero_of_mem_torusWeightSpace_dual_binaryForms_of_apply_X_zero_pow_eq_zero
    {φ : Dual R (binaryForms R d)}
    (hφ : φ ∈ torusWeightSpace (R := R) (Dual R (binaryForms R d)) d)
    (h : φ ⟨MvPolynomial.X 0 ^ d, X_zero_pow_mem_binaryForms⟩ = 0) : φ = 0 := by
  refine Submodule.hom_ext_of_iSup_eq_top (iSup_torusWeightSpace_eq_top (R := R) (binaryForms R d))
    fun n f hf ↦ ?_
  rw [LinearMap.zero_apply]
  by_cases hn : n = -d
  · obtain ⟨c, rfl⟩ := mem_torusWeightSpace_binaryForms_neg_natCast_iff.mp (hn ▸ hf)
    rw [map_smul, h, smul_zero]
  · exact mem_torusWeightSpace_dual_iff.mp hφ n hn f hf

/-- The functionals of weight `d` on the binary forms of degree `d` are the multiples of the
functional `δ_{xᵈ}` which reads off the coefficient of `xᵈ`. -/
theorem mem_torusWeightSpace_dual_binaryForms_natCast_iff {φ : Dual R (binaryForms R d)} :
    φ ∈ torusWeightSpace (R := R) (Dual R (binaryForms R d)) d ↔
      ∃ c : R, φ = c • (MvPolynomial.lcoeff R (Finsupp.single 0 d)).comp
        (SMulMemClass.subtype (binaryForms R d)) := by
  classical
  have hδ := lcoeff_comp_subtype_mem_torusWeightSpace (R := R) d
  refine ⟨fun hφ ↦ ⟨φ ⟨MvPolynomial.X 0 ^ d, X_zero_pow_mem_binaryForms⟩, sub_eq_zero.mp <|
    eq_zero_of_mem_torusWeightSpace_dual_binaryForms_of_apply_X_zero_pow_eq_zero
      (Submodule.sub_mem _ hφ (Submodule.smul_mem _ _ hδ)) ?_⟩, ?_⟩
  · simp [MvPolynomial.coeff_X_pow]
  · rintro ⟨c, rfl⟩
    exact Submodule.smul_mem _ c hδ

section Field

variable {k : Type u} [Field k]

/-- The weight `d` occurs in the socle of the binary forms of degree `d`: it is the weight of
`yᵈ`. -/
theorem torusWeightSpace_binaryFormsSocle_ne_bot (d : ℕ) :
    torusWeightSpace (R := k) (binaryFormsSocle k d) d ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).mpr ⟨⟨_, X_one_pow_mem_binaryFormsSocle⟩, ?_,
    mk_X_one_pow_ne_zero X_one_pow_mem_binaryFormsSocle⟩
  rw [torusWeightSpace_eq_comap_of_injective (Subcomodule.subtype_injective (binaryFormsSocle k d)),
    Submodule.mem_comap, Comodule.Hom.coe_toLinearMap, Subcomodule.subtype_apply,
    mem_torusWeightSpace_mvPolynomial_iff]
  intro s hs
  rw [MvPolynomial.support_X_pow, Finset.mem_singleton] at hs
  rw [hs]
  simp

end Field

end TauCeti.SpecialLinear
