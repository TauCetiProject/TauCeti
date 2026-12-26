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
* `exists_eq_smul_X_one_pow_of_mem_torusWeightSpace` and
  `exists_eq_smul_X_zero_pow_of_mem_torusWeightSpace`: the binary forms of weights `d` and `-d`.
* `lcoeff_comp_subtype_mem_torusWeightSpace`: the functional `δ_{xᵈ}` has weight `d`.
* `eq_zero_of_mem_torusWeightSpace_dual_of_apply_eq_zero`: a functional of weight `d` on `R_d` which
  vanishes at `xᵈ` is zero.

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

/-- In a binary form of weight `n`, each monomial `xⁱ yʲ` has `j - i = n`. -/
theorem sub_eq_of_mem_support_of_mem_torusWeightSpace {f : binaryForms R d}
    (hf : f ∈ torusWeightSpace (R := R) (binaryForms R d) n) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ (f : MvPolynomial (Fin 2) R).support) : (s 1 : ℤ) - s 0 = n := by
  have h := DiagonalizableGroup.map_mem_weightSpace _ (Subcomodule.subtype (binaryForms R d)) hf
  rw [Subcomodule.subtype_apply] at h
  exact mem_torusWeightSpace_mvPolynomial_iff.mp h s hs

/-- The monomials `xⁱ yʲ` of a binary form of degree `d` have `i + j = d`. -/
private theorem add_eq_of_mem_support {f : binaryForms R d} {s : Fin 2 →₀ ℕ}
    (hs : s ∈ (f : MvPolynomial (Fin 2) R).support) : s 0 + s 1 = d :=
  (mem_binaryForms.mp f.property).add_eq_of_mem_support hs

/-- A binary form whose only monomial is `X i ^ d` is a multiple of it. -/
private theorem eq_smul_X_pow {f : binaryForms R d} {i : Fin 2}
    (hf : ∀ s ∈ (f : MvPolynomial (Fin 2) R).support, s = Finsupp.single i d) :
    f = (f : MvPolynomial (Fin 2) R).coeff (Finsupp.single i d) •
      ⟨MvPolynomial.X i ^ d, mem_binaryForms.mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩ := by
  classical
  refine Subtype.ext (MvPolynomial.ext _ _ fun s ↦ ?_)
  rw [SetLike.val_smul, AddMonoidAlgebra.coeff_smul, smul_apply, MvPolynomial.coeff_X_pow]
  by_cases hs : s = Finsupp.single i d
  · simp [hs]
  · rw [ite_eq_right hs, smul_zero]
    exact MvPolynomial.notMem_support_iff.mp fun h ↦ hs (hf s h)

/-- **The weights of the binary forms** of degree `d` lie between `-d` and `d`. -/
theorem torusWeightSpace_binaryForms_eq_bot (hn : (d : ℤ) < |n|) :
    torusWeightSpace (R := R) (binaryForms R d) n = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
  by_contra hf₀
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr fun h ↦ hf₀ (Subtype.ext h)
  have h₁ := sub_eq_of_mem_support_of_mem_torusWeightSpace hf hs
  have h₂ := add_eq_of_mem_support hs
  rcases abs_cases n with h | h <;> omega

/-- A binary form of degree `d` and weight `d` is a multiple of `yᵈ`. -/
theorem exists_eq_smul_X_one_pow_of_mem_torusWeightSpace {f : binaryForms R d}
    (hf : f ∈ torusWeightSpace (R := R) (binaryForms R d) d) :
    ∃ c : R, f = c • ⟨MvPolynomial.X 1 ^ d, X_one_pow_mem_binaryForms⟩ := by
  refine ⟨_, eq_smul_X_pow (i := 1) fun s hs ↦ ?_⟩
  have h₁ := sub_eq_of_mem_support_of_mem_torusWeightSpace hf hs
  have h₂ := add_eq_of_mem_support hs
  refine Finsupp.ext fun j ↦ ?_
  fin_cases j <;> simp <;> omega

/-- A binary form of degree `d` and weight `-d` is a multiple of `xᵈ`. -/
theorem exists_eq_smul_X_zero_pow_of_mem_torusWeightSpace {f : binaryForms R d}
    (hf : f ∈ torusWeightSpace (R := R) (binaryForms R d) (-d)) :
    ∃ c : R, f = c • ⟨MvPolynomial.X 0 ^ d, X_zero_pow_mem_binaryForms⟩ := by
  refine ⟨_, eq_smul_X_pow (i := 0) fun s hs ↦ ?_⟩
  have h₁ := sub_eq_of_mem_support_of_mem_torusWeightSpace hf hs
  have h₂ := add_eq_of_mem_support hs
  refine Finsupp.ext fun j ↦ ?_
  fin_cases j <;> simp <;> omega

/-- **The functional `δ_{xᵈ}` has weight `d`.** The functional on the binary forms of degree `d`
which reads off the coefficient of `xᵈ` is a vector of weight `d` of the dual representation. -/
theorem lcoeff_comp_subtype_mem_torusWeightSpace (d : ℕ) :
    (MvPolynomial.lcoeff R (Finsupp.single 0 d)).comp (SMulMemClass.subtype (binaryForms R d)) ∈
      torusWeightSpace (R := R) (Dual R (binaryForms R d)) d := by
  rw [mem_torusWeightSpace_dual_iff]
  intro m hm f hf
  by_contra h
  exact hm (by simpa using (sub_eq_of_mem_support_of_mem_torusWeightSpace hf
    (MvPolynomial.mem_support_iff.mpr h)).symm)

/-- A functional of weight `d` on the binary forms of degree `d` which vanishes at `xᵈ` is zero. -/
theorem eq_zero_of_mem_torusWeightSpace_dual_of_apply_eq_zero {φ : Dual R (binaryForms R d)}
    (hφ : φ ∈ torusWeightSpace (R := R) (Dual R (binaryForms R d)) d)
    (h : φ ⟨MvPolynomial.X 0 ^ d, X_zero_pow_mem_binaryForms⟩ = 0) : φ = 0 := by
  refine LinearMap.ext fun f ↦ ?_
  have hf : f ∈ ⨆ n, torusWeightSpace (R := R) (binaryForms R d) n :=
    iSup_torusWeightSpace_eq_top (R := R) (binaryForms R d) ▸ Submodule.mem_top
  induction hf using Submodule.iSup_induction' with
  | zero => simp
  | add f g _ _ hf hg => rw [map_add, hf, hg, map_add]
  | mem n f hf =>
    by_cases hn : n = -d
    · obtain ⟨c, rfl⟩ := exists_eq_smul_X_zero_pow_of_mem_torusWeightSpace (hn ▸ hf)
      rw [map_smul, h, smul_zero, LinearMap.zero_apply]
    · exact mem_torusWeightSpace_dual_iff.mp hφ n hn f hf

end TauCeti.SpecialLinear
