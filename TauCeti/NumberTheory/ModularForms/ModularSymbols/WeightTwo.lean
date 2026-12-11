/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Map

/-!
# Weight-two modular symbols: boundary periods vanish

In weight two the coefficient module of the modular symbols is `Sym⁰(R²)`, the binary forms of
degree `0`. These are the constants, and every integral matrix fixes them
(`TauCeti.binaryFormRep_zero`). So for `γ ∈ Γ` the diagonal action of `γ` on `D ⊗ P` moves
only the divisor, and in the coinvariants `𝕄₀(Γ; R)` the class of `(D - γ D) ⊗ P` is zero
(`TauCeti.ModularSymbols.mk_sub_degreeZeroRep_tmul_eq_zero`). Every period of a weight-two cusp
form on `Γ` therefore vanishes on it
(`TauCeti.ModularSymbols.periodMap_mk_sub_degreeZeroRep_tmul_eq_zero`).

In higher weight `γ` also acts on `P`, and the class of `(D - γ D) ⊗ P` is instead that of
`D ⊗ (P - P ∣ γ)`.

## Main results

* `TauCeti.binaryFormRep_zero`: integral matrices act trivially on the binary forms of degree `0`.
* `TauCeti.ModularSymbols.mk_sub_degreeZeroRep_tmul_eq_zero`: the class of `(D - γ D) ⊗ P` in
  `𝕄₀(Γ; R)` is zero for `γ ∈ Γ`.
* `TauCeti.ModularSymbols.periodMap_mk_sub_degreeZeroRep_tmul_eq_zero`: a weight-two period
  vanishes on `(D - γ D) ⊗ P` for `γ ∈ Γ`.
-/

public section

open MulOpposite MvPolynomial Representation TensorProduct
open scoped MatrixGroups

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **Every integral matrix acts trivially on the binary forms of degree `0`**: such a form is a
constant, and substitution fixes constants. `TauCeti.ModularSymbol.vkSlashRep_zero` is the same
statement for the action `TauCeti.ModularSymbol.vkSlashRep`. -/
@[simp]
theorem binaryFormRep_zero (M : (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ) : binaryFormRep R 0 M = 1 := by
  refine LinearMap.ext fun P ↦ Subtype.ext ?_
  rw [← op_unop M, coe_binaryFormRep_apply, one_apply_eq_self,
    ← homogeneousComponent_eq_self P.property, homogeneousComponent_zero]
  exact (linearSubst _).commutes _

namespace ModularSymbols

variable {Γ : Subgroup SL(2, ℤ)}

/-- **In weight two, `(D - γ D) ⊗ P` is a coinvariant boundary**: for `γ ∈ Γ` its class in
`𝕄₀(Γ; R)` is zero, since `γ` fixes `P` (`TauCeti.binaryFormRep_zero`), so that
`γ D ⊗ P = γ (D ⊗ P)` has the class of `D ⊗ P`. -/
theorem mk_sub_degreeZeroRep_tmul_eq_zero {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (D : degreeZero R)
    (P : homogeneousSubmodule (Fin 2) R 0) :
    Coinvariants.mk ((symbolRep R 0).comp Γ.subtype) ((D - degreeZeroRep R γ D) ⊗ₜ P) = 0 := by
  have h := Coinvariants.mk_self_apply ((symbolRep R 0).comp Γ.subtype) ⟨γ, hγ⟩ (D ⊗ₜ P)
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, symbolRep_tmul,
    binaryFormSLRep_apply, binaryFormRep_zero, one_apply_eq_self] at h
  rw [sub_tmul, map_sub, h, sub_self]

/-- **Weight-two boundary periods vanish**: for a cusp form `f` of weight `2` on `Γ` and `γ ∈ Γ`,
the period of `f` on `(D - γ D) ⊗ P` is zero. -/
theorem periodMap_mk_sub_degreeZeroRep_tmul_eq_zero [Algebra R ℂ] [Γ.FiniteIndex] {k : ℤ}
    (hk : k = (0 : ℕ) + 2) (f : CuspForm (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (D : degreeZero R) (P : homogeneousSubmodule (Fin 2) R 0) :
    periodMap R Γ hk f (Coinvariants.mk _ ((D - degreeZeroRep R γ D) ⊗ₜ P)) = 0 := by
  rw [mk_sub_degreeZeroRep_tmul_eq_zero hγ, map_zero]

end ModularSymbols

end TauCeti
