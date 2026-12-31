/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.ModularForms.ModularSymbols.Coefficients
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Cosets
import Mathlib.Algebra.CharP.Two

/-!
# Failure of base change for modular symbols modulo two

Flatness in `TauCeti.ModularSymbol.vkSymbBaseChangeEquiv` is essential. For the full modular
group, `-1` fixes the divisors and negates the linear forms, forcing integral symbols of degree
one to vanish. Over `𝔽₂` the value `X + Y` at the single coset satisfies both Manin relations
and gives a nonzero symbol.
-/

public section

open MvPolynomial ModularGroup TauCeti.ModularGroup
open scoped MatrixGroups TensorProduct

namespace TauCeti.Examples.VkCoefficients

open ModularSymbol ModularSymbols

/-- The value `X + Y` on the basic unimodular divisor gives a symbol in characteristic two. -/
theorem exists_symb_vkRep_one_zmod_two :
    ∃ φ : symb (vkRep (ZMod 2) ⊤ 1), φ.val (unimodularDivisor ℤ 1) = linX + linY := by
  let ρ := vkRep (ZMod 2) ⊤ 1
  let t := fun _ : Unit ↦ (1 : SL(2, ℤ))
  have ht : Function.Bijective fun p : Σ _ : Unit, (⊤ : Subgroup SL(2, ℤ)) ↦
      (p.2 : SL(2, ℤ)) * t p.1 := by
    refine ⟨?_, fun g ↦ ⟨⟨(), ⟨g, Subgroup.mem_top _⟩⟩, mul_one _⟩⟩
    rintro ⟨⟨⟩, g⟩ ⟨⟨⟩, h⟩
    simp [t]
  let v := fun _ : Unit ↦ linX (R := ZMod 2) + linY
  have hv (g : SL(2, ℤ)) : cosetExtend ρ ht v g = ρ ⟨g, Subgroup.mem_top _⟩ (v ()) := by
    simpa [t] using cosetExtend_mul_apply (ρ := ρ) (hT := ht) v ⟨g, Subgroup.mem_top _⟩ ()
  have hU : ((U ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 1; -1, 0] := by
    rw [pow_two, Matrix.SpecialLinearGroup.coe_mul, coe_U]
    decide
  have h : v ∈ cosetRelations ρ ht := by
    refine mem_cosetRelations.mpr fun i ↦ ?_
    simp only [t, one_mul, hv]
    constructor
    · ext1
      simp [ρ, v, polynomialAction_X, Fin.sum_univ_two, ← add_assoc, CharTwo.add_cancel_right]
    · ext1
      simp [ρ, v, polynomialAction_X, Fin.sum_univ_two, hU]
  exact ⟨⟨cosetSymb h, cosetSymb_mem_symb h⟩,
    (cosetSymb_unimodularDivisor h (t ())).trans (cosetExtend_apply v ())⟩

/-- For degree one at level one even an abstract isomorphism after reduction is impossible. -/
theorem not_nonempty_symb_vkRep_one_zmod_two_equiv :
    ¬ Nonempty (ZMod 2 ⊗[ℤ] symb (vkRep ℤ ⊤ 1) ≃ₗ[ZMod 2] symb (vkRep (ZMod 2) ⊤ 1)) := by
  have : Subsingleton (symb (vkRep ℤ ⊤ 1)) := by
    refine subsingleton_of_forall_eq 0 fun φ ↦ ?_
    ext D : 2
    have h := apply_degreeZeroRep φ.property ⟨-1, Subgroup.mem_top _⟩ D
    rw [vkRep_eq_neg_one_pow_smul_of_coe_eq_neg_one (by rfl)] at h
    have hneg : -φ.val D = φ.val D := by
      simpa [-degreeZeroRep_apply, degreeZeroRep_neg_one] using h.symm
    ext1
    exact CharZero.neg_eq_self_iff.mp (congrArg Subtype.val hneg)
  rintro ⟨e⟩
  obtain ⟨φ, hφ⟩ := exists_symb_vkRep_one_zmod_two
  have hz : φ = 0 := e.symm.injective (Subsingleton.elim _ _)
  rw [hz] at hφ
  simpa using congrArg (fun p ↦ eval ![0, 1] p.val) hφ

end TauCeti.Examples.VkCoefficients
