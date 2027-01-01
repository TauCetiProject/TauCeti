/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Teichmuller
public import TauCeti.NumberTheory.ModularForms.Degeneracy

import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# Removing a Teichmüller factor from the nebentypus modulo `ℓ`

Let `ℓ` be a prime dividing the level `M`, and `ω` a Dirichlet character modulo `ℓ` with
algebraic-integer values lifting reduction modulo `ℓ` along a reduction to a ring of
characteristic `ℓ`: when the reduction is modulo a prime above `ℓ`, a Teichmüller character. Let
`f ∈ S_k(Γ₁(M), χ ωⁱ)` be a cusp form with `i ≥ 3` and `ωⁱ ≠ 1`, whose `q`-expansion has
algebraic-integer coefficients.

Multiplying `f` by a suitable integral multiple `E` of the Eisenstein series `E_i^{1, ω⁻ⁱ}`,
which is congruent to `1`
(`TauCeti.EisensteinSeries.exists_map_eq_qExpansion_natCast_smul_normalizedCharEisensteinSeriesMF_and_map_eq_one`),
gives a cusp form `f E ∈ S_{k + i}(Γ₁(M), χ)`: the factor `ωⁱ` of the nebentypus is gone,
the weight has grown by `i`, and the `q`-expansion of `f E`, which is the product of those of `f`
and `E`, still has algebraic-integer coefficients and the same reduction as that of `f`.

This is the step in Ribet's removal of the coefficient prime from the level that makes the
nebentypus prime to `ℓ`, so that depth reduction
(`TauCeti.exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_pow_succ`) and the trace
(`TauCeti.exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_isExactDivisor`) apply.

## Main results

* `TauCeti.exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_mul_pow`: a cusp form of
  nebentypus `χ ωⁱ` is congruent to a cusp form of nebentypus `χ` and weight `k + i`.

## References

* K. A. Ribet, *Report on mod `ℓ` representations of `Gal(Qbar/Q)`*, in *Motives*, Proc. Sympos.
  Pure Math. 55, Part 2 (1994), proof of Theorem 2.1, Step 2 (author p. 5).
-/

public section

open ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane PowerSeries

namespace TauCeti

variable {ℓ M : ℕ} {R : Type*} [CommRing R]

open _root_.TauCeti.EisensteinSeries in
/-- **Removing a Teichmüller factor from the nebentypus** (Ribet, proof of Theorem 2.1, Step 2).
Let `ℓ` be a prime dividing `M` and `ω` a character modulo `ℓ` with algebraic-integer values,
lifting reduction modulo `ℓ` along a reduction `red` of the algebraic integers to a ring of
characteristic `ℓ`. Let `f ∈ S_k(Γ₁(M), χ ωⁱ)` with `i ≥ 3` and `ωⁱ ≠ 1`, whose `q`-expansion is
the image of an algebraic-integer series `F`. Then some cusp form `g ∈ S_{k + i}(Γ₁(M), χ)` has
`q`-expansion the image of an algebraic-integer series with the same reduction as `F`. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_eq_map_and_map_eq_of_mul_pow (hℓ : ℓ.Prime)
    (hℓM : ℓ ∣ M) {χ : (ZMod M)ˣ →* ℂˣ} {ω : DirichletCharacter (integralClosure ℤ ℂ) ℓ}
    {i : ℕ} (hi : 3 ≤ i) (hωi : ω ^ i ≠ 1) {k : ℤ} {f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k (χ *
      ((ω ^ i).ringHomComp (algebraMap (integralClosure ℤ ℂ) ℂ)).toUnitHom.comp
        (ZMod.unitsMap hℓM)))
    {F : (integralClosure ℤ ℂ)⟦X⟧} (hF : qExpansion 1 f = F.map (algebraMap _ ℂ))
    (red : integralClosure ℤ ℂ →+* R) [CharP R ℓ] (hω : ∀ a : ZMod ℓ, red (ω a) = a.val) :
    ∃ g ∈ cuspFormCharSpace (k + i) χ, ∃ G : (integralClosure ℤ ℂ)⟦X⟧,
      qExpansion 1 g = G.map (algebraMap _ ℂ) ∧ G.map red = F.map red := by
  have := Fact.mk hℓ
  have hi' : 3 ≤ (i : ℤ) := by exact_mod_cast hi
  -- the integral multiple `E` of `E_i^{1, ω⁻ⁱ}` whose expansion `U` reduces to `1`
  obtain ⟨m, U, hU, hUred⟩ :=
    exists_map_eq_qExpansion_natCast_smul_normalizedCharEisensteinSeriesMF_and_map_eq_one red hω
      hi' hωi
  set E := (m : ℂ) • normalizedCharEisensteinSeriesMF (N := ℓ) 1
    (((ω ^ i)⁻¹).ringHomComp (algebraMap (integralClosure ℤ ℂ) ℂ)) hi' (one_mul ℓ).dvd
  -- its nebentypus `ω⁻ⁱ`, read at level `M`
  have hE := ModularForm.restrict_mem_modFormCharSpace _ hℓM <| (modFormCharSpace _ _).smul_mem
    (m : ℂ) (normalizedCharEisensteinSeriesMF_mem_modFormCharSpace (N := ℓ) 1
      (((ω ^ i)⁻¹).ringHomComp (algebraMap (integralClosure ℤ ℂ) ℂ)) hi' (one_mul ℓ).dvd)
  refine ⟨f.mulModularForm (_root_.ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hℓM) E),
    ?_, F * U, ?_, by rw [map_mul, hUred, mul_one]⟩
  · -- the nebentypus of the product is `χ ωⁱ ω⁻ⁱ = χ`
    convert mulModularForm_mem_cuspFormCharSpace hf hE using 2
    ext u
    have h1 : (ω ^ i) (ZMod.unitsMap hℓM u : ZMod ℓ) * (ω ^ i)⁻¹ (ZMod.unitsMap hℓM u) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply_coe]
    simp [mul_assoc, ← MulMemClass.coe_mul, h1]
  · rw [CuspForm.coe_mulModularForm,
      ModularForm.qExpansion_mul_coe one_pos (one_mem_strictPeriods_Gamma1_map M), hF,
      ModularForm.coe_restrict, ← hU, map_mul]

end TauCeti
