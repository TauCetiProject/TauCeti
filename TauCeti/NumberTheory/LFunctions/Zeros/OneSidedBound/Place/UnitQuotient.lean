/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host

import Mathlib.Data.Nat.Factorization.PrimePow
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.NumberField.Cyclotomic.ConjugateQuotient

/-!
# Unit quotients and the chosen embeddings of the cyclotomic host

Every root of unity of the host is a quotient of an integral unit by its complex conjugate,
with the product of the unit's values at the chosen embeddings equal to one. This is the
unit condition for constructing a splitting character with the prescribed archimedean phase.

The condition is that of `New.Parameters.exists_unit_prod_phi_eq_one_and_mul_star_eq` in
`New/Derivatives/Field/WeilData.lean` of lsernau/grh-lean at `72fead1`. We combine the
classification of roots of unity in quadratic cyclotomic composita with
`NumberField.IsCMField.exists_unit_norm_eq_one_and_div_complexConj_eq`.
-/

public section

open NumberField IntermediateField

namespace TauCeti.OneSidedBound.Parameters

/-- Every root of unity in the host is `u / conj u` for an integral unit `u` whose product
under the chosen embeddings over the imaginary quadratic base is one. -/
theorem exists_unit_prod_hostEmbedding_eq_one_and_div_conj_eq (P : Parameters) (s : ℕ)
    {y : P.hostField s} (hy : IsOfFinOrder y) :
    ∃ u : (𝓞 (P.hostField s))ˣ,
      (∏ v : (ZMod (P.q₁ s))ˣ, P.hostEmbedding s v (u : 𝓞 (P.hostField s))) = 1 ∧
      (((u : 𝓞 (P.hostField s)) : P.hostField s) : ℂ) /
        star (((u : 𝓞 (P.hostField s)) : P.hostField s) : ℂ) = (y : ℂ) := by
  have h4 : 4 ∣ P.q₁ s := ((by decide : 4 ∣ 18480).trans P.dvd_q₀).trans (P.q₀_dvd_q₁ s)
  have h2 := (by decide : 2 ∣ 4).trans h4
  have h3 := P.three_dvd_q₀.trans (P.q₀_dvd_q₁ s)
  have hn := (P.q₁_pos s).ne'
  have hpow : ¬ IsPrimePow (P.q₁ s) := by
    rw [Nat.not_isPrimePow_iff_nontrivial_of_two_le (Nat.le_of_dvd (P.q₁_pos s) h2),
      ← Finset.one_lt_card_iff_nontrivial, Finset.one_lt_card_iff]
    exact ⟨2, 3, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩,
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩, by decide⟩
  let val := (P.hostField s).val
  let δ : ℂ := QuadraticAlgebra.sqrtRadicand (-(P.d : ℚ))
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (P.q₁ s : ℂ))
  have hδ : δ ^ 2 = (Multiquadratic.oddPrimeDiscriminant P.d : ℂ) := by
    have h₄ : P.d % 4 = 3 := by have := P.d_mod_eight; omega
    simp [δ, sq, Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three h₄]
  have hy' : IsOfFinOrder (y : ℂ) := val.toRingHom.toMonoidHom.isOfFinOrder hy
  have hζ := Complex.isPrimitiveRoot_exp (P.q₁ s) hn
  have hmem : (y : ℂ) ∈ ℚ⟮ζ⟯ ⊔ ℚ⟮δ⟯ := by
    have h : (y : ℂ) ∈ (P.hostField s).restrictScalars ℚ := y.property
    rw [P.hostField_restrictScalars] at h
    simpa only [P.baseField_eq_adjoin, sup_comm] using h
  have hp : 3 < P.d := (by decide : 3 < 64).trans P.sixty_four_lt_d
  obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_mem_sup_adjoin_of_sq_eq_oddPrimeDiscriminant
    (even_iff_two_dvd.mpr h2) P.prime_d hp hδ hy' hmem
  have hyPow : y ^ P.q₁ s = 1 := by
    apply Subtype.coe_injective
    simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [← hk, pow_right_comm, hζ.pow_eq_one, one_pow]
  let : IsCMField (P.hostField s) := IsCMField.of_isAbelianGalois _
  obtain ⟨u, hu, hquot⟩ := IsCMField.exists_unit_norm_eq_one_and_div_complexConj_eq
    (P.irreducible_cyclotomic_baseField s) h4 hpow hyPow
  refine ⟨u, ?_, ?_⟩
  · let e := IsCyclotomicExtension.autEquivPow (P.hostField s)
        (P.irreducible_cyclotomic_baseField s)
    let x : P.hostField s := (u : 𝓞 (P.hostField s))
    have hemb (v : (ZMod (P.q₁ s))ˣ) : P.hostEmbedding s v = val.comp (e.symm v).toAlgHom := by
      have hroot := P.isPrimitiveRoot_hostRoot s
      apply (hroot.powerBasis P.baseField).algHom_ext
      rw [hroot.powerBasis_gen P.baseField, hostEmbedding_hostRoot, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom]
      rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one _
        (P.irreducible_cyclotomic_baseField s) _ hroot.pow_eq_one, map_pow, e.apply_symm_apply]
      rfl
    have hreindex := Fintype.prod_equiv e.symm.toEquiv
      (fun v ↦ P.hostEmbedding s v x) (fun g ↦ val (g x))
      (fun v ↦ by rw [hemb v, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]; rfl)
    rw [hreindex, ← map_prod, ← Algebra.norm_eq_prod_automorphisms, hu, map_one, map_one]
  · have h := congrArg (algebraMap (P.hostField s) ℂ) hquot
    simpa only [map_div₀, IsCMField.complexEmbedding_complexConj, starRingEnd_apply,
      IntermediateField.algebraMap_apply, ← RingOfIntegers.coe_eq_algebraMap] using h

end TauCeti.OneSidedBound.Parameters
