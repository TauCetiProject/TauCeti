/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Correspondence
import TauCeti.GroupTheory.SemidirectProduct.CyclicCoset

/-!
# The degree bound for the cyclic Glauberman correspondence

For a finite cyclic group `S` acting coprimely on a finite group `Γ`, put
`C = FixedPoints.subgroup S Γ`. If `χ` is an invariant irreducible character and `χ*` its
cyclic correspondent, then `χ(1)` divides `|Γ : C| χ*(1)`. We express divisibility by a
natural multiplier, over any algebraically closed field of characteristic zero.

The ratio is an algebraic integer: up to Glauberman's sign it is the central character of
the canonical extension evaluated on the conjugacy class of a generator of `S`. Its
rationality then gives the natural multiplier. This is the cyclic case of the degree
relation for the Glauberman correspondence of solvable acting groups.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), Theorem 5 (e), p. 1480.
-/

public section

open SemidirectProduct Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S]
  [MulDistribMulAction S Γ] [Finite Γ] [Finite S] [IsCyclic S] {χ : Γ → k}

/-- The degree ratio `|Γ : C| χ*(1) / χ(1)` of the cyclic Glauberman correspondence is an
algebraic integer. -/
theorem isIntegral_index_mul_cyclicCorrespondent_one_div
    (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    IsIntegral ℤ ((FixedPoints.subgroup S Γ).index * cyclicCorrespondent S χ 1 / χ 1) := by
  classical
  let _ : Fintype (Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) := Fintype.ofFinite _
  obtain ⟨hχirr, hχinv⟩ := mem_invariantIrreducibleCharacters_iff.1 hχ
  obtain ⟨ψ, hψ, -⟩ := existsUnique_canonicalExtension
    (φ := MulDistribMulAction.toMulAut S Γ) hcop hχirr hχinv
  obtain ⟨hψirr, hψres, -⟩ := isCanonicalExtension_iff.1 hψ
  obtain ⟨n, ρ, hρ, hchar⟩ := mem_irreducibleCharacters_iff.1 hψirr
  let := hρ
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := S)
  have ha' : zpowers a = ⊤ := eq_top_iff.2 fun x _ => ha x
  obtain ⟨ε, hε⟩ := hψ.exists_sign_mul_cyclicCorrespondent hcop hχirr
  have hval : ψ (inr a) = ((ε : ℤ) : k) * cyclicCorrespondent S χ 1 := by
    simpa using hε a ha' 1
  have hone : ρ.character 1 = χ 1 := by
    rw [hchar]
    simpa only [Function.comp_apply, map_one] using congrFun hψres 1
  have hz := Representation.isIntegral_centralCharacter_classSumCenter ρ (ConjClasses.mk (inr a))
  rw [Representation.centralCharacter_classSumCenter ρ rfl (hone ▸
    apply_one_ne_zero_of_mem_irreducibleCharacters hχirr),
    ConjClasses.card_carrier_mk, index_centralizer_inr ha', hone, hchar, hval] at hz
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using hz
  · simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      mul_neg, neg_div, neg_neg] using hz.neg

/-- **The cyclic Glauberman degree bound.** The degree of an invariant irreducible character
divides the fixed-subgroup index times the degree of its cyclic correspondent. -/
theorem index_mul_cyclicCorrespondent_one_eq_nat_mul
    (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hχ : χ ∈ invariantIrreducibleCharacters k S Γ) :
    ∃ q : ℕ, (FixedPoints.subgroup S Γ).index * cyclicCorrespondent S χ 1 = q * χ 1 := by
  obtain ⟨n, ρ, -, hρ⟩ := mem_irreducibleCharacters_iff.1
    (mem_invariantIrreducibleCharacters_iff.1 hχ).1
  obtain ⟨m, σ, -, hσ⟩ := mem_irreducibleCharacters_iff.1
    (cyclicCorrespondent_mem_irreducibleCharacters hcop hχ)
  have hn : χ 1 = (n : k) := by rw [← hρ, Representation.char_one, Module.finrank_fin_fun]
  have hm : cyclicCorrespondent S χ 1 = (m : k) := by
    rw [← hσ, Representation.char_one, Module.finrank_fin_fun]
  have hint := isIntegral_index_mul_cyclicCorrespondent_one_div hcop hχ
  rw [hn, hm] at hint
  have hne : (n : k) ≠ 0 := hn ▸
    apply_one_ne_zero_of_mem_irreducibleCharacters
      (mem_invariantIrreducibleCharacters_iff.1 hχ).1
  obtain ⟨q, hq⟩ := hint.dvd_of_natCast_mul_eq (n := n)
    (m := (FixedPoints.subgroup S Γ).index * m) (by push_cast; field_simp)
  refine ⟨q, ?_⟩
  rw [hn, hm, ← Nat.cast_mul, hq, Nat.cast_mul]
  ring

end TauCeti
