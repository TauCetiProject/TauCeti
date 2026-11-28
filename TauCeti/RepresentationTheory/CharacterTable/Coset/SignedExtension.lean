/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Coset.Constituent
public import TauCeti.RepresentationTheory.CharacterTable.Pairing
import Mathlib.GroupTheory.IndexNormal
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RepresentationTheory.CharacterTable.Coset.NormOne
import TauCeti.RepresentationTheory.CharacterTable.CyclicQuotient

/-!
# Signed extensions from prime-index cosets

A virtual character of norm one on a generator coset agrees there with a signed irreducible
extension: a quotient twist absorbs the cyclotomic part of the scalar. The signed extension
has the same restriction as the original irreducible extension. Its signed character computes
the pairing of the restriction against every stable virtual character modulo the index.

The norm-one support result in the split case is due to Levent Alpöge's formalization of the
Riemann hypothesis for Dirichlet L-functions,
<https://github.com/leanprover-community/riemann-hypothesis>,
`GlobalTheory.Shin.kills_of_norm_one_of_pairing_prime`. Here the signed extension and the pairing
congruence do not require a complement to the normal subgroup.
-/

public section

open scoped ComplexConjugate

namespace TauCeti

open ClassFunction

-- At index two the cyclotomic field is rational, so the sign can be taken at exponent zero.
private theorem prime_cyclotomic_phase {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    {b : IntermediateField.adjoin ℚ ({ζ} : Set ℂ)} (hb : IsOfFinOrder b) :
    ∃ e : Fin p, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (b : ℂ) = (s : ℂ) * ζ ^ (e : ℕ) := by
  rcases hp.eq_two_or_odd with htwo | hodd
  · have hadj : IntermediateField.adjoin ℚ ({ζ} : Set ℂ) = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.mpr (by
        rw [(htwo ▸ hζ : IsPrimitiveRoot ζ 2).eq_neg_one_of_two_right]
        exact neg_mem (one_mem _))
    have hmem : (b : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := hadj ▸ b.property
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hmem
    obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hb
    have hrpow : r ^ m = 1 := (algebraMap ℚ ℂ).injective (by
      rw [map_pow, map_one, hr, ← IntermediateField.coe_pow, hpow,
        IntermediateField.coe_one])
    rcases (pow_eq_one_iff_of_ne_zero hm.ne').mp hrpow with h | ⟨h, _⟩
    · exact ⟨⟨0, hp.pos⟩, 1, Or.inl rfl, by simpa [h] using hr.symm⟩
    · exact ⟨⟨0, hp.pos⟩, -1, Or.inr rfl, by simpa [h] using hr.symm⟩
  · let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    let : NeZero p := ⟨hp.ne_zero⟩
    let : IsCyclotomicExtension {p} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
    let : NumberField K := IsCyclotomicExtension.numberField {p} ℚ K
    let z : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
    have hz : IsPrimitiveRoot z p := hζ.of_map_of_injective K.val.injective
    obtain ⟨e, he, h | h⟩ := hz.exists_pow_or_neg_mul_pow_of_isOfFinOrder (Nat.odd_iff.mpr hodd) hb
    · exact ⟨⟨e, he⟩, 1, Or.inl rfl, by simpa [z] using congrArg K.val h⟩
    · exact ⟨⟨e, he⟩, -1, Or.inr rfl, by simpa [z] using congrArg K.val h⟩

/-- A norm-one virtual character on a generator coset of a normal subgroup of prime index agrees
on the coset with a sign times an irreducible extension. The quotient twist used to absorb the
cyclotomic phase does not change the irreducible character on the subgroup. The same signed
extension computes every pairing with a stable virtual character modulo the index. -/
theorem exists_signed_extension_eq_on_coset_of_norm_eq_one {G : Type} [Group G]
    {N : Subgroup G} [N.Normal] [Fintype N] (hp : N.index.Prime) {x : G} (hx : x ∉ N)
    {X : ClassFunction ℂ G} (hX : X.val ∈ virtualCharacters ℂ G)
    (hnorm : (Nat.card N : ℂ)⁻¹ * ∑ n : N, X.val (x * n) * conj (X.val (x * n)) = 1) :
    ∃ V : FDRep ℂ G, (V.character ∘ N.subtype) ∈ irreducibleCharacters ℂ N ∧
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        (∀ n : N, X.val (x * n) = (s : ℂ) * V.character (x * n)) ∧
        ∀ Y : ClassFunction ℂ N, Y.val ∈ virtualCharacters ℂ N →
          (∀ n : N, Y.val (MulAut.conjNormal x n) = Y.val n) →
          ∃ a c : ℤ, characterPairing (comap N.subtype X) Y = a ∧
            characterPairing (comap N.subtype (ofFDRep V)) Y = c ∧
            a ≡ s * c [ZMOD (N.index : ℤ)] := by
  have : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex N).mpr
    ⟨inferInstance, N.finiteIndex_iff.mpr hp.ne_zero⟩
  let : Fact N.index.Prime := ⟨hp⟩
  let : NeZero N.index := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ N.index
  obtain ⟨θ, hθ, -, χ, hχ, hres, b, hb, hcos⟩ :=
    exists_rootOfUnity_mul_extension_eq_on_coset_of_norm_eq_one hp hx hζ hX hnorm
  obtain ⟨e, s, hs, hphase⟩ := prime_cyclotomic_phase hp hζ hb
  have hgen := zpowers_eq_top_of_prime_card N.index_eq_card.symm
    (show QuotientGroup.mk' N x ≠ 1 from fun h ↦ hx ((QuotientGroup.eq_one_iff x).mp h))
  obtain ⟨ε, hε, htwist⟩ := exists_gallagher_bijOn_pow hχ hθ hres hgen hζ
  have hψ := (mem_irreducibleCharactersOver.mp (htwist.mapsTo (Set.mem_univ e))).1
  obtain ⟨d, ρ, -, hchar⟩ := mem_irreducibleCharacters_iff.mp hψ
  let V := FDRep.of ρ
  have hV (g : G) : V.character g = χ g * (ε (QuotientGroup.mk' N g) : ℂ) ^ (e : ℕ) := by
    simpa only [V, FDRep.character_of, QuotientGroup.mk'_apply] using congrFun hchar g
  have hN : V.character ∘ N.subtype = θ := by
    funext n
    have hn : QuotientGroup.mk' N (n : G) = 1 := (QuotientGroup.eq_one_iff (n : G)).mpr n.property
    simp [Function.comp_apply, hV, hn, hres]
  have hsign (n : N) : X.val (x * n) = (s : ℂ) * V.character (x * n) := by
    have hxn : QuotientGroup.mk' N (x * n) = QuotientGroup.mk' N x :=
      QuotientGroup.mk_mul_of_mem x n.property
    rw [hcos, hphase, hV, hxn, hε]
    ring
  refine ⟨V, hN ▸ hθ, s, hs, hsign, fun Y hY hYx ↦ ?_⟩
  have hvirt : (ofFDRep V).val ∈ virtualCharacters ℂ G := by
    rw [funext (ofFDRep_apply V)]
    exact character_mem_virtualCharacters V
  exact characterPairing_modEq_of_eq_smul_on_coset hp hX hvirt
    (fun n ↦ by simpa only [ofFDRep_apply] using hsign n) hY hYx

end TauCeti
