/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Coset.Constituent
public import TauCeti.RepresentationTheory.CharacterTable.Pairing
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RepresentationTheory.CharacterTable.Coset.NormOne
import TauCeti.RepresentationTheory.CharacterTable.CyclicQuotient
import TauCeti.RingTheory.Cyclotomic.ComplexField

/-!
# Signed extensions from prime-index cosets

A virtual character of norm one on a generator coset agrees there with a signed irreducible
extension: a quotient twist absorbs the cyclotomic part of the scalar. The twisted
representation `V` still restricts to the original irreducible character `θ` of the subgroup,
and the virtual character agrees with `s • χ_V` on the coset for a sign `s`. This signed
character computes the pairing of the restriction against every stable virtual character modulo
the index.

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

/-- A norm-one virtual character on a generator coset of a normal subgroup of prime index agrees
on the coset with a sign times an irreducible extension: there are a representation `V` whose
restriction to `N` is irreducible and a sign `s = ±1` with `X = s • χ_V` on `x N`. The same
signed extension computes every pairing with a stable virtual character modulo the index. -/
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
  obtain ⟨e, s, hs, hphase⟩ := Cyclotomic.exists_sign_mul_pow_of_isOfFinOrder hp hζ hb
  have hxq : QuotientGroup.mk' N x ≠ 1 := fun h ↦ hx ((QuotientGroup.eq_one_iff x).mp h)
  have hgen := zpowers_eq_top_of_prime_card N.index_eq_card.symm hxq
  have : IsCyclic (G ⧸ N) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, hgen⟩
  have : IsMulCommutative (G ⧸ N) := ⟨⟨IsCyclic.commGroup.mul_comm⟩⟩
  obtain ⟨ε, hε, htwist⟩ := exists_gallagher_bijOn_pow hχ hθ hres hgen hζ
  have htw := htwist.mapsTo (Set.mem_univ e)
  rw [irreducibleCharactersOver_eq_setOf_restrict_eq_of_isMulCommutative hχ hθ hres] at htw
  obtain ⟨hψ, hψres⟩ := htw
  obtain ⟨d, ρ, -, hchar⟩ := mem_irreducibleCharacters_iff.mp hψ
  let V := FDRep.of ρ
  have hV (g : G) : V.character g = χ g * (ε (QuotientGroup.mk' N g) : ℂ) ^ (e : ℕ) := by
    simpa only [V, FDRep.character_of, QuotientGroup.mk'_apply] using congrFun hchar g
  have hN : V.character ∘ N.subtype = θ :=
    funext fun n ↦ by
      simpa only [Function.comp_apply, hV, QuotientGroup.mk'_apply, Subgroup.subtype_apply] using
        hψres n
  have hsign (n : N) : X.val (x * n) = (s : ℂ) * V.character (x * n) := by
    have hxn : QuotientGroup.mk' N (x * n) = QuotientGroup.mk' N x :=
      QuotientGroup.mk_mul_of_mem x n.property
    rw [hcos, hphase, hV, hxn, hε]
    ring
  refine ⟨V, hN ▸ hθ, s, hs, hsign, fun Y hY hYx ↦ ?_⟩
  have hvirt : (ofFDRep V).val ∈ virtualCharacters ℂ G := by
    rw [funext (ofFDRep_apply V)]
    exact character_mem_virtualCharacters V
  exact exists_int_modEq_characterPairing_of_eq_smul_on_coset hp hX hvirt
    (fun n ↦ by simpa only [ofFDRep_apply] using hsign n) hY hYx

end TauCeti
