/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Correspondence
import Mathlib.GroupTheory.NoncommCoprod
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.RepresentationTheory.CharacterTable.External.Cyclic

/-!
# Glauberman's restriction formula for a cyclic `p`-group

Let a cyclic `p`-group `S` act on a finite group `Γ` of order prime to `p`, let
`C = FixedPoints.subgroup S Γ`, and let `χ` be an `S`-invariant irreducible character of `Γ`, over
an algebraically closed field of characteristic zero. Its canonical extension `ψ` to `Γ ⋊ S`
satisfies `ψ (a t) = ε χ*(t)` for every generator `a` of `S` and every `t ∈ C`, where `ε` is
Glauberman's sign and `χ*` the cyclic correspondent (`TauCeti.cyclicCorrespondent`). Glauberman's
restriction formula says that the restriction of `χ` to `C` is congruent to `ε χ*` modulo `p`
times characters: `χ|_C - ε χ*` is `p` times a character of `C`
(`TauCeti.IsCanonicalExtension.exists_sub_smul_cyclicCorrespondent_eq_nsmul_character`). Read
on multiplicities, `χ*` occurs in `χ|_C` with multiplicity congruent to `ε` modulo `p`, and every
other irreducible character of `C` with multiplicity divisible by `p`.

For `SL(2, 3) = Q₈ ⋊ C₃` and the two-dimensional character `χ` of `Q₈`, `C = {±1}`, `ε = -1` and
`χ*` is the sign character, so `χ|_C - ε χ* = 2 sgn + sgn = 3 sgn`.

The proof reads `ψ` on `S × C`, through `(s, t) ↦ s t`, as the character of a representation, and
applies `FDRep.exists_sub_eq_index_nsmul_character_of_forall_notMem` with the subgroup `B` of
`p`-th powers: every element of `S` outside `B` generates `S`, where `ψ (x t) = ε χ*(t)`, and
`|S : B| = p` when `S` is nontrivial.

## Main results

* `TauCeti.IsCanonicalExtension.exists_sub_smul_cyclicCorrespondent_eq_nsmul_character`: for a
  cyclic `p`-group acting coprimely, `χ|_C - ε χ*` is `p` times a character of `C`.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Corollary 5 (b), p. 1474, and Corollary 6 (c), p. 1476.
* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 13.
-/

public section

open SemidirectProduct Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S]
  [MulDistribMulAction S Γ] [Finite Γ] [Finite S] {χ : Γ → k}
  {ψ : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k}

/-- **Glauberman's restriction formula for a cyclic `p`-group** (Glauberman 1968, Corollary 5 (b),
p. 1474, and Corollary 6 (c), p. 1476). Let a cyclic `p`-group `S` act on `Γ` with coprime orders,
let `ψ` be the canonical extension of an irreducible character `χ` of `Γ`, and let `ε` be the sign
with `ψ (a t) = ε χ*(t)` for a generator `a` of `S` and all `t ∈ C`. Then `χ|_C - ε χ*` is `p`
times the character of a representation of `C`. -/
theorem IsCanonicalExtension.exists_sub_smul_cyclicCorrespondent_eq_nsmul_character {p : ℕ}
    [Fact p.Prime] (hS : IsPGroup p S) (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) {a : S}
    (ha : zpowers a = ⊤) {ε : ℤˣ}
    (hε : ∀ t : FixedPoints.subgroup S Γ,
      ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * cyclicCorrespondent S χ t) :
    ∃ W : FDRep k (FixedPoints.subgroup S Γ),
      (fun t : FixedPoints.subgroup S Γ => χ t) - ((ε : ℤ) : k) • cyclicCorrespondent S χ =
        p • W.character := by
  have : IsCyclic S := isCyclic_iff_exists_zpowers_eq_top.2 ⟨a, ha⟩
  obtain ⟨-, hinl, n, ρ, hρ, -⟩ := isCanonicalExtension_iff.1 hψ
  -- The sign `ε` is Glauberman's sign, so `ψ (x t) = ε χ*(t)` at every generator `x`.
  obtain ⟨hmem, -⟩ := (hψ.cyclicCorrespondent_eq_iff hcop hχ ha).1 rfl
  obtain ⟨ε₀, h₀⟩ := hψ.exists_sign_mul_cyclicCorrespondent hcop hχ
  have hgen (x : S) (hx : zpowers x = ⊤) (t : FixedPoints.subgroup S Γ) :
      ψ (inr x * inl (t : Γ)) = ((ε : ℤ) : k) * cyclicCorrespondent S χ t := by
    have h1 := (h₀ a ha 1).symm.trans (hε 1)
    rw [mul_right_cancel₀ (apply_one_ne_zero_of_mem_irreducibleCharacters hmem) h1] at h₀
    exact h₀ x hx t
  -- Read `ψ` on `S × C` as the character of a representation.
  have hcomm (s : S) (t : FixedPoints.subgroup S Γ) :=
    commute_inr_inl_of_mem_fixedPoints s t.property
  let h : S × FixedPoints.subgroup S Γ →* Γ ⋊[MulDistribMulAction.toMulAut S Γ] S :=
    inr.noncommCoprod (inl.comp (FixedPoints.subgroup S Γ).subtype) hcomm
  have hh (s : S) (t : FixedPoints.subgroup S Γ) : h (s, t) = inr s * inl (t : Γ) :=
    MonoidHom.noncommCoprod_apply _ _ hcomm (s, t)
  let V : FDRep k (S × FixedPoints.subgroup S Γ) := FDRep.of (ρ.comp h)
  have hV (s : S) (t : FixedPoints.subgroup S Γ) :
      V.character (s, t) = ψ (inr s * inl (t : Γ)) := by
    simp only [V, FDRep.character_of, Representation.character, MonoidHom.comp_apply, hh, ← hρ]
  have hχC : (fun t : FixedPoints.subgroup S Γ => V.character (1, t)) =
      fun t : FixedPoints.subgroup S Γ => χ t :=
    funext fun t => by rw [hV, map_one, one_mul, ← hinl, Function.comp_apply]
  by_cases hS1 : Nat.card S = 1
  · -- For trivial `S` the generator is `1`, and `χ|_C = ε χ*`.
    have ha1 : a = 1 := (Nat.card_eq_one_iff_unique.1 hS1).1.elim a 1
    obtain ⟨W, hW⟩ := exists_character_eq_zero (k := k) (G := FixedPoints.subgroup S Γ)
    refine ⟨W, ?_⟩
    rw [hW, smul_zero, sub_eq_zero, ← hχC]
    funext t
    rw [hV, Pi.smul_apply, smul_eq_mul, ← hε t, ha1]
  · -- Otherwise apply the divisibility theorem with the subgroup of `p`-th powers.
    -- `zpowers (a ^ p)` has index `gcd(p, |S|) = p`, since `|S|` is a positive power of `p`.
    obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hS
    have hindex : (zpowers (a ^ p)).index = p := by
      rw [← zpow_natCast, index_zpowers_zpow ha, orderOf_eq_card_of_zpowers_eq_top ha, he,
        Int.gcd_natCast_natCast, Nat.gcd_eq_left (dvd_pow_self p fun h0 => hS1 (by simp [he, h0]))]
    have hB : zpowers (a ^ p) ≠ ⊤ := fun h => (Fact.out : p.Prime).ne_one (by
      rw [← hindex, h, index_top])
    obtain ⟨W, hW⟩ := V.exists_sub_eq_index_nsmul_character_of_forall_notMem hB 1
      (((ε : ℤ) : k) • cyclicCorrespondent S χ) fun x hx t => by
        rw [hV, hgen x (hS.zpowers_eq_top_of_notMem_zpowers_pow ha hx), MonoidHom.one_apply,
          Units.val_one, one_mul, Pi.smul_apply, smul_eq_mul]
    exact ⟨W, by rw [← hχC, hW, hindex]⟩

end TauCeti
