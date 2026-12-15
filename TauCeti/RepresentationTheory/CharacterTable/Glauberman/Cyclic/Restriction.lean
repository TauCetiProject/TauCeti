/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.LinearCharacter
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.RepresentationTheory.CharacterTable.External.Cyclic

/-!
# Glauberman's restriction formulas for cyclic acting groups

Let a finite cyclic group `S` act coprimely on a finite group `Γ`, and put
`C = FixedPoints.subgroup S Γ`. If `B < S` and `C_Γ(a) = C` for every `a ∉ B`, the canonical
extension `ψ` of an invariant irreducible character `χ` satisfies
`ψ (a t) = ε θ(a) χ*(t)` off `B`, for a sign `ε` and a linear character `θ` with `θ² = 1`.
For these same choices, `χ|_C - ε χ*` is `|S : B|` times a character of `C`
(`TauCeti.IsCanonicalExtension.exists_restriction_formula`). This includes the case where the
difference is zero; the resulting representation can have dimension zero.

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

Both proofs read `ψ` on `S × C`, through `(s, t) ↦ s t`, as the character of a representation,
and apply `FDRep.exists_sub_eq_index_nsmul_character_of_forall_notMem`. For the general formula,
the value law comes from Glauberman's off-subgroup formula. For the `p`-group formula, take `B`
to be the subgroup of `p`-th powers: every element of `S` outside `B` generates `S`, where
`ψ (x t) = ε χ*(t)`, and `|S : B| = p` when `S` is nontrivial.

## Main results

* `TauCeti.IsCanonicalExtension.exists_restriction_formula`: the off-subgroup value formula
  and the index-divisibility formula, with the same sign and linear character.
* `TauCeti.IsCanonicalExtension.exists_sub_smul_cyclicCorrespondent_eq_nsmul_character`: for a
  cyclic `p`-group acting coprimely, `χ|_C - ε χ*` is `p` times a character of `C`.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Corollary 5 (a)–(b), pp. 1474–1475, and
  Corollary 6 (c), p. 1476.
* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 13.
-/

public section

open SemidirectProduct Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S]
  [MulDistribMulAction S Γ] [Finite Γ] [Finite S] {χ : Γ → k}
  {ψ : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k}

/-- **Glauberman's restriction formulas** (Glauberman 1968, Corollary 5 (a)–(b),
pp. 1474–1475). Suppose that every element outside a proper subgroup `B` of a finite cyclic
acting group `S` has the same fixed points as `S`. There are a sign `ε`, a linear character `θ`
with `θ² = 1`, and a representation `W` of the fixed subgroup such that the canonical extension
is `ε θ χ*` off `B`, and `χ|_C - ε χ* = |S : B| χ_W`. The same sign occurs in both formulas;
`W` may be zero. -/
theorem IsCanonicalExtension.exists_restriction_formula [IsCyclic S]
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) {B : Subgroup S}
    (hB : B ≠ ⊤)
    (hfixed : ∀ a ∉ B, FixedPoints.subgroup (zpowers a) Γ = FixedPoints.subgroup S Γ) :
    ∃ (ε : ℤˣ) (θ : S →* kˣ) (W : FDRep k (FixedPoints.subgroup S Γ)),
      θ ^ 2 = 1 ∧
      (∀ a ∉ B, ∀ t : FixedPoints.subgroup S Γ,
        ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * θ a * cyclicCorrespondent S χ t) ∧
      (fun t : FixedPoints.subgroup S Γ => χ t) - ((ε : ℤ) : k) • cyclicCorrespondent S χ =
        B.index • W.character := by
  obtain ⟨ε, θ, hθ, hvalue⟩ :=
    hψ.exists_sign_mul_monoidHom_mul_cyclicCorrespondent hcop hχ hfixed
  obtain ⟨-, hinl, n, ρ, hρ, -⟩ := isCanonicalExtension_iff.1 hψ
  -- Restrict the canonical extension to the commuting factors `S` and `C`.
  let V : FDRep k (S × FixedPoints.subgroup S Γ) :=
    FDRep.of (ρ.comp (prodFixedPointsHom Γ S))
  have hV (s : S) (t : FixedPoints.subgroup S Γ) :
      V.character (s, t) = ψ (inr s * inl (t : Γ)) := by
    simp only [V, FDRep.character_of, Representation.character, MonoidHom.comp_apply,
      prodFixedPointsHom_apply, ← hρ]
  obtain ⟨W, hW⟩ := V.exists_sub_eq_index_nsmul_character_of_forall_notMem hB θ
    (((ε : ℤ) : k) • cyclicCorrespondent S χ) fun a ha t => by
      rw [hV, hvalue a ha t, Pi.smul_apply, smul_eq_mul]
      ring
  refine ⟨ε, θ, W, hθ, hvalue, ?_⟩
  have hres : (fun t : FixedPoints.subgroup S Γ => V.character (1, t)) =
      fun t : FixedPoints.subgroup S Γ => χ t := by
    funext t
    rw [hV, map_one, one_mul, ← hinl, Function.comp_apply]
  rwa [hres] at hW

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
  -- `ψ (x t)` is the same at every generator `x`, so `ψ (x t) = ε χ*(t)` there.
  obtain ⟨ε₀, h₀⟩ := hψ.exists_sign_mul_cyclicCorrespondent hcop hχ
  have hgen (x : S) (hx : zpowers x = ⊤) (t : FixedPoints.subgroup S Γ) :
      ψ (inr x * inl (t : Γ)) = ((ε : ℤ) : k) * cyclicCorrespondent S χ t := by
    rw [h₀ x hx, ← h₀ a ha, hε]
  -- Read `ψ` on `S × C` as the character of a representation.
  let V : FDRep k (S × FixedPoints.subgroup S Γ) := FDRep.of (ρ.comp (prodFixedPointsHom Γ S))
  have hV (s : S) (t : FixedPoints.subgroup S Γ) :
      V.character (s, t) = ψ (inr s * inl (t : Γ)) := by
    simp only [V, FDRep.character_of, Representation.character, MonoidHom.comp_apply,
      prodFixedPointsHom_apply, ← hρ]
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
    have hindex := hS.index_zpowers_pow_eq ha hS1
    have hB : zpowers (a ^ p) ≠ ⊤ := fun h => (Fact.out : p.Prime).ne_one (by
      rw [← hindex, h, index_top])
    obtain ⟨W, hW⟩ := V.exists_sub_eq_index_nsmul_character_of_forall_notMem hB 1
      (((ε : ℤ) : k) • cyclicCorrespondent S χ) fun x hx t => by
        rw [hV, hgen x (hS.zpowers_eq_top_of_notMem_zpowers_pow ha hx), MonoidHom.one_apply,
          Units.val_one, one_mul, Pi.smul_apply, smul_eq_mul]
    exact ⟨W, by rw [← hχC, hW, hindex]⟩

end TauCeti
