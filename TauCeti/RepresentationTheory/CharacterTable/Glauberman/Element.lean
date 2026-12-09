/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Cyclic.Sign

/-!
# The canonical extension at one acting element

Let a finite group `S` act on a finite group `Γ` with coprime orders. For an invariant
irreducible character `χ` and its canonical extension `ψ` to `Γ ⋊ S`, Glauberman's Corollary 4
says that, for each `a : S`, the function `t ↦ ψ (inr a * inl t)` on `C_Γ(a)` is a signed
irreducible character. The acting group need not be cyclic or solvable. Here `C_Γ(a)` is
`FixedPoints.subgroup (Subgroup.zpowers a) Γ`, whose membership means `a • t = t`.

This elementwise form of the cyclic sign theorem allows comparison of values on different
cosets even when their acting elements generate different subgroups. In particular, the
canonical extension never vanishes on the acting factor `S`.

## Main results

* `TauCeti.IsCanonicalExtension.exists_sign_mul_irreducibleCharacter_zpowers`: the sign
  relation on the fixed subgroup of one element.
* `TauCeti.IsCanonicalExtension.apply_inr_ne_zero`: nonvanishing on the acting factor.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Corollary 4, p. 1473.
-/

public section

open SemidirectProduct Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S]
  [MulDistribMulAction S Γ] [Finite Γ] [Finite S] {χ : Γ → k}
  {ψ : Γ ⋊[MulDistribMulAction.toMulAut S Γ] S → k}

/-- **Glauberman's sign at one acting element** (Glauberman 1968, Corollary 4).
For any `a : S`, the canonical extension on `a C_Γ(a)` is a signed irreducible character of
`C_Γ(a)`, assuming only that `|Γ|` is coprime to `|⟨a⟩|`. No cyclicity or solvability of
`S` is required. -/
theorem IsCanonicalExtension.exists_sign_mul_irreducibleCharacter_zpowers
    (a : S) (hcop : (Nat.card Γ).Coprime (Nat.card (zpowers a)))
    (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) :
    ∃ (ε : ℤˣ) (β : FixedPoints.subgroup (zpowers a) Γ → k),
      β ∈ irreducibleCharacters k _ ∧
        ∀ t : FixedPoints.subgroup (zpowers a) Γ,
          ψ (inr a * inl (t : Γ)) = ((ε : ℤ) : k) * β t := by
  have hres := hψ.comp_map (zpowers a).subtype hχ
  -- The restricted action's homomorphism is the composite with the subgroup inclusion.
  have hres' : IsCanonicalExtension (MulDistribMulAction.toMulAut (zpowers a) Γ) χ
      (ψ ∘ SemidirectProduct.map (MonoidHom.id Γ) (zpowers a).subtype
        (fun _ => (MonoidHom.id_comp _).trans (MonoidHom.comp_id _).symm)) := hres
  have hgen : zpowers (⟨a, mem_zpowers a⟩ : zpowers a) = ⊤ := by
    apply Subgroup.map_injective (zpowers a).subtype_injective
    simp
  obtain ⟨ε, β, hβ, h⟩ := hres'.exists_sign_mul_irreducibleCharacter hcop hχ hgen
  -- The semidirect-product map includes both coordinates into the original product.
  refine ⟨ε, β, hβ, fun t => ?_⟩
  simpa only [Function.comp_apply, map_mul, SemidirectProduct.map_inl,
    SemidirectProduct.map_inr, MonoidHom.id_apply, Subgroup.coe_subtype] using h t

/-- The canonical extension of an invariant irreducible character does not vanish at an
acting element whose order is coprime to `|Γ|`. -/
theorem IsCanonicalExtension.apply_inr_ne_zero
    (a : S) (hcop : (Nat.card Γ).Coprime (Nat.card (zpowers a)))
    (hχ : χ ∈ irreducibleCharacters k Γ)
    (hψ : IsCanonicalExtension (MulDistribMulAction.toMulAut S Γ) χ ψ) :
    ψ (inr a) ≠ 0 := by
  obtain ⟨ε, β, hβ, h⟩ := hψ.exists_sign_mul_irreducibleCharacter_zpowers a hcop hχ
  simpa using (h 1).trans_ne (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero ε))
    (apply_one_ne_zero_of_mem_irreducibleCharacters hβ))

end TauCeti
