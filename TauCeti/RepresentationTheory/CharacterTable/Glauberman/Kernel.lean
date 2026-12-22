/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.RepresentationTheory.CharacterTable.Automorphism
public import TauCeti.RepresentationTheory.CoprimeAction

/-!
# The kernel in the equality case of Glauberman's restriction formula

Let `S` act coprimely on the finite group `Γ`, with `S` or `Γ` solvable, and put
`C = FixedPoints.subgroup S Γ`. If a character `χ` extends to `Γ ⋊ S` and its restriction
to `C` is irreducible, then `Γ = C · ker χ`. We express the conclusion by a character
equation: each `g` has the form `c h`,
with `c ∈ C` and `χ(h) = χ(1)`.

In particular, if `χ|_C = ε λ` for a sign `ε` and an irreducible character `λ`, then
`ε = 1` and this kernel conclusion holds. This is the equality case of Glauberman's
restriction formula; it needs no cyclicity assumption on the acting group.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), Corollary 5 (b), p. 1474.
-/

public section

open SemidirectProduct

namespace Representation

open TauCeti

variable {k Γ S V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] [Group S]
  [MulDistribMulAction S Γ] [Finite Γ] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]
  (ρ : Representation k (Γ ⋊[MulDistribMulAction.toMulAut S Γ] S) V)

/-- If an extension restricts irreducibly to the fixed subgroup, every element of `Γ`
is a fixed element times an element on which its character takes its degree. -/
theorem exists_mem_fixedPoints_subgroup_inv_mul_character_eq_character_one
    (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable Γ)
    (hres : ρ.character ∘ (inl.comp (FixedPoints.subgroup S Γ).subtype) ∈
      irreducibleCharacters k _) (g : Γ) :
    ∃ c : FixedPoints.subgroup S Γ, ρ.character (inl ((c : Γ)⁻¹ * g)) = ρ.character 1 := by
  let σ : Representation k (FixedPoints.subgroup S Γ) V :=
    ρ.comp (inl.comp (FixedPoints.subgroup S Γ).subtype)
  have : σ.IsIrreducible :=
    σ.isIrreducible_of_character_comp_mem_irreducibleCharacters (MonoidHom.id _) hres
  obtain ⟨c, hc⟩ := ρ.exists_mem_fixedPoints_subgroup_inv_mul_mem_ker hcop hsolv g
  refine ⟨c, ?_⟩
  have heq : ρ (inl ((c : Γ)⁻¹ * g)) = 1 := by
    simpa using MonoidHom.mem_ker.1 hc
  simp only [Representation.character, heq, map_one]

/-- **The equality case of Glauberman's restriction formula.** If the restriction of an
extension to the fixed subgroup is a signed irreducible character, the sign is positive
and `Γ = C · ker χ`, expressed by a fixed element and a character equation for every `g`.
Here `χ` is the character of the restriction of `ρ` to `Γ`. -/
theorem eq_one_and_exists_mem_fixedPoints_subgroup_inv_mul_character_eq_character_one
    (hcop : (Nat.card Γ).Coprime (Nat.card S))
    (hsolv : Group.IsSolvable S ∨ Group.IsSolvable Γ)
    {ε : ℤˣ} {β : FixedPoints.subgroup S Γ → k}
    (hβ : β ∈ irreducibleCharacters k _)
    (hres : ∀ c : FixedPoints.subgroup S Γ, ρ.character (inl (c : Γ)) =
      ((ε : ℤ) : k) * β c) :
    ε = 1 ∧ ∀ g : Γ, ∃ c : FixedPoints.subgroup S Γ,
      ρ.character (inl ((c : Γ)⁻¹ * g)) = ρ.character 1 := by
  obtain ⟨m, τ, hτ, hτchar⟩ := mem_irreducibleCharacters_iff.1 hβ
  have hm : β 1 = (m : k) := by
    rw [← hτchar, Representation.char_one, Module.finrank_fin_fun]
  have hsign : ε = 1 := by
    rcases Int.units_eq_one_or ε with h | rfl
    · exact h
    · have hdegree : (Module.finrank k V : k) = -(m : k) := by
        simpa [hm] using hres 1
      have heq : (Module.finrank k V : ℤ) = -(m : ℤ) := by exact_mod_cast hdegree
      have hpos : 0 < m := by simpa using hτ.finrank_pos
      omega
  refine ⟨hsign,
    ρ.exists_mem_fixedPoints_subgroup_inv_mul_character_eq_character_one hcop hsolv ?_⟩
  have heq : ρ.character ∘ (inl.comp (FixedPoints.subgroup S Γ).subtype) = β := by
    ext c
    simpa [hsign] using hres c
  rwa [heq]

end Representation
