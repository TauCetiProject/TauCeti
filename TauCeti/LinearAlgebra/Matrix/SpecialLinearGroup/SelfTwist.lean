/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect

/-!
# Full-image representations have no scalar self-twist

Let `ρ : G →* SL(ι, F)` be a surjective representation over a field `F` and `χ : G →* Fˣ` a
character. If a nonzero matrix `A` intertwines `ρ` with its twist `χ ⊗ ρ`, that is
`A * ρ γ = χ γ • (ρ γ * A)` for every `γ`, then `χ` is trivial. On the kernel of `ρ` the
intertwining equation reads `A = χ γ • A`, so `χ` is trivial there and descends to a homomorphism
`SL(ι, F) →* Fˣ`, which is trivial over every field
(`Matrix.SpecialLinearGroup.instSubsingletonMonoidHomUnits`).

In the language of Galois representations: a mod `p` representation with image `SL₂(𝔽_p)` is not
isomorphic to its twist by any nontrivial character, quadratic or not.

The statement concerns an actual intertwiner: after projectivizing the equation the character
disappears and nothing can be concluded. Surjectivity cannot be dropped either. Over `𝔽₅` the
diagonal matrix `diag(2, 3)` generates a cyclic subgroup of order four of `SL₂(𝔽₅)`, and the
matrix `!![0, 1; 1, 0]` intertwines it with its twist by the character sending this generator
to `-1`.

## Main results

* `Matrix.SpecialLinearGroup.eq_one_of_mul_eq_smul_mul`: a surjective representation onto
  `SL(ι, F)` admits no nontrivial scalar self-twist.

## References

* B. Bakker and J. Tsimerman, *p-torsion monodromy representations of elliptic curves over
  geometric function fields*, Ann. of Math. 184 (2016), 709–744, for the setting: full
  `p`-torsion monodromy, where actual and projective torsion isomorphisms must be distinguished.
-/

public section

namespace Matrix.SpecialLinearGroup

variable {G F ι : Type*} [Group G] [Field F] [Fintype ι] [DecidableEq ι]

/-- **A full-image representation has no scalar self-twist**: if `ρ` maps onto `SL(ι, F)` and a
nonzero matrix `A` satisfies `A * ρ γ = χ γ • (ρ γ * A)` for every `γ`, then the character `χ`
is trivial. -/
theorem eq_one_of_mul_eq_smul_mul {ρ : G →* SpecialLinearGroup ι F} {χ : G →* Fˣ}
    {A : Matrix ι ι F} (hρ : Function.Surjective ρ) (hA : A ≠ 0)
    (h : ∀ γ, A * (ρ γ : Matrix ι ι F) = (χ γ : F) • ((ρ γ : Matrix ι ι F) * A)) : χ = 1 := by
  -- On the kernel of `ρ` the intertwining equation reads `A = χ γ • A`, so `χ` is trivial there.
  have hker : ρ.ker ≤ χ.ker := fun γ hγ ↦ by
    have hγA : A = (χ γ : F) • A := by simpa [MonoidHom.mem_ker.mp hγ] using h γ
    have hsub : ((χ γ : F) - 1) • A = 0 := by rw [sub_smul, one_smul, ← hγA, sub_self]
    exact MonoidHom.mem_ker.mpr
      (Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hA)))
  -- Hence `χ` factors through `SL(ι, F)`, whose homomorphisms to `Fˣ` are all trivial.
  have hlift := (ρ.liftOfSurjective hρ).injective (a₁ := ⟨χ, hker⟩)
    (a₂ := ⟨1, by simp⟩) (Subsingleton.elim _ _)
  exact congrArg Subtype.val hlift

end Matrix.SpecialLinearGroup
