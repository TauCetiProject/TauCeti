/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Jumps
-- Non-public: used only inside proofs.
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.CharacterTwist

/-!
# Hodge–Tate jumps of a twist by a character

Let `ρ` be a representation of `Gal(Ω/K)` over `ℚ_ℓᵃˡᵍ` and `ρ'` its twist by a character
`a : Gal(Ω/K) → ℚ_ℓᵃˡᵍ`, so `ρ'(g) x = a(g) ρ(g) x`, and let `μ` be a representation on which
`Gal(Ω/K)` acts through the same scalars `a`. If at a place `A` of `Ω` the jumps of `μ` contain
`u σ` at each complex embedding `σ` of `K`, then twisting shifts the jumps by `u`: any comparison
of the jumps of `ρ` with multisets `J σ` (`TauCeti.GaloisRep.JumpsRelAt`) gives the same
comparison of the jumps of `ρ'` with `J σ` shifted by `u σ`.

## Main results

* `TauCeti.GaloisRep.JumpsRelAt.twist`: a comparison of jumps passes to the twist, with `J`
  shifted by `u`.
* `TauCeti.GaloisRep.jumpsRelAt_twist_iff`: the converse, so the comparisons are equivalent.

## Provenance

`TauCeti.GaloisRep.JumpsRelAt.twist` follows `New.GaloisRep.JumpsRelAt.twist`
(`src/Lib/PadicHodge/Characters.lean`) of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC), descended from grh-lean
(https://github.com/lsernau/grh-lean). Here the character is any representation acting through
scalars, and its jumps need only contain `u σ` (`TauCeti.GaloisRep.OccursIn`) rather than be
exactly `{u σ}`.
-/

public section

namespace TauCeti.GaloisRep

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω : Type*} [Field Ω] {K : Type*} [Field K] [Algebra K Ω]
  [Normal K Ω] [IsAlgClosed Ω] {A : ValuationSubring Ω} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {V M : Type*} [AddCommMonoid V] [Module (PadicAlgCl ℓ) V] [AddCommMonoid M]
  [Module (PadicAlgCl ℓ) M] {ρ ρ' : Representation (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V}
  {μ : Representation (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) M}

/-- **Twisting shifts the jumps, as an equivalence.** Let `ρ'(g) = a(g) ρ(g)` be the twist of `ρ`
by scalars `a(g)` through which `Gal(Ω/K)` acts on `μ`, and suppose the jumps of `μ` at `A`
contain `u σ` for each complex embedding `σ` of `K`. The relation `R` holds between the
multiplicities in `J σ` shifted by `u σ` and the jumps of `ρ'` at `A` exactly when it holds between
those in `J σ` and the jumps of `ρ`. -/
theorem jumpsRelAt_twist_iff {R : ℕ → ℕ → Prop} {J : (K →+* ℂ) → Multiset ℤ}
    {u : (K →+* ℂ) → ℤ} (a : (Ω ≃ₐ[K] Ω) → PadicAlgCl ℓ) (hμ : ∀ g x, μ g x = a g • x)
    (hu : JumpsRelAt K μ A ι OccursIn fun σ ↦ {u σ}) (h_twist : ∀ g x, ρ' g x = a g • ρ g x) :
    JumpsRelAt K ρ' A ι R (fun σ ↦ (J σ).map (· + u σ)) ↔ JumpsRelAt K ρ A ι R J := by
  simp only [jumpsRelAt_iff]
  refine forall_congr' fun L ↦ forall_congr' fun g ↦ ?_
  set σ := L.complexEmbedding K ι g
  -- the character has a nonzero Hodge–Tate map of weight `u σ`
  have hne : PadicComplex.hodgeTateMaps (L.toGal K) (decompRep K μ A)
      ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp g) (u σ) ≠ ⊥ := by
    intro h
    refine jumpsRelAt_iff.1 hu L g (u σ) (by simp [σ]) ?_
    rw [PadicComplex.hodgeTateJump_def, h, finrank_bot]
  exact PadicComplex.forall_count_map_add_hodgeTateJump_twist_iff_of_hodgeTateMaps_ne_bot
    (ρ_μ := decompRep K μ A) (ρ := decompRep K ρ A) (ρ' := decompRep K ρ' A)
    (fun s ↦ a s) (fun x ↦ .of_forall fun s ↦ hμ s x) hne
    (fun x ↦ .of_forall fun s ↦ h_twist s x) R (J σ)

/-- **Twisting shifts the jumps.** Let `ρ'(g) = a(g) ρ(g)` be the twist of `ρ` by scalars `a(g)`
through which `Gal(Ω/K)` acts on `μ`, and suppose the jumps of `μ` at `A` contain `u σ` for each
complex embedding `σ` of `K`. If the relation `R` holds between the multiplicities in `J σ` and
the jumps of `ρ` at `A`, it holds between those in `J σ` shifted by `u σ` and the jumps of
`ρ'`. -/
theorem JumpsRelAt.twist {R : ℕ → ℕ → Prop} {J : (K →+* ℂ) → Multiset ℤ}
    (h : JumpsRelAt K ρ A ι R J) {u : (K →+* ℂ) → ℤ} (a : (Ω ≃ₐ[K] Ω) → PadicAlgCl ℓ)
    (hμ : ∀ g x, μ g x = a g • x) (hu : JumpsRelAt K μ A ι OccursIn fun σ ↦ {u σ})
    (h_twist : ∀ g x, ρ' g x = a g • ρ g x) :
    JumpsRelAt K ρ' A ι R (fun σ ↦ (J σ).map (· + u σ)) :=
  (jumpsRelAt_twist_iff a hμ hu h_twist).2 h

end TauCeti.GaloisRep
