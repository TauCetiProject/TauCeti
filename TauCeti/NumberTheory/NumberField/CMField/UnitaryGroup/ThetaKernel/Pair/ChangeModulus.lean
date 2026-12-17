/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ConjFreeModulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Refinement

/-!
# Change of modulus for the theta kernel of a unitary pair

A finite test function can be viewed at any finer conjugation-free modulus by pulling it back
under reduction. The resulting theta kernel is independent of the choice of finer modulus,
even when the refinement introduces new places.

## Attribution

Adapted from `New.modKernel_factor` in `grh/src/Lib/Weil/DualPair/KernelLaws.lean` of
https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)
  [DecidableEq (InfinitePlace E)] {𝔪 𝔫 : Modulus E}

/-- The theta kernel is unchanged by pulling its residue function back to a finer modulus. -/
theorem modKernel_factor (hn : 𝔫.IsConjFree) (h : 𝔫.finitePart ≤ 𝔪.finitePart)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.modKernel a b h₄ h₇ θ hn
        (fun x ↦ Ψ (Ideal.Quotient.factor (completedIdeal_mono E h) ∘ x)) P p =
      W.modKernel a b h₄ h₇ θ (hn.of_finitePart_le h) Ψ P p := by
  rw [modKernel_apply, modKernel_apply, modDatum_factor W hn h Ψ]

end TauCeti.WeilData
