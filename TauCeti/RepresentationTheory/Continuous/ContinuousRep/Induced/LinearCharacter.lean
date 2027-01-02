/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Basic
import TauCeti.RepresentationTheory.Coinduced.LinearCharacter
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Coinduced

/-!
# Representations induced from continuous characters of open subgroups of index two and three

Let `H` be an open subgroup of index two or three of a topological group `Γ`, and `θ` a continuous
character of `H` with values in a topological field. The representation of `Γ` induced from `θ` is
irreducible exactly when `θ` does not extend to a continuous character of `Γ`. This is the criterion
`Representation.isIrreducible_coind_ofLinearCharacter_iff` for coinduced representations: a
character of `Γ` that is continuous on the open subgroup `H` is continuous.

## Main results

* `TauCeti.ContinuousRep.isIrreducible_ind_ofCharacter_iff`: the irreducibility criterion.
-/

public section

namespace TauCeti.ContinuousRep

variable {Γ k : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] {H : Subgroup Γ} [Field k] [TopologicalSpace k] [IsTopologicalRing k]

/-- **Irreducibility of a representation induced from a continuous character of an open subgroup of
index two or three.** It is irreducible exactly when the character does not extend to a continuous
character of `Γ`. The subgroup of index three need not be normal. -/
theorem isIrreducible_ind_ofCharacter_iff (hH : IsOpen (H : Set Γ))
    (hi : H.index = 2 ∨ H.index = 3) (θ : H →ₜ* kˣ) :
    (ind H (ofCharacter θ)).toRepresentation.IsIrreducible ↔
      ∀ ψ : Γ →ₜ* kˣ, ψ.comp (ContinuousMonoidHom.subgroupSubtype H) ≠ θ := by
  have e := indEquivCoind (ofCharacter θ) hH
  rw [toRepresentation_ofCharacter] at e
  refine (⟨fun h ↦ e.isIrreducible h, fun h ↦ e.symm.isIrreducible h⟩ : _ ↔ _).trans
    ((Representation.isIrreducible_coind_ofLinearCharacter_iff hi).trans
      ⟨fun h ψ hψ ↦ h ψ (congrArg ContinuousMonoidHom.toMonoidHom hψ), fun h ψ hψ ↦ ?_⟩)
  have hc : Continuous ψ := (ψ.continuous_iff_continuous_domRestrict_of_isOpen hH).2 <|
    θ.continuous.congr fun x ↦ (DFunLike.congr_fun hψ x).symm
  exact h ⟨ψ, hc⟩ (ContinuousMonoidHom.ext fun x ↦ DFunLike.congr_fun hψ x)

end TauCeti.ContinuousRep
