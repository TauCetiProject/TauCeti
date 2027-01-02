/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Basic
public import TauCeti.RepresentationTheory.Induction.ClassFunction

import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Coinduced
import TauCeti.RepresentationTheory.Induction.Character

/-!
# The character of a continuously induced representation

Let `H` be an open subgroup of finite index of a locally compact group `Γ` and `σ` a continuous
representation of `H` on a free module `U` over a commutative topological ring `A`. The character
of the induced continuous representation `ind H σ` is the induced class function of the character
of `σ`:

`χ_{ind H σ}(g) = ∑_{t ∈ Γ ⧸ H, t⁻¹ g t ∈ H} χ_σ(t⁻¹ g t)`,

a sum over the cosets fixed by `g`, with no division by any group order.

Since `H` is open, every `H`-equivariant function `Γ → U` is continuous, so forgetting continuity
identifies the induced module with Mathlib's coinduced module of functions
(`TauCeti.ContinuousRep.indVLinearEquivCoindV`), compatibly with the actions of `Γ`; the formula is
then `Representation.character_coind_subtype`.

## Main results

* `TauCeti.ContinuousRep.character_toRepresentation_ind`: the character of `ind H σ` is
  `H.indClassFun` of the character of `σ`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §7.2, Theorem 12.
-/

public section

namespace TauCeti.ContinuousRep

variable {Γ A U : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [CommRing A] [TopologicalSpace A] [AddCommGroup U] [Module A U]
  [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul A U] {H : Subgroup Γ}

/-- **The character of an induced continuous representation.** For `H` open of finite index and
`U` free, the character of `ind H σ` at `g` is the induced class function of the character of `σ`,
the sum of `χ_σ (t⁻¹ g t)` over the left coset representatives `t` with `t⁻¹ g t ∈ H`. -/
theorem character_toRepresentation_ind (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ))
    [H.FiniteIndex] [Module.Free A U] (g : Γ) :
    (ind H σ).toRepresentation.character g = H.indClassFun σ.toRepresentation.character g := by
  rw [Representation.character, ← LinearMap.trace_conj' _ (indVLinearEquivCoindV σ hH)]
  exact (congrArg (LinearMap.trace A _) (indVLinearEquivCoindV_conj_ind σ hH g)).trans
    (Representation.character_coind_subtype σ.toRepresentation g)

end TauCeti.ContinuousRep
