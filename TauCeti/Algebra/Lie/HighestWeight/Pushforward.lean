/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Module
public import TauCeti.Algebra.Lie.Weights.Pushforward

/-!
# Normalized weight multiplicities of a highest weight module

Pushing normalized weight multiplicities along any finite labelling of an additive
subgroup containing the generating highest weight and the simple roots preserves total mass.
-/

public section

namespace TauCeti

open LieAlgebra _root_.LieModule Module

variable {K L : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- Every weight of the generated module lies in any additive subgroup containing the
highest weight and the simple roots. Thus every finite labelling of that subgroup gives
total mass one. -/
theorem sum_normalizedWeightPushforward_of_isHighestWeightVector
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] {b : (IsKilling.rootSystem H).Base} {lam : Dual K H} {v : M}
    (hv : IsHighestWeightVector b lam v) (hgen : LieSubmodule.lieSpan K L {v} = ⊤)
    {Q : AddSubgroup (Dual K H)} (hlam : lam ∈ Q)
    (hroot : ∀ i ∈ b.support, (IsKilling.rootSystem H).root i ∈ Q)
    {A : Type*} [Fintype A] (φ : Q → A) :
    ∑ a, normalizedWeightPushforward M φ a = 1 := by
  have : Nontrivial M := ⟨v, 0, hv.ne_zero⟩
  have : IsTriangularizable K H M :=
    isTriangularizable_of_isHighestWeightVector_of_lieSpan_eq_top hv hgen
  refine sum_normalizedWeightPushforward M φ fun χ hχ ↦ ?_
  have hμ := (not_congr formalCharacter_coeff_eq_zero_iff).mp (Finsupp.mem_support_iff.mp hχ)
  exact (hv.map_mem_iff_of_lieSpan_eq_top hgen (AddMonoidHom.id _) Q hroot hμ).2 hlam

end TauCeti
