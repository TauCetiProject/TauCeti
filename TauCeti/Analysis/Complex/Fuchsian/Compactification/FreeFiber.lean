/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Degree
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Interior fibres with trivial source stabilizers

When the source acts freely above an interior orbit, the target stabilizer order is the
common multiplicity of the fibre. This counts distinct points even above an elliptic orbit.
-/

public section

open MulAction TauCeti TauCeti.RiemannSurface UpperHalfPlane
open Subgroup.CompactifiedQuotient
open scoped MatrixGroups

namespace Subgroup

variable {Δ Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]

/-- Above an orbit on which the subgroup acts freely, the multiplicity at each lift is
the order of the target stabilizer. -/
theorem localMultiplicity_compactifiedQuotientMap_of_free (h : Δ ≤ Γ) (z : ℍ)
    (hf : ∀ w : ℍ, orbitRel Γ ℍ w z → stabilizer Δ w = ⊥)
    {x : Δ.CompactifiedQuotient} (hx : compactifiedQuotientMap h x =
      ofQuotient (Quotient.mk'' z)) :
    letI : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
    localMultiplicity (compactifiedQuotientMap h) x = Nat.card (stabilizer Γ z) := by
  let : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
  cases x with
  | ofCusp C => simp at hx
  | ofQuotient p =>
    induction p using Quotient.inductionOn with | h w => ?_
    rw [compactifiedQuotientMap_ofQuotient] at hx
    have hw : orbitRel Γ ℍ w z := Quotient.exact (ofQuotient_injective hx)
    rw [localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex]
    simpa only [hf w hw, card_bot, one_mul, card_stabilizer_of_orbitRel hw] using
      card_stabilizer_mul_ellipticRamificationIndex h w

/-- For a finite-index subgroup acting freely on the orbit of `z`, the size of the fibre
times the stabilizer order at `z` equals the degree. -/
theorem ncard_fiber_mul_card_stabilizer_eq_degree (h : Δ ≤ Γ) [Δ.IsFiniteRelIndex Γ]
    (z : ℍ) (hf : ∀ w : ℍ, orbitRel Γ ℍ w z → stabilizer Δ w = ⊥) :
    letI : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
    (compactifiedQuotientMap h ⁻¹' {ofQuotient (Quotient.mk'' z)}).ncard *
      Nat.card (stabilizer Γ z) = degree (compactifiedQuotientMap h) := by
  let : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
  rw [degree_compactifiedQuotientMap,
    ← fiberMultiplicitySum_compactifiedQuotientMap h (ofQuotient (Quotient.mk'' z)),
    fiberMultiplicitySum_def, ← smul_eq_mul, ← Set.finsum_mem_const]
  exact finsum_mem_congr rfl fun x hx ↦
    (localMultiplicity_compactifiedQuotientMap_of_free h z hf
      (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx))).symm

end Subgroup
