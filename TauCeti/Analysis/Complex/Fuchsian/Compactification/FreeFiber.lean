/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Degree
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Fiber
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

variable {Δ Γ : Subgroup PSL(2, ℝ)}

/-- The number of lifts times the target stabilizer order is the subgroup index when
the source stabilizers above this orbit are trivial. No discreteness or finiteness is
needed. The stabilizer acts freely on the cosets, which split into copies of that group. -/
theorem card_fiber_compactifiedQuotientMap_mul_card_stabilizer_eq_index (h : Δ ≤ Γ) (z : ℍ)
    (hf : ∀ w : ℍ, orbitRel Γ ℍ w z → stabilizer Δ w = ⊥) :
    Nat.card {y : Δ.CompactifiedQuotient //
      compactifiedQuotientMap h y = .ofQuotient (Quotient.mk'' z)} *
        Nat.card (stabilizer Γ z) = (Δ.subgroupOf Γ).index := by
  have free (c : Γ ⧸ Δ.subgroupOf Γ) : stabilizer (↥(stabilizer Γ z)) c = ⊥ := by
    induction c using QuotientGroup.induction_on with
    | H g =>
      have hw : orbitRel Γ ℍ (g⁻¹ • z) z := ⟨g⁻¹, rfl⟩
      rw [eq_bot_iff_card, card_stabilizer_coset_eq_card_stabilizer_inv_smul,
        card_stabilizer_subgroupOf h, hf _ hw, card_bot]
  rw [← Nat.card_congr (orbitFiberEquivCompactifiedFiber h (Quotient.mk'' z)),
    card_fiber_orbitRel_map_eq_card_stabilizerOrbitRelQuotient h z, ← Nat.card_prod]
  exact (Nat.card_congr (selfEquivOrbitsQuotientProd free)).symm

variable [DiscreteTopology Γ]

/-- Above an orbit on which the subgroup acts freely, the multiplicity at each lift is
the order of the target stabilizer. -/
theorem localMultiplicity_compactifiedQuotientMap_eq_card_stabilizer_of_stabilizer_eq_bot
    (h : Δ ≤ Γ) (z : ℍ)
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
theorem ncard_fiber_compactifiedQuotientMap_mul_card_stabilizer_eq_degree
    (h : Δ ≤ Γ) [Δ.IsFiniteRelIndex Γ]
    (z : ℍ) (hf : ∀ w : ℍ, orbitRel Γ ℍ w z → stabilizer Δ w = ⊥) :
    letI : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
    (compactifiedQuotientMap h ⁻¹' {ofQuotient (Quotient.mk'' z)}).ncard *
      Nat.card (stabilizer Γ z) = degree (compactifiedQuotientMap h) := by
  let : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
  rw [degree_compactifiedQuotientMap, ← Nat.card_coe_set_eq]
  exact card_fiber_compactifiedQuotientMap_mul_card_stabilizer_eq_index h z hf

end Subgroup
