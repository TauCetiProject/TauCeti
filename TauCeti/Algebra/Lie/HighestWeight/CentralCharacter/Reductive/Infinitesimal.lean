/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Reductive.Points

/-!
# Infinitesimal weights for reductive Lie algebras

Use the ordinary Weyl group action for infinitesimal parameters. The
Verma weight is the infinitesimal weight minus the Weyl vector on the
derived Lie algebra. The central functional is unchanged.

For AutomorphicFormsOnReductiveGroups §§2.2 and 5.1 one must test the
shifted parameter for L-algebraicity. In particular this convention
does not identify the infinitesimal weight of the trivial module with
the zero highest weight.
-/

public section

namespace TauCeti

open LieAlgebra TauCeti.UniversalEnvelopingAlgebra

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] [HasCentralRadical k L]
  {H : LieSubalgebra k (derivedSeries k L 1)} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable k H (derivedSeries k L 1)]
  (b : (IsKilling.rootSystem H).Base)
  (M : Type*) [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]

/-- The ordinary infinitesimal weight of a module for a reductive Lie algebra.
The central part is `ζ` and the semisimple part is `μ`. -/
@[expose]
def HasInfinitesimalWeight (ζ : Module.Dual k (center k L)) (μ : Module.Dual k H) : Prop :=
  HasInfinitesimalCharacter k L M
    (reductiveCentralCharacter b ζ (μ - weylVector (IsKilling.rootSystem H) b))

variable {b M} {ζ : Module.Dual k (center k L)} {μ : Module.Dual k H}

namespace HasInfinitesimalWeight

/-- Every representative of the Weyl orbit works. -/
theorem smul (h : HasInfinitesimalWeight b M ζ μ)
    (w : (IsKilling.rootSystem H).weylGroup) :
    HasInfinitesimalWeight b M ζ (w • μ) := by
  let ρ := weylVector (IsKilling.rootSystem H) b
  have hshift : w • μ - ρ = dotAction (IsKilling.rootSystem H) b w (μ - ρ) := by
    rw [eq_comm, dotAction_eq_iff, sub_add_cancel, sub_add_cancel]
  have hw : reductiveCentralCharacter b ζ (w • μ - ρ) =
      reductiveCentralCharacter b ζ (μ - ρ) := by
    apply (AlgHom.cancel_right (f := (reductiveCenterEquiv k L).symm.toAlgHom)
      (reductiveCenterEquiv k L).symm.surjective).mp
    apply Algebra.TensorProduct.ext'
    intro a c
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hshift,
      reductiveCentralCharacter_reductiveCenterEquiv_symm_tmul, vermaCentralCharacter_dotAction]
  rwa [HasInfinitesimalWeight, hw]

variable {N : Type*} [AddCommGroup N] [Module k N] [LieRingModule L N] [LieModule k L N]

/-- The infinitesimal weight does not depend on the realization of the module. -/
theorem congr (e : M ≃ₗ⁅k,L⁆ N) :
    HasInfinitesimalWeight b M ζ μ ↔ HasInfinitesimalWeight b N ζ μ := by
  unfold HasInfinitesimalWeight
  exact ⟨fun h ↦ h.of_surjective e.toLieModuleHom e.surjective,
    fun h ↦ h.of_injective e.toLieModuleHom e.injective⟩

end HasInfinitesimalWeight

variable (b M) in
/-- Over an algebraically closed field the existence of an infinitesimal weight
is equivalent to the existence of an algebra character acting by scalars. -/
theorem exists_hasInfinitesimalWeight_iff [IsAlgClosed k] :
    (∃ ζ μ, HasInfinitesimalWeight b M ζ μ) ↔
      ∃ χ, HasInfinitesimalCharacter k L M χ := by
  constructor
  · rintro ⟨ζ, μ, h⟩
    exact ⟨_, h⟩
  · rintro ⟨χ, h⟩
    obtain ⟨ζ, lam, hlam⟩ := h.exists_reductiveCentralCharacter b
    exact ⟨ζ, lam + weylVector (IsKilling.rootSystem H) b, by
      simpa only [HasInfinitesimalWeight, add_sub_cancel_right] using hlam⟩

variable (b) in
/-- For a nonzero module with infinitesimal character, the ordinary weights
form a single nonempty Weyl orbit, with the central functional fixed. -/
theorem UniversalEnvelopingAlgebra.HasInfinitesimalCharacter.exists_weight_orbit
    [IsAlgClosed k] [Nontrivial M] {χ} (h : HasInfinitesimalCharacter k L M χ) :
    ∃ ζ μ, ∀ ζ' μ', HasInfinitesimalWeight b M ζ' μ' ↔
      ζ = ζ' ∧ ∃ w : (IsKilling.rootSystem H).weylGroup, w • μ = μ' := by
  obtain ⟨ζ, lam, hlam⟩ := h.exists_reductiveCentralCharacter b
  refine ⟨ζ, lam + weylVector (IsKilling.rootSystem H) b, fun ζ' μ' ↦ ?_⟩
  rw [HasInfinitesimalWeight, hlam.reductiveCentralCharacter_iff]
  simp only [dotAction_eq_iff, sub_add_cancel]

end TauCeti
