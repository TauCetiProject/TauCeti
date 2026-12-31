/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Reductive.Points
import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Reductive.ChangeBase

/-!
# Infinitesimal weights for reductive Lie algebras

A module `M` has infinitesimal weight `(ζ, μ)` for a base `b` when the centre of its universal
enveloping algebra acts through the character with Verma parameter `(ζ, μ - ρ)`. Here `ρ` is the
Weyl vector on the derived Lie algebra. This shift turns dot orbits into ordinary Weyl orbits.

For L-algebraicity the lattice test uses `(ζ, μ)` itself. For C-algebraicity it uses
`(ζ, μ - ρ)`. For example, the trivial module has infinitesimal weight `(0, ρ)`.

* `TauCeti.HasInfinitesimalWeight.changeBase` gives independence of the positive system.
* `TauCeti.HasInfinitesimalWeight.smul` gives Weyl invariance.
* `TauCeti.HasInfinitesimalWeight.iff_exists_smul_eq` describes all infinitesimal weights of
  a nonzero module over an algebraically closed field once one weight is known.
* `TauCeti.exists_hasInfinitesimalWeight_iff` says that over an algebraically closed field a
  module has an infinitesimal weight if and only if it has an infinitesimal character.

## References

* K. Buzzard and T. Gee, [The conjectural connections between automorphic representations and
  Galois representations](https://arxiv.org/abs/1009.0785), §2.3, Definitions 2.3.1 and 2.3.3,
  for the L-algebraic and C-algebraic normalizations.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter V, §5, for the
  Harish-Chandra parametrization of infinitesimal characters.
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

/-- The centre of `U(L)` acts on `M` through the character with Verma parameter
`(ζ, μ - ρ)`. Thus a Verma weight `λ` on the derived Lie algebra corresponds to `μ = λ + ρ`. -/
def HasInfinitesimalWeight (ζ : Module.Dual k (center k L)) (μ : Module.Dual k H) : Prop :=
  HasInfinitesimalCharacter k L M
    (reductiveCentralCharacter b ζ (μ - weylVector (IsKilling.rootSystem H) b))

theorem hasInfinitesimalWeight_iff (ζ : Module.Dual k (center k L)) (μ : Module.Dual k H) :
    HasInfinitesimalWeight b M ζ μ ↔ HasInfinitesimalCharacter k L M
      (reductiveCentralCharacter b ζ (μ - weylVector (IsKilling.rootSystem H) b)) :=
  Iff.rfl

/-- Shifting a Verma weight by the Weyl vector gives the ordinary infinitesimal weight. -/
theorem hasInfinitesimalWeight_add_weylVector_iff (ζ : Module.Dual k (center k L))
    (lam : Module.Dual k H) :
    HasInfinitesimalWeight b M ζ (lam + weylVector (IsKilling.rootSystem H) b) ↔
      HasInfinitesimalCharacter k L M (reductiveCentralCharacter b ζ lam) := by
  rw [hasInfinitesimalWeight_iff, add_sub_cancel_right]

variable {b M} {ζ : Module.Dual k (center k L)} {μ : Module.Dual k H}

/-- The same ordinary infinitesimal weight works for any choice of positive roots.
The Verma parameter changes from `μ - ρ_b` to `μ - ρ_b'`. -/
theorem HasInfinitesimalWeight.changeBase (h : HasInfinitesimalWeight b M ζ μ)
    (b' : (IsKilling.rootSystem H).Base) :
    HasInfinitesimalWeight b' M ζ μ := by
  rwa [hasInfinitesimalWeight_iff, reductiveCentralCharacter_sub_weylVector_eq b' b,
    ← hasInfinitesimalWeight_iff]

section

variable (M ζ μ)

/-- It suffices to test one prescribed positive system. -/
theorem forall_hasInfinitesimalWeight_iff (b : (IsKilling.rootSystem H).Base) :
    (∀ b', HasInfinitesimalWeight b' M ζ μ) ↔ HasInfinitesimalWeight b M ζ μ :=
  ⟨fun h ↦ h b, fun h ↦ h.changeBase⟩

/-- Having this weight for some base is equivalent to having it for every base,
even for an abelian Lie algebra. -/
theorem forall_hasInfinitesimalWeight_iff_exists :
    (∀ b, HasInfinitesimalWeight b M ζ μ) ↔ ∃ b, HasInfinitesimalWeight b M ζ μ := by
  obtain ⟨b⟩ := (IsKilling.rootSystem H).nonempty_base
  exact ⟨fun h ↦ ⟨b, h b⟩, fun ⟨_, h⟩ ↦ h.changeBase⟩

end

namespace HasInfinitesimalWeight

/-- If `M` has infinitesimal weight `(ζ, μ)`, it has infinitesimal weight `(ζ, w • μ)` for every
element `w` of the Weyl group acting by the ordinary action. -/
theorem smul (h : HasInfinitesimalWeight b M ζ μ)
    (w : (IsKilling.rootSystem H).weylGroup) :
    HasInfinitesimalWeight b M ζ (w • μ) := by
  let ρ := weylVector (IsKilling.rootSystem H) b
  have hshift : w • μ - ρ = dotAction (IsKilling.rootSystem H) b w (μ - ρ) := by
    rw [eq_comm, dotAction_eq_iff, sub_add_cancel, sub_add_cancel]
  rw [hasInfinitesimalWeight_iff, hshift, reductiveCentralCharacter_dotAction]
  exact (hasInfinitesimalWeight_iff b M ζ μ).mp h

@[simp]
theorem smul_iff (w : (IsKilling.rootSystem H).weylGroup) :
    HasInfinitesimalWeight b M ζ (w • μ) ↔ HasInfinitesimalWeight b M ζ μ :=
  ⟨fun h ↦ by simpa only [inv_smul_smul] using h.smul w⁻¹, fun h ↦ h.smul w⟩

/-- Over an algebraically closed field, all infinitesimal weights of a nonzero module
have the same central part and form one ordinary Weyl orbit. -/
theorem iff_exists_smul_eq [IsAlgClosed k] [Nontrivial M] (h : HasInfinitesimalWeight b M ζ μ)
    {ζ' : Module.Dual k (center k L)} {μ' : Module.Dual k H} :
    HasInfinitesimalWeight b M ζ' μ' ↔
      ζ = ζ' ∧ ∃ w : (IsKilling.rootSystem H).weylGroup, w • μ = μ' := by
  rw [hasInfinitesimalWeight_iff] at h ⊢
  rw [h.reductiveCentralCharacter_iff]
  simp only [dotAction_eq_iff, sub_add_cancel]

end HasInfinitesimalWeight

variable {N : Type*} [AddCommGroup N] [Module k N] [LieRingModule L N] [LieModule k L N]

/-- The infinitesimal weight does not depend on the realization of the module. -/
theorem _root_.LieModuleEquiv.hasInfinitesimalWeight_iff (e : M ≃ₗ⁅k,L⁆ N) :
    HasInfinitesimalWeight b M ζ μ ↔ HasInfinitesimalWeight b N ζ μ := by
  simp only [TauCeti.hasInfinitesimalWeight_iff]
  exact e.hasInfinitesimalCharacter_iff

variable (b M) in
/-- Over an algebraically closed field a module has an infinitesimal weight if and only if
it has an infinitesimal character. -/
theorem exists_hasInfinitesimalWeight_iff [IsAlgClosed k] :
    (∃ ζ μ, HasInfinitesimalWeight b M ζ μ) ↔
      ∃ χ, HasInfinitesimalCharacter k L M χ := by
  constructor
  · rintro ⟨ζ, μ, h⟩
    exact ⟨_, (hasInfinitesimalWeight_iff b M ζ μ).mp h⟩
  · rintro ⟨χ, h⟩
    obtain ⟨ζ, lam, hlam⟩ := h.exists_reductiveCentralCharacter b
    exact ⟨ζ, _, (hasInfinitesimalWeight_add_weylVector_iff b M ζ lam).mpr hlam⟩

namespace UniversalEnvelopingAlgebra.HasInfinitesimalCharacter

variable (b) in
/-- Over an algebraically closed field the infinitesimal weights of a nonzero module with
infinitesimal character form a single nonempty Weyl orbit, with the central functional fixed. -/
theorem exists_forall_hasInfinitesimalWeight_iff
    [IsAlgClosed k] [Nontrivial M] {χ} (h : HasInfinitesimalCharacter k L M χ) :
    ∃ ζ μ, ∀ ζ' μ', HasInfinitesimalWeight b M ζ' μ' ↔
      ζ = ζ' ∧ ∃ w : (IsKilling.rootSystem H).weylGroup, w • μ = μ' := by
  obtain ⟨ζ, μ, hμ⟩ := (exists_hasInfinitesimalWeight_iff b M).mpr ⟨χ, h⟩
  exact ⟨ζ, μ, fun _ _ ↦ hμ.iff_exists_smul_eq⟩

end UniversalEnvelopingAlgebra.HasInfinitesimalCharacter

end TauCeti
