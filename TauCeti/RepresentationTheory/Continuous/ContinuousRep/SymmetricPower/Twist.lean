/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.SymmetricPower
public import TauCeti.RepresentationTheory.SymmetricPower.Twist
import TauCeti.Topology.Algebra.Group.LocallyConstant
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Continuous twists between lifts of a symmetric power

Two continuous actions on a Hausdorff vector space that agree on a positive symmetric
power agree on an open subgroup of index dividing the degree. Thus a character
relating them can be chosen locally constant. For the symmetric square this gives the continuous
quadratic ambiguity in lifting through the central quotient by `{±1}`. Restricting to
the open subgroup removes that ambiguity without making any assumption about inertia.

The comparison uses the underlying symmetric-power actions, so it does not require
a topology on the symmetric power or finite dimensionality of the original space.
-/

public section

open scoped TensorProduct

namespace TauCeti.ContinuousRep

/-- Taking a symmetric power raises a continuous twisting character to the same
power. In particular any quadratic twist disappears on the symmetric square. -/
@[simp]
theorem symmetricPower_twist {Γ M : Type*} {A : Type} [Monoid Γ] [TopologicalSpace Γ]
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [AddCommGroup M] [Module A M]
    [TopologicalSpace M] [IsModuleTopology A M] [Module.Finite A M]
    (ρ : ContinuousRep Γ A M) (χ : Γ →ₜ* Aˣ) (d : ℕ) [TopologicalSpace (Sym[A]^d M)]
    [IsModuleTopology A (Sym[A]^d M)] :
    haveI := IsModuleTopology.toContinuousSMul A M
    haveI := IsModuleTopology.toContinuousSMul A (Sym[A]^d M)
    (ρ.twist χ).symmetricPower d = (ρ.symmetricPower d).twist (χ ^ d) := by
  have := IsModuleTopology.toContinuousSMul A M
  have := IsModuleTopology.toContinuousSMul A (Sym[A]^d M)
  refine ext fun g x ↦ ?_
  simpa [twist_apply_eq_smul, -Representation.symmetricPower_charTwist] using
    LinearMap.congr_fun (DFunLike.congr_fun
      (Representation.symmetricPower_charTwist (χ : Γ →* Aˣ) ρ.toRepresentation d) g) x

variable {G K V : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V] [T2Space V]
  {ρ σ : ContinuousRep G K V} {d : ℕ}

/-- Agreement on a positive symmetric power makes the subgroup of agreement open.
Its index divides `d` by `Representation.index_eqLocus_dvd_of_symmetricPower_eq`. -/
theorem isOpen_eqLocus_of_symmetricPower_eq (hd : d ≠ 0)
    (h : σ.toRepresentation.symmetricPower d = ρ.toRepresentation.symmetricPower d) :
    IsOpen (σ.toRepresentation.eqLocus ρ.toRepresentation : Set G) := by
  have hi := Representation.index_eqLocus_dvd_of_symmetricPower_eq h
  have : (σ.toRepresentation.eqLocus ρ.toRepresentation).FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (ne_zero_of_dvd_ne_zero hd hi)
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (isClosed_eqLocus σ ρ)

variable [TopologicalSpace K] [ContinuousMul K] [ContinuousSMul K V]

/-- Two jointly continuous actions induce the same positive symmetric power precisely
when they differ by a continuous character of order dividing the degree. -/
theorem symmetricPower_eq_iff_exists_twist (hd : d ≠ 0) :
    σ.toRepresentation.symmetricPower d = ρ.toRepresentation.symmetricPower d ↔
      ∃ χ : G →ₜ* Kˣ, χ ^ d = 1 ∧ σ = ρ.twist χ := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial V with hV | hV
    · refine ⟨1, ContinuousMonoidHom.ext fun g ↦ by simp, ?_⟩
      rw [twist_one]
      exact ext fun _ _ ↦ Subsingleton.elim _ _
    obtain ⟨χ, hpow, hχ⟩ :=
      (Representation.symmetricPower_eq_iff_exists_charTwist hd).mp h
    have hopen := isOpen_eqLocus_of_symmetricPower_eq hd h
    rw [hχ, Representation.eqLocus_charTwist] at hopen
    let ψ : G →ₜ* Kˣ := ⟨χ, (χ.isLocallyConstant_of_isOpen_ker hopen).continuous⟩
    refine ⟨ψ, ContinuousMonoidHom.ext fun g ↦ ?_, ?_⟩
    · simpa [ψ] using DFunLike.congr_fun hpow g
    · refine ext fun g x ↦ ?_
      simpa [ψ] using LinearMap.congr_fun (DFunLike.congr_fun hχ g) x
  · rintro ⟨χ, hχ, rfl⟩
    have hpow : (χ : G →* Kˣ) ^ d = 1 :=
      MonoidHom.ext fun g ↦ by simpa using DFunLike.congr_fun hχ g
    rw [toRepresentation_twist, Representation.symmetricPower_charTwist, hpow,
      Representation.charTwist_one]

/-- Continuous lifts of a fixed representation modulo the central signs differ by a
continuous quadratic character, possibly trivial. On a nonzero space the character is unique by
`TauCeti.ContinuousRep.twist_injective`. -/
theorem mk'_comp_toHomUnits_eq_iff_exists_twist :
    (QuotientGroup.mk' (Subgroup.zpowers (-1 : (Module.End K V)ˣ))).comp
        σ.toRepresentation.toHomUnits =
      (QuotientGroup.mk' (Subgroup.zpowers (-1 : (Module.End K V)ˣ))).comp
        ρ.toRepresentation.toHomUnits ↔
      ∃ χ : G →ₜ* Kˣ, χ ^ 2 = 1 ∧ σ = ρ.twist χ := by
  rw [← Representation.symmetricPower_two_eq_iff_mk'_comp_toHomUnits_eq,
    symmetricPower_eq_iff_exists_twist (by decide : 2 ≠ 0)]

end TauCeti.ContinuousRep
