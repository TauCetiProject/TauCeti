/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Algebra.Operations
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.UnitsCharacter
import TauCeti.RepresentationTheory.Continuous.IntegralModel.Character
import TauCeti.RepresentationTheory.Continuous.IntegralModel.Unipotent
import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags

/-!
# Integral models over the ℓ-adic integers

An integral character gives a chain of models indexed by the integers, with opposite
indices for dual models. In contrast, the additive group of ℓ-adic integers acting by
shears has two nonhomothetic integral models. The inverse of ℓ obstructs both a model
for the character n ↦ ℓⁿ and stability of the standard lattice under arbitrary shears.
-/

open Submodule
open scoped Pointwise

namespace TauCeti.Examples

open GaloisLattice GaloisLattice.IntegralModel ContinuousRep

section Character

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [ContinuousInv Γ]
  [TopologicalSpace (Module.Dual ℚ_[ℓ] ℚ_[ℓ])] [IsModuleTopology ℚ_[ℓ] (Module.Dual ℚ_[ℓ] ℚ_[ℓ])]

/-- Every integral model of a unit-valued character has a unique exponent k, and its
dual has exponent -k in the inverse character line. -/
example (χ : Γ →ₜ* ℤ_[ℓ]ˣ) :
    let χ' := (padicIntUnitsInclusion ℓ).comp χ
    ∀ Λ : IntegralModel ℤ_[ℓ] (ofCharacter χ'), ∃! k : ℤ,
      Λ.lattice = ℤ_[ℓ] ∙ ((ℓ : ℚ_[ℓ]) ^ k) ∧
      ∀ φ, φ ∈ Λ.dual.lattice ↔ dualOfCharacterIso χ' φ ∈ ℤ_[ℓ] ∙ ((ℓ : ℚ_[ℓ]) ^ (-k)) := by
  intro χ' Λ
  have hχ : ∀ g, (χ' g : ℚ_[ℓ]) ∈ (1 : Submodule ℤ_[ℓ] ℚ_[ℓ]) :=
    fun g ↦ mem_one.mpr ⟨χ g, by simp [χ']⟩
  obtain ⟨k, hk, hu⟩ := (bijective_character_zpow hχ PadicInt.irreducible_p).existsUnique Λ
  refine ⟨k, ⟨by rw [← hk, lattice_character, map_natCast], fun φ ↦ ?_⟩, fun j hj ↦ hu j ?_⟩
  · rw [← hk, mem_dual_character_iff, map_natCast, zpow_neg]
  · apply lattice_injective
    rw [lattice_character, map_natCast, hj.1]

end Character

/-- The value at -1 rules out every integral model of n ↦ ℓⁿ. -/
example (ℓ : ℕ) [Fact ℓ.Prime] :
    let χ : Multiplicative ℤ →ₜ* ℚ_[ℓ]ˣ :=
      ⟨zpowersHom _ (padicPrimeUnit ℓ),
        continuous_of_discreteTopology⟩
    ¬ Nonempty (IntegralModel ℤ_[ℓ] (ofCharacter χ)) := by
  intro χ h
  have hn := nonempty_ofCharacter_iff.mp h (Multiplicative.ofAdd (-1))
  apply inv_algebraMap_notMem_one (E := ℚ_[ℓ]) (PadicInt.irreducible_p (p := ℓ)).ne_zero
    PadicInt.irreducible_p.not_isUnit
  simpa [χ] using hn

/-- The standard lattice and the lattice obtained by shrinking the second coordinate
by ℓ are nonhomothetic models for the same action of the additive group of ℤ_ℓ. -/
example (ℓ : ℕ) [Fact ℓ.Prime] :
    let : ContinuousSMul ℤ_[ℓ] ℚ_[ℓ] :=
      continuousSMul_of_algebraMap _ _ PadicInt.isEmbedding_coe_ringHom.continuous
    let i := (algebraMapCLM ℤ_[ℓ] ℚ_[ℓ]).toContinuousAddMonoidHom
    ∃ L M : IntegralModel ℤ_[ℓ] (characterExtension i.toMultiplicative),
      L.lattice = (1 : Submodule ℤ_[ℓ] ℚ_[ℓ]).prod 1 ∧
      M.lattice = (1 : Submodule ℤ_[ℓ] ℚ_[ℓ]).prod (ℤ_[ℓ] ∙ (ℓ : ℚ_[ℓ])) ∧
      ∀ c : ℚ_[ℓ]ˣ, c • L ≠ M := by
  intro hcont i
  have hi : ∀ g, (i.toMultiplicative g).toAdd ∈ (1 : Submodule ℤ_[ℓ] ℚ_[ℓ]) :=
    fun g ↦ by simp [i]
  have hℓ : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have h : ∀ g, (i.toMultiplicative g).toAdd * ℓ ∈ (1 : Submodule ℤ_[ℓ] ℚ_[ℓ]) :=
    fun g ↦ by simpa using mul_mem_mul (hi g) (algebraMap_mem (A := ℚ_[ℓ]) (ℓ : ℤ_[ℓ]))
  refine ⟨unipotent one_ne_zero (ψ := i.toMultiplicative) (by simpa using hi),
    unipotent hℓ h, by rw [lattice_unipotent, one_eq_span], lattice_unipotent ..,
    fun c ↦ smul_unipotent_one_ne hℓ h hi ?_ c⟩
  intro he
  have hmem : (1 : ℚ_[ℓ]) ∈ ℤ_[ℓ] ∙ (ℓ : ℚ_[ℓ]) := by
    rw [he]
    exact mem_one.mpr ⟨1, map_one _⟩
  rw [← smul_one_eq_span, mem_smul_iff_inv_mul_mem hℓ, mul_one] at hmem
  have hp := PadicInt.irreducible_p (p := ℓ)
  exact inv_algebraMap_notMem_one (E := ℚ_[ℓ]) hp.ne_zero hp.not_isUnit (by simpa using hmem)

/-- The shear with entry ℓ⁻¹ takes the second basis vector outside the standard lattice. -/
example (ℓ : ℕ) [Fact ℓ.Prime] :
    characterExtension (ContinuousMonoidHom.id (Multiplicative ℚ_[ℓ]))
      (Multiplicative.ofAdd (ℓ : ℚ_[ℓ])⁻¹) (0, 1) ∉ (1 : Submodule ℤ_[ℓ] ℚ_[ℓ]).prod 1 := by
  have hp := PadicInt.irreducible_p (p := ℓ)
  intro h
  apply inv_algebraMap_notMem_one (E := ℚ_[ℓ]) hp.ne_zero hp.not_isUnit
  simpa using (mem_prod.mp h).1

end TauCeti.Examples
