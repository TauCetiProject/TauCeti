/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Orbits
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
import TauCeti.GroupTheory.QuotientGroup.Congr

/-!
# Coset transport and inverse-translate orbits for `PSL(2, ℤ)`

For a subgroup `Γ' ≤ PSL(2, ℤ)`, the injective homomorphism
`psl2zToPSL2R : PSL(2, ℤ) →* PSL(2, ℝ)` identifies the left coset space `PSL(2, ℤ) ⧸ Γ'` with
cosets in `psl2zToPSL2R.range` (`TauCeti.ModularGroup.modularCosetEquiv`). Given any action of
`PSL(2, ℝ)` on a type `α` and base point `p : α`, this produces the inverse-translate orbit map
`TauCeti.ModularGroup.inverseTranslateOrbit`, sending `g Γ'` to the `(Γ'.map psl2zToPSL2R)`-orbit
of `psl2zToPSL2R g⁻¹ • p`.
-/

public noncomputable section

open Matrix Matrix.ProjectiveSpecialLinearGroup MulAction
open scoped MatrixGroups

namespace TauCeti.ModularGroup

private theorem map_ofInjective_psl2zToPSL2R (Γ' : Subgroup PSL(2, ℤ)) :
    Γ'.map (MonoidHom.ofInjective psl2zToPSL2R_injective : PSL(2, ℤ) →* psl2zToPSL2R.range) =
      (Γ'.map psl2zToPSL2R).subgroupOf psl2zToPSL2R.range := by
  ext ⟨x, hx⟩
  simp [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subtype.ext_iff,
    MonoidHom.ofInjective_apply psl2zToPSL2R_injective]

/-- Transport of left cosets `PSL(2, ℤ) ⧸ Γ'` to cosets in `psl2zToPSL2R.range`. -/
def modularCosetEquiv (Γ' : Subgroup PSL(2, ℤ)) :
    PSL(2, ℤ) ⧸ Γ' ≃ psl2zToPSL2R.range ⧸ (Γ'.map psl2zToPSL2R).subgroupOf psl2zToPSL2R.range :=
  TauCeti.QuotientGroup.congrOfMapEq (MonoidHom.ofInjective psl2zToPSL2R_injective)
    (map_ofInjective_psl2zToPSL2R Γ')

/-- Evaluation of `modularCosetEquiv` on a coset representative. -/
theorem modularCosetEquiv_mk (Γ' : Subgroup PSL(2, ℤ)) (g : PSL(2, ℤ)) :
    modularCosetEquiv Γ' (g : PSL(2, ℤ) ⧸ Γ') =
      ((⟨psl2zToPSL2R g, g, rfl⟩ : psl2zToPSL2R.range) :
        psl2zToPSL2R.range ⧸ (Γ'.map psl2zToPSL2R).subgroupOf psl2zToPSL2R.range) :=
  TauCeti.QuotientGroup.congrOfMapEq_mk (MonoidHom.ofInjective psl2zToPSL2R_injective)
    (map_ofInjective_psl2zToPSL2R Γ') g

/-- Equivariance of `modularCosetEquiv` under left translation. -/
theorem modularCosetEquiv_smul (Γ' : Subgroup PSL(2, ℤ)) (s : PSL(2, ℤ))
    (q : PSL(2, ℤ) ⧸ Γ') :
    modularCosetEquiv Γ' (s • q) = (⟨psl2zToPSL2R s, s, rfl⟩ : psl2zToPSL2R.range) •
      modularCosetEquiv Γ' q :=
  TauCeti.QuotientGroup.congrOfMapEq_smul (MonoidHom.ofInjective psl2zToPSL2R_injective)
    (map_ofInjective_psl2zToPSL2R Γ') s q

/-- The `(Γ'.map psl2zToPSL2R)`-orbit of `g⁻¹ • p` associated to a coset `g Γ' : PSL(2, ℤ) ⧸ Γ'`,
for any action of `PSL(2, ℝ)` on `α`. -/
def inverseTranslateOrbit {α : Type*} [MulAction PSL(2, ℝ) α]
    (Γ' : Subgroup PSL(2, ℤ)) (p : α) (q : PSL(2, ℤ) ⧸ Γ') :
    orbitRel.Quotient (Γ'.map psl2zToPSL2R) α :=
  TauCeti.orbitOfCosetTranslate p (modularCosetEquiv Γ' q)

/-- Evaluating `inverseTranslateOrbit` on a coset `g Γ'` gives the orbit of `psl2zToPSL2R g⁻¹ • p`.
-/
@[simp] theorem inverseTranslateOrbit_mk {α : Type*} [MulAction PSL(2, ℝ) α]
    (Γ' : Subgroup PSL(2, ℤ)) (p : α) (g : PSL(2, ℤ)) :
    inverseTranslateOrbit Γ' p (g : PSL(2, ℤ) ⧸ Γ') =
      Quotient.mk (orbitRel (Γ'.map psl2zToPSL2R) α) (psl2zToPSL2R g⁻¹ • p) := by
  rw [inverseTranslateOrbit, modularCosetEquiv_mk, TauCeti.orbitOfCosetTranslate_mk, map_inv]

/-- Two cosets have the same `inverseTranslateOrbit` at `p` iff they lie in the same orbit of
the cyclic subgroup `⟨s⟩` generating the level-one stabilizer of `p`. -/
theorem inverseTranslateOrbit_eq_iff_mem_orbit_zpowers {α : Type*} [MulAction PSL(2, ℝ) α]
    (Γ' : Subgroup PSL(2, ℤ)) {p : α} {s : PSL(2, ℤ)}
    (hstab : ∀ g : PSL(2, ℤ), psl2zToPSL2R g • p = p ↔ g ∈ Subgroup.zpowers s)
    (q₁ q₂ : PSL(2, ℤ) ⧸ Γ') :
    inverseTranslateOrbit Γ' p q₁ = inverseTranslateOrbit Γ' p q₂ ↔
      q₁ ∈ MulAction.orbit (Subgroup.zpowers s) q₂ := by
  rw [inverseTranslateOrbit, inverseTranslateOrbit,
    TauCeti.orbitOfCosetTranslate_eq_iff (Γ'.map_le_range psl2zToPSL2R), mem_orbit_iff,
    mem_orbit_iff]
  constructor
  · rintro ⟨⟨⟨_, g, rfl⟩, hg⟩, hsmul⟩
    refine ⟨⟨g, (hstab g).mp (by simpa [mem_stabilizer_iff, Subgroup.smul_def] using hg)⟩,
      (modularCosetEquiv Γ').injective ?_⟩
    simpa [Subgroup.smul_def, modularCosetEquiv_smul] using hsmul
  · rintro ⟨⟨g, hg⟩, hsmul⟩
    refine ⟨⟨⟨psl2zToPSL2R g, g, rfl⟩,
      by simpa [mem_stabilizer_iff, Subgroup.smul_def] using (hstab g).mpr hg⟩, ?_⟩
    simpa [Subgroup.smul_def, ← modularCosetEquiv_smul] using congrArg (modularCosetEquiv Γ') hsmul

end TauCeti.ModularGroup
