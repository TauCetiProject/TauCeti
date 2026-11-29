/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Cyclic.Inversion
public import TauCeti.GroupTheory.GroupExtension.Quotient.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Relabel
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Extension

/-!
# Second cohomology class of the dihedral rotation extension

Through `Subgroup.exists_complement_iff_cohomologyClass_eq_zero` and the semidirect decomposition
`DihedralGroup m = C_m ⋊ C₂` (`TauCeti.isComplement'_dihedralRotations_zpowers_sr`), the quotient
extension class of `TauCeti.dihedralRotations m` in
`H²(DihedralGroup m ⧸ dihedralRotations m, dihedralRotations m)` vanishes at every `m : ℕ`
(including the infinite dihedral group at `m = 0`, `V₄` at `m = 2`, and `D₈` at `m = 4`).

Transporting the quotient extension along the coordinate equivalences `dihedralRotationsMulEquiv m`
and `dihedralQuotientEquiv m` via `MulEquiv.relabelCohomologyIso` places its class
`TauCeti.dihedralExtensionClass m` inside `H²(C₂, C_m^{inv})`, where it vanishes for every `m : ℕ`.
When `m = 2 * n` with `n ≠ 0`, `Rep.FiniteCyclicGroup.groupCohomologyTwoInvEquivZModTwo n` maps
`TauCeti.dihedralExtensionClass (2 * n)` to `0 : ZMod 2`.

This is separated from `TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic` so the subgroup and
recognition API of `DihedralGroup` does not pull in group cohomology.

## Main definitions

* `TauCeti.dihedralExtensionClass`: the cohomology class of
  `1 → C_m → DihedralGroup m → C₂ → 1` inside `H²(C₂, C_m^{inv})` for any `m : ℕ`.

## Main results

* `TauCeti.cohomologyClass_dihedralRotations_eq_zero`: the quotient extension class of
  `dihedralRotations m` vanishes in `H²` for every `m : ℕ`.
* `TauCeti.cohomologyClass_factorSet_dihedralExtension`: any normalized section of
  `dihedralExtension m` has factor-set class `dihedralExtensionClass m`.
* `TauCeti.relabelCohomologyIso_dihedral_cohomologyClass`: relabelling sends the quotient
  extension class of `DihedralGroup m` to `dihedralExtensionClass m`.
* `TauCeti.dihedralExtensionClass_eq_zero`: `dihedralExtensionClass m = 0` for every `m : ℕ`.
* `TauCeti.groupCohomologyTwoInvEquivZModTwo_dihedralExtensionClass`: for `n ≠ 0`,
  `dihedralExtensionClass (2 * n)` maps to `0 : ZMod 2`.
-/

public section

open CategoryTheory

open scoped IsMulCommutative

namespace TauCeti

attribute [local instance] Subgroup.quotientConjugationAction invMulDistribMulAction

/-- The quotient extension class of the cyclic rotation subgroup in `DihedralGroup n` vanishes in
`H²` at every `n : ℕ` (including `D₈` at `n = 4` and `V₄` at `n = 2`), reflecting the semidirect
decomposition `DihedralGroup n = C_n ⋊ C₂`. -/
theorem cohomologyClass_dihedralRotations_eq_zero (n : ℕ)
    (σ : (dihedralRotations n).quotientExtension.Section) (hσ : σ 1 = 1) :
    (GroupExtension.factorSet σ hσ
      (dihedralRotations n).quotientExtension_inducesAction).cohomologyClass = 0 :=
  ((dihedralRotations n).exists_complement_iff_cohomologyClass_eq_zero σ hσ).mp
    ⟨_, isComplement'_dihedralRotations_zpowers_sr 0⟩

/-- The cohomology class of `1 → C_m → DihedralGroup m → C₂ → 1` inside
`H²(C₂, C_m^{inv})`. -/
noncomputable def dihedralExtensionClass (m : ℕ) :
    groupCohomology
      (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod m))) 2 :=
  (GroupExtension.factorSet
    ((dihedralExtension m).cyclicPowerSection (Multiplicative.ofAdd 1)
      Multiplicative.mem_zpowers_ofAdd_one (e := DihedralGroup.sr 0) (by simp))
    ((dihedralExtension m).cyclicPowerSection_one _ _ _)
    (dihedralExtension_inducesAction m)).cohomologyClass

/-- Every normalized section of `TauCeti.dihedralExtension m` has factor-set cohomology class equal
to `TauCeti.dihedralExtensionClass m`. -/
theorem cohomologyClass_factorSet_dihedralExtension (m : ℕ)
    (σ : (dihedralExtension m).Section) (hσ : σ 1 = 1) :
    (GroupExtension.factorSet σ hσ
      (dihedralExtension_inducesAction m)).cohomologyClass =
      dihedralExtensionClass m :=
  GroupExtension.cohomologyClass_factorSet_eq σ _ hσ _
    (dihedralExtension_inducesAction m)

/-- Relabelling sends the cohomology class of any normalized section of the dihedral quotient
extension to `dihedralExtensionClass m`. -/
theorem relabelCohomologyIso_dihedral_cohomologyClass (m : ℕ)
    (σ : (dihedralRotations m).quotientExtension.Section) (hσ : σ 1 = 1) :
    ((dihedralRotationsMulEquiv m).symm.relabelCohomologyIso
        (dihedralQuotientEquiv m) (dihedralRotationsMulEquiv_symm_smul m) 2).hom
      (GroupExtension.factorSet σ hσ
        (dihedralRotations m).quotientExtension_inducesAction).cohomologyClass =
      dihedralExtensionClass m := by
  rw [dihedralExtensionClass]
  exact (dihedralRotationsMulEquiv m).symm.relabelCohomologyIso_cohomologyClass_factorSet
    (dihedralQuotientEquiv m) (dihedralRotationsMulEquiv_symm_smul m)
    (dihedralExtension_def m) σ hσ (dihedralRotations m).quotientExtension_inducesAction _ _
    (dihedralExtension_inducesAction m)

/-- The dihedral extension class vanishes in `H²(C₂, C_m^{inv})` for every `m : ℕ`. -/
@[simp]
theorem dihedralExtensionClass_eq_zero (m : ℕ) : dihedralExtensionClass m = 0 := by
  let σ := GroupExtension.normalizeSection
    (dihedralRotations m).quotientExtension.surjInvRightHom
  have hσ : σ 1 = 1 := GroupExtension.normalizeSection_one _
  rw [← relabelCohomologyIso_dihedral_cohomologyClass m σ hσ,
    cohomologyClass_dihedralRotations_eq_zero m σ hσ, map_zero]

/-- For nonzero `n : ℕ`, the even-order dihedral extension class `dihedralExtensionClass (2 * n)`
maps to `0 : ZMod 2` under `Rep.FiniteCyclicGroup.groupCohomologyTwoInvEquivZModTwo n`. -/
theorem groupCohomologyTwoInvEquivZModTwo_dihedralExtensionClass (n : ℕ) [NeZero n] :
    Rep.FiniteCyclicGroup.groupCohomologyTwoInvEquivZModTwo n
      (dihedralExtensionClass (2 * n)) = 0 := by
  rw [dihedralExtensionClass_eq_zero, map_zero]

end TauCeti
