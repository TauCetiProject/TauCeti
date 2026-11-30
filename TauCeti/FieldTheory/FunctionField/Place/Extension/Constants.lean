/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.RingTheory.LocalRing.ResidueField.Degree

/-!
# Restriction of constants and relative degree

Restricting the constant field of a place `P'` of `F' / k'` to a subfield `k ⊆ k'` preserves its
`TauCeti.Place.relativeDegree`, the `Module.finrank` of its residue-field extension over `F_P`
(which equals the full residue degree when the residue extension is finite-dimensional and `0`
otherwise). The companion invariance lemmas `TauCeti.Place.restrict_restrictConstants` and
`TauCeti.Place.ramificationIdx_restrictConstants` are in
`TauCeti/FieldTheory/FunctionField/Place/Extension/Basic.lean`.

## Main results

* `TauCeti.Place.relativeDegree_restrictConstants`:
  `relativeDegree k F (P'.restrictConstants k) = relativeDegree k F P'`.
-/

public section

namespace TauCeti.Place

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k F] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [Algebra F F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

section

variable (k F) (P' : Place k' F')

/-- Restricting the constant field of `P'` to `k` does not change its `relativeDegree` over
`F / k` (the residue-field `Module.finrank`, which equals the full residue degree in the
finite-dimensional case and `0` otherwise). -/
@[simp]
theorem relativeDegree_restrictConstants [Algebra.IsIntegral F F'] :
    relativeDegree k F (P'.restrictConstants k) = relativeDegree k F P' := by
  rw [relativeDegree_def, relativeDegree_def]
  have h₁ : ((P'.restrictConstants k).restrict k F).integers.toSubring =
      (P'.restrict k F).integers.toSubring :=
    congrArg (fun R : Place k F ↦ R.integers.toSubring) (restrict_restrictConstants k F P')
  have h₂ : (P'.restrictConstants k).integers.toSubring = P'.integers.toSubring :=
    congrArg ValuationSubring.toSubring (integers_restrictConstants P')
  refine finrank_residueField_eq_of_equiv_equiv
    (RingEquiv.subringCongr h₁) (RingEquiv.subringCongr h₂) (RingHom.ext fun x ↦ Subtype.ext ?_)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [coe_algebraMap_integers, RingEquiv.coe_subringCongr_apply, RingEquiv.coe_subringCongr_apply,
    coe_algebraMap_integers]

end

end TauCeti.Place
