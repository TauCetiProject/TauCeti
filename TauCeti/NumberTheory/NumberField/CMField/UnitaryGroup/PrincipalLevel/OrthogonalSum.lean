/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Components
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.BlockDiagonal

/-!
# Principal levels on orthogonal sums

The block-diagonal embedding pulls a principal level back to the product of the principal
levels of the two summands.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A principal level on an orthogonal sum pulls back to the product of the principal
levels on the two summands. -/
@[simp]
theorem finiteAdelicUnitaryGroup.sumHom_mem_principalUnitaryLevel_iff (N : Ideal (𝓞 E))
    (g : finiteAdelicUnitaryGroup E ι × finiteAdelicUnitaryGroup E κ) :
    finiteAdelicUnitaryGroup.sumHom E ι κ g ∈ principalUnitaryLevel E (ι ⊕ κ) N ↔
      g.1 ∈ principalUnitaryLevel E ι N ∧ g.2 ∈ principalUnitaryLevel E κ N := by
  simp only [principalUnitaryLevel_def, Subgroup.mem_subgroupOf,
    ← FiniteAdeleRing.principalLevel_eq_map_ker, coe_sumHom,
    FiniteAdeleRing.fromBlocksGL_mem_principalLevel_iff]

end TauCeti
