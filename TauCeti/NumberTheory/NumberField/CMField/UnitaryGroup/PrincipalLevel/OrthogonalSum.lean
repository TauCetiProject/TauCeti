/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.BlockDiagonal

/-!
# Principal levels on orthogonal sums

The block-diagonal embedding pulls a principal level back to the product of the principal
levels of the two summands.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : ι → ℤˣ} {t : κ → ℤˣ}

/-- A principal level on an orthogonal sum pulls back to the product of the principal
levels on the two summands. -/
@[simp] theorem finitePart_sumHom_mem_principalUnitaryLevel_iff (N : Ideal (𝓞 E))
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E t) :
    finitePart E _ (sumHom E s t (g, h)) ∈ principalUnitaryLevel E (ι ⊕ κ) N ↔
      finitePart E s g ∈ principalUnitaryLevel E ι N ∧
        finitePart E t h ∈ principalUnitaryLevel E κ N := by
  simp only [principalUnitaryLevel_def, Subgroup.mem_subgroupOf,
    ← FiniteAdeleRing.principalLevel_eq_map_ker, coe_finitePart, coe_sumHom,
    FiniteAdeleRing.fromBlocksGL_mem_principalLevel_iff]

end TauCeti.adelicUnitaryGroup
