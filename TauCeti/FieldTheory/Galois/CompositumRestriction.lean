/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Restriction

/-!
# Restriction on the fixing subgroup of a compositum

In the compositum of `K` and `M`, an automorphism fixing `M` is determined by its
restriction to `K`. This is the fixing-subgroup form of the faithful relative
restriction described by Mathlib's `IntermediateField.restrictRestrictAlgEquivMapHom`.
It uses restriction along an inclusion, without choosing an algebra structure on the
compositum over either factor.
-/

public section

namespace IntermediateField

/-- Restriction to the normal factor `K` of a compositum is faithful on the subgroup fixing
`M`. Neither normality of `M` nor disjointness of the fields is required. -/
theorem injective_restrictNormalHom_fixingSubgroup_sup {F E : Type*}
    [Field F] [Field E] [Algebra F E] (K M : IntermediateField F E) [Normal F K] :
    Function.Injective ((inclusion (le_sup_left : K ≤ K ⊔ M)).restrictNormalHom.comp
      (restrict (le_sup_right : M ≤ K ⊔ M)).fixingSubgroup.subtype) := by
  let S := K ⊔ M
  let M' := restrict (le_sup_right : M ≤ S)
  let K' := restrict (le_sup_left : K ≤ S)
  let i : K →ₐ[F] S := inclusion le_sup_left
  have htop : K' ⊔ M' = ⊤ := by
    apply lift_injective S
    simp [K', M', S, lift_sup, lift_restrict, lift_top]
  refine (injective_iff_map_eq_one (i.restrictNormalHom.comp M'.fixingSubgroup.subtype)).2
    fun σ hσ ↦ Subtype.ext ?_
  have hK : σ.val ∈ i.restrictNormalHom.ker := MonoidHom.mem_ker.mpr hσ
  have hfix : σ.val ∈ (⊤ : IntermediateField F S).fixingSubgroup := by
    rw [← htop, fixingSubgroup_sup]
    exact ⟨i.ker_restrictNormalHom ▸ hK, σ.property⟩
  simpa only [fixingSubgroup_top, Subgroup.mem_bot, Subgroup.coe_one] using hfix

end IntermediateField
