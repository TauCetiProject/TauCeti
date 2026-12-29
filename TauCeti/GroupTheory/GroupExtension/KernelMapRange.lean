/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.KernelMap
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Images of maps of group extensions

For a map over the identity of the quotient, the induced map of kernels
detects injectivity and computes the intersection of the image with the
target kernel. The target is the product of its kernel and the image.
-/

public section

open scoped Pointwise

namespace GroupExtension

variable {G M N E E' : Type*} [Group G] [Group M] [Group N] [Group E] [Group E']
    (S : GroupExtension M E G) (T : GroupExtension N E' G) (φ : E →* E')
    (hright : T.rightHom.comp φ = S.rightHom)

/-- The map of kernels accounts for the entire kernel of the middle map. -/
theorem map_inl_ker_kernelMap :
    (S.kernelMap T φ hright).ker.map S.inl = φ.ker := by
  rw [← MonoidHom.ker_comp_of_injective _ _ T.inl_injective,
    show T.inl.comp (S.kernelMap T φ hright) = φ.comp S.inl from
      MonoidHom.ext (S.inl_kernelMap T φ hright),
    ← MonoidHom.comap_ker, Subgroup.map_comap_eq, S.range_inl_eq_ker_rightHom,
    ← hright, ← MonoidHom.comap_ker]
  exact inf_eq_right.mpr (MonoidHom.ker_le_comap _ _)

/-- Injectivity can be checked on the induced map of kernels. -/
theorem kernelMap_injective_iff :
    Function.Injective (S.kernelMap T φ hright) ↔ Function.Injective φ := by
  rw [← MonoidHom.ker_eq_bot_iff, ← MonoidHom.ker_eq_bot_iff,
    ← S.map_inl_ker_kernelMap T φ hright,
    Subgroup.map_eq_bot_iff_of_injective _ S.inl_injective]

/-- The image meets the target kernel in the image of the induced kernel map. -/
theorem range_inf_range_inl :
    φ.range ⊓ T.inl.range = (S.kernelMap T φ hright).range.map T.inl := by
  rw [← MonoidHom.range_comp,
    show T.inl.comp (S.kernelMap T φ hright) = φ.comp S.inl from
      MonoidHom.ext (S.inl_kernelMap T φ hright),
    MonoidHom.range_comp, S.range_inl_eq_ker_rightHom,
    ← hright, ← MonoidHom.comap_ker, Subgroup.map_comap_eq, T.range_inl_eq_ker_rightHom]

include hright in
/-- Every target element factors as a kernel element times an image element. -/
theorem inl_range_mul_range :
    (T.inl.range : Set E') * (φ.range : Set E') = Set.univ := by
  rw [← Subgroup.coe_mul_of_right_le_normalizer_left T.inl.range φ.range
      (by rw [Subgroup.normalizer_eq_top]; exact le_top),
    T.range_inl_eq_ker_rightHom, sup_comm, ← Subgroup.comap_map_eq,
    ← MonoidHom.range_comp, hright, MonoidHom.range_eq_top_of_surjective _ S.rightHom_surjective,
    Subgroup.comap_top, Subgroup.coe_top]

end GroupExtension
