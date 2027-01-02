/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.KernelMap.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Images of maps of group extensions

For a map over the identity of the quotient, the induced map of kernels
detects injectivity and computes the intersection of the image with the
target kernel. The target is the product of its kernel and the image.
Hence a homomorphism out of the target is determined by its restrictions to
the kernel and to the image.
-/

public section

open scoped Pointwise

namespace GroupExtension

variable {G M N E E' : Type*} [Group G] [Group M] [Group N] [Group E] [Group E']
    (S : GroupExtension M E G) (T : GroupExtension N E' G) (φ : E →* E')
    (hright : T.rightHom.comp φ = S.rightHom)

/-- The map of kernels accounts for the entire kernel of the middle map. -/
@[simp]
theorem map_inl_ker_kernelMap :
    (S.kernelMap T φ hright).ker.map S.inl = φ.ker := by
  rw [← MonoidHom.ker_comp_of_injective _ _ T.inl_injective, S.inl_comp_kernelMap T φ hright,
    ← MonoidHom.comap_ker, Subgroup.map_comap_eq, S.range_inl_eq_ker_rightHom,
    ← hright, ← MonoidHom.comap_ker]
  exact inf_eq_right.mpr (MonoidHom.ker_le_comap _ _)

/-- Injectivity can be checked on the induced map of kernels. -/
@[simp]
theorem kernelMap_injective_iff :
    Function.Injective (S.kernelMap T φ hright) ↔ Function.Injective φ := by
  rw [← MonoidHom.ker_eq_bot_iff, ← MonoidHom.ker_eq_bot_iff,
    ← S.map_inl_ker_kernelMap T φ hright,
    Subgroup.map_eq_bot_iff_of_injective _ S.inl_injective]

/-- The image meets the target kernel in the image of the induced kernel map. -/
theorem range_inf_range_inl :
    φ.range ⊓ T.inl.range = (S.kernelMap T φ hright).range.map T.inl := by
  rw [← MonoidHom.range_comp, S.inl_comp_kernelMap T φ hright,
    MonoidHom.range_comp, S.range_inl_eq_ker_rightHom,
    ← hright, ← MonoidHom.comap_ker, Subgroup.map_comap_eq, T.range_inl_eq_ker_rightHom]

/-- A map surjective on the quotient and the kernel inclusion together cover the target. -/
theorem range_inl_mul_range_eq_univ (h : Function.Surjective (T.rightHom.comp φ)) :
    (T.inl.range : Set E') * (φ.range : Set E') = Set.univ := by
  rw [← Subgroup.normal_mul T.inl.range φ.range, T.range_inl_eq_ker_rightHom,
    sup_comm, ← Subgroup.comap_map_eq, ← MonoidHom.range_comp,
    MonoidHom.range_eq_top_of_surjective _ h, Subgroup.comap_top, Subgroup.coe_top]

/-- If a function into an extension is surjective on the quotient, then every element of the
extension is a product of a kernel element and a value of the function. -/
theorem exists_inl_mul_eq {X : Type*} (f : X → E') (h : Function.Surjective (T.rightHom ∘ f))
    (e : E') : ∃ (n : N) (x : X), T.inl n * f x = e := by
  obtain ⟨x, hx⟩ := h (T.rightHom e)
  obtain ⟨n, hn⟩ := T.exists_eq_inl_mul_of_rightHom_eq (e := e) (e' := f x) hx.symm
  exact ⟨n, x, hn.symm⟩

/-- Two homomorphisms out of an extension are equal if they agree on the kernel and after
composition with a homomorphism whose image maps onto the quotient. -/
theorem hom_ext_of_surjective_comp {H : Type*} [Monoid H]
    (h : Function.Surjective (T.rightHom.comp φ)) {F F' : E' →* H}
    (hinl : F.comp T.inl = F'.comp T.inl) (hcomp : F.comp φ = F'.comp φ) : F = F' := by
  ext t
  obtain ⟨_, ⟨n, rfl⟩, _, ⟨x, rfl⟩, rfl⟩ :=
    (T.range_inl_mul_range_eq_univ φ h).symm ▸ Set.mem_univ t
  simpa using congr($(DFunLike.congr_fun hinl n) * $(DFunLike.congr_fun hcomp x))

end GroupExtension
