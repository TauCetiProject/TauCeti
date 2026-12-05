/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Order.Northcott

/-!
# Northcott functions on finitely generated subgroups

A function `h` on an abelian group `Γ` is *Northcott on finitely generated subgroups* when its
restriction to every finitely generated subgroup is Northcott (Mathlib's `Northcott`): it has only
finitely many values below any bound there. This is the finiteness property of the Néron–Tate
height on the algebraic points of an abelian variety, where a finitely generated group of points is
defined over a number field. This file shows that the property passes to the restriction along an
injective homomorphism, such as the inclusion of a subgroup.

## Main results

* `TauCeti.northcott_comp_of_injective`: if `h` is Northcott on the finitely generated subgroups
  of `Γ` and `f : Γ' →+ Γ` is injective, then `h ∘ f` is Northcott on those of `Γ'`.
-/

public section

namespace TauCeti

/-- Being Northcott on finitely generated subgroups passes to the restriction along an injective
homomorphism: if a function `h` on `Γ` is Northcott on every finitely generated subgroup of `Γ`,
then so is `h ∘ f` on `Γ'` for any injective `f : Γ' →+ Γ`. -/
theorem northcott_comp_of_injective {Γ Γ' β : Type*} [AddCommGroup Γ] [AddCommGroup Γ'] [LE β]
    {h : Γ → β} (hh : ∀ H : AddSubgroup Γ, H.FG → Northcott fun x : H ↦ h x) {f : Γ' →+ Γ}
    (hf : Function.Injective f) (H : AddSubgroup Γ') (hH : H.FG) :
    Northcott fun x : H ↦ h (f x) := by
  -- `H` embeds into its image, a finitely generated subgroup of `Γ`.
  obtain ⟨S, rfl, hS⟩ := (AddSubgroup.fg_iff H).mp hH
  set K := (AddSubgroup.closure S).map f
  have := hh K ((AddSubgroup.fg_iff K).mpr
    ⟨f '' S, (AddMonoidHom.map_closure f S).symm, hS.image f⟩)
  let g : AddSubgroup.closure S → K := fun x ↦ ⟨f x, AddSubgroup.mem_map_of_mem f x.property⟩
  have hg : Function.Injective g := fun x y h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  exact ⟨fun c ↦ (Northcott.finite_le (h := fun x : K ↦ h x) c).preimage hg.injOn⟩

end TauCeti
