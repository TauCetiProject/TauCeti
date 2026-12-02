/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Basic

/-!
# Two-sided morphism ideals as submodules of the regular bimodule

A two-sided ideal of a linear category is an additive subfunctor of its two-variable Hom
functor. The order isomorphism below identifies these ideals with submodules of the regular
bimodule over the base semiring. Taking the base to be `ℤ` gives the comparison for any
preadditive category.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §4, p. 21.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.MorphismIdeal

variable (R : Type*) [CommSemiring R] (C : Type*) [Category* C] [Preadditive C] [Linear R C]

/-- Two-sided ideals are the submodules of the regular bimodule, ordered by inclusion. -/
def orderIsoSubmoduleRegularBimod :
    MorphismIdeal C ≃o ModCat.Submodule (ModCat.linearRegularBimod R C) where
  toFun I :=
    { carrier P := I.hom P.unop.fst P.unop.snd.unop
      map_mem := by
        rintro ⟨⟨X', Y'⟩⟩ ⟨⟨X, Y⟩⟩ t h hh
        -- Induct on the tensor morphism before taking its opposite.
        let P : LinearTensor R C Cᵒᵖ := ⟨X, Y⟩
        let Q : LinearTensor R C Cᵒᵖ := ⟨X', Y'⟩
        suffices ∀ k : P ⟶ Q, (ModCat.linearRegularBimod R C).obj.map k.op h ∈ I.hom X Y.unop from
          this t.unop
        intro k
        induction k using LinearTensor.hom_induction_on with
        | tmul f g =>
          exact (ModCat.linearRegularBimod_obj_map_tmul_apply R C f g.unop h).symm ▸
            I.comp_mem_left f (I.comp_mem_right g.unop hh)
        | add k l hk hl =>
          have hmap : (ModCat.linearRegularBimod R C).obj.map (k + l).op h =
              (ModCat.linearRegularBimod R C).obj.map k.op h +
                (ModCat.linearRegularBimod R C).obj.map l.op h := by
            rw [op_add, Functor.map_add, AddCommGrpCat.hom_add_apply]
          exact hmap.symm ▸ (I.hom X Y.unop).add_mem hk hl }
  invFun S :=
    { hom X Y := S.carrier (Opposite.op ⟨X, Opposite.op Y⟩)
      comp_mem_left := by
        intro X Y Z f g hg
        have h := ModCat.linearRegularBimod_obj_map_tmul_apply R C f (𝟙 Z) g
        rw [Category.comp_id] at h
        exact h ▸ S.map_mem (LinearTensor.tmul f (𝟙 (Opposite.op Z))).op hg
      comp_mem_right := by
        intro X Y Z f g hf
        have h := ModCat.linearRegularBimod_obj_map_tmul_apply R C (𝟙 X) g f
        rw [Category.id_comp] at h
        exact h ▸ S.map_mem (LinearTensor.tmul (𝟙 X) g.op).op hf }
  left_inv I := MorphismIdeal.hom_injective rfl
  right_inv S := ModCat.Submodule.carrier_injective rfl
  map_rel_iff' := by
    intro I J
    rw [MorphismIdeal.le_def, ModCat.Submodule.le_def]
    exact ⟨fun h X Y f hf ↦ h (Opposite.op ⟨X, Opposite.op Y⟩) hf,
      fun h P _ hf ↦ h _ hf⟩

/-- At the tensor object with coordinates `(X, op Y)`, the carrier is the ideal subgroup
of `X ⟶ Y`. -/
@[simp]
theorem orderIsoSubmoduleRegularBimod_apply_carrier (I : MorphismIdeal C)
    (P : (LinearTensor R C Cᵒᵖ)ᵒᵖ) :
    (orderIsoSubmoduleRegularBimod R C I).carrier P = I.hom P.unop.fst P.unop.snd.unop := (rfl)

/-- The inverse comparison takes the subgroup of `X ⟶ Y` from the carrier at the tensor
object with coordinates `(X, op Y)`. -/
@[simp]
theorem orderIsoSubmoduleRegularBimod_symm_apply_hom
    (S : ModCat.Submodule (ModCat.linearRegularBimod R C)) (X Y : C) :
    ((orderIsoSubmoduleRegularBimod R C).symm S).hom X Y =
      S.carrier (Opposite.op ⟨X, Opposite.op Y⟩) := (rfl)

end TauCeti.MorphismIdeal
