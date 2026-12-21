/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Stackification.Prestackification

/-!
# Hom-sheafification preserves groupoid fibres

Every arrow of the Hom-sheafification locally comes from the original pseudofunctor.
When the original fibres are groupoids, these local representatives are invertible.
Invertibility is local in a prestack, so the new fibres are groupoids too. Together with
`TauCeti.Stack.isGroupoid_stackification_obj` for the descent step, this gives the groupoid
property for the associated stack (Stacks Project, Lemma 02ZP).
-/

public section

open CategoryTheory Opposite Bicategory Pseudofunctor

universe v' u' v u

namespace TauCeti.Stack.Prestackification

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasSheafify (J.over U) (Type v')]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type v')]
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})

/-- Sheafifying the Hom presheaves of a groupoid-valued pseudofunctor preserves
invertibility of all morphisms. -/
instance isGroupoid_prestackification_obj [∀ T : C, IsGroupoid (F.obj (.mk (op T)))]
    (a : LocallyDiscrete Cᵒᵖ) : IsGroupoid ((prestackification J F).obj a) where
  all_isIso {M N} z := by
    -- Hom-sheafification leaves objects unchanged, so both endpoints are in the image.
    obtain ⟨R, hR, h⟩ := StrongTrans.IsLocallyFull.exists_covering_lift
      (η := toPrestackification J F) (J := J) (U := a.as.unop)
      (M := Fiber.obj (J := J) (F := F) M) (N := Fiber.obj (J := J) (F := F) N) z
    refine IsPrestack.isIso_of_isIso_map (F := prestackification J F) hR z fun V f hf ↦ ?_
    obtain ⟨y, hy⟩ := h f hf
    exact (congrArg IsIso hy).mp (by infer_instance)

end TauCeti.Stack.Prestackification
