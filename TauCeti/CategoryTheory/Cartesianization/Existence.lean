/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Basic
import TauCeti.CategoryTheory.Limits.Constructions.FiniteOrder

/-!
# Existence of cartesianizations over finite orders

The pointwise right Kan extension along the principal upper sets is computed at an
upper set by a limit over its elements. The latter form a finite order containing
the greatest element, so pullbacks suffice to construct the extension.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Definition 5.21 and Remark 5.22.
-/

open CategoryTheory Limits

universe u v w

namespace CategoryTheory.Cartesianization

open Shape

variable {P : Type u} [PartialOrder P] [OrderTop P] {C : Type v} [Category.{w} C]

/-- The indexing category of the pointwise limit at `U` consists of the points of `U`. -/
private def pointsEquivalence (U : Shape P) :
    {x : P // U ≤ principal P x} ≌ StructuredArrow U (inclusion P) where
  functor := {
    obj x := StructuredArrow.mk (Y := x.val) (homOfLE x.property)
    map f := StructuredArrow.homMk (homOfLE (leOfHom f)) }
  inverse := {
    obj x := ⟨x.right, leOfHom x.hom⟩
    map f := homOfLE (leOfHom f.right) }
  unitIso := NatIso.ofComponents fun _ ↦ Iso.refl _
  counitIso := NatIso.ofComponents fun _ ↦ StructuredArrow.isoMk (Iso.refl _)

variable [Finite P] [HasPullbacks C]

/-- Pointwise right Kan extensions along the principal upper sets exist when the target
category has pullbacks. -/
public theorem hasPointwiseRightKanExtension (F : P ⥤ C) :
    (inclusion P).HasPointwiseRightKanExtension F := by
  intro U
  let : OrderTop {x : P // U ≤ principal P x} := Subtype.orderTop (by simp)
  have := hasLimit_of_finite_orderTop
    ((pointsEquivalence U).functor ⋙ StructuredArrow.proj U (inclusion P) ⋙ F)
  exact hasLimit_of_equivalence_comp (pointsEquivalence U)

/-- Every diagram admits a cartesianization whose restriction to the principal upper
sets is isomorphic to the original diagram. -/
public theorem exists_isCartesianization_iso (F : P ⥤ C) :
    ∃ G : Shape P ⥤ C, IsCartesianization G ∧ Nonempty (inclusion P ⋙ G ≅ F) := by
  have := hasPointwiseRightKanExtension F
  let G := (inclusion P).pointwiseRightKanExtension F
  let e : inclusion P ⋙ G ⟶ F := (inclusion P).pointwiseRightKanExtensionCounit F
  let h := (inclusion P).pointwiseRightKanExtensionIsPointwiseRightKanExtension F
  have : IsIso e := h.isIso_hom
  refine ⟨G, fun U ↦ ⟨?_⟩, ⟨asIso e⟩⟩
  -- Postcomposing the canonical cone with the counit recovers the pointwise limit cone.
  let S := (Functor.RightExtension.mk G (𝟙 (inclusion P ⋙ G))).coneAt U
  let t := Functor.isoWhiskerLeft (StructuredArrow.proj U (inclusion P)) (asIso e)
  refine IsLimit.postcomposeHomEquiv t S ?_
  refine IsLimit.ofIsoLimit (h U) (Cone.ext (Iso.refl _) fun x ↦ ?_)
  change G.map x.hom ≫ e.app x.right = 𝟙 _ ≫ (G.map x.hom ≫ 𝟙 _) ≫ e.app x.right
  rw [Category.id_comp, Category.comp_id]

end CategoryTheory.Cartesianization
