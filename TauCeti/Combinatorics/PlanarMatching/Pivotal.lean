/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
public import TauCeti.Combinatorics.PlanarMatching.CornerDrag
public import TauCeti.Combinatorics.PlanarMatching.Factorization
public import TauCeti.Combinatorics.PlanarMatching.Rigid

/-!
# The pivotal structure of the Temperley–Lieb diagram category

Every object of the Temperley–Lieb diagram category `TauCeti.TLDiagCat` is its own dual, by nested
cups and caps. This file computes the right adjoint mate of a diagram for this self-duality: the
right dual of a diagram `f : n → m` is its **half-turn** `m → n`, the diagram rotated by half a
turn in the plane, which is `f` turned upside down and mirrored left to right
(`TauCeti.TLDiagCat.diagram_rightAdjointMate`). Rotating twice by half a turn is a full turn, so
the double dual of every diagram is the diagram itself
(`TauCeti.TLDiagCat.rightAdjointMate_rightAdjointMate`).

Every isomorphism `X ≅ X` of `TLDiagCat` is the identity
(`TauCeti.TLDiagCat.isIso_iff_eq_id`): an invertible diagram keeps all its points on through
strands and closes no circle (`TauCeti.TLDiagram.eq_id_of_comp_eq_id`). In particular the tensor
comparisons of the double right dual functor, which are isomorphisms between the same objects, are
identities, and compatibility with the unit comparison follows
(`CategoryTheory.NatTrans.IsMonoidal.of_tensor`). Hence the identities `𝟙 X : X ⟶ Xᘁᘁ` form a
monoidal natural isomorphism from the identity functor to the double right dual functor, a pivotal
structure on `TLDiagCat` (`TauCeti.TLDiagCat.instPivotalCategory`).

## Main results

* `TauCeti.TLDiagCat.diagram_coevaluation_comp_whiskerRight` and
  `TauCeti.TLDiagCat.diagram_coevaluation_comp_whiskerLeft`: bending the bottom points of a diagram
  up on the right or on the left drags them around the corner.
* `TauCeti.TLDiagCat.coevaluation_comp_whiskerRight_eq`: the two bent diagrams differ by an
  iterated rotation.
* `TauCeti.TLDiagCat.diagram_rightAdjointMate`: the right dual of a diagram is its half-turn.
* `TauCeti.TLDiagCat.rightAdjointMate_rightAdjointMate`: the double dual of a diagram is itself.
* `TauCeti.TLDiagCat.rightAdjointMate_cup`: the right dual of the cup is the cap.
* `TauCeti.TLDiagCat.isIso_iff_eq_id`: an endomorphism of `TLDiagCat` is an isomorphism exactly
  when it is the identity.
* `TauCeti.TLDiagCat.instPivotalCategory`: the identities form a pivotal structure on
  `TLDiagCat`, with components `TauCeti.TLDiagCat.pivotalIsoApp_hom` and
  `TauCeti.TLDiagCat.pivotalIsoApp_inv`.

## Implementation notes

The mate `fᘁ : m → n` of `f : n → m` is characterized by Frobenius reciprocity: the coevaluation of
`of m` followed by `fᘁ` on the right strands equals the coevaluation of `of n` followed by `f` on
the left strands (`CategoryTheory.coevaluation_comp_rightAdjointMate`). Composing a diagram with
nested cups is dragging boundary points around the corners one at a time. The `n` nested cups
below `f`, on the right, drag the `n` bottom points of `f` up past its bottom-right corner, which
relabels no point; the `m` nested cups below `fᘁ`, on the left, drag its `m` bottom points up past
its bottom-left corner, which rotates the labels back by `m` steps. These are
`TauCeti.TLDiagram.dragRightN_comp` and `TauCeti.TLDiagram.dragLeftN_comp`, applied to the identity
diagram, whose dragged versions are the nested cups (for the left corner because the half-turn
fixes the nested matching, `TauCeti.PlanarMatching.rotate_pow_nested`). So the equation says that
rotating `fᘁ` back by `m` steps gives `f`, and the half-turn of `f` satisfies it.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §2 and §5.1.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

namespace TLDiagCat

/-! ### The right adjoint mate of a diagram -/

/-- The coevaluation of `X` followed by `f` on its left strands is `f` with all its bottom points
dragged up past its bottom-right corner. -/
theorem diagram_coevaluation_comp_whiskerRight {X Y : TLDiagCat} (f : X ⟶ Y) :
    (η_ X X ≫ f ▷ X).diagram =
      TLDiagram.dragRightN X.as (TLDiagram.cast (Nat.zero_add _).symm rfl f.diagram) := by
  have h := TLDiagram.dragRightN_comp X.as
    (TLDiagram.cast (Nat.zero_add _).symm rfl (TLDiagram.id X.as)) f.diagram
  rw [TLDiagram.cast_comp, TLDiagram.id_comp] at h
  rw [diagram_comp, diagram_whiskerRight, diagram_coevaluation, h]
  congr 1
  ext : 1 <;> simp

/-- The coevaluation of `Y` followed by `g` on its right strands is `g` with all its bottom points
dragged up past its bottom-left corner. -/
theorem diagram_coevaluation_comp_whiskerLeft {X Y : TLDiagCat} (g : Y ⟶ X) :
    (η_ Y Y ≫ Y ◁ g).diagram = TLDiagram.cast rfl (Nat.add_comm _ _)
      (TLDiagram.dragLeftN Y.as (TLDiagram.cast (Nat.zero_add _).symm rfl g.diagram)) := by
  have h := TLDiagram.dragLeftN_comp Y.as
    (TLDiagram.cast (Nat.zero_add _).symm rfl (TLDiagram.id Y.as)) g.diagram
  rw [TLDiagram.cast_comp, TLDiagram.id_comp] at h
  rw [diagram_comp, diagram_whiskerLeft, diagram_coevaluation, h]
  -- Dragging all the points of the identity past the bottom-left corner gives the nested cups,
  -- because the half-turn fixes the nested matching.
  have hN : TLDiagram.dragLeftN Y.as (TLDiagram.cast (Nat.zero_add _).symm rfl
      (TLDiagram.id Y.as)) = ⟨PlanarMatching.cast (by omega) (PlanarMatching.nested Y.as), 0⟩ := by
    ext : 1
    · rw [TLDiagram.matching_dragLeftN, TLDiagram.matching_cast, TLDiagram.matching_id,
        ← PlanarMatching.cast_rotate_pow_symm,
        (Equiv.symm_apply_eq _).mpr (PlanarMatching.rotate_pow_nested _).symm,
        PlanarMatching.cast_cast]
    · rw [TLDiagram.circles_dragLeftN, TLDiagram.circles_cast, TLDiagram.circles_id]
  rw [hN, ← TLDiagram.comp_cast]
  simp

/-- Bending the bottom points of `h` up on the right, rather than on the left, rotates the
resulting diagram by `X.as` steps. -/
theorem coevaluation_comp_whiskerRight_eq {X Y : TLDiagCat} (h : X ⟶ Y) :
    η_ X X ≫ h ▷ X =
      (Hom.mk ((TLDiagram.rotate 0 (X.as + Y.as) ^ X.as) (η_ X X ≫ X ◁ h).diagram) :
        𝟙_ TLDiagCat ⟶ X ⊗ Y) ≫ eqToHom (TLDiagCat.ext (Nat.add_comm X.as Y.as)) := by
  apply hom_ext
  rw [diagram_comp _ (eqToHom _), diagram_eqToHom]
  refine Eq.trans ?_ (TLDiagram.comp_cast_id _ _).symm
  rw [diagram_coevaluation_comp_whiskerRight, diagram_coevaluation_comp_whiskerLeft]
  ext : 1
  · simp [← PlanarMatching.cast_rotate_pow]
  · simp

/-- **The right dual of a diagram is its half-turn**: for the self-duality of every object by
nested cups and caps, the right adjoint mate `fᘁ : Y ⟶ X` of `f : X ⟶ Y` is `f` rotated by half a
turn in the plane, that is, mirrored left to right and turned upside down. It has the same
circles as `f`, and its matching is that of `f` rotated by `X.as` steps backwards. -/
@[simp]
theorem diagram_rightAdjointMate {X Y : TLDiagCat} (f : X ⟶ Y) :
    (fᘁ).diagram = TLDiagram.verticalReflect X.as Y.as (TLDiagram.reflect X.as Y.as f.diagram) := by
  suffices h : fᘁ = Hom.mk (TLDiagram.verticalReflect X.as Y.as
      (TLDiagram.reflect X.as Y.as f.diagram)) by rw [h]
  -- The half-turn satisfies the Frobenius reciprocity equation that characterizes the mate.
  have key : η_ Y Y ≫ Y ◁ (Hom.mk (TLDiagram.verticalReflect X.as Y.as
      (TLDiagram.reflect X.as Y.as f.diagram)) : Y ⟶ X) = η_ X X ≫ f ▷ X := by
    ext1
    rw [diagram_coevaluation_comp_whiskerLeft, diagram_coevaluation_comp_whiskerRight]
    ext : 1
    · simp only [TLDiagram.matching_cast, TLDiagram.matching_dragLeftN,
        TLDiagram.matching_dragRightN, TLDiagram.matching_verticalReflect,
        TLDiagram.matching_reflect, PlanarMatching.reflect_rotate_pow,
        PlanarMatching.reflect_reflect]
      rw [← PlanarMatching.cast_rotate_pow_symm, ← PlanarMatching.cast_rotate_pow_symm,
        Equiv.Perm.inv_def, PlanarMatching.rotate_pow_symm_rotate_pow_symm]
      -- Rotating back by `Y.as` and `X.as` steps is a full turn of the `X.as + Y.as` points.
      simp only [Nat.add_comm Y.as X.as, PlanarMatching.rotate_pow_self, Equiv.Perm.one_def,
        Equiv.refl_symm, Equiv.refl_apply, PlanarMatching.cast_cast]
    · simp
  have h0 : η_ Y Y ≫ Y ◁ fᘁ = η_ X X ≫ f ▷ X := coevaluation_comp_rightAdjointMate f
  have h := congrArg (tensorLeftHomEquiv _ Y Y _).symm (h0.trans key.symm)
  simp only [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] at h
  exact (cancel_epi _).mp h

/-- **The double dual of a diagram is the diagram itself**: two half-turns make a full turn. -/
@[simp]
theorem rightAdjointMate_rightAdjointMate {X Y : TLDiagCat} (f : X ⟶ Y) : fᘁᘁ = f := by
  ext1
  rw [diagram_rightAdjointMate, diagram_rightAdjointMate]
  -- The dual objects `Yᘁ` and `Xᘁ` are `Y` and `X`, by definition.
  change TLDiagram.verticalReflect Y.as X.as (TLDiagram.reflect Y.as X.as _) = _
  rw [TLDiagram.reflect_verticalReflect, TLDiagram.reflect_reflect,
    TLDiagram.verticalReflect_verticalReflect]

/-- **The right dual of the cup is the cap**: turning the cup by half a turn gives a diagram
`2 → 0` without circles, and the cap is the only one. -/
@[simp]
theorem rightAdjointMate_cup : cupᘁ = cap :=
  hom_ext <| TLDiagram.ext ((PlanarMatching.subsingleton_of_le_two le_rfl).elim _ _)
    (by simp)

/-! ### Isomorphisms are identities -/

/-- **The only automorphism of an object of `TLDiagCat` is the identity.** -/
theorem isIso_iff_eq_id {X : TLDiagCat} (f : X ⟶ X) : IsIso f ↔ f = 𝟙 X := by
  refine ⟨fun _ => hom_ext (TLDiagram.eq_id_of_comp_eq_id (g := (inv f).diagram) ?_), ?_⟩
  · rw [← diagram_comp, IsIso.hom_inv_id, diagram_id]
  · rintro rfl
    infer_instance

/-- Every isomorphism between equal objects of `TLDiagCat` is the transport along the equality. -/
theorem eq_eqToHom_of_isIso {X Y : TLDiagCat} (h : X = Y) (f : X ⟶ Y) [IsIso f] :
    f = eqToHom h := by
  subst h
  exact (isIso_iff_eq_id f).mp inferInstance

/-! ### The pivotal structure -/

open Functor.LaxMonoidal in
/-- **The Temperley–Lieb diagram category is pivotal**: the identities `X ⟶ Xᘁᘁ` form a monoidal
natural isomorphism from the identity functor to the double right dual functor. -/
noncomputable instance instPivotalCategory : PivotalCategory TLDiagCat where
  pivotalIso := NatIso.ofComponents (fun X => Iso.refl X) fun f => by
    simp only [Functor.id_map, doubleRightDualFunctor_map, Iso.refl_hom,
      rightAdjointMate_rightAdjointMate]
    exact (Category.comp_id f).trans (Category.id_comp f).symm
  -- The unit condition follows from the tensor condition.
  pivotalIso_isMonoidal := NatTrans.IsMonoidal.of_tensor _ fun X Y => by
    have hμ : μ (doubleRightDualFunctor TLDiagCat) X Y = 𝟙 (X ⊗ Y) :=
      (isIso_iff_eq_id _).mp (inferInstanceAs (IsIso (μ (doubleRightDualFunctor TLDiagCat) X Y)))
    -- Every component is an identity. Stated with `X ⊗ Y` in place of the double dual objects,
    -- which are `X ⊗ Y` by definition, the condition is `𝟙 ≫ 𝟙 = (𝟙 ⊗ₘ 𝟙) ≫ μ`.
    change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = (𝟙 X ⊗ₘ 𝟙 Y) ≫ μ (doubleRightDualFunctor TLDiagCat) X Y
    rw [hμ, id_tensorHom_id]
    -- The two sides now differ only in how the endpoints of `≫` are written.
    rfl

/-- The components of the pivotal structure of `TLDiagCat` are identities. -/
@[simp]
theorem pivotalIsoApp_hom (X : TLDiagCat) : (pivotalIsoApp X).hom = 𝟙 X := by
  rw [← pivotalIso_hom_app]
  rfl

/-- The inverse components of the pivotal structure of `TLDiagCat` are identities. -/
@[simp]
theorem pivotalIsoApp_inv (X : TLDiagCat) : (pivotalIsoApp X).inv = 𝟙 X := by
  rw [← pivotalIso_inv_app]
  rfl

end TLDiagCat

end TauCeti
