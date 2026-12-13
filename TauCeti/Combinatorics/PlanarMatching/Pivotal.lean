/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
strands and closes no circle. In particular the unit and tensor comparisons of the double right
dual functor, which are isomorphisms between the same objects, are identities. Hence the
identities `𝟙 X : X ⟶ Xᘁᘁ` form a monoidal natural isomorphism from the identity functor to the
double right dual functor, a pivotal structure on `TLDiagCat`
(`TauCeti.TLDiagCat.instPivotalCategory`).

## Main results

* `TauCeti.TLDiagCat.diagram_rightAdjointMate`: the right dual of a diagram is its half-turn.
* `TauCeti.TLDiagCat.rightAdjointMate_rightAdjointMate`: the double dual of a diagram is itself.
* `TauCeti.TLDiagCat.rightAdjointMate_cup`: the right dual of the cup is the cap.
* `TauCeti.TLDiagram.eq_id_of_comp_eq_id`: a diagram `n → n` with a right inverse is the
  identity.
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
its bottom-left corner, which rotates the labels back by `m` steps. These are iterations of
`TauCeti.TLDiagram.dragRight_comp` and `TauCeti.TLDiagram.dragLeft_comp`, applied to the identity
diagram, whose dragged versions are the nested cups (for the left corner because the half-turn
fixes the nested matching, `TauCeti.PlanarMatching.rotate_pow_nested`). So the equation says that
rotating `fᘁ` back by `m` steps gives `f`, and the half-turn of `f` satisfies it.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §2 and §5.1.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

namespace TLDiagram

/-! ### Dragging several corner points -/

/-- Dragging the last `k` bottom points of a diagram `a + k → m` up past its bottom-right corner,
one after the other: no label changes. -/
private def dragRightN {a m : ℕ} (k : ℕ) (x : TLDiagram (a + k) m) : TLDiagram a (m + k) :=
  ⟨PlanarMatching.cast (by omega) x.matching, x.circles⟩

private theorem dragRightN_zero {a m : ℕ} (x : TLDiagram (a + 0) m) : dragRightN 0 x = x := by
  ext : 1
  · exact PlanarMatching.ext fun i => by simp [dragRightN]
  · rfl

private theorem dragRightN_succ {a k m : ℕ} (x : TLDiagram (a + (k + 1)) m) :
    dragRightN (k + 1) x =
      dragRight a (m + k) (dragRightN k (cast (by omega : a + (k + 1) = a + 1 + k) rfl x)) := by
  ext : 1 <;> simp [dragRightN]

private theorem tensor_id_tensor_id_one {k m p : ℕ} (g : TLDiagram m p) :
    (g.tensor (id k)).tensor (id 1) = g.tensor (id (k + 1)) := by
  rw [tensor_assoc, id_tensor_id]
  ext : 1
  · exact PlanarMatching.ext fun i => by simp
  · simp

/-- Dragging the last `k` bottom points of `f ≫ g` up past the bottom-right corner drags those
of `f`, and lets them pass `g` along `k` straight strands on its right. -/
private theorem dragRightN_comp (k : ℕ) {a m p : ℕ} (f : TLDiagram (a + k) m)
    (g : TLDiagram m p) : dragRightN k (f.comp g) = (dragRightN k f).comp (g.tensor (id k)) := by
  induction k generalizing a with
  | zero => rw [dragRightN_zero, dragRightN_zero, tensor_id_zero]
  | succ k ih =>
    rw [dragRightN_succ, dragRightN_succ, ← cast_comp, ih, dragRight_comp,
      tensor_id_tensor_id_one]

/-- Dragging the first `k` bottom points of a diagram `a + k → m` up past its bottom-left corner,
one after the other. -/
private def dragLeftN : (k : ℕ) → {a m : ℕ} → TLDiagram (a + k) m → TLDiagram a (m + k)
  | 0, _, _, x => x
  | k + 1, a, m, x => cast rfl (by omega) (dragLeftN k (dragLeft (a + k) m x))

private theorem cast_comp_eq_comp_cast {n m m' p : ℕ} (D : TLDiagram n m) (E : TLDiagram m' p)
    (h : m = m') : (cast rfl h D).comp E = D.comp (cast h.symm rfl E) := by
  subst h
  simp

/-- Dragging the first `k` bottom points of `f ≫ g` up past the bottom-left corner drags those
of `f`, and lets them pass `g` along `k` straight strands on its left. -/
private theorem dragLeftN_comp (k : ℕ) {a m p : ℕ} (f : TLDiagram (a + k) m)
    (g : TLDiagram m p) : dragLeftN k (f.comp g) =
      (dragLeftN k f).comp (cast (Nat.add_comm k m) (Nat.add_comm k p) ((id k).tensor g)) := by
  induction k generalizing m p with
  | zero =>
    simp only [dragLeftN, id_zero_tensor, cast_cast, cast_refl, Equiv.refl_apply]
  | succ k ih =>
    simp only [dragLeftN]
    rw [dragLeft_comp, ih, ← comp_cast, cast_comp_eq_comp_cast, tensor_cast,
      show (id k).tensor ((id 1).tensor g) =
        cast (Nat.add_assoc k 1 m) (Nat.add_assoc k 1 p) ((id (k + 1)).tensor g) by
        rw [← id_tensor_id, tensor_assoc, cast_cast, cast_refl, Equiv.refl_apply]]
    simp only [cast_cast]

private theorem circles_dragLeftN (k : ℕ) {a m : ℕ} (x : TLDiagram (a + k) m) :
    (dragLeftN k x).circles = x.circles := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [dragLeftN, ih]

/-- Dragging `k` points past the bottom-left corner rotates the labels back by `k` steps. -/
private theorem matching_dragLeftN (k : ℕ) {a m : ℕ} (x : TLDiagram (a + k) m) :
    (dragLeftN k x).matching = PlanarMatching.cast (by omega)
      ((PlanarMatching.rotate (a + k + m) ^ k).symm x.matching) := by
  induction k generalizing m with
  | zero => exact (PlanarMatching.ext fun i => by simp [dragLeftN, Equiv.Perm.one_def]).symm
  | succ k ih =>
    simp only [dragLeftN, matching_cast, ih, matching_dragLeft, PlanarMatching.cast_rotate_symm]
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def, ← mul_inv_rev]
    -- The two rotations act on the same number `a + k + m + 1` of points, written differently.
    rw [show PlanarMatching.rotate (a + k + m + 1) = PlanarMatching.rotate (a + k + (m + 1)) from
      rfl, ← pow_succ', Equiv.Perm.inv_def, ← PlanarMatching.cast_rotate_pow_symm,
      PlanarMatching.cast_cast, PlanarMatching.cast_cast]
    rfl

end TLDiagram

namespace TLDiagCat

/-! ### The right adjoint mate of a diagram -/

/-- The coevaluation of `X` followed by `f` on its left strands is `f` with all its bottom points
dragged up past its bottom-right corner. -/
private theorem diagram_coevaluation_comp_whiskerRight {X Y : TLDiagCat} (f : X ⟶ Y) :
    (η_ X X ≫ f ▷ X).diagram =
      TLDiagram.dragRightN X.as (TLDiagram.cast (Nat.zero_add _).symm rfl f.diagram) := by
  have h := TLDiagram.dragRightN_comp X.as
    (TLDiagram.cast (Nat.zero_add _).symm rfl (TLDiagram.id X.as)) f.diagram
  rw [TLDiagram.cast_comp, TLDiagram.id_comp] at h
  rw [diagram_comp, diagram_whiskerRight, diagram_coevaluation, h]
  congr 1
  ext : 1 <;> simp [TLDiagram.dragRightN]

/-- The coevaluation of `Y` followed by `g` on its right strands is `g` with all its bottom points
dragged up past its bottom-left corner. -/
private theorem diagram_coevaluation_comp_whiskerLeft {X Y : TLDiagCat} (g : Y ⟶ X) :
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

/-- **The right dual of a diagram is its half-turn**: for the self-duality of every object by
nested cups and caps, the right adjoint mate `fᘁ : Y ⟶ X` of `f : X ⟶ Y` is `f` rotated by half a
turn in the plane, that is, mirrored left to right and turned upside down. It has the same
circles as `f`, and its matching is that of `f` rotated by `X.as` steps backwards. -/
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
    · simp only [TLDiagram.matching_cast, TLDiagram.matching_dragLeftN, TLDiagram.dragRightN,
        TLDiagram.matching_verticalReflect, TLDiagram.matching_reflect,
        PlanarMatching.reflect_rotate_pow, PlanarMatching.reflect_reflect]
      rw [← PlanarMatching.cast_rotate_pow_symm, ← PlanarMatching.cast_rotate_pow_symm,
        ← Equiv.Perm.inv_def, ← Equiv.Perm.mul_apply, ← mul_inv_rev, ← pow_add,
        PlanarMatching.rotate_pow_self, inv_one, Equiv.Perm.one_apply]
      simp only [PlanarMatching.cast_cast]
    · simp [TLDiagram.circles_dragLeftN, TLDiagram.dragRightN]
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
    (by simp [diagram_rightAdjointMate])

end TLDiagCat

/-! ### Isomorphisms are identities -/

namespace TLDiagram

variable {n : ℕ}

/-- **A diagram with a right inverse is the identity**: if `f ≫ g` is the identity diagram on `n`
points, then `f` is the identity diagram. -/
theorem eq_id_of_comp_eq_id {f g : TLDiagram n n} (h : f.comp g = id n) : f = id n := by
  have hf : f.through = n := by
    refine le_antisymm (through_le_bottom f) ?_
    have := through_comp f g
    rw [h, through_id] at this
    exact this.le.trans (through_le_bottom _)
  have hc := congrArg circles h
  rw [circles_comp, circles_id] at hc
  refine ext_halves ?_ ?_ (by rw [circles_id]; omega)
  · rw [bottomHalf_id_val, HalfDiagram.val_eq_one_iff.mpr hf]
  · rw [topHalf_id_val, HalfDiagram.val_eq_one_iff.mpr hf]

end TLDiagram

namespace TLDiagCat

/-- **The only automorphism of an object of `TLDiagCat` is the identity.** -/
theorem isIso_iff_eq_id {X : TLDiagCat} (f : X ⟶ X) : IsIso f ↔ f = 𝟙 X := by
  refine ⟨fun _ => hom_ext (TLDiagram.eq_id_of_comp_eq_id (g := (inv f).diagram) ?_), ?_⟩
  · rw [← diagram_comp, IsIso.hom_inv_id, diagram_id]
  · rintro rfl
    infer_instance

/-! ### The pivotal structure -/

open Functor.LaxMonoidal in
/-- **The Temperley–Lieb diagram category is pivotal**: the identities `X ⟶ Xᘁᘁ` form a monoidal
natural isomorphism from the identity functor to the double right dual functor. -/
noncomputable instance instPivotalCategory : PivotalCategory TLDiagCat where
  pivotalIso := NatIso.ofComponents (fun X => Iso.refl X) fun f => by
    simp only [Functor.id_map, doubleRightDualFunctor_map, Iso.refl_hom,
      rightAdjointMate_rightAdjointMate]
    exact (Category.comp_id f).trans (Category.id_comp f).symm
  pivotalIso_isMonoidal :=
    { unit := by
        have hε : ε (doubleRightDualFunctor TLDiagCat) = 𝟙 (𝟙_ TLDiagCat) :=
          (isIso_iff_eq_id _).mp (inferInstanceAs (IsIso (ε (doubleRightDualFunctor TLDiagCat))))
        exact (Category.id_comp _).trans hε.symm
      tensor X Y := by
        have hμ : μ (doubleRightDualFunctor TLDiagCat) X Y = 𝟙 (X ⊗ Y) :=
          (isIso_iff_eq_id _).mp
            (inferInstanceAs (IsIso (μ (doubleRightDualFunctor TLDiagCat) X Y)))
        exact (Category.id_comp _).trans (((Category.comp_id _).trans
          (id_tensorHom_id X Y)).symm.trans (congrArg _ hμ.symm)) }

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
