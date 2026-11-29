/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Square
public import TauCeti.CategoryTheory.DoubleCategory.Globular.Functor

/-!
# Implicit double functors on singleton squares

A generator-preserving double functor maps singleton-boundary squares to squares. A functor
preserving representations also preserves represented square identities and pastings, after
identifying the chosen generator units and composites. These laws supply the square action
for extraction to ordinary strict double categories.

The representation comparisons and square operations follow A. D. Fairbanks and M. Shulman,
*Doubly weak double categories*, Applied Categorical Structures **34** (2026), article 26,
Definitions 3.1–3.3 and Proposition 3.13.
-/

public section

universe s₁ s₂ s₃ u₁ u₂ u₃ h₁ h₂ h₃ v₁ v₂ v₃

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {O₃ : Type u₃} {H₃ : Quiver.{h₃} O₃} {V₃ : Quiver.{v₃} O₃}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {D₃ : ImplicitDoubleCategory.{s₃} O₃ H₃ V₃}

namespace ImplicitDoubleFunctor

/-- Map a singleton-boundary square by the given cell map and identify its four singleton
paths with the paths of the mapped generators. The exposed body lets its boundaries compute. -/
@[expose]
def mapSquare (F : ImplicitDoubleFunctor D₁ D₂) {a b c d : O₁}
    {p : @Quiver.Hom O₁ H₁ a b} {q : @Quiver.Hom O₁ H₁ c d}
    {l : @Quiver.Hom O₁ V₁ a c} {r : @Quiver.Hom O₁ V₁ b d}
    (α : D₁.Square p q l r) :
    D₂.Square (F.hGenerator p) (F.hGenerator q) (F.vGenerator l) (F.vGenerator r) :=
  (F.map α).cast (F.hMap_toPath p) (F.hMap_toPath q) (F.vMap_toPath l) (F.vMap_toPath r)

/-- The cell formula for the action on squares. -/
theorem mapSquare_def (F : ImplicitDoubleFunctor D₁ D₂) {a b c d : O₁}
    {p : @Quiver.Hom O₁ H₁ a b} {q : @Quiver.Hom O₁ H₁ c d}
    {l : @Quiver.Hom O₁ V₁ a c} {r : @Quiver.Hom O₁ V₁ b d}
    (α : D₁.Square p q l r) :
    F.mapSquare α = (F.map α).cast (F.hMap_toPath p) (F.hMap_toPath q)
      (F.vMap_toPath l) (F.vMap_toPath r) := (rfl)

/-- The identity implicit double functor fixes every square. -/
@[simp]
theorem id_mapSquare {a b c d : O₁}
    {p : @Quiver.Hom O₁ H₁ a b} {q : @Quiver.Hom O₁ H₁ c d}
    {l : @Quiver.Hom O₁ V₁ a c} {r : @Quiver.Hom O₁ V₁ b d}
    (α : D₁.Square p q l r) : (id D₁).mapSquare α = α := (rfl)

/-- Square maps compose in diagrammatic order. -/
@[simp]
theorem comp_mapSquare (F : ImplicitDoubleFunctor D₁ D₂) (G : ImplicitDoubleFunctor D₂ D₃)
    {a b c d : O₁} {p : @Quiver.Hom O₁ H₁ a b} {q : @Quiver.Hom O₁ H₁ c d}
    {l : @Quiver.Hom O₁ V₁ a c} {r : @Quiver.Hom O₁ V₁ b d}
    (α : D₁.Square p q l r) : (F.comp G).mapSquare α = G.mapSquare (F.mapSquare α) := by
  simp only [mapSquare_def, StrictDoubleFunctor.map_cast, comp_toStrictDoubleFunctor,
    StrictDoubleFunctor.comp_map, Cell.cast_cast]
  rfl

/-- Transposition commutes with the square map, exchanging horizontal and vertical sides. -/
@[simp]
theorem transpose_mapSquare (F : ImplicitDoubleFunctor D₁ D₂) {a b c d : O₁}
    {p : @Quiver.Hom O₁ H₁ a b} {q : @Quiver.Hom O₁ H₁ c d}
    {l : @Quiver.Hom O₁ V₁ a c} {r : @Quiver.Hom O₁ V₁ b d}
    (α : D₁.Square p q l r) : F.transpose.mapSquare α = F.mapSquare α := by
  dsimp only [mapSquare, ImplicitDoubleFunctor.transpose, StrictDoubleFunctor.transpose]
  erw [DoubleCategoryStruct.transpose_cast]

namespace PreservesHorizontalRepresentation

variable {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

/-- Mapping commutes with replacing a top path by its representative. The target path can
be specified through its equality with the mapped path. -/
theorem map_changeTop_repIso {a b c d : O₁} {p : @Quiver.Path O₁ H₁ a b}
    {q : @Quiver.Path O₁ H₁ c d} {l : @Quiver.Path O₁ V₁ a c}
    {r : @Quiver.Path O₁ V₁ b d} (p' : @Quiver.Path O₂ H₂ (F.obj a) (F.obj b))
    (hp : F.hMap p = p') (α : D₁.Cell p q l r) :
    F.map (D₁.changeTop (R₁.repIso p) α) =
      (D₂.changeTop (R₂.repIso p') ((F.map α).cast hp rfl rfl rfl)).cast
        ((F.hMap_toPath (R₁.rep p)).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
            ((hF.map_rep p).trans (congrArg R₂.rep hp)))).symm rfl rfl rfl := by
  subst p'
  rw [StrictDoubleFunctor.map_changeTop, hF.map_repIso, D₂.changeTop_trans,
    D₂.changeTop_eqToIso]
  rfl

/-- Mapping commutes with replacing a bottom path by its representative. -/
theorem map_changeBottom_repIso {a b c d : O₁} {p : @Quiver.Path O₁ H₁ a b}
    {q : @Quiver.Path O₁ H₁ c d} {l : @Quiver.Path O₁ V₁ a c}
    {r : @Quiver.Path O₁ V₁ b d} (q' : @Quiver.Path O₂ H₂ (F.obj c) (F.obj d))
    (hq : F.hMap q = q') (α : D₁.Cell p q l r) :
    F.map (D₁.changeBottom (R₁.repIso q) α) =
      (D₂.changeBottom (R₂.repIso q') ((F.map α).cast rfl hq rfl rfl)).cast rfl
        ((F.hMap_toPath (R₁.rep q)).trans
          (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _)
            ((hF.map_rep q).trans (congrArg R₂.rep hq)))).symm rfl rfl := by
  subst q'
  rw [StrictDoubleFunctor.map_changeBottom, hF.map_repIso, D₂.changeBottom_trans,
    D₂.changeBottom_eqToIso]
  rfl

section Squares

variable {S₁ : D₁.Representation} {S₂ : D₂.Representation}
  (hS : F.PreservesHorizontalRepresentation S₁.horizontal S₂.horizontal)

/-- A representation-preserving functor preserves horizontal identity squares. -/
theorem mapSquare_hId {a b : O₁} (l : @Quiver.Hom O₁ V₁ a b) :
    F.mapSquare (S₁.hId l) = (S₂.hId (F.vGenerator l)).cast
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hS.map_unit a).symm)
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hS.map_unit b).symm) rfl rfl := by
  rw [mapSquare_def, ImplicitDoubleCategory.Representation.hId_def,
    ← S₁.horizontal.repIso_nil a, ← S₁.horizontal.repIso_nil b]
  erw [hS.map_changeBottom_repIso (@Quiver.Path.nil O₂ H₂ (F.obj b)) (F.hMap_id b),
    hS.map_changeTop_repIso (@Quiver.Path.nil O₂ H₂ (F.obj a)) (F.hMap_id a)]
  simp only [HorizontalRepresentation.repIso_nil, StrictDoubleFunctor.map_hId]
  rw [ImplicitDoubleCategory.Representation.hId_def]
  repeat' first
    | erw [D₂.changeBottom_def]
    | erw [D₂.changeTop_def]
  -- The remaining transports identify boundaries of the same pasted path cells.
  apply eq_of_heq
  repeat' first
    | apply (Cell.cast_heq _ _ _ _ _).trans
    | apply HEq.trans ?_ (Cell.cast_heq _ _ _ _ _).symm
    | apply vComp_heq <;> try { solve | simp [hS.map_unit] }
    | exact congr_arg_heq (fun t ↦ D₂.hId t) (F.vMap_toPath l)

/-- Horizontal square pasting is preserved after identifying its two chosen composite
horizontal generators. No strictness of the generator bicategories is needed. -/
theorem mapSquare_hComp {a b c d e f : O₁}
    {p : @Quiver.Hom O₁ H₁ a b} {q : @Quiver.Hom O₁ H₁ b c}
    {r : @Quiver.Hom O₁ H₁ d e} {t : @Quiver.Hom O₁ H₁ e f}
    {l : @Quiver.Hom O₁ V₁ a d} {m : @Quiver.Hom O₁ V₁ b e}
    {n : @Quiver.Hom O₁ V₁ c f} (α : D₁.Square p r l m) (β : D₁.Square q t m n) :
    F.mapSquare (S₁.hComp α β) = (S₂.hComp (F.mapSquare α) (F.mapSquare β)).cast
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hS.map_mul p q).symm)
      (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) (hS.map_mul r t).symm) rfl rfl := by
  rw [mapSquare_def, ImplicitDoubleCategory.Representation.hComp_def]
  erw [← S₁.horizontal.repIso_cons_cons_nil r t, ← S₁.horizontal.repIso_cons_cons_nil p q]
  erw [hS.map_changeBottom_repIso
    (@Quiver.Path.cons O₂ H₂ (F.obj d) (F.obj e) (F.obj f)
      (@Quiver.Path.cons O₂ H₂ (F.obj d) (F.obj d) (F.obj e)
        (@Quiver.Path.nil O₂ H₂ (F.obj d)) (F.hGenerator r)) (F.hGenerator t))
      (by simp [Quiver.Hom.toPath]),
    hS.map_changeTop_repIso
      (@Quiver.Path.cons O₂ H₂ (F.obj a) (F.obj b) (F.obj c)
        (@Quiver.Path.cons O₂ H₂ (F.obj a) (F.obj a) (F.obj b)
          (@Quiver.Path.nil O₂ H₂ (F.obj a)) (F.hGenerator p)) (F.hGenerator q))
        (by simp [Quiver.Hom.toPath])]
  erw [S₂.horizontal.repIso_cons_cons_nil, S₂.horizontal.repIso_cons_cons_nil]
  rw [ImplicitDoubleCategory.Representation.hComp_def, mapSquare_def, mapSquare_def]
  repeat' first
    | erw [D₂.changeBottom_def]
    | erw [D₂.changeTop_def]
  simp only [StrictDoubleFunctor.map_hComp]
  -- The remaining transports identify boundaries of the same pasted path cells.
  apply eq_of_heq
  repeat' first
    | exact HEq.rfl
    | apply (Cell.cast_heq _ _ _ _ _).trans
    | apply HEq.trans ?_ (Cell.cast_heq _ _ _ _ _).symm
    | apply vComp_heq <;> try { solve | simp }
    | apply hComp_heq <;> try { solve | simp }
  all_goals first | rfl | simp [hS.map_mul]

/-- Vertical identity squares are preserved using the vertical representation condition. -/
theorem mapSquare_vId
    (hV : F.transpose.PreservesHorizontalRepresentation S₁.vertical S₂.vertical)
    {a b : O₁} (p : @Quiver.Hom O₁ H₁ a b) :
    F.mapSquare (S₁.vId p) = (S₂.vId (F.hGenerator p)).cast rfl rfl
      (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _) (hV.map_unit a).symm)
      (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _) (hV.map_unit b).symm) := by
  have h := hV.mapSquare_hId (S₁ := S₁.transpose) (S₂ := S₂.transpose) p
  erw [ImplicitDoubleCategory.Representation.transpose_hId,
    ImplicitDoubleCategory.Representation.transpose_hId, transpose_mapSquare,
    DoubleCategoryStruct.transpose_cast] at h
  exact h

/-- Vertical square pasting is preserved after identifying its composite vertical generators. -/
theorem mapSquare_vComp
    (hV : F.transpose.PreservesHorizontalRepresentation S₁.vertical S₂.vertical)
    {a b c d e f : O₁} {p : @Quiver.Hom O₁ H₁ a b}
    {q : @Quiver.Hom O₁ H₁ c d} {r : @Quiver.Hom O₁ H₁ e f}
    {l : @Quiver.Hom O₁ V₁ a c} {m : @Quiver.Hom O₁ V₁ b d}
    {n : @Quiver.Hom O₁ V₁ c e} {t : @Quiver.Hom O₁ V₁ d f}
    (α : D₁.Square p q l m) (β : D₁.Square q r n t) :
    F.mapSquare (S₁.vComp α β) = (S₂.vComp (F.mapSquare α) (F.mapSquare β)).cast rfl rfl
      (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _) (hV.map_mul l n).symm)
      (congrArg (@Quiver.Hom.toPath O₂ V₂ _ _) (hV.map_mul m t).symm) := by
  have h := hV.mapSquare_hComp (S₁ := S₁.transpose) (S₂ := S₂.transpose) α β
  erw [ImplicitDoubleCategory.Representation.transpose_hComp,
    ImplicitDoubleCategory.Representation.transpose_hComp, transpose_mapSquare,
    transpose_mapSquare, transpose_mapSquare, DoubleCategoryStruct.transpose_cast] at h
  exact h

end Squares

end PreservesHorizontalRepresentation

end ImplicitDoubleFunctor

end TauCeti
