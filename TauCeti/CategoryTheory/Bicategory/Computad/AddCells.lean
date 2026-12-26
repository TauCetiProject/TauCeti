/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Computad.Linear

/-!
# Adding generating 2-morphisms to a 2-computad

Given a `2`-computad `S` and further generating `2`-morphisms `New p q` between parallel paths, this
file constructs the `2`-computad `S.addCells New` with the same objects and generating
`1`-morphisms. The free (linear) `2`-category on `S` includes into the one on `S.addCells New`, by
the identity on objects and paths. An interpretation of `S.addCells New` is an interpretation of `S`
together with the images of the added generators, and the pseudofunctor which it induces restricts
along the inclusion to the one induced by the interpretation of `S`.

## Main definitions

* `TauCeti.TwoComputad.addCells`: the `2`-computad with additional generating `2`-morphisms.
* `TauCeti.TwoComputad.addCells.inclusion`, `TauCeti.TwoComputad.addCells.linearInclusion`: the
  inclusions of free `2`-categories and of free linear `2`-categories.
* `TauCeti.TwoComputad.Interpretation.restrict`, `TauCeti.TwoComputad.Interpretation.extend`:
  restriction and extension of interpretations.

## Main results

* `TauCeti.TwoComputad.Interpretation.linearLift_map₂_linearInclusion`,
  `TauCeti.TwoComputad.Interpretation.linearInclusion_comp_strictLinearLift`: the linear
  pseudofunctor induced by an interpretation restricts along the inclusion to the one induced by the
  restricted interpretation.
-/

public noncomputable section

universe w' w w₂ v v₂ u u₂

namespace TauCeti.TwoComputad

open CategoryTheory Bicategory Quiver TauCeti.Bicategory

variable (S : TwoComputad.{w, v, u})

/-- The `2`-computad obtained from `S` by adding the generating `2`-morphisms `New p q`, keeping the
objects and the generating `1`-morphisms. -/
abbrev addCells (New : ∀ {a b : S.Obj}, Path a b → Path a b → Type w) : TwoComputad.{w, v, u} where
  Obj := S.Obj
  quiver := S.quiver
  Cell p q := S.Cell p q ⊕ New p q

namespace addCells

variable {S} (New : ∀ {a b : S.Obj}, Path a b → Path a b → Type w)

/-- A formal expression over `S`, read as a formal expression over `S.addCells New`. This is an
implementation detail of `inclusion`; use `inclusion` and its computation lemmas. -/
def exprInl : ∀ {a b : S.Obj} {p q : Path a b}, S.Expr p q → (S.addCells New).Expr p q
  | _, _, _, _, .eqToHom h => .eqToHom h
  | _, _, _, _, .of α => .of (.inl α)
  | _, _, _, _, .vcomp η θ => .vcomp (exprInl η) (exprInl θ)
  | _, _, _, _, .whiskerLeft p η => .whiskerLeft (S := S.addCells New) p (exprInl η)
  | _, _, _, _, .whiskerRight η r => .whiskerRight (S := S.addCells New) (exprInl η) r

private theorem rel_exprInl {a b : S.Obj} {p q : Path a b} {η θ : S.Expr p q} (h : Rel η θ) :
    Rel (exprInl New η) (exprInl New θ) := by
  induction h with
  | vcomp_right η _ ih => exact Rel.vcomp_right (S := S.addCells New) _ ih
  | vcomp_left θ _ ih => exact Rel.vcomp_left (S := S.addCells New) _ ih
  | whiskerLeft p _ ih => exact Rel.whiskerLeft (S := S.addCells New) p ih
  | whiskerRight r _ ih => exact Rel.whiskerRight (S := S.addCells New) r ih
  | id_comp η => exact Rel.id_comp (S := S.addCells New) _
  | comp_id η => exact Rel.comp_id (S := S.addCells New) _
  | assoc η θ ι => exact Rel.assoc (S := S.addCells New) _ _ _
  | whiskerLeft_id p q => exact Rel.whiskerLeft_id (S := S.addCells New) p q
  | whiskerLeft_comp p η θ => exact Rel.whiskerLeft_comp (S := S.addCells New) p _ _
  | id_whiskerLeft η => exact Rel.id_whiskerLeft (S := S.addCells New) _
  | comp_whiskerLeft p q η => exact Rel.comp_whiskerLeft (S := S.addCells New) p q _
  | id_whiskerRight p q => exact Rel.id_whiskerRight (S := S.addCells New) p q
  | comp_whiskerRight η θ s => exact Rel.comp_whiskerRight (S := S.addCells New) _ _ s
  | whiskerRight_id η => exact Rel.whiskerRight_id (S := S.addCells New) _
  | whiskerRight_comp η r s => exact Rel.whiskerRight_comp (S := S.addCells New) _ r s
  | whisker_assoc p η s => exact Rel.whisker_assoc (S := S.addCells New) p _ s
  | whisker_exchange η θ => exact Rel.whisker_exchange (S := S.addCells New) _ _

/-- The inclusion of the free strict `2`-category on `S` into the free strict `2`-category on
`S.addCells New`: the identity on objects and paths. -/
@[expose, implicit_reducible]
def inclusion : StrictPseudofunctor S.Free (S.addCells New).Free :=
  StrictPseudofunctor.mk'' {
    obj x := ⟨x.as⟩
    map p := p
    map₂ := Quot.map (exprInl New) fun _ _ h ↦ by exact rel_exprInl New h
    map₂_id _ := by exact rfl
    map₂_comp := by rintro _ _ _ _ _ ⟨_⟩ ⟨_⟩; rfl
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left := by
      rintro _ _ _ _ _ _ ⟨_⟩
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    map₂_whisker_right := by
      rintro _ _ _ _ _ ⟨_⟩ _
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl }

@[simp]
theorem inclusion_obj (a : S.Obj) : (inclusion New).obj ⟨a⟩ = ⟨a⟩ := rfl

@[simp]
theorem inclusion_map_ofPath {a b : S.Obj} (p : Path a b) :
    (inclusion New).map (Free.ofPath p) = Free.ofPath (S := S.addCells New) p := rfl

/-- The inclusion sends a generating `2`-morphism of `S` to the same generator of
`S.addCells New`. -/
@[simp]
theorem inclusion_map₂_cell {a b : S.Obj} {p q : Path a b} (α : S.Cell p q) :
    (inclusion New).map₂ (Free.cell α) = Free.cell (S := S.addCells New) (.inl α) := by
  rw [Free.cell_def, Free.cell_def]
  -- On `2`-morphisms `inclusion` is `Quot.map (exprInl New)`, which computes on `Quot.mk`, and
  -- `exprInl New (.of α)` is `.of (.inl α)` by definition.
  rfl

variable (R : Type w') [CommRing R]

/-- The inclusion of the free strict `R`-linear `2`-category on `S` into the free strict `R`-linear
`2`-category on `S.addCells New`. -/
@[expose, implicit_reducible]
def linearInclusion : StrictPseudofunctor (S.LinearFree R) ((S.addCells New).LinearFree R) :=
  Linearization.strictLift R ((inclusion New).comp (Linearization.embedding R))

instance : (linearInclusion New R).toPrelaxFunctor.LocallyLinear R :=
  Linearization.strictLift_locallyLinear _

/-- On objects, the linear inclusion is the inclusion. On an object given as `embedding.obj x`,
`simp` uses `linearInclusion_obj_embedding_obj` instead. -/
@[simp low]
theorem linearInclusion_obj (x : S.LinearFree R) :
    (linearInclusion New R).obj x = (Linearization.embedding R).obj ((inclusion New).obj x.as) :=
  (rfl)

/-- On `1`-morphisms, which are those of the free `2`-category, the linear inclusion is the
inclusion. On a `1`-morphism given as `embedding.map f`, `simp` uses
`linearInclusion_map_embedding_map` instead. -/
@[simp low]
theorem linearInclusion_map {x y : S.LinearFree R} (f : x ⟶ y) :
    (linearInclusion New R).map f =
      (Linearization.embedding R).map ((inclusion New).map (X := x.as) (Y := y.as) f) :=
  (rfl)

@[simp]
theorem linearInclusion_obj_embedding_obj (x : S.Free) :
    (linearInclusion New R).obj ((Linearization.embedding R).obj x) =
      (Linearization.embedding R).obj ((inclusion New).obj x) := rfl

@[simp]
theorem linearInclusion_map_embedding_map {x y : S.Free} (f : x ⟶ y) :
    (linearInclusion New R).map ((Linearization.embedding R).map f) =
      (Linearization.embedding R).map ((inclusion New).map f) := rfl

/-- On the `2`-morphisms of the free `2`-category, the linear inclusion is the inclusion. -/
@[simp]
theorem linearInclusion_map₂_embedding_map₂ {x y : S.Free} {f g : x ⟶ y} (θ : f ⟶ g) :
    (linearInclusion New R).map₂ ((Linearization.embedding R).map₂ θ) =
      (Linearization.embedding R).map₂ ((inclusion New).map₂ θ) :=
  Linearization.lift_map₂_embedding_map₂ _ θ

end addCells

namespace Interpretation

variable {S} {New : ∀ {a b : S.Obj}, Path a b → Path a b → Type w}
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The restriction of an interpretation of `S.addCells New` to the generators of `S`. -/
@[expose, implicit_reducible]
def restrict (I : (S.addCells New).Interpretation C) : S.Interpretation C where
  toPrefunctor := I.toPrefunctor
  cell α := I.cell (.inl α)

/-- The extension of an interpretation of `S` to `S.addCells New`, given the images of the added
generating `2`-morphisms. -/
@[expose, implicit_reducible]
def extend (I : S.Interpretation C)
    (cell : ∀ {a b : S.Obj} {p q : Path a b}, New p q →
      ((I.toPrefunctor.mapPath p).eval ⟶ (I.toPrefunctor.mapPath q).eval)) :
    (S.addCells New).Interpretation C where
  toPrefunctor := I.toPrefunctor
  cell c := Sum.elim I.cell cell c

@[simp]
theorem restrict_toPrefunctor (I : (S.addCells New).Interpretation C) :
    I.restrict.toPrefunctor = I.toPrefunctor :=
  rfl

@[simp]
theorem extend_toPrefunctor (I : S.Interpretation C)
    (cell : ∀ {a b : S.Obj} {p q : Path a b}, New p q →
      ((I.toPrefunctor.mapPath p).eval ⟶ (I.toPrefunctor.mapPath q).eval)) :
    (I.extend cell).toPrefunctor = I.toPrefunctor :=
  rfl

@[simp]
theorem restrict_cell (I : (S.addCells New).Interpretation C) {a b : S.Obj} {p q : Path a b}
    (α : S.Cell p q) : I.restrict.cell α = I.cell (.inl α) :=
  rfl

@[simp]
theorem restrict_extend (I : S.Interpretation C)
    (cell : ∀ {a b : S.Obj} {p q : Path a b}, New p q →
      ((I.toPrefunctor.mapPath p).eval ⟶ (I.toPrefunctor.mapPath q).eval)) :
    (I.extend cell).restrict = I :=
  rfl

@[simp]
theorem extend_cell_inl (I : S.Interpretation C)
    (cell : ∀ {a b : S.Obj} {p q : Path a b}, New p q →
      ((I.toPrefunctor.mapPath p).eval ⟶ (I.toPrefunctor.mapPath q).eval))
    {a b : S.Obj} {p q : Path a b} (α : S.Cell p q) :
    (I.extend cell).cell (.inl α) = I.cell α :=
  rfl

@[simp]
theorem extend_cell_inr (I : S.Interpretation C)
    (cell : ∀ {a b : S.Obj} {p q : Path a b}, New p q →
      ((I.toPrefunctor.mapPath p).eval ⟶ (I.toPrefunctor.mapPath q).eval))
    {a b : S.Obj} {p q : Path a b} (β : New p q) :
    (I.extend cell).cell (.inr β) = cell β :=
  rfl

/-- An interpretation of `S.addCells New` is the extension of its restriction by its values on the
added generators. -/
@[simp]
theorem extend_restrict (I : (S.addCells New).Interpretation C) :
    I.restrict.extend (fun β ↦ I.cell (.inr β)) = I := by
  cases I with
  | mk F cell =>
    refine congrArg (Interpretation.mk F) ?_
    funext a b p q c
    cases c <;> rfl

/-- The pseudofunctor induced by an interpretation of `S.addCells New` restricts along the inclusion
to the pseudofunctor induced by the restricted interpretation. -/
@[simp]
theorem lift_map₂_inclusion (I : (S.addCells New).Interpretation C) {x y : S.Free} {f g : x ⟶ y}
    (η : f ⟶ g) : I.lift.map₂ ((addCells.inclusion New).map₂ η) = I.restrict.lift.map₂ η := by
  have h : (addCells.inclusion New).comp I.pathLift = I.restrict.pathLift :=
    Free.strictPseudofunctor_ext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun α ↦ by
      simp only [StrictPseudofunctor.comp_map₂, addCells.inclusion_map₂_cell]
      exact heq_of_eq
        ((pathLift_map₂_cell I (.inl α)).trans (pathLift_map₂_cell I.restrict α).symm)
  exact eq_of_heq
    (congr_arg_heq (fun K : StrictPseudofunctor S.Free (Bicategory.Paths C) ↦ K.map₂ η) h)

variable {R : Type w'} [CommRing R] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear R (a ⟶ b)] [LocallyPreadditive C] [LocallyLinear R C]

private theorem linearInclusion_comp_linearLift_toPrelaxFunctor
    (I : (S.addCells New).Interpretation C) :
    (addCells.linearInclusion New R).toPrelaxFunctor.comp (I.linearLift R).toPrelaxFunctor =
      (I.restrict.linearLift R).toPrelaxFunctor :=
  Linearization.prelaxFunctor_ext (R := R) <|
    PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun θ ↦ heq_of_eq <|
      (congrArg (I.linearLift R).map₂ (addCells.linearInclusion_map₂_embedding_map₂ New R θ)).trans
        ((Linearization.lift_map₂_embedding_map₂ I.lift _).trans <|
          (lift_map₂_inclusion I θ).trans
            (Linearization.lift_map₂_embedding_map₂ I.restrict.lift θ).symm)

/-- The linear pseudofunctor induced by an interpretation of `S.addCells New` restricts along the
inclusion to the linear pseudofunctor induced by the restricted interpretation. -/
@[simp]
theorem linearLift_map₂_linearInclusion (I : (S.addCells New).Interpretation C)
    {x y : S.LinearFree R} {f g : x ⟶ y} (η : f ⟶ g) :
    (I.linearLift R).map₂ ((addCells.linearInclusion New R).map₂ η) =
      (I.restrict.linearLift R).map₂ η :=
  eq_of_heq (congr_arg_heq (fun K : PrelaxFunctor (S.LinearFree R) C ↦ K.map₂ η)
    (linearInclusion_comp_linearLift_toPrelaxFunctor I))

/-- The strict linear pseudofunctor induced by an interpretation of `S.addCells New` in a strict
bicategory restricts along the inclusion to the one induced by the restricted interpretation. -/
@[simp]
theorem linearInclusion_comp_strictLinearLift [Bicategory.Strict C]
    (I : (S.addCells New).Interpretation C) :
    (addCells.linearInclusion New R).comp (I.strictLinearLift R) = I.restrict.strictLinearLift R :=
  StrictPseudofunctor.ext (linearInclusion_comp_linearLift_toPrelaxFunctor I)

/-- The linear pseudofunctor induced by an interpretation of `S.addCells New` and the one induced by
the restricted interpretation send a finite family of `1`-morphisms of `S.LinearFree R` to the same
family. -/
@[simp]
theorem mapMat_obj_linearInclusion (I : (S.addCells New).Interpretation C) {x y : S.LinearFree R}
    (M : Mat_ (x ⟶ y)) :
    ((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).obj
        (((addCells.linearInclusion New R).toPrelaxFunctor.mapMat_ x y).obj M) =
      ((I.restrict.linearLift R).toPrelaxFunctor.mapMat_ x y).obj M :=
  (rfl)

/-- The action on matrices of the linear pseudofunctor induced by an interpretation of
`S.addCells New` restricts along the inclusion to that of the restricted interpretation. -/
@[simp]
theorem mapMat_map_linearInclusion (I : (S.addCells New).Interpretation C) {x y : S.LinearFree R}
    {M N : Mat_ (x ⟶ y)} (η : M ⟶ N) :
    ((I.linearLift R).toPrelaxFunctor.mapMat_ _ _).map
        (((addCells.linearInclusion New R).toPrelaxFunctor.mapMat_ x y).map η) =
      ((I.restrict.linearLift R).toPrelaxFunctor.mapMat_ x y).map η := by
  ext i j
  exact linearLift_map₂_linearInclusion I (η i j)

end Interpretation

end TauCeti.TwoComputad
