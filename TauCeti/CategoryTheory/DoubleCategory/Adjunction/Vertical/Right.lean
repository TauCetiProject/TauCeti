/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Bicategory

/-!
# The vertical bicategory of right-adjoint squares

Vertical generators and globular right-adjoint squares recover the 2-cell dual
of the bicategory of specified adjunctions. Evaluation and insertion are strictly
inverse strict 2-functors, so the identification preserves whiskering, unitors
and associators without assuming the ambient bicategory strict. Taking mates
commutes with this identification: it retains the full conjugate pair, with its
reversed left component and its right component, identifies the vertical path
evaluation pseudofunctor and vertical representation comparisons, and yields
the explicit reversed right-adjoint cell formulas.

The construction uses the represented double isomorphism of mates and the vertical
comparison for left-adjoint squares.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
* Mathlib's mate equivalence, by Yuma Mizuno and Joël Riou, and strict pseudofunctors,
  by Calle Sönne.
-/

public section

universe w v u

namespace TauCeti.Bicategory.rightAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory
open scoped Bicategory

variable (B : Type u) [Bicategory.{w, v} B]

/-- Evaluate a vertical right-adjoint globular square as a reversed conjugate pair.
The object and arrow maps compute in dependent 2-cell types. -/
@[expose]
def verticalGeneratorEvaluation : StrictPseudofunctor
    (verticalRepresentation B).GeneratorBicategory (Co (Adj B)) :=
  (representedMatesDoubleIso B).inv.verticalGeneratorPseudofunctor.comp
    (leftAdjointDoubleCategory.verticalGeneratorEvaluation B)

/-- Insert a 2-cell as a singleton right-adjoint vertical globular square.
The object and arrow maps compute in dependent 2-cell types. -/
@[expose]
def verticalGeneratorInclusion : StrictPseudofunctor (Co (Adj B))
    (verticalRepresentation B).GeneratorBicategory :=
  (leftAdjointDoubleCategory.verticalGeneratorInclusion B).comp
    (representedMatesDoubleIso B).hom.verticalGeneratorPseudofunctor

@[simp]
theorem verticalGeneratorEvaluation_obj (a : (verticalRepresentation B).GeneratorBicategory) :
    (verticalGeneratorEvaluation B).obj a = Co.co (⟨a.obj⟩ : Adj B) := (rfl)

@[simp]
theorem verticalGeneratorEvaluation_map {a b : (verticalRepresentation B).GeneratorBicategory}
    (f : a ⟶ b) : (verticalGeneratorEvaluation B).map f = Opposite.op f := (rfl)

@[simp]
theorem verticalGeneratorInclusion_obj (a : Co (Adj B)) :
    ((verticalGeneratorInclusion B).obj a).obj = a.unco.obj := (rfl)

@[simp]
theorem verticalGeneratorInclusion_map {a b : Co (Adj B)} (f : a ⟶ b) :
    (verticalGeneratorInclusion B).map f = Opposite.unop f := (rfl)

/-- The cell map is the existing right-adjoint globular evaluation on singleton paths.
Its right component is the original square with its horizontal unitors removed. -/
@[simp]
theorem verticalGeneratorEvaluation_map₂
    {a b : (verticalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (verticalGeneratorEvaluation B).map₂ α = (verticalEvaluation B a.obj b.obj).map α.hom :=
  (rfl)

/-- Insertion takes the mate of the corresponding left-adjoint globular square. -/
@[simp]
theorem verticalGeneratorInclusion_map₂
    {a b : Co (Adj B)} {f g : a ⟶ b} (α : f ⟶ g) :
    (verticalGeneratorInclusion B).map₂ α =
      (representedMatesDoubleIso B).hom.verticalGeneratorPseudofunctor.map₂
        ((leftAdjointDoubleCategory.verticalGeneratorInclusion B).map₂ α) := (rfl)

/-- Evaluation after insertion fixes every reversed conjugate pair. -/
theorem verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂
    {a b : Co (Adj B)} {f g : a ⟶ b} (α : f ⟶ g) :
    (verticalGeneratorEvaluation B).map₂ ((verticalGeneratorInclusion B).map₂ α) = α := by
  have h := congr_arg_heq (fun F ↦ F.map₂
    ((leftAdjointDoubleCategory.verticalGeneratorInclusion B).map₂ α))
    (representedMatesDoubleIso B).verticalGeneratorPseudofunctor_hom_inv_id
  exact
    (congrArg (leftAdjointDoubleCategory.verticalGeneratorEvaluation B).map₂ (eq_of_heq h)).trans
    (leftAdjointDoubleCategory.verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂ B α)

/-- Insertion after evaluation fixes every right-adjoint globular square. -/
theorem verticalGeneratorInclusion_verticalGeneratorEvaluation_map₂
    {a b : (verticalRepresentation B).GeneratorBicategory} {f g : a ⟶ b} (α : f ⟶ g) :
    (verticalGeneratorInclusion B).map₂ ((verticalGeneratorEvaluation B).map₂ α) = α := by
  have h :=
    leftAdjointDoubleCategory.verticalGeneratorInclusion_verticalGeneratorEvaluation_map₂ B
      ((representedMatesDoubleIso B).inv.verticalGeneratorPseudofunctor.map₂ α)
  exact (congrArg (representedMatesDoubleIso B).hom.verticalGeneratorPseudofunctor.map₂ h).trans
    (eq_of_heq (congr_arg_heq (fun F ↦ F.map₂ α)
      (representedMatesDoubleIso B).verticalGeneratorPseudofunctor_inv_hom_id))

/-- Evaluation after insertion is the identity on the full strict 2-functor data. -/
@[simp]
theorem verticalGeneratorInclusion_comp_verticalGeneratorEvaluation :
    (verticalGeneratorInclusion B).comp (verticalGeneratorEvaluation B) =
      StrictPseudofunctor.id (Co (Adj B)) := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact heq_of_eq (verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂ B α)

/-- Insertion after evaluation recovers the full vertical generator bicategory. -/
@[simp]
theorem verticalGeneratorEvaluation_comp_verticalGeneratorInclusion :
    (verticalGeneratorEvaluation B).comp (verticalGeneratorInclusion B) =
      StrictPseudofunctor.id (verticalRepresentation B).GeneratorBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    exact heq_of_eq (verticalGeneratorInclusion_verticalGeneratorEvaluation_map₂ B α)

/-- Taking mates followed by right-adjoint evaluation is left-adjoint evaluation,
including its action on coherence cells. -/
@[simp]
theorem mates_verticalGeneratorEvaluation :
    (representedMatesDoubleIso B).hom.verticalGeneratorPseudofunctor.comp
      (verticalGeneratorEvaluation B) =
        leftAdjointDoubleCategory.verticalGeneratorEvaluation B := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    have hi := (representedMatesDoubleIso B).verticalGeneratorPseudofunctor_hom_inv_id
    have h := congr_arg_heq (fun F ↦ F.map₂ α) hi
    exact heq_of_eq (congrArg (leftAdjointDoubleCategory.verticalGeneratorEvaluation B).map₂
      (eq_of_heq h))

/-! ### Vertical path evaluation and representation comparisons -/

/-- Evaluate the strict vertical path bicategory of `R(B)` in the 2-cell dual of specified
adjunctions, by composing the inverse mates 2-functor with left-adjoint path evaluation.
The object and arrow maps compute because they index the mapped cells. -/
@[expose]
def verticalPathEvaluation :
    (rightAdjointDoubleCategory B).VerticalBicategory ⥤ᵖ Co (Adj B) :=
  (matesDoubleIso B).inv.transpose.mapHorizontalBicategory.toPseudofunctor.comp
    (leftAdjointDoubleCategory.verticalPathEvaluation B)

@[simp]
theorem verticalPathEvaluation_obj (a : (rightAdjointDoubleCategory B).VerticalBicategory) :
    (verticalPathEvaluation B).obj a = Co.co (⟨a.obj⟩ : Adj B) := (rfl)

@[simp]
theorem verticalPathEvaluation_map {a b : (rightAdjointDoubleCategory B).VerticalBicategory}
    (p : a ⟶ b) :
    (verticalPathEvaluation B).map p = Opposite.op p.edge.evalAdjunction := (rfl)

/-- On each hom-category vertical path evaluation is `verticalEvaluation`. -/
@[simp]
theorem verticalPathEvaluation_mapFunctor
    (a b : (rightAdjointDoubleCategory B).VerticalBicategory) :
    (verticalPathEvaluation B).mapFunctor a b = verticalEvaluation B a.obj b.obj := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro p q α
  -- Unfold `verticalPathEvaluation` and the opposite functor composition before cancelling casts.
  change (leftAdjointDoubleCategory.verticalEvaluation B a.obj b.obj).map
      (((matesDoubleIso B).inv.transpose.horizontalGlobularFunctor a.obj b.obj).map α) =
    𝟙 _ ≫ (verticalEvaluation B a.obj b.obj).map α ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  rfl

/-- The identity comparison of `verticalPathEvaluation` is the identity 2-isomorphism. -/
@[simp]
theorem verticalPathEvaluation_mapId
    (a : (rightAdjointDoubleCategory B).VerticalBicategory) :
    (verticalPathEvaluation B).mapId a = Iso.refl _ := by
  dsimp only [verticalPathEvaluation]
  rw [Pseudofunctor.comp_mapId, StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso]
  apply Iso.ext
  -- Strictness of mates reduces its identity comparison to an identity before evaluation.
  erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
    leftAdjointDoubleCategory.verticalPathEvaluation_mapId, Iso.refl_hom, Category.id_comp]

/-- The composition comparison of `verticalPathEvaluation` is the opposite inverse
adjunction path comparison. -/
@[simp]
theorem verticalPathEvaluation_mapComp
    {a b c : (rightAdjointDoubleCategory B).VerticalBicategory} (p : a ⟶ b) (q : b ⟶ c) :
    (verticalPathEvaluation B).mapComp p q =
      (Path.evalAdjunctionComp p.edge q.edge).symm.op := by
  dsimp only [verticalPathEvaluation]
  rw [Pseudofunctor.comp_mapComp, StrictPseudofunctor.mapComp_eq_eqToIso]
  apply Iso.ext
  -- Strictness of mates reduces its composition comparison to an identity before evaluation.
  erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
    leftAdjointDoubleCategory.verticalPathEvaluation_mapComp, Category.id_comp]
  rfl

/-- Taking mates commutes with vertical globular evaluation on every morphism. -/
@[simp]
theorem verticalEvaluation_mates_map {a b : B}
    {l r : (leftAdjointDoubleCategory B).VerticalGlobular a b} (α : l ⟶ r) :
    (verticalEvaluation B a b).map (((matesDoubleIso B).hom.verticalGlobularFunctor a b).map α) =
      (leftAdjointDoubleCategory.verticalEvaluation B a b).map α := by
  have h := Functor.congr_hom (mates_verticalEvaluation B a b) α
  -- Unfold functor composition and collapse the reflexive object casts before projecting.
  erw [Functor.comp_map, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact h

private theorem pseudofunctor_hext {C D : Type*} [Bicategory C] [Bicategory D]
    {F G : C ⥤ᵖ D}
    (h_obj : ∀ a, F.obj a = G.obj a)
    (h_map : ∀ {a b : C} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (h_map₂ : ∀ {a b : C} {f g : a ⟶ b} (α : f ⟶ g), HEq (F.map₂ α) (G.map₂ α))
    (h_mapId : ∀ a, HEq (F.mapId a) (G.mapId a))
    (h_mapComp : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      HEq (F.mapComp f g) (G.mapComp f g)) :
    F = G := by
  rcases F with ⟨⟨⟨⟨Fo, Fm⟩, F₂⟩, _, _⟩, Fi, Fc, _, _, _, _, _⟩
  rcases G with ⟨⟨⟨⟨Go, Gm⟩, G₂⟩, _, _⟩, Gi, Gc, _, _, _, _, _⟩
  obtain rfl : Fo = Go := funext h_obj
  obtain rfl : @Fm = @Gm := funext fun _ ↦ funext fun _ ↦ funext fun f ↦ eq_of_heq (h_map f)
  obtain rfl : @F₂ = @G₂ :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun α ↦
      eq_of_heq (h_map₂ α)
  obtain rfl : Fi = Gi := funext fun a ↦ eq_of_heq (h_mapId a)
  obtain rfl : @Fc = @Gc :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun f ↦ funext fun g ↦
      eq_of_heq (h_mapComp f g)
  rfl

/-- Taking mates intertwines `verticalPathEvaluation` with left-adjoint path evaluation. -/
@[simp]
theorem mates_verticalPathEvaluation :
    (matesDoubleIso B).hom.transpose.mapHorizontalBicategory.toPseudofunctor.comp
      (verticalPathEvaluation B) =
        leftAdjointDoubleCategory.verticalPathEvaluation B := by
  refine pseudofunctor_hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
    (fun α ↦ heq_of_eq (verticalEvaluation_mates_map B α)) (fun a ↦ heq_of_eq ?_)
    (fun p q ↦ heq_of_eq ?_)
  · rw [Pseudofunctor.comp_mapId, StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso]
    apply Iso.ext
    -- Strictness of mates reduces its identity comparison to an identity before evaluation.
    erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
      verticalPathEvaluation_mapId, Iso.refl_hom, Category.id_comp]
  · rw [Pseudofunctor.comp_mapComp, StrictPseudofunctor.mapComp_eq_eqToIso]
    apply Iso.ext
    -- Strictness of mates reduces its composition comparison to an identity before evaluation.
    erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
      verticalPathEvaluation_mapComp, Category.id_comp]
    rfl

/-- Evaluating the right-adjoint vertical nullary comparison gives the identity conjugate pair. -/
@[simp]
theorem verticalEvaluation_unitIso_hom (a : B) :
    (verticalEvaluation B a a).map ((verticalRepresentation B).unitIso a).hom =
      𝟙 (Opposite.op (Adj.Hom.mk (Adjunction.id a)) : ((⟨a⟩ : Adj B) ⟶ ⟨a⟩)ᵒᵖ) :=
  (verticalEvaluation_mates_map B _).trans
    (leftAdjointDoubleCategory.verticalRepresentation_unitIso_hom B a)

/-- Evaluating the inverse right-adjoint vertical nullary comparison gives the identity
conjugate pair. -/
@[simp]
theorem verticalEvaluation_unitIso_inv (a : B) :
    (verticalEvaluation B a a).map ((verticalRepresentation B).unitIso a).inv =
      𝟙 (Opposite.op (Adj.Hom.mk (Adjunction.id a)) : ((⟨a⟩ : Adj B) ⟶ ⟨a⟩)ᵒᵖ) :=
  (verticalEvaluation_mates_map B _).trans
    (leftAdjointDoubleCategory.verticalRepresentation_unitIso_inv B a)

/-- Evaluating the right-adjoint vertical binary comparison gives the identity of the
specified composite adjunction. -/
@[simp]
theorem verticalEvaluation_mulIso_hom {a b c : B} (f : Adj.Hom a b) (g : Adj.Hom b c) :
    (verticalEvaluation B a c).map ((verticalRepresentation B).mulIso f g).hom =
      𝟙 (Opposite.op (Adj.Hom.mk (f.adj.comp g.adj)) : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩)ᵒᵖ) :=
  (verticalEvaluation_mates_map B _).trans
    (leftAdjointDoubleCategory.verticalRepresentation_mulIso_hom B f g)

/-- Evaluating the inverse right-adjoint vertical binary comparison gives the identity of
the specified composite adjunction. -/
@[simp]
theorem verticalEvaluation_mulIso_inv {a b c : B} (f : Adj.Hom a b) (g : Adj.Hom b c) :
    (verticalEvaluation B a c).map ((verticalRepresentation B).mulIso f g).inv =
      𝟙 (Opposite.op (Adj.Hom.mk (f.adj.comp g.adj)) : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩)ᵒᵖ) :=
  (verticalEvaluation_mates_map B _).trans
    (leftAdjointDoubleCategory.verticalRepresentation_mulIso_inv B f g)

/-- Evaluating the recursive vertical comparison of `R(B)` gives the opposite equality map
identifying the evaluated adjunction with its representative. -/
@[simp]
theorem verticalEvaluation_repIso_hom {a b : B} (l : @Path B (adjunctionQuiver B) a b) :
    (verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).hom =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l).symm) := by
  induction l with
  | nil =>
    -- `VerticalGlobular` endpoints compute `edgeId` to `Path.nil`.
    erw [HorizontalRepresentation.repIso_nil, verticalEvaluation_unitIso_hom]
    rfl
  | cons l f ih =>
    cases l with
    | nil =>
      -- Singleton paths compute `Quiver.Hom.toPath` to `nil.cons f`.
      erw [HorizontalRepresentation.repIso_cons_nil, Iso.refl_hom,
        (verticalEvaluation B a _).map_id]
      rfl
    | cons l g =>
      -- erw unfolds the transposed globular endpoints in the evaluation functor.
      erw [HorizontalRepresentation.repIso_cons_cons, Iso.trans_hom, Functor.map_comp,
        verticalEvaluation_mulIso_hom, Category.comp_id]
      apply Quiver.Hom.unop_inj
      exact (verticalEvaluation_hWhiskerRight_toPath (r := @Path.nil B (adjunctionQuiver B) a)
        ((verticalRepresentation B).repIso
          (@Path.cons B (adjunctionQuiver B) _ _ _ l g)).hom f).trans
        (by
          -- Unop exposes the adjunction equality map and its right whiskering.
          erw [congrArg Quiver.Hom.unop ih, eqToHom_unop, eqToHom_unop,
            eqToHom_whiskerRight]
          rfl)

/-- Evaluating the inverse recursive vertical comparison of `R(B)` gives the opposite
equality map. -/
@[simp]
theorem verticalEvaluation_repIso_inv {a b : B} (l : @Path B (adjunctionQuiver B) a b) :
    (verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).inv =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l)) := by
  have h : (verticalEvaluation B a b).mapIso ((verticalRepresentation B).repIso l) =
      eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l).symm) :=
    Iso.ext (verticalEvaluation_repIso_hom B l)
  exact congrArg Iso.inv h

/-! ### Explicit right-adjoint cell formulas for vertical representation comparisons -/

/-- The forward vertical nullary comparison cell of `R(B)` is the right unitor followed by
the inverse left unitor on the identity `1`-cell. -/
theorem verticalRepresentation_unitIso_hom_cell (a : B) :
    ((verticalRepresentation B).unitIso a).hom.cell = (ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv := by
  have hc := verticalGlobular_cell ((verticalRepresentation B).unitIso a).hom
  -- Unfold the transposed globular endpoints when substituting the evaluated identity.
  erw [verticalEvaluation_unitIso_hom, unop_id, Adj.id_τr, Category.id_comp] at hc
  exact hc

/-- The inverse vertical nullary comparison cell of `R(B)` is the right unitor followed by
the inverse left unitor on the identity `1`-cell. -/
theorem verticalRepresentation_unitIso_inv_cell (a : B) :
    ((verticalRepresentation B).unitIso a).inv.cell = (ρ_ (𝟙 a)).hom ≫ (λ_ (𝟙 a)).inv := by
  have hc := verticalGlobular_cell ((verticalRepresentation B).unitIso a).inv
  -- Unfold the transposed globular endpoints when substituting the evaluated identity.
  erw [verticalEvaluation_unitIso_inv, unop_id, Adj.id_τr, Category.id_comp] at hc
  exact hc

/-- The forward vertical binary comparison cell of `R(B)` is the right unitor followed by
the inverse left unitor on the reversed composite right adjoint `g.r ≫ f.r`. -/
theorem verticalRepresentation_mulIso_hom_cell {a b c : B}
    (f : Adj.Hom a b) (g : Adj.Hom b c) :
    ((verticalRepresentation B).mulIso f g).hom.cell =
      (ρ_ (g.r ≫ f.r)).hom ≫ (λ_ (g.r ≫ f.r)).inv := by
  have hc := verticalGlobular_cell ((verticalRepresentation B).mulIso f g).hom
  -- Unfold the transposed globular endpoints when substituting the evaluated identity.
  erw [verticalEvaluation_mulIso_hom, unop_id, Adj.id_τr, Category.id_comp] at hc
  exact hc

/-- The inverse vertical binary comparison cell of `R(B)` is the right unitor followed by
the inverse left unitor on the reversed composite right adjoint `g.r ≫ f.r`. -/
theorem verticalRepresentation_mulIso_inv_cell {a b c : B}
    (f : Adj.Hom a b) (g : Adj.Hom b c) :
    ((verticalRepresentation B).mulIso f g).inv.cell =
      (ρ_ (g.r ≫ f.r)).hom ≫ (λ_ (g.r ≫ f.r)).inv := by
  have hc := verticalGlobular_cell ((verticalRepresentation B).mulIso f g).inv
  -- Unfold the transposed globular endpoints when substituting the evaluated identity.
  erw [verticalEvaluation_mulIso_inv, unop_id, Adj.id_τr, Category.id_comp] at hc
  exact hc

/-- The forward recursive vertical comparison cell of `R(B)` is the equality transport
between evaluated right adjoints flanked by the horizontal unitors. -/
theorem verticalRepresentation_repIso_hom_cell {a b : B}
    (l : @Path B (adjunctionQuiver B) a b) :
    ((verticalRepresentation B).repIso l).hom.cell =
      (ρ_ l.evalAdjunction.r).hom ≫
        eqToHom (congrArg Adj.Hom.r (verticalRepresentation_rep B l).symm) ≫
          (λ_ ((verticalRepresentation B).rep l).r).inv := by
  have hc := verticalGlobular_cell ((verticalRepresentation B).repIso l).hom
  -- Unfold the transposed globular endpoints when substituting the evaluated transport.
  erw [verticalEvaluation_repIso_hom, CategoryTheory.eqToHom_unop, Adj.eqToHom_τr] at hc
  exact hc

/-- The inverse recursive vertical comparison cell of `R(B)` is the reversed equality
transport between evaluated right adjoints flanked by the horizontal unitors. -/
theorem verticalRepresentation_repIso_inv_cell {a b : B}
    (l : @Path B (adjunctionQuiver B) a b) :
    ((verticalRepresentation B).repIso l).inv.cell =
      (ρ_ ((verticalRepresentation B).rep l).r).hom ≫
        eqToHom (congrArg Adj.Hom.r (verticalRepresentation_rep B l)) ≫
          (λ_ l.evalAdjunction.r).inv := by
  have hc := verticalGlobular_cell ((verticalRepresentation B).repIso l).inv
  -- Unfold the transposed globular endpoints when substituting the evaluated transport.
  erw [verticalEvaluation_repIso_inv, CategoryTheory.eqToHom_unop, Adj.eqToHom_τr] at hc
  exact hc

/-! ### Explicit inclusion cells and generator coherence -/

/-- Insertion reinstates the horizontal unitors around the right component of the
reversed conjugate pair. -/
-- Not `@[simp]`: `verticalGeneratorInclusion_map₂` already simplifies the left-hand side.
theorem verticalGeneratorInclusion_map₂_cell {a b : Co (Adj B)} {f g : a ⟶ b} (α : f ⟶ g) :
    ((verticalGeneratorInclusion B).map₂ α).hom.cell =
      (ρ_ (Opposite.unop f).r).hom ≫ α.unop.τr ≫ (λ_ (Opposite.unop g).r).inv := by
  -- Unfold the generator induction wrappers when cancelling evaluation against insertion.
  erw [verticalGlobular_cell, ← verticalGeneratorEvaluation_map₂,
    verticalGeneratorEvaluation_verticalGeneratorInclusion_map₂]
  rfl

/-- Vertical singleton evaluation sends the generator left unitor of `R(B)` to the left
unitor in the 2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_leftUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (verticalEvaluation B a b).map
        (@CategoryTheory.Bicategory.leftUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ F).hom.hom =
      (@CategoryTheory.Bicategory.leftUnitor (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Opposite.op F)).hom := by
  have h := (verticalGeneratorEvaluation B).toPseudofunctor.map₂_left_unitor
    (a := ⟨a⟩) (b := ⟨b⟩) F
  rw [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, StrictPseudofunctor.mapComp_eq_eqToIso] at h
  -- `verticalGeneratorEvaluation` has reflexive unit and multiplication comparisons.
  erw [eqToIso_refl, eqToIso_refl, Iso.refl_hom, id_whiskerRight, Category.id_comp,
    Category.id_comp] at h
  exact h

/-- Vertical singleton evaluation sends the generator right unitor to the right
unitor in the 2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_rightUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (verticalEvaluation B a b).map
        (@CategoryTheory.Bicategory.rightUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ F).hom.hom =
      (@CategoryTheory.Bicategory.rightUnitor (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Opposite.op F)).hom := by
  have h := (verticalGeneratorEvaluation B).toPseudofunctor.map₂_right_unitor
    (a := ⟨a⟩) (b := ⟨b⟩) F
  rw [StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso, StrictPseudofunctor.mapComp_eq_eqToIso] at h
  -- `verticalGeneratorEvaluation` has reflexive unit and multiplication comparisons.
  erw [eqToIso_refl, eqToIso_refl, Iso.refl_hom, whiskerLeft_id, Category.id_comp,
    Category.id_comp] at h
  exact h

/-- Vertical singleton evaluation sends the generator associator of `R(B)` to the
associator in the 2-cell dual of specified adjunctions. -/
theorem verticalEvaluation_map_associator_hom {a b c d : B}
    (F₁ : Adj.Hom a b) (F₂ : Adj.Hom b c) (F₃ : Adj.Hom c d) :
    (verticalEvaluation B a d).map
        (@CategoryTheory.Bicategory.associator (verticalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃).hom.hom =
      (@CategoryTheory.Bicategory.associator (Co (Adj B)) _
        (Co.co ⟨a⟩) (Co.co ⟨b⟩) (Co.co ⟨c⟩) (Co.co ⟨d⟩)
        (Opposite.op F₁) (Opposite.op F₂) (Opposite.op F₃)).hom := by
  have h := (verticalGeneratorEvaluation B).toPseudofunctor.map₂_associator
    (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩) F₁ F₂ F₃
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso] at h
  -- `verticalGeneratorEvaluation` preserves compositions definitionally.
  erw [eqToIso_refl, eqToIso_refl, eqToIso_refl, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
    Category.comp_id] at h
  exact h

/-- Taking mates sends the vertical left-unitor cell of `L(B)` to that of `R(B)`. -/
theorem mates_map_verticalLeftUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.leftUnitor
            (leftAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory
            _ ⟨a⟩ ⟨b⟩ F).hom).cell =
      (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
        (@CategoryTheory.Bicategory.leftUnitor
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell := by
  apply congrArg HorizontalGlobular.Hom.cell
  apply (verticalEvaluation B a b).map_injective
  -- Mates preserves vertical evaluation and generator unitors match in `Co (Adj B)`.
  erw [verticalEvaluation_mates_map,
    leftAdjointDoubleCategory.verticalEvaluation_map_leftUnitor_hom,
    verticalEvaluation_map_leftUnitor_hom]

/-- Taking mates sends the vertical right-unitor cell of `L(B)` to that of `R(B)`. -/
theorem mates_map_verticalRightUnitor_hom {a b : B} (F : Adj.Hom a b) :
    (matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).map
          (@CategoryTheory.Bicategory.rightUnitor
            (leftAdjointDoubleCategory.verticalRepresentation B).GeneratorBicategory
            _ ⟨a⟩ ⟨b⟩ F).hom).cell =
      (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
        (@CategoryTheory.Bicategory.rightUnitor
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell := by
  apply congrArg HorizontalGlobular.Hom.cell
  apply (verticalEvaluation B a b).map_injective
  -- Mates preserves vertical evaluation and generator unitors match in `Co (Adj B)`.
  erw [verticalEvaluation_mates_map,
    leftAdjointDoubleCategory.verticalEvaluation_map_rightUnitor_hom,
    verticalEvaluation_map_rightUnitor_hom]

/-- The vertical left-unitor cell of `R(B)` evaluates to the right unitor of `F.r` flanked
by the vertical globular unitors. -/
theorem verticalLeftUnitor_hom_cell {a b : B} (F : Adj.Hom a b) :
    (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
        (@CategoryTheory.Bicategory.leftUnitor
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell =
      (ρ_ (𝟙 (⟨a⟩ : Adj B) ≫ F : (⟨a⟩ : Adj B) ⟶ ⟨b⟩).r).hom ≫
        (ρ_ F.r).hom ≫ (λ_ F.r).inv := by
  have hc := verticalGlobular_cell
    (@CategoryTheory.Bicategory.leftUnitor
      (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom.hom
  -- Unfold the generator induction endpoints when substituting the evaluated left unitor.
  erw [verticalEvaluation_map_leftUnitor_hom, Co.unop_leftUnitor_hom, Adj.leftUnitor_inv_τr] at hc
  exact hc

/-- The vertical right-unitor cell of `R(B)` evaluates to the left unitor of `F.r` flanked
by the vertical globular unitors. -/
theorem verticalRightUnitor_hom_cell {a b : B} (F : Adj.Hom a b) :
    (((rightAdjointDoubleCategory B).transpose.singletonFunctor a b).map
        (@CategoryTheory.Bicategory.rightUnitor
          (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom).cell =
      (ρ_ (F ≫ 𝟙 (⟨b⟩ : Adj B) : (⟨a⟩ : Adj B) ⟶ ⟨b⟩).r).hom ≫
        (λ_ F.r).hom ≫ (λ_ F.r).inv := by
  have hc := verticalGlobular_cell
    (@CategoryTheory.Bicategory.rightUnitor
      (verticalRepresentation B).GeneratorBicategory _ ⟨a⟩ ⟨b⟩ F).hom.hom
  -- Unfold the generator induction endpoints when substituting the evaluated right unitor.
  erw [verticalEvaluation_map_rightUnitor_hom, Co.unop_rightUnitor_hom,
    Adj.rightUnitor_inv_τr] at hc
  exact hc

end TauCeti.Bicategory.rightAdjointDoubleCategory
