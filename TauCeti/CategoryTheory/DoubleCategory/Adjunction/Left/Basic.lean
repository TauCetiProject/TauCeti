/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Comap
public import TauCeti.CategoryTheory.DoubleCategory.Quintet.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.Basic
public import TauCeti.CategoryTheory.Bicategory.Path.Strict
public import TauCeti.CategoryTheory.Bicategory.Adj.Path
import TauCeti.CategoryTheory.Bicategory.Path.Functor
import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor

/-!
# Left-adjoint squares with path boundaries

Horizontal generators are the arrows of a bicategory and vertical generators are fully
specified adjunctions, oriented along their left adjoints. Mapping each vertical generator
to its left adjoint gives a functor on paths. Pulling back the quintet double category of
the strict path bicategory along this functor supplies both square pastings and all strict
double-category laws, while retaining the genuine 2-cells of the original bicategory.

The cell equivalence identifies a square with a 2-cell `S ≫ F₂ ⟶ F₁ ≫ T`, where horizontal
paths evaluate to `S,T` and vertical paths evaluate to specified adjunctions with left
adjoints `F₁,F₂`. No strictness of the original bicategory is assumed.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), Proposition 2.2. Here vertical generators
  point along left adjoints; Kelly–Street's displayed vertical arrows point along right adjoints.
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B]

/-- The implicit double category of left-adjoint squares. Its cells are quintet cells in the
strict path bicategory, pulled back along the left-adjoint map on vertical paths. Its body is
exposed so that the path boundary indices compute. -/
@[expose]
def leftAdjointDoubleCategory :
    ImplicitDoubleCategory.{w} B inferInstance (adjunctionQuiver B) :=
  (StrictDoubleCategory.quintet (TauCeti.Bicategory.Paths B)).comap
    (@CategoryTheory.Functor.mk B (pathCategory B inferInstance)
      (TauCeti.Bicategory.Paths B) (StrictBicategory.category (TauCeti.Bicategory.Paths B))
      (fun a ↦ ⟨a⟩) (fun {_ _} p ↦ p) (fun _ ↦ rfl) (fun {_ _ _} _ _ ↦ rfl))
    (fun {_ _} p ↦ p.leftAdjoints) (fun _ ↦ rfl) (fun p q ↦ p.leftAdjoints_comp q)

/-- Map each vertical path to its left-adjoint path, retaining horizontal paths and squares.
This strict double functor identifies both pastings with the usual quintet pastings. -/
@[expose]
def leftAdjointDoubleProjection : StrictDoubleFunctor (leftAdjointDoubleCategory B)
    (StrictDoubleCategory.quintet (TauCeti.Bicategory.Paths B)) :=
  (StrictDoubleCategory.quintet (TauCeti.Bicategory.Paths B)).comapProjection
    (H₁ := pathCategory B inferInstance) (V₁ := pathCategory B (adjunctionQuiver B))
    (@CategoryTheory.Functor.mk B (pathCategory B inferInstance)
      (TauCeti.Bicategory.Paths B) (StrictBicategory.category (TauCeti.Bicategory.Paths B))
      (fun a ↦ ⟨a⟩) (fun {_ _} p ↦ p) (fun _ ↦ rfl) (fun {_ _ _} _ _ ↦ rfl))
    (fun {_ _} p ↦ p.leftAdjoints) (fun _ ↦ rfl) (fun p q ↦ p.leftAdjoints_comp q)

namespace leftAdjointDoubleCategory

variable {B} {a b c d : B}

/-- A square is a genuine 2-cell between the evaluations of its two composite paths.
This is the direct path-bicategory presentation, before splitting their evaluations. -/
def pathCellEquiv (p : Path a b) (q : Path c d)
    (l : @Path B (adjunctionQuiver B) a c) (r : @Path B (adjunctionQuiver B) b d) :
    (leftAdjointDoubleCategory B).Cell p q l r ≃
      ((p.comp r.leftAdjoints).eval ⟶ (l.leftAdjoints.comp q).eval) :=
  StrictDoubleCategory.quintet.cellEquiv (B := TauCeti.Bicategory.Paths B)
    p q l.leftAdjoints r.leftAdjoints

/-- The projection retains the underlying square on its left-adjoint boundary. -/
@[simp]
theorem projection_map {p : Path a b} {q : Path c d}
    {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d}
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (leftAdjointDoubleProjection B).map α = α := (rfl)

@[simp]
theorem projection_obj (a : B) : (leftAdjointDoubleProjection B).obj a = ⟨a⟩ := (rfl)

@[simp]
theorem projection_hMap (p : Path a b) : (leftAdjointDoubleProjection B).hMap p = p := (rfl)

@[simp]
theorem projection_vMap (p : @Path B (adjunctionQuiver B) a b) :
    (leftAdjointDoubleProjection B).vMap p = p.leftAdjoints := (rfl)

/-- Evaluating a path square agrees with evaluating its projected quintet square. -/
theorem pathCellEquiv_apply (p : Path a b) (q : Path c d)
    (l : @Path B (adjunctionQuiver B) a c) (r : @Path B (adjunctionQuiver B) b d)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    pathCellEquiv p q l r α =
      StrictDoubleCategory.quintet.cellEquiv (B := Paths B) p q l.leftAdjoints r.leftAdjoints
        ((leftAdjointDoubleProjection B).map α) := (rfl)

/-- Split the composite path boundaries of a path-bicategory 2-cell and identify its evaluated
vertical boundaries along equalities `l.eval = L` and `r.eval = R`. -/
def cellTransportEquiv (p : Path a b) (q : Path c d) {l : Path a c} {r : Path b d}
    {L : a ⟶ c} {R : b ⟶ d} (hl : l.eval = L) (hr : r.eval = R) :
    ((p.comp r).eval ⟶ (l.comp q).eval) ≃ (p.eval ≫ R ⟶ L ≫ q.eval) :=
  Iso.homCongr
    (Path.evalComp p r ≪≫ eqToIso (congrArg (fun x ↦ p.eval ≫ x) hr))
    (Path.evalComp l q ≪≫ eqToIso (congrArg (fun x ↦ x ≫ q.eval) hl))

/-- Explicit formula for `cellTransportEquiv` in terms of path-concatenation comparisons and
vertical boundary transports. -/
theorem cellTransportEquiv_apply (p : Path a b) (q : Path c d) {l : Path a c} {r : Path b d}
    {L : a ⟶ c} {R : b ⟶ d} (hl : l.eval = L) (hr : r.eval = R)
    (α : (p.comp r).eval ⟶ (l.comp q).eval) :
    cellTransportEquiv p q hl hr α =
      eqToHom (congrArg (fun x ↦ p.eval ≫ x) hr).symm ≫
        (Path.evalComp p r).inv ≫ α ≫ (Path.evalComp l q).hom ≫
        eqToHom (congrArg (fun x ↦ x ≫ q.eval) hl) := by
  simp [cellTransportEquiv, Iso.homCongr]

/-- Explicit formula for the inverse of `cellTransportEquiv`, using the opposite
path-concatenation comparisons and vertical boundary transports. -/
theorem cellTransportEquiv_symm_apply (p : Path a b) (q : Path c d) {l : Path a c} {r : Path b d}
    {L : a ⟶ c} {R : b ⟶ d} (hl : l.eval = L) (hr : r.eval = R)
    (α : p.eval ≫ R ⟶ L ≫ q.eval) :
    (cellTransportEquiv p q hl hr).symm α =
      (Path.evalComp p r).hom ≫
        eqToHom (congrArg (fun x ↦ p.eval ≫ x) hr) ≫ α ≫
        eqToHom (congrArg (fun x ↦ x ≫ q.eval) hl).symm ≫
        (Path.evalComp l q).inv := by
  simp [cellTransportEquiv, Iso.homCongr]

/-- With reflexive vertical boundary identifications, `cellTransportEquiv` conjugates by the
path-concatenation comparisons alone. -/
@[simp]
theorem cellTransportEquiv_rfl {p : Path a b} {q : Path c d} {l : Path a c} {r : Path b d}
    (α : (p.comp r).eval ⟶ (l.comp q).eval) :
    cellTransportEquiv p q (rfl : l.eval = l.eval) (rfl : r.eval = r.eval) α =
      (Path.evalComp p r).inv ≫ α ≫ (Path.evalComp l q).hom := by
  simp [cellTransportEquiv_apply]

/-- Splitting the composite paths identifies squares with left-adjoint 2-cells in the
original bicategory. Both source and target use the full evaluated vertical adjunctions. -/
def cellEquiv (p : Path a b) (q : Path c d)
    (l : @Path B (adjunctionQuiver B) a c) (r : @Path B (adjunctionQuiver B) b d) :
    (leftAdjointDoubleCategory B).Cell p q l r ≃
      (p.eval ≫ r.evalAdjunction.l ⟶ l.evalAdjunction.l ≫ q.eval) :=
  (pathCellEquiv p q l r).trans
    (cellTransportEquiv p q l.leftAdjoints_eval r.leftAdjoints_eval)

/-- `cellEquiv` acts by applying `cellTransportEquiv` to the underlying path square. -/
theorem cellEquiv_eq_cellTransportEquiv (p : Path a b) (q : Path c d)
    (l : @Path B (adjunctionQuiver B) a c) (r : @Path B (adjunctionQuiver B) b d)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l r α =
      cellTransportEquiv p q l.leftAdjoints_eval r.leftAdjoints_eval
        (pathCellEquiv p q l r α) := by
  simp [cellEquiv]

/-- Evaluating squares with equal path boundaries preserves heterogeneous equality. -/
theorem cellEquiv_congr_heq
    {p p' : Path a b} {q q' : Path c d}
    {l l' : @Path B (adjunctionQuiver B) a c} {r r' : @Path B (adjunctionQuiver B) b d}
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    {x : (leftAdjointDoubleCategory B).Cell p q l r}
    {y : (leftAdjointDoubleCategory B).Cell p' q' l' r'} (hxy : x ≍ y) :
    cellEquiv p q l r x ≍ cellEquiv p' q' l' r' y := by
  subst hp hq hl hr
  cases eq_of_heq hxy
  rfl

/-- The forward square formula inserts the inverse source comparison and the forward target
comparison; equality maps identify evaluated left-adjoint paths with evaluated adjunctions. -/
theorem cellEquiv_apply (p : Path a b) (q : Path c d)
    (l : @Path B (adjunctionQuiver B) a c) (r : @Path B (adjunctionQuiver B) b d)
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    cellEquiv p q l r α =
      eqToHom (congrArg (fun x ↦ p.eval ≫ x) r.leftAdjoints_eval).symm ≫
        (Path.evalComp p r.leftAdjoints).inv ≫ pathCellEquiv p q l r α ≫
        (Path.evalComp l.leftAdjoints q).hom ≫
        eqToHom (congrArg (fun x ↦ x ≫ q.eval) l.leftAdjoints_eval) :=
  cellTransportEquiv_apply p q l.leftAdjoints_eval r.leftAdjoints_eval (pathCellEquiv p q l r α)

/-- Constructing a path square from a left-adjoint 2-cell uses the opposite comparisons. -/
theorem pathCellEquiv_cellEquiv_symm (p : Path a b) (q : Path c d)
    (l : @Path B (adjunctionQuiver B) a c) (r : @Path B (adjunctionQuiver B) b d)
    (α : p.eval ≫ r.evalAdjunction.l ⟶ l.evalAdjunction.l ≫ q.eval) :
    pathCellEquiv p q l r ((cellEquiv p q l r).symm α) =
      (Path.evalComp p r.leftAdjoints).hom ≫
        eqToHom (congrArg (fun x ↦ p.eval ≫ x) r.leftAdjoints_eval) ≫ α ≫
        eqToHom (congrArg (fun x ↦ x ≫ q.eval) l.leftAdjoints_eval).symm ≫
        (Path.evalComp l.leftAdjoints q).inv := by
  simp only [cellEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  exact cellTransportEquiv_symm_apply p q l.leftAdjoints_eval r.leftAdjoints_eval α

/-- On singleton boundaries the square map is the original 2-cell, without coherence factors. -/
@[simp]
theorem cellEquiv_singletons (p : a ⟶ b) (q : c ⟶ d) (l : Adj.Hom a c) (r : Adj.Hom b d)
    (α : (leftAdjointDoubleCategory B).Cell p.toPath q.toPath
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r)) :
    (cellEquiv p.toPath q.toPath _ _ : _ ≃ (p ≫ r.l ⟶ l.l ≫ q)) α =
      pathCellEquiv p.toPath q.toPath _ _ α := by
  -- Singleton paths and adjunctions evaluate definitionally to their generators; normalize
  -- the `leftAdjoints` endpoints via `cellTransportEquiv_rfl` before cancelling comparisons.
  let α' : p ≫ r.l ⟶ l.l ≫ q := pathCellEquiv p.toPath q.toPath _ _ α
  refine (cellEquiv_eq_cellTransportEquiv _ _ _ _ _).trans
    ((cellTransportEquiv_rfl (p := p.toPath) (q := q.toPath) (l := l.l.toPath) (r := r.l.toPath)
      α').trans ?_)
  simp only [Path.evalComp_toPath_toPath, Iso.refl_hom, Iso.refl_inv]
  exact (Category.id_comp (α' ≫ 𝟙 _)).trans (Category.comp_id α')

/-- Horizontal pasting is the usual right-square-first pasting of genuine 2-cells, with
canonical reassociation of the composite paths. -/
@[simp]
theorem pathCellEquiv_hComp {a b c d e f : B} {p : Path a b} {q : Path b c}
    {r : Path d e} {t : Path e f} {l : @Path B (adjunctionQuiver B) a d}
    {m : @Path B (adjunctionQuiver B) b e} {n : @Path B (adjunctionQuiver B) c f}
    (α : (leftAdjointDoubleCategory B).Cell p r l m)
    (β : (leftAdjointDoubleCategory B).Cell q t m n) :
    pathCellEquiv (p.comp q) (r.comp t) l n ((leftAdjointDoubleCategory B).hComp α β) =
      eqToHom (congrArg Path.eval (Path.comp_assoc p q n.leftAdjoints)) ≫
        Path.whiskerLeftEval p (pathCellEquiv q t m n β) ≫
        eqToHom (congrArg Path.eval (Path.comp_assoc p m.leftAdjoints t)).symm ≫
        Path.whiskerRightEval (pathCellEquiv p r l m α) t ≫
        eqToHom (congrArg Path.eval (Path.comp_assoc l.leftAdjoints r t)) := by
  exact StrictDoubleCategory.quintet.cellEquiv_hComp
    (B := TauCeti.Bicategory.Paths B) α β

/-- Vertical pasting is the upper-square-first pasting of genuine 2-cells. The outer equality
maps express that taking left adjoints preserves concatenation of vertical paths. -/
@[simp]
theorem pathCellEquiv_vComp {a b c d e f : B} {p : Path a b} {q : Path c d}
    {r : Path e f} {l : @Path B (adjunctionQuiver B) a c}
    {m : @Path B (adjunctionQuiver B) b d} {n : @Path B (adjunctionQuiver B) c e}
    {t : @Path B (adjunctionQuiver B) d f}
    (α : (leftAdjointDoubleCategory B).Cell p q l m)
    (β : (leftAdjointDoubleCategory B).Cell q r n t) :
    pathCellEquiv p r (@Path.comp B (adjunctionQuiver B) _ _ _ l n)
      (@Path.comp B (adjunctionQuiver B) _ _ _ m t)
      ((leftAdjointDoubleCategory B).vComp α β) =
      eqToHom (congrArg (fun x ↦ (p.comp x).eval) (m.leftAdjoints_comp t)) ≫
        eqToHom (congrArg Path.eval (Path.comp_assoc p m.leftAdjoints t.leftAdjoints)).symm ≫
        Path.whiskerRightEval (pathCellEquiv p q l m α) t.leftAdjoints ≫
        eqToHom (congrArg Path.eval (Path.comp_assoc l.leftAdjoints q t.leftAdjoints)) ≫
        Path.whiskerLeftEval l.leftAdjoints (pathCellEquiv q r n t β) ≫
        eqToHom (congrArg Path.eval (Path.comp_assoc l.leftAdjoints n.leftAdjoints r)).symm ≫
        eqToHom (congrArg (fun x ↦ (x.comp r).eval) (l.leftAdjoints_comp n)).symm := by
  dsimp only [leftAdjointDoubleCategory, StrictDoubleCategory.comap,
    DoubleCategoryStruct.comap, pathCellEquiv]
  erw [StrictDoubleCategory.quintet.cellEquiv_cast,
    StrictDoubleCategory.quintet.cellEquiv_vComp]
  simp only [eqToHom_refl, Bicategory.whiskerLeft_id, Category.comp_id,
    CategoryTheory.Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    TauCeti.Bicategory.Paths.comp₂_def, TauCeti.Bicategory.Paths.eqToHom_def,
    TauCeti.Bicategory.Paths.whiskerLeft_def, TauCeti.Bicategory.Paths.whiskerRight_def]
  erw [Path.whiskerLeftEval_eqToHom, Path.eqToHom_whiskerRightEval,
    Path.eqToHom_whiskerRightEval]
  · simp only [Category.assoc, eqToHom_refl]
    erw [Category.id_comp]
    rfl
  · exact (l.leftAdjoints_comp n).symm
  · rfl
  · exact m.leftAdjoints_comp t

/-- The horizontal identity square has exactly the left and inverse right unitors of the
evaluated left adjoint, including when the vertical path is empty. -/
theorem cellEquiv_hId (l : @Path B (adjunctionQuiver B) a b) :
    cellEquiv Path.nil Path.nil l l ((leftAdjointDoubleCategory B).hId l) =
      (λ_ l.evalAdjunction.l).hom ≫ (ρ_ l.evalAdjunction.l).inv := by
  rw [cellEquiv_apply]
  -- The strict path identity is an equality map; the evaluation comparisons supply the unitors.
  dsimp only [leftAdjointDoubleCategory, StrictDoubleCategory.comap,
    DoubleCategoryStruct.comap, pathCellEquiv]
  erw [DoubleCategoryStruct.Cell.cast_rfl,
    StrictDoubleCategory.quintet.cellEquiv_hId]
  rw [CategoryTheory.Bicategory.Strict.leftUnitor_eqToIso,
    CategoryTheory.Bicategory.Strict.rightUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, TauCeti.Bicategory.Paths.comp₂_def,
    TauCeti.Bicategory.Paths.eqToHom_def]
  simp only [Path.evalComp_nil, Iso.symm_hom, Path.nil_evalComp_inv]
  -- Abstract the evaluated endpoints before eliminating equalities: they occur inside
  -- path evaluation, so dependent elimination on the original equality cannot substitute them.
  have transport (f g k : a ⟶ b) (h : f = g)
      (h₁ : 𝟙 a ≫ g = 𝟙 a ≫ f) (h₂ : f = k) (h₃ : k = f)
      (h₄ : f ≫ 𝟙 b = g ≫ 𝟙 b) :
      eqToHom h₁ ≫ ((λ_ f).hom ≫ eqToHom h₂) ≫ eqToHom h₃ ≫
        (ρ_ f).inv ≫ eqToHom h₄ = (λ_ g).hom ≫ (ρ_ g).inv := by
    subst h h₂
    simp
  erw [eqToHom_trans]
  exact transport _ _ _ l.leftAdjoints_eval _ _ _ _

/-- The vertical identity square uses the right and inverse left unitors of the evaluated
horizontal path. The vertical boundaries are empty paths, not singleton identities. -/
@[simp]
theorem cellEquiv_vId (p : Path a b) :
    cellEquiv p p (@Path.nil B (adjunctionQuiver B) a)
      (@Path.nil B (adjunctionQuiver B) b) ((leftAdjointDoubleCategory B).vId p) =
      (ρ_ p.eval).hom ≫ (λ_ p.eval).inv := by
  rw [cellEquiv_apply]
  dsimp only [leftAdjointDoubleCategory, StrictDoubleCategory.comap,
    DoubleCategoryStruct.comap, pathCellEquiv]
  erw [DoubleCategoryStruct.Cell.cast_rfl,
    StrictDoubleCategory.quintet.cellEquiv_vId]
  rw [CategoryTheory.Bicategory.Strict.leftUnitor_eqToIso,
    CategoryTheory.Bicategory.Strict.rightUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, TauCeti.Bicategory.Paths.comp₂_def,
    TauCeti.Bicategory.Paths.eqToHom_def]
  erw [Path.evalComp_nil, Path.nil_evalComp_hom]
  -- Make the wrapped empty-path endpoints and strict path unitors explicit; hidden path
  -- category instances otherwise prevent `simp only` from normalizing the dependent transports.
  change 𝟙 (p.eval ≫ 𝟙 b) ≫ (ρ_ p.eval).hom ≫
    (𝟙 p.eval ≫ eqToHom (congrArg Path.eval (Path.nil_comp p)).symm) ≫
    (eqToHom (congrArg Path.eval (Path.nil_comp p)) ≫ (λ_ p.eval).inv) ≫
    𝟙 (𝟙 a ≫ p.eval) = _
  simp only [Category.id_comp, Category.comp_id, eqToHom_trans_assoc, eqToHom_refl]

/-- Horizontal path pasting evaluates to the usual pasting of left-adjoint squares,
with the concatenation comparisons on the two horizontal boundaries. -/
theorem cellEquiv_hComp {a b c d e f : B} {p : Path a b} {q : Path b c}
    {r : Path d e} {t : Path e f} {l : @Path B (adjunctionQuiver B) a d}
    {m : @Path B (adjunctionQuiver B) b e} {n : @Path B (adjunctionQuiver B) c f}
    (α : (leftAdjointDoubleCategory B).Cell p r l m)
    (β : (leftAdjointDoubleCategory B).Cell q t m n) :
    cellEquiv (p.comp q) (r.comp t) l n ((leftAdjointDoubleCategory B).hComp α β) =
      (Path.evalComp p q).hom ▷ n.evalAdjunction.l ≫
        leftAdjointSquare.vcomp (cellEquiv p r l m α) (cellEquiv q t m n β) ≫
          l.evalAdjunction.l ◁ (Path.evalComp r t).inv := by
  have haux (L : a ⟶ d) (M : b ⟶ e) (N : c ⟶ f)
      (hl : l.leftAdjoints.eval = L) (hm : m.leftAdjoints.eval = M)
      (hn : n.leftAdjoints.eval = N)
      (α' : @Quiver.Hom ((⟨a⟩ : Paths B) ⟶ ⟨e⟩) _
        (p.comp m.leftAdjoints) (l.leftAdjoints.comp r))
      (β' : @Quiver.Hom ((⟨b⟩ : Paths B) ⟶ ⟨f⟩) _
        (q.comp n.leftAdjoints) (m.leftAdjoints.comp t)) :
      cellTransportEquiv (p.comp q) (r.comp t) hl hn
        ((Paths.evaluation B).map₂ (leftAdjointSquare.vcomp (B := Paths B) α' β')) =
      (Path.evalComp p q).hom ▷ N ≫
        leftAdjointSquare.vcomp
          (cellTransportEquiv p r hl hm α')
          (cellTransportEquiv q t hm hn β') ≫
        L ◁ (Path.evalComp r t).inv := by
    subst hl hm hn
    rw [cellTransportEquiv_rfl, cellTransportEquiv_rfl, cellTransportEquiv_rfl,
      (Paths.evaluation B).map₂_leftAdjointSquare_vcomp α' β']
    dsimp only [Paths.evaluation]
    simp only [Paths.comp_def, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hmap : pathCellEquiv (p.comp q) (r.comp t) l n ((leftAdjointDoubleCategory B).hComp α β) =
      (Paths.evaluation B).map₂ (leftAdjointSquare.vcomp (B := Paths B)
        (pathCellEquiv p r l m α) (pathCellEquiv q t m n β)) := by
    rw [pathCellEquiv_hComp]
    simp only [leftAdjointSquare.vcomp, Paths.evaluation_map₂,
      CategoryTheory.Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Paths.comp₂_def, Paths.eqToHom_def, Paths.whiskerLeft_def, Paths.whiskerRight_def]
  rw [cellEquiv_eq_cellTransportEquiv, cellEquiv_eq_cellTransportEquiv,
    cellEquiv_eq_cellTransportEquiv, hmap]
  exact haux _ _ _ l.leftAdjoints_eval m.leftAdjoints_eval n.leftAdjoints_eval _ _

end leftAdjointDoubleCategory

end TauCeti.Bicategory
