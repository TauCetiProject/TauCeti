/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adj.Strict
public import TauCeti.CategoryTheory.Bicategory.Adj.Hom
public import TauCeti.CategoryTheory.Bicategory.Adj.Mate
public import TauCeti.CategoryTheory.Bicategory.Path.Eval

/-!
# Evaluation of paths of specified adjunctions

Vertical boundaries of adjunction squares are paths of specified adjunctions, oriented along
left adjoints. Their evaluation retains the adjoints, units and counits. Concatenation is
preserved by an isomorphism in Mathlib's bicategory of adjunctions, so its left and right
components are conjugate and the right component reverses direction. Taking left adjoints also
gives a path of ambient arrows; its evaluation is the left adjoint of the evaluated specified
adjunction.

Taking mates commutes with the resulting pasting on concatenated boundaries. For vertical
boundaries the full specified-adjunction comparison changes the two adjoints in opposite
directions; for horizontal boundaries the evaluation comparison changes the two horizontal
composites. Neither formula requires a strict ambient bicategory.

We use the original objects and an explicitly supplied generating quiver. No second quiver
instance is installed on the ambient bicategory. Evaluation and its comparisons reuse path
evaluation in `CategoryTheory.Bicategory.Adj`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
* Mathlib's `CategoryTheory.Bicategory.Adj`, by Joël Riou.
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory

/-- The quiver of specified adjunctions, on the original objects and oriented along left
adjoints. This is supplied explicitly, independently of the quiver of ambient 1-cells. -/
abbrev adjunctionQuiver (B : Type u) [Bicategory.{w, v} B] : Quiver.{max w v} B where
  Hom a b := CategoryTheory.Bicategory.Adj.Hom a b

/-- Include adjunction generators on the original objects into the bicategory of adjunctions. -/
abbrev adjunctionInclusion {B : Type u} [Bicategory.{w, v} B] :
    @Prefunctor B (adjunctionQuiver B) (CategoryTheory.Bicategory.Adj B) inferInstance :=
  @Prefunctor.mk B (adjunctionQuiver B) (CategoryTheory.Bicategory.Adj B) inferInstance
    (fun a ↦ ⟨a⟩) (fun {_ _} f ↦ f)

end TauCeti.Bicategory

namespace Quiver.Path

open CategoryTheory CategoryTheory.Bicategory TauCeti.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}

/-- The path of left adjoints underlying a path of specified adjunctions.
The body is exposed because these paths index cells in double categories. -/
@[expose]
def leftAdjoints (p : @Path B (adjunctionQuiver B) a b) : Path a b :=
  @Prefunctor.mapPath B (adjunctionQuiver B) B inferInstance
    (@Prefunctor.mk B (adjunctionQuiver B) B inferInstance id (fun {_ _} f ↦ f.l)) _ _ p

@[simp]
theorem leftAdjoints_nil (a : B) : (@nil B (adjunctionQuiver B) a).leftAdjoints = nil := (rfl)

@[simp]
theorem leftAdjoints_cons (p : @Path B (adjunctionQuiver B) a b) (f : Adj.Hom b c) :
    (@cons B (adjunctionQuiver B) _ _ _ p f).leftAdjoints = p.leftAdjoints.cons f.l := (rfl)

@[simp]
theorem leftAdjoints_toPath (f : Adj.Hom a b) :
    (@Quiver.Hom.toPath B (adjunctionQuiver B) a b f).leftAdjoints = f.l.toPath := (rfl)

/-- Taking left adjoints respects strict concatenation of paths. -/
@[simp]
theorem leftAdjoints_comp (p : @Path B (adjunctionQuiver B) a b)
    (q : @Path B (adjunctionQuiver B) b c) :
    (@comp B (adjunctionQuiver B) _ _ _ p q).leftAdjoints =
      p.leftAdjoints.comp q.leftAdjoints :=
  @Prefunctor.mapPath_comp B (adjunctionQuiver B) B inferInstance _ _ _ p _ q

/-- Evaluate a vertical path as a fully specified adjunction. Empty paths give identity
adjunctions, singletons are unchanged, and longer paths compose from the left. The body is
exposed and reducible during elaboration because boundary formulas depend on the evaluated
left and right adjoints. -/
@[expose, implicit_reducible]
def evalAdjunction (p : @Path B (adjunctionQuiver B) a b) : (⟨a⟩ : Adj B) ⟶ ⟨b⟩ :=
  (@Prefunctor.mapPath B (adjunctionQuiver B) (Adj B) inferInstance
    adjunctionInclusion _ _ p).eval

@[simp]
theorem evalAdjunction_nil (a : B) :
    (@nil B (adjunctionQuiver B) a).evalAdjunction =
      Adj.Hom.mk (Adjunction.id a) := (rfl)

@[simp]
theorem evalAdjunction_cons_nil (f : Adj.Hom a b) :
    (@cons B (adjunctionQuiver B) _ _ _ (@nil B (adjunctionQuiver B) a) f).evalAdjunction =
      f := (rfl)

@[simp]
theorem evalAdjunction_toPath (f : Adj.Hom a b) :
    (@Quiver.Hom.toPath B (adjunctionQuiver B) a b f).evalAdjunction = f := (rfl)

/-- Appending to a nonempty path composes the full specified adjunctions. In particular the
right adjoint of the last generator comes first in the resulting composite. -/
@[simp]
theorem evalAdjunction_cons_cons (p : @Path B (adjunctionQuiver B) a b)
    (f : Adj.Hom b c) (g : Adj.Hom c d) :
    (@cons B (adjunctionQuiver B) _ _ _
      (@cons B (adjunctionQuiver B) _ _ _ p f) g).evalAdjunction =
      Adj.Hom.mk ((@cons B (adjunctionQuiver B) _ _ _ p f).evalAdjunction.adj.comp g.adj) := (rfl)

/-- Evaluating the concatenation of two singleton adjunction paths composes the specified
adjunctions. -/
-- Not `@[simp]`: `Quiver.Path.comp_toPath_eq_cons` simplifies the left-hand side.
theorem evalAdjunction_toPath_comp_toPath (f : Adj.Hom a b) (g : Adj.Hom b c) :
    (@comp B (adjunctionQuiver B) _ _ _
      (@Quiver.Hom.toPath B (adjunctionQuiver B) a b f)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) b c g)).evalAdjunction =
      (f : (⟨a⟩ : Adj B) ⟶ ⟨b⟩) ≫ g := (rfl)

/-- Evaluating the binary path `[f, g]` of specified adjunctions gives left adjoint
`f.l ≫ g.l` and right adjoint `g.r ≫ f.r`, in that order. -/
example (f : Adj.Hom a b) (g : Adj.Hom b c) :
    (@comp B (adjunctionQuiver B) _ _ _
        (@Quiver.Hom.toPath B (adjunctionQuiver B) a b f)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) b c g)).evalAdjunction.l = f.l ≫ g.l ∧
      (@comp B (adjunctionQuiver B) _ _ _
        (@Quiver.Hom.toPath B (adjunctionQuiver B) a b f)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) b c g)).evalAdjunction.r = g.r ≫ f.r :=
  ⟨rfl, rfl⟩

/-- In a strict bicategory, composing specified adjunction edges agrees with path
evaluation, including the full unit and counit data. -/
theorem composePath_eq_evalAdjunction [Bicategory.Strict B]
    (p : @Path B (adjunctionQuiver B) a b) :
    @composePath B (adjunctionCategory B) _ _ p = p.evalAdjunction := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    cases p with
    | nil => exact Adj.id_comp f
    | cons p g =>
      -- The explicit edge category uses composition in the bicategory of adjunctions.
      change (@composePath B (adjunctionCategory B) _ _
        (@Path.cons B (adjunctionQuiver B) _ _ _ p g) ≫ f : (⟨a⟩ : Adj B) ⟶ _) = _
      rw [ih]
      rfl

/-- Evaluation of the left-adjoint path is the left adjoint of the evaluated specified
adjunction. The singleton case retains the original adjunction without composing an identity. -/
@[simp]
theorem leftAdjoints_eval (p : @Path B (adjunctionQuiver B) a b) :
    p.leftAdjoints.eval = p.evalAdjunction.l := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    cases p with
    | nil => rfl
    | cons p g =>
      -- Both evaluations compose after the first generator; reduce only that recursion.
      dsimp only [leftAdjoints, Prefunctor.mapPath, eval, evalAdjunction,
        adjunctionInclusion, Adj.comp_l] at ih ⊢
      rw [ih]

/-- The comparison for concatenation is an isomorphism of specified adjunctions, hence
includes the conjugacy relation between its left and right components. -/
def evalAdjunctionComp (p : @Path B (adjunctionQuiver B) a b)
    (q : @Path B (adjunctionQuiver B) b c) :
    (@comp B (adjunctionQuiver B) _ _ _ p q).evalAdjunction ≅
      (p.evalAdjunction ≫ q.evalAdjunction : (⟨a⟩ : Adj B) ⟶ ⟨c⟩) :=
  eqToIso (congrArg eval (@Prefunctor.mapPath_comp B (adjunctionQuiver B) (Adj B) inferInstance
    adjunctionInclusion _ _ p _ q)) ≪≫
    evalComp (@Prefunctor.mapPath B (adjunctionQuiver B) (Adj B) inferInstance
    adjunctionInclusion _ _ p) (@Prefunctor.mapPath B (adjunctionQuiver B) (Adj B) inferInstance
    adjunctionInclusion _ _ q)

/-- Concatenation with an empty right path uses the inverse right unitor in the bicategory
of adjunctions. Its right-adjoint component therefore uses the left unitor. -/
@[simp]
theorem evalAdjunctionComp_nil (p : @Path B (adjunctionQuiver B) a b) :
    evalAdjunctionComp p (@nil B (adjunctionQuiver B) b) =
      (ρ_ p.evalAdjunction).symm := by
  dsimp only [evalAdjunctionComp]
  erw [eqToIso_refl, Iso.refl_trans]
  simp only [Prefunctor.mapPath_nil, evalComp_nil]
  rfl

/-- Concatenation with an empty left path uses the inverse left unitor, after transporting
along the path left-identity equality. -/
@[simp]
theorem nil_evalAdjunctionComp (p : @Path B (adjunctionQuiver B) a b) :
    evalAdjunctionComp (@nil B (adjunctionQuiver B) a) p =
      eqToIso (congrArg evalAdjunction (@nil_comp B (adjunctionQuiver B) _ _ p)) ≪≫
        (λ_ p.evalAdjunction).symm := by
  apply Iso.ext
  dsimp only [evalAdjunctionComp]
  -- Reduce the mapped empty path before rewriting the comparison in Adj B.
  erw [Iso.trans_hom, nil_evalComp_hom]
  erw [← Category.assoc, eqToIso.hom, eqToHom_trans]
  rfl

/-- Appending one generator to a nonempty path needs no comparison: evaluation already
composes from the left. This includes the comparison for two singleton paths. -/
@[simp]
theorem evalAdjunctionComp_cons_toPath (p : @Path B (adjunctionQuiver B) a b)
    (f : Adj.Hom b c) (g : Adj.Hom c d) :
    evalAdjunctionComp (@cons B (adjunctionQuiver B) _ _ _ p f)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) c d g) = Iso.refl _ := by
  dsimp only [evalAdjunctionComp]
  erw [eqToIso_refl, Iso.refl_trans, evalComp_toPath, evalCons_cons]
  rfl

/-- Concatenating two singleton adjunction paths needs no comparison isomorphism. -/
@[simp]
theorem evalAdjunctionComp_toPath_toPath (f : Adj.Hom a b) (g : Adj.Hom b c) :
    evalAdjunctionComp
      (@Quiver.Hom.toPath B (adjunctionQuiver B) a b f)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) b c g) = Iso.refl _ :=
  evalAdjunctionComp_cons_toPath (@nil B (adjunctionQuiver B) a) f g

/-- The specified unit of an evaluated concatenation is the composite unit transported
along both adjoint comparisons. -/
theorem evalAdjunctionComp_unit (p : @Path B (adjunctionQuiver B) a b)
    (q : @Path B (adjunctionQuiver B) b c) :
    (@comp B (adjunctionQuiver B) _ _ _ p q).evalAdjunction.adj.unit =
      (p.evalAdjunction.adj.comp q.evalAdjunction.adj).unit ≫
        (p.evalAdjunction.l ≫ q.evalAdjunction.l) ◁ (Adj.rIso (evalAdjunctionComp p q)).inv ≫
          (Adj.lIso (evalAdjunctionComp p q)).inv ▷
            (@comp B (adjunctionQuiver B) _ _ _ p q).evalAdjunction.r := by
  have h := (evalAdjunctionComp p q).hom.unit
  simp only [Adj.comp_adj, Adj.comp_l] at h
  dsimp only [Adj.lIso, Adj.rIso]
  rw [← Category.assoc, ← h]
  have he := congrArg Adj.Hom₂.τl (Iso.hom_inv_id (evalAdjunctionComp p q))
  simp only [Adj.comp_τl, Adj.id_τl] at he
  rw [Category.assoc, ← comp_whiskerRight, he]
  simp

/-- The specified counit of an evaluated concatenation is the composite counit transported
along both adjoint comparisons, with the right adjoints in reverse order. -/
theorem evalAdjunctionComp_counit (p : @Path B (adjunctionQuiver B) a b)
    (q : @Path B (adjunctionQuiver B) b c) :
    (@comp B (adjunctionQuiver B) _ _ _ p q).evalAdjunction.adj.counit =
      (Adj.rIso (evalAdjunctionComp p q)).hom ▷
          (@comp B (adjunctionQuiver B) _ _ _ p q).evalAdjunction.l ≫
        (q.evalAdjunction.r ≫ p.evalAdjunction.r) ◁ (Adj.lIso (evalAdjunctionComp p q)).hom ≫
          (p.evalAdjunction.adj.comp q.evalAdjunction.adj).counit := by
  have h := (evalAdjunctionComp p q).hom.counit
  simp only [Adj.comp_adj, Adj.comp_r] at h
  dsimp only [Adj.lIso, Adj.rIso]
  rw [← h]
  have he := congrArg Adj.Hom₂.τr (Iso.hom_inv_id (evalAdjunctionComp p q))
  simp only [Adj.comp_τr, Adj.id_τr] at he
  rw [← Category.assoc, ← comp_whiskerRight, he]
  simp

/-- Reassociation of three vertical paths commutes with their specified-adjunction
comparisons. Thus both the left and the reversed right components are coherent. -/
theorem evalAdjunctionComp_assoc_hom (p : @Path B (adjunctionQuiver B) a b)
    (q : @Path B (adjunctionQuiver B) b c) (r : @Path B (adjunctionQuiver B) c d) :
    eqToHom (congrArg evalAdjunction (@comp_assoc B (adjunctionQuiver B) _ _ _ _ p q r)) ≫
        (evalAdjunctionComp p (@comp B (adjunctionQuiver B) _ _ _ q r)).hom ≫
          p.evalAdjunction ◁ (evalAdjunctionComp q r).hom =
      (evalAdjunctionComp (@comp B (adjunctionQuiver B) _ _ _ p q) r).hom ≫
        (evalAdjunctionComp p q).hom ▷ r.evalAdjunction ≫
          (α_ p.evalAdjunction q.evalAdjunction r.evalAdjunction).hom := by
  dsimp only [evalAdjunctionComp, evalAdjunction]
  simp only [Iso.trans_hom, eqToIso.hom]
  -- Abstract the equality proofs before changing their path endpoints.
  generalize_proofs
  generalize hL : @Prefunctor.mapPath B (adjunctionQuiver B) (Adj B) inferInstance
    adjunctionInclusion _ _ (@comp B (adjunctionQuiver B) _ _ _
      (@comp B (adjunctionQuiver B) _ _ _ p q) r) = pqr at *
  have eL : pqr = _ := hL.symm.trans
    (@Prefunctor.mapPath_comp B (adjunctionQuiver B) (Adj B) inferInstance
      adjunctionInclusion _ _ (@comp B (adjunctionQuiver B) _ _ _ p q) _ r)
  rw [@Prefunctor.mapPath_comp B (adjunctionQuiver B) (Adj B) inferInstance
    adjunctionInclusion] at eL
  clear hL
  subst pqr
  generalize hR : @Prefunctor.mapPath B (adjunctionQuiver B) (Adj B) inferInstance
    adjunctionInclusion _ _ (@comp B (adjunctionQuiver B) _ _ _ p
      (@comp B (adjunctionQuiver B) _ _ _ q r)) = pqr at *
  have eR : pqr = _ := hR.symm.trans
    (@Prefunctor.mapPath_comp B (adjunctionQuiver B) (Adj B) inferInstance
      adjunctionInclusion _ _ p _ (@comp B (adjunctionQuiver B) _ _ _ q r))
  rw [@Prefunctor.mapPath_comp B (adjunctionQuiver B) (Adj B) inferInstance
    adjunctionInclusion] at eR
  clear hR
  subst pqr
  generalize hPQ : @Prefunctor.mapPath B (adjunctionQuiver B) (Adj B) inferInstance
    adjunctionInclusion _ _ (@comp B (adjunctionQuiver B) _ _ _ p q) = pq at *
  have ePQ := hPQ.symm.trans
    (@Prefunctor.mapPath_comp B (adjunctionQuiver B) (Adj B) inferInstance
      adjunctionInclusion _ _ p _ q)
  clear hPQ
  subst pq
  generalize hQR : @Prefunctor.mapPath B (adjunctionQuiver B) (Adj B) inferInstance
    adjunctionInclusion _ _ (@comp B (adjunctionQuiver B) _ _ _ q r) = qr at *
  have eQR := hQR.symm.trans
    (@Prefunctor.mapPath_comp B (adjunctionQuiver B) (Adj B) inferInstance
      adjunctionInclusion _ _ q _ r)
  clear hQR
  subst qr
  simpa only [eqToHom_refl, Category.id_comp, whiskerLeft_id, id_whiskerRight,
    Category.comp_id] using
    (evalComp_assoc_hom
      (@Prefunctor.mapPath B (adjunctionQuiver B) (Adj B) inferInstance
        adjunctionInclusion _ _ p)
      (@Prefunctor.mapPath B (adjunctionQuiver B) (Adj B) inferInstance
        adjunctionInclusion _ _ q)
      (@Prefunctor.mapPath B (adjunctionQuiver B) (Adj B) inferInstance
        adjunctionInclusion _ _ r)).symm

/-- Comparing a singleton with a two-generator path gives the adjunction associator. -/
@[simp]
theorem evalAdjunctionComp_toPath_cons_toPath {a b c d : B}
    (F₁ : Adj.Hom a b) (F₂ : Adj.Hom b c) (F₃ : Adj.Hom c d) :
    Path.evalAdjunctionComp
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₁)
      (@Path.cons B (adjunctionQuiver B) _ _ _
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ F₂) F₃) =
      @CategoryTheory.Bicategory.associator (Adj B) _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F₁ F₂ F₃ := by
  dsimp only [evalAdjunctionComp]
  erw [eqToIso_refl, Iso.refl_trans, evalComp_cons_toPath_cons]
  -- The singleton path evaluation computes to F₁ definitionally in Adj B.
  rfl

section LeftComponent

variable {a b c : Adj B}

-- This auxiliary projection has computational object endpoints. Heterogeneous
-- equalities are confined to the induction; the public comparison uses explicit transports.
private abbrev leftPath (p : Path a b) : Path a.obj b.obj :=
  (⟨Adj.obj, fun f ↦ f.l⟩ : Prefunctor (Adj B) B).mapPath p

private theorem leftPath_eval (p : Path a b) : (leftPath p).eval = p.eval.l := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    cases p with
    | nil => rfl
    | cons p g =>
      dsimp only [leftPath, Prefunctor.mapPath, eval, Adj.comp_l] at ih ⊢
      rw [ih]

private theorem leftPath_evalCons (p : Path a b) (f : b ⟶ c) :
    ((evalCons p f).hom.τl) ≍ (evalCons (leftPath p) f.l).hom := by
  cases p with
  | nil =>
    simp only [leftPath, Prefunctor.mapPath, evalCons_nil_hom,
      Adj.leftUnitor_inv_τl]
    rfl
  | cons p g =>
    simp only [leftPath, Prefunctor.mapPath, evalCons_cons,
      Adj.id_τl, Iso.refl_hom]
    have h := leftPath_eval (p.cons g)
    dsimp only [leftPath] at h
    congr 1
    simpa only [eval_cons_cons, Adj.comp_l, Prefunctor.mapPath] using
      congrArg (fun x ↦ x ≫ f.l) h.symm

private theorem leftPath_evalCons_inv (p : Path a b) (f : b ⟶ c) :
    ((evalCons p f).inv.τl) ≍ (evalCons (leftPath p) f.l).inv := by
  cases p with
  | nil =>
    simp only [leftPath, Prefunctor.mapPath, evalCons_nil_inv,
      Adj.leftUnitor_hom_τl]
    rfl
  | cons p g =>
    simp only [leftPath, Prefunctor.mapPath, evalCons_cons,
      Adj.id_τl, Iso.refl_inv]
    have h := leftPath_eval (p.cons g)
    dsimp only [leftPath] at h
    congr 1
    simpa only [eval_cons_cons, Adj.comp_l, Prefunctor.mapPath] using
      congrArg (fun x ↦ x ≫ f.l) h.symm

private theorem leftPath_evalComp (p : Path a b) (q : Path b c) :
    (evalComp p q).hom.τl ≍ (evalComp (leftPath p) (leftPath q)).hom := by
  induction q with
  | nil =>
    simp only [evalComp_nil, Iso.symm_hom, Adj.rightUnitor_inv_τl]
    dsimp only [leftPath, Prefunctor.mapPath]
    simp only [evalComp_nil, Iso.symm_hom]
    have h := leftPath_eval p
    dsimp only [leftPath] at h
    exact h.symm ▸ HEq.rfl
  | cons q f ih =>
    dsimp only [leftPath, Prefunctor.mapPath] at *
    simp only [evalComp_cons, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom, Adj.comp_τl,
      Adj.whiskerRight_τl, Adj.whiskerLeft_τl, Adj.associator_hom_τl]
    have hp := leftPath_eval p
    have hq := leftPath_eval q
    have hpq := leftPath_eval (p.comp q)
    have hc := leftPath_evalCons (p.comp q) f
    have hd := leftPath_evalCons_inv q f
    have hm := (⟨Adj.obj, fun f ↦ f.l⟩ : Prefunctor (Adj B) B).mapPath_comp p q
    dsimp only [leftPath] at hp hq hpq hc hd
    rw [hm] at hc
    have hpqf := leftPath_eval ((p.comp q).cons f)
    have hqf := leftPath_eval (q.cons f)
    dsimp only [leftPath, Prefunctor.mapPath] at hpqf hqf
    simp only [hm] at hpqf hpq
    congr 3 <;> (try simp only [Adj.comp_l]; grind)
    all_goals first | exact hpqf.symm | exact hpq.symm

end LeftComponent

/-- Taking left components of the specified-adjunction concatenation comparison agrees
with the ambient path-evaluation comparison, after identifying the evaluated left adjoints. -/
theorem evalAdjunctionComp_lIso
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    Adj.lIso (evalAdjunctionComp p q) =
      eqToIso ((@comp B (adjunctionQuiver B) _ _ _ p q).leftAdjoints_eval.symm.trans
        (congrArg eval (p.leftAdjoints_comp q))) ≪≫
        evalComp p.leftAdjoints q.leftAdjoints ≪≫
          eqToIso (congrArg₂ (fun f g ↦ f ≫ g) p.leftAdjoints_eval q.leftAdjoints_eval) := by
  apply Iso.ext
  dsimp only [Iso.trans_hom, eqToIso.hom]
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  dsimp only [evalAdjunctionComp, Adj.lIso, Iso.trans_hom, eqToIso.hom, Adj.comp_τl]
  have ht {x y : Adj B} {f g : x ⟶ y} (h : f = g) :
      (eqToHom h).τl = eqToHom (congrArg Adj.Hom.l h) :=
    (Adj.forget₁ (B := B)).map₂_eqToHom f g h
  rw [ht]
  apply (eqToHom_comp_heq _ _).trans
  have h := leftPath_evalComp
    (@Prefunctor.mapPath B (adjunctionQuiver B) (Adj B) inferInstance
      adjunctionInclusion _ _ p)
    (@Prefunctor.mapPath B (adjunctionQuiver B) (Adj B) inferInstance
      adjunctionInclusion _ _ q)
  have hp : leftPath (@Prefunctor.mapPath B (adjunctionQuiver B) (Adj B) inferInstance
      adjunctionInclusion _ _ p) = p.leftAdjoints := by
    clear h q
    induction p with
    | nil => rfl
    | cons p f ih => exact congrArg (fun x ↦ x.cons f.l) ih
  have hq : leftPath (@Prefunctor.mapPath B (adjunctionQuiver B) (Adj B) inferInstance
      adjunctionInclusion _ _ q) = q.leftAdjoints := by
    clear h hp p
    induction q with
    | nil => rfl
    | cons q f ih => exact congrArg (fun x ↦ x.cons f.l) ih
  rw [hp, hq] at h
  exact h

section Mates

variable {e f : B}

/-- Taking mates commutes with vertical pasting along paths of specified adjunctions.
The comparisons identify evaluation of each concatenation with the specified composite
adjunction, and the right-adjoint comparisons reverse direction. Mathlib calls this
`hcomp`, orienting adjunctions horizontally. Here they are the vertical boundaries. -/
theorem mateEquiv_evalAdjunctionComp
    (p₁ : @Path B (adjunctionQuiver B) a b)
    (p₂ : @Path B (adjunctionQuiver B) d e)
    (q₁ : @Path B (adjunctionQuiver B) b c)
    (q₂ : @Path B (adjunctionQuiver B) e f)
    {S : a ⟶ d} {T : b ⟶ e} {U : c ⟶ f}
    (α : S ≫ p₂.evalAdjunction.l ⟶ p₁.evalAdjunction.l ≫ T)
    (β : T ≫ q₂.evalAdjunction.l ⟶ q₁.evalAdjunction.l ≫ U) :
    mateEquiv
        (@comp B (adjunctionQuiver B) _ _ _ p₁ q₁).evalAdjunction.adj
        (@comp B (adjunctionQuiver B) _ _ _ p₂ q₂).evalAdjunction.adj
        (S ◁ (Adj.lIso (evalAdjunctionComp p₂ q₂)).hom ≫
          leftAdjointSquare.hcomp α β ≫
            (Adj.lIso (evalAdjunctionComp p₁ q₁)).inv ▷ U) =
      (Adj.rIso (evalAdjunctionComp p₁ q₁)).hom ▷ S ≫
        rightAdjointSquare.hcomp
          (mateEquiv p₁.evalAdjunction.adj p₂.evalAdjunction.adj α)
          (mateEquiv q₁.evalAdjunction.adj q₂.evalAdjunction.adj β) ≫
        U ◁ (Adj.rIso (evalAdjunctionComp p₂ q₂)).inv := by
  have h := (evalAdjunctionComp p₁ q₁).symm.mateEquiv_lIso
    (evalAdjunctionComp p₂ q₂).symm
    (leftAdjointSquare.hcomp α β)
  have hpaste := mateEquiv_hcomp p₁.evalAdjunction.adj p₂.evalAdjunction.adj
    q₁.evalAdjunction.adj q₂.evalAdjunction.adj α β
  simpa only [Adj.lIso_hom, Adj.lIso_inv, Adj.rIso_hom, Adj.rIso_inv,
    Iso.symm_hom, Iso.symm_inv, Adj.comp_adj, hpaste] using h

/-- Taking mates commutes with horizontal pasting on evaluated path boundaries, including
the comparison maps for empty paths. Mathlib calls this pasting `vcomp`, with its displayed
axes transposed from the convention in which adjunctions are vertical. -/
theorem mateEquiv_evalComp
    (p₁ : Path a c) (p₂ : Path c e) (q₁ : Path b d) (q₂ : Path d f)
    (F : Adj.Hom a b) (G : Adj.Hom c d) (H : Adj.Hom e f)
    (α : p₁.eval ≫ G.l ⟶ F.l ≫ q₁.eval)
    (β : p₂.eval ≫ H.l ⟶ G.l ≫ q₂.eval) :
    mateEquiv F.adj H.adj
        ((evalComp p₁ p₂).hom ▷ H.l ≫ leftAdjointSquare.vcomp α β ≫
          F.l ◁ (evalComp q₁ q₂).inv) =
      F.r ◁ (evalComp p₁ p₂).hom ≫
        rightAdjointSquare.vcomp (mateEquiv F.adj G.adj α) (mateEquiv G.adj H.adj β) ≫
          (evalComp q₁ q₂).inv ▷ H.r := by
  rw [F.adj.mateEquiv_whiskerRight_comp H.adj,
    F.adj.mateEquiv_comp_whiskerLeft H.adj, mateEquiv_vcomp]

end Mates

end Quiver.Path
