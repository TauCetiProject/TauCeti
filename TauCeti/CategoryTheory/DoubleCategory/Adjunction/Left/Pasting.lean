/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Basic

/-!
# Vertical pasting of left-adjoint path squares

Evaluation of vertical pasting is ordinary bicategorical pasting, conjugated by the
left components of the specified-adjunction concatenation comparisons. This identifies
the path construction with whiskering in the original bicategory, including empty paths.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
-/

public section

universe w v u

namespace TauCeti.Bicategory.leftAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Vertical path pasting evaluates to ordinary left-adjoint square pasting, with
concatenation comparisons for the two full specified adjunctions. -/
theorem cellEquiv_vComp {a b c d e f : B} {p : Path a b} {q : Path c d}
    {r : Path e f} {l : @Path B (adjunctionQuiver B) a c}
    {m : @Path B (adjunctionQuiver B) b d} {n : @Path B (adjunctionQuiver B) c e}
    {t : @Path B (adjunctionQuiver B) d f}
    (α : (leftAdjointDoubleCategory B).Cell p q l m)
    (β : (leftAdjointDoubleCategory B).Cell q r n t) :
    cellEquiv p r (@Path.comp B (adjunctionQuiver B) _ _ _ l n)
      (@Path.comp B (adjunctionQuiver B) _ _ _ m t)
      ((leftAdjointDoubleCategory B).vComp α β) =
      p.eval ◁ (Adj.lIso (Path.evalAdjunctionComp m t)).hom ≫
        leftAdjointSquare.hcomp (cellEquiv p q l m α) (cellEquiv q r n t β) ≫
          (Adj.lIso (Path.evalAdjunctionComp l n)).inv ▷ r.eval := by
  have haux (LN : Path a e) (MT : Path b f)
      (hln : l.leftAdjoints.comp n.leftAdjoints = LN)
      (hmt : m.leftAdjoints.comp t.leftAdjoints = MT)
      (L : a ⟶ c) (M : b ⟶ d) (N : c ⟶ e) (T : d ⟶ f) (LNE : a ⟶ e) (MTE : b ⟶ f)
      (hl : l.leftAdjoints.eval = L) (hm : m.leftAdjoints.eval = M)
      (hn : n.leftAdjoints.eval = N) (ht : t.leftAdjoints.eval = T)
      (hLNE : LN.eval = LNE) (hMTE : MT.eval = MTE)
      (α' : (p.comp m.leftAdjoints).eval ⟶ (l.leftAdjoints.comp q).eval)
      (β' : (q.comp t.leftAdjoints).eval ⟶ (n.leftAdjoints.comp r).eval) :
      eqToHom (congrArg (fun x ↦ p.eval ≫ x) hMTE).symm ≫ (Path.evalComp p MT).inv ≫
        eqToHom (congrArg (fun x ↦ (p.comp x).eval) hmt.symm) ≫
        eqToHom (congrArg Path.eval (Path.comp_assoc p m.leftAdjoints t.leftAdjoints)).symm ≫
        Path.whiskerRightEval α' t.leftAdjoints ≫
        eqToHom (congrArg Path.eval (Path.comp_assoc l.leftAdjoints q t.leftAdjoints)) ≫
        Path.whiskerLeftEval l.leftAdjoints β' ≫
        eqToHom (congrArg Path.eval (Path.comp_assoc l.leftAdjoints n.leftAdjoints r)).symm ≫
        eqToHom (congrArg (fun x ↦ (x.comp r).eval) hln) ≫
        (Path.evalComp LN r).hom ≫ eqToHom (congrArg (fun x ↦ x ≫ r.eval) hLNE) =
      p.eval ◁ (eqToHom (hMTE.symm.trans (congrArg Path.eval hmt.symm)) ≫
          (Path.evalComp m.leftAdjoints t.leftAdjoints).hom ≫ eqToHom (congrArg₂ (· ≫ ·) hm ht)) ≫
        leftAdjointSquare.hcomp
          (eqToHom (congrArg (fun x ↦ p.eval ≫ x) hm).symm ≫
            (Path.evalComp p m.leftAdjoints).inv ≫ α' ≫ (Path.evalComp l.leftAdjoints q).hom ≫
            eqToHom (congrArg (fun x ↦ x ≫ q.eval) hl))
          (eqToHom (congrArg (fun x ↦ q.eval ≫ x) ht).symm ≫
            (Path.evalComp q t.leftAdjoints).inv ≫ β' ≫ (Path.evalComp n.leftAdjoints r).hom ≫
            eqToHom (congrArg (fun x ↦ x ≫ r.eval) hn)) ≫
        (eqToHom (congrArg₂ (· ≫ ·) hl.symm hn.symm) ≫
          (Path.evalComp l.leftAdjoints n.leftAdjoints).inv ≫
          eqToHom ((congrArg Path.eval hln).trans hLNE)) ▷ r.eval := by
    subst hln hmt hl hm hn ht hLNE hMTE
    simp only [Path.whiskerLeftEval_def, Path.whiskerRightEval_def, leftAdjointSquare.hcomp,
      Path.comp_evalComp_hom, Path.comp_evalComp_inv, eqToHom_refl, Category.id_comp,
      Category.comp_id, eqToHom_trans_assoc, Iso.inv_hom_id_assoc,
      whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [cellEquiv_apply, cellEquiv_apply, cellEquiv_apply, pathCellEquiv_vComp,
    Path.evalAdjunctionComp_lIso, Path.evalAdjunctionComp_lIso]
  simp only [Adj.comp_l, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, Category.assoc]
  exact haux _ _ (l.leftAdjoints_comp n).symm (m.leftAdjoints_comp t).symm _ _ _ _ _ _
    l.leftAdjoints_eval m.leftAdjoints_eval n.leftAdjoints_eval t.leftAdjoints_eval
    (@Path.comp B (adjunctionQuiver B) _ _ _ l n).leftAdjoints_eval
    (@Path.comp B (adjunctionQuiver B) _ _ _ m t).leftAdjoints_eval
    (pathCellEquiv p q l m α) (pathCellEquiv q r n t β)

end TauCeti.Bicategory.leftAdjointDoubleCategory
