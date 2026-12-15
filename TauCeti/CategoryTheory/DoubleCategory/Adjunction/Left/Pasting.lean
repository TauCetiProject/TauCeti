/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Basic
import TauCeti.CategoryTheory.Bicategory.Path.Functor
import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor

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
  have haux {LN : Path a e} {MT : Path b f}
      (hln : l.leftAdjoints.comp n.leftAdjoints = LN)
      (hmt : m.leftAdjoints.comp t.leftAdjoints = MT)
      {L : a ⟶ c} {M : b ⟶ d} {N : c ⟶ e} {T : d ⟶ f} {LNE : a ⟶ e} {MTE : b ⟶ f}
      (hl : l.leftAdjoints.eval = L) (hm : m.leftAdjoints.eval = M)
      (hn : n.leftAdjoints.eval = N) (ht : t.leftAdjoints.eval = T)
      (hLNE : LN.eval = LNE) (hMTE : MT.eval = MTE)
      (α' : @Quiver.Hom ((⟨a⟩ : Paths B) ⟶ ⟨d⟩) _
        (p.comp m.leftAdjoints) (l.leftAdjoints.comp q))
      (β' : @Quiver.Hom ((⟨c⟩ : Paths B) ⟶ ⟨f⟩) _
        (q.comp t.leftAdjoints) (n.leftAdjoints.comp r)) :
      Path.evalCompHomCongr p r hLNE hMTE
          (eqToHom (congrArg (fun x ↦ (p.comp x).eval) hmt.symm) ≫
            (Paths.evaluation B).map₂ (leftAdjointSquare.hcomp (B := Paths B) α' β') ≫
            eqToHom (congrArg (fun x ↦ (x.comp r).eval) hln)) =
        p.eval ◁ (eqToHom (hMTE.symm.trans (congrArg Path.eval hmt.symm)) ≫
            (Path.evalComp m.leftAdjoints t.leftAdjoints).hom ≫ eqToHom (congrArg₂ (· ≫ ·) hm ht)) ≫
          leftAdjointSquare.hcomp
            (Path.evalCompHomCongr p q hl hm α') (Path.evalCompHomCongr q r hn ht β') ≫
          (eqToHom (congrArg₂ (· ≫ ·) hl.symm hn.symm) ≫
            (Path.evalComp l.leftAdjoints n.leftAdjoints).inv ≫
            eqToHom ((congrArg Path.eval hln).trans hLNE)) ▷ r.eval := by
    subst hln hmt hl hm hn ht hLNE hMTE
    rw [Path.evalCompHomCongr_rfl, Path.evalCompHomCongr_rfl, Path.evalCompHomCongr_rfl,
      eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
      (Paths.evaluation B).map₂_leftAdjointSquare_hcomp α' β']
    dsimp only [Paths.evaluation]
    simp only [Paths.comp_def, eqToHom_refl, Category.id_comp, Category.comp_id,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  let ln := @Path.comp B (adjunctionQuiver B) _ _ _ l n
  let mt := @Path.comp B (adjunctionQuiver B) _ _ _ m t
  have hmap : pathCellEquiv p r ln mt ((leftAdjointDoubleCategory B).vComp α β) =
      eqToHom (congrArg (fun x ↦ (p.comp x).eval) (m.leftAdjoints_comp t)) ≫
        (Paths.evaluation B).map₂ (leftAdjointSquare.hcomp (B := Paths B)
          (pathCellEquiv p q l m α) (pathCellEquiv q r n t β)) ≫
        eqToHom (congrArg (fun x ↦ (x.comp r).eval) (l.leftAdjoints_comp n)).symm := by
    rw [pathCellEquiv_vComp]
    simp only [leftAdjointSquare.hcomp, Paths.evaluation_map₂, Paths.comp₂_def, Paths.eqToHom_def,
      Paths.whiskerLeft_def, Paths.whiskerRight_def, Category.assoc,
      CategoryTheory.Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  rw [cellEquiv_eq_evalCompHomCongr, cellEquiv_eq_evalCompHomCongr,
    cellEquiv_eq_evalCompHomCongr, hmap, Path.evalAdjunctionComp_lIso,
    Path.evalAdjunctionComp_lIso]
  simp only [Adj.comp_l, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, Category.assoc]
  exact haux (l.leftAdjoints_comp n).symm (m.leftAdjoints_comp t).symm
    l.leftAdjoints_eval m.leftAdjoints_eval n.leftAdjoints_eval t.leftAdjoints_eval
    ln.leftAdjoints_eval mt.leftAdjoints_eval _ _

end TauCeti.Bicategory.leftAdjointDoubleCategory
