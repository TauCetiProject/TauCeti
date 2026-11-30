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
  erw [cellEquiv_apply, cellEquiv_apply, cellEquiv_apply, pathCellEquiv_vComp]
  rw [Path.evalAdjunctionComp_lIso, Path.evalAdjunctionComp_lIso]
  simp only [Path.whiskerLeftEval_def, Path.whiskerRightEval_def,
    leftAdjointSquare.hcomp, Adj.comp_l, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv,
    Path.comp_evalComp_hom, Path.comp_evalComp_inv, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  -- The paths and their evaluated adjoints also occur in equality transports.
  -- Abstract those endpoints before eliminating the comparison equalities.
  generalize_proofs
  generalize hMT : (@Path.comp B (adjunctionQuiver B) _ _ _ m t).leftAdjoints = MT at *
  have eMT := hMT.symm.trans (m.leftAdjoints_comp t)
  clear hMT
  subst MT
  generalize hLN : (@Path.comp B (adjunctionQuiver B) _ _ _ l n).leftAdjoints = LN at *
  have eLN := hLN.symm.trans (l.leftAdjoints_comp n)
  clear hLN
  subst LN
  generalize hL : l.evalAdjunction.l = L at *
  have hl := l.leftAdjoints_eval.trans hL
  clear hL
  subst L
  generalize hM : m.evalAdjunction.l = M at *
  have hm := m.leftAdjoints_eval.trans hM
  clear hM
  subst M
  generalize hN : n.evalAdjunction.l = N at *
  have hn := n.leftAdjoints_eval.trans hN
  clear hN
  subst N
  generalize hT : t.evalAdjunction.l = T at *
  have ht := t.leftAdjoints_eval.trans hT
  clear hT
  subst T
  generalize hMT : (@Path.comp B (adjunctionQuiver B) _ _ _ m t).evalAdjunction.l = MT at *
  have eMT := ((m.leftAdjoints_comp t).symm ▸
    (@Path.comp B (adjunctionQuiver B) _ _ _ m t).leftAdjoints_eval).trans hMT
  clear hMT
  subst MT
  generalize hLN : (@Path.comp B (adjunctionQuiver B) _ _ _ l n).evalAdjunction.l = LN at *
  have eLN := ((l.leftAdjoints_comp n).symm ▸
    (@Path.comp B (adjunctionQuiver B) _ _ _ l n).leftAdjoints_eval).trans hLN
  clear hLN
  subst LN
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
    eqToHom_trans_assoc, Iso.inv_hom_id_assoc, whiskerLeft_id, id_whiskerRight,
    Path.comp_evalComp_hom]

end TauCeti.Bicategory.leftAdjointDoubleCategory
