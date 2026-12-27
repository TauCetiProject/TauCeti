/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.BeckChevalley.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.BeckChevalley

/-!
# Beck–Chevalley comparison as a loose composite

Consider commuting squares of tight arrows `h ≫ p = f ≫ u` and `k ≫ q = g ≫ v`, with
`h : a' ⟶ a`, `k : b' ⟶ b`, and a loose arrow `m : Loose a b`. In an equipment, restriction and
extension are given by the formulas `restrict h m k = (h_! ⊙ m) ⊙ k^*` and
`extend f n g = (f^* ⊙ n) ⊙ g_!`. Under these formulas the Beck–Chevalley comparison
`extend f (restrict h m k) g ⟶ restrict u (extend p m q) v` is a loose composite of five cells:
the counit of `f^*` followed by the unit of `u_!`, the counit of `h_!` followed by the unit of
`p^*`, the identity cell of `m`, the counit of `k^*` followed by the unit of `q_!`, and the counit
of `g_!` followed by the unit of `v^*`. Grouping the first two and the last two, this says that
the comparison is the loose composite of the comparison cell `f^* ⊙ h_! ⟶ u_! ⊙ p^*` of the first
square (`TauCeti.beckChevalleyCell`), the identity cell of `m`, and the comparison cell
`k^* ⊙ g_! ⟶ q_! ⊙ v^*` of the second square, up to associators.

No invertibility assumption is involved: the comparison, defined by the universal property of
restriction and extension cells, is identified with an explicit pasting of binding cells of
companions and conjoints, using the pasting identities for the formula restriction and extension
cells in `TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Basic`. The first two
statements below hold for arbitrary companions and conjoints, with no equipment assumption.

## Main statements

* `TauCeti.Restriction.ofCompanionConjoint_beckChevalley_eq_hcomp`: the Beck–Chevalley comparison
  of the formula restrictions and extensions is a loose composite of binding cells.
* `TauCeti.Restriction.ofCompanionConjoint_beckChevalley_eq_comp_hcomp_beckChevalleyCell`: it is
  the loose composite of the comparison cells of the two squares and the identity cell of `m`,
  conjugated by associators.
* `TauCeti.IsEquipment.beckChevalley_eq_hcomp`: the loose composite of binding cells for the
  chosen calculus of an equipment.
* `TauCeti.IsEquipment.beckChevalley_eq_comp_hcomp_beckChevalleyCell`: the chosen comparison is
  the loose composite of the comparison cells of the two squares and the identity cell of `m`,
  conjugated by associators.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
* M. Lambert, *Quantification in double-categorical database schemas*,
  [arXiv:2608.00913v2](https://arxiv.org/abs/2608.00913v2), Discussion 5.4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### The Beck–Chevalley comparison -/

/-- For commuting squares `h ≫ p = f ≫ u` and `k ≫ q = g ≫ v` and companions and conjoints of
their sides, the Beck–Chevalley comparison of the restrictions and extensions given by the
formulas `(h_! ⊙ m) ⊙ k^*`, `(p^* ⊙ m) ⊙ q_!`, `(f^* ⊙ n) ⊙ g_!` and `(u_! ⊙ n) ⊙ v^*` is the
loose composite of five cells: the counit of `f^*` followed by the unit of `u_!`, the counit of
`h_!` followed by the unit of `p^*`, the identity cell of `m`, the counit of `k^*` followed by
the unit of `q_!`, and the counit of `g_!` followed by the unit of `v^*`. The common frames
`φ` and `ψ` of the inner cells are arbitrary composites of the two squares. -/
theorem Restriction.ofCompanionConjoint_beckChevalley_eq_hcomp
    {a' b' a b x' y' x y : D}
    {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
    {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y} {φ : a' ⟶ x} {ψ : b' ⟶ y}
    (s : CommSq h f p u) (t : CommSq k g q v)
    (hφ : f ≫ u = φ) (hψ : g ≫ v = ψ)
    (H : Companion h) (K : Conjoint k) (F : Conjoint f) (G : Companion g)
    (P : Conjoint p) (Q : Companion q) (U : Companion u) (V : Conjoint v) (m : Loose a b) :
    (Restriction.ofCompanionConjoint H m K).beckChevalley (Extension.ofConjointCompanion P m Q)
        (Extension.ofConjointCompanion F (Restriction.ofCompanionConjoint H m K).loose G)
        (Restriction.ofCompanionConjoint U (Extension.ofConjointCompanion P m Q).loose V) s t =
      hcomp (hcomp (vcomp F.counit U.unit (Category.id_comp _) hφ)
          (hcomp (hcomp (vcomp H.counit P.unit (s.w.trans hφ) (Category.id_comp _)) (cellId m))
            (vcomp K.counit Q.unit (Category.id_comp _) (t.w.trans hψ))))
        (vcomp G.counit V.unit hψ (Category.id_comp _)) := by
  obtain rfl := s.w.trans hφ
  obtain rfl := t.w.trans hψ
  refine (Restriction.beckChevalley_unique (Restriction.ofCompanionConjoint H m K)
    (Extension.ofConjointCompanion P m Q)
    (Extension.ofConjointCompanion F (Restriction.ofCompanionConjoint H m K).loose G)
    (Restriction.ofCompanionConjoint U (Extension.ofConjointCompanion P m Q).loose V) s t _
    ?_).symm
  rw [Restriction.ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell]
  exact Extension.ofConjointCompanion_cell_vcomp_hcomp_vcomp_ofCompanionConjoint_cell hφ hψ
    F G U V _

/-- For commuting squares `h ≫ p = f ≫ u` and `k ≫ q = g ≫ v` and companions and conjoints of
their sides, the Beck–Chevalley comparison of the restrictions and extensions given by the
formulas `(h_! ⊙ m) ⊙ k^*`, `(p^* ⊙ m) ⊙ q_!`, `(f^* ⊙ n) ⊙ g_!` and `(u_! ⊙ n) ⊙ v^*` is the
loose composite of the comparison cell `f^* ⊙ h_! ⟶ u_! ⊙ p^*` of the first square, the identity
cell of `m`, and the comparison cell `k^* ⊙ g_! ⟶ q_! ⊙ v^*` of the second square, preceded by
the reassociation `(f^* ⊙ ((h_! ⊙ m) ⊙ k^*)) ⊙ g_! ⟶ ((f^* ⊙ h_!) ⊙ m) ⊙ (k^* ⊙ g_!)` and
followed by the reassociation `((u_! ⊙ p^*) ⊙ m) ⊙ (q_! ⊙ v^*) ⟶ (u_! ⊙ ((p^* ⊙ m) ⊙ q_!)) ⊙ v^*`.
-/
theorem Restriction.ofCompanionConjoint_beckChevalley_eq_comp_hcomp_beckChevalleyCell
    {a' b' a b x' y' x y : D}
    {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
    {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}
    (s : CommSq h f p u) (t : CommSq k g q v)
    (H : Companion h) (K : Conjoint k) (F : Conjoint f) (G : Companion g)
    (P : Conjoint p) (Q : Companion q) (U : Companion u) (V : Conjoint v) (m : Loose a b) :
    (Restriction.ofCompanionConjoint H m K).beckChevalley (Extension.ofConjointCompanion P m Q)
        (Extension.ofConjointCompanion F (Restriction.ofCompanionConjoint H m K).loose G)
        (Restriction.ofCompanionConjoint U (Extension.ofConjointCompanion P m Q).loose V) s t =
      Globular.comp
        (Globular.comp
          (Globular.whiskerRight (associatorInv F.loose (H.loose ⊙ m) K.loose) G.loose)
          (Globular.comp
            (Globular.whiskerRight
              (Globular.whiskerRight (associatorInv F.loose H.loose m) K.loose) G.loose)
            (associator ((F.loose ⊙ H.loose) ⊙ m) K.loose G.loose)))
        (Globular.comp
          (hcomp (hcomp (beckChevalleyCell s.w.symm F H U P) (cellId m))
            (beckChevalleyCell t.w K G Q V))
          (Globular.comp
            (associatorInv ((U.loose ⊙ P.loose) ⊙ m) Q.loose V.loose)
            (Globular.comp
              (Globular.whiskerRight
                (Globular.whiskerRight (associator U.loose P.loose m) Q.loose) V.loose)
              (Globular.whiskerRight (associator U.loose (P.loose ⊙ m) Q.loose) V.loose)))) := by
  rw [Restriction.ofCompanionConjoint_beckChevalley_eq_hcomp s t rfl t.w.symm,
    beckChevalleyCell_def, beckChevalleyCell_def,
    hcomp_hcomp_eq_associatorInv_vcomp _ (hcomp _ (cellId m)),
    hcomp_vcomp_globular_vcomp_globular_left, hcomp_hcomp_eq_associatorInv_vcomp _ _ (cellId m),
    hcomp_vcomp_globular_vcomp_globular_left, hcomp_vcomp_globular_vcomp_globular_left,
    hcomp_hcomp_eq_associator_vcomp (hcomp (hcomp _ _) (cellId m))]
  -- Every remaining cell is globular; normalize to right-nested globular composites. The two
  -- sides then differ only in their endpoints, which on the left are the `loose` fields of the
  -- formula structures and hence agree by definition.
  simp only [← Globular.comp_def, Globular.comp_assoc]
  rfl

namespace IsEquipment

variable [IsEquipment D] {a' b' a b x' y' x y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}

/-- The chosen Beck–Chevalley comparison of an equipment is the loose composite of the counit of
`f^*` followed by the unit of `u_!`, the counit of `h_!` followed by the unit of `p^*`, the
identity cell of `m`, the counit of `k^*` followed by the unit of `q_!`, and the counit of `g_!`
followed by the unit of `v^*`. -/
theorem beckChevalley_eq_hcomp (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    beckChevalley s t m =
      hcomp (hcomp (vcomp (Conjoint.choose f).counit (Companion.choose u).unit
            (Category.id_comp _) rfl)
          (hcomp (hcomp (vcomp (Companion.choose h).counit (Conjoint.choose p).unit s.w
                (Category.id_comp _)) (cellId m))
            (vcomp (Conjoint.choose k).counit (Companion.choose q).unit (Category.id_comp _) rfl)))
        (vcomp (Companion.choose g).counit (Conjoint.choose v).unit t.w.symm
          (Category.id_comp _)) := by
  refine Eq.trans ?_ (Restriction.ofCompanionConjoint_beckChevalley_eq_hcomp s t rfl t.w.symm
    _ _ _ _ _ _ _ _ m)
  -- Both comparisons satisfy the pasting equation of the chosen universal cells, which are the
  -- cells of the formula restrictions and extensions.
  refine (beckChevalley_unique s t m _ ?_).symm
  rw [extendCell_eq_ofConjointCompanion, restrictCell_eq_ofCompanionConjoint,
    restrictCell_eq_ofCompanionConjoint, extendCell_eq_ofConjointCompanion]
  exact Restriction.cell_vcomp_beckChevalley_vcomp_cell
    (Restriction.ofCompanionConjoint (Companion.choose h) m (Conjoint.choose k))
    (Extension.ofConjointCompanion (Conjoint.choose p) m (Companion.choose q))
    (Extension.ofConjointCompanion (Conjoint.choose f) (restrict h m k) (Companion.choose g))
    (Restriction.ofCompanionConjoint (Companion.choose u) (extend p m q) (Conjoint.choose v)) s t

/-- Under the formulas `extend f n g = (f^* ⊙ n) ⊙ g_!` and `restrict u n v = (u_! ⊙ n) ⊙ v^*`,
the chosen Beck–Chevalley comparison is the loose composite of the comparison cell
`f^* ⊙ h_! ⟶ u_! ⊙ p^*` of the square `h ≫ p = f ≫ u`, the identity cell of `m`, and the
comparison cell `k^* ⊙ g_! ⟶ q_! ⊙ v^*` of the square `k ≫ q = g ≫ v`, preceded by the
reassociation `(f^* ⊙ ((h_! ⊙ m) ⊙ k^*)) ⊙ g_! ⟶ ((f^* ⊙ h_!) ⊙ m) ⊙ (k^* ⊙ g_!)` and followed by
the reassociation `((u_! ⊙ p^*) ⊙ m) ⊙ (q_! ⊙ v^*) ⟶ (u_! ⊙ ((p^* ⊙ m) ⊙ q_!)) ⊙ v^*`. -/
theorem beckChevalley_eq_comp_hcomp_beckChevalleyCell (s : CommSq h f p u)
    (t : CommSq k g q v) (m : Loose a b) :
    beckChevalley s t m =
      Globular.comp
        (Globular.comp
          (Globular.whiskerRight (associatorInv (Conjoint.choose f).loose
            ((Companion.choose h).loose ⊙ m) (Conjoint.choose k).loose) (Companion.choose g).loose)
          (Globular.comp
            (Globular.whiskerRight (Globular.whiskerRight (associatorInv (Conjoint.choose f).loose
              (Companion.choose h).loose m) (Conjoint.choose k).loose) (Companion.choose g).loose)
            (associator (((Conjoint.choose f).loose ⊙ (Companion.choose h).loose) ⊙ m)
              (Conjoint.choose k).loose (Companion.choose g).loose)))
        (Globular.comp
          (hcomp (hcomp (beckChevalleyCell s.w.symm (Conjoint.choose f) (Companion.choose h)
              (Companion.choose u) (Conjoint.choose p)) (cellId m))
            (beckChevalleyCell t.w (Conjoint.choose k) (Companion.choose g) (Companion.choose q)
              (Conjoint.choose v)))
          (Globular.comp
            (associatorInv (((Companion.choose u).loose ⊙ (Conjoint.choose p).loose) ⊙ m)
              (Companion.choose q).loose (Conjoint.choose v).loose)
            (Globular.comp
              (Globular.whiskerRight (Globular.whiskerRight (associator (Companion.choose u).loose
                (Conjoint.choose p).loose m) (Companion.choose q).loose) (Conjoint.choose v).loose)
              (Globular.whiskerRight (associator (Companion.choose u).loose
                ((Conjoint.choose p).loose ⊙ m) (Companion.choose q).loose)
                (Conjoint.choose v).loose)))) := by
  rw [beckChevalley_eq_hcomp,
    ← Restriction.ofCompanionConjoint_beckChevalley_eq_hcomp s t rfl t.w.symm]
  exact Restriction.ofCompanionConjoint_beckChevalley_eq_comp_hcomp_beckChevalleyCell s t _ _ _ _
    _ _ _ _ m

end IsEquipment

end TauCeti
