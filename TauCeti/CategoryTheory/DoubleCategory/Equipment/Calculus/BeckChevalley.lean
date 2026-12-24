/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Beck–Chevalley comparisons in equipments

For commuting squares `h ≫ p = f ≫ u` and `k ≫ q = g ≫ v`, the universal cells of
restriction and extension determine a comparison
`extend f (restrict h m k) g ⟶ restrict u (extend p m q) v`.
It need not be invertible. Its defining property is that pasting it between the extension
cell along `(f, g)` and the restriction cell along `(u, v)` gives the restriction cell along
`(h, k)` followed by the extension cell along `(p, q)`.

`Restriction.beckChevalley` works with any four specified universal cells, without chosen
companions or even an equipment assumption. `IsEquipment.beckChevalley` specializes it to
the chosen calculus. The pasting characterization gives uniqueness and naturality.

For a single commuting square `s : CommSq h f p u` equipped with companions and conjoints,
`commSqComparison` defines the globular cell `f^* ⊙ h_! ⟶ u_! ⊙ p^*` as the loose composite
of `vcomp F'.counit U.unit` and `vcomp H.counit P'.unit`. `commSqComparison_eq_mateEquiv`
identifies it as the mate of the companion-composition comparison isomorphism under the
companion–conjoint adjunctions. Using the canonical associator isomorphism
`beckChevalleyReassocIso`, `Restriction.ofCompanionConjoint_beckChevalley` and
`IsEquipment.beckChevalley_eq_hcomp_commSqComparison` express the two-square Beck–Chevalley
comparison as the loose composite of `commSqComparison s`, `cellId m`, and
`commSqComparison t.flip`.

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
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### Square comparison cells -/

section CommSqComparison

variable {a' a x' x : D} {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}

/-- The Beck–Chevalley comparison cell `f^* ⊙ h_! ⟶ u_! ⊙ p^*` associated to a commuting
square `s : CommSq h f p u` and chosen companions and conjoints of its sides. -/
def commSqComparison (s : CommSq h f p u) (F' : Conjoint f) (H : Companion h)
    (U : Companion u) (P' : Conjoint p) :
    Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose) :=
  hcomp
    (vcomp F'.counit U.unit (Category.id_comp (𝟙 x')) s.w.symm)
    (vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a)))

/-- The defining loose-composite formula for `commSqComparison`. -/
theorem commSqComparison_def (s : CommSq h f p u) (F' : Conjoint f) (H : Companion h)
    (U : Companion u) (P' : Conjoint p) :
    commSqComparison s F' H U P' =
      hcomp
        (vcomp F'.counit U.unit (Category.id_comp (𝟙 x')) s.w.symm)
        (vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a))) := (rfl)

/-- Changing the chosen companions and conjoints conjugates `commSqComparison` by their
canonical comparison isomorphisms. -/
theorem commSqComparison_congr (s : CommSq h f p u)
    (F₁' F₂' : Conjoint f) (H₁ H₂ : Companion h)
    (U₁ U₂ : Companion u) (P₁' P₂' : Conjoint p) :
    commSqComparison s F₂' H₂ U₂ P₂' =
      Globular.comp (hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom)
        (Globular.comp (commSqComparison s F₁' H₁ U₁ P₁')
          (hcomp (U₁.uniqueUpToIso U₂).hom (P₁'.uniqueUpToIso P₂').hom)) := by
  rw [commSqComparison_def, commSqComparison_def, Globular.comp_def, Globular.comp_def,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id (h ≫ p))
      (hh := Category.comp_id _),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp (h ≫ p))
      (hh := Category.id_comp _)]
  have hL : vcomp F₂'.counit U₂.unit (Category.id_comp (𝟙 x')) s.w.symm =
      vcomp (F₂'.uniqueUpToIso F₁').hom
        (vcomp (vcomp F₁'.counit U₁.unit (Category.id_comp (𝟙 x')) s.w.symm)
          (U₁.uniqueUpToIso U₂).hom (Category.comp_id (𝟙 x')) (Category.comp_id (h ≫ p)))
        (Category.id_comp (𝟙 x')) (Category.id_comp (h ≫ p)) := by
    rw [← PseudoDoubleCategory.vcomp_assoc (F₂'.uniqueUpToIso F₁').hom
        (vcomp F₁'.counit U₁.unit _ _) (U₁.uniqueUpToIso U₂).hom
        (f₁₂ := 𝟙 x') (g₁₂ := h ≫ p) (f₂₃ := 𝟙 x') (g₂₃ := h ≫ p),
      ← PseudoDoubleCategory.vcomp_assoc (F₂'.uniqueUpToIso F₁').hom F₁'.counit U₁.unit
        (f₁₂ := 𝟙 x') (g₁₂ := f) (f₂₃ := 𝟙 x') (g₂₃ := h ≫ p)
        (hg := s.w.symm) (hg₂₃ := s.w.symm),
      Conjoint.uniqueUpToIso_hom_vcomp_counit,
      PseudoDoubleCategory.vcomp_assoc F₂'.counit U₁.unit (U₁.uniqueUpToIso U₂).hom
        (f₁₂ := 𝟙 x') (g₁₂ := h ≫ p) (f₂₃ := 𝟙 x') (g₂₃ := u)
        (hg₁₂ := s.w.symm) (hg' := s.w.symm),
      Companion.unit_vcomp_uniqueUpToIso_hom]
  have hR : vcomp H₂.counit P₂'.unit rfl (Category.id_comp (𝟙 a)) =
      vcomp (H₂.uniqueUpToIso H₁).hom
        (vcomp (vcomp H₁.counit P₁'.unit rfl (Category.id_comp (𝟙 a)))
          (P₁'.uniqueUpToIso P₂').hom (Category.comp_id (h ≫ p)) (Category.comp_id (𝟙 a)))
        (Category.id_comp (h ≫ p)) (Category.id_comp (𝟙 a)) := by
    rw [← PseudoDoubleCategory.vcomp_assoc (H₂.uniqueUpToIso H₁).hom
        (vcomp H₁.counit P₁'.unit _ _) (P₁'.uniqueUpToIso P₂').hom
        (f₁₂ := h ≫ p) (g₁₂ := 𝟙 a) (f₂₃ := h ≫ p) (g₂₃ := 𝟙 a),
      ← PseudoDoubleCategory.vcomp_assoc (H₂.uniqueUpToIso H₁).hom H₁.counit P₁'.unit
        (f₁₂ := h) (g₁₂ := 𝟙 a) (f₂₃ := h ≫ p) (g₂₃ := 𝟙 a),
      Companion.uniqueUpToIso_hom_vcomp_counit,
      PseudoDoubleCategory.vcomp_assoc H₂.counit P₁'.unit (P₁'.uniqueUpToIso P₂').hom
        (f₁₂ := h ≫ p) (g₁₂ := 𝟙 a) (f₂₃ := p) (g₂₃ := 𝟙 a),
      Conjoint.unit_vcomp_uniqueUpToIso_hom]
  rw [hL, hR]

/-- For a square with identity top edges, `commSqComparison` is the unit of the
companion–conjoint adjunction precomposed with the right unitor. -/
theorem commSqComparison_id_top {a x : D} {f : a ⟶ x} (s : CommSq (𝟙 a) (𝟙 a) f f)
    (F : Companion f) (F' : Conjoint f) :
    commSqComparison s (Conjoint.id a) (Companion.id a) F F' =
      Globular.comp (rightUnitor (looseId a)) (F.adjunction F').unit := by
  rw [commSqComparison_def, Globular.comp_def, Companion.adjunction_unit,
    PseudoDoubleCategory.interchange (Conjoint.id a).counit F.unit (Companion.id a).counit F'.unit
      (Category.id_comp (𝟙 a)) s.w.symm (Category.id_comp (𝟙 a))]
  dsimp only [Conjoint.id, Companion.id]
  rw [PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.rightUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp]

/-- For a square with identity bottom edges, `commSqComparison` is the counit of the
companion–conjoint adjunction postcomposed with the inverse right unitor. -/
theorem commSqComparison_id_bot {a x : D} {f : a ⟶ x} (s : CommSq f f (𝟙 x) (𝟙 x))
    (F : Companion f) (F' : Conjoint f) :
    commSqComparison s F' F (Companion.id x) (Conjoint.id x) =
      Globular.comp (F.adjunction F').counit (rightUnitorInv (looseId x)) := by
  rw [commSqComparison_def, Globular.comp_def, Companion.adjunction_counit,
    PseudoDoubleCategory.interchange F'.counit (Companion.id x).unit F.counit (Conjoint.id x).unit
      (Category.comp_id (𝟙 x)) s.w.symm (Category.comp_id (𝟙 x))]
  dsimp only [Conjoint.id, Companion.id]
  rw [PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 x) (g₂₃ := 𝟙 x),
    PseudoDoubleCategory.rightUnitor_vcomp_inv (looseId x), PseudoDoubleCategory.vcomp_id]

/-- On the identity square with canonical identity companions and conjoints,
`commSqComparison` is the identity cell. -/
@[simp]
theorem commSqComparison_id (a : D) (s : CommSq (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a)) :
    commSqComparison s (Conjoint.id a) (Companion.id a) (Companion.id a) (Conjoint.id a) =
      cellId (looseId a ⊙ looseId a) := by
  rw [commSqComparison_def,
    PseudoDoubleCategory.interchange (Conjoint.id a).counit (Companion.id a).unit
      (Companion.id a).counit (Conjoint.id a).unit
      (Category.id_comp (𝟙 a)) s.w.symm (Category.id_comp (𝟙 a))]
  dsimp only [Conjoint.id, Companion.id]
  rw [PseudoDoubleCategory.hcomp_cellId, PseudoDoubleCategory.id_vcomp]

private theorem ofConjointRight_cell_vcomp_counit {a x' x : D} {p : a ⟶ x} {u : x' ⟶ x}
    (U : Companion u) (P' : Conjoint p) :
    vcomp (Restriction.ofConjointRight U.loose P').cell U.counit
        (Category.id_comp u) (Category.comp_id p) =
      vcomp (hcomp U.counit P'.counit) (rightUnitor (looseId x))
        (Category.comp_id u) (Category.comp_id p) := by
  refine (PseudoDoubleCategory.vcomp_assoc (hcomp (cellId U.loose) P'.counit)
    (rightUnitor U.loose) U.counit (Category.comp_id (𝟙 x')) (Category.comp_id p)
    (Category.id_comp u) (Category.id_comp (𝟙 x)) (Category.id_comp u) (Category.comp_id p)
    (Category.id_comp u) (Category.comp_id p)).trans ?_
  rw [← PseudoDoubleCategory.rightUnitor_naturality U.counit,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId U.loose) P'.counit)
      (hcomp U.counit (unitCell (𝟙 x))) (rightUnitor (looseId x))
      (f₁₂ := u) (g₁₂ := p) (f₂₃ := u) (g₂₃ := 𝟙 x),
    PseudoDoubleCategory.unitCell_id,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp u) (hg := Category.id_comp (𝟙 x))
      (hh := Category.comp_id p),
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]

private theorem vcomp_unitCell_eq {a b c : D} (f : a ⟶ b) (g : b ⟶ c) {w : a ⟶ c}
    (hw : f ≫ g = w) :
    vcomp (unitCell f) (unitCell g) hw hw = unitCell w := by
  subst hw
  exact PseudoDoubleCategory.unitCell_comp f g

private theorem commSqComparison_vcomp_ofConjointRight_vcomp_counit (s : CommSq h f p u)
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p) :
    vcomp (hcomp (vcomp F'.counit U.unit (Category.id_comp (𝟙 x')) s.w.symm)
        (vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a))))
      (vcomp (Restriction.ofConjointRight U.loose P').cell U.counit
        (Category.id_comp u) (Category.comp_id p))
      (Category.id_comp u) (Category.id_comp p) =
    vcomp (hcomp (vcomp F'.counit (unitCell u) (Category.id_comp u) s.w.symm)
        (vcomp H.counit (unitCell p) rfl (Category.id_comp p)))
      (rightUnitor (looseId x)) (Category.comp_id u) (Category.comp_id p) := by
  refine (congrArg (fun c =>
    vcomp (hcomp (vcomp F'.counit U.unit (Category.id_comp (𝟙 x')) s.w.symm)
        (vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a))))
      c (Category.id_comp u) (Category.id_comp p))
    (ofConjointRight_cell_vcomp_counit U P')).trans ?_
  rw [← PseudoDoubleCategory.vcomp_assoc
      (hcomp (vcomp F'.counit U.unit _ _) (vcomp H.counit P'.unit _ _))
      (hcomp U.counit P'.counit) (rightUnitor (looseId x))
      (f₁₂ := u) (g₁₂ := p) (f₂₃ := u) (g₂₃ := p),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp u)
      (hg := Category.comp_id (h ≫ p)) (hh := Category.id_comp p),
    PseudoDoubleCategory.vcomp_assoc F'.counit U.unit U.counit
      (f₁₂ := 𝟙 x') (g₁₂ := h ≫ p) (f₂₃ := u) (g₂₃ := u)
      (hg₁₂ := s.w.symm) (hg' := s.w.symm),
    U.unit_vcomp_counit,
    PseudoDoubleCategory.vcomp_assoc H.counit P'.unit P'.counit
      (f₁₂ := h ≫ p) (g₁₂ := 𝟙 a) (f₂₃ := p) (g₂₃ := p),
    P'.unit_vcomp_counit]

private theorem ofConjointLeft_cell_vcomp_commSq_unitCell (s : CommSq h f p u)
    (F' : Conjoint f) (H : Companion h) :
    vcomp (vcomp (leftUnitorInv H.loose) (hcomp F'.unit (cellId H.loose))
        (Category.id_comp f) (Category.id_comp (𝟙 a)))
      (hcomp (vcomp F'.counit (unitCell u) (Category.id_comp u) s.w.symm)
        (vcomp H.counit (unitCell p) rfl (Category.id_comp p)))
      s.w.symm (Category.id_comp p) =
    vcomp (leftUnitorInv H.loose)
      (hcomp (unitCell (h ≫ p)) (vcomp H.counit (unitCell p) rfl (Category.id_comp p)))
      (Category.id_comp (h ≫ p)) (Category.id_comp p) := by
  rw [PseudoDoubleCategory.vcomp_assoc (leftUnitorInv H.loose) (hcomp F'.unit (cellId H.loose)) _
      (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := h ≫ p) (g₂₃ := p)
      (hf₂₃ := s.w.symm) (hf := s.w.symm)
      (hf' := Category.id_comp (h ≫ p)) (hg₁₂ := Category.id_comp (𝟙 a)),
    ← PseudoDoubleCategory.interchange F'.unit
      (vcomp F'.counit (unitCell u) (Category.id_comp u) s.w.symm)
      (cellId H.loose)
      (vcomp H.counit (unitCell p) rfl (Category.id_comp p))
      s.w.symm (Category.id_comp (h ≫ p)) (Category.id_comp p),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc F'.unit F'.counit (unitCell u)
      (f₁₂ := f) (g₁₂ := f) (hg₂₃ := s.w.symm)
      (hf := s.w.symm) (hg := s.w.symm) (hf' := s.w.symm) (hg' := Category.id_comp (h ≫ p)),
    F'.unit_vcomp_counit, vcomp_unitCell_eq f u s.w.symm]

private theorem slideConjointEquiv_symm_commSqComparison_vcomp_counit (s : CommSq h f p u)
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p) :
    vcomp ((slideConjointEquiv F' P').symm (commSqComparison s F' H U P')) U.counit
        s.w.symm (Category.comp_id p) =
      vcomp H.counit (unitCell p) rfl (Category.id_comp p) := by
  rw [slideConjointEquiv_symm_apply, commSqComparison_def]
  have h1 := PseudoDoubleCategory.vcomp_assoc
    (vcomp (Extension.ofConjointLeft F' H.loose).cell
      (hcomp (vcomp F'.counit U.unit (Category.id_comp (𝟙 x')) s.w.symm)
        (vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a))))
      (Category.comp_id f) (Category.id_comp (𝟙 a)))
    (Restriction.ofConjointRight U.loose P').cell U.counit
    (Category.comp_id f) (Category.id_comp p) (Category.id_comp u) (Category.comp_id p)
    s.w.symm (Category.comp_id p) s.w.symm (Category.id_comp p)
  have h2 := PseudoDoubleCategory.vcomp_assoc
    (Extension.ofConjointLeft F' H.loose).cell
    (hcomp (vcomp F'.counit U.unit (Category.id_comp (𝟙 x')) s.w.symm)
      (vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a))))
    (vcomp (Restriction.ofConjointRight U.loose P').cell U.counit
      (Category.id_comp u) (Category.comp_id p))
    (Category.comp_id f) (Category.id_comp (𝟙 a)) (Category.id_comp u) (Category.id_comp p)
    s.w.symm (Category.id_comp p) s.w.symm (Category.id_comp p)
  have houter := PseudoDoubleCategory.vcomp_assoc
    (Extension.ofConjointLeft F' H.loose).cell
    (hcomp (vcomp F'.counit (unitCell u) (Category.id_comp u) s.w.symm)
      (vcomp H.counit (unitCell p) rfl (Category.id_comp p)))
    (rightUnitor (looseId x))
    s.w.symm (Category.id_comp p) (Category.comp_id u) (Category.comp_id p)
    (Category.comp_id (h ≫ p)) (Category.comp_id p) s.w.symm (Category.id_comp p)
  refine (h1.trans h2).trans ?_
  refine (congrArg (fun c => vcomp (Extension.ofConjointLeft F' H.loose).cell c _ _)
    (commSqComparison_vcomp_ofConjointRight_vcomp_counit s F' H U P')).trans
    (houter.symm.trans ?_)
  rw [Extension.ofConjointLeft_cell]
  refine (congrArg (fun c => vcomp c (rightUnitor (looseId x)) _ _)
    (ofConjointLeft_cell_vcomp_commSq_unitCell s F' H)).trans ?_
  rw [← PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId x,
    PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

private theorem comp_counit_cast_eq {a' a x : D} {h : a' ⟶ a} {p : a ⟶ x}
    (H : Companion h) (P : Companion p) {w : a' ⟶ x} (hw : h ≫ p = w) :
    vcomp (vcomp (hcomp H.counit (cellId P.loose)) (leftUnitor P.loose)
        (Category.comp_id h) (Category.id_comp (𝟙 x))) P.counit hw (Category.id_comp (𝟙 x)) =
      ((H.comp P).cast hw).counit := by
  rw [Companion.cast_counit]
  subst hw
  rw [Cell.cast_rfl, Companion.comp_counit H P]

/-- `commSqComparison` is the mate of the canonical comparison isomorphism
`((H.comp P).cast s.w).uniqueUpToIso (F.comp U)` under the companion–conjoint adjunctions
`F.adjunction F'` and `P.adjunction P'`. -/
theorem commSqComparison_eq_mateEquiv (s : CommSq h f p u)
    (F : Companion f) (F' : Conjoint f) (H : Companion h)
    (U : Companion u) (P : Companion p) (P' : Conjoint p) :
    commSqComparison s F' H U P' =
      Bicategory.mateEquiv (F.adjunction F') (P.adjunction P')
        (((H.comp P).cast s.w).uniqueUpToIso (F.comp U)).hom := by
  let α : Cell H.loose U.loose f p :=
    (slideConjointEquiv F' P').symm (commSqComparison s F' H U P')
  have h1 : commSqComparison s F' H U P' =
      Bicategory.mateEquiv (F.adjunction F') (P.adjunction P') (slideCompanionEquiv F P α) := by
    rw [← slideConjointEquiv_eq_mateEquiv F F' P P' α]
    exact ((slideConjointEquiv F' P').apply_symm_apply _).symm
  refine h1.trans (congrArg (Bicategory.mateEquiv (F.adjunction F') (P.adjunction P')) ?_)
  refine Companion.eq_uniqueUpToIso_hom_of_counit ((H.comp P).cast s.w) (F.comp U)
    (slideCompanionEquiv F P α) ?_
  refine Eq.trans
    (b := vcomp (vcomp (slideCompanionEquiv F P α) (Restriction.ofCompanionLeft F U.loose).cell
        (Category.id_comp f) (Category.id_comp (𝟙 x)))
      U.counit rfl (Category.comp_id (𝟙 x))) ?_ ?_
  · rw [Companion.comp_counit F U, ← Restriction.ofCompanionLeft_cell F U.loose]
    exact (PseudoDoubleCategory.vcomp_assoc (slideCompanionEquiv F P α)
      (Restriction.ofCompanionLeft F U.loose).cell U.counit
      (f₁₂ := f) (g₁₂ := 𝟙 x) (f₂₃ := f ≫ u) (g₂₃ := 𝟙 x)).symm
  · rw [slideCompanionEquiv_vcomp_ofCompanionLeft_cell F P α,
      PseudoDoubleCategory.vcomp_assoc (hcomp α P.counit) (rightUnitor U.loose) U.counit
        (f₂₃ := u) (g₂₃ := 𝟙 x),
      ← PseudoDoubleCategory.rightUnitor_naturality U.counit,
      ← PseudoDoubleCategory.vcomp_assoc (hcomp α P.counit) (hcomp U.counit (unitCell (𝟙 x)))
        (rightUnitor (looseId x)) (f₁₂ := h ≫ p) (g₁₂ := 𝟙 x)
        (hf₁₂ := s.w.symm) (hf := (Category.comp_id (h ≫ p)).trans s.w),
      PseudoDoubleCategory.unitCell_id,
      ← PseudoDoubleCategory.interchange (hf := s.w.symm) (hg := Category.comp_id p)
        (hh := Category.comp_id (𝟙 x)),
      PseudoDoubleCategory.vcomp_id,
      slideConjointEquiv_symm_commSqComparison_vcomp_counit s F' H U P',
      ← PseudoDoubleCategory.id_vcomp P.counit,
      PseudoDoubleCategory.interchange H.counit (unitCell p) (cellId P.loose) P.counit
        rfl (Category.id_comp p) (Category.id_comp (𝟙 x)),
      PseudoDoubleCategory.vcomp_assoc (hcomp H.counit (cellId P.loose))
        (hcomp (unitCell p) P.counit) (rightUnitor (looseId x))
        (f₁₂ := h ≫ p) (g₁₂ := 𝟙 x) (f₂₃ := p) (g₂₃ := 𝟙 x)
        (hf := (Category.comp_id (h ≫ p)).trans s.w) (hf' := s.w),
      ← PseudoDoubleCategory.leftUnitor_looseId_eq_rightUnitor_looseId x,
      PseudoDoubleCategory.leftUnitor_naturality P.counit,
      ← PseudoDoubleCategory.vcomp_assoc (hcomp H.counit (cellId P.loose))
        (leftUnitor P.loose) P.counit (f₁₂ := h) (g₁₂ := 𝟙 x) (hf := s.w) (hf' := s.w)]
    exact comp_counit_cast_eq H P s.w

end CommSqComparison

/-! ### Rebracketing isomorphism for Beck–Chevalley loose composites -/

section Reassoc

/-- Canonical associator isomorphism rebracketing `(x₁ ⊙ ((x₂ ⊙ m) ⊙ x₃)) ⊙ x₄` to
`((x₁ ⊙ x₂) ⊙ m) ⊙ (x₃ ⊙ x₄)`. -/
def beckChevalleyReassocIso {a₀ a₁ a₂ a₃ a₄ a₅ : D}
    (x₁ : Loose a₀ a₁) (x₂ : Loose a₁ a₂) (m : Loose a₂ a₃)
    (x₃ : Loose a₃ a₄) (x₄ : Loose a₄ a₅) :
    GlobularIso ((x₁ ⊙ ((x₂ ⊙ m) ⊙ x₃)) ⊙ x₄) (((x₁ ⊙ x₂) ⊙ m) ⊙ (x₃ ⊙ x₄)) :=
  let a₀' : LooseBicat D := ⟨a₀⟩; let a₁' : LooseBicat D := ⟨a₁⟩
  let a₂' : LooseBicat D := ⟨a₂⟩; let a₃' : LooseBicat D := ⟨a₃⟩
  let a₄' : LooseBicat D := ⟨a₄⟩; let a₅' : LooseBicat D := ⟨a₅⟩
  let x₁' : a₀' ⟶ a₁' := x₁; let x₂' : a₁' ⟶ a₂' := x₂; let m' : a₂' ⟶ a₃' := m
  let x₃' : a₃' ⟶ a₄' := x₃; let x₄' : a₄' ⟶ a₅' := x₄
  Iso.toGlobularIso <|
    ((α_ x₁' (x₂' ≫ m') x₃').symm ▷ᵢ x₄') ≪≫
      (((α_ x₁' x₂' m').symm ▷ᵢ x₃') ▷ᵢ x₄') ≪≫
      (α_ ((x₁' ≫ x₂') ≫ m') x₃' x₄')

/-- Explicit formula for the forward cell of `beckChevalleyReassocIso`. -/
theorem beckChevalleyReassocIso_hom {a₀ a₁ a₂ a₃ a₄ a₅ : D}
    (x₁ : Loose a₀ a₁) (x₂ : Loose a₁ a₂) (m : Loose a₂ a₃)
    (x₃ : Loose a₃ a₄) (x₄ : Loose a₄ a₅) :
    (beckChevalleyReassocIso x₁ x₂ m x₃ x₄).hom =
      Globular.comp (hcomp (associatorInv x₁ (x₂ ⊙ m) x₃) (cellId x₄))
        (Globular.comp (hcomp (hcomp (associatorInv x₁ x₂ m) (cellId x₃)) (cellId x₄))
          (associator ((x₁ ⊙ x₂) ⊙ m) x₃ x₄)) := by
  simp only [beckChevalleyReassocIso, Iso.toGlobularIso_hom, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, LooseBicat.associator_hom,
    LooseBicat.associator_inv, LooseBicat.whiskerRight_def,
    LooseHom.comp_def, Globular.comp_def, Globular.whiskerRight_def]
  rfl

/-- Explicit formula for the inverse cell of `beckChevalleyReassocIso`. -/
theorem beckChevalleyReassocIso_inv {a₀ a₁ a₂ a₃ a₄ a₅ : D}
    (x₁ : Loose a₀ a₁) (x₂ : Loose a₁ a₂) (m : Loose a₂ a₃)
    (x₃ : Loose a₃ a₄) (x₄ : Loose a₄ a₅) :
    (beckChevalleyReassocIso x₁ x₂ m x₃ x₄).inv =
      Globular.comp (associatorInv ((x₁ ⊙ x₂) ⊙ m) x₃ x₄)
        (Globular.comp (hcomp (hcomp (associator x₁ x₂ m) (cellId x₃)) (cellId x₄))
          (hcomp (associator x₁ (x₂ ⊙ m) x₃) (cellId x₄))) := by
  simp only [beckChevalleyReassocIso, Iso.toGlobularIso_inv, Iso.trans_inv, Iso.symm_inv,
    Bicategory.whiskerRightIso_inv, LooseBicat.associator_hom,
    LooseBicat.associator_inv, LooseBicat.whiskerRight_def,
    LooseHom.comp_def, Globular.comp_def, Globular.whiskerRight_def]
  exact PseudoDoubleCategory.vcomp_assoc _ _ _ _ _ _ _ _ _ _ _

/-- Naturality of `(beckChevalleyReassocIso ...).hom` against arbitrary cells. -/
theorem hcomp_vcomp_beckChevalleyReassocIso_hom
    {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : D}
    {x₁ : Loose a₀ a₁} {x₂ : Loose a₁ a₂} {m : Loose a₂ a₃}
    {x₃ : Loose a₃ a₄} {x₄ : Loose a₄ a₅}
    {y₁ : Loose b₀ b₁} {y₂ : Loose b₁ b₂} {n : Loose b₂ b₃}
    {y₃ : Loose b₃ b₄} {y₄ : Loose b₄ b₅}
    {f₀ : a₀ ⟶ b₀} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    {f₃ : a₃ ⟶ b₃} {f₄ : a₄ ⟶ b₄} {f₅ : a₅ ⟶ b₅}
    (α₁ : Cell x₁ y₁ f₀ f₁) (α₂ : Cell x₂ y₂ f₁ f₂) (α₃ : Cell m n f₂ f₃)
    (α₄ : Cell x₃ y₃ f₃ f₄) (α₅ : Cell x₄ y₄ f₄ f₅) :
    vcomp (hcomp (hcomp α₁ (hcomp (hcomp α₂ α₃) α₄)) α₅)
        (beckChevalleyReassocIso y₁ y₂ n y₃ y₄).hom
        (Category.comp_id f₀) (Category.comp_id f₅) =
      vcomp (beckChevalleyReassocIso x₁ x₂ m x₃ x₄).hom
        (hcomp (hcomp (hcomp α₁ α₂) α₃) (hcomp α₄ α₅))
        (Category.id_comp f₀) (Category.id_comp f₅) := by
  have h1 : vcomp (hcomp (hcomp α₁ (hcomp (hcomp α₂ α₃) α₄)) α₅)
        (hcomp (associatorInv y₁ (y₂ ⊙ n) y₃) (cellId y₄))
        (Category.comp_id f₀) (Category.comp_id f₅) =
      vcomp (hcomp (associatorInv x₁ (x₂ ⊙ m) x₃) (cellId x₄))
        (hcomp (hcomp (hcomp α₁ (hcomp α₂ α₃)) α₄) α₅)
        (Category.id_comp f₀) (Category.id_comp f₅) := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.comp_id f₀) (hg := Category.comp_id f₄)
        (hh := Category.comp_id f₅),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp f₀) (hg := Category.id_comp f₄)
        (hh := Category.id_comp f₅),
      PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
      PseudoDoubleCategory.associatorInv_naturality α₁ (hcomp α₂ α₃) α₄]
  have h2 : vcomp (hcomp (hcomp (hcomp α₁ (hcomp α₂ α₃)) α₄) α₅)
        (hcomp (hcomp (associatorInv y₁ y₂ n) (cellId y₃)) (cellId y₄))
        (Category.comp_id f₀) (Category.comp_id f₅) =
      vcomp (hcomp (hcomp (associatorInv x₁ x₂ m) (cellId x₃)) (cellId x₄))
        (hcomp (hcomp (hcomp (hcomp α₁ α₂) α₃) α₄) α₅)
        (Category.id_comp f₀) (Category.id_comp f₅) := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.comp_id f₀) (hg := Category.comp_id f₄)
        (hh := Category.comp_id f₅),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp f₀) (hg := Category.id_comp f₄)
        (hh := Category.id_comp f₅),
      ← PseudoDoubleCategory.interchange (hf := Category.comp_id f₀) (hg := Category.comp_id f₃)
        (hh := Category.comp_id f₄),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp f₀) (hg := Category.id_comp f₃)
        (hh := Category.id_comp f₄),
      PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
      PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
      PseudoDoubleCategory.associatorInv_naturality α₁ α₂ α₃]
  rw [beckChevalleyReassocIso_hom, beckChevalleyReassocIso_hom, Globular.comp_def,
    Globular.comp_def, Globular.comp_def, Globular.comp_def,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f₀) (g₁₂ := f₅),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f₀) (g₁₂ := f₅), h1,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := f₀) (g₂₃ := f₅),
    PseudoDoubleCategory.vcomp_assoc (hcomp (associatorInv x₁ (x₂ ⊙ m) x₃) (cellId x₄)) _
      (associator (y₁ ⊙ y₂ ⊙ n) y₃ y₄) (f₂₃ := f₀) (g₂₃ := f₅),
    h2,
    PseudoDoubleCategory.vcomp_assoc
      (hcomp (hcomp (associatorInv x₁ x₂ m) (cellId x₃)) (cellId x₄)) _
      (associator (y₁ ⊙ y₂ ⊙ n) y₃ y₄) (f₂₃ := f₀) (g₂₃ := f₅),
    PseudoDoubleCategory.associator_naturality (hcomp (hcomp α₁ α₂) α₃) α₄ α₅]
  rw [← PseudoDoubleCategory.vcomp_assoc
      (hcomp (hcomp (associatorInv x₁ x₂ m) (cellId x₃)) (cellId x₄))
      (associator ((x₁ ⊙ x₂) ⊙ m) x₃ x₄) _
      (f₁₂ := 𝟙 a₀) (g₁₂ := 𝟙 a₅) (f₂₃ := f₀) (g₂₃ := f₅),
    ← PseudoDoubleCategory.vcomp_assoc
      (hcomp (associatorInv x₁ (x₂ ⊙ m) x₃) (cellId x₄)) _ _
      (f₁₂ := 𝟙 a₀) (g₁₂ := 𝟙 a₅) (f₂₃ := f₀) (g₂₃ := f₅)]

/-- Naturality of `(beckChevalleyReassocIso ...).inv` against arbitrary cells. -/
theorem beckChevalleyReassocIso_inv_vcomp_hcomp
    {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : D}
    {x₁ : Loose a₀ a₁} {x₂ : Loose a₁ a₂} {m : Loose a₂ a₃}
    {x₃ : Loose a₃ a₄} {x₄ : Loose a₄ a₅}
    {y₁ : Loose b₀ b₁} {y₂ : Loose b₁ b₂} {n : Loose b₂ b₃}
    {y₃ : Loose b₃ b₄} {y₄ : Loose b₄ b₅}
    {f₀ : a₀ ⟶ b₀} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    {f₃ : a₃ ⟶ b₃} {f₄ : a₄ ⟶ b₄} {f₅ : a₅ ⟶ b₅}
    (α₁ : Cell x₁ y₁ f₀ f₁) (α₂ : Cell x₂ y₂ f₁ f₂) (α₃ : Cell m n f₂ f₃)
    (α₄ : Cell x₃ y₃ f₃ f₄) (α₅ : Cell x₄ y₄ f₄ f₅) :
    vcomp (hcomp (hcomp (hcomp α₁ α₂) α₃) (hcomp α₄ α₅))
        (beckChevalleyReassocIso y₁ y₂ n y₃ y₄).inv
        (Category.comp_id f₀) (Category.comp_id f₅) =
      vcomp (beckChevalleyReassocIso x₁ x₂ m x₃ x₄).inv
        (hcomp (hcomp α₁ (hcomp (hcomp α₂ α₃) α₄)) α₅)
        (Category.id_comp f₀) (Category.id_comp f₅) :=
  CellIso.inv_naturality
    (beckChevalleyReassocIso x₁ x₂ m x₃ x₄)
    (beckChevalleyReassocIso y₁ y₂ n y₃ y₄)
    (hcomp (hcomp α₁ (hcomp (hcomp α₂ α₃) α₄)) α₅)
    (hcomp (hcomp (hcomp α₁ α₂) α₃) (hcomp α₄ α₅))
    (hcomp_vcomp_beckChevalleyReassocIso_hom α₁ α₂ α₃ α₄ α₅)
    (Category.comp_id f₀) (Category.comp_id f₅)
    (Category.id_comp f₀) (Category.id_comp f₅)

private theorem topUnitor_vcomp_beckChevalleyReassocIso_hom {a' b' a b : D}
    (x : Loose a' a) (m : Loose a b) (y : Loose b b') :
    vcomp
        (vcomp (leftUnitorInv ((x ⊙ m) ⊙ y))
          (rightUnitorInv (looseId a' ⊙ ((x ⊙ m) ⊙ y)))
          (Category.id_comp _) (Category.id_comp _))
        (beckChevalleyReassocIso (looseId a') x m y (looseId b')).hom
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (hcomp (leftUnitorInv x) (cellId m)) (rightUnitorInv y) := by
  let a₀ : LooseBicat D := ⟨a'⟩; let b₀ : LooseBicat D := ⟨b'⟩
  let a₁ : LooseBicat D := ⟨a⟩; let b₁ : LooseBicat D := ⟨b⟩
  let x' : a₀ ⟶ a₁ := x; let m' : a₁ ⟶ b₁ := m; let y' : b₁ ⟶ b₀ := y
  have hbicat :
      ((λ_ ((x' ≫ m') ≫ y')).inv ≫ (ρ_ (𝟙 a₀ ≫ ((x' ≫ m') ≫ y'))).inv) ≫
          ((α_ (𝟙 a₀) (x' ≫ m') y').inv ▷ 𝟙 b₀ ≫
            (((α_ (𝟙 a₀) x' m').inv ▷ y') ▷ 𝟙 b₀ ≫ (α_ ((𝟙 a₀ ≫ x') ≫ m') y' (𝟙 b₀)).hom)) =
        (((λ_ x').inv ▷ m') ▷ y') ≫ (((𝟙 a₀ ≫ x') ≫ m') ◁ (ρ_ y').inv) := by
    bicategory
  rw [beckChevalleyReassocIso_hom, Globular.comp_def, Globular.comp_def,
    Globular.hcomp_eq_whiskerRight_comp_whiskerLeft (hcomp (leftUnitorInv x) (cellId m))
      (rightUnitorInv y),
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def]
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    a₀, b₀, a₁, b₁, x', m', y'] at hbicat ⊢
  exact hbicat

private theorem beckChevalleyReassocIso_inv_vcomp_botUnitor {x y a b : D}
    (p : Loose x a) (m : Loose a b) (q : Loose b y) :
    vcomp
        (beckChevalleyReassocIso (looseId x) p m q (looseId y)).inv
        (vcomp (rightUnitor (looseId x ⊙ ((p ⊙ m) ⊙ q)))
          (leftUnitor ((p ⊙ m) ⊙ q))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (hcomp (leftUnitor p) (cellId m)) (rightUnitor q) := by
  let x₀ : LooseBicat D := ⟨x⟩; let y₀ : LooseBicat D := ⟨y⟩
  let a₀ : LooseBicat D := ⟨a⟩; let b₀ : LooseBicat D := ⟨b⟩
  let p' : x₀ ⟶ a₀ := p; let m' : a₀ ⟶ b₀ := m; let q' : b₀ ⟶ y₀ := q
  have hbicat :
      ((α_ ((𝟙 x₀ ≫ p') ≫ m') q' (𝟙 y₀)).inv ≫
          ((((α_ (𝟙 x₀) p' m').hom ▷ q') ▷ 𝟙 y₀) ≫ (α_ (𝟙 x₀) (p' ≫ m') q').hom ▷ 𝟙 y₀)) ≫
          ((ρ_ (𝟙 x₀ ≫ ((p' ≫ m') ≫ q'))).hom ≫ (λ_ ((p' ≫ m') ≫ q')).hom) =
        (((𝟙 x₀ ≫ p') ≫ m') ◁ (ρ_ q').hom) ≫ (((λ_ p').hom ▷ m') ▷ q') := by
    bicategory
  rw [beckChevalleyReassocIso_inv, Globular.comp_def, Globular.comp_def,
    Globular.hcomp_eq_whiskerLeft_comp_whiskerRight (hcomp (leftUnitor p) (cellId m))
      (rightUnitor q),
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def]
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    x₀, y₀, a₀, b₀, p', m', q'] at hbicat ⊢
  exact hbicat

private theorem leftUnitorInv_vcomp_commSqComparison_vcomp_leftUnitor
    {a' a x' x : D} {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}
    (s : CommSq h f p u) (F' : Conjoint f) (H : Companion h) (U : Companion u)
    (P' : Conjoint p) :
    vcomp (leftUnitorInv H.loose)
        (vcomp (hcomp F'.unit (cellId H.loose))
          (vcomp (commSqComparison s F' H U P')
            (vcomp (hcomp U.counit (cellId P'.loose)) (leftUnitor P'.loose)
              (Category.comp_id u) (Category.comp_id (𝟙 a)))
            (Category.id_comp u) (Category.id_comp (𝟙 a)))
          s.w.symm (Category.id_comp (𝟙 a)))
        (Category.id_comp (h ≫ p)) (Category.id_comp (𝟙 a)) =
      vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a)) := by
  rw [commSqComparison_def,
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp U.counit (cellId P'.loose)) (leftUnitor P'.loose)
      (f₁₂ := u) (g₁₂ := 𝟙 a) (f₂₃ := u) (g₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp F'.unit (cellId H.loose)) _ (leftUnitor P'.loose)
      (f₁₂ := h ≫ p) (g₁₂ := 𝟙 a) (f₂₃ := u) (g₂₃ := 𝟙 a)
      (hf₁₂ := s.w.symm) (hf' := s.w.symm),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp u) (hg := Category.comp_id (h ≫ p))
      (hh := Category.id_comp (𝟙 a)),
    ← PseudoDoubleCategory.interchange (hf := s.w.symm) (hg := Category.id_comp (h ≫ p))
      (hh := Category.id_comp (𝟙 a)),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp]
  rw [PseudoDoubleCategory.vcomp_assoc F'.counit U.unit U.counit
      (f₁₂ := 𝟙 x') (g₁₂ := h ≫ p) (f₂₃ := u) (g₂₃ := u)
      (hg₁₂ := s.w.symm) (hg' := s.w.symm),
    U.unit_vcomp_counit, ← PseudoDoubleCategory.vcomp_assoc F'.unit F'.counit (unitCell u)
      (f₁₂ := f) (g₁₂ := f) (hg₂₃ := s.w.symm)
      (hf := s.w.symm) (hg := s.w.symm) (hf' := s.w.symm) (hg' := Category.id_comp (h ≫ p)),
    F'.unit_vcomp_counit, vcomp_unitCell_eq f u s.w.symm,
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv H.loose) _ (leftUnitor P'.loose)
      (f₁₂ := h ≫ p) (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

private theorem rightUnitorInv_vcomp_commSqComparison_vcomp_rightUnitor
    {b' b y' y : D} {k : b' ⟶ b} {g : b' ⟶ y'} {q : b ⟶ y} {v : y' ⟶ y}
    (t : CommSq k g q v) (K' : Conjoint k) (G : Companion g) (Q : Companion q)
    (V' : Conjoint v) :
    vcomp (rightUnitorInv K'.loose)
        (vcomp (hcomp (cellId K'.loose) G.unit)
          (vcomp (commSqComparison t.flip K' G Q V')
            (vcomp (hcomp (cellId Q.loose) V'.counit) (rightUnitor Q.loose)
              (Category.comp_id (𝟙 b)) (Category.comp_id v))
            (Category.id_comp (𝟙 b)) (Category.id_comp v))
          (Category.id_comp (𝟙 b)) t.w.symm)
        (Category.id_comp (𝟙 b)) (Category.id_comp (k ≫ q)) =
      vcomp K'.counit Q.unit (Category.id_comp (𝟙 b)) rfl := by
  rw [commSqComparison_def,
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (cellId Q.loose) V'.counit) (rightUnitor Q.loose)
      (f₁₂ := 𝟙 b) (g₁₂ := v) (f₂₃ := 𝟙 b) (g₂₃ := v),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId K'.loose) G.unit) _ (rightUnitor Q.loose)
      (f₁₂ := 𝟙 b) (g₁₂ := k ≫ q) (f₂₃ := 𝟙 b) (g₂₃ := v)
      (hg₁₂ := t.w.symm) (hg' := t.w.symm),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 b))
      (hg := Category.comp_id (g ≫ v)) (hh := Category.id_comp v),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (𝟙 b))
      (hg := (Category.id_comp (g ≫ v)).trans t.w.symm) (hh := t.w.symm),
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.vcomp_assoc (cellId K'.loose) K'.counit Q.unit
      (f₁₂ := 𝟙 b) (g₁₂ := k) (f₂₃ := 𝟙 b) (g₂₃ := g ≫ v)
      (hg₂₃ := t.w) (hg' := (Category.id_comp (g ≫ v)).trans t.w.symm),
    PseudoDoubleCategory.id_vcomp]
  rw [PseudoDoubleCategory.vcomp_assoc G.counit V'.unit V'.counit
      (f₁₂ := g ≫ v) (g₁₂ := 𝟙 y') (f₂₃ := v) (g₂₃ := v),
    V'.unit_vcomp_counit, ← PseudoDoubleCategory.vcomp_assoc G.unit G.counit (unitCell v)
      (f₁₂ := g) (g₁₂ := g)
      (hf := t.w.symm) (hg := t.w.symm)
      (hf' := (Category.id_comp (g ≫ v)).trans t.w.symm) (hg' := t.w.symm),
    G.unit_vcomp_counit, vcomp_unitCell_eq g v t.w.symm,
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv K'.loose) _ (rightUnitor Q.loose)
      (f₁₂ := 𝟙 b) (g₁₂ := k ≫ q),
    PseudoDoubleCategory.rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor]

private theorem ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell
    {a' b' a b x y : D} {h : a' ⟶ a} {k : b' ⟶ b} {p : a ⟶ x} {q : b ⟶ y}
    (H : Companion h) (K' : Conjoint k) (P' : Conjoint p) (Q : Companion q) (m : Loose a b) :
    vcomp (Restriction.ofCompanionConjoint H m K').cell
        (Extension.ofConjointCompanion P' m Q).cell rfl rfl =
      hcomp (hcomp (vcomp H.counit P'.unit rfl (Category.id_comp (𝟙 a))) (cellId m))
        (vcomp K'.counit Q.unit (Category.id_comp (𝟙 b)) rfl) := by
  have hunitor : vcomp (vcomp (rightUnitor (looseId a ⊙ m)) (leftUnitor m)
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) =
      cellId ((looseId a ⊙ m) ⊙ looseId b) := by
    rw [PseudoDoubleCategory.vcomp_assoc (rightUnitor (looseId a ⊙ m)) (leftUnitor m) _
        (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
      ← PseudoDoubleCategory.vcomp_assoc (leftUnitor m) (leftUnitorInv m) _
        (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
      PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp,
      PseudoDoubleCategory.rightUnitor_vcomp_inv]
  rw [Restriction.ofCompanionConjoint_cell_eq, Extension.ofConjointCompanion_cell_eq]
  rw [PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp H.counit (cellId m)) K'.counit)
      (rightUnitor (looseId a ⊙ m)) (leftUnitor m) (f₁₂ := h) (g₁₂ := k)
      (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b)]
  refine (PseudoDoubleCategory.vcomp_assoc
    (hcomp (hcomp H.counit (cellId m)) K'.counit)
    (vcomp (rightUnitor (looseId a ⊙ m)) (leftUnitor m) (Category.id_comp (𝟙 a))
      (Category.id_comp (𝟙 b)))
    (vcomp (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)))
      (hcomp (hcomp P'.unit (cellId m)) Q.unit) (Category.id_comp p) (Category.id_comp q))
    (Category.comp_id h) (Category.comp_id k) (Category.id_comp p) (Category.id_comp q)
    rfl rfl rfl rfl).trans ?_
  rw [← PseudoDoubleCategory.vcomp_assoc
      (vcomp (rightUnitor (looseId a ⊙ m)) (leftUnitor m) _ _)
      (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m)) _ _) _
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    hunitor, PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.interchange (hf := rfl) (hg := Category.id_comp (𝟙 b)) (hh := rfl),
    ← PseudoDoubleCategory.interchange (hf := rfl) (hg := Category.id_comp (𝟙 a))
      (hh := Category.id_comp (𝟙 b)),
    PseudoDoubleCategory.id_vcomp]

private theorem ofConjointCompanion_cell_vcomp_beckChevalleyReassocIso_hom
    {a' b' a b x' y' : D} {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
    (F' : Conjoint f) (H : Companion h) (m : Loose a b) (K' : Conjoint k) (G : Companion g) :
    vcomp (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G).cell
        (beckChevalleyReassocIso F'.loose H.loose m K'.loose G.loose).hom
        (Category.comp_id f) (Category.comp_id g) =
      vcomp (hcomp (hcomp (leftUnitorInv H.loose) (cellId m)) (rightUnitorInv K'.loose))
        (hcomp (hcomp (hcomp F'.unit (cellId H.loose)) (cellId m))
          (hcomp (cellId K'.loose) G.unit))
        (Category.id_comp f) (Category.id_comp g) := by
  rw [Extension.ofConjointCompanion_cell_eq]
  refine (PseudoDoubleCategory.vcomp_assoc
    (vcomp (leftUnitorInv ((H.loose ⊙ m) ⊙ K'.loose))
      (rightUnitorInv (looseId a' ⊙ ((H.loose ⊙ m) ⊙ K'.loose))) _ _)
    (hcomp (hcomp F'.unit (cellId ((H.loose ⊙ m) ⊙ K'.loose))) G.unit)
    (beckChevalleyReassocIso F'.loose H.loose m K'.loose G.loose).hom
    (Category.id_comp f) (Category.id_comp g) (Category.comp_id f) (Category.comp_id g)
    (Category.comp_id f) (Category.comp_id g) (Category.id_comp f) (Category.id_comp g)).trans ?_
  rw [← PseudoDoubleCategory.hcomp_cellId (H.loose ⊙ m) K'.loose,
    ← PseudoDoubleCategory.hcomp_cellId H.loose m,
    hcomp_vcomp_beckChevalleyReassocIso_hom F'.unit (cellId H.loose) (cellId m)
      (cellId K'.loose) G.unit,
    ← PseudoDoubleCategory.vcomp_assoc
      (vcomp (leftUnitorInv _) (rightUnitorInv _) _ _)
      (beckChevalleyReassocIso (looseId a') H.loose m K'.loose (looseId b')).hom _
      (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b'),
    topUnitor_vcomp_beckChevalleyReassocIso_hom]

private theorem beckChevalleyReassocIso_inv_vcomp_ofCompanionConjoint_cell
    {a b x' y' x y : D} {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}
    (U : Companion u) (P' : Conjoint p) (m : Loose a b) (Q : Companion q) (V' : Conjoint v) :
    vcomp (beckChevalleyReassocIso U.loose P'.loose m Q.loose V'.loose).inv
        (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
        (Category.id_comp u) (Category.id_comp v) =
      vcomp (hcomp (hcomp (hcomp U.counit (cellId P'.loose)) (cellId m))
          (hcomp (cellId Q.loose) V'.counit))
        (hcomp (hcomp (leftUnitor P'.loose) (cellId m)) (rightUnitor Q.loose))
        (Category.comp_id u) (Category.comp_id v) := by
  rw [Restriction.ofCompanionConjoint_cell_eq,
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp U.counit (cellId _)) V'.counit)
      (rightUnitor _) (leftUnitor _) (f₁₂ := u) (g₁₂ := v) (f₂₃ := 𝟙 x) (g₂₃ := 𝟙 y),
    ← PseudoDoubleCategory.vcomp_assoc
      (beckChevalleyReassocIso U.loose P'.loose m Q.loose V'.loose).inv
      (hcomp (hcomp U.counit (cellId _)) V'.counit) _ (f₁₂ := u) (g₁₂ := v),
    ← PseudoDoubleCategory.hcomp_cellId (P'.loose ⊙ m) Q.loose,
    ← PseudoDoubleCategory.hcomp_cellId P'.loose m,
    ← beckChevalleyReassocIso_inv_vcomp_hcomp U.counit (cellId P'.loose) (cellId m)
      (cellId Q.loose) V'.counit,
    PseudoDoubleCategory.vcomp_assoc _ _
      (vcomp (rightUnitor _) (leftUnitor _) _ _) (f₂₃ := 𝟙 x) (g₂₃ := 𝟙 y),
    beckChevalleyReassocIso_inv_vcomp_botUnitor]

end Reassoc

namespace Restriction

variable {a' b' a b x' y' x y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}
  {m : Loose a b}

/-- The Beck–Chevalley comparison obtained by descending and then lifting the pasting of
the top restriction and right extension cells around two commuting tight squares. -/
def beckChevalley (R : Restriction h m k) (E : Extension p m q)
    (E' : Extension f R.loose g) (R' : Restriction u E.loose v)
    (s : CommSq h f p u) (t : CommSq k g q v) : Globular E'.loose R'.loose :=
  R'.lift (E'.desc (vcomp R.cell E.cell rfl rfl) s.w.symm t.w.symm)
    (Category.id_comp u) (Category.id_comp v)

/-- Pasting the comparison between its two universal cells recovers the other path around
the commuting squares. -/
@[simp]
theorem cell_vcomp_beckChevalley_vcomp_cell (R : Restriction h m k) (E : Extension p m q)
    (E' : Extension f R.loose g) (R' : Restriction u E.loose v)
    (s : CommSq h f p u) (t : CommSq k g q v) :
    vcomp E'.cell
        (vcomp (R.beckChevalley E E' R' s t) R'.cell
          (Category.id_comp u) (Category.id_comp v)) s.w.symm t.w.symm =
      vcomp R.cell E.cell rfl rfl := by
  rw [beckChevalley, R'.lift_vcomp, E'.vcomp_desc _ s.w.symm t.w.symm]

/-- The universal-cell pasting equation uniquely determines the Beck–Chevalley comparison. -/
theorem beckChevalley_unique (R : Restriction h m k) (E : Extension p m q)
    (E' : Extension f R.loose g) (R' : Restriction u E.loose v)
    (s : CommSq h f p u) (t : CommSq k g q v) (β : Globular E'.loose R'.loose)
    (hβ : vcomp E'.cell (vcomp β R'.cell (Category.id_comp u) (Category.id_comp v))
      s.w.symm t.w.symm = vcomp R.cell E.cell rfl rfl) :
    β = R.beckChevalley E E' R' s t := by
  apply IsCartesianCell.vcomp_ext R'.cell (Category.id_comp u) (Category.id_comp v)
  apply IsOpcartesianCell.vcomp_ext E'.cell s.w.symm t.w.symm
  rw [cell_vcomp_beckChevalley_vcomp_cell]
  exact hβ

/-- Descending after lifting gives the same comparison as lifting after descending. -/
theorem beckChevalley_eq_desc_lift (R : Restriction h m k) (E : Extension p m q)
    (E' : Extension f R.loose g) (R' : Restriction u E.loose v)
    (s : CommSq h f p u) (t : CommSq k g q v) :
    R.beckChevalley E E' R' s t =
      E'.desc (R'.lift (vcomp R.cell E.cell rfl rfl) s.w.symm t.w.symm)
        (Category.comp_id f) (Category.comp_id g) := by
  symm
  apply R.beckChevalley_unique E E' R' s t
  rw [← PseudoDoubleCategory.vcomp_globular_vcomp _ _ _ s.w.symm t.w.symm,
    E'.vcomp_desc, R'.lift_vcomp _ s.w.symm t.w.symm]

/-- When the restriction edges `h`, `k`, `u`, `v` are tight identities and both restrictions
are identity restrictions, the comparison is the identity on the specified extension. -/
@[simp]
theorem beckChevalley_id_restrictions {a b c d : D} {p : a ⟶ c} {q : b ⟶ d}
    {m : Loose a b} (E : Extension p m q) :
    (Restriction.id m).beckChevalley E E (Restriction.id E.loose)
        ⟨by simp⟩ ⟨by simp⟩ = cellId E.loose := by
  symm
  apply (Restriction.id m).beckChevalley_unique E E (Restriction.id E.loose)
  -- Using id_cell leaves E indexed by (Restriction.id m).loose in implicit arguments,
  -- so simp cannot type-check E.loose at its transparency level. Normalize the indices first.
  dsimp only [Restriction.id, Restriction.ofCellIso, CellIso.refl]
  apply (Cell.cast_inj (Category.id_comp p) (Category.id_comp q)).mp
  simp only [PseudoDoubleCategory.cast_vcomp, CellIso.refl_hom,
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]

/-- When the extension edges `f`, `g`, `p`, `q` are tight identities and both extensions
are identity extensions, the comparison is the identity on the specified restriction. -/
@[simp]
theorem beckChevalley_id_extensions {a b c d : D} {h : a ⟶ c} {k : b ⟶ d}
    {m : Loose c d} (R : Restriction h m k) :
    R.beckChevalley (Extension.id m) (Extension.id R.loose) R
        ⟨by simp⟩ ⟨by simp⟩ = cellId R.loose := by
  symm
  apply R.beckChevalley_unique (Extension.id m) (Extension.id R.loose) R
  -- Using id_cell leaves R indexed by (Extension.id m).loose in implicit arguments,
  -- so simp cannot type-check R.cell at its transparency level. Normalize the indices first.
  dsimp only [Extension.id, Extension.ofCellIso, CellIso.refl]
  apply (Cell.cast_inj (Category.comp_id h) (Category.comp_id k)).mp
  simp only [PseudoDoubleCategory.cast_vcomp, CellIso.refl_hom,
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id]

private theorem vcomp_conj_reassoc {a b c d e e' : D}
    {m₀ : Loose a b} {m₁ m₂ : Loose c d} {n₂ n₁ : Loose c d} {m₃ : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {u : c ⟶ e} {v : d ⟶ e'} {hp : a ⟶ e} {kq : b ⟶ e'}
    (E' : Cell m₀ m₁ f g) (r₁ : Globular m₁ m₂) (bc : Globular m₂ n₂) (r₂ : Globular n₂ n₁)
    (R' : Cell n₁ m₃ u v) (hf : f ≫ u = hp) (hg : g ≫ v = kq) :
    vcomp E' (vcomp (vcomp r₁ (vcomp bc r₂ (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _)) R' (Category.id_comp u) (Category.id_comp v))
      hf hg =
      vcomp (vcomp E' r₁ (Category.comp_id f) (Category.comp_id g))
        (vcomp bc (vcomp r₂ R' (Category.id_comp u) (Category.id_comp v))
          (Category.id_comp u) (Category.id_comp v)) hf hg := by
  rw [PseudoDoubleCategory.vcomp_assoc r₁ _ R' (f₁₂ := 𝟙 c) (g₁₂ := 𝟙 d) (f₂₃ := u) (g₂₃ := v),
    PseudoDoubleCategory.vcomp_assoc bc r₂ R' (f₁₂ := 𝟙 c) (g₁₂ := 𝟙 d) (f₂₃ := u) (g₂₃ := v),
    ← PseudoDoubleCategory.vcomp_assoc E' r₁ _ (f₁₂ := f) (g₁₂ := g) (f₂₃ := u) (g₂₃ := v)]

/-- For restrictions and extensions built from companions and conjoints, the two-square
Beck–Chevalley comparison is the loose composite of `commSqComparison s`, `cellId m`, and
`commSqComparison t.flip`, conjugated by `beckChevalleyReassocIso`. -/
theorem ofCompanionConjoint_beckChevalley
    (F' : Conjoint f) (H : Companion h) (K' : Conjoint k) (G : Companion g)
    (P' : Conjoint p) (Q : Companion q) (U : Companion u) (V' : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) :
    (Restriction.ofCompanionConjoint H m K').beckChevalley
        (Extension.ofConjointCompanion P' m Q)
        (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G)
        (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V') s t =
      Globular.comp (beckChevalleyReassocIso F'.loose H.loose m K'.loose G.loose).hom
        (Globular.comp
          (hcomp (hcomp (commSqComparison s F' H U P') (cellId m))
            (commSqComparison t.flip K' G Q V'))
          (beckChevalleyReassocIso U.loose P'.loose m Q.loose V'.loose).inv) := by
  symm
  refine (Restriction.ofCompanionConjoint H m K').beckChevalley_unique
    (Extension.ofConjointCompanion P' m Q)
    (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G)
    (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V') s t _ ?_
  rw [Globular.comp_def, Globular.comp_def]
  refine (vcomp_conj_reassoc
    (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G).cell
    (beckChevalleyReassocIso F'.loose H.loose m K'.loose G.loose).hom
    (hcomp (hcomp (commSqComparison s F' H U P') (cellId m))
      (commSqComparison t.flip K' G Q V'))
    (beckChevalleyReassocIso U.loose P'.loose m Q.loose V'.loose).inv
    (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
    s.w.symm t.w.symm).trans ?_
  rw [ofConjointCompanion_cell_vcomp_beckChevalleyReassocIso_hom F' H m K' G,
    beckChevalleyReassocIso_inv_vcomp_ofCompanionConjoint_cell U P' m Q V']
  refine (PseudoDoubleCategory.vcomp_assoc _ _ _
    (Category.id_comp f) (Category.id_comp g) s.w.symm t.w.symm s.w.symm t.w.symm
    (Category.id_comp (h ≫ p)) (Category.id_comp (k ≫ q))).trans ?_
  rw [← PseudoDoubleCategory.interchange (hf := Category.comp_id u) (hg := Category.id_comp (𝟙 b))
      (hh := Category.comp_id v),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp u) (hg := Category.id_comp (𝟙 b))
      (hh := Category.id_comp v),
    ← PseudoDoubleCategory.interchange (hf := s.w.symm) (hg := Category.id_comp (𝟙 b))
      (hh := t.w.symm),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (h ≫ p))
      (hg := Category.id_comp (𝟙 b)) (hh := Category.id_comp (k ≫ q)),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id u) (hg := Category.id_comp (𝟙 a))
      (hh := Category.comp_id (𝟙 b)),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp u) (hg := Category.id_comp (𝟙 a))
      (hh := Category.id_comp (𝟙 b)),
    ← PseudoDoubleCategory.interchange (hf := s.w.symm) (hg := Category.id_comp (𝟙 a))
      (hh := Category.id_comp (𝟙 b)),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp (h ≫ p))
      (hg := Category.id_comp (𝟙 a)) (hh := Category.id_comp (𝟙 b)),
    leftUnitorInv_vcomp_commSqComparison_vcomp_leftUnitor s,
    rightUnitorInv_vcomp_commSqComparison_vcomp_rightUnitor t,
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.id_vcomp]
  exact (ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell H K' P' Q m).symm

end Restriction

namespace IsEquipment

variable [IsEquipment D]
  {a' b' a b x' y' x y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}

/-- The canonical Beck–Chevalley comparison from extension of restriction to restriction of
extension, for a pair of commuting tight squares. -/
noncomputable def beckChevalley (s : CommSq h f p u) (t : CommSq k g q v)
    (m : Loose a b) :
    Globular (extend f (restrict h m k) g) (restrict u (extend p m q) v) :=
  (Restriction.ofIsCartesianCell (restrictCell h m k)).beckChevalley
    (Extension.ofIsOpcartesianCell (extendCell p m q))
    (Extension.ofIsOpcartesianCell (m := restrict h m k) (extendCell f (restrict h m k) g))
    (Restriction.ofIsCartesianCell (n := extend p m q) (restrictCell u (extend p m q) v)) s t

/-- The chosen comparison is the comparison of the chosen universal cells. -/
theorem beckChevalley_def (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    beckChevalley s t m =
      (Restriction.ofIsCartesianCell (restrictCell h m k)).beckChevalley
        (Extension.ofIsOpcartesianCell (extendCell p m q))
        (Extension.ofIsOpcartesianCell (m := restrict h m k) (extendCell f (restrict h m k) g))
        (Restriction.ofIsCartesianCell (n := extend p m q) (restrictCell u (extend p m q) v))
        s t := (rfl)

/-- The chosen comparison can also be obtained by lifting and then descending. -/
theorem beckChevalley_eq_desc_lift
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    beckChevalley s t m =
      IsOpcartesianCell.desc (extendCell f (restrict h m k) g)
        (IsCartesianCell.lift (restrictCell u (extend p m q) v)
          (vcomp (restrictCell h m k) (extendCell p m q) rfl rfl) s.w.symm t.w.symm)
        (Category.comp_id f) (Category.comp_id g) := by
  rw [beckChevalley_def]
  exact Restriction.beckChevalley_eq_desc_lift _ _ _ _ s t

/-- The pasting equation characterizing the chosen Beck–Chevalley comparison. -/
@[simp]
theorem extendCell_vcomp_beckChevalley_vcomp_restrictCell
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    vcomp (extendCell f (restrict h m k) g)
        (vcomp (beckChevalley s t m) (restrictCell u (extend p m q) v)
          (Category.id_comp u) (Category.id_comp v)) s.w.symm t.w.symm =
      vcomp (restrictCell h m k) (extendCell p m q) rfl rfl := by
  rw [beckChevalley_def]
  -- Cell projections do not determine their bundled universal cells during elaboration.
  exact Restriction.cell_vcomp_beckChevalley_vcomp_cell
    (Restriction.ofIsCartesianCell (restrictCell h m k))
    (Extension.ofIsOpcartesianCell (extendCell p m q))
    (Extension.ofIsOpcartesianCell (m := restrict h m k) (extendCell f (restrict h m k) g))
    (Restriction.ofIsCartesianCell (n := extend p m q) (restrictCell u (extend p m q) v)) s t

/-- Uniqueness of the chosen Beck–Chevalley comparison from its pasting equation. -/
theorem beckChevalley_unique (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b)
    (β : Globular (extend f (restrict h m k) g) (restrict u (extend p m q) v))
    (hβ : vcomp (extendCell f (restrict h m k) g)
      (vcomp β (restrictCell u (extend p m q) v)
        (Category.id_comp u) (Category.id_comp v)) s.w.symm t.w.symm =
      vcomp (restrictCell h m k) (extendCell p m q) rfl rfl) :
    β = beckChevalley s t m := by
  rw [beckChevalley_def]
  -- The loose-arrow types of β do not determine the bundled universal cells.
  exact Restriction.beckChevalley_unique (Restriction.ofIsCartesianCell (restrictCell h m k))
    (Extension.ofIsOpcartesianCell (extendCell p m q))
    (Extension.ofIsOpcartesianCell (m := restrict h m k) (extendCell f (restrict h m k) g))
    (Restriction.ofIsCartesianCell (n := extend p m q) (restrictCell u (extend p m q) v)) s t β hβ

/-- Beck–Chevalley comparison is natural in the loose arrow. -/
theorem beckChevalley_naturality (s : CommSq h f p u) (t : CommSq k g q v)
    {m n : Loose a b} (α : Globular m n) :
    Globular.comp (extendMap f g (restrictMap h k α)) (beckChevalley s t n) =
      Globular.comp (beckChevalley s t m) (restrictMap u v (extendMap p q α)) := by
  apply IsCartesianCell.vcomp_ext (restrictCell u (extend p n q) v)
    (Category.id_comp u) (Category.id_comp v)
  apply IsOpcartesianCell.vcomp_ext (extendCell f (restrict h m k) g) s.w.symm t.w.symm
  simp only [Globular.comp_def, PseudoDoubleCategory.globular_vcomp_vcomp]
  -- Each pasting is the restriction cell, followed by α and the extension cell.
  calc
    _ = vcomp (restrictMap h k α)
        (vcomp (restrictCell h n k) (extendCell p n q) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) := by
      rw [← PseudoDoubleCategory.vcomp_globular_vcomp _ _ _ s.w.symm t.w.symm,
        extendCell_vcomp_extendMap]
      simp only [PseudoDoubleCategory.globular_vcomp_vcomp,
        extendCell_vcomp_beckChevalley_vcomp_restrictCell]
    _ = vcomp (restrictCell h m k)
        (vcomp α (extendCell p n q) (Category.id_comp p) (Category.id_comp q)) rfl rfl := by
      rw [← PseudoDoubleCategory.globular_vcomp_vcomp _ _ _ rfl rfl,
        restrictMap_vcomp_restrictCell]
      exact PseudoDoubleCategory.vcomp_globular_vcomp _ _ _ rfl rfl
    _ = _ := by
      rw [restrictMap_vcomp_restrictCell,
        ← PseudoDoubleCategory.vcomp_vcomp_globular (beckChevalley s t m) _ _,
        ← PseudoDoubleCategory.vcomp_vcomp_globular _ _ _ s.w.symm t.w.symm,
        extendCell_vcomp_beckChevalley_vcomp_restrictCell]
      simp only [PseudoDoubleCategory.vcomp_vcomp_globular, extendCell_vcomp_extendMap]

/-- The square Beck–Chevalley comparison cell `f^* ⊙ h_! ⟶ u_! ⊙ p^*` using the chosen
companions and conjoints in an equipment. -/
noncomputable def commSqComparison (s : CommSq h f p u) :
    Globular ((Conjoint.choose f).loose ⊙ (Companion.choose h).loose)
      ((Companion.choose u).loose ⊙ (Conjoint.choose p).loose) :=
  TauCeti.commSqComparison s (Conjoint.choose f) (Companion.choose h)
    (Companion.choose u) (Conjoint.choose p)

/-- The chosen square comparison is `TauCeti.commSqComparison` for the chosen companions and
conjoints. -/
theorem commSqComparison_def (s : CommSq h f p u) :
    commSqComparison s =
      TauCeti.commSqComparison s (Conjoint.choose f) (Companion.choose h)
        (Companion.choose u) (Conjoint.choose p) := (rfl)

/-- In an equipment, `IsEquipment.commSqComparison` is the mate of the canonical comparison
isomorphism between the chosen composite companions. -/
theorem commSqComparison_eq_mateEquiv (s : CommSq h f p u) :
    commSqComparison s =
      Bicategory.mateEquiv
        ((Companion.choose f).adjunction (Conjoint.choose f))
        ((Companion.choose p).adjunction (Conjoint.choose p))
        ((((Companion.choose h).comp (Companion.choose p)).cast s.w).uniqueUpToIso
          ((Companion.choose f).comp (Companion.choose u))).hom :=
  TauCeti.commSqComparison_eq_mateEquiv s (Companion.choose f) (Conjoint.choose f)
    (Companion.choose h) (Companion.choose u) (Companion.choose p) (Conjoint.choose p)

/-- Under the chosen companion–conjoint formulas for restriction and extension, the
Beck–Chevalley comparison `beckChevalley s t m` is the loose composite of
`commSqComparison s`, `cellId m`, and `commSqComparison t.flip`, conjugated by
`beckChevalleyReassocIso`. -/
theorem beckChevalley_eq_hcomp_commSqComparison
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    beckChevalley s t m =
      Globular.comp
        (beckChevalleyReassocIso (Conjoint.choose f).loose (Companion.choose h).loose m
          (Conjoint.choose k).loose (Companion.choose g).loose).hom
        (Globular.comp
          (hcomp (hcomp (commSqComparison s) (cellId m)) (commSqComparison t.flip))
          (beckChevalleyReassocIso (Companion.choose u).loose (Conjoint.choose p).loose m
            (Companion.choose q).loose (Conjoint.choose v).loose).inv) := by
  symm
  apply beckChevalley_unique
  rw [restrictCell_eq_ofCompanionConjoint, restrictCell_eq_ofCompanionConjoint,
    extendCell_eq_ofConjointCompanion, extendCell_eq_ofConjointCompanion,
    commSqComparison_def, commSqComparison_def,
    ← Restriction.ofCompanionConjoint_beckChevalley
      (Conjoint.choose f) (Companion.choose h) (Conjoint.choose k) (Companion.choose g)
      (Conjoint.choose p) (Companion.choose q) (Companion.choose u) (Conjoint.choose v) s t]
  exact Restriction.cell_vcomp_beckChevalley_vcomp_cell
    (Restriction.ofCompanionConjoint (Companion.choose h) m (Conjoint.choose k))
    (Extension.ofConjointCompanion (Conjoint.choose p) m (Companion.choose q))
    (Extension.ofConjointCompanion (Conjoint.choose f) (restrict h m k) (Companion.choose g))
    (Restriction.ofCompanionConjoint (Companion.choose u) (extend p m q) (Conjoint.choose v))
    s t

/-- Conjugating `IsEquipment.beckChevalley s t m` by `beckChevalleyReassocIso` recovers the
loose composite `hcomp (hcomp (commSqComparison s) (cellId m)) (commSqComparison t.flip)`. -/
theorem beckChevalleyReassocIso_inv_comp_beckChevalley_comp_hom
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    Globular.comp
        (beckChevalleyReassocIso (Conjoint.choose f).loose (Companion.choose h).loose m
          (Conjoint.choose k).loose (Companion.choose g).loose).inv
        (Globular.comp (beckChevalley s t m)
          (beckChevalleyReassocIso (Companion.choose u).loose (Conjoint.choose p).loose m
            (Companion.choose q).loose (Conjoint.choose v).loose).hom) =
      hcomp (hcomp (commSqComparison s) (cellId m)) (commSqComparison t.flip) := by
  dsimp only [restrict, extend]
  rw [beckChevalley_eq_hcomp_commSqComparison, Globular.comp_def, Globular.comp_def,
    Globular.comp_def, Globular.comp_def]
  rw [PseudoDoubleCategory.vcomp_assoc
        (beckChevalleyReassocIso (Conjoint.choose f).loose (Companion.choose h).loose m
          (Conjoint.choose k).loose (Companion.choose g).loose).hom _ _
        (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _),
    ← PseudoDoubleCategory.vcomp_assoc
        (beckChevalleyReassocIso (Conjoint.choose f).loose (Companion.choose h).loose m
          (Conjoint.choose k).loose (Companion.choose g).loose).inv
        (beckChevalleyReassocIso (Conjoint.choose f).loose (Companion.choose h).loose m
          (Conjoint.choose k).loose (Companion.choose g).loose).hom _
        (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _),
    CellIso.inv_hom_id, PseudoDoubleCategory.id_vcomp,
    PseudoDoubleCategory.vcomp_assoc _ _
      (beckChevalleyReassocIso (Companion.choose u).loose (Conjoint.choose p).loose m
        (Companion.choose q).loose (Conjoint.choose v).loose).hom
      (f₁₂ := 𝟙 _) (g₁₂ := 𝟙 _) (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _),
    CellIso.inv_hom_id, PseudoDoubleCategory.vcomp_id]

end IsEquipment

end TauCeti
