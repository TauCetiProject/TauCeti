/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Sliding.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp

/-!
# Composition compatibility for sliding along companions and conjoints

This module establishes compatibility of the single-frame and double-frame sliding
equivalences from `TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Sliding.Basic`
with both tight composition (`vcomp`, using `Companion.comp` and `Conjoint.comp`) and
loose composition (`hcomp`) of cells.

## Main declarations

* Single-frame tight-composition laws: `Companion.slideLeftEquiv_comp_vcomp`,
  `Companion.slideRightEquiv_comp_vcomp`, `Conjoint.slideLeftEquiv_comp_vcomp`,
  `Conjoint.slideRightEquiv_comp_vcomp`.
* Single-frame loose-composition laws: `Companion.slideLeftEquiv_hcomp`,
  `Companion.slideRightEquiv_hcomp`, `Conjoint.slideLeftEquiv_hcomp`,
  `Conjoint.slideRightEquiv_hcomp`, together with middle-frame factorizations
  `Companion.hcomp_eq_slideLeftEquiv_vcomp_slideRightEquiv` and
  `Conjoint.hcomp_eq_slideRightEquiv_vcomp_slideLeftEquiv`.
* Double-sliding tight-composition laws: `Companion.slideEquiv_comp_vcomp`,
  `Companion.slideConjointEquiv_comp_vcomp`, `Conjoint.slideCompanionEquiv_comp_vcomp`,
  `Conjoint.slideEquiv_comp_vcomp`.
* Double-sliding loose-composition laws: `Companion.slideEquiv_hcomp`,
  `Companion.slideConjointEquiv_hcomp`, `Conjoint.slideCompanionEquiv_hcomp`,
  `Conjoint.slideEquiv_hcomp`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.5 and Appendix C.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace Companion

/-! ### Single-frame composition laws for companions -/

/-- Left companion sliding along a composite companion `F.comp F'` of a tight composite
`vcomp α β` factors as left sliding of `α` and `β` followed by
`associatorInv F.loose F'.loose p`. -/
theorem slideLeftEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'} {hg' : b ⟶ e'}
    (F : Companion f) (F' : Companion f') (α : Cell m n f g) (β : Cell n p f' g')
    (hg : g ≫ g' = hg' := by cat_disch) :
    (F.comp F').slideLeftEquiv (vcomp α β rfl hg) =
      vcomp (vcomp (F.slideLeftEquiv α) (hcomp (cellId F.loose) (F'.slideLeftEquiv β))
          (Category.id_comp _) hg)
        (associatorInv F.loose F'.loose p) (Category.comp_id _) (Category.comp_id _) := by
  have hreassoc :
      vcomp (hcomp (cellId F.loose) (F'.slideLeftEquiv β)) (associatorInv F.loose F'.loose p)
          (Category.comp_id _) (Category.comp_id _) =
        vcomp (hcomp (rightUnitorInv F.loose) (cellId n)) (hcomp (hcomp (cellId F.loose) F'.unit) β)
          (Category.id_comp _) (Category.id_comp _) := by
    simp only [slideLeftEquiv_apply]
    rw [hcomp_vcomp_eq_cellId_hcomp_vcomp,
      vcomp_vcomp_globular (hcomp (cellId F.loose) (leftUnitorInv n)),
      PseudoDoubleCategory.associatorInv_naturality (cellId F.loose) F'.unit β,
      ← globular_vcomp_vcomp (hcomp (cellId F.loose) (leftUnitorInv n)),
      triangle_assoc_comp_left_inv]
  rw [slideLeftEquiv_apply]
  simp only [comp_loose, comp_unit]
  symm
  calc
    vcomp (vcomp (F.slideLeftEquiv α) (hcomp (cellId F.loose) (F'.slideLeftEquiv β))
          (Category.id_comp _) hg)
        (associatorInv F.loose F'.loose p) (Category.comp_id _) (Category.comp_id _)
      = vcomp (F.slideLeftEquiv α)
          (vcomp (hcomp (cellId F.loose) (F'.slideLeftEquiv β)) (associatorInv F.loose F'.loose p)
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) hg := by
          rw [vcomp_vcomp_globular]
    _ = vcomp (leftUnitorInv m)
          (vcomp (vcomp (hcomp F.unit α) (hcomp (rightUnitorInv F.loose) (cellId n))
              (Category.comp_id _) (Category.comp_id _))
            (hcomp (hcomp (cellId F.loose) F'.unit) β) (Category.id_comp _) hg)
          (Category.id_comp _) (Category.id_comp _) := by
          rw [hreassoc, slideLeftEquiv_apply, globular_vcomp_vcomp (leftUnitorInv m),
            ← vcomp_globular_vcomp (hcomp F.unit α)]
    _ = vcomp (leftUnitorInv m)
          (hcomp (vcomp (vcomp F.unit (rightUnitorInv F.loose)
                (Category.comp_id _) (Category.comp_id _))
              (hcomp (cellId F.loose) F'.unit) (Category.id_comp _) rfl)
            (vcomp α β rfl hg))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [← PseudoDoubleCategory.interchange (hg := Category.comp_id f),
            PseudoDoubleCategory.vcomp_id, ← PseudoDoubleCategory.interchange (hg := rfl)]

/-- Right companion sliding along a composite companion `G.comp G'` of a tight composite
`vcomp α β` factors as `associatorInv m G.loose G'.loose` followed by right sliding of `α`
and `β`. -/
theorem slideRightEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'} {hf' : a ⟶ e}
    (G : Companion g) (G' : Companion g') (α : Cell m n f g) (β : Cell n p f' g')
    (hf : f ≫ f' = hf' := by cat_disch) :
    (G.comp G').slideRightEquiv (vcomp α β hf rfl) =
      vcomp (associatorInv m G.loose G'.loose)
        (vcomp (hcomp (G.slideRightEquiv α) (cellId G'.loose)) (G'.slideRightEquiv β)
          hf (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  have hreassoc :
      vcomp (associatorInv m G.loose G'.loose) (hcomp (G.slideRightEquiv α) (cellId G'.loose))
          (Category.id_comp _) (Category.id_comp _) =
        vcomp (hcomp α (hcomp G.counit (cellId G'.loose))) (hcomp (cellId n) (leftUnitor G'.loose))
          (Category.comp_id _) (Category.comp_id _) := by
    simp only [slideRightEquiv_apply]
    rw [hcomp_vcomp_eq_vcomp_hcomp_cellId,
      ← globular_vcomp_vcomp (associatorInv m G.loose G'.loose),
      ← PseudoDoubleCategory.associatorInv_naturality α G.counit (cellId G'.loose),
      vcomp_globular_vcomp (hcomp α (hcomp G.counit (cellId G'.loose))),
      triangle_assoc_comp_right]
  rw [slideRightEquiv_apply]
  simp only [comp_loose, comp_counit]
  symm
  calc
    vcomp (associatorInv m G.loose G'.loose)
        (vcomp (hcomp (G.slideRightEquiv α) (cellId G'.loose)) (G'.slideRightEquiv β)
          hf (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _)
      = vcomp (vcomp (associatorInv m G.loose G'.loose)
            (hcomp (G.slideRightEquiv α) (cellId G'.loose))
            (Category.id_comp _) (Category.id_comp _))
          (G'.slideRightEquiv β) hf (Category.id_comp _) := by
          rw [← globular_vcomp_vcomp]
    _ = vcomp (vcomp (vcomp (hcomp α (hcomp G.counit (cellId G'.loose)))
            (hcomp (cellId n) (leftUnitor G'.loose))
            (Category.comp_id _) (Category.comp_id _))
          (hcomp β G'.counit) hf (Category.id_comp _))
          (rightUnitor p) (Category.comp_id _) (Category.comp_id _) := by
          rw [hreassoc, slideRightEquiv_apply, ← vcomp_vcomp_globular]
    _ = vcomp (hcomp (vcomp α β hf rfl)
            (vcomp (vcomp (hcomp G.counit (cellId G'.loose)) (leftUnitor G'.loose)
                (Category.comp_id _) (Category.comp_id _))
              G'.counit rfl (Category.comp_id _)))
          (rightUnitor p) (Category.comp_id _) (Category.comp_id _) := by
          rw [← PseudoDoubleCategory.interchange (hg := Category.comp_id g),
            PseudoDoubleCategory.vcomp_id, ← PseudoDoubleCategory.interchange (hg := rfl)]

/-- Left companion sliding of a loose composite `hcomp α β` factors through left sliding of `α`
followed by `associator F.loose n n'`. -/
theorem slideLeftEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Companion f) (α : Cell m n f g) (β : Cell m' n' g h) :
    F.slideLeftEquiv (hcomp α β) =
      vcomp (hcomp (F.slideLeftEquiv α) β) (associator F.loose n n')
        (Category.comp_id _) (Category.comp_id _) := by
  simp only [slideLeftEquiv_apply]
  rw [hcomp_vcomp_eq_hcomp_cellId_vcomp, globular_vcomp_vcomp (hcomp (leftUnitorInv m) (cellId m')),
    PseudoDoubleCategory.associator_naturality F.unit α β,
    ← globular_vcomp_vcomp (hcomp (leftUnitorInv m) (cellId m')),
    ← leftUnitorInv_looseComp]

/-- Right companion sliding of a loose composite `hcomp α β` factors through
`associator m m' H.loose` followed by right sliding of `β`. -/
theorem slideRightEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (H : Companion h) (α : Cell m n f g) (β : Cell m' n' g h) :
    H.slideRightEquiv (hcomp α β) =
      vcomp (associator m m' H.loose) (hcomp α (H.slideRightEquiv β))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [slideRightEquiv_apply]
  rw [hcomp_vcomp_eq_vcomp_cellId_hcomp, ← vcomp_vcomp_globular (associator m m' H.loose),
    ← PseudoDoubleCategory.associator_naturality α β H.counit,
    vcomp_vcomp_globular (hcomp (hcomp α β) H.counit), ← associatorInv_vcomp_rightUnitor,
    ← Globular.vcomp_assoc, PseudoDoubleCategory.associator_vcomp_inv,
    PseudoDoubleCategory.id_vcomp]

/-- Factor horizontal composition `hcomp α β` through the middle companion `G`. -/
theorem hcomp_eq_slideLeftEquiv_vcomp_slideRightEquiv {a b c a' b' c' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} (G : Companion g)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    hcomp α β =
      vcomp (hcomp (cellId m) (G.slideLeftEquiv β))
        (vcomp (associatorInv m G.loose n') (hcomp (G.slideRightEquiv α) (cellId n'))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.comp_id _) := by
  have hreassoc :
      vcomp (hcomp (cellId m) (G.slideLeftEquiv β)) (associatorInv m G.loose n')
          (Category.comp_id _) (Category.comp_id _) =
        vcomp (hcomp (rightUnitorInv m) (cellId m')) (hcomp (hcomp (cellId m) G.unit) β)
          (Category.id_comp _) (Category.id_comp _) := by
    simp only [slideLeftEquiv_apply]
    rw [hcomp_vcomp_eq_cellId_hcomp_vcomp,
      vcomp_vcomp_globular (hcomp (cellId m) (leftUnitorInv m')),
      PseudoDoubleCategory.associatorInv_naturality (cellId m) G.unit β,
      ← globular_vcomp_vcomp (hcomp (cellId m) (leftUnitorInv m')), triangle_assoc_comp_left_inv]
  have hcancel :
      vcomp (hcomp (hcomp (cellId m) G.unit) β) (hcomp (hcomp α G.counit) (cellId n'))
          (Category.id_comp f) (Category.comp_id h) =
        hcomp (hcomp α (unitCell g)) β := by
    rw [← PseudoDoubleCategory.interchange (hg := Category.comp_id g),
      ← PseudoDoubleCategory.interchange (cellId m) α G.unit G.counit (hg := Category.id_comp g),
      PseudoDoubleCategory.id_vcomp, PseudoDoubleCategory.vcomp_id, G.unit_vcomp_counit]
  symm
  calc
    vcomp (hcomp (cellId m) (G.slideLeftEquiv β))
        (vcomp (associatorInv m G.loose n') (hcomp (G.slideRightEquiv α) (cellId n'))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.comp_id _)
      = vcomp (vcomp (hcomp (cellId m) (G.slideLeftEquiv β)) (associatorInv m G.loose n')
            (Category.comp_id _) (Category.comp_id _))
          (hcomp (G.slideRightEquiv α) (cellId n')) (Category.id_comp _) (Category.comp_id _) := by
          rw [← vcomp_globular_vcomp]
    _ = vcomp (vcomp (hcomp (rightUnitorInv m) (cellId m')) (hcomp (hcomp (cellId m) G.unit) β)
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (hcomp (hcomp α G.counit) (cellId n')) (hcomp (rightUnitor n) (cellId n'))
            (Category.comp_id _) (Category.comp_id _))
          (Category.id_comp _) (Category.comp_id _) := by
          rw [hreassoc, slideRightEquiv_apply, hcomp_vcomp_eq_vcomp_hcomp_cellId]
    _ = vcomp (vcomp (hcomp (rightUnitorInv m) (cellId m')) (hcomp (hcomp α (unitCell g)) β)
            (Category.id_comp _) (Category.id_comp _))
          (hcomp (rightUnitor n) (cellId n')) (Category.comp_id _) (Category.comp_id _) := by
          rw [globular_vcomp_vcomp (hcomp (rightUnitorInv m) (cellId m')),
            ← vcomp_vcomp_globular (hcomp (hcomp (cellId m) G.unit) β), hcancel,
            ← vcomp_vcomp_globular (hcomp (rightUnitorInv m) (cellId m'))]
    _ = hcomp α β := by
          rw [← PseudoDoubleCategory.interchange (hg := Category.id_comp _),
            PseudoDoubleCategory.id_vcomp,
            ← PseudoDoubleCategory.interchange (hg := Category.comp_id _),
            PseudoDoubleCategory.vcomp_id,
            rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor α]

end Companion

namespace Conjoint

/-! ### Single-frame composition laws for conjoints -/

/-- Left conjoint sliding along a composite conjoint `F.comp F'` of a tight composite
`vcomp α β` factors as `associator F'.loose F.loose m` followed by left sliding of `α` and `β`. -/
theorem slideLeftEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'} {hg' : b ⟶ e'}
    (F : Conjoint f) (F' : Conjoint f') (α : Cell m n f g) (β : Cell n p f' g')
    (hg : g ≫ g' = hg' := by cat_disch) :
    (F.comp F').slideLeftEquiv (vcomp α β rfl hg) =
      vcomp (associator F'.loose F.loose m)
        (vcomp (hcomp (cellId F'.loose) (F.slideLeftEquiv α)) (F'.slideLeftEquiv β)
          (Category.id_comp _) hg)
        (Category.id_comp _) (Category.id_comp _) := by
  have hreassoc :
      vcomp (associator F'.loose F.loose m) (hcomp (cellId F'.loose) (F.slideLeftEquiv α))
          (Category.id_comp _) (Category.id_comp _) =
        vcomp (hcomp (hcomp (cellId F'.loose) F.counit) α) (hcomp (rightUnitor F'.loose) (cellId n))
          (Category.comp_id _) (Category.comp_id _) := by
    simp only [slideLeftEquiv_apply]
    rw [hcomp_vcomp_eq_cellId_hcomp_vcomp,
      ← globular_vcomp_vcomp (associator F'.loose F.loose m),
      ← PseudoDoubleCategory.associator_naturality (cellId F'.loose) F.counit α,
      vcomp_globular_vcomp (hcomp (hcomp (cellId F'.loose) F.counit) α),
      PseudoDoubleCategory.triangle]
  rw [slideLeftEquiv_apply]
  simp only [comp_loose, comp_counit]
  symm
  calc
    vcomp (associator F'.loose F.loose m)
        (vcomp (hcomp (cellId F'.loose) (F.slideLeftEquiv α)) (F'.slideLeftEquiv β)
          (Category.id_comp _) hg)
        (Category.id_comp _) (Category.id_comp _)
      = vcomp (vcomp (associator F'.loose F.loose m)
            (hcomp (cellId F'.loose) (F.slideLeftEquiv α))
            (Category.id_comp _) (Category.id_comp _))
          (F'.slideLeftEquiv β) (Category.id_comp _) hg := by
          rw [← globular_vcomp_vcomp]
    _ = vcomp (vcomp (vcomp (hcomp (hcomp (cellId F'.loose) F.counit) α)
            (hcomp (rightUnitor F'.loose) (cellId n))
            (Category.comp_id _) (Category.comp_id _))
          (hcomp F'.counit β) (Category.id_comp _) hg)
          (leftUnitor p) (Category.comp_id _) (Category.comp_id _) := by
          rw [hreassoc, slideLeftEquiv_apply, ← vcomp_vcomp_globular]
    _ = vcomp (hcomp (vcomp (vcomp (hcomp (cellId F'.loose) F.counit) (rightUnitor F'.loose)
                (Category.comp_id _) (Category.comp_id _))
              F'.counit (Category.comp_id _) rfl)
            (vcomp α β rfl hg))
          (leftUnitor p) (Category.comp_id _) (Category.comp_id _) := by
          rw [← PseudoDoubleCategory.interchange (hg := Category.comp_id f),
            PseudoDoubleCategory.vcomp_id, ← PseudoDoubleCategory.interchange (hg := rfl)]

/-- Right conjoint sliding along a composite conjoint `G.comp G'` of a tight composite
`vcomp α β` factors as right sliding of `α` and `β` followed by `associator p G'.loose G.loose`. -/
theorem slideRightEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'} {hf' : a ⟶ e}
    (G : Conjoint g) (G' : Conjoint g') (α : Cell m n f g) (β : Cell n p f' g')
    (hf : f ≫ f' = hf' := by cat_disch) :
    (G.comp G').slideRightEquiv (vcomp α β hf rfl) =
      vcomp (G.slideRightEquiv α)
        (vcomp (hcomp (G'.slideRightEquiv β) (cellId G.loose)) (associator p G'.loose G.loose)
          (Category.comp_id _) (Category.comp_id _))
        hf (Category.id_comp _) := by
  have hreassoc :
      vcomp (hcomp (G'.slideRightEquiv β) (cellId G.loose)) (associator p G'.loose G.loose)
          (Category.comp_id _) (Category.comp_id _) =
        vcomp (hcomp (cellId n) (leftUnitorInv G.loose)) (hcomp β (hcomp G'.unit (cellId G.loose)))
          (Category.id_comp _) (Category.id_comp _) := by
    simp only [slideRightEquiv_apply]
    rw [hcomp_vcomp_eq_hcomp_cellId_vcomp,
      vcomp_vcomp_globular (hcomp (rightUnitorInv n) (cellId G.loose)),
      PseudoDoubleCategory.associator_naturality β G'.unit (cellId G.loose),
      ← globular_vcomp_vcomp (hcomp (rightUnitorInv n) (cellId G.loose)),
      triangle_assoc_comp_right_inv]
  rw [slideRightEquiv_apply]
  simp only [comp_loose, comp_unit]
  symm
  calc
    vcomp (G.slideRightEquiv α)
        (vcomp (hcomp (G'.slideRightEquiv β) (cellId G.loose)) (associator p G'.loose G.loose)
          (Category.comp_id _) (Category.comp_id _))
        hf (Category.id_comp _)
      = vcomp (rightUnitorInv m)
          (vcomp (vcomp (hcomp α G.unit) (hcomp (cellId n) (leftUnitorInv G.loose))
              (Category.comp_id _) (Category.comp_id _))
            (hcomp β (hcomp G'.unit (cellId G.loose))) hf (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [hreassoc, slideRightEquiv_apply, globular_vcomp_vcomp (rightUnitorInv m),
            ← vcomp_globular_vcomp (hcomp α G.unit)]
    _ = vcomp (rightUnitorInv m)
          (hcomp (vcomp α β hf rfl)
            (vcomp (vcomp G.unit (leftUnitorInv G.loose)
                (Category.comp_id _) (Category.comp_id _))
              (hcomp G'.unit (cellId G.loose)) rfl (Category.id_comp _)))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [← PseudoDoubleCategory.interchange (hg := Category.comp_id g),
            PseudoDoubleCategory.vcomp_id, ← PseudoDoubleCategory.interchange (hg := rfl)]

/-- Left conjoint sliding of a loose composite `hcomp α β` factors through
`associatorInv F.loose m m'` followed by left sliding of `α`. -/
theorem slideLeftEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Conjoint f) (α : Cell m n f g) (β : Cell m' n' g h) :
    F.slideLeftEquiv (hcomp α β) =
      vcomp (associatorInv F.loose m m') (hcomp (F.slideLeftEquiv α) β)
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [slideLeftEquiv_apply]
  rw [hcomp_vcomp_eq_vcomp_hcomp_cellId, ← globular_vcomp_vcomp (associatorInv F.loose m m'),
    ← PseudoDoubleCategory.associatorInv_naturality F.counit α β,
    vcomp_globular_vcomp (hcomp F.counit (hcomp α β)),
    ← leftUnitor_looseComp]

/-- Right conjoint sliding of a loose composite `hcomp α β` factors through right sliding of `β`
followed by `associatorInv n n' H.loose`. -/
theorem slideRightEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (H : Conjoint h) (α : Cell m n f g) (β : Cell m' n' g h) :
    H.slideRightEquiv (hcomp α β) =
      vcomp (hcomp α (H.slideRightEquiv β)) (associatorInv n n' H.loose)
        (Category.comp_id _) (Category.comp_id _) := by
  simp only [slideRightEquiv_apply]
  rw [hcomp_vcomp_eq_cellId_hcomp_vcomp,
    globular_vcomp_vcomp (hcomp (cellId m) (rightUnitorInv m')),
    PseudoDoubleCategory.associatorInv_naturality α β H.unit,
    ← globular_vcomp_vcomp (hcomp (cellId m) (rightUnitorInv m')),
    ← rightUnitorInv_vcomp_associator, Globular.vcomp_assoc,
    PseudoDoubleCategory.associator_vcomp_inv, PseudoDoubleCategory.vcomp_id]

/-- Factor horizontal composition `hcomp α β` through the middle conjoint `G`. -/
theorem hcomp_eq_slideRightEquiv_vcomp_slideLeftEquiv {a b c a' b' c' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} (G : Conjoint g)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    hcomp α β =
      vcomp (hcomp (G.slideRightEquiv α) (cellId m'))
        (vcomp (associator n G.loose m') (hcomp (cellId n) (G.slideLeftEquiv β))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.id_comp _) := by
  have hreassoc :
      vcomp (hcomp (G.slideRightEquiv α) (cellId m')) (associator n G.loose m')
          (Category.comp_id _) (Category.comp_id _) =
        vcomp (hcomp (cellId m) (leftUnitorInv m')) (hcomp α (hcomp G.unit (cellId m')))
          (Category.id_comp _) (Category.id_comp _) := by
    simp only [slideRightEquiv_apply]
    rw [hcomp_vcomp_eq_hcomp_cellId_vcomp,
      vcomp_vcomp_globular (hcomp (rightUnitorInv m) (cellId m')),
      PseudoDoubleCategory.associator_naturality α G.unit (cellId m'),
      ← globular_vcomp_vcomp (hcomp (rightUnitorInv m) (cellId m')), triangle_assoc_comp_right_inv]
  have hcancel :
      vcomp (hcomp α (hcomp G.unit (cellId m'))) (hcomp (cellId n) (hcomp G.counit β))
          (Category.comp_id f) (Category.id_comp h) =
        hcomp α (hcomp (unitCell g) β) := by
    rw [← PseudoDoubleCategory.interchange (hg := Category.comp_id g),
      ← PseudoDoubleCategory.interchange G.unit G.counit (cellId m') β (hg := Category.id_comp g),
      PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp, G.unit_vcomp_counit]
  symm
  calc
    vcomp (hcomp (G.slideRightEquiv α) (cellId m'))
        (vcomp (associator n G.loose m') (hcomp (cellId n) (G.slideLeftEquiv β))
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id _) (Category.id_comp _)
      = vcomp (vcomp (hcomp (G.slideRightEquiv α) (cellId m')) (associator n G.loose m')
            (Category.comp_id _) (Category.comp_id _))
          (hcomp (cellId n) (G.slideLeftEquiv β)) (Category.comp_id _) (Category.id_comp _) := by
          rw [← vcomp_globular_vcomp]
    _ = vcomp (vcomp (hcomp (cellId m) (leftUnitorInv m')) (hcomp α (hcomp G.unit (cellId m')))
            (Category.id_comp _) (Category.id_comp _))
          (vcomp (hcomp (cellId n) (hcomp G.counit β)) (hcomp (cellId n) (leftUnitor n'))
            (Category.comp_id _) (Category.comp_id _))
          (Category.comp_id _) (Category.id_comp _) := by
          rw [hreassoc, slideLeftEquiv_apply, hcomp_vcomp_eq_vcomp_cellId_hcomp]
    _ = vcomp (vcomp (hcomp (cellId m) (leftUnitorInv m')) (hcomp α (hcomp (unitCell g) β))
            (Category.id_comp _) (Category.id_comp _))
          (hcomp (cellId n) (leftUnitor n')) (Category.comp_id _) (Category.comp_id _) := by
          rw [globular_vcomp_vcomp (hcomp (cellId m) (leftUnitorInv m')),
            ← vcomp_vcomp_globular (hcomp α (hcomp G.unit (cellId m'))), hcancel,
            ← vcomp_vcomp_globular (hcomp (cellId m) (leftUnitorInv m'))]
    _ = hcomp α β := by
          rw [← PseudoDoubleCategory.interchange (hg := Category.id_comp g),
            PseudoDoubleCategory.id_vcomp,
            ← PseudoDoubleCategory.interchange (hg := Category.comp_id g),
            PseudoDoubleCategory.vcomp_id,
            leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor β]

end Conjoint

/-! ### Double-sliding compatibility with tight and loose composition -/

namespace Companion

/-- First sliding bijection is compatible with tight composition (`vcomp`). -/
theorem slideEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'}
    (F : Companion f) (F' : Companion f') (G : Companion g) (G' : Companion g')
    (α : Cell m n f g) (β : Cell n p f' g') :
    (F.comp F').slideEquiv (G.comp G') (vcomp α β rfl rfl) =
      vcomp (associatorInv m G.loose G'.loose)
        (vcomp (hcomp (F.slideEquiv G α) (cellId G'.loose))
          (vcomp (associator F.loose n G'.loose)
            (vcomp (hcomp (cellId F.loose) (F'.slideEquiv G' β))
              (associatorInv F.loose F'.loose p)
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideEquiv_apply, slideLeftEquiv_comp_vcomp]
  -- Expose `F.loose ⊙ F'.loose` in the implicit `n` boundary of `slideRightEquiv`.
  change (G.comp G').slideRightEquiv (n := (F.loose ⊙ F'.loose) ⊙ p) _ = _
  rw [slideRightEquiv_vcomp_right, slideRightEquiv_comp_vcomp, slideRightEquiv_hcomp]
  dsimp only [comp_loose]
  repeat rw [Globular.vcomp_assoc]
  simp only [slideEquiv_apply]

/-- Second sliding bijection is compatible with tight composition (`vcomp`). -/
theorem slideConjointEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'}
    (F : Companion f) (F' : Companion f') (G : Conjoint g) (G' : Conjoint g')
    (α : Cell m n f g) (β : Cell n p f' g') :
    (F.comp F').slideConjointEquiv (G.comp G') (vcomp α β rfl rfl) =
      vcomp (F.slideConjointEquiv G α)
        (vcomp (hcomp (hcomp (cellId F.loose) (F'.slideConjointEquiv G' β)) (cellId G.loose))
          (vcomp (hcomp (associatorInv F.loose (F'.loose ⊙ p) G'.loose) (cellId G.loose))
            (vcomp (associator (F.loose ⊙ (F'.loose ⊙ p)) G'.loose G.loose)
              (hcomp (associatorInv F.loose F'.loose p) (cellId (G'.loose ⊙ G.loose)))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideConjointEquiv_apply, slideLeftEquiv_comp_vcomp]
  -- Expose `F.loose ⊙ F'.loose` and `G'.loose ⊙ G.loose` in implicit `vcomp`/`slideRightEquiv`
  -- boundaries so the right-sliding composition rewrites unify at `implicit` transparency.
  change (G.comp G').slideRightEquiv (n := (F.loose ⊙ F'.loose) ⊙ p) _ = _
  rw [Conjoint.slideRightEquiv_vcomp_right]
  change vcomp ((G.comp G').slideRightEquiv _) (hcomp _ (cellId (G'.loose ⊙ G.loose))) _ _ = _
  rw [Conjoint.slideRightEquiv_comp_vcomp, Conjoint.slideRightEquiv_hcomp,
    hcomp_vcomp_eq_vcomp_hcomp_cellId]
  dsimp only [comp_loose, Conjoint.comp_loose]
  repeat rw [Globular.vcomp_assoc]
  simp only [slideConjointEquiv_apply]

/-- First sliding bijection is compatible with loose composition (`hcomp`). -/
theorem slideEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Companion f) (G : Companion g) (H : Companion h)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    F.slideEquiv H (hcomp α β) =
      vcomp (associator m m' H.loose)
        (vcomp (hcomp (cellId m) (G.slideEquiv H β))
          (vcomp (associatorInv m G.loose n')
            (vcomp (hcomp (F.slideEquiv G α) (cellId n')) (associator F.loose n n')
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [slideEquiv_apply]
  rw [hcomp_eq_slideLeftEquiv_vcomp_slideRightEquiv G α β,
    slideLeftEquiv_vcomp_left, slideLeftEquiv_vcomp_left, slideLeftEquiv_hcomp,
    ← slideEquiv_apply_comm,
    slideRightEquiv_vcomp_right, slideRightEquiv_hcomp]
  repeat rw [Globular.vcomp_assoc]
  simp only [slideEquiv_apply]

/-- Second sliding bijection is compatible with loose composition (`hcomp`). -/
theorem slideConjointEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Companion f) (G : Companion g) (H : Conjoint h)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    F.slideConjointEquiv H (hcomp α β) =
      vcomp (hcomp (cellId m) (G.slideConjointEquiv H β))
        (vcomp (associatorInv m (G.loose ⊙ n') H.loose)
          (vcomp (hcomp (associatorInv m G.loose n') (cellId H.loose))
            (vcomp (hcomp (hcomp (F.slideEquiv G α) (cellId n')) (cellId H.loose))
              (hcomp (associator F.loose n n') (cellId H.loose))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [slideConjointEquiv_apply]
  rw [hcomp_eq_slideLeftEquiv_vcomp_slideRightEquiv G α β,
    slideLeftEquiv_vcomp_left, slideLeftEquiv_vcomp_left, slideLeftEquiv_hcomp,
    ← slideEquiv_apply_comm,
    Conjoint.slideRightEquiv_vcomp_right, Conjoint.slideRightEquiv_hcomp,
    hcomp_vcomp_eq_vcomp_hcomp_cellId, hcomp_vcomp_eq_vcomp_hcomp_cellId]
  repeat rw [Globular.vcomp_assoc]

end Companion

namespace Conjoint

/-- Third sliding bijection is compatible with tight composition (`vcomp`). -/
theorem slideCompanionEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'}
    (F : Conjoint f) (F' : Conjoint f') (G : Companion g) (G' : Companion g')
    (α : Cell m n f g) (β : Cell n p f' g') :
    (F.comp F').slideCompanionEquiv (G.comp G') (vcomp α β rfl rfl) =
      vcomp (hcomp (associator F'.loose F.loose m) (cellId (G.loose ⊙ G'.loose)))
        (vcomp (associatorInv (F'.loose ⊙ (F.loose ⊙ m)) G.loose G'.loose)
          (vcomp (hcomp (associator F'.loose (F.loose ⊙ m) G.loose) (cellId G'.loose))
            (vcomp (hcomp (hcomp (cellId F'.loose) (F.slideCompanionEquiv G α)) (cellId G'.loose))
              (F'.slideCompanionEquiv G' β)
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideCompanionEquiv_apply, slideLeftEquiv_comp_vcomp]
  -- Expose `F'.loose ⊙ F.loose` and `G.loose ⊙ G'.loose` in implicit `vcomp`/`slideRightEquiv`
  -- boundaries so the right-sliding composition rewrites unify at `implicit` transparency.
  change (G.comp G').slideRightEquiv (m := (F'.loose ⊙ F.loose) ⊙ m) _ = _
  rw [Companion.slideRightEquiv_vcomp_left]
  change vcomp (hcomp _ (cellId (G.loose ⊙ G'.loose))) ((G.comp G').slideRightEquiv _) _ _ = _
  rw [Companion.slideRightEquiv_comp_vcomp, Companion.slideRightEquiv_hcomp,
    hcomp_vcomp_eq_hcomp_cellId_vcomp]
  repeat rw [Globular.vcomp_assoc]
  simp only [slideCompanionEquiv_apply]

/-- Fourth sliding bijection is compatible with tight composition (`vcomp`). -/
theorem slideEquiv_comp_vcomp {a b c d e e' : D} {m : Loose a b} {n : Loose c d}
    {p : Loose e e'} {f : a ⟶ c} {f' : c ⟶ e} {g : b ⟶ d} {g' : d ⟶ e'}
    (F : Conjoint f) (F' : Conjoint f') (G : Conjoint g) (G' : Conjoint g')
    (α : Cell m n f g) (β : Cell n p f' g') :
    (F.comp F').slideEquiv (G.comp G') (vcomp α β rfl rfl) =
      vcomp (associator F'.loose F.loose m)
        (vcomp (hcomp (cellId F'.loose) (F.slideEquiv G α))
          (vcomp (associatorInv F'.loose n G.loose)
            (vcomp (hcomp (F'.slideEquiv G' β) (cellId G.loose))
              (associator p G'.loose G.loose)
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideEquiv_apply, slideLeftEquiv_comp_vcomp]
  -- Expose `F'.loose ⊙ F.loose` in the implicit `m` boundary of `slideRightEquiv`.
  change (G.comp G').slideRightEquiv (m := (F'.loose ⊙ F.loose) ⊙ m) _ = _
  rw [slideRightEquiv_vcomp_left, slideRightEquiv_comp_vcomp, slideRightEquiv_hcomp]
  dsimp only [Conjoint.comp_loose]
  repeat rw [Globular.vcomp_assoc]
  simp only [slideEquiv_apply]

/-- Third sliding bijection is compatible with loose composition (`hcomp`). -/
theorem slideCompanionEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Conjoint f) (G : Conjoint g) (H : Companion h)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    F.slideCompanionEquiv H (hcomp α β) =
      vcomp (hcomp (associatorInv F.loose m m') (cellId H.loose))
        (vcomp (hcomp (hcomp (F.slideEquiv G α) (cellId m')) (cellId H.loose))
          (vcomp (hcomp (associator n G.loose m') (cellId H.loose))
            (vcomp (associator n (G.loose ⊙ m') H.loose)
              (hcomp (cellId n) (G.slideCompanionEquiv H β))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  simp only [slideCompanionEquiv_apply]
  rw [hcomp_eq_slideRightEquiv_vcomp_slideLeftEquiv G α β,
    slideLeftEquiv_vcomp_right, slideLeftEquiv_hcomp, ← slideEquiv_apply_comm,
    Companion.slideRightEquiv_vcomp_left, Companion.slideRightEquiv_vcomp_left,
    Companion.slideRightEquiv_hcomp, hcomp_vcomp_eq_hcomp_cellId_vcomp]
  repeat rw [Globular.vcomp_assoc]

/-- Fourth sliding bijection is compatible with loose composition (`hcomp`). -/
theorem slideEquiv_hcomp {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (F : Conjoint f) (G : Conjoint g) (H : Conjoint h)
    (α : Cell m n f g) (β : Cell m' n' g h) :
    F.slideEquiv H (hcomp α β) =
      vcomp (associatorInv F.loose m m')
        (vcomp (hcomp (F.slideEquiv G α) (cellId m'))
          (vcomp (associator n G.loose m')
            (vcomp (hcomp (cellId n) (G.slideEquiv H β)) (associatorInv n n' H.loose)
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [slideEquiv_apply, hcomp_eq_slideRightEquiv_vcomp_slideLeftEquiv G α β,
    slideLeftEquiv_vcomp_right, slideLeftEquiv_hcomp, ← slideEquiv_apply_comm,
    slideRightEquiv_vcomp_left, slideRightEquiv_vcomp_left, slideRightEquiv_hcomp]
  repeat rw [Globular.vcomp_assoc]
  simp only [slideEquiv_apply]

end Conjoint

end

end TauCeti
