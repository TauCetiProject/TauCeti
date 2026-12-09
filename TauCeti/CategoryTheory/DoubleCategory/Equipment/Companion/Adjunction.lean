/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Opposite
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Co
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.Basic
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor

/-!
# The adjunction between companion and conjoint

In a pseudo double category `D`, a companion `f_!` and a conjoint `f^*` of a tight arrow
`f : a ⟶ b` are adjoint in the loose bicategory `LooseBicat D`, with `f_! ⊣ f^*`. The unit is
`hcomp unit_! unit^*` precomposed with the inverse unitor of `looseId a`, and the counit is
`hcomp counit^* counit_!` postcomposed with the unitor of `looseId b`.

Conversely, any two of the companion, the conjoint, and the bicategorical adjunction determine the
third: given a companion `f_!` and a right adjoint `r` of `f_!` in `LooseBicat D`, `r` carries a
canonical conjoint structure on `f`; dually, given a conjoint `f^*` and a left adjoint `l` of
`f^*`, `l` carries a canonical companion structure. These conversions are inverse to forming the
companion–conjoint adjunction, yielding equivalences between `Conjoint f` and
`Bicategory.RightAdjoint f_!` and between `Companion f` and `Bicategory.LeftAdjoint f^*`.

As consequences, `Companion.adjunction` is compatible with identities, composites, tight
transports, and tight duality, induces the hom-category adjunctions `(− ⊙ h_!) ⊣ (− ⊙ h^*)` and
`(h^* ⊙ −) ⊣ (h_! ⊙ −)`, and upgrades companions of a tight isomorphism `e : a ≅ b` and its
inverse `e.inv` to an adjoint equivalence in `LooseBicat D`.

## Main declarations

* `TauCeti.Companion.adjunction`: the bicategorical adjunction `F.loose ⊣ G.loose` in
  `LooseBicat D` from a companion `F` and a conjoint `G` of `f`.
* `TauCeti.Conjoint.ofCompanionAdjunction` and `TauCeti.Companion.ofConjointAdjunction`:
  converse constructions recovering a conjoint from a right adjoint of a companion and a companion
  from a left adjoint of a conjoint.
* `TauCeti.Companion.conjointEquivRightAdjoint` and `TauCeti.Conjoint.companionEquivLeftAdjoint`:
  equivalences identifying conjoints with right adjoints of a companion and companions with left
  adjoints of a conjoint.
* `TauCeti.Companion.nonempty_conjoint_iff_isLeftAdjoint` and
  `TauCeti.Conjoint.nonempty_companion_iff_isRightAdjoint`.
* `TauCeti.Companion.equivalenceOfIso`: adjoint equivalence in `LooseBicat D` between companions of
  `e.hom` and `e.inv` for a tight isomorphism `e : a ≅ b`.
* `TauCeti.Companion.postcompAdjunction` and `TauCeti.Companion.precompAdjunction`: the induced
  adjunctions on globular hom-categories.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Proposition 5.3 (and Proposition 4.16 for companions of isomorphisms).
* M. Grandis and R. Paré, *Adjoints for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §1.2.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### Companion–conjoint adjunction in `LooseBicat D` -/

private theorem Companion.adjunction_left_triangle_aux {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    Bicategory.leftZigzag
      (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) (f := F.loose) (g := G.loose)
      (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit G.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)))
      (vcomp (hcomp G.counit F.counit) (rightUnitor (looseId b))
        (Category.comp_id (𝟙 b)) (Category.comp_id (𝟙 b))) =
      vcomp (hcomp (rightUnitorInv (looseId a)) (cellId F.loose))
        (vcomp (associator (looseId a) (looseId a) F.loose)
          (vcomp (hcomp (cellId (looseId a)) (leftUnitor F.loose))
            (vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [Bicategory.leftZigzag_eq]
  simp only [LooseBicat.hom_comp_def, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    LooseBicat.associator_hom, Globular.whiskerLeft_def, Globular.whiskerRight_def]
  conv_lhs =>
    pattern hcomp _ (cellId F.loose)
    rw [← PseudoDoubleCategory.vcomp_id (cellId F.loose)]
  conv_lhs =>
    pattern hcomp (cellId F.loose) _
    rw [← PseudoDoubleCategory.id_vcomp (cellId F.loose)]
  have hinter₁ :
      vcomp (hcomp F.unit (hcomp (unitCell f) F.counit))
          (hcomp (cellId F.loose) (rightUnitor (looseId b)))
          (Category.id_comp _) (Category.id_comp _) =
        hcomp (vcomp F.unit (cellId F.loose) (Category.id_comp _) (Category.comp_id _))
          (vcomp (hcomp (unitCell f) F.counit) (rightUnitor (looseId b))
            (Category.comp_id _) (Category.id_comp _)) :=
    (PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.comp_id _)
      (Category.id_comp _)).symm
  rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
      (hh := Category.comp_id _),
    globular_vcomp_vcomp (hcomp (rightUnitorInv (looseId a)) (cellId F.loose))
      (hcomp (hcomp F.unit G.unit) (cellId F.loose)) _,
    ← globular_vcomp_vcomp (hcomp (hcomp F.unit G.unit) (cellId F.loose))
      (associator F.loose G.loose F.loose) _,
    PseudoDoubleCategory.associator_naturality F.unit G.unit (cellId F.loose),
    globular_vcomp_vcomp (associator (looseId a) (looseId a) F.loose)
      (hcomp F.unit (hcomp G.unit (cellId F.loose))) _,
    ← globular_vcomp_vcomp (hcomp F.unit (hcomp G.unit (cellId F.loose)))
      (hcomp (cellId F.loose) (hcomp G.counit F.counit)) _,
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    G.unit_vcomp_counit, PseudoDoubleCategory.id_vcomp,
    hinter₁, PseudoDoubleCategory.vcomp_id, ← leftUnitor_looseId_eq_rightUnitor_looseId,
    PseudoDoubleCategory.leftUnitor_naturality F.counit,
    ← PseudoDoubleCategory.id_vcomp F.unit,
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.comp_id _),
    F.hcomp_unit_counit]

private theorem Companion.adjunction_left_triangle {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    Bicategory.leftZigzag
      (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) (f := F.loose) (g := G.loose)
      (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit G.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)))
      (vcomp (hcomp G.counit F.counit) (rightUnitor (looseId b))
        (Category.comp_id (𝟙 b)) (Category.comp_id (𝟙 b))) =
      (Bicategory.leftUnitor (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose).hom ≫
        (Bicategory.rightUnitor (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose).inv := by
  rw [Companion.adjunction_left_triangle_aux F G]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let f' : a' ⟶ b' := F.loose
  have hbicat :
      (ρ_ (𝟙 a')).inv ▷ f' ≫ (α_ (𝟙 a') (𝟙 a') f').hom ≫
        (𝟙 a') ◁ (λ_ f').hom ≫ (λ_ f').hom ≫ (ρ_ f').inv =
      (λ_ f').hom ≫ (ρ_ f').inv := by bicategory
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv]
  simp only [a', b', f', LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv, LooseBicat.associator_hom,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  exact hbicat

private theorem Companion.adjunction_right_triangle_hinter {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    vcomp (hcomp (hcomp (cellId G.loose) F.unit) G.unit)
        (hcomp (hcomp G.counit F.counit) (cellId G.loose))
        (Category.id_comp _) (Category.id_comp _) =
      hcomp (hcomp G.counit (unitCell f))
        (vcomp G.unit (cellId G.loose) (Category.comp_id f) (Category.id_comp _)) := by
  rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.comp_id f)
      (Category.id_comp _),
    ← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.comp_id _),
    PseudoDoubleCategory.id_vcomp, F.unit_vcomp_counit]

private theorem Companion.adjunction_right_triangle_aux {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    Bicategory.rightZigzag
      (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) (f := F.loose) (g := G.loose)
      (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit G.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)))
      (vcomp (hcomp G.counit F.counit) (rightUnitor (looseId b))
        (Category.comp_id (𝟙 b)) (Category.comp_id (𝟙 b))) =
      vcomp (hcomp (cellId G.loose) (rightUnitorInv (looseId a)))
        (vcomp (associatorInv G.loose (looseId a) (looseId a))
          (vcomp (hcomp (rightUnitor G.loose) (cellId (looseId a)))
            (vcomp (rightUnitor G.loose) (leftUnitorInv G.loose)
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [Bicategory.rightZigzag_eq]
  simp only [LooseBicat.hom_comp_def, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    LooseBicat.associator_inv, Globular.whiskerLeft_def, Globular.whiskerRight_def]
  conv_lhs =>
    pattern hcomp (cellId G.loose) _
    rw [← PseudoDoubleCategory.id_vcomp (cellId G.loose)]
  conv_lhs =>
    pattern hcomp _ (cellId G.loose)
    rw [← PseudoDoubleCategory.vcomp_id (cellId G.loose)]
  have hinter₃ :
      vcomp (hcomp (hcomp G.counit (unitCell f)) G.unit)
          (hcomp (rightUnitor (looseId b)) (cellId G.loose))
          (Category.id_comp _) (Category.id_comp _) =
        hcomp
          (vcomp (hcomp G.counit (unitCell f)) (rightUnitor (looseId b))
            (Category.id_comp _) (Category.comp_id _))
          (vcomp G.unit (cellId G.loose) (Category.comp_id _) (Category.id_comp _)) :=
    (PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.comp_id _)
      (Category.id_comp _)).symm
  rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hh := Category.id_comp _),
    globular_vcomp_vcomp (hcomp (cellId G.loose) (rightUnitorInv (looseId a)))
      (hcomp (cellId G.loose) (hcomp F.unit G.unit)) _,
    ← globular_vcomp_vcomp (hcomp (cellId G.loose) (hcomp F.unit G.unit))
      (associatorInv G.loose F.loose G.loose) _,
    PseudoDoubleCategory.associatorInv_naturality (cellId G.loose) F.unit G.unit,
    globular_vcomp_vcomp (associatorInv G.loose (looseId a) (looseId a))
      (hcomp (hcomp (cellId G.loose) F.unit) G.unit) _,
    ← globular_vcomp_vcomp (hcomp (hcomp (cellId G.loose) F.unit) G.unit)
      (hcomp (hcomp G.counit F.counit) (cellId G.loose)) _,
    Companion.adjunction_right_triangle_hinter F G, PseudoDoubleCategory.vcomp_id,
    hinter₃, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.rightUnitor_naturality G.counit,
    ← PseudoDoubleCategory.id_vcomp G.unit,
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    G.hcomp_counit_unit]

private theorem Companion.adjunction_right_triangle {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    Bicategory.rightZigzag
      (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) (f := F.loose) (g := G.loose)
      (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit G.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)))
      (vcomp (hcomp G.counit F.counit) (rightUnitor (looseId b))
        (Category.comp_id (𝟙 b)) (Category.comp_id (𝟙 b))) =
      (Bicategory.rightUnitor (B := LooseBicat D) (a := ⟨b⟩) (b := ⟨a⟩) G.loose).hom ≫
        (Bicategory.leftUnitor (B := LooseBicat D) (a := ⟨b⟩) (b := ⟨a⟩) G.loose).inv := by
  rw [Companion.adjunction_right_triangle_aux F G]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let g' : b' ⟶ a' := G.loose
  have hbicat :
      g' ◁ (ρ_ (𝟙 a')).inv ≫ (α_ g' (𝟙 a') (𝟙 a')).inv ≫
        (ρ_ g').hom ▷ (𝟙 a') ≫ (ρ_ g').hom ≫ (λ_ g').inv =
      (ρ_ g').hom ≫ (λ_ g').inv := by bicategory
  simp only [LooseBicat.hom_comp_def, LooseBicat.rightUnitor_hom, LooseBicat.leftUnitor_inv]
  simp only [a', b', g', LooseBicat.hom_comp_def,
    LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  exact hbicat

/-- A companion `F` and a conjoint `G` of the same tight arrow `f : a ⟶ b` form an adjunction
`F.loose ⊣ G.loose` in the loose bicategory `LooseBicat D`. -/
def Companion.adjunction {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose G.loose where
  unit := vcomp (rightUnitorInv (looseId a)) (hcomp F.unit G.unit)
    (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a))
  counit := vcomp (hcomp G.counit F.counit) (rightUnitor (looseId b))
    (Category.comp_id (𝟙 b)) (Category.comp_id (𝟙 b))
  left_triangle := Companion.adjunction_left_triangle F G
  right_triangle := Companion.adjunction_right_triangle F G

@[simp]
theorem Companion.adjunction_unit {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (F.adjunction G).unit =
      vcomp (rightUnitorInv (looseId a)) (hcomp F.unit G.unit)
        (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)) := (rfl)

@[simp]
theorem Companion.adjunction_counit {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    (F.adjunction G).counit =
      vcomp (hcomp G.counit F.counit) (rightUnitor (looseId b))
        (Category.comp_id (𝟙 b)) (Category.comp_id (𝟙 b)) := (rfl)

/-! ### Transport under tight duality -/

section TightOp

open Opposite

theorem TightOp.mapAdjunction_co_unit {a b : D}
    {l : PseudoDoubleCategoryStruct.Loose a b} {r : PseudoDoubleCategoryStruct.Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r) :
    (TightOp.looseBicatOfCo.mapAdjunction adj.co).unit = TightOp.Cell.op adj.counit := by
  have h := TightOp.looseBicatOfCo.mapAdjunction_unit_heq adj.co
  simp only [TightOp.looseBicatOfCo_map₂, CategoryTheory.Bicategory.Adjunction.co_unit] at h
  exact eq_of_heq h

theorem TightOp.mapAdjunction_co_counit {a b : D}
    {l : PseudoDoubleCategoryStruct.Loose a b} {r : PseudoDoubleCategoryStruct.Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l r) :
    (TightOp.looseBicatOfCo.mapAdjunction adj.co).counit = TightOp.Cell.op adj.unit := by
  have h := TightOp.looseBicatOfCo.mapAdjunction_counit_heq adj.co
  simp only [TightOp.looseBicatOfCo_map₂, CategoryTheory.Bicategory.Adjunction.co_counit] at h
  exact eq_of_heq h

/-- Tight duality exchanges the companion–conjoint adjunction with the 2-cell dual adjunction. -/
theorem Companion.adjunction_tightOp {a b : D} {f : a ⟶ b} (F : Companion f) (G : Conjoint f) :
    Companion.adjunction ((Companion.tightOpEquivConjoint f).symm G)
        ((Conjoint.tightOpEquivCompanion f).symm F) =
      TightOp.looseBicatOfCo.mapAdjunction (F.adjunction G).co := by
  ext
  · rw [TightOp.mapAdjunction_co_unit]
    exact TightOp.cell_ext rfl
  · rw [TightOp.mapAdjunction_co_counit]
    exact TightOp.cell_ext rfl

end TightOp

/-! ### Converse constructions from bicategorical adjunctions -/

private theorem Conjoint.ofCompanionAdjunction_hcomp_counit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    hcomp F.counit
        (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
            (Category.id_comp (𝟙 b)) (Category.id_comp f))
          adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f)) =
      vcomp (rightUnitorInv (F.loose ⊙ r))
        (vcomp
          (vcomp (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit)
            (associator F.loose r F.loose) (Category.id_comp _) (Category.comp_id _))
          (vcomp (hcomp (cellId F.loose) adj.counit) (hcomp F.counit (cellId (looseId b)))
            (Category.id_comp f) (Category.id_comp (𝟙 b)))
          (Category.id_comp f) (Category.comp_id f))
        (Category.id_comp f) (Category.id_comp f) := by
  have hF : F.counit =
      vcomp (vcomp (cellId F.loose) (cellId F.loose) (Category.id_comp _) (Category.id_comp _))
        F.counit (Category.id_comp _) (Category.id_comp _) := by simp
  nth_rw 1 [hF]
  have h1 :
      vcomp (hcomp (cellId F.loose) (rightUnitorInv r)) (associatorInv F.loose r (looseId a))
          (Category.id_comp _) (Category.id_comp _) =
        rightUnitorInv (F.loose ⊙ r) := by
    rw [← rightUnitorInv_vcomp_associator, globular_vcomp_vcomp]
    simp
  have h2 :
      hcomp F.counit adj.counit =
        vcomp (hcomp (cellId F.loose) adj.counit) (hcomp F.counit (cellId (looseId b)))
          (Category.id_comp f) (Category.id_comp (𝟙 b)) := by
    nth_rw 1 [← PseudoDoubleCategory.id_vcomp F.counit, ← PseudoDoubleCategory.vcomp_id adj.counit]
    rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.comp_id _)]
    rfl
  rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
      (hh := Category.comp_id _),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    hcomp_hcomp_eq_associatorInv_vcomp (cellId F.loose) (cellId r) F.unit,
    globular_vcomp_vcomp (hcomp (cellId F.loose) (rightUnitorInv r)) _ (hcomp F.counit adj.counit),
    globular_vcomp_vcomp (associatorInv F.loose r (looseId a)) _ (associator F.loose r F.loose),
    globular_vcomp_vcomp (associatorInv F.loose r (looseId a)) _ (hcomp F.counit adj.counit),
    ← globular_vcomp_vcomp (hcomp (cellId F.loose) (rightUnitorInv r))
      (associatorInv F.loose r (looseId a)),
    h1, h2]

private theorem Conjoint.ofCompanionAdjunction_hswap {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (hcomp adj.unit (cellId (looseId a))) (hcomp (cellId (F.loose ⊙ r)) F.unit)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (cellId (looseId a)) F.unit) (hcomp adj.unit (cellId F.loose))
        (Category.id_comp _) (Category.comp_id _) := by
  calc
    _ = hcomp adj.unit F.unit := by
        rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp _)
          (hg := Category.id_comp _) (hh := Category.id_comp _)]
        have h : vcomp adj.unit (cellId (F.loose ⊙ r))
            (Category.id_comp _) (Category.id_comp _) = adj.unit :=
          PseudoDoubleCategory.vcomp_id _
        rw [h, PseudoDoubleCategory.id_vcomp]
    _ = _ := by
        nth_rw 1 [← PseudoDoubleCategory.id_vcomp adj.unit, ← PseudoDoubleCategory.vcomp_id F.unit]
        exact PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _)
          (Category.id_comp _) (Category.comp_id _)

private theorem Conjoint.ofCompanionAdjunction_unit_vcomp_counit_aux {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp
      (vcomp adj.unit
        (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
          (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (Category.id_comp f) (Category.id_comp (𝟙 a)))
      (vcomp
        (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f))
      (Category.comp_id f) (Category.id_comp f) =
      vcomp (rightUnitorInv (looseId a))
        (vcomp (hcomp (cellId (looseId a)) F.unit)
          (vcomp
            (vcomp
              (vcomp (vcomp (hcomp adj.unit (cellId F.loose)) (associator F.loose r F.loose)
                  (Category.id_comp _) (Category.id_comp _))
                (hcomp (cellId F.loose) adj.counit) (Category.id_comp _) (Category.id_comp _))
              (hcomp F.counit (cellId (looseId b))) (Category.id_comp f) (Category.id_comp (𝟙 b)))
            (leftUnitor (looseId b)) (Category.comp_id f) (Category.id_comp (𝟙 b)))
          (Category.id_comp _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) := by
  let K := vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
    (Category.id_comp (𝟙 b)) (Category.id_comp f)) adj.counit
    (Category.comp_id (𝟙 b)) (Category.comp_id f)
  have hslide : vcomp (leftUnitor r) K (Category.id_comp (𝟙 b)) (Category.id_comp f) =
      vcomp (hcomp (cellId (looseId b)) K) (leftUnitor (looseId b))
        (Category.comp_id (𝟙 b)) (Category.comp_id f) := by
    rw [← PseudoDoubleCategory.unitCell_id b]
    exact (PseudoDoubleCategory.leftUnitor_naturality K).symm
  rw [PseudoDoubleCategory.vcomp_assoc adj.unit _ K (f₁₂ := f) (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (cellId r)) (leftUnitor r) K
      (f₂₃ := 𝟙 b) (g₂₃ := f),
    hslide,
    ← PseudoDoubleCategory.vcomp_assoc (hcomp F.counit (cellId r)) (hcomp (cellId (looseId b)) K)
      (leftUnitor (looseId b)) (f₁₂ := f) (g₁₂ := f),
    ← PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
    Conjoint.ofCompanionAdjunction_hcomp_counit F adj,
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (F.loose ⊙ r)) _ (leftUnitor (looseId b))
      (f₁₂ := f) (g₁₂ := f),
    ← PseudoDoubleCategory.vcomp_assoc adj.unit (rightUnitorInv (F.loose ⊙ r)) _
      (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.rightUnitorInv_naturality (m := looseId a) (n := F.loose ⊙ r) adj.unit,
    PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
      (hcomp adj.unit (cellId (looseId a))) _ (f₂₃ := f) (g₂₃ := f),
    PseudoDoubleCategory.vcomp_assoc (vcomp (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit)
        (associator F.loose r F.loose) (Category.id_comp _) (Category.comp_id _))
      _ (leftUnitor (looseId b)) (f₁₂ := f) (g₁₂ := f) (f₂₃ := f) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit)
      (associator F.loose r F.loose) _ (f₁₂ := 𝟙 a) (g₁₂ := f) (f₂₃ := f) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp adj.unit (cellId (looseId a)))
      (hcomp (hcomp (cellId F.loose) (cellId r)) F.unit) _ (f₁₂ := 𝟙 a) (g₁₂ := f),
    PseudoDoubleCategory.hcomp_cellId, Conjoint.ofCompanionAdjunction_hswap F adj,
    PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (looseId a)) F.unit)
      (hcomp adj.unit (cellId F.loose)) _ (f₁₂ := 𝟙 a) (g₁₂ := f) (f₂₃ := f) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp adj.unit (cellId F.loose))
      (associator F.loose r F.loose) _ (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (vcomp (hcomp adj.unit (cellId F.loose))
        (associator F.loose r F.loose) (Category.id_comp _) (Category.id_comp _))
      (vcomp (hcomp (cellId F.loose) adj.counit) (hcomp F.counit (cellId (looseId b)))
        (Category.id_comp f) (Category.id_comp (𝟙 b)))
      (leftUnitor (looseId b)) (f₁₂ := f) (g₁₂ := 𝟙 b),
    ← globular_vcomp_vcomp (vcomp (hcomp adj.unit (cellId F.loose))
        (associator F.loose r F.loose) (Category.id_comp _) (Category.id_comp _))
      (hcomp (cellId F.loose) adj.counit) (hcomp F.counit (cellId (looseId b)))]

private theorem Conjoint.ofCompanionAdjunction_unit_vcomp_counit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp
      (vcomp adj.unit
        (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
          (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (Category.id_comp f) (Category.id_comp (𝟙 a)))
      (vcomp
        (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f))
      (Category.comp_id f) (Category.id_comp f) = unitCell f := by
  have hzig :
      vcomp (hcomp adj.unit (cellId F.loose))
        (vcomp (associator F.loose r F.loose) (hcomp (cellId F.loose) adj.counit)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
        vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
          (Category.id_comp _) (Category.id_comp _) := by
    have htri := adj.left_triangle
    rw [Bicategory.leftZigzag_eq] at htri
    simpa only [LooseBicat.hom_comp_def, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      LooseBicat.associator_hom, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv,
      Globular.whiskerLeft_def, Globular.whiskerRight_def] using htri
  have hL : vcomp (vcomp (rightUnitorInv (looseId a)) (hcomp (cellId (looseId a)) F.unit)
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor F.loose) (Category.comp_id _) (Category.comp_id _) = F.unit := by
    rw [← leftUnitorInv_looseId_eq_rightUnitorInv_looseId, ← PseudoDoubleCategory.unitCell_id a,
      leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor F.unit]
  have hR : vcomp (rightUnitorInv F.loose)
      (vcomp (hcomp F.counit (cellId (looseId b))) (leftUnitor (looseId b))
        (Category.comp_id _) (Category.id_comp _))
      (Category.id_comp _) (Category.id_comp _) = F.counit := by
    rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := 𝟙 b),
      leftUnitor_looseId_eq_rightUnitor_looseId, ← PseudoDoubleCategory.unitCell_id b,
      rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor F.counit]
  rw [Conjoint.ofCompanionAdjunction_unit_vcomp_counit_aux F adj,
    globular_vcomp_vcomp (hcomp adj.unit (cellId F.loose))
      (associator F.loose r F.loose) (hcomp (cellId F.loose) adj.counit),
    hzig,
    PseudoDoubleCategory.vcomp_assoc (vcomp (leftUnitor F.loose) (rightUnitorInv F.loose) _ _)
      (hcomp F.counit (cellId (looseId b))) (leftUnitor (looseId b))
      (f₁₂ := f) (g₁₂ := 𝟙 b) (f₂₃ := f) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (looseId a)) F.unit)
      (vcomp (leftUnitor F.loose) (rightUnitorInv F.loose) _ _) _
      (f₂₃ := f) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId (looseId a)) F.unit)
      (leftUnitor F.loose) (rightUnitorInv F.loose)
      (f₁₂ := 𝟙 a) (g₁₂ := f) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (vcomp (hcomp (cellId (looseId a)) F.unit)
        (leftUnitor F.loose) _ _) (rightUnitorInv F.loose) _ (f₂₃ := f) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
      (vcomp (hcomp (cellId (looseId a)) F.unit) (leftUnitor F.loose) _ _) _
      (f₁₂ := 𝟙 a) (g₁₂ := f) (f₂₃ := f) (g₂₃ := f),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
      (hcomp (cellId (looseId a)) F.unit) (leftUnitor F.loose)
      (f₁₂ := 𝟙 a) (g₁₂ := f) (f₂₃ := 𝟙 a) (g₂₃ := f)]
  exact (congr_arg₂ (fun x y ↦ vcomp x y (Category.id_comp f) (Category.comp_id f)) hL hR).trans
    F.unit_vcomp_counit

private theorem Conjoint.ofCompanionAdjunction_counit_hcomp_unit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    vcomp (vcomp (rightUnitorInv r)
        (hcomp
          (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
              (Category.id_comp (𝟙 b)) (Category.id_comp f))
            adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f))
          (vcomp adj.unit
            (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
              (Category.comp_id f) (Category.comp_id (𝟙 a)))
            (Category.id_comp f) (Category.id_comp (𝟙 a))))
        (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 a)))
      (leftUnitor r) (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 a)) = cellId r := by
  rw [← PseudoDoubleCategory.vcomp_assoc adj.unit (hcomp F.counit (cellId r)) (leftUnitor r)
      (Category.id_comp f) (Category.id_comp (𝟙 a)),
    PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
      (hh := Category.id_comp _),
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    hcomp_hcomp_eq_associator_vcomp (cellId r) F.unit (hcomp F.counit (cellId r)),
    hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId r),
    F.hcomp_unit_counit,
    Globular.hcomp_eq_whiskerRight_comp_whiskerLeft (α := rightUnitorInv r) (β := adj.unit),
    Globular.hcomp_eq_whiskerRight_comp_whiskerLeft (α := adj.counit) (β := leftUnitor r),
    Globular.comp_def, Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerLeft_def,
    Globular.whiskerRight_def, Globular.whiskerRight_def]
  let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
  let f' : a' ⟶ b' := F.loose; let r' : b' ⟶ a' := r
  let η : (𝟙 a' : a' ⟶ a') ⟶ f' ≫ r' := adj.unit
  let ε : r' ≫ f' ⟶ 𝟙 b' := adj.counit
  have htri : r' ◁ η ≫ (α_ r' f' r').inv ≫ ε ▷ r' =
      (ρ_ r').hom ≫ (λ_ r').inv := by
    simpa only [Bicategory.rightZigzag_eq] using adj.right_triangle
  have hbicat' : ((ρ_ r').inv ≫
      ((((ρ_ r').inv ▷ (𝟙 a') ≫ (r' ≫ 𝟙 a') ◁ η) ≫
        (((α_ r' (𝟙 a') (f' ≫ r')).hom ≫
          r' ◁ (((α_ (𝟙 a') f' r').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ r') ≫
            (α_ f' (𝟙 b') r').hom)) ≫
          (α_ r' f' (𝟙 b' ≫ r')).inv)) ≫
        (ε ▷ (𝟙 b' ≫ r') ≫ (𝟙 b') ◁ (λ_ r').hom))) ≫ (λ_ r').hom = 𝟙 r' := by
    calc
      _ = (ρ_ r').inv ≫ (r' ◁ η ≫ (α_ r' f' r').inv ≫ ε ▷ r') ≫ (λ_ r').hom := by bicategory
      _ = (ρ_ r').inv ≫ ((ρ_ r').hom ≫ (λ_ r').inv) ≫ (λ_ r').hom := by rw [htri]
      _ = 𝟙 r' := by bicategory
  simp only [a', b', f', r', η, ε, LooseBicat.hom_comp_def, LooseBicat.hom_id_def,
    LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_inv, LooseBicat.associator_hom,
    LooseBicat.associator_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat'
  exact hbicat'

/-- Recover a conjoint of `f : a ⟶ b` from a companion `F : Companion f` and a bicategorical
adjunction `F.loose ⊣ r` in `LooseBicat D`. Exposed so consumers can compute `unit`/`counit` types
from `.loose`. -/
@[expose] def Conjoint.ofCompanionAdjunction {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    Conjoint f where
  loose := r
  counit := vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
      (Category.id_comp (𝟙 b)) (Category.id_comp f))
    adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f)
  unit := vcomp adj.unit
    (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
      (Category.comp_id f) (Category.comp_id (𝟙 a)))
    (Category.id_comp f) (Category.id_comp (𝟙 a))
  unit_vcomp_counit := by exact Conjoint.ofCompanionAdjunction_unit_vcomp_counit F adj
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by
    exact Conjoint.ofCompanionAdjunction_counit_hcomp_unit F adj

@[simp]
theorem Conjoint.ofCompanionAdjunction_loose {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (Conjoint.ofCompanionAdjunction F adj).loose = r := rfl

@[simp]
theorem Conjoint.ofCompanionAdjunction_counit {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (Conjoint.ofCompanionAdjunction F adj).counit =
      vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f) := (rfl)

@[simp]
theorem Conjoint.ofCompanionAdjunction_unit {a b : D} {f : a ⟶ b} (F : Companion f)
    {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (Conjoint.ofCompanionAdjunction F adj).unit =
      vcomp adj.unit
        (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
          (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (Category.id_comp f) (Category.id_comp (𝟙 a)) := (rfl)

/-- Recover a companion of `f : a ⟶ b` from a conjoint `G : Conjoint f` and a bicategorical
adjunction `l ⊣ G.loose` in `LooseBicat D`, via tight duality. Exposed so consumers can compute
`unit`/`counit` types from `.loose`. -/
@[expose] def Companion.ofConjointAdjunction {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    Companion f :=
  Conjoint.tightOpEquivCompanion f
    (Conjoint.ofCompanionAdjunction ((Companion.tightOpEquivConjoint f).symm G)
      (TightOp.looseBicatOfCo.mapAdjunction adj.co))

@[simp]
theorem Companion.ofConjointAdjunction_loose {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (Companion.ofConjointAdjunction G adj).loose = l := rfl

@[simp]
theorem Companion.ofConjointAdjunction_unit {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (Companion.ofConjointAdjunction G adj).unit =
      vcomp adj.unit
        (vcomp (hcomp (cellId l) G.counit) (rightUnitor l)
          (Category.comp_id (𝟙 a)) (Category.comp_id f))
        (Category.id_comp (𝟙 a)) (Category.id_comp f) := by
  have h1 : (Companion.ofConjointAdjunction G adj).unit =
      TightOp.Cell.unop (Conjoint.ofCompanionAdjunction ((Companion.tightOpEquivConjoint f).symm G)
        (TightOp.looseBicatOfCo.mapAdjunction adj.co)).counit := rfl
  have hc := Conjoint.ofCompanionAdjunction_counit
    ((Companion.tightOpEquivConjoint f).symm G) (TightOp.looseBicatOfCo.mapAdjunction adj.co)
  rw [TightOp.mapAdjunction_co_counit] at hc
  have h2 := congr_arg TightOp.Cell.unop hc
  rw [h1, h2]
  simp only [Companion.tightOpEquivConjoint_symm_unit]
  rfl

@[simp]
theorem Companion.ofConjointAdjunction_counit {a b : D} {f : a ⟶ b} (G : Conjoint f)
    {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (Companion.ofConjointAdjunction G adj).counit =
      vcomp (vcomp (leftUnitorInv l) (hcomp G.unit (cellId l))
          (Category.id_comp f) (Category.id_comp (𝟙 b)))
        adj.counit (Category.comp_id f) (Category.comp_id (𝟙 b)) := by
  have h1 : (Companion.ofConjointAdjunction G adj).counit =
      TightOp.Cell.unop (Conjoint.ofCompanionAdjunction ((Companion.tightOpEquivConjoint f).symm G)
        (TightOp.looseBicatOfCo.mapAdjunction adj.co)).unit := rfl
  have hc := Conjoint.ofCompanionAdjunction_unit
    ((Companion.tightOpEquivConjoint f).symm G) (TightOp.looseBicatOfCo.mapAdjunction adj.co)
  rw [TightOp.mapAdjunction_co_unit] at hc
  have h2 := congr_arg TightOp.Cell.unop hc
  rw [h1, h2]
  simp only [Companion.tightOpEquivConjoint_symm_counit]
  rfl

/-! ### Inverse equivalences between companions, conjoints, and bicategorical adjoints -/

@[simp]
theorem Conjoint.ofCompanionAdjunction_adjunction {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    Conjoint.ofCompanionAdjunction F (F.adjunction G) = G := by
  refine Conjoint.ext_of_unit rfl (heq_of_eq ?_)
  have h : vcomp (F.adjunction G).unit
      (vcomp (hcomp F.counit (cellId G.loose)) (leftUnitor G.loose)
        (Category.comp_id f) (Category.comp_id (𝟙 a)))
      (Category.id_comp f) (Category.id_comp (𝟙 a)) = G.unit := by
    rw [Companion.adjunction_unit,
      PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a)) (hcomp F.unit G.unit) _
        (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 a) (f₂₃ := f) (g₂₃ := 𝟙 a),
      ← PseudoDoubleCategory.vcomp_assoc (hcomp F.unit G.unit) (hcomp F.counit (cellId G.loose))
        (leftUnitor G.loose) (f₁₂ := f) (g₁₂ := 𝟙 a) (f₂₃ := f) (g₂₃ := 𝟙 a),
      ← PseudoDoubleCategory.interchange (hf := Category.id_comp f) (hg := Category.comp_id f)
        (hh := Category.id_comp (𝟙 a)),
      F.unit_vcomp_counit, PseudoDoubleCategory.vcomp_id,
      ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
      PseudoDoubleCategory.vcomp_assoc_globular_left,
      leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]
  exact h

private theorem Companion.adjunction_ofCompanionAdjunction_unit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.adjunction (Conjoint.ofCompanionAdjunction F adj)).unit = adj.unit := by
  have h : vcomp (rightUnitorInv (looseId a))
      (hcomp F.unit (vcomp adj.unit
        (vcomp (hcomp F.counit (cellId r)) (leftUnitor r)
          (Category.comp_id f) (Category.comp_id (𝟙 a)))
        (Category.id_comp f) (Category.id_comp (𝟙 a))))
      (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)) = adj.unit := by
    nth_rw 1 [← PseudoDoubleCategory.id_vcomp F.unit, ← PseudoDoubleCategory.vcomp_id F.unit]
    rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.comp_id _),
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
        (hh := Category.comp_id _),
      ← globular_vcomp_vcomp (hcomp (cellId (looseId a)) adj.unit)
        (hcomp F.unit (hcomp F.counit (cellId r))) (hcomp (cellId F.loose) (leftUnitor r)),
      hcomp_hcomp_eq_associatorInv_vcomp F.unit F.counit (cellId r),
      F.hcomp_unit_counit]
    let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
    let f' : a' ⟶ b' := F.loose; let r' : b' ⟶ a' := r
    let η : (𝟙 a' : a' ⟶ a') ⟶ f' ≫ r' := adj.unit
    have hbicat : (ρ_ (𝟙 a')).inv ≫
        (((𝟙 a') ◁ η ≫
          (((α_ (𝟙 a') f' r').inv ≫ ((λ_ f').hom ≫ (ρ_ f').inv) ▷ r') ≫
            (α_ f' (𝟙 b') r').hom)) ≫
          f' ◁ (λ_ r').hom) = η := by bicategory
    simp only [a', b', f', r', η, LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
      LooseBicat.rightUnitor_inv, LooseBicat.associator_hom, LooseBicat.associator_inv,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
    exact hbicat
  exact h

private theorem Companion.adjunction_ofCompanionAdjunction_counit {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    (F.adjunction (Conjoint.ofCompanionAdjunction F adj)).counit = adj.counit := by
  have h : vcomp
      (hcomp (vcomp (vcomp (rightUnitorInv r) (hcomp (cellId r) F.unit)
          (Category.id_comp (𝟙 b)) (Category.id_comp f))
        adj.counit (Category.comp_id (𝟙 b)) (Category.comp_id f)) F.counit)
      (rightUnitor (looseId b)) (Category.comp_id (𝟙 b)) (Category.comp_id (𝟙 b)) =
      adj.counit := by
    nth_rw 1 [← PseudoDoubleCategory.vcomp_id F.counit, ← PseudoDoubleCategory.id_vcomp F.counit]
    rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.comp_id _),
      hcomp_hcomp_eq_associator_vcomp (cellId r) F.unit F.counit,
      F.hcomp_unit_counit]
    let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩
    let f' : a' ⟶ b' := F.loose; let r' : b' ⟶ a' := r
    let ε : r' ≫ f' ⟶ 𝟙 b' := adj.counit
    have hbicat : ((((ρ_ r').inv ▷ f' ≫
        (((α_ r' (𝟙 a') f').hom ≫ r' ◁ ((λ_ f').hom ≫ (ρ_ f').inv)) ≫
          (α_ r' f' (𝟙 b')).inv)) ≫
        ε ▷ (𝟙 b')) ≫ (ρ_ (𝟙 b')).hom) = ε := by bicategory
    simp only [a', b', f', r', ε, LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom,
      LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv, LooseBicat.associator_hom,
      LooseBicat.associator_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
    exact hbicat
  exact h

@[simp]
theorem Companion.adjunction_ofCompanionAdjunction {a b : D} {f : a ⟶ b}
    (F : Companion f) {r : Loose b a}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose r) :
    F.adjunction (Conjoint.ofCompanionAdjunction F adj) = adj :=
  Bicategory.Adjunction.ext (Companion.adjunction_ofCompanionAdjunction_unit F adj)
    (Companion.adjunction_ofCompanionAdjunction_counit F adj)

@[simp]
theorem Companion.ofConjointAdjunction_adjunction {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    Companion.ofConjointAdjunction G (F.adjunction G) = F := by
  have h := Conjoint.ofCompanionAdjunction_adjunction
    ((Companion.tightOpEquivConjoint f).symm G) ((Conjoint.tightOpEquivCompanion f).symm F)
  rw [Companion.adjunction_tightOp] at h
  exact congrArg (Conjoint.tightOpEquivCompanion f) h

@[simp]
theorem Companion.adjunction_ofConjointAdjunction {a b : D} {f : a ⟶ b}
    (G : Conjoint f) {l : Loose a b}
    (adj : Bicategory.Adjunction (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) l G.loose) :
    (Companion.ofConjointAdjunction G adj).adjunction G = adj := by
  have h := Companion.adjunction_ofCompanionAdjunction
    ((Companion.tightOpEquivConjoint f).symm G) (TightOp.looseBicatOfCo.mapAdjunction adj.co)
  change Companion.adjunction ((Companion.tightOpEquivConjoint f).symm G)
      ((Conjoint.tightOpEquivCompanion f).symm (Companion.ofConjointAdjunction G adj)) =
    TightOp.looseBicatOfCo.mapAdjunction adj.co at h
  rw [Companion.adjunction_tightOp] at h
  ext
  · have hc := congrArg Bicategory.Adjunction.counit h
    simp only [TightOp.mapAdjunction_co_counit] at hc
    exact congrArg TightOp.Cell.unop hc
  · have hu := congrArg Bicategory.Adjunction.unit h
    simp only [TightOp.mapAdjunction_co_unit] at hu
    exact congrArg TightOp.Cell.unop hu

/-- Equivalence between conjoints of `f : a ⟶ b` and right adjoints to a given companion
`F : Companion f` in `LooseBicat D`. Exposed so consumers can compute `.right` in `.adj` lemmas. -/
@[expose] def Companion.conjointEquivRightAdjoint {a b : D} {f : a ⟶ b} (F : Companion f) :
    Conjoint f ≃ Bicategory.RightAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose where
  toFun G := ⟨G.loose, F.adjunction G⟩
  invFun R := Conjoint.ofCompanionAdjunction F R.adj
  left_inv G := Conjoint.ofCompanionAdjunction_adjunction F G
  right_inv R := by
    cases R
    simp

@[simp]
theorem Companion.conjointEquivRightAdjoint_apply_right {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    (F.conjointEquivRightAdjoint G).right = G.loose := (rfl)

@[simp]
theorem Companion.conjointEquivRightAdjoint_apply_adj {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    (F.conjointEquivRightAdjoint G).adj = F.adjunction G := (rfl)

@[simp]
theorem Companion.conjointEquivRightAdjoint_symm_apply {a b : D} {f : a ⟶ b}
    (F : Companion f)
    (R : Bicategory.RightAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose) :
    F.conjointEquivRightAdjoint.symm R = Conjoint.ofCompanionAdjunction F R.adj := (rfl)

/-- Equivalence between companions of `f : a ⟶ b` and left adjoints to a given conjoint
`G : Conjoint f` in `LooseBicat D`. Exposed so consumers can compute `.left` in `.adj` lemmas. -/
@[expose] def Conjoint.companionEquivLeftAdjoint {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    Companion f ≃ Bicategory.LeftAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose where
  toFun F := ⟨F.loose, F.adjunction G⟩
  invFun L := Companion.ofConjointAdjunction G L.adj
  left_inv F := Companion.ofConjointAdjunction_adjunction F G
  right_inv L := by
    cases L
    simp

@[simp]
theorem Conjoint.companionEquivLeftAdjoint_apply_left {a b : D} {f : a ⟶ b}
    (G : Conjoint f) (F : Companion f) :
    (G.companionEquivLeftAdjoint F).left = F.loose := (rfl)

@[simp]
theorem Conjoint.companionEquivLeftAdjoint_apply_adj {a b : D} {f : a ⟶ b}
    (G : Conjoint f) (F : Companion f) :
    (G.companionEquivLeftAdjoint F).adj = F.adjunction G := (rfl)

@[simp]
theorem Conjoint.companionEquivLeftAdjoint_symm_apply {a b : D} {f : a ⟶ b}
    (G : Conjoint f)
    (L : Bicategory.LeftAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose) :
    G.companionEquivLeftAdjoint.symm L = Companion.ofConjointAdjunction G L.adj := (rfl)

/-- Given a companion `F` of `f`, `f` admits a conjoint if and only if `F.loose` is a left
adjoint in `LooseBicat D`. -/
theorem Companion.nonempty_conjoint_iff_isLeftAdjoint {a b : D} {f : a ⟶ b}
    (F : Companion f) :
    Nonempty (Conjoint f) ↔
      Bicategory.IsLeftAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) F.loose :=
  ⟨fun ⟨G⟩ ↦ Bicategory.IsLeftAdjoint.mk (F.adjunction G),
    fun ⟨⟨_, adj⟩⟩ ↦ ⟨Conjoint.ofCompanionAdjunction F adj⟩⟩

/-- Given a conjoint `G` of `f`, `f` admits a companion if and only if `G.loose` is a right
adjoint in `LooseBicat D`. -/
theorem Conjoint.nonempty_companion_iff_isRightAdjoint {a b : D} {f : a ⟶ b}
    (G : Conjoint f) :
    Nonempty (Companion f) ↔
      Bicategory.IsRightAdjoint (B := LooseBicat D) (a := ⟨a⟩) (b := ⟨b⟩) G.loose :=
  ⟨fun ⟨F⟩ ↦ Bicategory.IsRightAdjoint.mk (F.adjunction G),
    fun ⟨⟨_, adj⟩⟩ ↦ ⟨Companion.ofConjointAdjunction G adj⟩⟩

/-! ### Compatibility with identities, composition, transports, and isomorphisms -/

@[simp]
theorem Companion.adjunction_id (a : D) :
    (Companion.id a).adjunction (Conjoint.id a) =
      Bicategory.Adjunction.id (B := LooseBicat D) ⟨a⟩ := by
  ext <;> dsimp [Bicategory.Adjunction.id] <;> simp <;> rfl

private theorem Companion.adjunction_comp_unit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ : Companion f) (F₂ : Companion g) (G₁ : Conjoint f) (G₂ : Conjoint g) :
    ((F₁.comp F₂).adjunction (G₁.comp G₂)).unit =
      ((F₁.adjunction G₁).comp (F₂.adjunction G₂)).unit := by
  have h :
      vcomp (rightUnitorInv (looseId a))
          (hcomp
            (vcomp (vcomp F₁.unit (rightUnitorInv F₁.loose) (Category.comp_id _)
                (Category.comp_id _))
              (hcomp (cellId F₁.loose) F₂.unit) (Category.id_comp _) rfl)
            (vcomp (vcomp G₁.unit (leftUnitorInv G₁.loose) (Category.comp_id _)
                (Category.comp_id _))
              (hcomp G₂.unit (cellId G₁.loose)) rfl (Category.id_comp _)))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)) =
        ((F₁.adjunction G₁).comp (F₂.adjunction G₂)).unit := by
    rw [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit_eq]
    simp only [Companion.adjunction_unit]
    rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := rfl)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
        (hh := Category.id_comp _),
      hcomp_hcomp_eq_associator_vcomp (cellId F₁.loose) F₂.unit
        (hcomp G₂.unit (cellId G₁.loose)),
      hcomp_hcomp_eq_associatorInv_vcomp F₂.unit G₂.unit (cellId G₁.loose),
      Globular.hcomp_eq_whiskerRight_comp_whiskerLeft (α := rightUnitorInv F₁.loose)
        (β := leftUnitorInv G₁.loose),
      Globular.comp_def]
    let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
    let f₁' : a' ⟶ b' := F₁.loose; let g₁' : b' ⟶ a' := G₁.loose
    let f₂' : b' ⟶ c' := F₂.loose; let g₂' : c' ⟶ b' := G₂.loose
    let μ₁ : (𝟙 a' ≫ 𝟙 a' : a' ⟶ a') ⟶ f₁' ≫ g₁' := hcomp F₁.unit G₁.unit
    let μ₂ : (𝟙 b' ≫ 𝟙 b' : b' ⟶ b') ⟶ f₂' ≫ g₂' := hcomp F₂.unit G₂.unit
    have hbicat : (ρ_ (𝟙 a')).inv ≫ ((μ₁ ≫
        ((ρ_ f₁').inv ▷ g₁' ≫ (f₁' ≫ 𝟙 b') ◁ (λ_ g₁').inv)) ≫
          (((α_ f₁' (𝟙 b') (𝟙 b' ≫ g₁')).hom ≫
            f₁' ◁ (((α_ (𝟙 b') (𝟙 b') g₁').inv ≫ μ₂ ▷ g₁') ≫ (α_ f₂' g₂' g₁').hom)) ≫
            (α_ f₁' f₂' (g₂' ≫ g₁')).inv)) =
        ((ρ_ (𝟙 a')).inv ≫ μ₁) ≫ (ρ_ f₁').inv ▷ g₁' ≫
          (f₁' ◁ ((ρ_ (𝟙 b')).inv ≫ μ₂)) ▷ g₁' ≫
          (α_ f₁' f₂' g₂').inv ▷ g₁' ≫ (α_ (f₁' ≫ f₂') g₂' g₁').hom := by
      bicategory
    simp only [LooseBicat.hom_comp_def, LooseBicat.rightUnitor_inv, LooseBicat.associator_hom,
      LooseBicat.associator_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def]
    simp only [a', b', c', f₁', g₁', f₂', g₂', μ₁, μ₂,
      LooseBicat.hom_comp_def, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv,
      LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
      LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
    exact hbicat
  exact h

private theorem Companion.adjunction_comp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ : Companion f) (F₂ : Companion g) (G₁ : Conjoint f) (G₂ : Conjoint g) :
    ((F₁.comp F₂).adjunction (G₁.comp G₂)).counit =
      ((F₁.adjunction G₁).comp (F₂.adjunction G₂)).counit := by
  have h :
      vcomp
          (hcomp
            (vcomp (vcomp (hcomp (cellId G₂.loose) G₁.counit) (rightUnitor G₂.loose)
                (Category.id_comp _) (Category.comp_id _))
              G₂.counit (Category.comp_id _) rfl)
            (vcomp (vcomp (hcomp F₁.counit (cellId F₂.loose)) (leftUnitor F₂.loose)
                (Category.comp_id _) (Category.comp_id _))
              F₂.counit rfl (Category.comp_id _)))
          (rightUnitor (looseId c)) (Category.comp_id (𝟙 c)) (Category.comp_id (𝟙 c)) =
        ((F₁.adjunction G₁).comp (F₂.adjunction G₂)).counit := by
    rw [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit_eq]
    simp only [Companion.adjunction_counit]
    rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := rfl)
        (hh := Category.id_comp _),
      PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
        (hh := Category.id_comp _),
      hcomp_hcomp_eq_associator_vcomp (cellId G₂.loose) G₁.counit
        (hcomp F₁.counit (cellId F₂.loose)),
      hcomp_hcomp_eq_associatorInv_vcomp G₁.counit F₁.counit (cellId F₂.loose),
      Globular.hcomp_eq_whiskerRight_comp_whiskerLeft (α := rightUnitor G₂.loose)
        (β := leftUnitor F₂.loose),
      Globular.comp_def]
    let a' : LooseBicat D := ⟨a⟩; let b' : LooseBicat D := ⟨b⟩; let c' : LooseBicat D := ⟨c⟩
    let f₁' : a' ⟶ b' := F₁.loose; let g₁' : b' ⟶ a' := G₁.loose
    let f₂' : b' ⟶ c' := F₂.loose; let g₂' : c' ⟶ b' := G₂.loose
    let ν₁ : g₁' ≫ f₁' ⟶ (𝟙 b' ≫ 𝟙 b' : b' ⟶ b') := hcomp G₁.counit F₁.counit
    let ν₂ : g₂' ≫ f₂' ⟶ (𝟙 c' ≫ 𝟙 c' : c' ⟶ c') := hcomp G₂.counit F₂.counit
    have hbicat : ((((((α_ g₂' g₁' (f₁' ≫ f₂')).hom ≫
        g₂' ◁ (((α_ g₁' f₁' f₂').inv ≫ ν₁ ▷ f₂') ≫ (α_ (𝟙 b') (𝟙 b') f₂').hom)) ≫
        (α_ g₂' (𝟙 b') (𝟙 b' ≫ f₂')).inv) ≫
        ((ρ_ g₂').hom ▷ (𝟙 b' ≫ f₂') ≫ g₂' ◁ (λ_ f₂').hom)) ≫
        ν₂) ≫ (ρ_ (𝟙 c')).hom) =
        (α_ (g₂' ≫ g₁') f₁' f₂').inv ≫ (α_ g₂' g₁' f₁').hom ▷ f₂' ≫
          (g₂' ◁ (ν₁ ≫ (ρ_ (𝟙 b')).hom)) ▷ f₂' ≫ (ρ_ g₂').hom ▷ f₂' ≫
          ν₂ ≫ (ρ_ (𝟙 c')).hom := by
      bicategory
    simp only [LooseBicat.hom_comp_def, LooseBicat.rightUnitor_hom, LooseBicat.associator_hom,
      LooseBicat.associator_inv, LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def]
    simp only [a', b', c', f₁', g₁', f₂', g₂', ν₁, ν₂,
      LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom,
      LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
      LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
    exact hbicat
  exact h

@[simp]
theorem Companion.adjunction_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ : Companion f) (F₂ : Companion g) (G₁ : Conjoint f) (G₂ : Conjoint g) :
    (F₁.comp F₂).adjunction (G₁.comp G₂) = (F₁.adjunction G₁).comp (F₂.adjunction G₂) :=
  Bicategory.Adjunction.ext (Companion.adjunction_comp_unit F₁ F₂ G₁ G₂)
    (Companion.adjunction_comp_counit F₁ F₂ G₁ G₂)

@[simp]
theorem Companion.adjunction_cast {a b : D} {f g : a ⟶ b} (h : f = g)
    (F : Companion f) (G : Conjoint f) :
    (F.cast h).adjunction (G.cast h) = F.adjunction G := by
  subst h
  ext <;> simp only [Companion.adjunction_unit, Companion.adjunction_counit,
    Companion.cast_unit, Companion.cast_counit, Conjoint.cast_unit, Conjoint.cast_counit,
    Cell.cast_rfl] <;> rfl

private theorem Companion.adjunction_toConjointInv_unit {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (F.adjunction (F'.toConjointInv e.symm)).unit =
      ((Companion.id a).uniqueUpToIso ((F.comp F').cast e.hom_inv_id)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_unit
    (Companion.id a) ((F.comp F').cast e.hom_inv_id) _ ?_
  have h :
      vcomp (cellId (looseId a))
          (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit (vcomp (unitCell e.hom) F'.unit
              (Category.comp_id e.hom) e.hom_inv_id))
            (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)))
          (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 a)) =
        (vcomp (vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id (𝟙 a))
            (Category.comp_id e.hom))
          (hcomp (cellId F.loose) F'.unit) (Category.id_comp (𝟙 a)) rfl).cast rfl
          e.hom_inv_id := by
    rw [PseudoDoubleCategory.id_vcomp]
    nth_rw 1 [← PseudoDoubleCategory.vcomp_id F.unit]
    rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
        (hh := e.hom_inv_id),
      ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
        (hcomp F.unit (unitCell e.hom)) (hcomp (cellId F.loose) F'.unit)
        (f₁₂ := 𝟙 a) (g₁₂ := e.hom) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 a),
      PseudoDoubleCategory.rightUnitorInv_naturality (m := looseId a) (n := F.loose) F.unit]
    exact (PseudoDoubleCategory.cast_vcomp _ _ (Category.id_comp _) rfl rfl e.hom_inv_id).symm
  exact h

private theorem Companion.adjunction_toConjointInv_counit {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (F.adjunction (F'.toConjointInv e.symm)).counit =
      (((F'.comp F).cast e.inv_hom_id).uniqueUpToIso (Companion.id b)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_counit ((F'.comp F).cast e.inv_hom_id)
    (Companion.id b) _ ?_
  have h :
      vcomp
          (vcomp (hcomp (vcomp F'.counit (unitCell e.hom) e.inv_hom_id (Category.id_comp e.hom))
              F.counit)
            (rightUnitor (looseId b)) (Category.comp_id (𝟙 b)) (Category.comp_id (𝟙 b)))
          (cellId (looseId b)) (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 b)) =
        (vcomp (vcomp (hcomp F'.counit (cellId F.loose)) (leftUnitor F.loose)
            (Category.comp_id e.inv) (Category.comp_id (𝟙 b)))
          F.counit rfl (Category.comp_id (𝟙 b))).cast e.inv_hom_id rfl := by
    have hinter := PseudoDoubleCategory.interchange F'.counit (unitCell e.hom) (cellId F.loose)
      F.counit e.inv_hom_id (Category.id_comp e.hom) (Category.id_comp _)
    rw [PseudoDoubleCategory.id_vcomp] at hinter
    rw [PseudoDoubleCategory.vcomp_id, hinter,
      PseudoDoubleCategory.vcomp_assoc_right_globular_right,
      ← leftUnitor_looseId_eq_rightUnitor_looseId,
      PseudoDoubleCategory.leftUnitor_naturality F.counit,
      PseudoDoubleCategory.vcomp_assoc_globular_middle]
    exact (PseudoDoubleCategory.cast_vcomp _ _ rfl (Category.comp_id _)
      e.inv_hom_id rfl).symm
  exact h

private theorem Companion.equivalenceOfIso_left_triangle {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    Bicategory.leftZigzagIso
      (((Companion.id a).uniqueUpToIso ((F.comp F').cast e.hom_inv_id)).toIso :
        (𝟙 (⟨a⟩ : LooseBicat D) ≅ F.loose ≫ F'.loose))
      ((((F'.comp F).cast e.inv_hom_id).uniqueUpToIso (Companion.id b)).toIso :
        (F'.loose ≫ F.loose ≅ 𝟙 (⟨b⟩ : LooseBicat D))) =
      (Bicategory.leftUnitor (B := LooseBicat D) F.loose) ≪≫
        (Bicategory.rightUnitor (B := LooseBicat D) F.loose).symm := by
  ext
  have hu :
      (((Companion.id a).uniqueUpToIso ((F.comp F').cast e.hom_inv_id)).toIso :
        𝟙 (⟨a⟩ : LooseBicat D) ≅ F.loose ≫ F'.loose).hom =
        (F.adjunction (F'.toConjointInv e.symm)).unit :=
    (GlobularIso.toIso_hom _).trans (Companion.adjunction_toConjointInv_unit e F F').symm
  have hc :
      ((((F'.comp F).cast e.inv_hom_id).uniqueUpToIso (Companion.id b)).toIso :
        F'.loose ≫ F.loose ≅ 𝟙 (⟨b⟩ : LooseBicat D)).hom =
        (F.adjunction (F'.toConjointInv e.symm)).counit :=
    (GlobularIso.toIso_hom _).trans (Companion.adjunction_toConjointInv_counit e F F').symm
  exact (congr_arg₂ (Bicategory.leftZigzag (B := LooseBicat D) (f := F.loose) (g := F'.loose))
    hu hc).trans (F.adjunction (F'.toConjointInv e.symm)).left_triangle

/-- For a tight isomorphism `e : a ≅ b`, any companions `F` of `e.hom` and `F'` of `e.inv` form an
adjoint equivalence `⟨a⟩ ≌ ⟨b⟩` in `LooseBicat D`. Exposed so consumers can compute with `.hom`,
`.inv`, `.unit`, and `.counit`. -/
@[expose] def Companion.equivalenceOfIso {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    Bicategory.Equivalence (B := LooseBicat D) ⟨a⟩ ⟨b⟩ where
  hom := F.loose
  inv := F'.loose
  unit := ((Companion.id a).uniqueUpToIso ((F.comp F').cast e.hom_inv_id)).toIso
  counit := (((F'.comp F).cast e.inv_hom_id).uniqueUpToIso (Companion.id b)).toIso
  left_triangle := by exact Companion.equivalenceOfIso_left_triangle e F F'

@[simp]
theorem Companion.equivalenceOfIso_hom {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (Companion.equivalenceOfIso e F F').hom = F.loose := (rfl)

@[simp]
theorem Companion.equivalenceOfIso_inv {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (Companion.equivalenceOfIso e F F').inv = F'.loose := (rfl)

@[simp]
theorem Companion.equivalenceOfIso_unit {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (Companion.equivalenceOfIso e F F').unit =
      ((Companion.id a).uniqueUpToIso ((F.comp F').cast e.hom_inv_id)).toIso := (rfl)

@[simp]
theorem Companion.equivalenceOfIso_counit {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (Companion.equivalenceOfIso e F F').counit =
      (((F'.comp F).cast e.inv_hom_id).uniqueUpToIso (Companion.id b)).toIso := (rfl)

@[simp]
theorem Companion.equivalenceOfIso_adj {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (Companion.equivalenceOfIso e F F').adj = F.adjunction (F'.toConjointInv e.symm) := by
  ext
  · exact (GlobularIso.toIso_hom _).trans (Companion.adjunction_toConjointInv_unit e F F').symm
  · exact (GlobularIso.toIso_hom _).trans (Companion.adjunction_toConjointInv_counit e F F').symm

/-! ### Induced hom-category adjunctions -/

/-- Postcomposition with a companion `H.loose` is left adjoint to postcomposition with a conjoint
`K.loose` on globular hom-categories from `x`. -/
def Companion.postcompAdjunction {a b : D} {h : a ⟶ b}
    (H : Companion h) (K : Conjoint h) (x : D) :
    CategoryTheory.Adjunction
      (Bicategory.postcomp (B := LooseBicat D) ⟨x⟩ H.loose)
      (Bicategory.postcomp (B := LooseBicat D) ⟨x⟩ K.loose) :=
  (H.adjunction K).postcomp ⟨x⟩

/-- Precomposition with a conjoint `K.loose` is left adjoint to precomposition with a companion
`H.loose` on globular hom-categories to `y`. -/
def Companion.precompAdjunction {a b : D} {h : a ⟶ b}
    (H : Companion h) (K : Conjoint h) (y : D) :
    CategoryTheory.Adjunction
      (Bicategory.precomp (B := LooseBicat D) ⟨y⟩ K.loose)
      (Bicategory.precomp (B := LooseBicat D) ⟨y⟩ H.loose) :=
  (H.adjunction K).precomp ⟨y⟩

@[simp]
theorem Companion.postcompAdjunction_eq {a b : D} {h : a ⟶ b}
    (H : Companion h) (K : Conjoint h) (x : D) :
    H.postcompAdjunction K x = (H.adjunction K).postcomp ⟨x⟩ := (rfl)

@[simp]
theorem Companion.precompAdjunction_eq {a b : D} {h : a ⟶ b}
    (H : Companion h) (K : Conjoint h) (y : D) :
    H.precompAdjunction K y = (H.adjunction K).precomp ⟨y⟩ := (rfl)

end

end TauCeti
