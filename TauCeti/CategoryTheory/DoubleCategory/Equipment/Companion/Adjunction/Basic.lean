/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Opposite
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Opposite.Adjunction
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The adjunction between companion and conjoint

In a pseudo double category `D`, a companion `f_!` and a conjoint `f^*` of a tight arrow
`f : a ⟶ b` are adjoint in the loose bicategory `LooseBicat D`, with `f_! ⊣ f^*`. The unit is
`hcomp unit_! unit^*` precomposed with the inverse unitor of `looseId a`, and the counit is
`hcomp counit^* counit_!` postcomposed with the unitor of `looseId b`.

As consequences, `Companion.adjunction` is compatible with identities, composites, tight
transports, and tight duality, induces the hom-category adjunctions `(− ⊙ h_!) ⊣ (− ⊙ h^*)` and
`(h^* ⊙ −) ⊣ (h_! ⊙ −)` directly via `Bicategory.Adjunction.postcomp` (importing
`TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.Basic`) and
`Bicategory.Adjunction.precomp` (importing
`TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp`), and upgrades companions of a tight
isomorphism `e : a ≅ b` and its inverse `e.inv` to an adjoint equivalence in `LooseBicat D`. For
the converse reconstructions recovering a conjoint from a right adjoint of a companion and a
companion from a left adjoint of a conjoint, see
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Adjunction.Converse`.

## Main declarations

* `TauCeti.Companion.adjunction`: the bicategorical adjunction `F.loose ⊣ G.loose` in
  `LooseBicat D` from a companion `F` and a conjoint `G` of `f`.
* `TauCeti.Companion.adjunction_tightOp`: compatibility with tight duality.
* `TauCeti.Companion.adjunction_id`, `TauCeti.Companion.adjunction_comp`,
  `TauCeti.Companion.adjunction_cast`: compatibility with identities, composition, and casts.
* `TauCeti.Companion.equivalenceOfIso`: adjoint equivalence in `LooseBicat D` between companions of
  `e.hom` and `e.inv` for a tight isomorphism `e : a ≅ b`.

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

private theorem Companion.adjunction_left_triangle_middle {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    vcomp (hcomp F.unit (hcomp G.unit (cellId F.loose)))
        (vcomp (hcomp (cellId F.loose) (hcomp G.counit F.counit))
          (hcomp (cellId F.loose) (rightUnitor (looseId b)))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (cellId (looseId a)) (leftUnitor F.loose))
        (vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  calc
    _ = vcomp
        (hcomp (vcomp F.unit (cellId F.loose) (Category.id_comp _) (Category.comp_id _))
          (hcomp (vcomp G.unit G.counit (Category.comp_id _) (Category.id_comp _))
            (vcomp (cellId F.loose) F.counit (Category.id_comp _) (Category.id_comp _))))
        (hcomp (cellId F.loose) (rightUnitor (looseId b)))
        (Category.id_comp _) (Category.id_comp _) := by
      rw [← PseudoDoubleCategory.vcomp_assoc (hcomp F.unit (hcomp G.unit (cellId F.loose)))
        (hcomp (cellId F.loose) (hcomp G.counit F.counit)) _
        (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b)]
      rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
        (hh := Category.id_comp _)]
      rw [← PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.id_comp _)
        (hh := Category.id_comp _)]
    _ = vcomp (hcomp F.unit (hcomp (unitCell f) F.counit))
        (hcomp (cellId F.loose) (rightUnitor (looseId b)))
        (Category.id_comp _) (Category.id_comp _) := by
      simp
    _ = hcomp (vcomp F.unit (cellId F.loose) (Category.id_comp _) (Category.comp_id _))
        (vcomp (hcomp (unitCell f) F.counit) (rightUnitor (looseId b))
          (Category.comp_id _) (Category.id_comp _)) := by
      exact (PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.comp_id _)
        (Category.id_comp _)).symm
    _ = hcomp (vcomp (cellId (looseId a)) F.unit (Category.id_comp _) (Category.id_comp _))
        (vcomp (leftUnitor F.loose) F.counit (Category.id_comp _) (Category.id_comp _)) := by
      rw [PseudoDoubleCategory.vcomp_id, PseudoDoubleCategory.id_vcomp,
        ← leftUnitor_looseId_eq_rightUnitor_looseId,
        PseudoDoubleCategory.leftUnitor_naturality F.counit]
    _ = vcomp (hcomp (cellId (looseId a)) (leftUnitor F.loose))
        (vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
      rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
        (hh := Category.comp_id _), F.hcomp_unit_counit]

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
  calc
    _ = vcomp (vcomp (hcomp (rightUnitorInv (looseId a)) (cellId F.loose))
          (hcomp (hcomp F.unit G.unit) (cellId F.loose))
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (associator F.loose G.loose F.loose)
          (vcomp (hcomp (cellId F.loose) (hcomp G.counit F.counit))
            (hcomp (cellId F.loose) (rightUnitor (looseId b)))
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
      rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
          (hh := Category.id_comp _),
        PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
          (hh := Category.comp_id _)]
    _ = vcomp (hcomp (rightUnitorInv (looseId a)) (cellId F.loose))
        (vcomp (associator (looseId a) (looseId a) F.loose)
          (vcomp (hcomp F.unit (hcomp G.unit (cellId F.loose)))
            (vcomp (hcomp (cellId F.loose) (hcomp G.counit F.counit))
              (hcomp (cellId F.loose) (rightUnitor (looseId b)))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
      rw [globular_vcomp_vcomp (hcomp (rightUnitorInv (looseId a)) (cellId F.loose))
        (hcomp (hcomp F.unit G.unit) (cellId F.loose)) _]
      rw [← globular_vcomp_vcomp (hcomp (hcomp F.unit G.unit) (cellId F.loose))
        (associator F.loose G.loose F.loose) _]
      rw [PseudoDoubleCategory.associator_naturality F.unit G.unit (cellId F.loose)]
      rw [globular_vcomp_vcomp (associator (looseId a) (looseId a) F.loose)
        (hcomp F.unit (hcomp G.unit (cellId F.loose))) _]
    _ = _ := by
      rw [Companion.adjunction_left_triangle_middle F G]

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

private theorem Companion.adjunction_right_triangle_middle {a b : D} {f : a ⟶ b}
    (F : Companion f) (G : Conjoint f) :
    vcomp (hcomp (hcomp (cellId G.loose) F.unit) G.unit)
        (vcomp (hcomp (hcomp G.counit F.counit) (cellId G.loose))
          (hcomp (rightUnitor (looseId b)) (cellId G.loose))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (rightUnitor G.loose) (cellId (looseId a)))
        (vcomp (rightUnitor G.loose) (leftUnitorInv G.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
  calc
    _ = vcomp (hcomp (hcomp G.counit (unitCell f)) G.unit)
        (hcomp (rightUnitor (looseId b)) (cellId G.loose))
        (Category.id_comp _) (Category.id_comp _) := by
      rw [← PseudoDoubleCategory.vcomp_assoc (hcomp (hcomp (cellId G.loose) F.unit) G.unit)
        (hcomp (hcomp G.counit F.counit) (cellId G.loose)) _
        (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 a) (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a)]
      rw [Companion.adjunction_right_triangle_hinter F G, PseudoDoubleCategory.vcomp_id G.unit]
    _ = hcomp
        (vcomp (hcomp G.counit (unitCell f)) (rightUnitor (looseId b))
          (Category.id_comp (𝟙 b)) (Category.comp_id f))
        (vcomp G.unit (cellId G.loose) (Category.comp_id f) (Category.id_comp (𝟙 a))) := by
      exact (PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp (𝟙 b)) (Category.comp_id f)
        (Category.id_comp (𝟙 a))).symm
    _ = hcomp (vcomp (rightUnitor G.loose) G.counit (Category.id_comp (𝟙 b)) (Category.id_comp f))
        (vcomp (cellId (looseId a)) G.unit (Category.id_comp f) (Category.id_comp (𝟙 a))) := by
      rw [PseudoDoubleCategory.vcomp_id G.unit, PseudoDoubleCategory.id_vcomp G.unit,
        PseudoDoubleCategory.rightUnitor_naturality G.counit]
    _ = vcomp (hcomp (rightUnitor G.loose) (cellId (looseId a)))
        (vcomp (rightUnitor G.loose) (leftUnitorInv G.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
      rw [PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.id_comp _)
        (hh := Category.id_comp _), G.hcomp_counit_unit]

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
  calc
    _ = vcomp (vcomp (hcomp (cellId G.loose) (rightUnitorInv (looseId a)))
          (hcomp (cellId G.loose) (hcomp F.unit G.unit))
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (associatorInv G.loose F.loose G.loose)
          (vcomp (hcomp (hcomp G.counit F.counit) (cellId G.loose))
            (hcomp (rightUnitor (looseId b)) (cellId G.loose))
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
      rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
          (hh := Category.id_comp _),
        PseudoDoubleCategory.interchange (hf := Category.comp_id _) (hg := Category.comp_id _)
          (hh := Category.id_comp _)]
    _ = vcomp (hcomp (cellId G.loose) (rightUnitorInv (looseId a)))
        (vcomp (associatorInv G.loose (looseId a) (looseId a))
          (vcomp (hcomp (hcomp (cellId G.loose) F.unit) G.unit)
            (vcomp (hcomp (hcomp G.counit F.counit) (cellId G.loose))
              (hcomp (rightUnitor (looseId b)) (cellId G.loose))
              (Category.id_comp _) (Category.id_comp _))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) := by
      rw [globular_vcomp_vcomp (hcomp (cellId G.loose) (rightUnitorInv (looseId a)))
        (hcomp (cellId G.loose) (hcomp F.unit G.unit)) _]
      rw [← globular_vcomp_vcomp (hcomp (cellId G.loose) (hcomp F.unit G.unit))
        (associatorInv G.loose F.loose G.loose) _]
      rw [PseudoDoubleCategory.associatorInv_naturality (cellId G.loose) F.unit G.unit]
      rw [globular_vcomp_vcomp (associatorInv G.loose (looseId a) (looseId a))
        (hcomp (hcomp (cellId G.loose) F.unit) G.unit) _]
    _ = _ := by
      rw [Companion.adjunction_right_triangle_middle F G]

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

/-! ### Compatibility with identities, composition, transports, and isomorphisms -/

/-- The companion–conjoint adjunction of the identity companion and identity conjoint is the
identity adjunction on `⟨a⟩` in `LooseBicat D`. -/
@[simp]
theorem Companion.adjunction_id (a : D) :
    (Companion.id a).adjunction (Conjoint.id a) =
      Bicategory.Adjunction.id (B := LooseBicat D) ⟨a⟩ := by
  ext <;> dsimp [Bicategory.Adjunction.id] <;> simp <;> rfl

private theorem Companion.adjunction_comp_unit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ : Companion f) (F₂ : Companion g) (G₁ : Conjoint f) (G₂ : Conjoint g) :
    ((F₁.comp F₂).adjunction (G₁.comp G₂)).unit =
      ((F₁.adjunction G₁).comp (F₂.adjunction G₂)).unit := by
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
  simp only [a', b', c', f₁', g₁', f₂', g₂', μ₁, μ₂,
    LooseBicat.hom_comp_def, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  calc
    _ =
        vcomp (rightUnitorInv (looseId a))
          (vcomp (vcomp (hcomp F₁.unit G₁.unit)
              (hcomp (rightUnitorInv F₁.loose) (leftUnitorInv G₁.loose))
              (Category.id_comp _) (Category.id_comp _))
            (hcomp (hcomp (cellId F₁.loose) F₂.unit) (hcomp G₂.unit (cellId G₁.loose)))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _) := by
      simp only [Companion.adjunction_unit, Companion.comp_unit, Conjoint.comp_unit,
        Companion.comp_loose, Conjoint.comp_loose]
      rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := rfl)
          (hh := Category.id_comp _),
        PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
          (hh := Category.id_comp _)]
    _ = _ := by
      rw [hcomp_hcomp_eq_associator_vcomp (cellId F₁.loose) F₂.unit
          (hcomp G₂.unit (cellId G₁.loose)),
        hcomp_hcomp_eq_associatorInv_vcomp F₂.unit G₂.unit (cellId G₁.loose),
        Globular.hcomp_eq_whiskerRight_comp_whiskerLeft (α := rightUnitorInv F₁.loose)
          (β := leftUnitorInv G₁.loose),
        Globular.comp_def, Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit_eq]
      simp only [Companion.adjunction_unit, LooseBicat.hom_comp_def, LooseBicat.rightUnitor_inv,
        LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
        LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def]
      exact hbicat

private theorem Companion.adjunction_comp_counit {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ : Companion f) (F₂ : Companion g) (G₁ : Conjoint f) (G₂ : Conjoint g) :
    ((F₁.comp F₂).adjunction (G₁.comp G₂)).counit =
      ((F₁.adjunction G₁).comp (F₂.adjunction G₂)).counit := by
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
  simp only [a', b', c', f₁', g₁', f₂', g₂', ν₁, ν₂,
    LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
    LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def] at hbicat
  calc
    _ =
        vcomp (vcomp (vcomp (hcomp (hcomp (cellId G₂.loose) G₁.counit)
                (hcomp F₁.counit (cellId F₂.loose)))
              (hcomp (rightUnitor G₂.loose) (leftUnitor F₂.loose))
              (Category.id_comp _) (Category.id_comp _))
            (hcomp G₂.counit F₂.counit) (Category.id_comp _) (Category.id_comp _))
          (rightUnitor (looseId c)) (Category.comp_id _) (Category.comp_id _) := by
      simp only [Companion.adjunction_counit, Companion.comp_counit, Conjoint.comp_counit,
        Companion.comp_loose, Conjoint.comp_loose]
      rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := rfl)
          (hh := Category.id_comp _),
        PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
          (hh := Category.id_comp _)]
    _ = _ := by
      rw [hcomp_hcomp_eq_associator_vcomp (cellId G₂.loose) G₁.counit
          (hcomp F₁.counit (cellId F₂.loose)),
        hcomp_hcomp_eq_associatorInv_vcomp G₁.counit F₁.counit (cellId F₂.loose),
        Globular.hcomp_eq_whiskerRight_comp_whiskerLeft (α := rightUnitor G₂.loose)
          (β := leftUnitor F₂.loose),
        Globular.comp_def, Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit_eq]
      simp only [Companion.adjunction_counit, LooseBicat.hom_comp_def, LooseBicat.rightUnitor_hom,
        LooseBicat.associator_hom, LooseBicat.associator_inv, LooseBicat.whiskerLeft_def,
        LooseBicat.whiskerRight_def, Globular.whiskerLeft_def, Globular.whiskerRight_def]
      exact hbicat

/-- The companion–conjoint adjunction of composite companions and conjoints is the composite of
their adjunctions in `LooseBicat D`. -/
@[simp]
theorem Companion.adjunction_comp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    (F₁ : Companion f) (F₂ : Companion g) (G₁ : Conjoint f) (G₂ : Conjoint g) :
    (F₁.comp F₂).adjunction (G₁.comp G₂) = (F₁.adjunction G₁).comp (F₂.adjunction G₂) :=
  Bicategory.Adjunction.ext (Companion.adjunction_comp_unit F₁ F₂ G₁ G₂)
    (Companion.adjunction_comp_counit F₁ F₂ G₁ G₂)

/-- Transporting a companion and a conjoint along an equality of tight arrows leaves their
adjunction unchanged. -/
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
  calc
    vcomp (cellId (looseId a))
        (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit (vcomp (unitCell e.hom) F'.unit
            (Category.comp_id e.hom) e.hom_inv_id))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)))
        (Category.comp_id (𝟙 a)) (Category.comp_id (𝟙 a)) =
      vcomp (rightUnitorInv (looseId a))
          (hcomp (vcomp F.unit (cellId F.loose) (Category.comp_id (𝟙 a)) (Category.comp_id e.hom))
            (vcomp (unitCell e.hom) F'.unit (Category.comp_id e.hom) e.hom_inv_id))
          (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 a)) := by
        rw [PseudoDoubleCategory.id_vcomp]
        nth_rw 1 [← PseudoDoubleCategory.vcomp_id F.unit]
      _ = vcomp (vcomp (rightUnitorInv (looseId a)) (hcomp F.unit (unitCell e.hom))
            (Category.id_comp (𝟙 a)) (Category.id_comp e.hom))
          (hcomp (cellId F.loose) F'.unit) (Category.id_comp (𝟙 a)) (by simp) := by
        rw [PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
          (hh := e.hom_inv_id)]
        exact (PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a))
          (hcomp F.unit (unitCell e.hom)) (hcomp (cellId F.loose) F'.unit)
          (f₁₂ := 𝟙 a) (g₁₂ := e.hom) (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 a)).symm
      _ = vcomp (vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id (𝟙 a))
            (Category.comp_id e.hom))
          (hcomp (cellId F.loose) F'.unit) (Category.id_comp (𝟙 a)) (by simp) := by
        rw [PseudoDoubleCategory.rightUnitorInv_naturality (m := looseId a) (n := F.loose) F.unit]
      _ = (vcomp (vcomp F.unit (rightUnitorInv F.loose) (Category.comp_id (𝟙 a))
            (Category.comp_id e.hom))
          (hcomp (cellId F.loose) F'.unit) (Category.id_comp (𝟙 a)) rfl).cast rfl
          e.hom_inv_id :=
        (PseudoDoubleCategory.cast_vcomp _ _ (Category.id_comp _) rfl rfl e.hom_inv_id).symm

private theorem Companion.adjunction_toConjointInv_counit {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (F.adjunction (F'.toConjointInv e.symm)).counit =
      (((F'.comp F).cast e.inv_hom_id).uniqueUpToIso (Companion.id b)).hom := by
  refine Companion.eq_uniqueUpToIso_hom_of_counit ((F'.comp F).cast e.inv_hom_id)
    (Companion.id b) _ ?_
  have hinter :
      hcomp (vcomp F'.counit (unitCell e.hom) e.inv_hom_id (Category.id_comp e.hom)) F.counit =
        vcomp (hcomp F'.counit (cellId F.loose)) (hcomp (unitCell e.hom) F.counit)
          e.inv_hom_id (Category.id_comp _) := by
    have h := PseudoDoubleCategory.interchange F'.counit (unitCell e.hom) (cellId F.loose)
      F.counit e.inv_hom_id (Category.id_comp e.hom) (Category.id_comp _)
    rwa [PseudoDoubleCategory.id_vcomp] at h
  calc
    vcomp
        (vcomp (hcomp (vcomp F'.counit (unitCell e.hom) e.inv_hom_id (Category.id_comp e.hom))
            F.counit)
          (rightUnitor (looseId b)) (Category.comp_id (𝟙 b)) (Category.comp_id (𝟙 b)))
        (cellId (looseId b)) (Category.id_comp (𝟙 b)) (Category.id_comp (𝟙 b)) =
      vcomp (hcomp F'.counit (cellId F.loose))
          (vcomp (hcomp (unitCell e.hom) F.counit) (leftUnitor (looseId b))
            (Category.comp_id e.hom) (Category.comp_id (𝟙 b)))
          e.inv_hom_id (Category.comp_id (𝟙 b)) := by
        rw [PseudoDoubleCategory.vcomp_id, hinter,
          PseudoDoubleCategory.vcomp_assoc_right_globular_right,
          ← leftUnitor_looseId_eq_rightUnitor_looseId]
      _ = vcomp (vcomp (hcomp F'.counit (cellId F.loose)) (leftUnitor F.loose)
            (Category.comp_id e.inv) (Category.comp_id (𝟙 b)))
          F.counit (by simp) (Category.comp_id (𝟙 b)) := by
        rw [PseudoDoubleCategory.leftUnitor_naturality F.counit,
          PseudoDoubleCategory.vcomp_assoc_globular_middle]
      _ = (vcomp (vcomp (hcomp F'.counit (cellId F.loose)) (leftUnitor F.loose)
            (Category.comp_id e.inv) (Category.comp_id (𝟙 b)))
          F.counit rfl (Category.comp_id (𝟙 b))).cast e.inv_hom_id rfl :=
        (PseudoDoubleCategory.cast_vcomp _ _ rfl (Category.comp_id _) e.inv_hom_id rfl).symm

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

/-- The underlying adjunction of `Companion.equivalenceOfIso e F F'` coincides with
`F.adjunction (F'.toConjointInv e.symm)`. -/
@[simp]
theorem Companion.equivalenceOfIso_adj {a b : D} (e : a ≅ b)
    (F : Companion e.hom) (F' : Companion e.inv) :
    (Companion.equivalenceOfIso e F F').adj = F.adjunction (F'.toConjointInv e.symm) := by
  ext
  · exact (GlobularIso.toIso_hom _).trans (Companion.adjunction_toConjointInv_unit e F F').symm
  · exact (GlobularIso.toIso_hom _).trans (Companion.adjunction_toConjointInv_counit e F F').symm

end

end TauCeti
