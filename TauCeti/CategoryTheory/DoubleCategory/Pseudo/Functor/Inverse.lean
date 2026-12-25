/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo

/-!
# Pseudo double functor structure on a strict prelax inverse

Given a pseudo double functor `F : PseudoDoubleFunctor D E` and a prelax double functor
`G : PrelaxDoubleFunctor E D` that is strictly mutually inverse to `F.toPrelaxDoubleFunctor`,
`G` acquires a canonical pseudo double functor structure `PseudoDoubleFunctor.ofPrelaxInverse`:
its unit and composition comparison isomorphisms are obtained by applying `G.mapGlobularIso` to
the inverses of those of `F`, transported along the strict inverse equalities.

The resulting pseudo double functors `F` and `ofPrelaxInverse F G hFG hGF` are strictly mutually
inverse (`comp_ofPrelaxInverse` and `ofPrelaxInverse_comp`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §6.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti.PseudoDoubleFunctor

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
variable {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

private theorem prelax_comp_obj {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A]
    {B : Type u₂} [Category.{v₂} B] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} B]
    {F : PrelaxDoubleFunctor A B} {G : PrelaxDoubleFunctor B A}
    (h : F.comp G = PrelaxDoubleFunctor.id A) (a : A) :
    G.obj (F.obj a) = a := by
  have aux : ∀ K : PrelaxDoubleFunctor A A, K = PrelaxDoubleFunctor.id A → K.obj a = a := by
    rintro _ rfl
    rfl
  exact aux (F.comp G) h

private theorem prelax_comp_mapLoose_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A]
    {B : Type u₂} [Category.{v₂} B] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} B]
    {F : PrelaxDoubleFunctor A B} {G : PrelaxDoubleFunctor B A}
    (h : F.comp G = PrelaxDoubleFunctor.id A) {a b : A} (m : Loose a b) :
    HEq (G.mapLoose (F.mapLoose m)) m := by
  have aux : ∀ K : PrelaxDoubleFunctor A A, K = PrelaxDoubleFunctor.id A →
      HEq (K.mapLoose m) m := by
    rintro _ rfl
    rfl
  exact aux (F.comp G) h

private theorem prelax_comp_map_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A]
    {B : Type u₂} [Category.{v₂} B] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} B]
    {F : PrelaxDoubleFunctor A B} {G : PrelaxDoubleFunctor B A}
    (h : F.comp G = PrelaxDoubleFunctor.id A) {a b : A} (f : a ⟶ b) :
    HEq (G.map (F.map f)) f := by
  have aux : ∀ K : PrelaxDoubleFunctor A A, K = PrelaxDoubleFunctor.id A →
      HEq (K.map f) f := by
    rintro _ rfl
    rfl
  exact aux (F.comp G) h

private theorem prelax_comp_mapCell_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A]
    {B : Type u₂} [Category.{v₂} B] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} B]
    {F : PrelaxDoubleFunctor A B} {G : PrelaxDoubleFunctor B A}
    (h : F.comp G = PrelaxDoubleFunctor.id A) {a b c d : A}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    HEq (G.mapCell (F.mapCell α)) α := by
  have aux : ∀ K : PrelaxDoubleFunctor A A, K = PrelaxDoubleFunctor.id A →
      HEq (K.mapCell α) α := by
    rintro _ rfl
    rfl
  exact aux (F.comp G) h

private theorem prelax_comp_mapGlobular_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A]
    {B : Type u₂} [Category.{v₂} B] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} B]
    {F : PrelaxDoubleFunctor A B} {G : PrelaxDoubleFunctor B A}
    (h : F.comp G = PrelaxDoubleFunctor.id A) {a b : A} {m n : Loose a b} (α : Globular m n) :
    HEq (G.mapGlobular (F.mapGlobular α)) α := by
  have aux : ∀ K : PrelaxDoubleFunctor A A, K = PrelaxDoubleFunctor.id A →
      HEq (K.mapGlobular α) α := by
    rintro _ rfl
    exact heq_of_eq (PrelaxDoubleFunctor.id_mapGlobular α)
  exact (heq_of_eq (PrelaxDoubleFunctor.comp_mapGlobular F G α).symm).trans (aux (F.comp G) h)

private theorem prelax_mapCell_inj {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A]
    {B : Type u₂} [Category.{v₂} B] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} B]
    {F : PrelaxDoubleFunctor A B} {G : PrelaxDoubleFunctor B A}
    (h : F.comp G = PrelaxDoubleFunctor.id A) {a b c d : A}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    {α β : Cell m n f g} (hαβ : F.mapCell α = F.mapCell β) : α = β :=
  eq_of_heq <| (prelax_comp_mapCell_heq h α).symm.trans <|
    (congr_arg_heq G.mapCell hαβ).trans (prelax_comp_mapCell_heq h β)

private theorem prelax_mapGlobular_inj {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A]
    {B : Type u₂} [Category.{v₂} B] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} B]
    {F : PrelaxDoubleFunctor A B} {G : PrelaxDoubleFunctor B A}
    (h : F.comp G = PrelaxDoubleFunctor.id A) {a b : A} {m n : Loose a b}
    {α β : Globular m n} (hαβ : F.mapGlobular α = F.mapGlobular β) : α = β :=
  eq_of_heq <| (prelax_comp_mapGlobular_heq h α).symm.trans <|
    (congr_arg_heq G.mapGlobular hαβ).trans (prelax_comp_mapGlobular_heq h β)

private theorem globularIso_type_eq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A] {a₁ a₂ b₁ b₂ : A}
    {m₁ n₁ : Loose a₁ b₁} {m₂ n₂ : Loose a₂ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hm : HEq m₁ m₂) (hn : HEq n₁ n₂) :
    GlobularIso m₁ n₁ = GlobularIso m₂ n₂ := by
  subst ha hb
  cases eq_of_heq hm
  cases eq_of_heq hn
  rfl

private theorem looseId_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A] {a₁ a₂ : A} (ha : a₁ = a₂) :
    HEq (looseId a₁) (looseId a₂) := by
  subst ha
  rfl

private theorem looseComp_heq_of_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A] {a₁ a₂ b₁ b₂ c₁ c₂ : A}
    {m₁ : Loose a₁ b₁} {m₂ : Loose a₂ b₂} {n₁ : Loose b₁ c₁} {n₂ : Loose b₂ c₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hm : HEq m₁ m₂) (hn : HEq n₁ n₂) :
    HEq (m₁ ⊙ n₁) (m₂ ⊙ n₂) := by
  subst ha hb hc
  cases eq_of_heq hm
  cases eq_of_heq hn
  rfl

private theorem mapLoose_heq_of_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A]
    {B : Type u₂} [Category.{v₂} B] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} B]
    (H : PrelaxDoubleFunctor A B) {a₁ a₂ b₁ b₂ : A}
    {m₁ : Loose a₁ b₁} {m₂ : Loose a₂ b₂} (ha : a₁ = a₂) (hb : b₁ = b₂) (hm : HEq m₁ m₂) :
    HEq (H.mapLoose m₁) (H.mapLoose m₂) := by
  subst ha hb
  cases eq_of_heq hm
  rfl

private theorem globular_comp_heq_of_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A] {a₁ a₂ b₁ b₂ : A}
    {m₁ n₁ p₁ : Loose a₁ b₁} {m₂ n₂ p₂ : Loose a₂ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hm : HEq m₁ m₂) (hn : HEq n₁ n₂) (hp : HEq p₁ p₂)
    {α₁ : Globular m₁ n₁} {α₂ : Globular m₂ n₂} {β₁ : Globular n₁ p₁} {β₂ : Globular n₂ p₂}
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) :
    HEq (Globular.comp α₁ β₁) (Globular.comp α₂ β₂) := by
  subst ha hb
  cases eq_of_heq hm
  cases eq_of_heq hn
  cases eq_of_heq hp
  cases eq_of_heq hα
  cases eq_of_heq hβ
  rfl

private theorem mapGlobular_heq_of_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A]
    {B : Type u₂} [Category.{v₂} B] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} B]
    (H : PrelaxDoubleFunctor A B) {a₁ a₂ b₁ b₂ : A}
    {m₁ n₁ : Loose a₁ b₁} {m₂ n₂ : Loose a₂ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hm : HEq m₁ m₂) (hn : HEq n₁ n₂)
    {α₁ : Globular m₁ n₁} {α₂ : Globular m₂ n₂} (hα : HEq α₁ α₂) :
    HEq (H.mapGlobular α₁) (H.mapGlobular α₂) := by
  subst ha hb
  cases eq_of_heq hm
  cases eq_of_heq hn
  cases eq_of_heq hα
  rfl

private theorem cellId_heq_of_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A] {a₁ a₂ b₁ b₂ : A}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {p₁ : Loose a₁ b₁} {p₂ : Loose a₂ b₂} (hp : HEq p₁ p₂) :
    HEq (cellId p₁) (cellId p₂) := by
  subst ha hb
  cases eq_of_heq hp
  rfl

private theorem whiskerRight_heq_of_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A] {a₁ a₂ b₁ b₂ c₁ c₂ : A}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {m₁ n₁ : Loose a₁ b₁} {m₂ n₂ : Loose a₂ b₂}
    (hm : HEq m₁ m₂) (hn : HEq n₁ n₂)
    {α₁ : Globular m₁ n₁} {α₂ : Globular m₂ n₂} (hα : HEq α₁ α₂)
    {p₁ : Loose b₁ c₁} {p₂ : Loose b₂ c₂} (hp : HEq p₁ p₂) :
    HEq (Globular.whiskerRight α₁ p₁) (Globular.whiskerRight α₂ p₂) := by
  subst ha hb hc
  cases eq_of_heq hm; cases eq_of_heq hn; cases eq_of_heq hα; cases eq_of_heq hp
  rfl

private theorem whiskerLeft_heq_of_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A] {a₁ a₂ b₁ b₂ c₁ c₂ : A}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {m₁ : Loose a₁ b₁} {m₂ : Loose a₂ b₂} (hm : HEq m₁ m₂)
    {n₁ p₁ : Loose b₁ c₁} {n₂ p₂ : Loose b₂ c₂}
    (hn : HEq n₁ n₂) (hp : HEq p₁ p₂)
    {β₁ : Globular n₁ p₁} {β₂ : Globular n₂ p₂} (hβ : HEq β₁ β₂) :
    HEq (Globular.whiskerLeft m₁ β₁) (Globular.whiskerLeft m₂ β₂) := by
  subst ha hb hc
  cases eq_of_heq hm; cases eq_of_heq hn; cases eq_of_heq hp; cases eq_of_heq hβ
  rfl

private theorem globularIso_cast_proj {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A] {a₁ a₂ b₁ b₂ : A}
    {m₁ n₁ : Loose a₁ b₁} {m₂ n₂ : Loose a₂ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hm : HEq m₁ m₂) (hn : HEq n₁ n₂)
    (α : GlobularIso m₁ n₁) :
    HEq (cast (globularIso_type_eq ha hb hm hn) α).hom α.hom ∧
      HEq (cast (globularIso_type_eq ha hb hm hn) α).inv α.inv := by
  subst ha hb
  cases eq_of_heq hm
  cases eq_of_heq hn
  exact ⟨.rfl, .rfl⟩

private theorem ofPrelaxInverse_mapUnit_type
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E) (b : E) :
    GlobularIso (G.mapLoose (F.mapLoose (looseId (G.obj b))))
        (G.mapLoose (looseId (F.obj (G.obj b)))) =
      GlobularIso (looseId (G.obj b)) (G.mapLoose (looseId b)) := by
  have hobj := prelax_comp_obj hFG (G.obj b)
  have hb := prelax_comp_obj hGF b
  exact globularIso_type_eq hobj hobj (prelax_comp_mapLoose_heq hFG _)
    (mapLoose_heq_of_heq G hb hb (looseId_heq hb))

private theorem ofPrelaxInverse_mapComp_type
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b c : E} (m : Loose a b) (n : Loose b c) :
    GlobularIso (G.mapLoose (F.mapLoose (G.mapLoose m ⊙ G.mapLoose n)))
        (G.mapLoose (F.mapLoose (G.mapLoose m) ⊙ F.mapLoose (G.mapLoose n))) =
      GlobularIso (G.mapLoose m ⊙ G.mapLoose n) (G.mapLoose (m ⊙ n)) :=
  globularIso_type_eq (prelax_comp_obj hFG (G.obj a)) (prelax_comp_obj hFG (G.obj c))
    (prelax_comp_mapLoose_heq hFG _)
    (mapLoose_heq_of_heq G (prelax_comp_obj hGF a) (prelax_comp_obj hGF c)
      (looseComp_heq_of_heq (prelax_comp_obj hGF a) (prelax_comp_obj hGF b)
        (prelax_comp_obj hGF c)
        (prelax_comp_mapLoose_heq hGF m) (prelax_comp_mapLoose_heq hGF n)))

private def ofPrelaxInverseUnit (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E) (b : E) :
    GlobularIso (looseId (G.obj b)) (G.mapLoose (looseId b)) :=
  cast (ofPrelaxInverse_mapUnit_type F G hFG hGF b) (G.mapGlobularIso (F.mapUnit (G.obj b)).symm)

private def ofPrelaxInverseComp (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b c : E} (m : Loose a b) (n : Loose b c) :
    GlobularIso (G.mapLoose m ⊙ G.mapLoose n) (G.mapLoose (m ⊙ n)) :=
  cast (ofPrelaxInverse_mapComp_type F G hFG hGF m n)
    (G.mapGlobularIso (F.mapComp (G.mapLoose m) (G.mapLoose n)).symm)

private theorem ofPrelaxInverseUnit_proj (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E) (b : E) :
    HEq (ofPrelaxInverseUnit F G hFG hGF b).hom (G.mapGlobular (F.mapUnit (G.obj b)).inv) ∧
      HEq (ofPrelaxInverseUnit F G hFG hGF b).inv (G.mapGlobular (F.mapUnit (G.obj b)).hom) := by
  have hb := prelax_comp_obj hGF b
  have hp := globularIso_cast_proj (prelax_comp_obj hFG (G.obj b)) (prelax_comp_obj hFG (G.obj b))
    (prelax_comp_mapLoose_heq hFG _) (mapLoose_heq_of_heq G hb hb (looseId_heq hb))
    (G.mapGlobularIso (F.mapUnit (G.obj b)).symm)
  refine ⟨hp.1.trans (heq_of_eq ?_), hp.2.trans (heq_of_eq ?_)⟩
  · exact (G.mapGlobularIso_hom (F.mapUnit (G.obj b)).symm).trans
      (congrArg G.mapGlobular (CellIso.symm_hom _))
  · exact (G.mapGlobularIso_inv (F.mapUnit (G.obj b)).symm).trans
      (congrArg G.mapGlobular (CellIso.symm_inv _))

private theorem ofPrelaxInverseComp_proj (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b c : E} (m : Loose a b) (n : Loose b c) :
    HEq (ofPrelaxInverseComp F G hFG hGF m n).hom
        (G.mapGlobular (F.mapComp (G.mapLoose m) (G.mapLoose n)).inv) ∧
      HEq (ofPrelaxInverseComp F G hFG hGF m n).inv
        (G.mapGlobular (F.mapComp (G.mapLoose m) (G.mapLoose n)).hom) := by
  have ha := prelax_comp_obj hGF a
  have hb := prelax_comp_obj hGF b
  have hc := prelax_comp_obj hGF c
  have hp := globularIso_cast_proj (prelax_comp_obj hFG (G.obj a)) (prelax_comp_obj hFG (G.obj c))
    (prelax_comp_mapLoose_heq hFG _)
    (mapLoose_heq_of_heq G ha hc (looseComp_heq_of_heq ha hb hc
      (prelax_comp_mapLoose_heq hGF m) (prelax_comp_mapLoose_heq hGF n)))
    (G.mapGlobularIso (F.mapComp (G.mapLoose m) (G.mapLoose n)).symm)
  refine ⟨hp.1.trans (heq_of_eq ?_), hp.2.trans (heq_of_eq ?_)⟩
  · exact (G.mapGlobularIso_hom (F.mapComp (G.mapLoose m) (G.mapLoose n)).symm).trans
      (congrArg G.mapGlobular (CellIso.symm_hom _))
  · exact (G.mapGlobularIso_inv (F.mapComp (G.mapLoose m) (G.mapLoose n)).symm).trans
      (congrArg G.mapGlobular (CellIso.symm_inv _))

private theorem mapGlob_unit_hom_heq (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E) (b : E) :
    HEq (F.mapGlobular (ofPrelaxInverseUnit F G hFG hGF b).hom) (F.mapUnit (G.obj b)).inv := by
  have hb := prelax_comp_obj hGF b
  exact (mapGlobular_heq_of_heq F.toPrelaxDoubleFunctor
    (prelax_comp_obj hFG (G.obj b)).symm (prelax_comp_obj hFG (G.obj b)).symm
    (prelax_comp_mapLoose_heq hFG _).symm
    (mapLoose_heq_of_heq G hb.symm hb.symm (looseId_heq hb.symm))
    (ofPrelaxInverseUnit_proj F G hFG hGF b).1).trans
    (prelax_comp_mapGlobular_heq hGF (F.mapUnit (G.obj b)).inv)

private theorem mapGlob_comp_hom_heq (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b c : E} (m : Loose a b) (n : Loose b c) :
    HEq (F.mapGlobular (ofPrelaxInverseComp F G hFG hGF m n).hom)
      (F.mapComp (G.mapLoose m) (G.mapLoose n)).inv := by
  have ha := prelax_comp_obj hGF a
  have hb := prelax_comp_obj hGF b
  have hc := prelax_comp_obj hGF c
  exact (mapGlobular_heq_of_heq F.toPrelaxDoubleFunctor
    (prelax_comp_obj hFG (G.obj a)).symm (prelax_comp_obj hFG (G.obj c)).symm
    (prelax_comp_mapLoose_heq hFG _).symm
    (mapLoose_heq_of_heq G ha.symm hc.symm (looseComp_heq_of_heq ha.symm hb.symm hc.symm
      (prelax_comp_mapLoose_heq hGF m).symm (prelax_comp_mapLoose_heq hGF n).symm))
    (ofPrelaxInverseComp_proj F G hFG hGF m n).1).trans
    (prelax_comp_mapGlobular_heq hGF (F.mapComp (G.mapLoose m) (G.mapLoose n)).inv)

private theorem ofPrelaxInverse_mapUnit_naturality
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a c : E} (f : a ⟶ c) :
    vcomp (unitCell (G.map f)) (ofPrelaxInverseUnit F G hFG hGF c).hom
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (ofPrelaxInverseUnit F G hFG hGF a).hom (G.mapCell (unitCell f))
        (Category.id_comp _) (Category.id_comp _) := by
  have hnat := F.toOplax.mapUnit_naturality (G.map f)
  simp only [toOplax_mapUnit] at hnat
  dsimp only [toOplax] at hnat
  apply prelax_mapCell_inj hFG
  rw [PrelaxDoubleFunctor.mapCell_vcomp, PrelaxDoubleFunctor.mapCell_vcomp]
  have hU : HEq (F.mapCell (G.mapCell (unitCell f))) (unitCell (F.map (G.map f))) := by
    refine (prelax_comp_mapCell_heq hGF (unitCell f)).trans ?_
    have aux : ∀ {x y x' y' : E} (_ : x = x') (_ : y = y') {g : x ⟶ y} {g' : x' ⟶ y'},
        HEq g g' → HEq (unitCell g) (unitCell g') := by
      intro _ _ _ _ hx hy _ _ hg; subst hx hy; cases eq_of_heq hg; rfl
    exact (aux (prelax_comp_obj hGF a) (prelax_comp_obj hGF c) (prelax_comp_map_heq hGF f)).symm
  have hp : F.mapLoose (G.mapLoose (looseId c)) = looseId (F.obj (G.obj c)) :=
    eq_of_heq <| (prelax_comp_mapLoose_heq hGF (looseId c)).trans
      (looseId_heq (prelax_comp_obj hGF c).symm)
  have hm : F.mapLoose (G.mapLoose (looseId a)) = looseId (F.obj (G.obj a)) :=
    eq_of_heq <| (prelax_comp_mapLoose_heq hGF (looseId a)).trans
      (looseId_heq (prelax_comp_obj hGF a).symm)
  have hL : HEq (F.mapCell (ofPrelaxInverseUnit F G hFG hGF c).hom) (F.mapUnit (G.obj c)).inv := by
    rw [F.mapCell_globular]
    exact (Cell.cast_heq _ _ _).trans (mapGlob_unit_hom_heq F G hFG hGF c)
  have hR : HEq (F.mapCell (ofPrelaxInverseUnit F G hFG hGF a).hom) (F.mapUnit (G.obj a)).inv := by
    rw [F.mapCell_globular]
    exact (Cell.cast_heq _ _ _).trans (mapGlob_unit_hom_heq F G hFG hGF a)
  exact eq_of_heq <|
    (vcomp_heq_of_heq rfl rfl hp rfl rfl (F.map_id _) (F.map_id _)
      .rfl hL _ _ _ _).trans
    ((heq_of_eq hnat).trans
      (vcomp_heq_of_heq rfl hm.symm hp.symm (F.map_id _).symm (F.map_id _).symm rfl rfl
        hR.symm hU.symm _ _ _ _))

private theorem prelax_comp_mapLoose_id_eq
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E) (a : E) :
    F.mapLoose (G.mapLoose (looseId a)) = looseId (F.obj (G.obj a)) :=
  eq_of_heq <| (prelax_comp_mapLoose_heq hGF (looseId a)).trans
    (looseId_heq (prelax_comp_obj hGF a).symm)

private theorem prelax_comp_mapLoose_comp_eq
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b c : E} (m : Loose a b) (n : Loose b c) :
    F.mapLoose (G.mapLoose (m ⊙ n)) = F.mapLoose (G.mapLoose m) ⊙ F.mapLoose (G.mapLoose n) :=
  eq_of_heq <| (prelax_comp_mapLoose_heq hGF (m ⊙ n)).trans
    (looseComp_heq_of_heq (prelax_comp_obj hGF a) (prelax_comp_obj hGF b) (prelax_comp_obj hGF c)
      (prelax_comp_mapLoose_heq hGF m) (prelax_comp_mapLoose_heq hGF n)).symm

private theorem leftUnitor_heq_of_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A] {x y x' y' : A}
    (hx : x = x') (hy : y = y') {p : Loose x y} {p' : Loose x' y'} (hp : HEq p p') :
    HEq (leftUnitor p) (leftUnitor p') := by
  subst hx hy; cases eq_of_heq hp; rfl

private theorem rightUnitor_heq_of_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A] {x y x' y' : A}
    (hx : x = x') (hy : y = y') {p : Loose x y} {p' : Loose x' y'} (hp : HEq p p') :
    HEq (rightUnitor p) (rightUnitor p') := by
  subst hx hy; cases eq_of_heq hp; rfl

private theorem associator_heq_of_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A] {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : A}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
    {m₁ : Loose a₁ b₁} {m₂ : Loose a₂ b₂} {n₁ : Loose b₁ c₁} {n₂ : Loose b₂ c₂}
    {p₁ : Loose c₁ d₁} {p₂ : Loose c₂ d₂}
    (hm : HEq m₁ m₂) (hn : HEq n₁ n₂) (hp : HEq p₁ p₂) :
    HEq (associator m₁ n₁ p₁) (associator m₂ n₂ p₂) := by
  subst ha hb hc hd
  exact PseudoDoubleCategory.associator_heq_of_eq (eq_of_heq hm) (eq_of_heq hn)
    (eq_of_heq hp)

private theorem hcomp_heq_of_obj_heq {A : Type u₁} [Category.{v₁} A]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} A]
    {a₁ a₂ b₁ b₂ c₁ c₂ a₁' a₂' b₁' b₂' c₁' c₂' : A}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (ha' : a₁' = a₂') (hb' : b₁' = b₂') (hc' : c₁' = c₂')
    {m₁ : Loose a₁ b₁} {m₂ : Loose a₂ b₂} {m₁' : Loose b₁ c₁} {m₂' : Loose b₂ c₂}
    {n₁ : Loose a₁' b₁'} {n₂ : Loose a₂' b₂'} {n₁' : Loose b₁' c₁'} {n₂' : Loose b₂' c₂'}
    {f₁ : a₁ ⟶ a₁'} {f₂ : a₂ ⟶ a₂'} {g₁ : b₁ ⟶ b₁'} {g₂ : b₂ ⟶ b₂'}
    {h₁ : c₁ ⟶ c₁'} {h₂ : c₂ ⟶ c₂'}
    {α₁ : Cell m₁ n₁ f₁ g₁} {α₂ : Cell m₂ n₂ f₂ g₂}
    {β₁ : Cell m₁' n₁' g₁ h₁} {β₂ : Cell m₂' n₂' g₂ h₂}
    (hm : HEq m₁ m₂) (hm' : HEq m₁' m₂') (hn : HEq n₁ n₂) (hn' : HEq n₁' n₂')
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hh : HEq h₁ h₂) (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) :
    HEq (hcomp α₁ β₁) (hcomp α₂ β₂) := by
  subst ha hb hc ha' hb' hc'
  exact PseudoDoubleCategory.hcomp_heq_of_heq
    (eq_of_heq hm) (eq_of_heq hm') (eq_of_heq hn) (eq_of_heq hn')
    (eq_of_heq hf) (eq_of_heq hg) (eq_of_heq hh) hα hβ

private theorem ofPrelaxInverse_mapComp_naturality
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b c a' b' c' : E} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h) :
    vcomp (hcomp (G.mapCell α) (G.mapCell β)) (ofPrelaxInverseComp F G hFG hGF n n').hom
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (ofPrelaxInverseComp F G hFG hGF m m').hom (G.mapCell (hcomp α β))
        (Category.id_comp _) (Category.id_comp _) := by
  have hnat := F.toOplax.mapComp_naturality (G.mapCell α) (G.mapCell β)
  simp only [toOplax_mapComp] at hnat
  dsimp only [toOplax] at hnat
  apply prelax_mapCell_inj hFG
  rw [PrelaxDoubleFunctor.mapCell_vcomp, PrelaxDoubleFunctor.mapCell_vcomp]
  have hL : HEq (F.mapCell (ofPrelaxInverseComp F G hFG hGF n n').hom)
      (F.mapComp (G.mapLoose n) (G.mapLoose n')).inv := by
    rw [F.mapCell_globular]
    exact (Cell.cast_heq _ _ _).trans (mapGlob_comp_hom_heq F G hFG hGF n n')
  have hR : HEq (F.mapCell (ofPrelaxInverseComp F G hFG hGF m m').hom)
      (F.mapComp (G.mapLoose m) (G.mapLoose m')).inv := by
    rw [F.mapCell_globular]
    exact (Cell.cast_heq _ _ _).trans (mapGlob_comp_hom_heq F G hFG hGF m m')
  have hH : HEq (F.mapCell (G.mapCell (hcomp α β)))
      (hcomp (F.mapCell (G.mapCell α)) (F.mapCell (G.mapCell β))) :=
    (prelax_comp_mapCell_heq hGF (hcomp α β)).trans
      (hcomp_heq_of_obj_heq (prelax_comp_obj hGF a) (prelax_comp_obj hGF b) (prelax_comp_obj hGF c)
        (prelax_comp_obj hGF a') (prelax_comp_obj hGF b') (prelax_comp_obj hGF c')
        (prelax_comp_mapLoose_heq hGF m) (prelax_comp_mapLoose_heq hGF m')
        (prelax_comp_mapLoose_heq hGF n) (prelax_comp_mapLoose_heq hGF n')
        (prelax_comp_map_heq hGF f) (prelax_comp_map_heq hGF g) (prelax_comp_map_heq hGF h)
        (prelax_comp_mapCell_heq hGF α) (prelax_comp_mapCell_heq hGF β)).symm
  have hp := prelax_comp_mapLoose_comp_eq F G hGF n n'
  have hm := prelax_comp_mapLoose_comp_eq F G hGF m m'
  exact eq_of_heq <|
    (vcomp_heq_of_heq rfl rfl hp rfl rfl (F.map_id _) (F.map_id _)
      .rfl hL _ _ _ _).trans
    ((heq_of_eq hnat).trans
      (vcomp_heq_of_heq rfl hm.symm hp.symm (F.map_id _).symm (F.map_id _).symm rfl rfl
        hR.symm hH.symm _ _ _ _))

private theorem ofPrelaxInverse_mapUnit_left
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b : E} (m : Loose a b) :
    Globular.comp (Globular.whiskerRight (ofPrelaxInverseUnit F G hFG hGF a).hom (G.mapLoose m))
        (Globular.comp (ofPrelaxInverseComp F G hFG hGF (looseId a) m).hom
          (G.mapGlobular (leftUnitor m))) =
      leftUnitor (G.mapLoose m) := by
  apply prelax_mapGlobular_inj hFG
  rw [F.mapGlobular_comp, F.mapGlobular_comp, ← Globular.comp_assoc]
  have h_id_eq := prelax_comp_mapLoose_id_eq F G hGF a
  have h_comp_eq := prelax_comp_mapLoose_comp_eq F G hGF (looseId a) m
  have hlu := (prelax_comp_mapGlobular_heq hGF (leftUnitor m)).trans
    (leftUnitor_heq_of_heq (prelax_comp_obj hGF a) (prelax_comp_obj hGF b)
      (prelax_comp_mapLoose_heq hGF m)).symm
  have hnat : Globular.comp (F.mapGlobular
        (Globular.whiskerRight (ofPrelaxInverseUnit F G hFG hGF a).hom (G.mapLoose m)))
      (F.mapComp (G.mapLoose (looseId a)) (G.mapLoose m)).inv =
      Globular.comp (F.mapComp (looseId (G.obj a)) (G.mapLoose m)).inv
        (Globular.whiskerRight (F.mapGlobular (ofPrelaxInverseUnit F G hFG hGF a).hom)
          (F.mapLoose (G.mapLoose m))) := by
    have h := F.toOplax.mapComp_naturality_globular_left
      (ofPrelaxInverseUnit F G hFG hGF a).hom (G.mapLoose m)
    simp only [toOplax_mapComp] at h
    exact h
  have hunit_left :
      Globular.comp (F.mapComp (looseId (G.obj a)) (G.mapLoose m)).inv
        (Globular.comp (Globular.whiskerRight (F.mapUnit (G.obj a)).inv (F.mapLoose (G.mapLoose m)))
          (leftUnitor (F.mapLoose (G.mapLoose m)))) =
      F.mapGlobular (leftUnitor (G.mapLoose m)) := by
    have h := F.toOplax.mapUnit_left (G.mapLoose m)
    simp only [toOplax_mapComp, toOplax_mapUnit] at h
    exact h
  have h1 := (heq_of_eq hnat).trans <|
    globular_comp_heq_of_heq rfl rfl .rfl .rfl
      (looseComp_heq_of_heq rfl rfl rfl (heq_of_eq h_id_eq) .rfl) .rfl
      (whiskerRight_heq_of_heq rfl rfl rfl .rfl (heq_of_eq h_id_eq)
        (mapGlob_unit_hom_heq F G hFG hGF a) .rfl)
  have hmid := (heq_of_eq h_comp_eq).trans
    (looseComp_heq_of_heq rfl rfl rfl (heq_of_eq h_id_eq) .rfl)
  have hpre := (globular_comp_heq_of_heq rfl rfl .rfl .rfl (heq_of_eq h_comp_eq) .rfl
    (mapGlob_comp_hom_heq F G hFG hGF (looseId a) m)).trans h1
  exact eq_of_heq <|
    (globular_comp_heq_of_heq rfl rfl .rfl hmid .rfl hpre hlu).trans <|
    (heq_of_eq (Globular.comp_assoc _ _ _)).trans (heq_of_eq hunit_left)

private theorem ofPrelaxInverse_mapUnit_right
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b : E} (m : Loose a b) :
    Globular.comp (Globular.whiskerLeft (G.mapLoose m) (ofPrelaxInverseUnit F G hFG hGF b).hom)
        (Globular.comp (ofPrelaxInverseComp F G hFG hGF m (looseId b)).hom
          (G.mapGlobular (rightUnitor m))) =
      rightUnitor (G.mapLoose m) := by
  apply prelax_mapGlobular_inj hFG
  rw [F.mapGlobular_comp, F.mapGlobular_comp, ← Globular.comp_assoc]
  have h_id_eq := prelax_comp_mapLoose_id_eq F G hGF b
  have h_comp_eq := prelax_comp_mapLoose_comp_eq F G hGF m (looseId b)
  have hru := (prelax_comp_mapGlobular_heq hGF (rightUnitor m)).trans
    (rightUnitor_heq_of_heq (prelax_comp_obj hGF a) (prelax_comp_obj hGF b)
      (prelax_comp_mapLoose_heq hGF m)).symm
  have hnat : Globular.comp (F.mapGlobular
        (Globular.whiskerLeft (G.mapLoose m) (ofPrelaxInverseUnit F G hFG hGF b).hom))
      (F.mapComp (G.mapLoose m) (G.mapLoose (looseId b))).inv =
      Globular.comp (F.mapComp (G.mapLoose m) (looseId (G.obj b))).inv
        (Globular.whiskerLeft (F.mapLoose (G.mapLoose m))
          (F.mapGlobular (ofPrelaxInverseUnit F G hFG hGF b).hom)) := by
    have h := F.toOplax.mapComp_naturality_globular_right
      (G.mapLoose m) (ofPrelaxInverseUnit F G hFG hGF b).hom
    simp only [toOplax_mapComp] at h
    exact h
  have hunit_right :
      Globular.comp (F.mapComp (G.mapLoose m) (looseId (G.obj b))).inv
        (Globular.comp (Globular.whiskerLeft (F.mapLoose (G.mapLoose m)) (F.mapUnit (G.obj b)).inv)
          (rightUnitor (F.mapLoose (G.mapLoose m)))) =
      F.mapGlobular (rightUnitor (G.mapLoose m)) := by
    have h := F.toOplax.mapUnit_right (G.mapLoose m)
    simp only [toOplax_mapComp, toOplax_mapUnit] at h
    exact h
  have h1 := (heq_of_eq hnat).trans <|
    globular_comp_heq_of_heq rfl rfl .rfl .rfl
      (looseComp_heq_of_heq rfl rfl rfl .rfl (heq_of_eq h_id_eq)) .rfl
      (whiskerLeft_heq_of_heq rfl rfl rfl .rfl .rfl (heq_of_eq h_id_eq)
        (mapGlob_unit_hom_heq F G hFG hGF b))
  have hmid := (heq_of_eq h_comp_eq).trans
    (looseComp_heq_of_heq rfl rfl rfl .rfl (heq_of_eq h_id_eq))
  have hpre := (globular_comp_heq_of_heq rfl rfl .rfl .rfl (heq_of_eq h_comp_eq) .rfl
    (mapGlob_comp_hom_heq F G hFG hGF m (looseId b))).trans h1
  exact eq_of_heq <|
    (globular_comp_heq_of_heq rfl rfl .rfl hmid .rfl hpre hru).trans <|
    (heq_of_eq (Globular.comp_assoc _ _ _)).trans (heq_of_eq hunit_right)

private theorem ofPrelaxInverse_mapComp_assoc_lhs
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b c d : E} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    HEq
      (Globular.comp
        (F.mapGlobular (Globular.whiskerRight
          (ofPrelaxInverseComp F G hFG hGF m n).hom (G.mapLoose p)))
        (Globular.comp (F.mapGlobular (ofPrelaxInverseComp F G hFG hGF (m ⊙ n) p).hom)
          (F.mapGlobular (G.mapGlobular (associator m n p)))))
      (Globular.comp (F.mapComp (G.mapLoose m ⊙ G.mapLoose n) (G.mapLoose p)).inv
        (Globular.comp (Globular.whiskerRight (F.mapComp (G.mapLoose m) (G.mapLoose n)).inv
            (F.mapLoose (G.mapLoose p)))
          (associator (F.mapLoose (G.mapLoose m)) (F.mapLoose (G.mapLoose n))
            (F.mapLoose (G.mapLoose p))))) := by
  have hmn := prelax_comp_mapLoose_comp_eq F G hGF m n
  have hmn_p := prelax_comp_mapLoose_comp_eq F G hGF (m ⊙ n) p
  have hnp := prelax_comp_mapLoose_comp_eq F G hGF n p
  have hm_np := prelax_comp_mapLoose_comp_eq F G hGF m (n ⊙ p)
  have hassoc := (prelax_comp_mapGlobular_heq hGF (associator m n p)).trans
    (associator_heq_of_heq (prelax_comp_obj hGF a) (prelax_comp_obj hGF b)
      (prelax_comp_obj hGF c) (prelax_comp_obj hGF d)
      (prelax_comp_mapLoose_heq hGF m) (prelax_comp_mapLoose_heq hGF n)
      (prelax_comp_mapLoose_heq hGF p)).symm
  rw [← Globular.comp_assoc]
  have hnat : Globular.comp (F.mapGlobular
        (Globular.whiskerRight (ofPrelaxInverseComp F G hFG hGF m n).hom (G.mapLoose p)))
      (F.mapComp (G.mapLoose (m ⊙ n)) (G.mapLoose p)).inv =
      Globular.comp (F.mapComp (G.mapLoose m ⊙ G.mapLoose n) (G.mapLoose p)).inv
        (Globular.whiskerRight (F.mapGlobular (ofPrelaxInverseComp F G hFG hGF m n).hom)
          (F.mapLoose (G.mapLoose p))) := by
    have h := F.toOplax.mapComp_naturality_globular_left
      (ofPrelaxInverseComp F G hFG hGF m n).hom (G.mapLoose p)
    simp only [toOplax_mapComp] at h
    exact h
  have h1 := (heq_of_eq hnat).trans <|
    globular_comp_heq_of_heq rfl rfl .rfl .rfl
      (looseComp_heq_of_heq rfl rfl rfl (heq_of_eq hmn) .rfl) .rfl
      (whiskerRight_heq_of_heq rfl rfl rfl .rfl (heq_of_eq hmn)
        (mapGlob_comp_hom_heq F G hFG hGF m n) .rfl)
  have hmid := (heq_of_eq hmn_p).trans (looseComp_heq_of_heq rfl rfl rfl (heq_of_eq hmn) .rfl)
  have hpre := (globular_comp_heq_of_heq rfl rfl .rfl .rfl (heq_of_eq hmn_p) .rfl
    (mapGlob_comp_hom_heq F G hFG hGF (m ⊙ n) p)).trans h1
  exact (globular_comp_heq_of_heq rfl rfl .rfl hmid
      (heq_of_eq (hm_np.trans (congrArg (F.mapLoose (G.mapLoose m) ⊙ ·) hnp))) hpre hassoc).trans <|
    heq_of_eq (Globular.comp_assoc _ _ _)

private theorem ofPrelaxInverse_mapComp_assoc_rhs
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b c d : E} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    HEq
      (Globular.comp (F.mapGlobular (associator (G.mapLoose m) (G.mapLoose n) (G.mapLoose p)))
        (Globular.comp
          (F.mapGlobular (Globular.whiskerLeft (G.mapLoose m)
            (ofPrelaxInverseComp F G hFG hGF n p).hom))
          (F.mapGlobular (ofPrelaxInverseComp F G hFG hGF m (n ⊙ p)).hom)))
      (Globular.comp (F.mapGlobular (associator (G.mapLoose m) (G.mapLoose n) (G.mapLoose p)))
        (Globular.comp (F.mapComp (G.mapLoose m) (G.mapLoose n ⊙ G.mapLoose p)).inv
          (Globular.whiskerLeft (F.mapLoose (G.mapLoose m))
            (F.mapComp (G.mapLoose n) (G.mapLoose p)).inv))) := by
  have hnp := prelax_comp_mapLoose_comp_eq F G hGF n p
  have hm_np := prelax_comp_mapLoose_comp_eq F G hGF m (n ⊙ p)
  have hnat : Globular.comp (F.mapGlobular
        (Globular.whiskerLeft (G.mapLoose m) (ofPrelaxInverseComp F G hFG hGF n p).hom))
      (F.mapComp (G.mapLoose m) (G.mapLoose (n ⊙ p))).inv =
      Globular.comp (F.mapComp (G.mapLoose m) (G.mapLoose n ⊙ G.mapLoose p)).inv
        (Globular.whiskerLeft (F.mapLoose (G.mapLoose m))
          (F.mapGlobular (ofPrelaxInverseComp F G hFG hGF n p).hom)) := by
    have h := F.toOplax.mapComp_naturality_globular_right
      (G.mapLoose m) (ofPrelaxInverseComp F G hFG hGF n p).hom
    simp only [toOplax_mapComp] at h
    exact h
  exact globular_comp_heq_of_heq rfl rfl .rfl .rfl
      (heq_of_eq (hm_np.trans (congrArg (F.mapLoose (G.mapLoose m) ⊙ ·) hnp))) .rfl <|
    (globular_comp_heq_of_heq rfl rfl .rfl .rfl (heq_of_eq hm_np) .rfl
      (mapGlob_comp_hom_heq F G hFG hGF m (n ⊙ p))).trans <|
    (heq_of_eq hnat).trans <|
    globular_comp_heq_of_heq rfl rfl .rfl .rfl
      (looseComp_heq_of_heq rfl rfl rfl .rfl (heq_of_eq hnp)) .rfl <|
    whiskerLeft_heq_of_heq rfl rfl rfl .rfl .rfl (heq_of_eq hnp)
      (mapGlob_comp_hom_heq F G hFG hGF n p)

private theorem ofPrelaxInverse_mapComp_assoc
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b c d : E} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    Globular.comp (Globular.whiskerRight (ofPrelaxInverseComp F G hFG hGF m n).hom (G.mapLoose p))
        (Globular.comp (ofPrelaxInverseComp F G hFG hGF (m ⊙ n) p).hom
          (G.mapGlobular (associator m n p))) =
      Globular.comp (associator (G.mapLoose m) (G.mapLoose n) (G.mapLoose p))
        (Globular.comp
          (Globular.whiskerLeft (G.mapLoose m) (ofPrelaxInverseComp F G hFG hGF n p).hom)
          (ofPrelaxInverseComp F G hFG hGF m (n ⊙ p)).hom) := by
  apply prelax_mapGlobular_inj hFG
  simp only [F.mapGlobular_comp]
  have hassoc_law :
      Globular.comp (F.mapGlobular (associator (G.mapLoose m) (G.mapLoose n) (G.mapLoose p)))
          (Globular.comp (F.mapComp (G.mapLoose m) (G.mapLoose n ⊙ G.mapLoose p)).inv
            (Globular.whiskerLeft (F.mapLoose (G.mapLoose m))
              (F.mapComp (G.mapLoose n) (G.mapLoose p)).inv)) =
        Globular.comp (F.mapComp (G.mapLoose m ⊙ G.mapLoose n) (G.mapLoose p)).inv
          (Globular.comp (Globular.whiskerRight (F.mapComp (G.mapLoose m) (G.mapLoose n)).inv
              (F.mapLoose (G.mapLoose p)))
            (associator (F.mapLoose (G.mapLoose m)) (F.mapLoose (G.mapLoose n))
              (F.mapLoose (G.mapLoose p)))) := by
    have h := F.toOplax.mapComp_assoc (G.mapLoose m) (G.mapLoose n) (G.mapLoose p)
    simp only [toOplax_mapComp] at h
    exact h
  exact eq_of_heq <|
    (ofPrelaxInverse_mapComp_assoc_lhs F G hFG hGF m n p).trans <|
    (heq_of_eq hassoc_law.symm).trans
    (ofPrelaxInverse_mapComp_assoc_rhs F G hFG hGF m n p).symm

/-- Endow a strict prelax inverse `G` of a pseudo double functor `F` with the canonical pseudo
double functor structure whose unit and composition comparisons are `G.mapGlobularIso` applied to
the inverses of those of `F`. -/
-- Exposed so `toPrelaxDoubleFunctor`, `obj`, and `mapLoose` reduce in dependent comparison types.
@[expose] def ofPrelaxInverse
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E) :
    PseudoDoubleFunctor E D where
  __ := G
  mapUnit b := cast (by exact ofPrelaxInverse_mapUnit_type F G hFG hGF b)
    (G.mapGlobularIso (F.mapUnit (G.obj b)).symm)
  mapComp m n := cast (by exact ofPrelaxInverse_mapComp_type F G hFG hGF m n)
    (G.mapGlobularIso (F.mapComp (G.mapLoose m) (G.mapLoose n)).symm)
  mapUnit_naturality f := by exact ofPrelaxInverse_mapUnit_naturality F G hFG hGF f
  mapComp_naturality α β := by exact ofPrelaxInverse_mapComp_naturality F G hFG hGF α β
  mapComp_assoc m n p := by exact ofPrelaxInverse_mapComp_assoc F G hFG hGF m n p
  mapUnit_left m := by exact ofPrelaxInverse_mapUnit_left F G hFG hGF m
  mapUnit_right m := by exact ofPrelaxInverse_mapUnit_right F G hFG hGF m

@[simp]
theorem ofPrelaxInverse_toPrelaxDoubleFunctor
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E) :
    (ofPrelaxInverse F G hFG hGF).toPrelaxDoubleFunctor = G := (rfl)

theorem ofPrelaxInverse_mapUnit_heq (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E) (b : E) :
    HEq ((ofPrelaxInverse F G hFG hGF).mapUnit b) (G.mapGlobularIso (F.mapUnit (G.obj b)).symm) :=
  cast_heq _ _

theorem ofPrelaxInverse_mapUnit_hom_heq (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E) (b : E) :
    HEq ((ofPrelaxInverse F G hFG hGF).mapUnit b).hom (G.mapGlobular (F.mapUnit (G.obj b)).inv) :=
  (ofPrelaxInverseUnit_proj F G hFG hGF b).1

theorem ofPrelaxInverse_mapUnit_inv_heq (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E) (b : E) :
    HEq ((ofPrelaxInverse F G hFG hGF).mapUnit b).inv (G.mapGlobular (F.mapUnit (G.obj b)).hom) :=
  (ofPrelaxInverseUnit_proj F G hFG hGF b).2

theorem ofPrelaxInverse_mapComp_heq (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b c : E} (m : Loose a b) (n : Loose b c) :
    HEq ((ofPrelaxInverse F G hFG hGF).mapComp m n)
      (G.mapGlobularIso (F.mapComp (G.mapLoose m) (G.mapLoose n)).symm) :=
  cast_heq _ _

theorem ofPrelaxInverse_mapComp_hom_heq (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b c : E} (m : Loose a b) (n : Loose b c) :
    HEq ((ofPrelaxInverse F G hFG hGF).mapComp m n).hom
      (G.mapGlobular (F.mapComp (G.mapLoose m) (G.mapLoose n)).inv) :=
  (ofPrelaxInverseComp_proj F G hFG hGF m n).1

theorem ofPrelaxInverse_mapComp_inv_heq (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b c : E} (m : Loose a b) (n : Loose b c) :
    HEq ((ofPrelaxInverse F G hFG hGF).mapComp m n).inv
      (G.mapGlobular (F.mapComp (G.mapLoose m) (G.mapLoose n)).hom) :=
  (ofPrelaxInverseComp_proj F G hFG hGF m n).2

private theorem comp_ofPrelaxInverse_mapUnit
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E) (a : D) :
    HEq
      (Globular.comp ((ofPrelaxInverse F G hFG hGF).mapUnit (F.obj a)).hom
        ((ofPrelaxInverse F G hFG hGF).mapGlobular (F.mapUnit a).hom))
      (cellId (looseId a)) := by
  have ha := prelax_comp_obj hFG a
  have hstep : HEq ((ofPrelaxInverse F G hFG hGF).mapUnit (F.obj a)).hom
      (G.mapGlobular (F.mapUnit a).inv) :=
    (ofPrelaxInverseUnit_proj F G hFG hGF (F.obj a)).1.trans (by
      have aux : ∀ {x : D} (_ : x = a),
          HEq (G.mapGlobular (F.mapUnit x).inv) (G.mapGlobular (F.mapUnit a).inv) := by
        intro x hx; subst hx; rfl
      exact aux (x := G.obj (F.obj a)) ha)
  refine (globular_comp_heq_of_heq rfl rfl
    ((looseId_heq ha).trans (prelax_comp_mapLoose_heq hFG (looseId a)).symm)
    (show HEq ((ofPrelaxInverse F G hFG hGF).mapLoose (looseId (F.obj a)))
      (G.mapLoose (looseId (F.obj a))) from .rfl)
    (show HEq ((ofPrelaxInverse F G hFG hGF).mapLoose (F.mapLoose (looseId a)))
      (G.mapLoose (F.mapLoose (looseId a))) from .rfl) hstep
    (show HEq ((ofPrelaxInverse F G hFG hGF).mapGlobular (F.mapUnit a).hom)
      (G.mapGlobular (F.mapUnit a).hom) from .rfl)).trans ?_
  rw [← G.mapGlobular_comp, Globular.comp_def, (F.mapUnit a).inv_hom_id, G.mapGlobular_cellId]
  exact cellId_heq_of_heq ha ha (prelax_comp_mapLoose_heq hFG (looseId a))

private theorem comp_ofPrelaxInverse_mapComp
    (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E)
    {a b c : D} (m : Loose a b) (n : Loose b c) :
    HEq
      (Globular.comp ((ofPrelaxInverse F G hFG hGF).mapComp (F.mapLoose m) (F.mapLoose n)).hom
        ((ofPrelaxInverse F G hFG hGF).mapGlobular (F.mapComp m n).hom))
      (cellId (m ⊙ n)) := by
  have ha := prelax_comp_obj hFG a
  have hb := prelax_comp_obj hFG b
  have hc := prelax_comp_obj hFG c
  have hm := prelax_comp_mapLoose_heq hFG m
  have hn := prelax_comp_mapLoose_heq hFG n
  have haux : ∀ {a' b' c' : D} (_ : a' = a) (_ : b' = b) (_ : c' = c)
      {m' : Loose a' b'} {n' : Loose b' c'}, HEq m' m → HEq n' n →
      HEq (G.mapGlobular (F.mapComp m' n').inv) (G.mapGlobular (F.mapComp m n).inv) := by
    intro _ _ _ ha' hb' hc' _ _ hm' hn'
    subst ha' hb' hc'; cases eq_of_heq hm'; cases eq_of_heq hn'; rfl
  refine (globular_comp_heq_of_heq rfl rfl
    ((looseComp_heq_of_heq ha hb hc hm hn).trans
      (prelax_comp_mapLoose_heq hFG (m ⊙ n)).symm)
    .rfl
    (show HEq ((ofPrelaxInverse F G hFG hGF).mapLoose (F.mapLoose (m ⊙ n)))
      (G.mapLoose (F.mapLoose (m ⊙ n))) from .rfl)
    ((ofPrelaxInverseComp_proj F G hFG hGF (F.mapLoose m) (F.mapLoose n)).1.trans
      (haux ha hb hc hm hn))
    (show HEq ((ofPrelaxInverse F G hFG hGF).mapGlobular (F.mapComp m n).hom)
      (G.mapGlobular (F.mapComp m n).hom) from .rfl)).trans ?_
  rw [← G.mapGlobular_comp, Globular.comp_def, (F.mapComp m n).inv_hom_id, G.mapGlobular_cellId]
  exact cellId_heq_of_heq ha hc (prelax_comp_mapLoose_heq hFG (m ⊙ n))

/-- `F` followed by `ofPrelaxInverse F G hFG hGF` is strictly the identity pseudo double functor. -/
theorem comp_ofPrelaxInverse (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E) :
    F.comp (ofPrelaxInverse F G hFG hGF) = PseudoDoubleFunctor.id D := by
  apply ext_toLax
  refine LaxDoubleFunctor.hext hFG ?_ ?_
  · intro a
    simp only [toLax_mapUnit, comp_mapUnit, id_mapUnit, CellIso.trans_hom, CellIso.refl_hom,
      PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def]
    exact comp_ofPrelaxInverse_mapUnit F G hFG hGF a
  · intro a b c m n
    simp only [toLax_mapComp, comp_mapComp, id_mapComp, CellIso.trans_hom, CellIso.refl_hom,
      PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def]
    exact comp_ofPrelaxInverse_mapComp F G hFG hGF m n

/-- `ofPrelaxInverse F G hFG hGF` followed by `F` is strictly the identity pseudo double functor. -/
theorem ofPrelaxInverse_comp (F : PseudoDoubleFunctor D E) (G : PrelaxDoubleFunctor E D)
    (hFG : F.toPrelaxDoubleFunctor.comp G = PrelaxDoubleFunctor.id D)
    (hGF : G.comp F.toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id E) :
    (ofPrelaxInverse F G hFG hGF).comp F = PseudoDoubleFunctor.id E := by
  apply ext_toLax
  refine LaxDoubleFunctor.hext hGF ?_ ?_
  · intro b
    simp only [toLax_mapUnit, comp_mapUnit, id_mapUnit, CellIso.trans_hom, CellIso.refl_hom,
      PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def]
    dsimp only [ofPrelaxInverse]
    have hb := prelax_comp_obj hGF b
    refine (globular_comp_heq_of_heq rfl rfl .rfl .rfl
      ((prelax_comp_mapLoose_heq hGF (looseId b)).trans (looseId_heq hb.symm))
      .rfl (mapGlob_unit_hom_heq F G hFG hGF b)).trans ?_
    rw [Globular.comp_def, (F.mapUnit (G.obj b)).hom_inv_id]
    exact cellId_heq_of_heq hb hb (looseId_heq hb)
  · intro a b c m n
    simp only [toLax_mapComp, comp_mapComp, id_mapComp, CellIso.trans_hom, CellIso.refl_hom,
      PrelaxDoubleFunctor.mapGlobularIso_hom, ← Globular.comp_def]
    dsimp only [ofPrelaxInverse]
    have ha := prelax_comp_obj hGF a
    have hb := prelax_comp_obj hGF b
    have hc := prelax_comp_obj hGF c
    have hml := looseComp_heq_of_heq ha hb hc
      (prelax_comp_mapLoose_heq hGF m) (prelax_comp_mapLoose_heq hGF n)
    refine (globular_comp_heq_of_heq rfl rfl .rfl .rfl
      ((prelax_comp_mapLoose_heq hGF (m ⊙ n)).trans hml.symm)
      .rfl (mapGlob_comp_hom_heq F G hFG hGF m n)).trans ?_
    rw [Globular.comp_def, (F.mapComp (G.mapLoose m) (G.mapLoose n)).hom_inv_id]
    exact cellId_heq_of_heq ha hc hml

end TauCeti.PseudoDoubleFunctor
