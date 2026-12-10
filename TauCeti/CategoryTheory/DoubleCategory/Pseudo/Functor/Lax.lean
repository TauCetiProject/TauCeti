/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Prelax
public import TauCeti.CategoryTheory.Bicategory.Functor.Lax

/-!
# Lax double functors

A lax double functor `F : LaxDoubleFunctor D E` between pseudo double categories is a prelax
double functor equipped with natural globular comparison cells

```text
mapUnit a : looseId (F.obj a) ⟶ F.mapLoose (looseId a)
mapComp m n : F.mapLoose m ⊙ F.mapLoose n ⟶ F.mapLoose (m ⊙ n)
```

satisfying the associativity and left/right unit coherence laws. A lax double functor is *normal*
(`LaxDoubleFunctor.IsNormal`) when every `mapUnit a` is an invertible cell.

## Main declarations

* `TauCeti.LaxDoubleFunctor`: lax double functors between pseudo double categories, their identity
  and composition, normality (`LaxDoubleFunctor.IsNormal`), and the induced lax functor
  `toLaxFunctor : LooseBicat D ⥤ᴸ LooseBicat E`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Definition 6.1 and Remark 6.21.
* M. Grandis and R. Paré, *Limits in double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **40** (1999), no. 3, 162–220, §§1, 7.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃ u₄ v₄ w₄ x₄

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct Bicategory

/-! ### Lax double functors -/

/-- A lax double functor between pseudo double categories: a prelax double functor equipped with
natural globular comparison cells `mapUnit : looseId (obj a) ⟶ mapLoose (looseId a)` and
`mapComp : mapLoose m ⊙ mapLoose n ⟶ mapLoose (m ⊙ n)` satisfying the associativity and unit
coherence laws. -/
structure LaxDoubleFunctor
    (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    (E : Type u₂) [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    extends PrelaxDoubleFunctor D E where
  /-- Comparison cell for loose identities. -/
  mapUnit : ∀ a : D, Globular (looseId (obj a)) (mapLoose (looseId a))
  /-- Comparison cell for loose composition. -/
  mapComp : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
    Globular (mapLoose m ⊙ mapLoose n) (mapLoose (m ⊙ n))
  /-- Naturality of `mapUnit` against unit cells of tight arrows. -/
  mapUnit_naturality : ∀ {a c : D} (f : a ⟶ c),
    vcomp (unitCell (map f)) (mapUnit c) (Category.comp_id _) (Category.comp_id _) =
      vcomp (mapUnit a) (mapCell (unitCell f)) (Category.id_comp _) (Category.id_comp _)
  /-- Naturality of `mapComp` against arbitrary cells. -/
  mapComp_naturality : ∀ {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h),
    vcomp (hcomp (mapCell α) (mapCell β)) (mapComp n n')
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (mapComp m m') (mapCell (hcomp α β)) (Category.id_comp _) (Category.id_comp _)
  /-- Associativity coherence for `mapComp`. -/
  mapComp_assoc : ∀ {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d),
    Globular.comp (Globular.whiskerRight (mapComp m n) (mapLoose p))
        (Globular.comp (mapComp (m ⊙ n) p) (toPrelaxDoubleFunctor.mapGlobular (associator m n p))) =
      Globular.comp (associator (mapLoose m) (mapLoose n) (mapLoose p))
        (Globular.comp (Globular.whiskerLeft (mapLoose m) (mapComp n p)) (mapComp m (n ⊙ p)))
  /-- Left unit coherence for `mapUnit` and `mapComp`. -/
  mapUnit_left : ∀ {a b : D} (m : Loose a b),
    Globular.comp (Globular.whiskerRight (mapUnit a) (mapLoose m))
        (Globular.comp (mapComp (looseId a) m) (toPrelaxDoubleFunctor.mapGlobular (leftUnitor m))) =
      leftUnitor (mapLoose m)
  /-- Right unit coherence for `mapUnit` and `mapComp`. -/
  mapUnit_right : ∀ {a b : D} (m : Loose a b),
    Globular.comp (Globular.whiskerLeft (mapLoose m) (mapUnit b))
        (Globular.comp (mapComp m (looseId b))
          (toPrelaxDoubleFunctor.mapGlobular (rightUnitor m))) =
      rightUnitor (mapLoose m)

namespace LaxDoubleFunctor

attribute [simp] mapUnit_naturality mapComp_naturality

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  {L : Type u₄} [Category.{v₄} L] [PseudoDoubleCategory.{u₄, v₄, w₄, x₄} L]

/-- Two lax double functors are equal when their underlying prelax double functors agree and their
unit and composition comparison cells are heterogeneously equal. -/
theorem hext {F G : LaxDoubleFunctor D E}
    (hpre : F.toPrelaxDoubleFunctor = G.toPrelaxDoubleFunctor)
    (hunit : ∀ a : D, HEq (F.mapUnit a) (G.mapUnit a))
    (hcomp : ∀ {a b c : D} (m : Loose a b) (n : Loose b c), HEq (F.mapComp m n) (G.mapComp m n)) :
    F = G := by
  cases F with | mk Fpre Funit Fcomp _ _ _ _ _ =>
  cases G with | mk Gpre Gunit Gcomp _ _ _ _ _ =>
  dsimp only at hpre
  subst hpre
  have hu : @Funit = @Gunit := by funext a; exact eq_of_heq (hunit a)
  subst hu
  have hc : @Fcomp = @Gcomp := by funext a b c m n; exact eq_of_heq (hcomp m n)
  subst hc
  rfl

/-- Naturality of the composition comparison against two globular cells. -/
theorem mapComp_naturality_globular (F : LaxDoubleFunctor D E) {a b c : D}
    {m m' : Loose a b} {n n' : Loose b c} (α : Globular m m') (β : Globular n n') :
    Globular.comp (hcomp (F.mapGlobular α) (F.mapGlobular β)) (F.mapComp m' n') =
      Globular.comp (F.mapComp m n) (F.mapGlobular (hcomp α β)) := by
  have h := congrArg (Cell.cast · (F.map_id a) (F.map_id c)) (F.mapComp_naturality α β)
  simpa only [PseudoDoubleCategory.cast_vcomp, F.mapCell_globular α,
    F.mapCell_globular β, PseudoDoubleCategory.hcomp_cast,
    PseudoDoubleCategory.vcomp_cast_left, F.mapCell_globular (hcomp α β),
    PseudoDoubleCategory.vcomp_cast_right, ← Globular.comp_def] using h

/-- Naturality of `mapComp` in its left argument, against right whiskering of globular cells. -/
theorem mapComp_naturality_globular_left (F : LaxDoubleFunctor D E) {a b c : D}
    {m m' : Loose a b} (α : Globular m m') (n : Loose b c) :
    Globular.comp (Globular.whiskerRight (F.mapGlobular α) (F.mapLoose n)) (F.mapComp m' n) =
      Globular.comp (F.mapComp m n) (F.mapGlobular (Globular.whiskerRight α n)) := by
  simpa only [Globular.whiskerRight_def, PrelaxDoubleFunctor.mapGlobular_cellId] using
    F.mapComp_naturality_globular α (cellId n)

/-- Naturality of `mapComp` in its right argument, against left whiskering of globular cells. -/
theorem mapComp_naturality_globular_right (F : LaxDoubleFunctor D E) {a b c : D}
    (m : Loose a b) {n n' : Loose b c} (β : Globular n n') :
    Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapGlobular β)) (F.mapComp m n') =
      Globular.comp (F.mapComp m n) (F.mapGlobular (Globular.whiskerLeft m β)) := by
  simpa only [Globular.whiskerLeft_def, PrelaxDoubleFunctor.mapGlobular_cellId] using
    F.mapComp_naturality_globular (cellId m) β

/-- Left-unitor coherence of a lax double functor, rearranged to express `F.mapGlobular` of
`leftUnitorInv m`. -/
theorem mapUnit_left_inv (F : LaxDoubleFunctor D E) {a b : D} (m : Loose a b) :
    Globular.comp (leftUnitorInv (F.mapLoose m))
        (Globular.comp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose m))
          (F.mapComp (looseId a) m)) =
      F.mapGlobular (leftUnitorInv m) := by
  rw [Globular.comp_def, ← leftUnitorIso_inv (F.mapLoose m), CellIso.inv_vcomp_eq_iff,
    ← leftUnitorIso_inv m, ← PrelaxDoubleFunctor.mapGlobularIso_inv, CellIso.eq_vcomp_inv_iff]
  simpa only [PrelaxDoubleFunctor.mapGlobularIso_hom, leftUnitorIso_hom,
    ← Globular.comp_def, Globular.comp_assoc] using F.mapUnit_left m

/-- Right-unitor coherence of a lax double functor, rearranged to express `F.mapGlobular` of
`rightUnitorInv m`. -/
theorem mapUnit_right_inv (F : LaxDoubleFunctor D E) {a b : D} (m : Loose a b) :
    Globular.comp (rightUnitorInv (F.mapLoose m))
        (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b))
          (F.mapComp m (looseId b))) =
      F.mapGlobular (rightUnitorInv m) := by
  rw [Globular.comp_def, ← rightUnitorIso_inv (F.mapLoose m), CellIso.inv_vcomp_eq_iff,
    ← rightUnitorIso_inv m, ← PrelaxDoubleFunctor.mapGlobularIso_inv, CellIso.eq_vcomp_inv_iff]
  simpa only [PrelaxDoubleFunctor.mapGlobularIso_hom, rightUnitorIso_hom,
    ← Globular.comp_def, Globular.comp_assoc] using F.mapUnit_right m

/-- The lax functor between loose bicategories induced by a lax double functor. -/
-- The body is exposed so `obj`, `map`, `mapId`, and `mapComp` compute definitionally.
@[expose] def toLaxFunctor (F : LaxDoubleFunctor D E) : LooseBicat D ⥤ᴸ LooseBicat E where
  toPrelaxFunctor := F.toPrelaxDoubleFunctor.toPrelaxFunctor
  mapId a := F.mapUnit a.obj
  mapComp m n := F.mapComp m n
  mapComp_naturality_left {a b c m m'} α n :=
    F.mapComp_naturality_globular_left α n |>.symm
  mapComp_naturality_right {a b c} m {n n'} β :=
    F.mapComp_naturality_globular_right m β |>.symm
  map₂_associator {a b c d} m n p := by
    -- The final rfl computes the designated LooseBicat composition in the dependent
    -- comparison-cell types; rewriting comp_def there has an ill-typed motive.
    convert F.mapComp_assoc m n p using 1 <;>
      (simp [LooseBicat.associator_hom, LooseBicat.comp₂_def,
        -LooseBicat.hom_id_def, -LooseBicat.hom_comp_def]; rfl)
  map₂_leftUnitor {a b} m := by
    -- Compute the designated LooseBicat and PrelaxFunctor operations in the dependent
    -- comparison-cell types; id_def/comp_def cannot rewrite that type with a well-typed motive.
    convert (F.mapUnit_left_inv m).symm using 1 <;>
      (simp [LooseBicat.leftUnitor_inv, LooseBicat.comp₂_def,
        -LooseBicat.hom_id_def, -LooseBicat.hom_comp_def]; rfl)
  map₂_rightUnitor {a b} m := by
    -- Compute the designated LooseBicat and PrelaxFunctor operations in the dependent
    -- comparison-cell types; id_def/comp_def cannot rewrite that type with a well-typed motive.
    convert (F.mapUnit_right_inv m).symm using 1 <;>
      (simp [LooseBicat.rightUnitor_inv, LooseBicat.comp₂_def,
        -LooseBicat.hom_id_def, -LooseBicat.hom_comp_def]; rfl)

@[simp]
theorem toLaxFunctor_obj (F : LaxDoubleFunctor D E) (a : LooseBicat D) :
    F.toLaxFunctor.obj a = ⟨F.obj a.obj⟩ := (rfl)

@[simp]
theorem toLaxFunctor_map (F : LaxDoubleFunctor D E) {a b : LooseBicat D} (m : a ⟶ b) :
    F.toLaxFunctor.map m = F.mapLoose m := (rfl)

@[simp]
theorem toLaxFunctor_map₂ (F : LaxDoubleFunctor D E) {a b : LooseBicat D} {m n : a ⟶ b}
    (α : m ⟶ n) : F.toLaxFunctor.map₂ α = F.mapGlobular α := (rfl)

@[simp]
theorem toLaxFunctor_mapId (F : LaxDoubleFunctor D E) (a : LooseBicat D) :
    F.toLaxFunctor.mapId a = F.mapUnit a.obj := (rfl)

@[simp]
theorem toLaxFunctor_mapComp (F : LaxDoubleFunctor D E) {a b c : LooseBicat D}
    (m : a ⟶ b) (n : b ⟶ c) : F.toLaxFunctor.mapComp m n = F.mapComp m n := (rfl)

variable (D) in
/-- The identity lax double functor. -/
-- The body is exposed so `id_comp`, `comp_id`, and `id_toLaxFunctor` hold cleanly.
@[expose] def id : LaxDoubleFunctor D D where
  __ := PrelaxDoubleFunctor.id D
  mapUnit a := cellId (looseId a)
  mapComp m n := cellId (m ⊙ n)
  mapUnit_naturality f := by
    dsimp only [PrelaxDoubleFunctor.id, Functor.id]
    simp
  mapComp_naturality α β := by
    dsimp only [PrelaxDoubleFunctor.id]
    simp
  mapComp_assoc m n p := by
    dsimp only [PrelaxDoubleFunctor.id]
    simp [PrelaxDoubleFunctor.mapGlobular_def, ← Globular.id_def]
  mapUnit_left m := by
    dsimp only [PrelaxDoubleFunctor.id]
    simp [PrelaxDoubleFunctor.mapGlobular_def, ← Globular.id_def]
  mapUnit_right m := by
    dsimp only [PrelaxDoubleFunctor.id]
    simp [PrelaxDoubleFunctor.mapGlobular_def, ← Globular.id_def]

@[simp]
theorem id_toPrelaxDoubleFunctor : (id D).toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id D := (rfl)

@[simp]
theorem id_mapUnit (a : D) : (id D).mapUnit a = cellId (looseId a) := (rfl)

@[simp]
theorem id_mapComp {a b c : D} (m : Loose a b) (n : Loose b c) :
    (id D).mapComp m n = cellId (m ⊙ n) := (rfl)

@[simp]
theorem id_toLaxFunctor : (id D).toLaxFunctor = LaxFunctor.id (LooseBicat D) := by
  have hid : ∀ a : LooseBicat D, HEq ((id D).toLaxFunctor.mapId a)
      ((LaxFunctor.id (LooseBicat D)).mapId a) := fun a => heq_of_eq (by
    dsimp only [toLaxFunctor, id, PrelaxDoubleFunctor.id, Functor.id, LaxFunctor.id]
    simp [LooseBicat.id₂_def, ← Globular.id_def, -LooseBicat.hom_id_def]
    -- Compute the designated LooseBicat operation in the dependent identity-cell type;
    -- id_def/comp_def cannot rewrite that type with a well-typed motive.
    rfl)
  have hcomp : ∀ {a b c : LooseBicat D} (m : a ⟶ b) (n : b ⟶ c),
      HEq ((id D).toLaxFunctor.mapComp m n)
        ((LaxFunctor.id (LooseBicat D)).mapComp m n) := fun m n => heq_of_eq (by
    dsimp only [toLaxFunctor, id, PrelaxDoubleFunctor.id, LaxFunctor.id]
    simp [LooseBicat.id₂_def, ← Globular.id_def, -LooseBicat.hom_id_def]
    -- Compute the designated LooseBicat operation in the dependent identity-cell type;
    -- id_def/comp_def cannot rewrite that type with a well-typed motive.
    rfl)
  exact LaxFunctor.hext PrelaxDoubleFunctor.id_toPrelaxFunctor hid hcomp

private theorem comp_mapUnit_naturality (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    {a c : D} (f : a ⟶ c) :
    vcomp (unitCell (G.map (F.map f)))
        (Globular.comp (G.mapUnit (F.obj c)) (G.mapGlobular (F.mapUnit c)))
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (Globular.comp (G.mapUnit (F.obj a)) (G.mapGlobular (F.mapUnit a)))
        (G.mapCell (F.mapCell (unitCell f))) (Category.id_comp _) (Category.id_comp _) := by
  rw [Globular.vcomp_comp, G.mapUnit_naturality, Globular.vcomp_assoc]
  simp only [PrelaxDoubleFunctor.mapGlobular_def,
    PseudoDoubleCategory.vcomp_cast_right,
    ← G.mapCell_vcomp (hf := Category.comp_id _) (hg := Category.comp_id _)]
  simp only [F.mapUnit_naturality, G.mapCell_vcomp]
  simp only [Globular.comp_vcomp, PseudoDoubleCategory.vcomp_cast_left]

private theorem comp_mapComp_naturality (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h) :
    vcomp (hcomp (G.mapCell (F.mapCell α)) (G.mapCell (F.mapCell β)))
        (Globular.comp (G.mapComp (F.mapLoose n) (F.mapLoose n'))
          (G.mapGlobular (F.mapComp n n')))
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (Globular.comp (G.mapComp (F.mapLoose m) (F.mapLoose m'))
          (G.mapGlobular (F.mapComp m m')))
        (G.mapCell (F.mapCell (hcomp α β))) (Category.id_comp _) (Category.id_comp _) := by
  rw [Globular.vcomp_comp, G.mapComp_naturality, Globular.vcomp_assoc]
  simp only [PrelaxDoubleFunctor.mapGlobular_def,
    PseudoDoubleCategory.vcomp_cast_right,
    ← G.mapCell_vcomp (hf := Category.comp_id _) (hg := Category.comp_id _)]
  simp only [F.mapComp_naturality, G.mapCell_vcomp]
  simp only [Globular.comp_vcomp, PseudoDoubleCategory.vcomp_cast_left]

/-- Composition of lax double functors. -/
-- The body is exposed so `comp_assoc`, `id_comp`, and `comp_id` hold cleanly.
-- For the three coherence fields, unfolding bicategory-functor composition identifies its
-- comparison cells with the globular composites above; the remaining rewrites are the
-- LooseBicat coherence projections.
@[expose] def comp (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K) :
    LaxDoubleFunctor D K where
  __ := F.toPrelaxDoubleFunctor.comp G.toPrelaxDoubleFunctor
  mapUnit a := Globular.comp (G.mapUnit (F.obj a)) (G.mapGlobular (F.mapUnit a))
  mapComp m n := Globular.comp (G.mapComp (F.mapLoose m) (F.mapLoose n))
    (G.mapGlobular (F.mapComp m n))
  mapUnit_naturality f := by exact F.comp_mapUnit_naturality G f
  mapComp_naturality α β := by exact F.comp_mapComp_naturality G α β
  mapComp_assoc {a b c d} m n p := by
    have h := (F.toLaxFunctor.comp G.toLaxFunctor).map₂_associator
      (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩) m n p
    dsimp only [LaxFunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp,
      toLaxFunctor] at h
    rw [PrelaxDoubleFunctor.comp_mapGlobular]
    dsimp only [PrelaxDoubleFunctor.comp, Functor.comp]
    simp only [LooseBicat.associator_hom] at h
    exact h
  mapUnit_left {a b} m := by
    have h := ((F.toLaxFunctor.comp G.toLaxFunctor).map₂_leftUnitor_hom
      (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) m).symm
    dsimp only [LaxFunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp,
      toLaxFunctor] at h
    rw [PrelaxDoubleFunctor.comp_mapGlobular]
    dsimp only [PrelaxDoubleFunctor.comp, Functor.comp]
    simp only [LooseBicat.leftUnitor_hom] at h
    exact h
  mapUnit_right {a b} m := by
    have h := ((F.toLaxFunctor.comp G.toLaxFunctor).map₂_rightUnitor_hom
      (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) m).symm
    dsimp only [LaxFunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp,
      toLaxFunctor] at h
    rw [PrelaxDoubleFunctor.comp_mapGlobular]
    dsimp only [PrelaxDoubleFunctor.comp, Functor.comp]
    simp only [LooseBicat.rightUnitor_hom] at h
    exact h

@[simp]
theorem comp_toPrelaxDoubleFunctor (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K) :
    (F.comp G).toPrelaxDoubleFunctor = F.toPrelaxDoubleFunctor.comp G.toPrelaxDoubleFunctor :=
  (rfl)

@[simp]
theorem comp_mapUnit (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K) (a : D) :
    (F.comp G).mapUnit a = Globular.comp (G.mapUnit (F.obj a)) (G.mapGlobular (F.mapUnit a)) :=
  (rfl)

/-- Vertically composing `(F.comp G).mapUnit a` with `(F.comp G).mapCell α` agrees with applying
`G.mapCell` to `vcomp (F.mapUnit a) (F.mapCell α)` and precomposing with `G.mapUnit (F.obj a)`. -/
theorem comp_mapUnit_vcomp_comp_mapCell (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    {a c d : D} {n : Loose c d} {f : a ⟶ c} {g : a ⟶ d} (α : Cell (looseId a) n f g)
    {fF : F.obj a ⟶ F.obj c} {gF : F.obj a ⟶ F.obj d}
    {f' : G.obj (F.obj a) ⟶ G.obj (F.obj c)} {g' : G.obj (F.obj a) ⟶ G.obj (F.obj d)}
    (hfF : 𝟙 (F.obj a) ≫ F.map f = fF) (hgF : 𝟙 (F.obj a) ≫ F.map g = gF)
    (hfG : 𝟙 (G.obj (F.obj a)) ≫ G.map fF = f') (hgG : 𝟙 (G.obj (F.obj a)) ≫ G.map gF = g') :
    vcomp ((F.comp G).mapUnit a) ((F.comp G).mapCell α)
        ((Category.id_comp _).trans ((congrArg G.map ((Category.id_comp _).symm.trans hfF)).trans
          ((Category.id_comp _).symm.trans hfG)))
        ((Category.id_comp _).trans ((congrArg G.map ((Category.id_comp _).symm.trans hgF)).trans
          ((Category.id_comp _).symm.trans hgG))) =
      vcomp (G.mapUnit (F.obj a))
        (G.mapCell (vcomp (F.mapUnit a) (F.mapCell α) hfF hgF)) hfG hgG := by
  have hcell :
      vcomp (G.mapGlobular (F.mapUnit a)) (G.mapCell (F.mapCell α))
          (by simpa [Category.id_comp] using congrArg G.map (by simpa [Category.id_comp] using hfF))
          (by simpa [Category.id_comp] using
            congrArg G.map (by simpa [Category.id_comp] using hgF)) =
        G.mapCell (vcomp (F.mapUnit a) (F.mapCell α) hfF hgF) := by
    rw [PrelaxDoubleFunctor.mapGlobular_def, PseudoDoubleCategory.vcomp_cast_left,
      ← G.mapCell_vcomp (F.mapUnit a) (F.mapCell α) hfF hgF]
  rw [← hcell]
  dsimp only [comp, PrelaxDoubleFunctor.comp]
  rw [Globular.comp_def]
  exact PseudoDoubleCategory.vcomp_assoc (G.mapUnit (F.obj a)) (G.mapGlobular (F.mapUnit a))
    (G.mapCell (F.mapCell α)) (Category.id_comp _) (Category.id_comp _) _ _ _ _ hfG hgG

@[simp]
theorem comp_mapComp (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    {a b c : D} (m : Loose a b) (n : Loose b c) :
    (F.comp G).mapComp m n =
      Globular.comp (G.mapComp (F.mapLoose m) (F.mapLoose n)) (G.mapGlobular (F.mapComp m n)) :=
  (rfl)

@[simp]
theorem comp_toLaxFunctor (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K) :
    (F.comp G).toLaxFunctor = F.toLaxFunctor.comp G.toLaxFunctor := by
  have hid : ∀ a : LooseBicat D, HEq ((F.comp G).toLaxFunctor.mapId a)
      ((F.toLaxFunctor.comp G.toLaxFunctor).mapId a) := fun a => heq_of_eq
    (LooseBicat.comp₂_def (a := ⟨G.obj (F.obj a.obj)⟩) (b := ⟨G.obj (F.obj a.obj)⟩)
      (G.mapUnit (F.obj a.obj)) (G.mapGlobular (F.mapUnit a.obj))).symm
  have hcomp : ∀ {a b c : LooseBicat D} (m : a ⟶ b) (n : b ⟶ c),
      HEq ((F.comp G).toLaxFunctor.mapComp m n)
        ((F.toLaxFunctor.comp G.toLaxFunctor).mapComp m n) := fun {a _ c} m n => heq_of_eq
    (LooseBicat.comp₂_def (a := ⟨G.obj (F.obj a.obj)⟩) (b := ⟨G.obj (F.obj c.obj)⟩)
      (G.mapComp (F.mapLoose m) (F.mapLoose n)) (G.mapGlobular (F.mapComp m n))).symm
  exact LaxFunctor.hext
    (PrelaxDoubleFunctor.comp_toPrelaxFunctor F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    hid hcomp

@[simp]
theorem id_comp (F : LaxDoubleFunctor D E) : (id D).comp F = F := by
  refine hext (PrelaxDoubleFunctor.id_comp _) (fun a => heq_of_eq ?_) (fun m n => heq_of_eq ?_)
  · dsimp only [id, PrelaxDoubleFunctor.id, Functor.id]
    dsimp only [comp, PrelaxDoubleFunctor.comp, Functor.comp]
    simp [← Globular.id_def]
  · dsimp only [id, PrelaxDoubleFunctor.id]
    dsimp only [comp, PrelaxDoubleFunctor.comp, Functor.comp]
    simp [← Globular.id_def]

@[simp]
theorem comp_id (F : LaxDoubleFunctor D E) : F.comp (id E) = F := by
  refine hext (PrelaxDoubleFunctor.comp_id _) (fun a => heq_of_eq ?_) (fun m n => heq_of_eq ?_)
  · have h := congrArg (Globular.comp (cellId (looseId (F.obj a))))
      (PrelaxDoubleFunctor.id_mapGlobular (F.mapUnit a))
    have h0 : Globular.comp (cellId (looseId (F.obj a))) (F.mapUnit a) = F.mapUnit a := by
      rw [← Globular.id_def, Globular.id_comp]
    exact h.trans h0
  · have h := congrArg (Globular.comp (cellId (F.mapLoose m ⊙ F.mapLoose n)))
      (PrelaxDoubleFunctor.id_mapGlobular (F.mapComp m n))
    have h0 : Globular.comp (cellId (F.mapLoose m ⊙ F.mapLoose n)) (F.mapComp m n) =
        F.mapComp m n := by
      rw [← Globular.id_def, Globular.id_comp]
    exact h.trans h0

theorem comp_assoc (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    (H : LaxDoubleFunctor K L) : (F.comp G).comp H = F.comp (G.comp H) := by
  refine hext (PrelaxDoubleFunctor.comp_assoc _ _ _)
    (fun a => heq_of_eq ?_) (fun m n => heq_of_eq ?_)
  · have h1 := PrelaxDoubleFunctor.mapGlobular_comp H.toPrelaxDoubleFunctor
      (G.mapUnit (F.obj a)) (G.mapGlobular (F.mapUnit a))
    have h2 := (PrelaxDoubleFunctor.comp_mapGlobular G.toPrelaxDoubleFunctor
      H.toPrelaxDoubleFunctor (F.mapUnit a)).symm
    have h3 := Globular.comp_assoc (H.mapUnit (G.obj (F.obj a)))
      (H.mapGlobular (G.mapUnit (F.obj a))) (H.mapGlobular (G.mapGlobular (F.mapUnit a)))
    dsimp only [comp]
    exact (congrArg _ h1).trans (h3.symm.trans (congrArg _ h2))
  · have h1 := PrelaxDoubleFunctor.mapGlobular_comp H.toPrelaxDoubleFunctor
      (G.mapComp (F.mapLoose m) (F.mapLoose n)) (G.mapGlobular (F.mapComp m n))
    have h2 := (PrelaxDoubleFunctor.comp_mapGlobular G.toPrelaxDoubleFunctor
      H.toPrelaxDoubleFunctor (F.mapComp m n)).symm
    have h3 := Globular.comp_assoc
      (H.mapComp (G.mapLoose (F.mapLoose m)) (G.mapLoose (F.mapLoose n)))
      (H.mapGlobular (G.mapComp (F.mapLoose m) (F.mapLoose n)))
      (H.mapGlobular (G.mapGlobular (F.mapComp m n)))
    dsimp only [comp]
    exact (congrArg _ h1).trans (h3.symm.trans (congrArg _ h2))

/-- A lax double functor is normal when its unit comparison cells `mapUnit a` are invertible. -/
class IsNormal (F : LaxDoubleFunctor D E) : Prop where
  /-- Every unit comparison cell is invertible. -/
  isIsoCell_mapUnit : ∀ a : D, IsIsoCell (F.mapUnit a)

attribute [instance] IsNormal.isIsoCell_mapUnit

instance isNormal_id : (id D).IsNormal where
  isIsoCell_mapUnit a := inferInstanceAs (IsIsoCell (cellId (looseId a)))

instance isNormal_comp (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] : (F.comp G).IsNormal where
  isIsoCell_mapUnit a := by
    have hF : IsIsoCell (F.mapUnit a) := IsNormal.isIsoCell_mapUnit (F := F) a
    have hG : IsIsoCell (G.mapUnit (F.obj a)) := IsNormal.isIsoCell_mapUnit (F := G) (F.obj a)
    have hmap : IsIsoCell (G.mapGlobular (F.mapUnit a)) :=
      G.toPrelaxDoubleFunctor.isIsoCell_mapGlobular (F.mapUnit a)
    simp only [comp_mapUnit]
    exact Globular.isIsoCell_comp (G.mapUnit (F.obj a)) (G.mapGlobular (F.mapUnit a))

/-- The unit comparison cell of a normal lax double functor as a globular isomorphism. -/
noncomputable def mapUnitIso (F : LaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    GlobularIso (looseId (F.obj a)) (F.mapLoose (looseId a)) :=
  IsIsoCell.toGlobularIso (F.mapUnit a)

@[simp]
theorem mapUnitIso_hom (F : LaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    (F.mapUnitIso a).hom = F.mapUnit a :=
  IsIsoCell.toGlobularIso_hom _

@[simp]
theorem mapUnitIso_inv (F : LaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    (F.mapUnitIso a).inv = (invCell (F.mapUnit a)).cast IsIso.inv_id IsIso.inv_id :=
  IsIsoCell.toGlobularIso_inv _

/-- The inverse unit comparison cancels the unit comparison. -/
theorem mapUnitIso_inv_comp_mapUnit (F : LaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    Globular.comp (F.mapUnitIso a).inv (F.mapUnit a) = Globular.id _ := by
  rw [← F.mapUnitIso_hom a, Globular.comp_def, (F.mapUnitIso a).inv_hom_id, Globular.id_def]

/-- The unit comparison cancels its inverse. -/
theorem mapUnit_comp_mapUnitIso_inv (F : LaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    Globular.comp (F.mapUnit a) (F.mapUnitIso a).inv = Globular.id _ := by
  rw [← F.mapUnitIso_hom a, Globular.comp_def, (F.mapUnitIso a).hom_inv_id, Globular.id_def]

theorem mapUnitIso_inv_naturality (F : LaxDoubleFunctor D E) [F.IsNormal] {a c : D} (f : a ⟶ c) :
    vcomp (F.mapCell (unitCell f)) (F.mapUnitIso c).inv
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (F.mapUnitIso a).inv (unitCell (F.map f))
        (Category.id_comp _) (Category.id_comp _) :=
  GlobularIso.inv_naturality (F.mapUnitIso a) (F.mapUnitIso c) _ _ (by simp)

/-- Left-unitor coherence of a normal lax double functor using `(F.mapUnitIso a).inv`. -/
theorem mapUnitIso_inv_left (F : LaxDoubleFunctor D E) [F.IsNormal] {a b : D} (m : Loose a b) :
    Globular.comp (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose m))
        (leftUnitor (F.mapLoose m)) =
      Globular.comp (F.mapComp (looseId a) m) (F.mapGlobular (leftUnitor m)) := by
  have h := congrArg (Globular.comp (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose m)))
    (F.mapUnit_left m)
  rw [← Globular.comp_assoc, ← Globular.comp_assoc, ← Globular.comp_whiskerRight,
    F.mapUnitIso_inv_comp_mapUnit, Globular.id_whiskerRight, Globular.id_comp] at h
  exact h.symm

/-- Right-unitor coherence of a normal lax double functor using `(F.mapUnitIso b).inv`. -/
theorem mapUnitIso_inv_right (F : LaxDoubleFunctor D E) [F.IsNormal] {a b : D} (m : Loose a b) :
    Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnitIso b).inv)
        (rightUnitor (F.mapLoose m)) =
      Globular.comp (F.mapComp m (looseId b)) (F.mapGlobular (rightUnitor m)) := by
  have h := congrArg (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnitIso b).inv))
    (F.mapUnit_right m)
  rw [← Globular.comp_assoc, ← Globular.comp_assoc, ← Globular.whiskerLeft_comp,
    F.mapUnitIso_inv_comp_mapUnit, Globular.whiskerLeft_id, Globular.id_comp] at h
  exact h.symm

/-- Naturality of the compositor after pasting arbitrary cells with globular cells. -/
theorem hcomp_vcomp_mapCell_vcomp_mapComp (F : LaxDoubleFunctor D E)
    {a b c a' b' c' : D} {m₁ : Loose a b} {m₂ : Loose b c}
    {n₁ : Loose a' b'} {n₂ : Loose b' c'}
    {p₁ : Loose (F.obj a) (F.obj b)} {p₂ : Loose (F.obj b) (F.obj c)}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    {f' : F.obj a ⟶ F.obj a'} {g' : F.obj b ⟶ F.obj b'} {h' : F.obj c ⟶ F.obj c'}
    {f'' : F.obj a ⟶ F.obj a'} {h'' : F.obj c ⟶ F.obj c'}
    (γ₁ : Globular p₁ (F.mapLoose m₁)) (γ₂ : Globular p₂ (F.mapLoose m₂))
    (α : Cell m₁ n₁ f g) (β : Cell m₂ n₂ g h)
    (hf : 𝟙 (F.obj a) ≫ F.map f = f') (hg : 𝟙 (F.obj b) ≫ F.map g = g')
    (hh : 𝟙 (F.obj c) ≫ F.map h = h')
    (hf₀ : f' ≫ 𝟙 (F.obj a') = f'') (hh₀ : h' ≫ 𝟙 (F.obj c') = h'') :
    vcomp (hcomp (vcomp γ₁ (F.mapCell α) hf hg) (vcomp γ₂ (F.mapCell β) hg hh))
        (F.mapComp n₁ n₂) hf₀ hh₀ =
      vcomp (hcomp γ₁ γ₂)
        (vcomp (F.mapComp m₁ m₂) (F.mapCell (hcomp α β))
          (hf.trans ((Category.comp_id _).symm.trans hf₀))
          (hh.trans ((Category.comp_id _).symm.trans hh₀)))
        (Category.id_comp _) (Category.id_comp _) := by
  have hf' : F.map f = f' := by simpa only [Category.id_comp] using hf
  have hg' : F.map g = g' := by simpa only [Category.id_comp] using hg
  have hh' : F.map h = h' := by simpa only [Category.id_comp] using hh
  have hf'' : f' = f'' := by simpa only [Category.comp_id] using hf₀
  have hh'' : h' = h'' := by simpa only [Category.comp_id] using hh₀
  subst hf'' hh'' hf' hg' hh'
  rw [PseudoDoubleCategory.interchange γ₁ (F.mapCell α) γ₂ (F.mapCell β)
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _),
    PseudoDoubleCategory.vcomp_assoc (hcomp γ₁ γ₂) (hcomp (F.mapCell α) (F.mapCell β))
      (F.mapComp n₁ n₂) (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _) (Category.comp_id _),
    F.mapComp_naturality α β]

end

end LaxDoubleFunctor

end TauCeti
