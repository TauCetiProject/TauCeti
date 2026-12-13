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
* `TauCeti.LaxDoubleFunctor.mapUnitNatTrans` and `TauCeti.LaxDoubleFunctor.mapCompNatTrans`:
  comparison cells packaged as natural transformations indexed by the tight category `D` and by
  `ComposablePair D` respectively (both valued in `LooseArrow E`), with invertibility
  characterizations (`isIso_mapUnitNatTrans_iff`, `isIso_mapCompNatTrans_iff`) and `LooseArrow`
  coherence equations (`mapUnit_left_hom`, `mapUnit_right_hom`, `mapComp_assoc_hom`).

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

/-- Preservation of the inverse left unitor, expressed using the lax comparisons. -/
theorem mapUnit_left_inv (F : LaxDoubleFunctor D E) {a b : D}
    (m : Loose a b) :
    Globular.comp (leftUnitorInv (F.mapLoose m))
      (Globular.comp ((F.mapUnit a).whiskerRight (F.mapLoose m))
        (F.mapComp (looseId a) m)) =
      F.mapGlobular (leftUnitorInv m) := by
  rw [Globular.comp_def, ← leftUnitorIso_inv (F.mapLoose m),
    CellIso.inv_vcomp_eq_iff]
  rw [← leftUnitorIso_inv m, ← PrelaxDoubleFunctor.mapGlobularIso_inv]
  rw [CellIso.eq_vcomp_inv_iff]
  simpa only [PrelaxDoubleFunctor.mapGlobularIso_hom, leftUnitorIso_hom,
    ← Globular.comp_def, Globular.comp_assoc] using F.mapUnit_left m

/-- Preservation of the inverse right unitor, expressed using the lax comparisons. -/
theorem mapUnit_right_inv (F : LaxDoubleFunctor D E) {a b : D}
    (m : Loose a b) :
    Globular.comp (rightUnitorInv (F.mapLoose m))
      (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b))
        (F.mapComp m (looseId b))) =
      F.mapGlobular (rightUnitorInv m) := by
  rw [Globular.comp_def, ← rightUnitorIso_inv (F.mapLoose m),
    CellIso.inv_vcomp_eq_iff]
  rw [← rightUnitorIso_inv m, ← PrelaxDoubleFunctor.mapGlobularIso_inv]
  rw [CellIso.eq_vcomp_inv_iff]
  simpa only [PrelaxDoubleFunctor.mapGlobularIso_hom, rightUnitorIso_hom,
    ← Globular.comp_def, Globular.comp_assoc] using F.mapUnit_right m

/-- Left unitor coherence: composing the lax unit and composition comparisons with the mapped
left unitor gives `leftUnitor (F.mapLoose n)`, cast to the frames
`F.map (𝟙 c)` and `F.map (𝟙 d)`. -/
theorem mapUnit_left_cell (F : LaxDoubleFunctor D E) {c d : D} (n : Loose c d) :
    vcomp (Globular.whiskerRight (F.mapUnit c) (F.mapLoose n))
      (vcomp (F.mapComp (looseId c) n) (F.mapCell (leftUnitor n))
        (Category.id_comp (F.map (𝟙 c))) (Category.id_comp (F.map (𝟙 d))))
      (Category.id_comp (F.map (𝟙 c))) (Category.id_comp (F.map (𝟙 d))) =
      Cell.cast (leftUnitor (F.mapLoose n)) (F.map_id c).symm (F.map_id d).symm := by
  rw [F.mapCell_globular, Globular.vcomp_cast_right, Globular.vcomp_cast_right, F.mapUnit_left]

/-- Right unitor coherence: composing the lax unit and composition comparisons with the mapped
right unitor gives `rightUnitor (F.mapLoose m)`, cast to the frames
`F.map (𝟙 a)` and `F.map (𝟙 d)`. -/
theorem mapUnit_right_cell (F : LaxDoubleFunctor D E) {a d : D} (m : Loose a d) :
    vcomp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit d))
      (vcomp (F.mapComp m (looseId d)) (F.mapCell (rightUnitor m))
        (Category.id_comp (F.map (𝟙 a))) (Category.id_comp (F.map (𝟙 d))))
      (Category.id_comp (F.map (𝟙 a))) (Category.id_comp (F.map (𝟙 d))) =
      Cell.cast (rightUnitor (F.mapLoose m)) (F.map_id a).symm (F.map_id d).symm := by
  rw [F.mapCell_globular, Globular.vcomp_cast_right, Globular.vcomp_cast_right, F.mapUnit_right]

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

theorem mapUnitIso_inv_naturality (F : LaxDoubleFunctor D E) [F.IsNormal] {a c : D} (f : a ⟶ c) :
    vcomp (F.mapCell (unitCell f)) (F.mapUnitIso c).inv
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (F.mapUnitIso a).inv (unitCell (F.map f))
        (Category.id_comp _) (Category.id_comp _) :=
  GlobularIso.inv_naturality (F.mapUnitIso a) (F.mapUnitIso c) _ _ (by simp)

/-- Pasting `F.mapCell (unitCell f)` between `F.mapUnit a` and `(F.mapUnitIso b).inv` recovers
`unitCell (F.map f)`. -/
theorem mapUnit_vcomp_mapCell_unitCell_vcomp_mapUnitIso_inv
    (F : LaxDoubleFunctor D E) [F.IsNormal] {a b : D} (f : a ⟶ b)
    {f₁₂ g₁₂ : F.obj a ⟶ F.obj b}
    {hf₁ : F.map f ≫ 𝟙 (F.obj b) = f₁₂} {hg₁ : F.map f ≫ 𝟙 (F.obj b) = g₁₂}
    {hf₂ : 𝟙 (F.obj a) ≫ f₁₂ = F.map f} {hg₂ : 𝟙 (F.obj a) ≫ g₁₂ = F.map f} :
    vcomp (F.mapUnit a)
      (vcomp (F.mapCell (unitCell f)) (F.mapUnitIso b).inv hf₁ hg₁) hf₂ hg₂ =
      unitCell (F.map f) := by
  obtain rfl : f₁₂ = F.map f := hf₁.symm.trans (Category.comp_id _)
  obtain rfl : g₁₂ = F.map f := hg₁.symm.trans (Category.comp_id _)
  rw [← vcomp_assoc (F.mapUnit a) (F.mapCell (unitCell f)) (F.mapUnitIso b).inv
      (f₁₂ := F.map f) (g₁₂ := F.map f),
    ← F.mapUnit_naturality f, vcomp_vcomp_globular,
    ← F.mapUnitIso_hom b, (F.mapUnitIso b).hom_inv_id, vcomp_id]

/-- If a normal lax double functor `F` has faithful `F.mapLooseArrow`, then its tight functor
`F.toFunctor` is faithful. -/
theorem faithful_toFunctor_of_faithful_mapLooseArrow
    (F : LaxDoubleFunctor D E) [F.IsNormal] [F.mapLooseArrow.Faithful] :
    F.toFunctor.Faithful := by
  refine ⟨fun {a b f g} h => ?_⟩
  have hc : (F.mapCell (unitCell f)).cast h h = F.mapCell (unitCell g) := by
    apply (F.mapUnitIso a).vcomp_cancel_left (hf := Category.id_comp _) (hg := Category.id_comp _)
    rw [PseudoDoubleCategory.vcomp_cast_right,
      ← PseudoDoubleCategory.cast_vcomp _ _ (Category.id_comp _) (Category.id_comp _) h h,
      mapUnitIso_hom, ← F.mapUnit_naturality f]
    generalize F.map f = u at h ⊢
    subst h
    simp [F.mapUnit_naturality g]
  have hmap : F.toPrelaxDoubleFunctor.mapLooseArrow.map ((PseudoDoubleCategory.unit D).map f) =
      F.toPrelaxDoubleFunctor.mapLooseArrow.map ((PseudoDoubleCategory.unit D).map g) :=
    LooseArrow.Hom.ext h h hc
  exact congrArg LooseArrow.Hom.left (F.toPrelaxDoubleFunctor.mapLooseArrow.map_injective hmap)

/-- If a normal lax double functor `F` has full `F.mapLooseArrow`, then its tight functor
`F.toFunctor` is full. -/
theorem full_toFunctor_of_full_mapLooseArrow
    (F : LaxDoubleFunctor D E) [F.IsNormal] [F.mapLooseArrow.Full] :
    F.toFunctor.Full := by
  refine ⟨fun {a b} u => ?_⟩
  let θ : Cell (F.mapLoose (looseId a)) (F.mapLoose (looseId b)) u u :=
    vcomp (F.mapUnitIso a).inv
      (vcomp (unitCell u) (F.mapUnit b) (Category.comp_id u) (Category.comp_id u))
      (Category.id_comp u) (Category.id_comp u)
  let ψ : F.toPrelaxDoubleFunctor.mapLooseArrow.obj ⟨a, a, looseId a⟩ ⟶
      F.toPrelaxDoubleFunctor.mapLooseArrow.obj ⟨b, b, looseId b⟩ := ⟨u, u, θ⟩
  obtain ⟨φ, hφ⟩ := F.toPrelaxDoubleFunctor.mapLooseArrow.map_surjective ψ
  exact ⟨φ.left, congrArg LooseArrow.Hom.left hφ⟩

/-- Right-unit coherence for a normal lax double functor, canceling the unit comparison on the
right via `(F.mapUnitIso b).inv`. -/
theorem whiskerLeft_mapUnitIso_inv_comp_rightUnitor
    (F : LaxDoubleFunctor D E) [F.IsNormal] {a b : D} (m : Loose a b) :
    Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnitIso b).inv)
        (rightUnitor (F.mapLoose m)) =
      Globular.comp (F.mapComp m (looseId b)) (F.mapGlobular (rightUnitor m)) := by
  rw [Globular.comp_def (Globular.whiskerLeft _ _), Globular.whiskerLeft_def,
    ← CellIso.refl_inv (F.mapLoose m), ← CellIso.hcomp_inv, CellIso.inv_vcomp_eq_iff]
  simpa only [CellIso.hcomp_hom, mapUnitIso_hom, CellIso.refl_hom, ← Globular.whiskerLeft_def,
    ← Globular.comp_def] using (F.mapUnit_right m).symm

/-- Left-unit coherence for a normal lax double functor, canceling the unit comparison on the
left via `(F.mapUnitIso a).inv`. -/
theorem whiskerRight_mapUnitIso_inv_comp_leftUnitor
    (F : LaxDoubleFunctor D E) [F.IsNormal] {a b : D} (m : Loose a b) :
    Globular.comp (Globular.whiskerRight (F.mapUnitIso a).inv (F.mapLoose m))
        (leftUnitor (F.mapLoose m)) =
      Globular.comp (F.mapComp (looseId a) m) (F.mapGlobular (leftUnitor m)) := by
  rw [Globular.comp_def (Globular.whiskerRight _ _), Globular.whiskerRight_def,
    ← CellIso.refl_inv (F.mapLoose m), ← CellIso.hcomp_inv, CellIso.inv_vcomp_eq_iff]
  simpa only [CellIso.hcomp_hom, mapUnitIso_hom, CellIso.refl_hom, ← Globular.whiskerRight_def,
    ← Globular.comp_def] using (F.mapUnit_left m).symm

/-- Pull `F.mapComp m n` past `hcomp α (cellId n)` and `leftUnitor n`, absorbing
`(F.mapUnitIso b).inv` into `F.mapCell α`. -/
theorem mapComp_vcomp_mapCell_hcomp_cellId_vcomp_leftUnitor
    (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {m : Loose a b} {n : Loose b c} {f : a ⟶ b}
    (α : Cell m (looseId b) f (𝟙 b)) :
    vcomp (F.mapComp m n)
        (F.mapCell (vcomp (hcomp α (cellId n)) (leftUnitor n)
          (Category.comp_id _) (Category.comp_id _)))
        (Category.id_comp _) (Category.id_comp _) =
      (vcomp
        (hcomp
          (vcomp (F.mapCell α) (F.mapUnitIso b).inv
            (Category.comp_id _) ((Category.comp_id _).trans (F.map_id b)))
          (cellId (F.mapLoose n)))
        (leftUnitor (F.mapLoose n))
        (Category.comp_id _) (Category.comp_id _)).cast rfl (F.map_id c).symm := by
  rw [F.mapCell_vcomp, F.mapCell_globular (leftUnitor n), PseudoDoubleCategory.vcomp_cast_right,
    ← PseudoDoubleCategory.vcomp_vcomp_globular, ← F.mapComp_naturality α (cellId n),
    PseudoDoubleCategory.vcomp_vcomp_globular,
    PseudoDoubleCategory.vcomp_eq_of_globular _ _ _ _
      (F.whiskerRight_mapUnitIso_inv_comp_leftUnitor n).symm,
    ← PseudoDoubleCategory.vcomp_vcomp_globular, F.mapCell_id, Globular.whiskerRight_def]
  have hi := PseudoDoubleCategory.vcomp_hcomp_cellId_cast_right (q := F.mapLoose n)
    (F.mapCell α) (F.mapUnitIso b).inv (F.map_id b).symm (F.map_id c).symm rfl rfl
    (Category.comp_id _) (Category.comp_id _)
  simp only [Cell.cast_rfl] at hi
  rw [hi, PseudoDoubleCategory.vcomp_cast_left, Cell.eq_cast_iff_heq]
  exact PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _ _ _

/-- Pull `F.mapComp n m` past `hcomp (cellId n) α` and `rightUnitor n`, absorbing
`(F.mapUnitIso b).inv` into `F.mapCell α`. -/
theorem mapComp_vcomp_mapCell_hcomp_cellId_vcomp_rightUnitor
    (F : LaxDoubleFunctor D E) [F.IsNormal]
    {a b c : D} {n : Loose c b} {m : Loose b a} {f : a ⟶ b}
    (α : Cell m (looseId b) (𝟙 b) f) :
    vcomp (F.mapComp n m)
        (F.mapCell (vcomp (hcomp (cellId n) α) (rightUnitor n)
          (Category.comp_id _) (Category.comp_id _)))
        (Category.id_comp _) (Category.id_comp _) =
      (vcomp
        (hcomp (cellId (F.mapLoose n))
          (vcomp (F.mapCell α) (F.mapUnitIso b).inv
            ((Category.comp_id _).trans (F.map_id b)) (Category.comp_id _)))
        (rightUnitor (F.mapLoose n))
        (Category.comp_id _) (Category.comp_id _)).cast (F.map_id c).symm rfl := by
  rw [F.mapCell_vcomp, F.mapCell_globular (rightUnitor n), PseudoDoubleCategory.vcomp_cast_right,
    ← PseudoDoubleCategory.vcomp_vcomp_globular, ← F.mapComp_naturality (cellId n) α,
    PseudoDoubleCategory.vcomp_vcomp_globular,
    PseudoDoubleCategory.vcomp_eq_of_globular _ _ _ _
      (F.whiskerLeft_mapUnitIso_inv_comp_rightUnitor n).symm,
    ← PseudoDoubleCategory.vcomp_vcomp_globular, F.mapCell_id, Globular.whiskerLeft_def]
  have hi := PseudoDoubleCategory.vcomp_hcomp_cellId_cast_left (q := F.mapLoose n)
    (F.mapCell α) (F.mapUnitIso b).inv (F.map_id c).symm (F.map_id b).symm rfl rfl
    (Category.comp_id _) (Category.comp_id _)
  simp only [Cell.cast_rfl] at hi
  rw [hi, PseudoDoubleCategory.vcomp_cast_left, Cell.eq_cast_iff_heq]
  exact PseudoDoubleCategory.vcomp_heq_vcomp _ _ _ _ _ _

/-! ### Comparison natural transformations on loose-arrow categories -/

/- In the comparison and coherence proofs below, the tight-frame goals from LooseArrow.Hom.ext'
need dsimp only to put dependent endpoint types into a common form before identity simp lemmas
can fire. For example, ((hcompFunctor K).obj ((F.comp G).mapComposablePair.obj X)).src reduces
to (F.comp G).obj X.left; simplifying only the displayed morphisms does not align these types. -/

/-- The unit comparison `F.mapUnit` packaged as a natural transformation
`F.toFunctor ⋙ unit E ⟶ unit D ⋙ F.mapLooseArrow`. -/
def mapUnitNatTrans (F : LaxDoubleFunctor D E) :
    F.toFunctor ⋙ PseudoDoubleCategory.unit E ⟶
      PseudoDoubleCategory.unit D ⋙ F.mapLooseArrow where
  app a := ⟨𝟙 (F.obj a), 𝟙 (F.obj a), F.mapUnit a⟩
  naturality {_ _} f := LooseArrow.Hom.ext' ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    (PseudoDoubleCategory.vcomp_naturality_heq _ _ _ _ (F.mapUnit_naturality f))

@[simp]
theorem mapUnitNatTrans_app (F : LaxDoubleFunctor D E) (a : D) :
    F.mapUnitNatTrans.app a = ⟨𝟙 (F.obj a), 𝟙 (F.obj a), F.mapUnit a⟩ :=
  (rfl)

/-- The unit comparison natural transformation of the identity lax double functor is the
identity. -/
@[simp]
theorem id_mapUnitNatTrans :
    (id D).mapUnitNatTrans = 𝟙 (PseudoDoubleCategory.unit D) := by
  apply NatTrans.ext
  funext a
  rw [mapUnitNatTrans_app]
  rfl

/-- The unit comparison natural transformation of a composite of lax double functors factors via
whiskering of the constituent unit comparison natural transformations. -/
@[simp]
theorem comp_mapUnitNatTrans (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K) :
    (F.comp G).mapUnitNatTrans =
      Functor.whiskerLeft F.toFunctor G.mapUnitNatTrans ≫
        Functor.whiskerRight F.mapUnitNatTrans G.mapLooseArrow := by
  apply NatTrans.ext
  funext a
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  refine LooseArrow.Hom.ext'
    (by simp; dsimp only [comp, PrelaxDoubleFunctor.comp, Functor.comp,
          unit, PrelaxDoubleFunctor.mapLooseArrow]; simp)
    (by simp; dsimp only [comp, PrelaxDoubleFunctor.comp, Functor.comp,
          unit, PrelaxDoubleFunctor.mapLooseArrow]; simp) ?_
  rw [mapUnitNatTrans_app, comp_mapUnit, Globular.comp_def]
  exact (LooseArrow.Hom.comp_cell_heq
    (G.mapUnitNatTrans.app (F.obj a)) (G.mapLooseArrow.map (F.mapUnitNatTrans.app a))
    rfl rfl HEq.rfl
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, mapUnitNatTrans_app]; exact G.map_id _)
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, mapUnitNatTrans_app]; exact G.map_id _)
    (by
      rw [PrelaxDoubleFunctor.mapLooseArrow_map, mapUnitNatTrans_app]
      exact (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_globular _)).trans (Cell.cast_heq _ _ _))
    (Category.id_comp _) (Category.id_comp _)).symm

/-- The composition comparison `F.mapComp` packaged as a natural transformation
`F.mapComposablePair ⋙ hcompFunctor E ⟶ hcompFunctor D ⋙ F.mapLooseArrow`. -/
def mapCompNatTrans (F : LaxDoubleFunctor D E) :
    F.mapComposablePair ⋙ PseudoDoubleCategory.hcompFunctor E ⟶
      PseudoDoubleCategory.hcompFunctor D ⋙ F.mapLooseArrow where
  app X := ⟨𝟙 (F.obj X.left), 𝟙 (F.obj X.right), F.mapComp X.fstLoose X.sndLoose⟩
  naturality {_ _} φ := LooseArrow.Hom.ext' ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    (PseudoDoubleCategory.vcomp_naturality_heq _ _ _ _ (F.mapComp_naturality φ.fstCell φ.sndCell))

@[simp]
theorem mapCompNatTrans_app (F : LaxDoubleFunctor D E)
    (X : LooseArrow.ComposablePair.{u₁, v₁, w₁, x₁} D) :
    F.mapCompNatTrans.app X =
      ⟨𝟙 (F.obj X.left), 𝟙 (F.obj X.right), F.mapComp X.fstLoose X.sndLoose⟩ :=
  (rfl)

/-- The composition comparison natural transformation of the identity lax double functor is the
identity. -/
@[simp]
theorem id_mapCompNatTrans :
    (id D).mapCompNatTrans = 𝟙 (PseudoDoubleCategory.hcompFunctor D) := by
  apply NatTrans.ext
  funext X
  rw [mapCompNatTrans_app]
  rfl

/-- The composition comparison natural transformation of a composite of lax double functors factors
via whiskering of the constituent composition comparison natural transformations. -/
@[simp]
theorem comp_mapCompNatTrans (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K) :
    (F.comp G).mapCompNatTrans =
      Functor.whiskerLeft F.mapComposablePair G.mapCompNatTrans ≫
        Functor.whiskerRight F.mapCompNatTrans G.mapLooseArrow := by
  apply NatTrans.ext
  funext X
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  refine LooseArrow.Hom.ext'
    (by simp; dsimp only [comp, PrelaxDoubleFunctor.comp, Functor.comp,
          hcompFunctor, PrelaxDoubleFunctor.mapComposablePair,
          PrelaxDoubleFunctor.mapLooseArrow]; simp)
    (by simp; dsimp only [comp, PrelaxDoubleFunctor.comp, Functor.comp,
          hcompFunctor, PrelaxDoubleFunctor.mapComposablePair,
          PrelaxDoubleFunctor.mapLooseArrow]; simp) ?_
  rw [mapCompNatTrans_app, comp_mapComp, Globular.comp_def]
  exact (LooseArrow.Hom.comp_cell_heq
    (G.mapCompNatTrans.app (F.mapComposablePair.obj X))
    (G.mapLooseArrow.map (F.mapCompNatTrans.app X))
    rfl rfl HEq.rfl
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, mapCompNatTrans_app]; exact G.map_id _)
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, mapCompNatTrans_app]; exact G.map_id _)
    (by
      rw [PrelaxDoubleFunctor.mapLooseArrow_map, mapCompNatTrans_app]
      exact (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_globular _)).trans (Cell.cast_heq _ _ _))
    (Category.id_comp _) (Category.id_comp _)).symm

theorem isIso_mapUnitNatTrans_app_iff (F : LaxDoubleFunctor D E) (a : D) :
    IsIso (F.mapUnitNatTrans.app a) ↔ IsIsoCell (F.mapUnit a) := by
  rw [mapUnitNatTrans_app]
  exact LooseArrow.isIso_mk_id_id_iff _

theorem isIso_mapCompNatTrans_app_iff (F : LaxDoubleFunctor D E)
    (X : LooseArrow.ComposablePair.{u₁, v₁, w₁, x₁} D) :
    IsIso (F.mapCompNatTrans.app X) ↔ IsIsoCell (F.mapComp X.fstLoose X.sndLoose) := by
  rw [mapCompNatTrans_app]
  exact LooseArrow.isIso_mk_id_id_iff _

/-- The unit comparison natural transformation `F.mapUnitNatTrans` is an isomorphism iff `F` is
normal (`F.IsNormal`). -/
theorem isIso_mapUnitNatTrans_iff (F : LaxDoubleFunctor D E) :
    IsIso F.mapUnitNatTrans ↔ F.IsNormal := by
  rw [NatTrans.isIso_iff_isIso_app]
  simp only [isIso_mapUnitNatTrans_app_iff]
  exact ⟨fun h => ⟨h⟩, fun h => h.isIsoCell_mapUnit⟩

/-- The composition comparison natural transformation `F.mapCompNatTrans` is an isomorphism iff
every composition comparison cell `F.mapComp m n` is invertible. -/
theorem isIso_mapCompNatTrans_iff (F : LaxDoubleFunctor D E) :
    IsIso F.mapCompNatTrans ↔
      ∀ {a b c : D} (m : Loose a b) (n : Loose b c), IsIsoCell (F.mapComp m n) := by
  rw [NatTrans.isIso_iff_isIso_app]
  simp only [isIso_mapCompNatTrans_app_iff]
  exact ⟨fun h {a b c} m n => h ⟨a, b, c, m, n⟩, fun h X => h X.fstLoose X.sndLoose⟩

/-- The left unit coherence law of a lax double functor `F` expressed in `LooseArrow E` via
`F.mapCompNatTrans` and `F.mapUnit`. -/
theorem mapUnit_left_hom (F : LaxDoubleFunctor D E) (X : LooseArrow.{u₁, v₁, w₁, x₁} D) :
    (hcompFunctor E).map (⟨𝟙 _, 𝟙 _, 𝟙 _, F.mapUnit X.src, cellId (F.mapLoose X.loose)⟩ :
        (leftUnitorPair E).obj (F.mapLooseArrow.obj X) ⟶
          F.mapComposablePair.obj ((leftUnitorPair D).obj X)) ≫
      F.mapCompNatTrans.app ((leftUnitorPair D).obj X) ≫
      F.mapLooseArrow.map ((leftUnitorNatIso D).hom.app X) =
    (leftUnitorNatIso E).hom.app (F.mapLooseArrow.obj X) := by
  refine LooseArrow.Hom.ext'
    (by simp; dsimp only [leftUnitorPair, hcompFunctor, PrelaxDoubleFunctor.mapComposablePair,
          PrelaxDoubleFunctor.mapLooseArrow, Functor.comp]; simp)
    (by simp; dsimp only [leftUnitorPair, hcompFunctor, PrelaxDoubleFunctor.mapComposablePair,
          PrelaxDoubleFunctor.mapLooseArrow, Functor.comp]; simp) ?_
  have hL := LooseArrow.Hom.comp_comp_cell_heq
    (Globular.whiskerRight (F.mapUnit X.src) (F.mapLoose X.loose))
    (F.mapComp (looseId X.src) X.loose) (F.mapGlobular (leftUnitor X.loose))
    ((hcompFunctor E).map (⟨𝟙 _, 𝟙 _, 𝟙 _, F.mapUnit X.src, cellId (F.mapLoose X.loose)⟩ :
        (leftUnitorPair E).obj (F.mapLooseArrow.obj X) ⟶
          F.mapComposablePair.obj ((leftUnitorPair D).obj X)))
    (F.mapCompNatTrans.app ((leftUnitorPair D).obj X))
    (F.mapLooseArrow.map ((leftUnitorNatIso D).hom.app X))
    (by rw [hcompFunctor_map, Globular.whiskerRight_def]; rfl) HEq.rfl
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, leftUnitorNatIso_hom_app]
        exact (heq_of_eq (F.toPrelaxDoubleFunctor.mapCell_globular _)).trans
          (Cell.cast_heq _ _ _))
    rfl rfl rfl rfl
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, leftUnitorNatIso_hom_app]; exact F.map_id X.src)
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, leftUnitorNatIso_hom_app]; exact F.map_id X.tgt)
  refine hL.trans ((heq_of_eq (F.mapUnit_left X.loose)).trans ?_)
  rw [leftUnitorNatIso_hom_app]
  rfl

/-- The right unit coherence law of a lax double functor `F` expressed in `LooseArrow E` via
`F.mapCompNatTrans` and `F.mapUnit`. -/
theorem mapUnit_right_hom (F : LaxDoubleFunctor D E) (X : LooseArrow.{u₁, v₁, w₁, x₁} D) :
    (hcompFunctor E).map (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose X.loose), F.mapUnit X.tgt⟩ :
        (rightUnitorPair E).obj (F.mapLooseArrow.obj X) ⟶
          F.mapComposablePair.obj ((rightUnitorPair D).obj X)) ≫
      F.mapCompNatTrans.app ((rightUnitorPair D).obj X) ≫
      F.mapLooseArrow.map ((rightUnitorNatIso D).hom.app X) =
    (rightUnitorNatIso E).hom.app (F.mapLooseArrow.obj X) := by
  refine LooseArrow.Hom.ext'
    (by simp; dsimp only [rightUnitorPair, hcompFunctor, PrelaxDoubleFunctor.mapComposablePair,
          PrelaxDoubleFunctor.mapLooseArrow, Functor.comp]; simp)
    (by simp; dsimp only [rightUnitorPair, hcompFunctor, PrelaxDoubleFunctor.mapComposablePair,
          PrelaxDoubleFunctor.mapLooseArrow, Functor.comp]; simp) ?_
  have hL := LooseArrow.Hom.comp_comp_cell_heq
    (Globular.whiskerLeft (F.mapLoose X.loose) (F.mapUnit X.tgt))
    (F.mapComp X.loose (looseId X.tgt)) (F.mapGlobular (rightUnitor X.loose))
    ((hcompFunctor E).map (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose X.loose), F.mapUnit X.tgt⟩ :
        (rightUnitorPair E).obj (F.mapLooseArrow.obj X) ⟶
          F.mapComposablePair.obj ((rightUnitorPair D).obj X)))
    (F.mapCompNatTrans.app ((rightUnitorPair D).obj X))
    (F.mapLooseArrow.map ((rightUnitorNatIso D).hom.app X))
    (by rw [hcompFunctor_map, Globular.whiskerLeft_def]; rfl) HEq.rfl
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, rightUnitorNatIso_hom_app]
        exact (heq_of_eq (F.toPrelaxDoubleFunctor.mapCell_globular _)).trans
          (Cell.cast_heq _ _ _))
    rfl rfl rfl rfl
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, rightUnitorNatIso_hom_app]; exact F.map_id X.src)
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, rightUnitorNatIso_hom_app]; exact F.map_id X.tgt)
  refine hL.trans ((heq_of_eq (F.mapUnit_right X.loose)).trans ?_)
  rw [rightUnitorNatIso_hom_app]
  rfl

private theorem mapComp_assoc_hom_left (F : LaxDoubleFunctor D E)
    (T : LooseArrow.ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((associatorNatIso E).hom.app (F.mapComposableTriple.obj T) ≫
        (hcompFunctor E).map (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose T.fstLoose),
            F.mapComp T.sndLoose T.thdLoose⟩ :
            (pairRight E).obj (F.mapComposableTriple.obj T) ⟶
              F.mapComposablePair.obj ((pairRight D).obj T)) ≫
        F.mapCompNatTrans.app ((pairRight D).obj T)).cell ≍
      Globular.comp
        (associator (F.mapLoose T.fstLoose) (F.mapLoose T.sndLoose) (F.mapLoose T.thdLoose))
        (Globular.comp
          (Globular.whiskerLeft (F.mapLoose T.fstLoose) (F.mapComp T.sndLoose T.thdLoose))
          (F.mapComp T.fstLoose (T.sndLoose ⊙ T.thdLoose))) :=
  LooseArrow.Hom.comp_comp_cell_heq _ _ _ _ _ _
    (by rw [associatorNatIso_hom_app]; rfl)
    (by rw [hcompFunctor_map, Globular.whiskerLeft_def]; rfl) HEq.rfl
    (by rw [associatorNatIso_hom_app]; rfl) (by rw [associatorNatIso_hom_app]; rfl)
    rfl rfl rfl rfl

private theorem mapComp_assoc_hom_right (F : LaxDoubleFunctor D E)
    (T : LooseArrow.ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    ((hcompFunctor E).map (⟨𝟙 _, 𝟙 _, 𝟙 _, F.mapComp T.fstLoose T.sndLoose,
            cellId (F.mapLoose T.thdLoose)⟩ :
            (pairLeft E).obj (F.mapComposableTriple.obj T) ⟶
              F.mapComposablePair.obj ((pairLeft D).obj T)) ≫
        F.mapCompNatTrans.app ((pairLeft D).obj T) ≫
        F.mapLooseArrow.map ((associatorNatIso D).hom.app T)).cell ≍
      Globular.comp
        (Globular.whiskerRight (F.mapComp T.fstLoose T.sndLoose) (F.mapLoose T.thdLoose))
        (Globular.comp (F.mapComp (T.fstLoose ⊙ T.sndLoose) T.thdLoose)
          (F.mapGlobular (associator T.fstLoose T.sndLoose T.thdLoose))) :=
  LooseArrow.Hom.comp_comp_cell_heq _ _ _ _ _ _
    (by rw [hcompFunctor_map, Globular.whiskerRight_def]; rfl) HEq.rfl
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, associatorNatIso_hom_app]
        exact (heq_of_eq (F.toPrelaxDoubleFunctor.mapCell_globular _)).trans
          (Cell.cast_heq _ _ _))
    rfl rfl rfl rfl
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, associatorNatIso_hom_app]; exact F.map_id T.obj₀)
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, associatorNatIso_hom_app]; exact F.map_id T.obj₃)

/-- The associativity coherence law of a lax double functor `F` expressed in `LooseArrow E` via
`F.mapCompNatTrans`. -/
theorem mapComp_assoc_hom (F : LaxDoubleFunctor D E)
    (T : LooseArrow.ComposableTriple.{u₁, v₁, w₁, x₁} D) :
    (associatorNatIso E).hom.app (F.mapComposableTriple.obj T) ≫
      (hcompFunctor E).map (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose T.fstLoose),
          F.mapComp T.sndLoose T.thdLoose⟩ :
          (pairRight E).obj (F.mapComposableTriple.obj T) ⟶
            F.mapComposablePair.obj ((pairRight D).obj T)) ≫
      F.mapCompNatTrans.app ((pairRight D).obj T) =
    (hcompFunctor E).map (⟨𝟙 _, 𝟙 _, 𝟙 _, F.mapComp T.fstLoose T.sndLoose,
          cellId (F.mapLoose T.thdLoose)⟩ :
          (pairLeft E).obj (F.mapComposableTriple.obj T) ⟶
            F.mapComposablePair.obj ((pairLeft D).obj T)) ≫
      F.mapCompNatTrans.app ((pairLeft D).obj T) ≫
      F.mapLooseArrow.map ((associatorNatIso D).hom.app T) := by
  refine LooseArrow.Hom.ext'
    (by simp; dsimp only [pairLeft, pairRight, hcompFunctor,
          PrelaxDoubleFunctor.mapComposablePair, PrelaxDoubleFunctor.mapComposableTriple,
          PrelaxDoubleFunctor.mapLooseArrow, Functor.comp]; simp)
    (by simp; dsimp only [pairLeft, pairRight, hcompFunctor,
          PrelaxDoubleFunctor.mapComposablePair, PrelaxDoubleFunctor.mapComposableTriple,
          PrelaxDoubleFunctor.mapLooseArrow, Functor.comp]; simp)
    ((mapComp_assoc_hom_left F T).trans
      ((heq_of_eq (F.mapComp_assoc T.fstLoose T.sndLoose T.thdLoose).symm).trans
        (mapComp_assoc_hom_right F T).symm))

end

end LaxDoubleFunctor

end TauCeti
