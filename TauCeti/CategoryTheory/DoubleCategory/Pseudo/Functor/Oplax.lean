/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Prelax
public import TauCeti.CategoryTheory.Bicategory.Functor.Oplax

/-!
# Oplax double functors

An oplax double functor between pseudo double categories is a prelax double functor equipped with
natural globular comparison cells

```text
mapUnit a : F.mapLoose (looseId a) ⟶ looseId (F.obj a)
mapComp m n : F.mapLoose (m ⊙ n) ⟶ F.mapLoose m ⊙ F.mapLoose n
```

satisfying the associativity and left/right unit coherence axioms. An oplax double functor is
*normal* (`OplaxDoubleFunctor.IsNormal`) when every `mapUnit a` is invertible.

## Main declarations

* `TauCeti.OplaxDoubleFunctor`: oplax double functors, extensionality (`hext`), identity (`id`),
  composition (`comp`), normality (`IsNormal`, `mapUnitIso`), and the induced oplax functor on
  loose bicategories (`toOplaxFunctor : LooseBicat D ⥤ᵒᵖᴸ LooseBicat E`).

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

/-- An oplax double functor between pseudo double categories: a prelax double functor equipped with
natural globular comparison cells `mapUnit : mapLoose (looseId a) ⟶ looseId (obj a)` and
`mapComp : mapLoose (m ⊙ n) ⟶ mapLoose m ⊙ mapLoose n` satisfying the associativity and unit
coherence laws. -/
structure OplaxDoubleFunctor
    (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    (E : Type u₂) [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    extends PrelaxDoubleFunctor D E where
  /-- Comparison cell for loose identities. -/
  mapUnit : ∀ a : D, Globular (mapLoose (looseId a)) (looseId (obj a))
  /-- Comparison cell for loose composition. -/
  mapComp : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
    Globular (mapLoose (m ⊙ n)) (mapLoose m ⊙ mapLoose n)
  /-- Naturality of `mapUnit` against unit cells of tight arrows. -/
  mapUnit_naturality : ∀ {a c : D} (f : a ⟶ c),
    vcomp (mapCell (unitCell f)) (mapUnit c) (Category.comp_id _) (Category.comp_id _) =
      vcomp (mapUnit a) (unitCell (map f)) (Category.id_comp _) (Category.id_comp _)
  /-- Naturality of `mapComp` against arbitrary cells. -/
  mapComp_naturality : ∀ {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h),
    vcomp (mapCell (hcomp α β)) (mapComp n n') (Category.comp_id _) (Category.comp_id _) =
      vcomp (mapComp m m') (hcomp (mapCell α) (mapCell β))
        (Category.id_comp _) (Category.id_comp _)
  /-- Associativity coherence for `mapComp`. -/
  mapComp_assoc : ∀ {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d),
    Globular.comp (toPrelaxDoubleFunctor.mapGlobular (associator m n p))
        (Globular.comp (mapComp m (n ⊙ p)) (Globular.whiskerLeft (mapLoose m) (mapComp n p))) =
      Globular.comp (mapComp (m ⊙ n) p)
        (Globular.comp (Globular.whiskerRight (mapComp m n) (mapLoose p))
          (associator (mapLoose m) (mapLoose n) (mapLoose p)))
  /-- Left unit coherence for `mapUnit` and `mapComp`. -/
  mapUnit_left : ∀ {a b : D} (m : Loose a b),
    Globular.comp (mapComp (looseId a) m)
        (Globular.comp (Globular.whiskerRight (mapUnit a) (mapLoose m))
          (leftUnitor (mapLoose m))) =
      toPrelaxDoubleFunctor.mapGlobular (leftUnitor m)
  /-- Right unit coherence for `mapUnit` and `mapComp`. -/
  mapUnit_right : ∀ {a b : D} (m : Loose a b),
    Globular.comp (mapComp m (looseId b))
        (Globular.comp (Globular.whiskerLeft (mapLoose m) (mapUnit b))
          (rightUnitor (mapLoose m))) =
      toPrelaxDoubleFunctor.mapGlobular (rightUnitor m)

namespace OplaxDoubleFunctor

attribute [simp] mapUnit_naturality mapComp_naturality

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  {L : Type u₄} [Category.{v₄} L] [PseudoDoubleCategory.{u₄, v₄, w₄, x₄} L]

/-- Two oplax double functors are equal when their underlying prelax double functors agree and
their unit and composition comparison cells are heterogeneously equal. -/
theorem hext {F G : OplaxDoubleFunctor D E}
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

/-- Naturality of `mapComp` against two cells whose horizontal composite is globular. -/
theorem mapComp_naturality_hcomp_globular (F : OplaxDoubleFunctor D E) {a b c b' : D}
    {m : Loose a b} {n : Loose b c} {m' : Loose a b'} {n' : Loose b' c} {g : b ⟶ b'}
    (α : Cell m m' (𝟙 a) g) (β : Cell n n' g (𝟙 c)) :
    Globular.comp (F.mapGlobular (hcomp α β)) (F.mapComp m' n') =
      Globular.comp (F.mapComp m n)
        ((hcomp (F.mapCell α) (F.mapCell β)).cast (F.map_id a) (F.map_id c)) := by
  have h := congrArg (Cell.cast · (F.map_id a) (F.map_id c)) (F.mapComp_naturality α β)
  rw [Globular.comp_def, Globular.comp_def]
  simpa only [PseudoDoubleCategory.cast_vcomp, PseudoDoubleCategory.vcomp_cast_right,
    F.mapCell_globular (hcomp α β), PseudoDoubleCategory.vcomp_cast_left] using h

/-- Naturality of the composition comparison against two globular cells. -/
theorem mapComp_naturality_globular (F : OplaxDoubleFunctor D E) {a b c : D}
    {m m' : Loose a b} {n n' : Loose b c} (α : Globular m m') (β : Globular n n') :
    Globular.comp (F.mapGlobular (hcomp α β)) (F.mapComp m' n') =
      Globular.comp (F.mapComp m n) (hcomp (F.mapGlobular α) (F.mapGlobular β)) := by
  simpa only [F.mapCell_globular α, F.mapCell_globular β, PseudoDoubleCategory.hcomp_cast,
    Cell.cast_cast, Cell.cast_rfl] using F.mapComp_naturality_hcomp_globular α β

/-- Naturality of `mapComp` in its left argument, against right whiskering of globular cells. -/
theorem mapComp_naturality_globular_left (F : OplaxDoubleFunctor D E) {a b c : D}
    {m m' : Loose a b} (α : Globular m m') (n : Loose b c) :
    Globular.comp (F.mapGlobular (Globular.whiskerRight α n)) (F.mapComp m' n) =
      Globular.comp (F.mapComp m n) (Globular.whiskerRight (F.mapGlobular α) (F.mapLoose n)) := by
  simpa only [Globular.whiskerRight_def, PrelaxDoubleFunctor.mapGlobular_cellId] using
    F.mapComp_naturality_globular α (cellId n)

/-- Naturality of `mapComp` in its right argument, against left whiskering of globular cells. -/
theorem mapComp_naturality_globular_right (F : OplaxDoubleFunctor D E) {a b c : D}
    (m : Loose a b) {n n' : Loose b c} (β : Globular n n') :
    Globular.comp (F.mapGlobular (Globular.whiskerLeft m β)) (F.mapComp m n') =
      Globular.comp (F.mapComp m n) (Globular.whiskerLeft (F.mapLoose m) (F.mapGlobular β)) := by
  simpa only [Globular.whiskerLeft_def, PrelaxDoubleFunctor.mapGlobular_cellId] using
    F.mapComp_naturality_globular (cellId m) β

/-- The oplax functor between loose bicategories induced by an oplax double functor. -/
-- The body is exposed so `obj`, `map`, `mapId`, and `mapComp` compute definitionally.
@[expose] def toOplaxFunctor (F : OplaxDoubleFunctor D E) : LooseBicat D ⥤ᵒᵖᴸ LooseBicat E where
  toPrelaxFunctor := F.toPrelaxDoubleFunctor.toPrelaxFunctor
  mapId a := F.mapUnit a.obj
  mapComp m n := F.mapComp m n
  mapComp_naturality_left {a b c m m'} α n :=
    F.mapComp_naturality_globular_left α n
  mapComp_naturality_right {a b c} m {n n'} β :=
    F.mapComp_naturality_globular_right m β
  map₂_associator {a b c d} m n p := by
    -- The final rfl computes the designated LooseBicat composition in the dependent
    -- comparison-cell types; rewriting comp_def there has an ill-typed motive.
    convert F.mapComp_assoc m n p using 1 <;>
      (simp [LooseBicat.associator_hom, LooseBicat.comp₂_def,
        -LooseBicat.hom_id_def, -LooseBicat.hom_comp_def]; rfl)
  map₂_leftUnitor {a b} m := by
    -- Compute the designated LooseBicat and PrelaxFunctor operations in the dependent
    -- comparison-cell types; id_def/comp_def cannot rewrite that type with a well-typed motive.
    have h : F.mapGlobular (leftUnitor m) =
        Globular.comp (F.mapComp (𝟙 a) m)
          (Globular.comp (Globular.whiskerRight (F.mapUnit a.obj) (F.mapLoose m))
            (leftUnitor (F.mapLoose m))) := (F.mapUnit_left m).symm
    convert h using 1 <;>
      (simp [LooseBicat.leftUnitor_hom, LooseBicat.comp₂_def,
        -LooseBicat.hom_id_def, -LooseBicat.hom_comp_def]; rfl)
  map₂_rightUnitor {a b} m := by
    -- Compute the designated LooseBicat and PrelaxFunctor operations in the dependent
    -- comparison-cell types; id_def/comp_def cannot rewrite that type with a well-typed motive.
    have h : F.mapGlobular (rightUnitor m) =
        Globular.comp (F.mapComp m (𝟙 b))
          (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b.obj))
            (rightUnitor (F.mapLoose m))) := (F.mapUnit_right m).symm
    convert h using 1 <;>
      (simp [LooseBicat.rightUnitor_hom, LooseBicat.comp₂_def,
        -LooseBicat.hom_id_def, -LooseBicat.hom_comp_def]; rfl)

@[simp]
theorem toOplaxFunctor_obj (F : OplaxDoubleFunctor D E) (a : LooseBicat D) :
    F.toOplaxFunctor.obj a = ⟨F.obj a.obj⟩ := (rfl)

@[simp]
theorem toOplaxFunctor_map (F : OplaxDoubleFunctor D E) {a b : LooseBicat D} (m : a ⟶ b) :
    F.toOplaxFunctor.map m = F.mapLoose m := (rfl)

@[simp]
theorem toOplaxFunctor_map₂ (F : OplaxDoubleFunctor D E) {a b : LooseBicat D} {m n : a ⟶ b}
    (α : m ⟶ n) : F.toOplaxFunctor.map₂ α = F.mapGlobular α := (rfl)

@[simp]
theorem toOplaxFunctor_mapId (F : OplaxDoubleFunctor D E) (a : LooseBicat D) :
    F.toOplaxFunctor.mapId a = F.mapUnit a.obj := (rfl)

@[simp]
theorem toOplaxFunctor_mapComp (F : OplaxDoubleFunctor D E) {a b c : LooseBicat D}
    (m : a ⟶ b) (n : b ⟶ c) : F.toOplaxFunctor.mapComp m n = F.mapComp m n := (rfl)

/-- Left unitor inverse coherence for an oplax double functor. -/
theorem mapGlobular_leftUnitorInv_comp_mapComp (F : OplaxDoubleFunctor D E) {a b : D}
    (m : Loose a b) :
    Globular.comp (F.mapGlobular (leftUnitorInv m))
        (Globular.comp (F.mapComp (looseId a) m)
          (Globular.whiskerRight (F.mapUnit a) (F.mapLoose m))) =
      leftUnitorInv (F.mapLoose m) := by
  have h : Globular.comp (F.mapComp (looseId a) m)
        (Globular.whiskerRight (F.mapUnit a) (F.mapLoose m)) =
      Globular.comp (F.mapGlobular (leftUnitor m)) (leftUnitorInv (F.mapLoose m)) := by
    convert F.toOplaxFunctor.mapComp_id_left (a := ⟨a⟩) (b := ⟨b⟩) m using 1 <;>
      (simp [LooseBicat.leftUnitor_hom, LooseBicat.leftUnitor_inv,
        -LooseBicat.hom_id_def, -LooseBicat.hom_comp_def]; rfl)
  rw [h, ← Globular.comp_assoc, ← F.mapGlobular_comp]
  simp [Globular.comp_def]

/-- Right unitor inverse coherence for an oplax double functor. -/
theorem mapGlobular_rightUnitorInv_comp_mapComp (F : OplaxDoubleFunctor D E) {a b : D}
    (m : Loose a b) :
    Globular.comp (F.mapGlobular (rightUnitorInv m))
        (Globular.comp (F.mapComp m (looseId b))
          (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b))) =
      rightUnitorInv (F.mapLoose m) := by
  have h : Globular.comp (F.mapComp m (looseId b))
        (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b)) =
      Globular.comp (F.mapGlobular (rightUnitor m)) (rightUnitorInv (F.mapLoose m)) := by
    convert F.toOplaxFunctor.mapComp_id_right (a := ⟨a⟩) (b := ⟨b⟩) m using 1 <;>
      (simp [LooseBicat.rightUnitor_hom, LooseBicat.rightUnitor_inv,
        -LooseBicat.hom_id_def, -LooseBicat.hom_comp_def]; rfl)
  rw [h, ← Globular.comp_assoc, ← F.mapGlobular_comp]
  simp [Globular.comp_def]

/-- Left unitor inverse coherence for an oplax double functor with invertible `F.mapUnit a`. -/
theorem leftUnitorInv_comp_whiskerRight_inv (F : OplaxDoubleFunctor D E)
    {a b : D} (m : Loose a b) [IsIsoCell (F.mapUnit a)] :
    Globular.comp (leftUnitorInv (F.mapLoose m))
        (Globular.whiskerRight (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapLoose m)) =
      Globular.comp (F.mapGlobular (leftUnitorInv m)) (F.mapComp (looseId a) m) := by
  have hw :
      Globular.comp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose m))
          (Globular.whiskerRight (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapLoose m)) =
        cellId (F.mapLoose (looseId a) ⊙ F.mapLoose m) := by
    simpa [CellIso.hcomp_hom, CellIso.hcomp_inv, CellIso.refl_hom, CellIso.refl_inv,
      Globular.whiskerRight_def, Globular.comp_def] using
      ((IsIsoCell.toGlobularIso (F.mapUnit a)).hcomp (CellIso.refl (F.mapLoose m))).hom_inv_id
  calc Globular.comp (leftUnitorInv (F.mapLoose m))
        (Globular.whiskerRight (IsIsoCell.toGlobularIso (F.mapUnit a)).inv (F.mapLoose m))
    _ = Globular.comp (Globular.comp (F.mapGlobular (leftUnitorInv m))
          (F.mapComp (looseId a) m))
          (Globular.comp (Globular.whiskerRight (F.mapUnit a) (F.mapLoose m))
            (Globular.whiskerRight (IsIsoCell.toGlobularIso (F.mapUnit a)).inv
              (F.mapLoose m))) := by
        rw [← mapGlobular_leftUnitorInv_comp_mapComp F m]; simp only [Globular.comp_assoc]
    _ = Globular.comp (F.mapGlobular (leftUnitorInv m)) (F.mapComp (looseId a) m) := by
        rw [hw, ← Globular.id_def, Globular.comp_id]

/-- Right unitor inverse coherence for an oplax double functor with invertible `F.mapUnit b`. -/
theorem rightUnitorInv_comp_whiskerLeft_inv (F : OplaxDoubleFunctor D E)
    {a b : D} (m : Loose a b) [IsIsoCell (F.mapUnit b)] :
    Globular.comp (rightUnitorInv (F.mapLoose m))
        (Globular.whiskerLeft (F.mapLoose m) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv) =
      Globular.comp (F.mapGlobular (rightUnitorInv m)) (F.mapComp m (looseId b)) := by
  have hw :
      Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b))
          (Globular.whiskerLeft (F.mapLoose m) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv) =
        cellId (F.mapLoose m ⊙ F.mapLoose (looseId b)) := by
    simpa [CellIso.hcomp_hom, CellIso.hcomp_inv, CellIso.refl_hom, CellIso.refl_inv,
      Globular.whiskerLeft_def, Globular.comp_def] using
      ((CellIso.refl (F.mapLoose m)).hcomp (IsIsoCell.toGlobularIso (F.mapUnit b))).hom_inv_id
  calc Globular.comp (rightUnitorInv (F.mapLoose m))
        (Globular.whiskerLeft (F.mapLoose m) (IsIsoCell.toGlobularIso (F.mapUnit b)).inv)
    _ = Globular.comp (Globular.comp (F.mapGlobular (rightUnitorInv m))
          (F.mapComp m (looseId b)))
          (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b))
            (Globular.whiskerLeft (F.mapLoose m)
              (IsIsoCell.toGlobularIso (F.mapUnit b)).inv)) := by
        rw [← mapGlobular_rightUnitorInv_comp_mapComp F m]; simp only [Globular.comp_assoc]
    _ = Globular.comp (F.mapGlobular (rightUnitorInv m)) (F.mapComp m (looseId b)) := by
        rw [hw, ← Globular.id_def, Globular.comp_id]

/-- Compatibility of `leftUnitor` with `mapComp` and a cell `α` postcomposed with `F.mapUnit b`
on the left factor. -/
theorem mapComp_vcomp_hcomp_mapUnit_cellId_vcomp_leftUnitor (F : OplaxDoubleFunctor D E)
    {a b c : D} {m : Loose a b} {f : a ⟶ b} (α : Cell m (looseId b) f (𝟙 b)) (n : Loose b c) :
    vcomp (F.mapComp m n)
        (vcomp (hcomp (vcomp (F.mapCell α) (F.mapUnit b)
            (Category.comp_id _) (by rw [F.map_id, Category.comp_id])) (cellId (F.mapLoose n)))
          (leftUnitor (F.mapLoose n)) (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (F.mapCell (hcomp α (cellId n))) (F.mapGlobular (leftUnitor n))
        (Category.comp_id _) (by rw [F.map_id, Category.comp_id]) := by
  rw [hcomp_vcomp_globular_right_cellId (F.mapLoose n) (F.mapCell α) (F.mapUnit b)
      (F.map_id b) (F.map_id c),
    ← F.mapCell_id,
    vcomp_assoc_right_globular_right (hcomp (F.mapCell α) (F.mapCell (cellId n)))
      (Globular.whiskerRight (F.mapUnit b) (F.mapLoose n)) (leftUnitor (F.mapLoose n)),
    ← vcomp_assoc (F.mapComp m n) (hcomp (F.mapCell α) (F.mapCell (cellId n))) _
      (f₂₃ := F.map f) (g₂₃ := 𝟙 (F.obj c)) (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _) (by rw [F.map_id, Category.comp_id])
      (Category.comp_id _) (by rw [F.map_id, Category.comp_id])
      (Category.id_comp _) (Category.id_comp _),
    ← F.mapComp_naturality α (cellId n),
    vcomp_assoc_right_globular_right (F.mapCell (hcomp α (cellId n)))
      (F.mapComp (looseId b) n) _,
    ← Globular.comp_def, ← Globular.comp_def, F.mapUnit_left n]

/-- Compatibility of `rightUnitor` with `mapComp` and a cell `α` postcomposed with `F.mapUnit b`
on the right factor. -/
theorem mapComp_vcomp_hcomp_cellId_mapUnit_vcomp_rightUnitor (F : OplaxDoubleFunctor D E)
    {a b c : D} (m : Loose c b) {n : Loose b a} {f : a ⟶ b} (α : Cell n (looseId b) (𝟙 b) f) :
    vcomp (F.mapComp m n)
        (vcomp (hcomp (cellId (F.mapLoose m)) (vcomp (F.mapCell α) (F.mapUnit b)
            (by rw [F.map_id, Category.comp_id]) (Category.comp_id _)))
          (rightUnitor (F.mapLoose m)) (Category.comp_id _) (Category.comp_id _))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (F.mapCell (hcomp (cellId m) α)) (F.mapGlobular (rightUnitor m))
        (by rw [F.map_id, Category.comp_id]) (Category.comp_id _) := by
  rw [hcomp_cellId_vcomp_globular_right (F.mapLoose m) (F.mapCell α) (F.mapUnit b)
      (F.map_id c) (F.map_id b),
    ← F.mapCell_id,
    vcomp_assoc_right_globular_right (hcomp (F.mapCell (cellId m)) (F.mapCell α))
      (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b)) (rightUnitor (F.mapLoose m)),
    ← vcomp_assoc (F.mapComp m n) (hcomp (F.mapCell (cellId m)) (F.mapCell α)) _
      (f₂₃ := 𝟙 (F.obj c)) (g₂₃ := F.map f) (Category.id_comp _) (Category.id_comp _)
      (by rw [F.map_id, Category.comp_id]) (Category.comp_id _)
      (by rw [F.map_id, Category.comp_id]) (Category.comp_id _)
      (Category.id_comp _) (Category.id_comp _),
    ← F.mapComp_naturality (cellId m) α,
    vcomp_assoc_right_globular_right (F.mapCell (hcomp (cellId m) α))
      (F.mapComp m (looseId b)) _,
    ← Globular.comp_def, ← Globular.comp_def, F.mapUnit_right m]

variable (D) in
/-- The identity oplax double functor. -/
-- The body is exposed so `id_comp`, `comp_id`, and `id_toOplaxFunctor` hold cleanly.
@[expose] def id : OplaxDoubleFunctor D D where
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
theorem id_toOplaxFunctor : (id D).toOplaxFunctor = OplaxFunctor.id (LooseBicat D) := by
  have hid : ∀ a : LooseBicat D, HEq ((id D).toOplaxFunctor.mapId a)
      ((OplaxFunctor.id (LooseBicat D)).mapId a) := fun a => heq_of_eq (by
    dsimp only [toOplaxFunctor, id, PrelaxDoubleFunctor.id, Functor.id, OplaxFunctor.id]
    simp [LooseBicat.id₂_def, ← Globular.id_def, -LooseBicat.hom_id_def]
    -- Compute the designated LooseBicat operation in the dependent identity-cell type;
    -- id_def/comp_def cannot rewrite that type with a well-typed motive.
    rfl)
  have hcomp : ∀ {a b c : LooseBicat D} (m : a ⟶ b) (n : b ⟶ c),
      HEq ((id D).toOplaxFunctor.mapComp m n)
        ((OplaxFunctor.id (LooseBicat D)).mapComp m n) := fun m n => heq_of_eq (by
    dsimp only [toOplaxFunctor, id, PrelaxDoubleFunctor.id, OplaxFunctor.id]
    simp [LooseBicat.id₂_def, ← Globular.id_def, -LooseBicat.hom_id_def]
    -- Compute the designated LooseBicat operation in the dependent identity-cell type;
    -- id_def/comp_def cannot rewrite that type with a well-typed motive.
    rfl)
  exact OplaxFunctor.hext PrelaxDoubleFunctor.id_toPrelaxFunctor hid hcomp

private theorem comp_mapUnit_naturality (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    {a c : D} (f : a ⟶ c) :
    vcomp (G.mapCell (F.mapCell (unitCell f)))
        (Globular.comp (G.mapGlobular (F.mapUnit c)) (G.mapUnit (F.obj c)))
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (Globular.comp (G.mapGlobular (F.mapUnit a)) (G.mapUnit (F.obj a)))
        (unitCell (G.map (F.map f))) (Category.id_comp _) (Category.id_comp _) := by
  rw [Globular.vcomp_comp]
  simp only [PrelaxDoubleFunctor.mapGlobular_def,
    PseudoDoubleCategory.vcomp_cast_right,
    ← G.mapCell_vcomp (hf := Category.comp_id _) (hg := Category.comp_id _)]
  rw [F.mapUnit_naturality, ← G.mapGlobular_vcomp]
  rw [Globular.vcomp_assoc, G.mapUnit_naturality]
  simp only [Globular.comp_vcomp, PrelaxDoubleFunctor.mapGlobular_def,
    PseudoDoubleCategory.vcomp_cast_left]

private theorem comp_mapComp_naturality (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h) :
    vcomp (G.mapCell (F.mapCell (hcomp α β)))
        (Globular.comp (G.mapGlobular (F.mapComp n n'))
          (G.mapComp (F.mapLoose n) (F.mapLoose n')))
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (Globular.comp (G.mapGlobular (F.mapComp m m'))
          (G.mapComp (F.mapLoose m) (F.mapLoose m')))
        (hcomp (G.mapCell (F.mapCell α)) (G.mapCell (F.mapCell β)))
        (Category.id_comp _) (Category.id_comp _) := by
  rw [Globular.vcomp_comp]
  simp only [PrelaxDoubleFunctor.mapGlobular_def,
    PseudoDoubleCategory.vcomp_cast_right,
    ← G.mapCell_vcomp (hf := Category.comp_id _) (hg := Category.comp_id _)]
  rw [F.mapComp_naturality, ← G.mapGlobular_vcomp]
  rw [Globular.vcomp_assoc, G.mapComp_naturality]
  simp only [Globular.comp_vcomp, PrelaxDoubleFunctor.mapGlobular_def,
    PseudoDoubleCategory.vcomp_cast_left]

/-- Composition of oplax double functors. -/
-- The body is exposed so `comp_assoc`, `id_comp`, and `comp_id` hold cleanly.
-- For the three coherence fields, unfolding bicategory-functor composition identifies its
-- comparison cells with the globular composites above; the remaining rewrites are the
-- LooseBicat coherence projections.
@[expose] def comp (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K) :
    OplaxDoubleFunctor D K where
  __ := F.toPrelaxDoubleFunctor.comp G.toPrelaxDoubleFunctor
  mapUnit a := Globular.comp (G.mapGlobular (F.mapUnit a)) (G.mapUnit (F.obj a))
  mapComp m n := Globular.comp (G.mapGlobular (F.mapComp m n))
    (G.mapComp (F.mapLoose m) (F.mapLoose n))
  mapUnit_naturality f := by exact F.comp_mapUnit_naturality G f
  mapComp_naturality α β := by exact F.comp_mapComp_naturality G α β
  mapComp_assoc {a b c d} m n p := by
    have h := (F.toOplaxFunctor.comp G.toOplaxFunctor).map₂_associator
      (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩) m n p
    dsimp only [OplaxFunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp,
      toOplaxFunctor] at h
    rw [PrelaxDoubleFunctor.comp_mapGlobular]
    dsimp only [PrelaxDoubleFunctor.comp, Functor.comp]
    simp only [LooseBicat.associator_hom] at h
    exact h
  mapUnit_left {a b} m := by
    have h := ((F.toOplaxFunctor.comp G.toOplaxFunctor).map₂_leftUnitor
      (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) m).symm
    dsimp only [OplaxFunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp,
      toOplaxFunctor] at h
    rw [PrelaxDoubleFunctor.comp_mapGlobular]
    dsimp only [PrelaxDoubleFunctor.comp, Functor.comp]
    simp only [LooseBicat.leftUnitor_hom] at h
    exact h
  mapUnit_right {a b} m := by
    have h := ((F.toOplaxFunctor.comp G.toOplaxFunctor).map₂_rightUnitor
      (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) m).symm
    dsimp only [OplaxFunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp,
      toOplaxFunctor] at h
    rw [PrelaxDoubleFunctor.comp_mapGlobular]
    dsimp only [PrelaxDoubleFunctor.comp, Functor.comp]
    simp only [LooseBicat.rightUnitor_hom] at h
    exact h

@[simp]
theorem comp_toPrelaxDoubleFunctor (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K) :
    (F.comp G).toPrelaxDoubleFunctor = F.toPrelaxDoubleFunctor.comp G.toPrelaxDoubleFunctor :=
  (rfl)

@[simp]
theorem comp_mapUnit (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K) (a : D) :
    (F.comp G).mapUnit a = Globular.comp (G.mapGlobular (F.mapUnit a)) (G.mapUnit (F.obj a)) :=
  (rfl)

@[simp]
theorem comp_mapComp (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    {a b c : D} (m : Loose a b) (n : Loose b c) :
    (F.comp G).mapComp m n =
      Globular.comp (G.mapGlobular (F.mapComp m n)) (G.mapComp (F.mapLoose m) (F.mapLoose n)) :=
  (rfl)

@[simp]
theorem comp_toOplaxFunctor (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K) :
    (F.comp G).toOplaxFunctor = F.toOplaxFunctor.comp G.toOplaxFunctor := by
  have hid : ∀ a : LooseBicat D, HEq ((F.comp G).toOplaxFunctor.mapId a)
      ((F.toOplaxFunctor.comp G.toOplaxFunctor).mapId a) := fun a => heq_of_eq
    (LooseBicat.comp₂_def (a := ⟨G.obj (F.obj a.obj)⟩) (b := ⟨G.obj (F.obj a.obj)⟩)
      (G.mapGlobular (F.mapUnit a.obj)) (G.mapUnit (F.obj a.obj))).symm
  have hcomp : ∀ {a b c : LooseBicat D} (m : a ⟶ b) (n : b ⟶ c),
      HEq ((F.comp G).toOplaxFunctor.mapComp m n)
        ((F.toOplaxFunctor.comp G.toOplaxFunctor).mapComp m n) := fun {a _ c} m n => heq_of_eq
    (LooseBicat.comp₂_def (a := ⟨G.obj (F.obj a.obj)⟩) (b := ⟨G.obj (F.obj c.obj)⟩)
      (G.mapGlobular (F.mapComp m n)) (G.mapComp (F.mapLoose m) (F.mapLoose n))).symm
  exact OplaxFunctor.hext
    (PrelaxDoubleFunctor.comp_toPrelaxFunctor F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    hid hcomp

@[simp]
theorem id_comp (F : OplaxDoubleFunctor D E) : (id D).comp F = F := by
  refine hext (PrelaxDoubleFunctor.id_comp _) (fun a => heq_of_eq ?_) (fun m n => heq_of_eq ?_)
  · dsimp only [id, PrelaxDoubleFunctor.id, Functor.id]
    dsimp only [comp, PrelaxDoubleFunctor.comp, Functor.comp]
    simp [← Globular.id_def]
  · dsimp only [id, PrelaxDoubleFunctor.id]
    dsimp only [comp, PrelaxDoubleFunctor.comp, Functor.comp]
    simp [← Globular.id_def]

@[simp]
theorem comp_id (F : OplaxDoubleFunctor D E) : F.comp (id E) = F := by
  refine hext (PrelaxDoubleFunctor.comp_id _) (fun a => heq_of_eq ?_) (fun m n => heq_of_eq ?_)
  · have h := congrArg (Globular.comp · (cellId (looseId (F.obj a))))
      (PrelaxDoubleFunctor.id_mapGlobular (F.mapUnit a))
    have h0 : Globular.comp (F.mapUnit a) (cellId (looseId (F.obj a))) = F.mapUnit a := by
      rw [← Globular.id_def, Globular.comp_id]
    exact h.trans h0
  · have h := congrArg (Globular.comp · (cellId (F.mapLoose m ⊙ F.mapLoose n)))
      (PrelaxDoubleFunctor.id_mapGlobular (F.mapComp m n))
    have h0 : Globular.comp (F.mapComp m n) (cellId (F.mapLoose m ⊙ F.mapLoose n)) =
        F.mapComp m n := by
      rw [← Globular.id_def, Globular.comp_id]
    exact h.trans h0

theorem comp_assoc (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    (H : OplaxDoubleFunctor K L) : (F.comp G).comp H = F.comp (G.comp H) := by
  refine hext (PrelaxDoubleFunctor.comp_assoc _ _ _)
    (fun a => heq_of_eq ?_) (fun m n => heq_of_eq ?_)
  · have h1 := PrelaxDoubleFunctor.mapGlobular_comp H.toPrelaxDoubleFunctor
      (G.mapGlobular (F.mapUnit a)) (G.mapUnit (F.obj a))
    have h2 := (PrelaxDoubleFunctor.comp_mapGlobular G.toPrelaxDoubleFunctor
      H.toPrelaxDoubleFunctor (F.mapUnit a)).symm
    have h3 := Globular.comp_assoc (H.mapGlobular (G.mapGlobular (F.mapUnit a)))
      (H.mapGlobular (G.mapUnit (F.obj a))) (H.mapUnit (G.obj (F.obj a)))
    dsimp only [comp]
    exact (congrArg (Globular.comp · _) h1).trans (h3.trans (congrArg (Globular.comp · _) h2))
  · have h1 := PrelaxDoubleFunctor.mapGlobular_comp H.toPrelaxDoubleFunctor
      (G.mapGlobular (F.mapComp m n)) (G.mapComp (F.mapLoose m) (F.mapLoose n))
    have h2 := (PrelaxDoubleFunctor.comp_mapGlobular G.toPrelaxDoubleFunctor
      H.toPrelaxDoubleFunctor (F.mapComp m n)).symm
    have h3 := Globular.comp_assoc
      (H.mapGlobular (G.mapGlobular (F.mapComp m n)))
      (H.mapGlobular (G.mapComp (F.mapLoose m) (F.mapLoose n)))
      (H.mapComp (G.mapLoose (F.mapLoose m)) (G.mapLoose (F.mapLoose n)))
    dsimp only [comp]
    exact (congrArg (Globular.comp · _) h1).trans (h3.trans (congrArg (Globular.comp · _) h2))

/-- An oplax double functor is normal when its unit comparison cells `mapUnit a` are invertible. -/
class IsNormal (F : OplaxDoubleFunctor D E) : Prop where
  /-- Every unit comparison cell is invertible. -/
  isIsoCell_mapUnit : ∀ a : D, IsIsoCell (F.mapUnit a)

attribute [instance] IsNormal.isIsoCell_mapUnit

instance isNormal_id : (id D).IsNormal where
  isIsoCell_mapUnit a := inferInstanceAs (IsIsoCell (cellId (looseId a)))

instance isIsoCell_comp_mapUnit (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    (a : D) [IsIsoCell (F.mapUnit a)] [IsIsoCell (G.mapUnit (F.obj a))] :
    IsIsoCell ((F.comp G).mapUnit a) := by
  have hmap : IsIsoCell (G.mapGlobular (F.mapUnit a)) :=
    G.toPrelaxDoubleFunctor.isIsoCell_mapGlobular (F.mapUnit a)
  rw [comp_mapUnit]
  exact Globular.isIsoCell_comp (G.mapGlobular (F.mapUnit a)) (G.mapUnit (F.obj a))

instance isNormal_comp (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] : (F.comp G).IsNormal where
  isIsoCell_mapUnit _ := inferInstance

/-- The unit comparison cell of a normal oplax double functor as a globular isomorphism. -/
noncomputable def mapUnitIso (F : OplaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    GlobularIso (F.mapLoose (looseId a)) (looseId (F.obj a)) :=
  IsIsoCell.toGlobularIso (F.mapUnit a)

@[simp]
theorem mapUnitIso_hom (F : OplaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    (F.mapUnitIso a).hom = F.mapUnit a :=
  IsIsoCell.toGlobularIso_hom _

@[simp]
theorem mapUnitIso_inv (F : OplaxDoubleFunctor D E) [F.IsNormal] (a : D) :
    (F.mapUnitIso a).inv = (invCell (F.mapUnit a)).cast IsIso.inv_id IsIso.inv_id :=
  IsIsoCell.toGlobularIso_inv _

theorem mapUnitIso_inv_naturality (F : OplaxDoubleFunctor D E) [F.IsNormal] {a c : D} (f : a ⟶ c) :
    vcomp (unitCell (F.map f)) (F.mapUnitIso c).inv
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (F.mapUnitIso a).inv (F.mapCell (unitCell f))
        (Category.id_comp _) (Category.id_comp _) :=
  CellIso.inv_naturality (F.mapUnitIso a) (F.mapUnitIso c) _ _ (by simp)

end

end OplaxDoubleFunctor

end TauCeti
