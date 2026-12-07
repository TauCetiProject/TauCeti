/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Prelax
public import Mathlib.CategoryTheory.Bicategory.Functor.Lax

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

/-- Left-whiskering naturality of `mapComp` for globular cells. -/
theorem mapComp_naturality_globular_left (F : LaxDoubleFunctor D E) {a b c : D}
    {m m' : Loose a b} (α : Globular m m') (n : Loose b c) :
    Globular.comp (Globular.whiskerRight (F.mapGlobular α) (F.mapLoose n)) (F.mapComp m' n) =
      Globular.comp (F.mapComp m n) (F.mapGlobular (Globular.whiskerRight α n)) := by
  have h := congrArg (Cell.cast · (F.map_id a) (F.map_id c)) (F.mapComp_naturality α (cellId n))
  simp only [PseudoDoubleCategory.cast_vcomp] at h
  rw [F.mapCell_globular α, F.mapCell_id n, PseudoDoubleCategory.hcomp_cast,
    PseudoDoubleCategory.vcomp_cast_left, ← Globular.whiskerRight_def α n,
    F.mapCell_globular (Globular.whiskerRight α n), PseudoDoubleCategory.vcomp_cast_right] at h
  simpa [Globular.comp_def, Globular.whiskerRight_def] using h

/-- Right-whiskering naturality of `mapComp` for globular cells. -/
theorem mapComp_naturality_globular_right (F : LaxDoubleFunctor D E) {a b c : D}
    (m : Loose a b) {n n' : Loose b c} (β : Globular n n') :
    Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapGlobular β)) (F.mapComp m n') =
      Globular.comp (F.mapComp m n) (F.mapGlobular (Globular.whiskerLeft m β)) := by
  have h := congrArg (Cell.cast · (F.map_id a) (F.map_id c)) (F.mapComp_naturality (cellId m) β)
  simp only [PseudoDoubleCategory.cast_vcomp] at h
  rw [F.mapCell_id m, F.mapCell_globular β, PseudoDoubleCategory.hcomp_cast,
    PseudoDoubleCategory.vcomp_cast_left, ← Globular.whiskerLeft_def m β,
    F.mapCell_globular (Globular.whiskerLeft m β), PseudoDoubleCategory.vcomp_cast_right] at h
  simpa [Globular.comp_def, Globular.whiskerLeft_def] using h

private theorem toLaxFunctor_map₂_leftUnitor (F : LaxDoubleFunctor D E) {a b : D}
    (m : Loose a b) :
    F.mapGlobular (leftUnitorInv m) =
      Globular.comp (leftUnitorInv (F.mapLoose m))
        (Globular.comp ((F.mapUnit a).whiskerRight (F.mapLoose m))
          (F.mapComp (looseId a) m)) := by
  calc F.mapGlobular (leftUnitorInv m)
      = Globular.comp (Globular.id (F.mapLoose m)) (F.mapGlobular (leftUnitorInv m)) :=
        (Globular.id_comp _).symm
    _ = Globular.comp (Globular.comp (leftUnitorInv (F.mapLoose m)) (leftUnitor (F.mapLoose m)))
          (F.mapGlobular (leftUnitorInv m)) := by
        rw [Globular.comp_def (α := leftUnitorInv (F.mapLoose m)),
          ← leftUnitorIso_inv (F.mapLoose m), ← leftUnitorIso_hom (F.mapLoose m),
          (leftUnitorIso (F.mapLoose m)).inv_hom_id, Globular.id_def]
    _ = Globular.comp (leftUnitorInv (F.mapLoose m))
          (Globular.comp (leftUnitor (F.mapLoose m)) (F.mapGlobular (leftUnitorInv m))) :=
        Globular.comp_assoc _ _ _
    _ = Globular.comp (leftUnitorInv (F.mapLoose m))
          (Globular.comp (Globular.comp ((F.mapUnit a).whiskerRight (F.mapLoose m))
            (Globular.comp (F.mapComp (looseId a) m) (F.mapGlobular (leftUnitor m))))
            (F.mapGlobular (leftUnitorInv m))) := by
        rw [F.mapUnit_left m]
    _ = Globular.comp (leftUnitorInv (F.mapLoose m))
          (Globular.comp ((F.mapUnit a).whiskerRight (F.mapLoose m))
            (F.mapComp (looseId a) m)) := by
        rw [Globular.comp_assoc, Globular.comp_assoc, ← PrelaxDoubleFunctor.mapGlobular_comp,
          ← leftUnitorIso_hom m, ← leftUnitorIso_inv m,
          Globular.comp_def (α := (leftUnitorIso m).hom), (leftUnitorIso m).hom_inv_id,
          ← Globular.id_def, PrelaxDoubleFunctor.mapGlobular_id, Globular.comp_id]

private theorem toLaxFunctor_map₂_rightUnitor (F : LaxDoubleFunctor D E) {a b : D}
    (m : Loose a b) :
    F.mapGlobular (rightUnitorInv m) =
      Globular.comp (rightUnitorInv (F.mapLoose m))
        (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b))
          (F.mapComp m (looseId b))) := by
  calc F.mapGlobular (rightUnitorInv m)
      = Globular.comp (Globular.id (F.mapLoose m)) (F.mapGlobular (rightUnitorInv m)) :=
        (Globular.id_comp _).symm
    _ = Globular.comp (Globular.comp (rightUnitorInv (F.mapLoose m)) (rightUnitor (F.mapLoose m)))
          (F.mapGlobular (rightUnitorInv m)) := by
        rw [Globular.comp_def (α := rightUnitorInv (F.mapLoose m)),
          ← rightUnitorIso_inv (F.mapLoose m), ← rightUnitorIso_hom (F.mapLoose m),
          (rightUnitorIso (F.mapLoose m)).inv_hom_id, Globular.id_def]
    _ = Globular.comp (rightUnitorInv (F.mapLoose m))
          (Globular.comp (rightUnitor (F.mapLoose m)) (F.mapGlobular (rightUnitorInv m))) :=
        Globular.comp_assoc _ _ _
    _ = Globular.comp (rightUnitorInv (F.mapLoose m))
          (Globular.comp (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b))
            (Globular.comp (F.mapComp m (looseId b)) (F.mapGlobular (rightUnitor m))))
            (F.mapGlobular (rightUnitorInv m))) := by
        rw [F.mapUnit_right m]
    _ = Globular.comp (rightUnitorInv (F.mapLoose m))
          (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b))
            (F.mapComp m (looseId b))) := by
        rw [Globular.comp_assoc, Globular.comp_assoc, ← PrelaxDoubleFunctor.mapGlobular_comp,
          ← rightUnitorIso_hom m, ← rightUnitorIso_inv m,
          Globular.comp_def (α := (rightUnitorIso m).hom), (rightUnitorIso m).hom_inv_id,
          ← Globular.id_def, PrelaxDoubleFunctor.mapGlobular_id, Globular.comp_id]

/-- The lax functor between loose bicategories induced by a lax double functor. -/
-- The body is exposed so `obj`, `map`, `mapId`, and `mapComp` compute definitionally.
@[expose] def toLaxFunctor (F : LaxDoubleFunctor D E) : LooseBicat D ⥤ᴸ LooseBicat E where
  obj a := ⟨F.obj a.obj⟩
  map m := F.mapLoose m
  map₂ α := F.mapGlobular α
  map₂_id m := by simp [LooseBicat.id₂_def]
  map₂_comp α β := by simp [LooseBicat.comp₂_def]
  mapId a := F.mapUnit a.obj
  mapComp m n := F.mapComp m n
  mapComp_naturality_left {a b c m m'} α n :=
    F.mapComp_naturality_globular_left α n |>.symm
  mapComp_naturality_right {a b c} m {n n'} β :=
    F.mapComp_naturality_globular_right m β |>.symm
  map₂_associator {a b c d} m n p := by
    convert F.mapComp_assoc m n p using 1 <;>
      (simp [LooseBicat.associator_hom, LooseBicat.whiskerLeft_def,
        LooseBicat.whiskerRight_def]; rfl)
  map₂_leftUnitor {a b} m := by
    rw [LooseBicat.leftUnitor_inv, LooseBicat.leftUnitor_inv, LooseBicat.whiskerRight_def,
      LooseBicat.comp₂_def, LooseBicat.comp₂_def]
    convert toLaxFunctor_map₂_leftUnitor F m using 1
  map₂_rightUnitor {a b} m := by
    rw [LooseBicat.rightUnitor_inv, LooseBicat.rightUnitor_inv, LooseBicat.whiskerLeft_def,
      LooseBicat.comp₂_def, LooseBicat.comp₂_def]
    convert toLaxFunctor_map₂_rightUnitor F m using 1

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
  have hpre :
      (id D).toLaxFunctor.toPrelaxFunctor = (LaxFunctor.id (LooseBicat D)).toPrelaxFunctor := by
    dsimp only [toLaxFunctor, PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, id,
      PrelaxDoubleFunctor.id]
    congr 1
    congr 1
    funext a b m n α
    exact PrelaxDoubleFunctor.id_mapGlobular α
  have hid : ∀ a : LooseBicat D, HEq ((id D).toLaxFunctor.mapId a)
      ((LaxFunctor.id (LooseBicat D)).mapId a) := fun a => heq_of_eq (by
    dsimp only [toLaxFunctor, id, PrelaxDoubleFunctor.id, Functor.id, LaxFunctor.id]
    simp [LooseBicat.id₂_def, ← Globular.id_def]
    rfl)
  have hcomp : ∀ {a b c : LooseBicat D} (m : a ⟶ b) (n : b ⟶ c),
      HEq ((id D).toLaxFunctor.mapComp m n)
        ((LaxFunctor.id (LooseBicat D)).mapComp m n) := fun m n => heq_of_eq (by
    dsimp only [toLaxFunctor, id, PrelaxDoubleFunctor.id, LaxFunctor.id]
    simp [LooseBicat.id₂_def, ← Globular.id_def]
    rfl)
  generalize (id D).toLaxFunctor = L at hpre hid hcomp ⊢
  generalize LaxFunctor.id (LooseBicat D) = R at hpre hid hcomp ⊢
  cases L with | mk Lpre Lid Lcomp =>
  cases R with | mk Rpre Rid Rcomp =>
  dsimp only at hpre
  subst hpre
  have hid' : @Lid = @Rid := by funext a; exact eq_of_heq (hid a)
  subst hid'
  have hcomp' : @Lcomp = @Rcomp := by funext a b c m n; exact eq_of_heq (hcomp m n)
  subst hcomp'
  rfl

private theorem comp_mapUnit_naturality (F : LaxDoubleFunctor D E) (G : LaxDoubleFunctor E K)
    {a c : D} (f : a ⟶ c) :
    vcomp (unitCell (G.map (F.map f)))
        (Globular.comp (G.mapUnit (F.obj c)) (G.mapGlobular (F.mapUnit c)))
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (Globular.comp (G.mapUnit (F.obj a)) (G.mapGlobular (F.mapUnit a)))
        (G.mapCell (F.mapCell (unitCell f))) (Category.id_comp _) (Category.id_comp _) := by
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def]
  rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := G.map (F.map f)) (g₁₂ := G.map (F.map f))
      (f₂₃ := 𝟙 _),
    G.mapUnit_naturality, PseudoDoubleCategory.vcomp_assoc (f₁₂ := G.map (F.map f))
      (g₁₂ := G.map (F.map f)) (f₂₃ := G.map (F.map f)) (g₂₃ := G.map (F.map f)),
    PseudoDoubleCategory.vcomp_cast_right,
    ← G.mapCell_vcomp (hf := Category.comp_id _) (hg := Category.comp_id _)]
  simp only [F.mapUnit_naturality, G.mapCell_vcomp, PseudoDoubleCategory.vcomp_cast_right]
  rw [← PseudoDoubleCategory.vcomp_assoc
    (f₁₂ := 𝟙 (G.obj (F.obj a))) (g₁₂ := 𝟙 (G.obj (F.obj a)))
    (f₂₃ := G.map (F.map f)) (g₂₃ := G.map (F.map f))
    (hf₁₂ := by simp) (hg₁₂ := by simp)
    (hf₂₃ := by rw [← G.map_comp, Category.id_comp])
    (hg₂₃ := by rw [← G.map_comp, Category.id_comp])]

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
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def]
  rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := G.map (F.map f)) (g₁₂ := G.map (F.map h))
      (f₂₃ := 𝟙 _),
    G.mapComp_naturality, PseudoDoubleCategory.vcomp_assoc (f₁₂ := G.map (F.map f))
      (g₁₂ := G.map (F.map h)) (f₂₃ := G.map (F.map f)) (g₂₃ := G.map (F.map h)),
    PseudoDoubleCategory.vcomp_cast_right,
    ← G.mapCell_vcomp (hf := Category.comp_id _) (hg := Category.comp_id _)]
  simp only [F.mapComp_naturality, G.mapCell_vcomp, PseudoDoubleCategory.vcomp_cast_right]
  rw [← PseudoDoubleCategory.vcomp_assoc
    (f₁₂ := 𝟙 (G.obj (F.obj a))) (g₁₂ := 𝟙 (G.obj (F.obj c)))
    (f₂₃ := G.map (F.map f)) (g₂₃ := G.map (F.map h))
    (hf₁₂ := by simp) (hg₁₂ := by simp)
    (hf₂₃ := by rw [← G.map_comp, Category.id_comp])
    (hg₂₃ := by rw [← G.map_comp, Category.id_comp])]

/-- Composition of lax double functors. -/
-- The body is exposed so `comp_assoc`, `id_comp`, and `comp_id` hold cleanly.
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
  have hpre : (F.comp G).toLaxFunctor.toPrelaxFunctor =
      (F.toLaxFunctor.comp G.toLaxFunctor).toPrelaxFunctor := by
    dsimp only [toLaxFunctor, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, comp,
      PrelaxDoubleFunctor.comp, Functor.comp]
    congr 1
    congr 1
    funext a b m n α
    exact PrelaxDoubleFunctor.comp_mapGlobular F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor α
  have hid : ∀ a : LooseBicat D, HEq ((F.comp G).toLaxFunctor.mapId a)
      ((F.toLaxFunctor.comp G.toLaxFunctor).mapId a) := fun a => heq_of_eq
    (LooseBicat.comp₂_def (a := ⟨G.obj (F.obj a.obj)⟩) (b := ⟨G.obj (F.obj a.obj)⟩)
      (G.mapUnit (F.obj a.obj)) (G.mapGlobular (F.mapUnit a.obj))).symm
  have hcomp : ∀ {a b c : LooseBicat D} (m : a ⟶ b) (n : b ⟶ c),
      HEq ((F.comp G).toLaxFunctor.mapComp m n)
        ((F.toLaxFunctor.comp G.toLaxFunctor).mapComp m n) := fun {a _ c} m n => heq_of_eq
    (LooseBicat.comp₂_def (a := ⟨G.obj (F.obj a.obj)⟩) (b := ⟨G.obj (F.obj c.obj)⟩)
      (G.mapComp (F.mapLoose m) (F.mapLoose n)) (G.mapGlobular (F.mapComp m n))).symm
  generalize (F.comp G).toLaxFunctor = L at hpre hid hcomp ⊢
  generalize F.toLaxFunctor.comp G.toLaxFunctor = R at hpre hid hcomp ⊢
  cases L with | mk Lpre Lid Lcomp =>
  cases R with | mk Rpre Rid Rcomp =>
  dsimp only at hpre
  subst hpre
  have hid' : @Lid = @Rid := by funext a; exact eq_of_heq (hid a)
  subst hid'
  have hcomp' : @Lcomp = @Rcomp := by funext a b c m n; exact eq_of_heq (hcomp m n)
  subst hcomp'
  rfl

@[simp]
theorem id_comp (F : LaxDoubleFunctor D E) : (id D).comp F = F := by
  refine hext (PrelaxDoubleFunctor.id_comp _) (fun a => heq_of_eq ?_) (fun m n => heq_of_eq ?_)
  · dsimp only [id, PrelaxDoubleFunctor.id, Functor.id]
    simp [← Globular.id_def]
    rfl
  · dsimp only [id, PrelaxDoubleFunctor.id]
    simp [← Globular.id_def]
    rfl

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
  isIsoCell_mapUnit a :=
    @Globular.isIsoCell_comp _ _ _ _ _ _ _ _ _ _
      (IsNormal.isIsoCell_mapUnit (F := G) (F.obj a))
      (@PrelaxDoubleFunctor.isIsoCell_mapGlobular _ _ _ _ _ _ G.toPrelaxDoubleFunctor _ _ _ _
        (F.mapUnit a) (IsNormal.isIsoCell_mapUnit (F := F) a))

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
  CellIso.inv_naturality (F.mapUnitIso a) (F.mapUnitIso c) _ _ (by simp)

end

end LaxDoubleFunctor

end TauCeti
