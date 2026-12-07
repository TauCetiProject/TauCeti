/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Prelax
public import Mathlib.CategoryTheory.Bicategory.Functor.Oplax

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

/-- Left-whiskering naturality of `mapComp` for globular cells. -/
theorem mapComp_naturality_globular_left (F : OplaxDoubleFunctor D E) {a b c : D}
    {m m' : Loose a b} (α : Globular m m') (n : Loose b c) :
    Globular.comp (F.mapGlobular (Globular.whiskerRight α n)) (F.mapComp m' n) =
      Globular.comp (F.mapComp m n) (Globular.whiskerRight (F.mapGlobular α) (F.mapLoose n)) := by
  have h := congrArg (Cell.cast · (F.map_id a) (F.map_id c)) (F.mapComp_naturality α (cellId n))
  simp only [PseudoDoubleCategory.cast_vcomp] at h
  rw [← Globular.whiskerRight_def α n, F.mapCell_globular (Globular.whiskerRight α n),
    F.mapCell_globular α, F.mapCell_id n, PseudoDoubleCategory.hcomp_cast,
    PseudoDoubleCategory.vcomp_cast_left, PseudoDoubleCategory.vcomp_cast_right] at h
  simpa [Globular.comp_def, Globular.whiskerRight_def] using h

/-- Right-whiskering naturality of `mapComp` for globular cells. -/
theorem mapComp_naturality_globular_right (F : OplaxDoubleFunctor D E) {a b c : D}
    (m : Loose a b) {n n' : Loose b c} (β : Globular n n') :
    Globular.comp (F.mapGlobular (Globular.whiskerLeft m β)) (F.mapComp m n') =
      Globular.comp (F.mapComp m n) (Globular.whiskerLeft (F.mapLoose m) (F.mapGlobular β)) := by
  have h := congrArg (Cell.cast · (F.map_id a) (F.map_id c)) (F.mapComp_naturality (cellId m) β)
  simp only [PseudoDoubleCategory.cast_vcomp] at h
  rw [← Globular.whiskerLeft_def m β, F.mapCell_globular (Globular.whiskerLeft m β),
    F.mapCell_id m, F.mapCell_globular β, PseudoDoubleCategory.hcomp_cast,
    PseudoDoubleCategory.vcomp_cast_left, PseudoDoubleCategory.vcomp_cast_right] at h
  simpa [Globular.comp_def, Globular.whiskerLeft_def] using h

/-- The oplax functor between loose bicategories induced by an oplax double functor. -/
-- The body is exposed so `obj`, `map`, `mapId`, and `mapComp` compute definitionally.
@[expose] def toOplaxFunctor (F : OplaxDoubleFunctor D E) : LooseBicat D ⥤ᵒᵖᴸ LooseBicat E where
  obj a := ⟨F.obj a.obj⟩
  map m := F.mapLoose m
  map₂ α := F.mapGlobular α
  map₂_id m := by simp [LooseBicat.id₂_def]
  map₂_comp α β := by simp [LooseBicat.comp₂_def]
  mapId a := F.mapUnit a.obj
  mapComp m n := F.mapComp m n
  mapComp_naturality_left {a b c m m'} α n :=
    F.mapComp_naturality_globular_left α n
  mapComp_naturality_right {a b c} m {n n'} β :=
    F.mapComp_naturality_globular_right m β
  map₂_associator {a b c d} m n p := by
    convert F.mapComp_assoc m n p using 1 <;>
      (simp [LooseBicat.associator_hom, LooseBicat.whiskerLeft_def,
        LooseBicat.whiskerRight_def]; rfl)
  map₂_leftUnitor {a b} m := by
    have h : F.mapGlobular (leftUnitor m) =
        Globular.comp (F.mapComp (𝟙 a) m)
          (Globular.comp (Globular.whiskerRight (F.mapUnit a.obj) (F.mapLoose m))
            (leftUnitor (F.mapLoose m))) := (F.mapUnit_left m).symm
    convert h using 1 <;>
      simp [LooseBicat.leftUnitor_hom, LooseBicat.whiskerRight_def, LooseBicat.comp₂_def]
  map₂_rightUnitor {a b} m := by
    have h : F.mapGlobular (rightUnitor m) =
        Globular.comp (F.mapComp m (𝟙 b))
          (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (F.mapUnit b.obj))
            (rightUnitor (F.mapLoose m))) := (F.mapUnit_right m).symm
    convert h using 1 <;>
      simp [LooseBicat.rightUnitor_hom, LooseBicat.whiskerLeft_def, LooseBicat.comp₂_def]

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
  have hpre : (id D).toOplaxFunctor.toPrelaxFunctor =
      (OplaxFunctor.id (LooseBicat D)).toPrelaxFunctor := by
    dsimp only [toOplaxFunctor, PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, id,
      PrelaxDoubleFunctor.id]
    congr 1
    congr 1
    funext a b m n α
    exact PrelaxDoubleFunctor.id_mapGlobular α
  have hid : ∀ a : LooseBicat D, HEq ((id D).toOplaxFunctor.mapId a)
      ((OplaxFunctor.id (LooseBicat D)).mapId a) := fun a => heq_of_eq (by
    dsimp only [toOplaxFunctor, id, PrelaxDoubleFunctor.id, Functor.id, OplaxFunctor.id]
    simp [LooseBicat.id₂_def, ← Globular.id_def]
    rfl)
  have hcomp : ∀ {a b c : LooseBicat D} (m : a ⟶ b) (n : b ⟶ c),
      HEq ((id D).toOplaxFunctor.mapComp m n)
        ((OplaxFunctor.id (LooseBicat D)).mapComp m n) := fun m n => heq_of_eq (by
    dsimp only [toOplaxFunctor, id, PrelaxDoubleFunctor.id, OplaxFunctor.id]
    simp [LooseBicat.id₂_def, ← Globular.id_def]
    rfl)
  generalize (id D).toOplaxFunctor = L at hpre hid hcomp ⊢
  generalize OplaxFunctor.id (LooseBicat D) = R at hpre hid hcomp ⊢
  cases L with | mk Lpre Lid Lcomp =>
  cases R with | mk Rpre Rid Rcomp =>
  dsimp only at hpre
  subst hpre
  have hid' : @Lid = @Rid := by funext a; exact eq_of_heq (hid a)
  subst hid'
  have hcomp' : @Lcomp = @Rcomp := by funext a b c m n; exact eq_of_heq (hcomp m n)
  subst hcomp'
  rfl

private theorem comp_mapUnit_naturality (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    {a c : D} (f : a ⟶ c) :
    vcomp (G.mapCell (F.mapCell (unitCell f)))
        (Globular.comp (G.mapGlobular (F.mapUnit c)) (G.mapUnit (F.obj c)))
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (Globular.comp (G.mapGlobular (F.mapUnit a)) (G.mapUnit (F.obj a)))
        (unitCell (G.map (F.map f))) (Category.id_comp _) (Category.id_comp _) := by
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def]
  rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := G.map (F.map f)) (g₁₂ := G.map (F.map f))
      (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _) (hf := Category.comp_id _) (hg := Category.comp_id _),
    PseudoDoubleCategory.vcomp_cast_right,
    ← G.mapCell_vcomp (hf := Category.comp_id _) (hg := Category.comp_id _)]
  simp only [F.mapUnit_naturality, G.mapCell_vcomp]
  rw [PseudoDoubleCategory.vcomp_assoc (f₁₂ := G.map (F.map f)) (g₁₂ := G.map (F.map f))
      (f₂₃ := G.map (F.map f)) (g₂₃ := G.map (F.map f)),
    G.mapUnit_naturality]
  simp only [PseudoDoubleCategory.vcomp_cast_left]
  exact (PseudoDoubleCategory.vcomp_assoc
    (α := G.mapCell (F.mapUnit a)) (β := G.mapUnit (F.obj a))
    (γ := unitCell (G.map (F.map f)))
    (f₁₂ := 𝟙 (G.obj (F.obj a))) (g₁₂ := 𝟙 (G.obj (F.obj a)))
    (f₂₃ := G.map (F.map f)) (g₂₃ := G.map (F.map f))
    (f₁₂₃ := G.map (F.map f)) (g₁₂₃ := G.map (F.map f))
    (hf₁₂ := by simp) (hg₁₂ := by simp)
    (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _)
    (hf := Category.id_comp _) (hg := Category.id_comp _)
    (hf' := by rw [← G.map_comp, Category.id_comp])
    (hg' := by rw [← G.map_comp, Category.id_comp])).symm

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
  simp only [Globular.comp_def, PrelaxDoubleFunctor.mapGlobular_def]
  rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := G.map (F.map f)) (g₁₂ := G.map (F.map h))
      (f₂₃ := 𝟙 _) (g₂₃ := 𝟙 _) (hf := Category.comp_id _) (hg := Category.comp_id _),
    PseudoDoubleCategory.vcomp_cast_right,
    ← G.mapCell_vcomp (hf := Category.comp_id _) (hg := Category.comp_id _)]
  simp only [F.mapComp_naturality, G.mapCell_vcomp]
  rw [PseudoDoubleCategory.vcomp_assoc (f₁₂ := G.map (F.map f)) (g₁₂ := G.map (F.map h))
      (f₂₃ := G.map (F.map f)) (g₂₃ := G.map (F.map h)),
    G.mapComp_naturality]
  simp only [PseudoDoubleCategory.vcomp_cast_left]
  exact (PseudoDoubleCategory.vcomp_assoc
    (α := G.mapCell (F.mapComp m m'))
    (β := G.mapComp (F.mapLoose m) (F.mapLoose m'))
    (γ := hcomp (G.mapCell (F.mapCell α)) (G.mapCell (F.mapCell β)))
    (f₁₂ := 𝟙 (G.obj (F.obj a))) (g₁₂ := 𝟙 (G.obj (F.obj c)))
    (f₂₃ := G.map (F.map f)) (g₂₃ := G.map (F.map h))
    (f₁₂₃ := G.map (F.map f)) (g₁₂₃ := G.map (F.map h))
    (hf₁₂ := by simp) (hg₁₂ := by simp)
    (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _)
    (hf := Category.id_comp _) (hg := Category.id_comp _)
    (hf' := by rw [← G.map_comp, Category.id_comp])
    (hg' := by rw [← G.map_comp, Category.id_comp])).symm

/-- Composition of oplax double functors. -/
-- The body is exposed so `comp_assoc`, `id_comp`, and `comp_id` hold cleanly.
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
  have hpre : (F.comp G).toOplaxFunctor.toPrelaxFunctor =
      (F.toOplaxFunctor.comp G.toOplaxFunctor).toPrelaxFunctor := by
    dsimp only [toOplaxFunctor, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, comp,
      PrelaxDoubleFunctor.comp, Functor.comp]
    congr 1
    congr 1
    funext a b m n α
    exact PrelaxDoubleFunctor.comp_mapGlobular F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor α
  have hid : ∀ a : LooseBicat D, HEq ((F.comp G).toOplaxFunctor.mapId a)
      ((F.toOplaxFunctor.comp G.toOplaxFunctor).mapId a) := fun a => heq_of_eq
    (LooseBicat.comp₂_def (a := ⟨G.obj (F.obj a.obj)⟩) (b := ⟨G.obj (F.obj a.obj)⟩)
      (G.mapGlobular (F.mapUnit a.obj)) (G.mapUnit (F.obj a.obj))).symm
  have hcomp : ∀ {a b c : LooseBicat D} (m : a ⟶ b) (n : b ⟶ c),
      HEq ((F.comp G).toOplaxFunctor.mapComp m n)
        ((F.toOplaxFunctor.comp G.toOplaxFunctor).mapComp m n) := fun {a _ c} m n => heq_of_eq
    (LooseBicat.comp₂_def (a := ⟨G.obj (F.obj a.obj)⟩) (b := ⟨G.obj (F.obj c.obj)⟩)
      (G.mapGlobular (F.mapComp m n)) (G.mapComp (F.mapLoose m) (F.mapLoose n))).symm
  generalize (F.comp G).toOplaxFunctor = L at hpre hid hcomp ⊢
  generalize F.toOplaxFunctor.comp G.toOplaxFunctor = R at hpre hid hcomp ⊢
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
theorem id_comp (F : OplaxDoubleFunctor D E) : (id D).comp F = F := by
  refine hext (PrelaxDoubleFunctor.id_comp _) (fun a => heq_of_eq ?_) (fun m n => heq_of_eq ?_)
  · dsimp only [id, PrelaxDoubleFunctor.id, Functor.id]
    simp [← Globular.id_def]
    rfl
  · dsimp only [id, PrelaxDoubleFunctor.id]
    simp [← Globular.id_def]
    rfl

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

instance isNormal_comp (F : OplaxDoubleFunctor D E) (G : OplaxDoubleFunctor E K)
    [F.IsNormal] [G.IsNormal] : (F.comp G).IsNormal where
  isIsoCell_mapUnit a :=
    @Globular.isIsoCell_comp _ _ _ _ _ _ _ _ _ _
      (@PrelaxDoubleFunctor.isIsoCell_mapGlobular _ _ _ _ _ _ G.toPrelaxDoubleFunctor _ _ _ _
        (F.mapUnit a) (IsNormal.isIsoCell_mapUnit (F := F) a))
      (IsNormal.isIsoCell_mapUnit (F := G) (F.obj a))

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
