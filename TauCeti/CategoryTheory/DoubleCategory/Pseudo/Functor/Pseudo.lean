/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Oplax
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Pseudo double functors, strict pseudo double functors, and double isomorphisms

A pseudo double functor `F : PseudoDoubleFunctor D E` between pseudo double categories is a
prelax double functor whose unit and composition comparison cells `mapUnit` and `mapComp` are
globular isomorphisms satisfying the lax naturality and coherence axioms. It canonically induces:

* an underlying normal lax double functor `toLax : LaxDoubleFunctor D E`;
* an underlying normal oplax double functor `toOplax : OplaxDoubleFunctor D E`;
* a pseudofunctor `toPseudofunctor : LooseBicat D ⥤ᵖ LooseBicat E` on loose bicategories.

A `StrictPseudoDoubleFunctor` is a pseudo double functor whose unit and composition comparisons
agree with `GlobularIso.eqToIso` for strict equalities on loose identities and compositions,
inducing `toStrictPseudofunctor : StrictPseudofunctor (LooseBicat D) (LooseBicat E)`.
`PseudoDoubleIso` packages strictly invertible strict pseudo double functors.

## Main declarations

* `TauCeti.PseudoDoubleFunctor`: pseudo double functors, conversions to lax/oplax double functors
  (`toLax`, `toOplax`, `ofLax`, `ofOplax`), induced pseudofunctors (`toPseudofunctor`), identity
  and composition.
* `TauCeti.StrictPseudoDoubleFunctor`: strict pseudo double functors, identity, composition, and
  `toStrictPseudofunctor`.
* `TauCeti.PseudoDoubleIso`: strict isomorphisms of pseudo double categories (`refl`, `symm`,
  `trans`).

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

/-! ### Pseudo double functors -/

/-- A pseudo double functor between pseudo double categories: a prelax double functor equipped with
natural globular comparison isomorphisms `mapUnit : looseId (obj a) ≅ mapLoose (looseId a)` and
`mapComp : mapLoose m ⊙ mapLoose n ≅ mapLoose (m ⊙ n)` satisfying the associativity and unit
coherence laws. -/
structure PseudoDoubleFunctor
    (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    (E : Type u₂) [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    extends PrelaxDoubleFunctor D E where
  /-- Comparison isomorphism for loose identities. -/
  mapUnit : ∀ a : D, GlobularIso (looseId (obj a)) (mapLoose (looseId a))
  /-- Comparison isomorphism for loose composition. -/
  mapComp : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
    GlobularIso (mapLoose m ⊙ mapLoose n) (mapLoose (m ⊙ n))
  /-- Naturality of `mapUnit` against unit cells of tight arrows. -/
  mapUnit_naturality : ∀ {a c : D} (f : a ⟶ c),
    vcomp (unitCell (map f)) (mapUnit c).hom (Category.comp_id _) (Category.comp_id _) =
      vcomp (mapUnit a).hom (mapCell (unitCell f)) (Category.id_comp _) (Category.id_comp _)
  /-- Naturality of `mapComp` against arbitrary cells. -/
  mapComp_naturality : ∀ {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h),
    vcomp (hcomp (mapCell α) (mapCell β)) (mapComp n n').hom
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (mapComp m m').hom (mapCell (hcomp α β)) (Category.id_comp _) (Category.id_comp _)
  /-- Associativity coherence for `mapComp`. -/
  mapComp_assoc : ∀ {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d),
    Globular.comp (Globular.whiskerRight (mapComp m n).hom (mapLoose p))
        (Globular.comp (mapComp (m ⊙ n) p).hom
          (toPrelaxDoubleFunctor.mapGlobular (associator m n p))) =
      Globular.comp (associator (mapLoose m) (mapLoose n) (mapLoose p))
        (Globular.comp (Globular.whiskerLeft (mapLoose m) (mapComp n p).hom)
          (mapComp m (n ⊙ p)).hom)
  /-- Left unit coherence for `mapUnit` and `mapComp`. -/
  mapUnit_left : ∀ {a b : D} (m : Loose a b),
    Globular.comp (Globular.whiskerRight (mapUnit a).hom (mapLoose m))
        (Globular.comp (mapComp (looseId a) m).hom
          (toPrelaxDoubleFunctor.mapGlobular (leftUnitor m))) =
      leftUnitor (mapLoose m)
  /-- Right unit coherence for `mapUnit` and `mapComp`. -/
  mapUnit_right : ∀ {a b : D} (m : Loose a b),
    Globular.comp (Globular.whiskerLeft (mapLoose m) (mapUnit b).hom)
        (Globular.comp (mapComp m (looseId b)).hom
          (toPrelaxDoubleFunctor.mapGlobular (rightUnitor m))) =
      rightUnitor (mapLoose m)

namespace PseudoDoubleFunctor

attribute [simp] mapUnit_naturality mapComp_naturality

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  {L : Type u₄} [Category.{v₄} L] [PseudoDoubleCategory.{u₄, v₄, w₄, x₄} L]

/-- The underlying lax double functor of a pseudo double functor. -/
-- Exposed so `F.toLax.obj` and `F.toLax.mapLoose` reduce in the dependent types of
-- `toLax_mapUnit` and `toLax_mapComp`.
@[expose] def toLax (F : PseudoDoubleFunctor D E) : LaxDoubleFunctor D E where
  __ := F.toPrelaxDoubleFunctor
  mapUnit a := (F.mapUnit a).hom
  mapComp m n := (F.mapComp m n).hom
  mapUnit_naturality := F.mapUnit_naturality
  mapComp_naturality := F.mapComp_naturality
  mapComp_assoc := F.mapComp_assoc
  mapUnit_left := F.mapUnit_left
  mapUnit_right := F.mapUnit_right

@[simp]
theorem toLax_toPrelaxDoubleFunctor (F : PseudoDoubleFunctor D E) :
    F.toLax.toPrelaxDoubleFunctor = F.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem toLax_mapUnit (F : PseudoDoubleFunctor D E) (a : D) :
    F.toLax.mapUnit a = (F.mapUnit a).hom := (rfl)

@[simp]
theorem toLax_mapComp (F : PseudoDoubleFunctor D E) {a b c : D} (m : Loose a b) (n : Loose b c) :
    F.toLax.mapComp m n = (F.mapComp m n).hom := (rfl)

instance isNormal_toLax (F : PseudoDoubleFunctor D E) : F.toLax.IsNormal where
  isIsoCell_mapUnit a := inferInstanceAs (IsIsoCell (F.mapUnit a).hom)

/-- The unit-comparison globular isomorphism of `F.toLax` is `F.mapUnit`. -/
@[simp]
theorem toLax_mapUnitIso (F : PseudoDoubleFunctor D E) (a : D) :
    F.toLax.mapUnitIso a = F.mapUnit a :=
  CellIso.ext_hom (by rw [LaxDoubleFunctor.mapUnitIso_hom, toLax_mapUnit])

instance isIsoCell_toLax_mapComp (F : PseudoDoubleFunctor D E)
    {a b c : D} (m : Loose a b) (n : Loose b c) : IsIsoCell (F.toLax.mapComp m n) :=
  inferInstanceAs (IsIsoCell (F.mapComp m n).hom)

/-- The pseudofunctor between loose bicategories induced by a pseudo double functor. -/
-- Exposed so `obj` and `map` reduce in the dependent types of `toPseudofunctor_map`,
-- `toPseudofunctor_map₂`, `toPseudofunctor_mapFunctor`, `toPseudofunctor_mapId`, and
-- `toPseudofunctor_mapComp`.
-- The comparison-identification fields use the named projections of the underlying lax functor.
@[expose] def toPseudofunctor (F : PseudoDoubleFunctor D E) : LooseBicat D ⥤ᵖ LooseBicat E :=
  Pseudofunctor.mkOfLax F.toLax.toLaxFunctor
    { mapIdIso := fun a => (GlobularIso.toIso (F.mapUnit a.obj)).symm
      mapCompIso := fun m n => (GlobularIso.toIso (F.mapComp m n)).symm
      mapIdIso_inv := by
        intro a
        rw [Iso.symm_inv, GlobularIso.toIso_hom]
        exact (F.toLax_mapUnit a.obj).symm.trans (F.toLax.toLaxFunctor_mapId a).symm
      mapCompIso_inv := fun m n ↦ by
        rw [Iso.symm_inv, GlobularIso.toIso_hom]
        exact (F.toLax_mapComp m n).symm.trans (F.toLax.toLaxFunctor_mapComp m n).symm }

@[simp]
theorem toPseudofunctor_obj (F : PseudoDoubleFunctor D E) (a : LooseBicat D) :
    F.toPseudofunctor.obj a = ⟨F.obj a.obj⟩ := (rfl)

@[simp]
theorem toPseudofunctor_map (F : PseudoDoubleFunctor D E) {a b : LooseBicat D} (m : a ⟶ b) :
    F.toPseudofunctor.map m = F.mapLoose m := (rfl)

@[simp]
theorem toPseudofunctor_map₂ (F : PseudoDoubleFunctor D E) {a b : LooseBicat D} {m n : a ⟶ b}
    (α : m ⟶ n) : F.toPseudofunctor.map₂ α = F.mapGlobular α := (rfl)

/-- The hom functor of the induced pseudofunctor is the functor on globular hom-categories. -/
@[simp]
theorem toPseudofunctor_mapFunctor (F : PseudoDoubleFunctor D E) (a b : LooseBicat D) :
    F.toPseudofunctor.mapFunctor a b = F.mapHomFunctor a.obj b.obj := (rfl)

-- Keep these isomorphism-level projections explicit; the hom and inv projections below give
-- simp normal forms without changing the chosen hom-category instance.
theorem toPseudofunctor_mapId (F : PseudoDoubleFunctor D E) (a : LooseBicat D) :
    F.toPseudofunctor.mapId a = (F.mapUnit a.obj).toIso.symm := (rfl)

theorem toPseudofunctor_mapComp (F : PseudoDoubleFunctor D E) {a b c : LooseBicat D}
    (m : a ⟶ b) (n : b ⟶ c) :
    F.toPseudofunctor.mapComp m n = (F.mapComp m n).toIso.symm := (rfl)

@[simp]
theorem toPseudofunctor_mapId_hom (F : PseudoDoubleFunctor D E) (a : LooseBicat D) :
    (F.toPseudofunctor.mapId a).hom = (F.mapUnit a.obj).inv := by
  rw [toPseudofunctor_mapId, Iso.symm_hom, GlobularIso.toIso_inv]

@[simp]
theorem toPseudofunctor_mapId_inv (F : PseudoDoubleFunctor D E) (a : LooseBicat D) :
    (F.toPseudofunctor.mapId a).inv = (F.mapUnit a.obj).hom := by
  rw [toPseudofunctor_mapId, Iso.symm_inv, GlobularIso.toIso_hom]

@[simp]
theorem toPseudofunctor_mapComp_hom (F : PseudoDoubleFunctor D E) {a b c : LooseBicat D}
    (m : a ⟶ b) (n : b ⟶ c) : (F.toPseudofunctor.mapComp m n).hom = (F.mapComp m n).inv := by
  rw [toPseudofunctor_mapComp, Iso.symm_hom, GlobularIso.toIso_inv]

@[simp]
theorem toPseudofunctor_mapComp_inv (F : PseudoDoubleFunctor D E) {a b c : LooseBicat D}
    (m : a ⟶ b) (n : b ⟶ c) : (F.toPseudofunctor.mapComp m n).inv = (F.mapComp m n).hom := by
  rw [toPseudofunctor_mapComp, Iso.symm_inv, GlobularIso.toIso_hom]

-- mkOfLax retains the lax comparison cells as the inverses of its comparison isomorphisms.
@[simp]
theorem toPseudofunctor_toLax (F : PseudoDoubleFunctor D E) :
    F.toPseudofunctor.toLax = F.toLax.toLaxFunctor :=
  LaxFunctor.hext rfl
    (fun a ↦ heq_of_eq (by
      rw [Pseudofunctor.toLax_mapId, toPseudofunctor_mapId_inv,
        LaxDoubleFunctor.toLaxFunctor_mapId, toLax_mapUnit]))
    (fun m n ↦ heq_of_eq (by
      rw [Pseudofunctor.toLax_mapComp, toPseudofunctor_mapComp_inv,
        LaxDoubleFunctor.toLaxFunctor_mapComp, toLax_mapComp]))

/-- The underlying oplax double functor of a pseudo double functor. -/
-- Exposed so `F.toOplax.obj` and `F.toOplax.mapLoose` reduce in the dependent types of
-- `toOplax_mapUnit` and `toOplax_mapComp`.
-- The coherence fields unfold the bicategory functor constructor to expose exactly the
-- chosen comparison cells (the inverses for toOplax, the forward cells for ofOplax).
-- LooseBicat projection lemmas then identify its coherence equations with the cell equations.
@[expose] def toOplax (F : PseudoDoubleFunctor D E) : OplaxDoubleFunctor D E where
  __ := F.toPrelaxDoubleFunctor
  mapUnit a := (F.mapUnit a).inv
  mapComp m n := (F.mapComp m n).inv
  mapUnit_naturality f := GlobularIso.inv_naturality (F.mapUnit _) (F.mapUnit _) _ _ (by simp)
  mapComp_naturality α β := GlobularIso.inv_naturality (F.mapComp _ _) (F.mapComp _ _) _ _ (by simp)
  mapComp_assoc {a b c d} m n p := by
    have h := F.toPseudofunctor.toOplax.map₂_associator
      (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩) m n p
    dsimp only [Pseudofunctor.toOplax, toPseudofunctor, Pseudofunctor.mkOfLax,
      toLax, LaxDoubleFunctor.toLaxFunctor, PrelaxDoubleFunctor.toPrelaxFunctor] at h
    simp only [Iso.symm_hom, GlobularIso.toIso_inv, LooseBicat.associator_hom,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def] at h
    exact h
  mapUnit_left {a b} m := by
    have h := (F.toPseudofunctor.toOplax.map₂_leftUnitor
      (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) m).symm
    dsimp only [Pseudofunctor.toOplax, toPseudofunctor, Pseudofunctor.mkOfLax,
      toLax, LaxDoubleFunctor.toLaxFunctor, PrelaxDoubleFunctor.toPrelaxFunctor] at h
    simp only [Iso.symm_hom, GlobularIso.toIso_inv, LooseBicat.leftUnitor_hom,
      LooseBicat.whiskerRight_def] at h
    exact h
  mapUnit_right {a b} m := by
    have h := (F.toPseudofunctor.toOplax.map₂_rightUnitor
      (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) m).symm
    dsimp only [Pseudofunctor.toOplax, toPseudofunctor, Pseudofunctor.mkOfLax,
      toLax, LaxDoubleFunctor.toLaxFunctor, PrelaxDoubleFunctor.toPrelaxFunctor] at h
    simp only [Iso.symm_hom, GlobularIso.toIso_inv, LooseBicat.rightUnitor_hom,
      LooseBicat.whiskerLeft_def] at h
    exact h

@[simp]
theorem toOplax_toPrelaxDoubleFunctor (F : PseudoDoubleFunctor D E) :
    F.toOplax.toPrelaxDoubleFunctor = F.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem toOplax_mapUnit (F : PseudoDoubleFunctor D E) (a : D) :
    F.toOplax.mapUnit a = (F.mapUnit a).inv := (rfl)

@[simp]
theorem toOplax_mapComp (F : PseudoDoubleFunctor D E) {a b c : D} (m : Loose a b) (n : Loose b c) :
    F.toOplax.mapComp m n = (F.mapComp m n).inv := (rfl)

/-- Left-composing the lax and oplax unit comparison transformations gives `𝟙`. -/
@[simp, reassoc]
theorem toLax_mapUnitNatTrans_comp_toOplax (F : PseudoDoubleFunctor D E) :
    F.toLax.mapUnitNatTrans ≫ F.toOplax.mapUnitNatTrans =
      𝟙 (F.toFunctor ⋙ PseudoDoubleCategory.unit E) := by
  apply NatTrans.ext
  funext a
  dsimp only [NatTrans.comp_app, NatTrans.id_app, toLax, toOplax]
  rw [LaxDoubleFunctor.mapUnitNatTrans_app, OplaxDoubleFunctor.mapUnitNatTrans_app]
  refine LooseArrow.Hom.ext' (Category.id_comp _) (Category.id_comp _) ?_
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (Iso.hom_inv_id _)
    (Iso.hom_inv_id _)).trans (heq_of_eq (F.mapUnit a).hom_inv_id)

/-- Left-composing the oplax and lax unit comparison transformations gives `𝟙`. -/
@[simp, reassoc]
theorem toOplax_mapUnitNatTrans_comp_toLax (F : PseudoDoubleFunctor D E) :
    F.toOplax.mapUnitNatTrans ≫ F.toLax.mapUnitNatTrans =
      𝟙 (PseudoDoubleCategory.unit D ⋙ F.mapLooseArrow) := by
  apply NatTrans.ext
  funext a
  dsimp only [NatTrans.comp_app, NatTrans.id_app, toLax, toOplax]
  rw [OplaxDoubleFunctor.mapUnitNatTrans_app, LaxDoubleFunctor.mapUnitNatTrans_app]
  refine LooseArrow.Hom.ext' (Category.id_comp _) (Category.id_comp _) ?_
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (Iso.inv_hom_id _)
    (Iso.inv_hom_id _)).trans (heq_of_eq (F.mapUnit a).inv_hom_id)

/-- Left-composing the lax and oplax composition comparison transformations gives `𝟙`. -/
@[simp, reassoc]
theorem toLax_mapCompNatTrans_comp_toOplax (F : PseudoDoubleFunctor D E) :
    F.toLax.mapCompNatTrans ≫ F.toOplax.mapCompNatTrans =
      𝟙 (F.mapComposablePair ⋙ PseudoDoubleCategory.hcompFunctor E) := by
  apply NatTrans.ext
  funext X
  dsimp only [NatTrans.comp_app, NatTrans.id_app, toLax, toOplax]
  rw [LaxDoubleFunctor.mapCompNatTrans_app, OplaxDoubleFunctor.mapCompNatTrans_app]
  refine LooseArrow.Hom.ext' (Category.id_comp _) (Category.id_comp _) ?_
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (Iso.hom_inv_id _)
    (Iso.hom_inv_id _)).trans (heq_of_eq (F.mapComp X.fstLoose X.sndLoose).hom_inv_id)

/-- Left-composing the oplax and lax composition comparison transformations gives `𝟙`. -/
@[simp, reassoc]
theorem toOplax_mapCompNatTrans_comp_toLax (F : PseudoDoubleFunctor D E) :
    F.toOplax.mapCompNatTrans ≫ F.toLax.mapCompNatTrans =
      𝟙 (PseudoDoubleCategory.hcompFunctor D ⋙ F.mapLooseArrow) := by
  apply NatTrans.ext
  funext X
  dsimp only [NatTrans.comp_app, NatTrans.id_app, toLax, toOplax]
  rw [OplaxDoubleFunctor.mapCompNatTrans_app, LaxDoubleFunctor.mapCompNatTrans_app]
  refine LooseArrow.Hom.ext' (Category.id_comp _) (Category.id_comp _) ?_
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (Iso.inv_hom_id _)
    (Iso.inv_hom_id _)).trans (heq_of_eq (F.mapComp X.fstLoose X.sndLoose).inv_hom_id)

/-- The unit comparison of a pseudo double functor as a natural isomorphism
`F.toFunctor ⋙ unit E ≅ unit D ⋙ F.mapLooseArrow`, with forward morphism
`F.toLax.mapUnitNatTrans` and inverse `F.toOplax.mapUnitNatTrans`. -/
def mapUnitNatIso (F : PseudoDoubleFunctor D E) :
    F.toFunctor ⋙ PseudoDoubleCategory.unit E ≅
      PseudoDoubleCategory.unit D ⋙ F.mapLooseArrow where
  hom := F.toLax.mapUnitNatTrans
  inv := F.toOplax.mapUnitNatTrans
  hom_inv_id := F.toLax_mapUnitNatTrans_comp_toOplax
  inv_hom_id := F.toOplax_mapUnitNatTrans_comp_toLax

@[simp]
theorem mapUnitNatIso_hom (F : PseudoDoubleFunctor D E) :
    F.mapUnitNatIso.hom = F.toLax.mapUnitNatTrans := (rfl)

@[simp]
theorem mapUnitNatIso_inv (F : PseudoDoubleFunctor D E) :
    F.mapUnitNatIso.inv = F.toOplax.mapUnitNatTrans := (rfl)

/-- The composition comparison of a pseudo double functor as a natural isomorphism
`F.mapComposablePair ⋙ hcompFunctor E ≅ hcompFunctor D ⋙ F.mapLooseArrow`, with forward
morphism `F.toLax.mapCompNatTrans` and inverse `F.toOplax.mapCompNatTrans`. -/
def mapCompNatIso (F : PseudoDoubleFunctor D E) :
    F.mapComposablePair ⋙ PseudoDoubleCategory.hcompFunctor E ≅
      PseudoDoubleCategory.hcompFunctor D ⋙ F.mapLooseArrow where
  hom := F.toLax.mapCompNatTrans
  inv := F.toOplax.mapCompNatTrans
  hom_inv_id := F.toLax_mapCompNatTrans_comp_toOplax
  inv_hom_id := F.toOplax_mapCompNatTrans_comp_toLax

@[simp]
theorem mapCompNatIso_hom (F : PseudoDoubleFunctor D E) :
    F.mapCompNatIso.hom = F.toLax.mapCompNatTrans := (rfl)

@[simp]
theorem mapCompNatIso_inv (F : PseudoDoubleFunctor D E) :
    F.mapCompNatIso.inv = F.toOplax.mapCompNatTrans := (rfl)

-- The oplax comparisons are the forward maps of the pseudofunctor comparisons.
@[simp]
theorem toPseudofunctor_toOplax (F : PseudoDoubleFunctor D E) :
    F.toPseudofunctor.toOplax = F.toOplax.toOplaxFunctor :=
  OplaxFunctor.hext rfl
    (fun a ↦ heq_of_eq (by
      rw [Pseudofunctor.toOplax_mapId, toPseudofunctor_mapId_hom,
        OplaxDoubleFunctor.toOplaxFunctor_mapId, toOplax_mapUnit]))
    (fun m n ↦ heq_of_eq (by
      rw [Pseudofunctor.toOplax_mapComp, toPseudofunctor_mapComp_hom,
        OplaxDoubleFunctor.toOplaxFunctor_mapComp, toOplax_mapComp]))

instance isNormal_toOplax (F : PseudoDoubleFunctor D E) : F.toOplax.IsNormal where
  isIsoCell_mapUnit a := by simpa [toOplax] using (F.mapUnit a).symm.isIsoCell

/-- The unit-comparison globular isomorphism of `F.toOplax` is `(F.mapUnit a).symm`. -/
@[simp]
theorem toOplax_mapUnitIso (F : PseudoDoubleFunctor D E) (a : D) :
    F.toOplax.mapUnitIso a = (F.mapUnit a).symm :=
  CellIso.ext_hom (by rw [OplaxDoubleFunctor.mapUnitIso_hom, toOplax_mapUnit, CellIso.symm_hom])

instance isIsoCell_toOplax_mapComp (F : PseudoDoubleFunctor D E)
    {a b c : D} (m : Loose a b) (n : Loose b c) : IsIsoCell (F.toOplax.mapComp m n) :=
  by simpa [toOplax] using (F.mapComp m n).symm.isIsoCell

/-- Two pseudo double functors with equal underlying lax double functors are equal. -/
theorem ext_toLax {F G : PseudoDoubleFunctor D E} (h : F.toLax = G.toLax) : F = G := by
  have hu₀ : ∀ a : D, HEq (F.mapUnit a).hom (G.mapUnit a).hom := fun a =>
    congr_arg_heq (fun K : LaxDoubleFunctor D E => K.mapUnit a) h
  have hc₀ : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
      HEq (F.mapComp m n).hom (G.mapComp m n).hom := fun m n =>
    congr_arg_heq (fun K : LaxDoubleFunctor D E => K.mapComp m n) h
  cases F with | mk Fpre Fu Fc _ _ _ _ _ =>
  cases G with | mk Gpre Gu Gc _ _ _ _ _ =>
  have hpre : Fpre = Gpre := congrArg LaxDoubleFunctor.toPrelaxDoubleFunctor h
  subst hpre
  have hu : Fu = Gu := by funext a; exact CellIso.ext_hom (eq_of_heq (hu₀ a))
  subst hu
  have hc : @Fc = @Gc := by funext a b c m n; exact CellIso.ext_hom (eq_of_heq (hc₀ m n))
  subst hc
  rfl

/-- Two pseudo double functors with equal underlying oplax double functors are equal. -/
theorem ext_toOplax {F G : PseudoDoubleFunctor D E} (h : F.toOplax = G.toOplax) : F = G := by
  have hu₀ : ∀ a : D, HEq (F.mapUnit a).inv (G.mapUnit a).inv := fun a =>
    congr_arg_heq (fun K : OplaxDoubleFunctor D E => K.mapUnit a) h
  have hc₀ : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
      HEq (F.mapComp m n).inv (G.mapComp m n).inv := fun m n =>
    congr_arg_heq (fun K : OplaxDoubleFunctor D E => K.mapComp m n) h
  cases F with | mk Fpre Fu Fc _ _ _ _ _ =>
  cases G with | mk Gpre Gu Gc _ _ _ _ _ =>
  have hpre : Fpre = Gpre := congrArg OplaxDoubleFunctor.toPrelaxDoubleFunctor h
  subst hpre
  have hu : Fu = Gu := by funext a; exact CellIso.ext_inv (eq_of_heq (hu₀ a))
  subst hu
  have hc : @Fc = @Gc := by funext a b c m n; exact CellIso.ext_inv (eq_of_heq (hc₀ m n))
  subst hc
  rfl

/-- Heterogeneous extensionality for pseudo double functors. -/
theorem hext {F G : PseudoDoubleFunctor D E}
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

/-- Upgrade a lax double functor whose unit and composition comparison cells are invertible to a
pseudo double functor. -/
-- Exposed so `(ofLax F).obj` and `(ofLax F).mapLoose` reduce in the dependent types of
-- `ofLax_mapUnit` and `ofLax_mapComp`.
@[expose] noncomputable def ofLax (F : LaxDoubleFunctor D E) [F.IsNormal]
    [∀ {a b c : D} (m : Loose a b) (n : Loose b c), IsIsoCell (F.mapComp m n)] :
    PseudoDoubleFunctor D E where
  __ := F.toPrelaxDoubleFunctor
  mapUnit a := F.mapUnitIso a
  mapComp m n := IsIsoCell.toGlobularIso (F.mapComp m n)
  mapUnit_naturality f := by simp
  mapComp_naturality α β := by simp
  mapComp_assoc m n p := by simpa using F.mapComp_assoc m n p
  mapUnit_left m := by simpa using F.mapUnit_left m
  mapUnit_right m := by simpa using F.mapUnit_right m

@[simp]
theorem ofLax_toPrelaxDoubleFunctor (F : LaxDoubleFunctor D E) [F.IsNormal]
    [∀ {a b c : D} (m : Loose a b) (n : Loose b c), IsIsoCell (F.mapComp m n)] :
    (ofLax F).toPrelaxDoubleFunctor = F.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem ofLax_mapUnit (F : LaxDoubleFunctor D E) [F.IsNormal]
    [∀ {a b c : D} (m : Loose a b) (n : Loose b c), IsIsoCell (F.mapComp m n)] (a : D) :
    (ofLax F).mapUnit a = F.mapUnitIso a := (rfl)

@[simp]
theorem ofLax_mapComp (F : LaxDoubleFunctor D E) [F.IsNormal]
    [∀ {a b c : D} (m : Loose a b) (n : Loose b c), IsIsoCell (F.mapComp m n)]
    {a b c : D} (m : Loose a b) (n : Loose b c) :
    (ofLax F).mapComp m n = IsIsoCell.toGlobularIso (F.mapComp m n) := (rfl)

@[simp]
theorem toLax_ofLax (F : LaxDoubleFunctor D E) [F.IsNormal]
    [∀ {a b c : D} (m : Loose a b) (n : Loose b c), IsIsoCell (F.mapComp m n)] :
    (ofLax F).toLax = F :=
  LaxDoubleFunctor.hext rfl
    (fun a => heq_of_eq (F.mapUnitIso_hom a))
    (fun m n => heq_of_eq (IsIsoCell.toGlobularIso_hom (F.mapComp m n)))

@[simp]
theorem ofLax_toLax (F : PseudoDoubleFunctor D E) :
    ofLax F.toLax = F :=
  ext_toLax (toLax_ofLax F.toLax)

-- Identify the comparison cells using the projections of the underlying oplax functor.
private noncomputable def ofOplaxPseudofunctor (F : OplaxDoubleFunctor D E) [F.IsNormal]
    [∀ {a b c : D} (m : Loose a b) (n : Loose b c), IsIsoCell (F.mapComp m n)] :
    LooseBicat D ⥤ᵖ LooseBicat E :=
  Pseudofunctor.mkOfOplax F.toOplaxFunctor
    { mapIdIso := fun a => (F.mapUnitIso a.obj).toIso
      mapCompIso := fun m n => (IsIsoCell.toGlobularIso (F.mapComp m n)).toIso
      mapIdIso_hom := by
        intro a
        rw [GlobularIso.toIso_hom, OplaxDoubleFunctor.mapUnitIso_hom]
        exact (F.toOplaxFunctor_mapId a).symm
      mapCompIso_hom := fun m n ↦ by
        rw [GlobularIso.toIso_hom, IsIsoCell.toGlobularIso_hom]
        exact (F.toOplaxFunctor_mapComp m n).symm }

/-- Upgrade an oplax double functor whose unit and composition comparison cells are invertible to a
pseudo double functor. -/
-- Exposed so `(ofOplax F).obj` and `(ofOplax F).mapLoose` reduce in the dependent types of
-- `ofOplax_mapUnit` and `ofOplax_mapComp`.
-- The coherence fields unfold the bicategory functor constructor to expose exactly the
-- chosen comparison cells (the inverses for toOplax, the forward cells for ofOplax).
-- LooseBicat projection lemmas then identify its coherence equations with the cell equations.
@[expose] noncomputable def ofOplax (F : OplaxDoubleFunctor D E) [F.IsNormal]
    [∀ {a b c : D} (m : Loose a b) (n : Loose b c), IsIsoCell (F.mapComp m n)] :
    PseudoDoubleFunctor D E where
  __ := F.toPrelaxDoubleFunctor
  mapUnit a := (F.mapUnitIso a).symm
  mapComp m n := (IsIsoCell.toGlobularIso (F.mapComp m n)).symm
  mapUnit_naturality f := by
    simpa using GlobularIso.inv_naturality (F.mapUnitIso _) (F.mapUnitIso _)
      (F.mapCell (unitCell f)) (unitCell (F.map f)) (by simp)
  mapComp_naturality α β := by
    simpa using GlobularIso.inv_naturality
      (IsIsoCell.toGlobularIso (F.mapComp _ _)) (IsIsoCell.toGlobularIso (F.mapComp _ _))
      (F.mapCell (hcomp α β)) (hcomp (F.mapCell α) (F.mapCell β)) (by simp)
  mapComp_assoc {a b c d} m n p := by
    have h := (ofOplaxPseudofunctor F).toLax.map₂_associator
      (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) (c := ⟨c⟩) (d := ⟨d⟩) m n p
    dsimp only [Pseudofunctor.toLax, ofOplaxPseudofunctor, Pseudofunctor.mkOfOplax,
      OplaxDoubleFunctor.toOplaxFunctor, PrelaxDoubleFunctor.toPrelaxFunctor] at h
    simp only [GlobularIso.toIso_inv, LooseBicat.associator_hom,
      LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def] at h
    simp only [CellIso.symm_hom]
    exact h
  mapUnit_left {a b} m := by
    have h := ((ofOplaxPseudofunctor F).toLax.map₂_leftUnitor_hom
      (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) m).symm
    dsimp only [Pseudofunctor.toLax, ofOplaxPseudofunctor, Pseudofunctor.mkOfOplax,
      OplaxDoubleFunctor.toOplaxFunctor, PrelaxDoubleFunctor.toPrelaxFunctor] at h
    simp only [GlobularIso.toIso_inv, LooseBicat.leftUnitor_hom,
      LooseBicat.whiskerRight_def] at h
    simp only [CellIso.symm_hom]
    exact h
  mapUnit_right {a b} m := by
    have h := ((ofOplaxPseudofunctor F).toLax.map₂_rightUnitor_hom
      (a := (⟨a⟩ : LooseBicat D)) (b := ⟨b⟩) m).symm
    dsimp only [Pseudofunctor.toLax, ofOplaxPseudofunctor, Pseudofunctor.mkOfOplax,
      OplaxDoubleFunctor.toOplaxFunctor, PrelaxDoubleFunctor.toPrelaxFunctor] at h
    simp only [GlobularIso.toIso_inv, LooseBicat.rightUnitor_hom,
      LooseBicat.whiskerLeft_def] at h
    simp only [CellIso.symm_hom]
    exact h

@[simp]
theorem ofOplax_toPrelaxDoubleFunctor (F : OplaxDoubleFunctor D E) [F.IsNormal]
    [∀ {a b c : D} (m : Loose a b) (n : Loose b c), IsIsoCell (F.mapComp m n)] :
    (ofOplax F).toPrelaxDoubleFunctor = F.toPrelaxDoubleFunctor := (rfl)

@[simp]
theorem ofOplax_mapUnit (F : OplaxDoubleFunctor D E) [F.IsNormal]
    [∀ {a b c : D} (m : Loose a b) (n : Loose b c), IsIsoCell (F.mapComp m n)] (a : D) :
    (ofOplax F).mapUnit a = (F.mapUnitIso a).symm := (rfl)

@[simp]
theorem ofOplax_mapComp (F : OplaxDoubleFunctor D E) [F.IsNormal]
    [∀ {a b c : D} (m : Loose a b) (n : Loose b c), IsIsoCell (F.mapComp m n)]
    {a b c : D} (m : Loose a b) (n : Loose b c) :
    (ofOplax F).mapComp m n = (IsIsoCell.toGlobularIso (F.mapComp m n)).symm := (rfl)

@[simp]
theorem toOplax_ofOplax (F : OplaxDoubleFunctor D E) [F.IsNormal]
    [∀ {a b c : D} (m : Loose a b) (n : Loose b c), IsIsoCell (F.mapComp m n)] :
    (ofOplax F).toOplax = F :=
  OplaxDoubleFunctor.hext rfl
    (fun a ↦ heq_of_eq (by
      rw [toOplax_mapUnit, ofOplax_mapUnit, CellIso.symm_inv, OplaxDoubleFunctor.mapUnitIso_hom]))
    (fun m n ↦ heq_of_eq (by
      rw [toOplax_mapComp, ofOplax_mapComp, CellIso.symm_inv, IsIsoCell.toGlobularIso_hom]))

@[simp]
theorem ofOplax_toOplax (F : PseudoDoubleFunctor D E) :
    ofOplax F.toOplax = F :=
  ext_toOplax (toOplax_ofOplax F.toOplax)

theorem ofLax_eq_ofOplax (F : PseudoDoubleFunctor D E) :
    ofLax F.toLax = ofOplax F.toOplax := by
  rw [ofLax_toLax, ofOplax_toOplax]

variable (D) in
/-- The identity pseudo double functor. -/
-- Exposed so `(id D).obj` and `(id D).mapLoose` reduce in the dependent types of
-- `id_mapUnit` and `id_mapComp`.
@[expose] def id : PseudoDoubleFunctor D D where
  __ := PrelaxDoubleFunctor.id D
  mapUnit a := CellIso.refl (looseId a)
  mapComp m n := CellIso.refl (m ⊙ n)
  mapUnit_naturality f := by
    simpa [LaxDoubleFunctor.id] using (LaxDoubleFunctor.id D).mapUnit_naturality f
  mapComp_naturality α β := by
    simpa [LaxDoubleFunctor.id] using (LaxDoubleFunctor.id D).mapComp_naturality α β
  mapComp_assoc m n p := by
    simpa [LaxDoubleFunctor.id] using (LaxDoubleFunctor.id D).mapComp_assoc m n p
  mapUnit_left m := by
    simpa [LaxDoubleFunctor.id] using (LaxDoubleFunctor.id D).mapUnit_left m
  mapUnit_right m := by
    simpa [LaxDoubleFunctor.id] using (LaxDoubleFunctor.id D).mapUnit_right m

@[simp]
theorem id_toPrelaxDoubleFunctor : (id D).toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id D := (rfl)

@[simp]
theorem id_mapUnit (a : D) : (id D).mapUnit a = CellIso.refl (looseId a) := (rfl)

@[simp]
theorem id_mapComp {a b c : D} (m : Loose a b) (n : Loose b c) :
    (id D).mapComp m n = CellIso.refl (m ⊙ n) := (rfl)

@[simp]
theorem id_toLax : (id D).toLax = LaxDoubleFunctor.id D :=
  LaxDoubleFunctor.hext rfl
    (fun a ↦ heq_of_eq (by
      rw [toLax_mapUnit, id_mapUnit, CellIso.refl_hom, LaxDoubleFunctor.id_mapUnit]))
    (fun m n ↦ heq_of_eq (by
      rw [toLax_mapComp, id_mapComp, CellIso.refl_hom, LaxDoubleFunctor.id_mapComp]))

@[simp]
theorem id_toOplax : (id D).toOplax = OplaxDoubleFunctor.id D :=
  OplaxDoubleFunctor.hext rfl
    (fun a ↦ heq_of_eq (by
      rw [toOplax_mapUnit, id_mapUnit, CellIso.refl_inv, OplaxDoubleFunctor.id_mapUnit]))
    (fun m n ↦ heq_of_eq (by
      rw [toOplax_mapComp, id_mapComp, CellIso.refl_inv, OplaxDoubleFunctor.id_mapComp]))

/-- The unit comparison natural isomorphism of `PseudoDoubleFunctor.id D` is `Iso.refl`. -/
@[simp]
theorem id_mapUnitNatIso :
    (id D).mapUnitNatIso = Iso.refl (PseudoDoubleCategory.unit D) :=
  Iso.ext <| eq_of_heq ((congr_arg_heq LaxDoubleFunctor.mapUnitNatTrans (id_toLax (D := D))).trans
    (heq_of_eq (LaxDoubleFunctor.id_mapUnitNatTrans (D := D))))

/-- The composition comparison natural isomorphism of `PseudoDoubleFunctor.id D` is
`Iso.refl`. -/
@[simp]
theorem id_mapCompNatIso :
    (id D).mapCompNatIso = Iso.refl (PseudoDoubleCategory.hcompFunctor D) :=
  Iso.ext <| eq_of_heq ((congr_arg_heq LaxDoubleFunctor.mapCompNatTrans (id_toLax (D := D))).trans
    (heq_of_eq (LaxDoubleFunctor.id_mapCompNatTrans (D := D))))

@[simp]
theorem id_toPseudofunctor : (id D).toPseudofunctor = Pseudofunctor.id (LooseBicat D) := by
  apply Pseudofunctor.ext_toLax
  simp only [toPseudofunctor_toLax, id_toLax, LaxDoubleFunctor.id_toLaxFunctor,
    Pseudofunctor.id_toLax]

/-- Composition of pseudo double functors. -/
-- Exposed so `(F.comp G).obj` and `(F.comp G).mapLoose` reduce in the dependent types of
-- `comp_mapUnit` and `comp_mapComp`.
-- In the coherence fields, unfolding CellIso.trans exposes the globular composites of homs;
-- unfolding lax composition supplies their already-proved coherence equations.
@[expose] def comp (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K) :
    PseudoDoubleFunctor D K where
  __ := F.toPrelaxDoubleFunctor.comp G.toPrelaxDoubleFunctor
  mapUnit a := (G.mapUnit (F.obj a)).trans (G.mapGlobularIso (F.mapUnit a))
    (e₁'' := Iso.refl (G.obj (F.obj a))) (e₂'' := Iso.refl (G.obj (F.obj a)))
    (Iso.refl_trans _) (Iso.refl_trans _)
  mapComp {a b c} m n :=
    (G.mapComp (F.mapLoose m) (F.mapLoose n)).trans (G.mapGlobularIso (F.mapComp m n))
      (e₁'' := Iso.refl (G.obj (F.obj a))) (e₂'' := Iso.refl (G.obj (F.obj c)))
      (Iso.refl_trans _) (Iso.refl_trans _)
  mapUnit_naturality f := by
    dsimp only [PrelaxDoubleFunctor.comp, Functor.comp]
    have h := (F.toLax.comp G.toLax).mapUnit_naturality f
    dsimp only [toLax, LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp] at h
    simpa [CellIso.trans_hom, ← Globular.comp_def, PrelaxDoubleFunctor.mapGlobularIso_hom] using h
  mapComp_naturality α β := by
    dsimp only [PrelaxDoubleFunctor.comp, Functor.comp]
    have h := (F.toLax.comp G.toLax).mapComp_naturality α β
    dsimp only [toLax, LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp] at h
    simpa [CellIso.trans_hom, ← Globular.comp_def, PrelaxDoubleFunctor.mapGlobularIso_hom] using h
  mapComp_assoc m n p := by
    dsimp only [PrelaxDoubleFunctor.comp, Functor.comp]
    have h := (F.toLax.comp G.toLax).mapComp_assoc m n p
    dsimp only [toLax, LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp] at h
    simpa [CellIso.trans_hom, ← Globular.comp_def, PrelaxDoubleFunctor.mapGlobularIso_hom] using h
  mapUnit_left m := by
    dsimp only [PrelaxDoubleFunctor.comp, Functor.comp]
    have h := (F.toLax.comp G.toLax).mapUnit_left m
    dsimp only [toLax, LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp] at h
    simpa [CellIso.trans_hom, ← Globular.comp_def, PrelaxDoubleFunctor.mapGlobularIso_hom] using h
  mapUnit_right m := by
    dsimp only [PrelaxDoubleFunctor.comp, Functor.comp]
    have h := (F.toLax.comp G.toLax).mapUnit_right m
    dsimp only [toLax, LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp] at h
    simpa [CellIso.trans_hom, ← Globular.comp_def, PrelaxDoubleFunctor.mapGlobularIso_hom] using h

@[simp]
theorem comp_toPrelaxDoubleFunctor (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K) :
    (F.comp G).toPrelaxDoubleFunctor = F.toPrelaxDoubleFunctor.comp G.toPrelaxDoubleFunctor :=
  (rfl)

@[simp]
theorem comp_mapUnit (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K) (a : D) :
    (F.comp G).mapUnit a =
      (G.mapUnit (F.obj a)).trans (G.mapGlobularIso (F.mapUnit a))
      (Iso.refl_trans _) (Iso.refl_trans _) :=
  (rfl)

@[simp]
theorem comp_mapComp (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K)
    {a b c : D} (m : Loose a b) (n : Loose b c) :
    (F.comp G).mapComp m n =
      (G.mapComp (F.mapLoose m) (F.mapLoose n)).trans
        (G.mapGlobularIso (F.mapComp m n)) (Iso.refl_trans _) (Iso.refl_trans _) :=
  (rfl)

-- Compute the constructors first to normalize the dependent endpoints, then use the
-- CellIso projections to identify comparison composition.
@[simp]
theorem comp_toLax (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K) :
    (F.comp G).toLax = F.toLax.comp G.toLax :=
  LaxDoubleFunctor.hext rfl
    (fun _ ↦ heq_of_eq (by
      dsimp only [toLax, comp, LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp]
      simp only [CellIso.trans_hom, PrelaxDoubleFunctor.mapGlobularIso_hom, Globular.comp_def]))
    (fun _ _ ↦ heq_of_eq (by
      dsimp only [toLax, comp, LaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp]
      simp only [CellIso.trans_hom, PrelaxDoubleFunctor.mapGlobularIso_hom, Globular.comp_def]))

@[simp]
theorem comp_toOplax (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K) :
    (F.comp G).toOplax = F.toOplax.comp G.toOplax :=
  OplaxDoubleFunctor.hext rfl
    (fun _ ↦ heq_of_eq (by
      dsimp only [toOplax, comp, OplaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp]
      simp only [CellIso.trans_inv, PrelaxDoubleFunctor.mapGlobularIso_inv, Globular.comp_def]))
    (fun _ _ ↦ heq_of_eq (by
      dsimp only [toOplax, comp, OplaxDoubleFunctor.comp, PrelaxDoubleFunctor.comp, Functor.comp]
      simp only [CellIso.trans_inv, PrelaxDoubleFunctor.mapGlobularIso_inv, Globular.comp_def]))

/-- The unit comparison natural isomorphism of a composite pseudo double functor factors via
whiskering of the constituent unit comparison natural isomorphisms. -/
@[simp]
theorem comp_mapUnitNatIso (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K) :
    (F.comp G).mapUnitNatIso =
      Functor.isoWhiskerLeft F.toFunctor G.mapUnitNatIso ≪≫
        Functor.isoWhiskerRight F.mapUnitNatIso G.mapLooseArrow :=
  Iso.ext <| eq_of_heq ((congr_arg_heq LaxDoubleFunctor.mapUnitNatTrans (comp_toLax F G)).trans
    (heq_of_eq (LaxDoubleFunctor.comp_mapUnitNatTrans F.toLax G.toLax)))

/-- The composition comparison natural isomorphism of a composite pseudo double functor
factors via whiskering of the constituent composition comparison natural isomorphisms. -/
@[simp]
theorem comp_mapCompNatIso (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K) :
    (F.comp G).mapCompNatIso =
      Functor.isoWhiskerLeft F.mapComposablePair G.mapCompNatIso ≪≫
        Functor.isoWhiskerRight F.mapCompNatIso G.mapLooseArrow :=
  Iso.ext <| eq_of_heq ((congr_arg_heq LaxDoubleFunctor.mapCompNatTrans (comp_toLax F G)).trans
    (heq_of_eq (LaxDoubleFunctor.comp_mapCompNatTrans F.toLax G.toLax)))

@[simp]
theorem comp_toPseudofunctor (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K) :
    (F.comp G).toPseudofunctor = F.toPseudofunctor.comp G.toPseudofunctor := by
  apply Pseudofunctor.ext_toLax
  simp only [toPseudofunctor_toLax, comp_toLax, Pseudofunctor.comp_toLax,
    LaxDoubleFunctor.comp_toLaxFunctor]

@[simp]
theorem id_comp (F : PseudoDoubleFunctor D E) : (id D).comp F = F :=
  ext_toLax (by simp)

@[simp]
theorem comp_id (F : PseudoDoubleFunctor D E) : F.comp (id E) = F :=
  ext_toLax (by simp)

theorem comp_assoc (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K)
    (H : PseudoDoubleFunctor K L) : (F.comp G).comp H = F.comp (G.comp H) :=
  ext_toLax (by simp [LaxDoubleFunctor.comp_assoc])


end

end PseudoDoubleFunctor

/-! ### Strict pseudo double functors -/

/-- A strict pseudo double functor between pseudo double categories: a pseudo double functor
preserving loose identities and loose composition strictly, with `mapUnit` and `mapComp` equal to
`GlobularIso.eqToIso`. -/
structure StrictPseudoDoubleFunctor
    (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    (E : Type u₂) [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
    extends PseudoDoubleFunctor D E where
  /-- Strict preservation of loose identities. -/
  mapLoose_id : ∀ a : D, mapLoose (looseId a) = looseId (obj a)
  /-- Strict preservation of loose composition. -/
  mapLoose_comp : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
    mapLoose (m ⊙ n) = mapLoose m ⊙ mapLoose n
  /-- `mapUnit` is induced by `mapLoose_id`. -/
  mapUnit_eq_eqToIso : ∀ a : D, mapUnit a = GlobularIso.eqToIso (mapLoose_id a).symm
  /-- `mapComp` is induced by `mapLoose_comp`. -/
  mapComp_eq_eqToIso : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
    mapComp m n = GlobularIso.eqToIso (mapLoose_comp m n).symm

namespace StrictPseudoDoubleFunctor

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  {L : Type u₄} [Category.{v₄} L] [PseudoDoubleCategory.{u₄, v₄, w₄, x₄} L]

/-- Two strict pseudo double functors with equal underlying pseudo double functors are equal. -/
theorem ext_toPseudo {F G : StrictPseudoDoubleFunctor D E}
    (h : F.toPseudoDoubleFunctor = G.toPseudoDoubleFunctor) : F = G := by
  cases F with | mk Fp _ _ _ _ =>
  cases G with | mk Gp _ _ _ _ =>
  dsimp only at h
  subst h
  rfl

/-- Strict pseudo double functors are determined by their underlying prelax double functors. -/
@[ext]
theorem ext_toPrelax {F G : StrictPseudoDoubleFunctor D E}
    (h : F.toPrelaxDoubleFunctor = G.toPrelaxDoubleFunctor) : F = G := by
  rcases F with ⟨⟨Fpre, Fu, Fc, _, _, _, _, _⟩, Fli, Flc, Fui, Fci⟩
  rcases G with ⟨⟨Gpre, Gu, Gc, _, _, _, _, _⟩, Gli, Glc, Gui, Gci⟩
  dsimp only at h
  subst h
  have hu : Fu = Gu := by
    funext a
    exact (Fui a).trans (Gui a).symm
  subst hu
  have hc : @Fc = @Gc := by
    funext a b c m n
    exact (Fci m n).trans (Gci m n).symm
  subst hc
  rfl

/-- A strict pseudo double functor sends unit cells to unit cells, up to the equalities
`mapLoose_id` of their loose boundaries. -/
theorem mapCell_unitCell_heq (F : StrictPseudoDoubleFunctor D E) {a c : D} (f : a ⟶ c) :
    F.mapCell (unitCell f) ≍ unitCell (F.map f) := by
  have h := F.mapUnit_naturality f
  rw [F.mapUnit_eq_eqToIso, F.mapUnit_eq_eqToIso, GlobularIso.eqToIso_hom,
    GlobularIso.eqToIso_hom] at h
  exact ((vcomp_eqToHom_eq_eqToHom_vcomp_iff_heq _ _ _ _).1 h).symm

/-- A strict pseudo double functor preserves loose composition of cells, up to the equalities
`mapLoose_comp` of their loose boundaries. -/
theorem mapCell_hcomp_heq (F : StrictPseudoDoubleFunctor D E) {a b c a' b' c' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'} (α : Cell m n f g) (β : Cell m' n' g h) :
    F.mapCell (hcomp α β) ≍ hcomp (F.mapCell α) (F.mapCell β) := by
  have h := F.mapComp_naturality α β
  rw [F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso, GlobularIso.eqToIso_hom,
    GlobularIso.eqToIso_hom] at h
  exact ((vcomp_eqToHom_eq_eqToHom_vcomp_iff_heq _ _ _ _).1 h).symm

variable (D) in
/-- The identity strict pseudo double functor. -/
def id : StrictPseudoDoubleFunctor D D where
  __ := PseudoDoubleFunctor.id D
  mapLoose_id _ := rfl
  mapLoose_comp _ _ := rfl
  mapUnit_eq_eqToIso _ := (GlobularIso.eqToIso_rfl _).symm
  mapComp_eq_eqToIso _ _ := (GlobularIso.eqToIso_rfl _).symm

@[simp]
theorem id_toPseudoDoubleFunctor : (id D).toPseudoDoubleFunctor = PseudoDoubleFunctor.id D := (rfl)

theorem id_toPrelaxDoubleFunctor : (id D).toPrelaxDoubleFunctor = PrelaxDoubleFunctor.id D := (rfl)

/-- Composition of strict pseudo double functors. -/
def comp (F : StrictPseudoDoubleFunctor D E) (G : StrictPseudoDoubleFunctor E K) :
    StrictPseudoDoubleFunctor D K where
  __ := F.toPseudoDoubleFunctor.comp G.toPseudoDoubleFunctor
  mapLoose_id a := by
    dsimp [PseudoDoubleFunctor.comp, PrelaxDoubleFunctor.comp]
    rw [F.mapLoose_id, G.mapLoose_id]
  mapLoose_comp m n := by
    dsimp [PseudoDoubleFunctor.comp, PrelaxDoubleFunctor.comp]
    rw [F.mapLoose_comp, G.mapLoose_comp]
  mapUnit_eq_eqToIso a := by
    dsimp [PseudoDoubleFunctor.comp]
    rw [G.mapUnit_eq_eqToIso, F.mapUnit_eq_eqToIso, PrelaxDoubleFunctor.mapGlobularIso_eqToIso]
    exact GlobularIso.eqToIso_trans _ _
  mapComp_eq_eqToIso m n := by
    dsimp [PseudoDoubleFunctor.comp]
    rw [G.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso, PrelaxDoubleFunctor.mapGlobularIso_eqToIso]
    exact GlobularIso.eqToIso_trans _ _

@[simp]
theorem comp_toPseudoDoubleFunctor (F : StrictPseudoDoubleFunctor D E)
    (G : StrictPseudoDoubleFunctor E K) :
    (F.comp G).toPseudoDoubleFunctor = F.toPseudoDoubleFunctor.comp G.toPseudoDoubleFunctor :=
  (rfl)

theorem comp_toPrelaxDoubleFunctor (F : StrictPseudoDoubleFunctor D E)
    (G : StrictPseudoDoubleFunctor E K) :
    (F.comp G).toPrelaxDoubleFunctor = F.toPrelaxDoubleFunctor.comp G.toPrelaxDoubleFunctor :=
  (rfl)

/-- A strict composite equal to the identity descends to an identity composite of pseudo
double functors. -/
theorem toPseudoDoubleFunctor_comp_eq_id {F : StrictPseudoDoubleFunctor D E}
    {G : StrictPseudoDoubleFunctor E D} (h : F.comp G = id D) :
    F.toPseudoDoubleFunctor.comp G.toPseudoDoubleFunctor = PseudoDoubleFunctor.id D := by
  rw [← comp_toPseudoDoubleFunctor, h, id_toPseudoDoubleFunctor]

/-- A composite strict double functor is the identity if its tight functor and its actions
on loose arrows and cells are those of the identity. -/
theorem comp_eq_id {F : StrictPseudoDoubleFunctor D E} {G : StrictPseudoDoubleFunctor E D}
    (hF : F.toFunctor ⋙ G.toFunctor = 𝟭 D)
    (hloose : ∀ {a b : D} (m : Loose a b), HEq (G.mapLoose (F.mapLoose m)) m)
    (hcell : ∀ {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
      (α : Cell m n f g), HEq (G.mapCell (F.mapCell α)) α) : F.comp G = id D := by
  apply ext_toPrelax
  rw [comp_toPrelaxDoubleFunctor, id_toPrelaxDoubleFunctor]
  exact PrelaxDoubleFunctor.hext hF hloose hcell

@[simp]
theorem id_comp (F : StrictPseudoDoubleFunctor D E) : (id D).comp F = F :=
  ext_toPrelax (PrelaxDoubleFunctor.id_comp _)

@[simp]
theorem comp_id (F : StrictPseudoDoubleFunctor D E) : F.comp (id E) = F :=
  ext_toPrelax (PrelaxDoubleFunctor.comp_id _)

theorem comp_assoc (F : StrictPseudoDoubleFunctor D E) (G : StrictPseudoDoubleFunctor E K)
    (H : StrictPseudoDoubleFunctor K L) : (F.comp G).comp H = F.comp (G.comp H) :=
  ext_toPrelax (PrelaxDoubleFunctor.comp_assoc _ _ _)

/-- The strict pseudofunctor between loose bicategories induced by a strict pseudo
double functor. -/
def toStrictPseudofunctor (F : StrictPseudoDoubleFunctor D E) :
    StrictPseudofunctor (LooseBicat D) (LooseBicat E) where
  __ := F.toPseudoDoubleFunctor.toPseudofunctor
  map_id a := F.mapLoose_id a.obj
  mapId_eq_eqToIso a := by
    rw [PseudoDoubleFunctor.toPseudofunctor_mapId, F.mapUnit_eq_eqToIso,
      GlobularIso.eqToIso_toIso]
    ext
    simp only [Iso.symm_hom, eqToIso.inv]
    -- Identify the StrictPseudofunctor/LooseBicat endpoints and hom-category instance in eqToHom.
    rfl
  map_comp m n := F.mapLoose_comp m n
  mapComp_eq_eqToIso m n := by
    rw [PseudoDoubleFunctor.toPseudofunctor_mapComp, F.mapComp_eq_eqToIso,
      GlobularIso.eqToIso_toIso]
    ext
    simp only [Iso.symm_hom, eqToIso.inv]
    -- Identify the StrictPseudofunctor/LooseBicat endpoints and hom-category instance in eqToHom.
    rfl

@[simp]
theorem toStrictPseudofunctor_toPseudofunctor (F : StrictPseudoDoubleFunctor D E) :
    F.toStrictPseudofunctor.toPseudofunctor = F.toPseudoDoubleFunctor.toPseudofunctor := (rfl)

@[simp]
theorem id_toStrictPseudofunctor :
    (id D).toStrictPseudofunctor = StrictPseudofunctor.id (LooseBicat D) :=
  CategoryTheory.StrictPseudofunctor.ext PrelaxDoubleFunctor.id_toPrelaxFunctor

@[simp]
theorem comp_toStrictPseudofunctor (F : StrictPseudoDoubleFunctor D E)
    (G : StrictPseudoDoubleFunctor E K) :
    (F.comp G).toStrictPseudofunctor = F.toStrictPseudofunctor.comp G.toStrictPseudofunctor :=
  CategoryTheory.StrictPseudofunctor.ext
    (PrelaxDoubleFunctor.comp_toPrelaxFunctor F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)

end

end StrictPseudoDoubleFunctor

/-! ### Strict pseudo double isomorphisms -/

/-- A strict isomorphism of pseudo double categories: a pair of mutually inverse strict pseudo
double functors. -/
@[ext]
structure PseudoDoubleIso
    (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
    (E : Type u₂) [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E] where
  /-- The forward strict pseudo double functor. -/
  hom : StrictPseudoDoubleFunctor D E
  /-- The inverse strict pseudo double functor. -/
  inv : StrictPseudoDoubleFunctor E D
  /-- Left inverse law. -/
  hom_inv_id : hom.comp inv = StrictPseudoDoubleFunctor.id D
  /-- Right inverse law. -/
  inv_hom_id : inv.comp hom = StrictPseudoDoubleFunctor.id E

namespace PseudoDoubleIso

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  {L : Type u₄} [Category.{v₄} L] [PseudoDoubleCategory.{u₄, v₄, w₄, x₄} L]

/-- Two strict pseudo double isomorphisms with equal forward functors are equal. -/
theorem ext_hom {e₁ e₂ : PseudoDoubleIso D E} (h : e₁.hom = e₂.hom) : e₁ = e₂ := by
  refine PseudoDoubleIso.ext h ?_
  calc e₁.inv
      = (StrictPseudoDoubleFunctor.id E).comp e₁.inv :=
        (StrictPseudoDoubleFunctor.id_comp _).symm
    _ = (e₂.inv.comp e₂.hom).comp e₁.inv := by rw [e₂.inv_hom_id]
    _ = e₂.inv.comp (e₂.hom.comp e₁.inv) := StrictPseudoDoubleFunctor.comp_assoc _ _ _
    _ = e₂.inv.comp (e₁.hom.comp e₁.inv) := by rw [h]
    _ = e₂.inv.comp (StrictPseudoDoubleFunctor.id D) := by rw [e₁.hom_inv_id]
    _ = e₂.inv := StrictPseudoDoubleFunctor.comp_id _

/-- Two strict pseudo double isomorphisms with equal inverse functors are equal. -/
theorem ext_inv {e₁ e₂ : PseudoDoubleIso D E} (h : e₁.inv = e₂.inv) : e₁ = e₂ := by
  refine PseudoDoubleIso.ext ?_ h
  calc e₁.hom
      = e₁.hom.comp (StrictPseudoDoubleFunctor.id E) :=
        (StrictPseudoDoubleFunctor.comp_id _).symm
    _ = e₁.hom.comp (e₂.inv.comp e₂.hom) := by rw [e₂.inv_hom_id]
    _ = (e₁.hom.comp e₂.inv).comp e₂.hom := (StrictPseudoDoubleFunctor.comp_assoc _ _ _).symm
    _ = (e₁.hom.comp e₁.inv).comp e₂.hom := by rw [h]
    _ = (StrictPseudoDoubleFunctor.id D).comp e₂.hom := by rw [e₁.hom_inv_id]
    _ = e₂.hom := StrictPseudoDoubleFunctor.id_comp _

variable (D) in
/-- The identity pseudo double isomorphism. -/
def refl : PseudoDoubleIso D D where
  hom := StrictPseudoDoubleFunctor.id D
  inv := StrictPseudoDoubleFunctor.id D
  hom_inv_id := StrictPseudoDoubleFunctor.id_comp _
  inv_hom_id := StrictPseudoDoubleFunctor.id_comp _

/-- The inverse of a pseudo double isomorphism. -/
@[symm]
def symm (e : PseudoDoubleIso D E) : PseudoDoubleIso E D where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

/-- Composition of pseudo double isomorphisms. -/
@[trans]
def trans (e : PseudoDoubleIso D E) (e' : PseudoDoubleIso E K) : PseudoDoubleIso D K where
  hom := e.hom.comp e'.hom
  inv := e'.inv.comp e.inv
  hom_inv_id := by
    rw [StrictPseudoDoubleFunctor.comp_assoc, ← StrictPseudoDoubleFunctor.comp_assoc e'.hom,
      e'.hom_inv_id, StrictPseudoDoubleFunctor.id_comp, e.hom_inv_id]
  inv_hom_id := by
    rw [StrictPseudoDoubleFunctor.comp_assoc, ← StrictPseudoDoubleFunctor.comp_assoc e.inv,
      e.inv_hom_id, StrictPseudoDoubleFunctor.id_comp, e'.inv_hom_id]

@[simp]
theorem refl_hom : (refl D).hom = StrictPseudoDoubleFunctor.id D := (rfl)

@[simp]
theorem refl_inv : (refl D).inv = StrictPseudoDoubleFunctor.id D := (rfl)

@[simp]
theorem symm_hom (e : PseudoDoubleIso D E) : e.symm.hom = e.inv := (rfl)

@[simp]
theorem symm_inv (e : PseudoDoubleIso D E) : e.symm.inv = e.hom := (rfl)

@[simp]
theorem trans_hom (e : PseudoDoubleIso D E) (e' : PseudoDoubleIso E K) :
    (e.trans e').hom = e.hom.comp e'.hom := (rfl)

@[simp]
theorem trans_inv (e : PseudoDoubleIso D E) (e' : PseudoDoubleIso E K) :
    (e.trans e').inv = e'.inv.comp e.inv := (rfl)

@[simp]
theorem symm_symm (e : PseudoDoubleIso D E) : e.symm.symm = e := (rfl)

@[simp]
theorem refl_trans (e : PseudoDoubleIso D E) : (refl D).trans e = e :=
  ext_hom (StrictPseudoDoubleFunctor.id_comp _)

@[simp]
theorem trans_refl (e : PseudoDoubleIso D E) : e.trans (refl E) = e :=
  ext_hom (StrictPseudoDoubleFunctor.comp_id _)

theorem trans_assoc (e₁ : PseudoDoubleIso D E) (e₂ : PseudoDoubleIso E K)
    (e₃ : PseudoDoubleIso K L) : (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) :=
  ext_hom (StrictPseudoDoubleFunctor.comp_assoc _ _ _)

@[simp]
theorem self_trans_symm (e : PseudoDoubleIso D E) : e.trans e.symm = refl D :=
  ext_hom e.hom_inv_id

@[simp]
theorem symm_trans_self (e : PseudoDoubleIso D E) : e.symm.trans e = refl E :=
  ext_hom e.inv_hom_id

@[simp]
theorem symm_refl : (refl D).symm = refl D := (rfl)

@[simp]
theorem symm_trans (e : PseudoDoubleIso D E) (e' : PseudoDoubleIso E K) :
    (e.trans e').symm = e'.symm.trans e.symm := (rfl)

@[simp]
theorem hom_inv_toFunctor (e : PseudoDoubleIso D E) :
    e.hom.toFunctor ⋙ e.inv.toFunctor = Functor.id D := by
  simpa [PseudoDoubleFunctor.id_toPrelaxDoubleFunctor,
    PseudoDoubleFunctor.comp_toPrelaxDoubleFunctor] using
    congrArg (fun F : StrictPseudoDoubleFunctor D D => F.toFunctor) e.hom_inv_id

@[simp]
theorem inv_hom_toFunctor (e : PseudoDoubleIso D E) :
    e.inv.toFunctor ⋙ e.hom.toFunctor = Functor.id E := by
  simpa [PseudoDoubleFunctor.id_toPrelaxDoubleFunctor,
    PseudoDoubleFunctor.comp_toPrelaxDoubleFunctor] using
    congrArg (fun F : StrictPseudoDoubleFunctor E E => F.toFunctor) e.inv_hom_id

@[simp]
theorem inv_obj_hom_obj (e : PseudoDoubleIso D E) (a : D) : e.inv.obj (e.hom.obj a) = a :=
  congrArg (fun F : D ⥤ D => F.obj a) e.hom_inv_toFunctor

@[simp]
theorem hom_obj_inv_obj (e : PseudoDoubleIso D E) (b : E) : e.hom.obj (e.inv.obj b) = b :=
  congrArg (fun F : E ⥤ E => F.obj b) e.inv_hom_toFunctor

end

end PseudoDoubleIso

end TauCeti
