/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Functor.Oplax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo

/-!
# Pseudo double functors between equipments

Every pseudo double functor `F : PseudoDoubleFunctor D E` between equipments has underlying lax and
oplax double functors `F.toLax` and `F.toOplax`, so it preserves both cartesian cells (and hence
restrictions) and opcartesian cells (and hence extensions). Equivalently, `F.toPrelaxDoubleFunctor`
induces both a morphism of fibrations `srcTgt D → srcTgt E` and a morphism of opfibrations.

The preservation API and the canonical comparison isomorphisms `restrictIso` and `extendIso` are
the lax and oplax APIs applied to `F.toLax` and `F.toOplax`, respectively.

## Main declarations

* `TauCeti.PseudoDoubleFunctor.isCartesianCell_mapCell`: preservation of cartesian cells.
* `TauCeti.PseudoDoubleFunctor.isOpcartesianCell_mapCell`: preservation of opcartesian cells.
* `TauCeti.PseudoDoubleFunctor.mapRestriction`, `TauCeti.PseudoDoubleFunctor.mapExtension`:
  mapped restrictions and extensions.
* `TauCeti.PseudoDoubleFunctor.isStronglyCartesian_mapLooseArrow_map`,
  `TauCeti.PseudoDoubleFunctor.isCartesian_mapLooseArrow_map`,
  `TauCeti.PseudoDoubleFunctor.isStronglyCocartesian_mapLooseArrow_map`: fibration and
  opfibration morphism instances on `mapLooseArrow`.
* `TauCeti.PseudoDoubleFunctor.restrictIso`, `TauCeti.PseudoDoubleFunctor.extendIso`: canonical
  natural comparison isomorphisms for chosen restrictions and extensions.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, Proposition 6.4
  ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Proposition 6.8).
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti.PseudoDoubleFunctor

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory

section Preservation

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- A pseudo double functor between equipments preserves cartesian cells. -/
instance isCartesianCell_mapCell [IsEquipment D] [IsEquipment E] (F : PseudoDoubleFunctor D E)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) [IsCartesianCell α] : IsCartesianCell (F.mapCell α) :=
  F.toLax.isCartesianCell_mapCell α

/-- A pseudo double functor between equipments preserves opcartesian cells. -/
instance isOpcartesianCell_mapCell [IsEquipment D] [IsEquipment E] (F : PseudoDoubleFunctor D E)
    {a b c d : D} {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) [IsOpcartesianCell α] : IsOpcartesianCell (F.mapCell α) :=
  F.toOplax.isOpcartesianCell_mapCell α

/-- Image of a restriction under a pseudo double functor between equipments. Exposed so `loose` and
`cell` retain their definitional types. -/
@[expose]
noncomputable def mapRestriction [IsEquipment D] [IsEquipment E] (F : PseudoDoubleFunctor D E)
    {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d} (R : Restriction f n g) :
    Restriction (F.map f) (F.mapLoose n) (F.map g) :=
  F.toLax.mapRestriction R

@[simp]
theorem mapRestriction_loose [IsEquipment D] [IsEquipment E] (F : PseudoDoubleFunctor D E)
    {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d} (R : Restriction f n g) :
    (F.mapRestriction R).loose = F.mapLoose R.loose := (rfl)

@[simp]
theorem mapRestriction_cell [IsEquipment D] [IsEquipment E] (F : PseudoDoubleFunctor D E)
    {a b c d : D} {f : a ⟶ c} {n : Loose c d} {g : b ⟶ d} (R : Restriction f n g) :
    (F.mapRestriction R).cell = F.mapCell R.cell := (rfl)

/-- Image of an extension under a pseudo double functor between equipments. Exposed so `loose` and
`cell` retain their definitional types. -/
@[expose]
noncomputable def mapExtension [IsEquipment D] [IsEquipment E] (F : PseudoDoubleFunctor D E)
    {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d} (Ext : Extension f m g) :
    Extension (F.map f) (F.mapLoose m) (F.map g) :=
  F.toOplax.mapExtension Ext

@[simp]
theorem mapExtension_loose [IsEquipment D] [IsEquipment E] (F : PseudoDoubleFunctor D E)
    {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d} (Ext : Extension f m g) :
    (F.mapExtension Ext).loose = F.mapLoose Ext.loose := (rfl)

@[simp]
theorem mapExtension_cell [IsEquipment D] [IsEquipment E] (F : PseudoDoubleFunctor D E)
    {a b c d : D} {f : a ⟶ c} {m : Loose a b} {g : b ⟶ d} (Ext : Extension f m g) :
    (F.mapExtension Ext).cell = F.mapCell Ext.cell := (rfl)

/-- A pseudo double functor between equipments sends strongly cartesian morphisms for `srcTgt D`
to strongly cartesian morphisms for `srcTgt E`. -/
instance isStronglyCartesian_mapLooseArrow_map [IsEquipment D] [IsEquipment E]
    (F : PseudoDoubleFunctor D E) {R S : D × D} {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D}
    (u : R ⟶ S) (φ : X ⟶ Y) [(PseudoDoubleCategory.srcTgt D).IsStronglyCartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).IsStronglyCartesian
      ((F.toFunctor.prod F.toFunctor).map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
  F.toLax.isStronglyCartesian_mapLooseArrow_map u φ

/-- A pseudo double functor between equipments sends cartesian morphisms for `srcTgt D` to
cartesian morphisms for `srcTgt E`. -/
instance isCartesian_mapLooseArrow_map [IsEquipment D] [IsEquipment E]
    (F : PseudoDoubleFunctor D E) {R S : D × D} {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D}
    (u : R ⟶ S) (φ : X ⟶ Y) [(PseudoDoubleCategory.srcTgt D).IsCartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).IsCartesian
      ((F.toFunctor.prod F.toFunctor).map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
  F.toLax.isCartesian_mapLooseArrow_map u φ

/-- A pseudo double functor between equipments sends strongly cocartesian morphisms for `srcTgt D`
to strongly cocartesian morphisms for `srcTgt E`. -/
instance isStronglyCocartesian_mapLooseArrow_map [IsEquipment D] [IsEquipment E]
    (F : PseudoDoubleFunctor D E) {R S : D × D} {X Y : LooseArrow.{u₁, v₁, w₁, x₁} D}
    (u : R ⟶ S) (φ : X ⟶ Y) [(PseudoDoubleCategory.srcTgt D).IsStronglyCocartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).IsStronglyCocartesian
      ((F.toFunctor.prod F.toFunctor).map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.map φ) :=
  F.toOplax.isStronglyCocartesian_mapLooseArrow_map u φ

/-- Fibration morphism instance on `(PseudoDoubleCategory.srcTgt _).op`, equivalently an
opfibration morphism on `PseudoDoubleCategory.srcTgt _`, induced by a pseudo double functor. -/
instance isStronglyCartesian_mapLooseArrow_op_map [IsEquipment D] [IsEquipment E]
    (F : PseudoDoubleFunctor D E) {R S : (D × D)ᵒᵖ} {X Y : (LooseArrow.{u₁, v₁, w₁, x₁} D)ᵒᵖ}
    (u : R ⟶ S) (φ : X ⟶ Y) [(PseudoDoubleCategory.srcTgt D).op.IsStronglyCartesian u φ] :
    (PseudoDoubleCategory.srcTgt E).op.IsStronglyCartesian
      ((F.toFunctor.prod F.toFunctor).op.map u)
      (F.toPrelaxDoubleFunctor.mapLooseArrow.op.map φ) :=
  F.toOplax.isStronglyCartesian_mapLooseArrow_op_map u φ

end Preservation

section Comparisons

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  [IsEquipment D] [IsEquipment E] [IsEquipment K]

/-- Canonical globular isomorphism comparing `F.mapLoose (IsEquipment.restrict f n g)` with
`IsEquipment.restrict (F.map f) (F.mapLoose n) (F.map g)`. -/
noncomputable def restrictIso (F : PseudoDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    GlobularIso (F.mapLoose (IsEquipment.restrict f n g))
      (IsEquipment.restrict (F.map f) (F.mapLoose n) (F.map g)) :=
  F.toLax.restrictIso f n g

@[simp]
theorem restrictIso_hom_vcomp_restrictCell (F : PseudoDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    vcomp (F.restrictIso f n g).hom
        (IsEquipment.restrictCell (F.map f) (F.mapLoose n) (F.map g))
        (Category.id_comp (F.map f)) (Category.id_comp (F.map g)) =
      F.mapCell (IsEquipment.restrictCell f n g) :=
  F.toLax.restrictIso_hom_vcomp_restrictCell f n g

@[simp]
theorem restrictIso_inv_vcomp_mapCell (F : PseudoDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    vcomp (F.restrictIso f n g).inv (F.mapCell (IsEquipment.restrictCell f n g))
        (Category.id_comp (F.map f)) (Category.id_comp (F.map g)) =
      IsEquipment.restrictCell (F.map f) (F.mapLoose n) (F.map g) :=
  F.toLax.restrictIso_inv_vcomp_mapCell f n g

/-- Naturality of `restrictIso` with respect to globular cells. -/
theorem restrictIso_naturality (F : PseudoDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (g : b ⟶ d) {n n' : Loose c d} (α : Globular n n') :
    Globular.comp (F.mapGlobular (IsEquipment.restrictMap f g α)) (F.restrictIso f n' g).hom =
      Globular.comp (F.restrictIso f n g).hom
        (IsEquipment.restrictMap (F.map f) (F.map g) (F.mapGlobular α)) :=
  F.toLax.restrictIso_naturality f g α

/-- Compatibility of `restrictIso` with `IsEquipment.restrictCompIso` for composable frames. -/
theorem restrictIso_comp (F : PseudoDoubleFunctor D E) {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (n : Loose c d) (k : b' ⟶ b) (g : b ⟶ d) :
    Globular.comp (F.mapGlobular (IsEquipment.restrictCompIso h f n k g).hom)
        (Globular.comp (F.restrictIso h (IsEquipment.restrict f n g) k).hom
          (IsEquipment.restrictMap (F.map h) (F.map k) (F.restrictIso f n g).hom)) =
      Globular.comp (F.restrictIso (h ≫ f) n (k ≫ g)).hom
        (Globular.comp (GlobularIso.eqToIso (by rw [F.map_comp, F.map_comp])).hom
          (IsEquipment.restrictCompIso (F.map h) (F.map f) (F.mapLoose n)
            (F.map k) (F.map g)).hom) :=
  F.toLax.restrictIso_comp h f n k g

/-- Compatibility of `restrictIso` with `IsEquipment.restrictLooseCompIso` and `F.mapComp`. -/
theorem restrictIso_looseComp (F : PseudoDoubleFunctor D E) {a b c d e : D}
    (f : a ⟶ c) (m : Loose c e) (n : Loose e d) (g : b ⟶ d) :
    Globular.comp (F.mapComp (IsEquipment.restrict f m (𝟙 e)) (IsEquipment.restrict (𝟙 e) n g)).hom
        (Globular.comp (F.mapGlobular (IsEquipment.restrictLooseCompIso f m n g).inv)
          (F.restrictIso f (m ⊙ n) g).hom) =
      Globular.comp
        (hcomp
          (Globular.comp (F.restrictIso f m (𝟙 e)).hom
            (GlobularIso.eqToIso (by rw [F.map_id])).hom)
          (Globular.comp (F.restrictIso (𝟙 e) n g).hom
            (GlobularIso.eqToIso (by rw [F.map_id])).hom))
        (Globular.comp
          (IsEquipment.restrictLooseCompIso (F.map f) (F.mapLoose m) (F.mapLoose n)
            (F.map g)).inv
          (IsEquipment.restrictMap (F.map f) (F.map g) (F.mapComp m n).hom)) :=
  F.toLax.restrictIso_looseComp f m n g

/-- The restriction comparison of the identity double functor is the identity isomorphism. -/
@[simp]
theorem id_restrictIso (D : Type u₁) [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] [IsEquipment D] {a b c d : D}
    (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    (PseudoDoubleFunctor.id D).restrictIso f n g = CellIso.refl (IsEquipment.restrict f n g) := by
  refine CellIso.ext_hom (IsCartesianCell.vcomp_ext (IsEquipment.restrictCell f n g)
    (Category.id_comp f) (Category.id_comp g) ?_)
  simpa [PseudoDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id] using
    (restrictIso_hom_vcomp_restrictCell (PseudoDoubleFunctor.id D) f n g).trans
      (PseudoDoubleCategory.id_vcomp _).symm

/-- The restriction comparison of a composite double functor factors as the second functor
applied to the first comparison, followed by the second functor's comparison. -/
theorem comp_restrictIso_hom (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K)
    {a b c d : D} (f : a ⟶ c) (n : Loose c d) (g : b ⟶ d) :
    ((F.comp G).restrictIso f n g).hom =
      Globular.comp (G.mapGlobular (F.restrictIso f n g).hom)
        (G.restrictIso (F.map f) (F.mapLoose n) (F.map g)).hom := by
  have h : ((F.comp G).restrictIso f n g).hom =
      ((F.toLax.comp G.toLax).restrictIso f n g).hom :=
    IsCartesianCell.vcomp_ext
      (IsEquipment.restrictCell (G.map (F.map f)) (G.mapLoose (F.mapLoose n)) (G.map (F.map g)))
      (Category.id_comp _) (Category.id_comp _)
      ((restrictIso_hom_vcomp_restrictCell (F.comp G) f n g).trans
        (LaxDoubleFunctor.restrictIso_hom_vcomp_restrictCell (F.toLax.comp G.toLax) f n g).symm)
  exact h.trans (F.toLax.comp_restrictIso_hom G.toLax f n g)

/-- Canonical globular isomorphism comparing `F.mapLoose (IsEquipment.extend f m g)` with
`IsEquipment.extend (F.map f) (F.mapLoose m) (F.map g)`. -/
noncomputable def extendIso (F : PseudoDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    GlobularIso (F.mapLoose (IsEquipment.extend f m g))
      (IsEquipment.extend (F.map f) (F.mapLoose m) (F.map g)) :=
  F.toOplax.extendIso f m g

@[simp]
theorem mapCell_vcomp_extendIso_hom (F : PseudoDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    vcomp (F.mapCell (IsEquipment.extendCell f m g)) (F.extendIso f m g).hom
        (Category.comp_id (F.map f)) (Category.comp_id (F.map g)) =
      IsEquipment.extendCell (F.map f) (F.mapLoose m) (F.map g) :=
  F.toOplax.mapCell_vcomp_extendIso_hom f m g

@[simp]
theorem extendCell_vcomp_extendIso_inv (F : PseudoDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    vcomp (IsEquipment.extendCell (F.map f) (F.mapLoose m) (F.map g)) (F.extendIso f m g).inv
        (Category.comp_id (F.map f)) (Category.comp_id (F.map g)) =
      F.mapCell (IsEquipment.extendCell f m g) :=
  F.toOplax.extendCell_vcomp_extendIso_inv f m g

/-- Naturality of `extendIso` with respect to globular cells. -/
theorem extendIso_naturality (F : PseudoDoubleFunctor D E) {a b c d : D}
    (f : a ⟶ c) (g : b ⟶ d) {m m' : Loose a b} (α : Globular m m') :
    Globular.comp (F.mapGlobular (IsEquipment.extendMap f g α)) (F.extendIso f m' g).hom =
      Globular.comp (F.extendIso f m g).hom
        (IsEquipment.extendMap (F.map f) (F.map g) (F.mapGlobular α)) :=
  F.toOplax.extendIso_naturality f g α

/-- Compatibility of `extendIso` with `IsEquipment.extendCompIso` for composable frames. -/
theorem extendIso_comp (F : PseudoDoubleFunctor D E) {a c e b d e' : D}
    (f : a ⟶ c) (h : c ⟶ e) (m : Loose a b) (g : b ⟶ d) (k : d ⟶ e') :
    Globular.comp (F.mapGlobular (IsEquipment.extendCompIso f h m g k).hom)
        (Globular.comp (F.extendIso h (IsEquipment.extend f m g) k).hom
          (IsEquipment.extendMap (F.map h) (F.map k) (F.extendIso f m g).hom)) =
      Globular.comp (F.extendIso (f ≫ h) m (g ≫ k)).hom
        (Globular.comp (GlobularIso.eqToIso (by rw [F.map_comp, F.map_comp])).hom
          (IsEquipment.extendCompIso (F.map f) (F.map h) (F.mapLoose m)
            (F.map g) (F.map k)).hom) :=
  F.toOplax.extendIso_comp f h m g k

/-- Compatibility of `extendIso` with `IsEquipment.extendLooseCompIso` and `F.mapComp`. -/
theorem extendIso_looseComp (F : PseudoDoubleFunctor D E) {a b c d e : D}
    (f : a ⟶ c) (m : Loose a e) (n : Loose e b) (g : b ⟶ d) :
    Globular.comp (F.mapGlobular (IsEquipment.extendLooseCompIso f m n g).hom)
        (Globular.comp (F.mapComp (IsEquipment.extend f m (𝟙 e)) (IsEquipment.extend (𝟙 e) n g)).inv
          (hcomp
            (Globular.comp (F.extendIso f m (𝟙 e)).hom
              (GlobularIso.eqToIso (by rw [F.map_id])).hom)
            (Globular.comp (F.extendIso (𝟙 e) n g).hom
              (GlobularIso.eqToIso (by rw [F.map_id])).hom))) =
      Globular.comp (F.extendIso f (m ⊙ n) g).hom
        (Globular.comp
          (IsEquipment.extendMap (F.map f) (F.map g) (F.mapComp m n).inv)
          (IsEquipment.extendLooseCompIso (F.map f) (F.mapLoose m) (F.mapLoose n)
            (F.map g)).hom) :=
  F.toOplax.extendIso_looseComp f m n g

/-- The extension comparison of the identity double functor is the identity isomorphism. -/
@[simp]
theorem id_extendIso (D : Type u₁) [Category.{v₁} D]
    [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D] [IsEquipment D] {a b c d : D}
    (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    (PseudoDoubleFunctor.id D).extendIso f m g = CellIso.refl (IsEquipment.extend f m g) := by
  refine CellIso.ext_hom (IsOpcartesianCell.vcomp_ext (IsEquipment.extendCell f m g)
    (Category.comp_id f) (Category.comp_id g) ?_)
  simpa [PseudoDoubleFunctor.id, PrelaxDoubleFunctor.id, Functor.id] using
    (mapCell_vcomp_extendIso_hom (PseudoDoubleFunctor.id D) f m g).trans
      (PseudoDoubleCategory.vcomp_id _).symm

/-- The extension comparison of a composite double functor factors as the second functor
applied to the first comparison, followed by the second functor's comparison. -/
theorem comp_extendIso_hom (F : PseudoDoubleFunctor D E) (G : PseudoDoubleFunctor E K)
    {a b c d : D} (f : a ⟶ c) (m : Loose a b) (g : b ⟶ d) :
    ((F.comp G).extendIso f m g).hom =
      Globular.comp (G.mapGlobular (F.extendIso f m g).hom)
        (G.extendIso (F.map f) (F.mapLoose m) (F.map g)).hom := by
  have h : ((F.comp G).extendIso f m g).hom =
      ((F.toOplax.comp G.toOplax).extendIso f m g).hom :=
    IsOpcartesianCell.vcomp_ext
      (G.mapCell (F.mapCell (IsEquipment.extendCell f m g)))
      (Category.comp_id _) (Category.comp_id _)
      ((mapCell_vcomp_extendIso_hom (F.comp G) f m g).trans
        (OplaxDoubleFunctor.mapCell_vcomp_extendIso_hom (F.toOplax.comp G.toOplax) f m g).symm)
  exact h.trans (F.toOplax.comp_extendIso_hom G.toOplax f m g)

end Comparisons

end TauCeti.PseudoDoubleFunctor
