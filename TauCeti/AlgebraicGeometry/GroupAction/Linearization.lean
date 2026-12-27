/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Mod
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-!
# Linearised sheaves of modules

Let `G` be a monoid scheme over a scheme `S`, acting on an `S`-scheme `X` by `a : G × X ⟶ X`
(a `ModObj G X` in the cartesian monoidal category `Over S`, whose tensor product is the fibre
product over `S`). A `G`-linearisation of a sheaf of modules `M` on `X` is an isomorphism
`φ : a^* M ≅ pr₂^* M` of sheaves of modules on `G × X` satisfying

* the cocycle condition on `G × G × X`: `(m × 1)^* φ = pr₂₃^* φ ∘ (1 × a)^* φ`, and
* the unit condition: the pullback of `φ` along the unit section `X ⟶ G × X` is the identity.

The pullback of `φ` along a morphism `d : T ⟶ G × X` is read as a morphism
`(d ≫ a)^* M ⟶ (d ≫ pr₂)^* M`, Mathlib's `Pseudofunctor.LocallyDiscreteOpToCat.pullHom` for the
pseudofunctor of sheaves of modules, so that both conditions are plain equations of morphisms of
sheaves of modules on `G × G × X` and on `X`. For a group scheme acting on `X` these are the
`G`-linearised sheaves of Mumford's Geometric Invariant Theory; the line bundles among them are the
`G`-linearised invertible sheaves, whose isomorphism classes form the equivariant Picard group.

## Main declarations

* `TauCeti.SchemeAction.Linearization G X M`: the `G`-linearisations of `M`;
* `TauCeti.SchemeAction.LinearizedModules G X`: the category of `G`-linearised sheaves of modules
  on `X`, whose morphisms are the morphisms of sheaves of modules intertwining the
  linearisations, with its faithful forgetful functor `LinearizedModules.forget`, which reflects
  isomorphisms;
* `TauCeti.SchemeAction.LinearizedModules.isoMk`: an isomorphism of the underlying sheaves that
  intertwines the linearisations is an isomorphism of linearised sheaves;
* `TauCeti.SchemeAction.Linearization.trivial`: the trivial linearisation of the structure sheaf,
  given by `a^* 𝒪_X ≅ 𝒪_{G × X} ≅ pr₂^* 𝒪_X`, and `LinearizedModules.trivial`, the structure sheaf
  with it;
* `TauCeti.SchemeAction.LinearizedInvertibleSheaf G X`: the full subcategory of linearised sheaves
  whose underlying sheaf is invertible, with its forgetful functor to `InvertibleSheaf X.left`.
  Its isomorphisms are the isomorphisms of `G`-linearised invertible sheaves;
* `TauCeti.SchemeAction.LinearizedQuasicoherentSheaf G X` and
  `TauCeti.SchemeAction.LinearizedFiniteLocallyFreeSheaf G X`: the full subcategories of
  linearised sheaves whose underlying sheaf is quasi-coherent or finite locally free, with their
  forgetful functors and the structure sheaf with its trivial linearisation.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Ergebnisse der
  Mathematik und ihrer Grenzgebiete (2) 34, Springer (1994), Chapter 1, §3, Definition 1.6.
* The Stacks Project, *Groupoid Schemes*, section *Equivariant quasi-coherent sheaves*.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Scheme.Modules Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Descent

namespace TauCeti.SchemeAction

universe u

variable {S : Scheme.{u}} (G : Over S) [MonObj G] (X : Over S) [ModObj G X]

section FaceMaps

/-- Associativity of the action, `g (h x) = (g h) x` on `G × G × X`, on the underlying schemes:
the map `1 × a` followed by the action is the multiplication `m × 1` followed by the action. -/
theorem mul_smul_left :
    ((α_ G G X).hom ≫ G ◁ γ[G,X]).left ≫ γ[G,X].left = (μ ▷ X).left ≫ γ[G,X].left := by
  simp only [← Over.comp_left, ModObj.mul_smul_self, Category.assoc]

/-- The point `h x` of `X` over `G × G × X` is both the projection of `(g, h x)` and the action
on `(h, x)`. -/
theorem whiskerLeft_smul_snd_left :
    ((α_ G G X).hom ≫ G ◁ γ[G,X]).left ≫ (snd G X).left =
      ((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ γ[G,X].left := by
  simp only [← Over.comp_left, Category.assoc, whiskerLeft_snd]

omit [ModObj G X] in
/-- The point `x` of `X` over `G × G × X` is both the projection of `(h, x)` and the projection
of `(g h, x)`. -/
theorem associator_snd_snd_left :
    ((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ (snd G X).left = (μ ▷ X).left ≫ (snd G X).left := by
  simp only [← Over.comp_left, Category.assoc, associator_hom_snd_snd, whiskerRight_snd]

/-- The unit section `x ↦ (1, x)` of `G × X` followed by the action is the identity. -/
theorem one_smul_left : ((λ_ X).inv ≫ η ▷ X).left ≫ γ[G,X].left = 𝟙 X.left := by
  simp only [← Over.comp_left, Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id,
    Over.id_left]

omit [ModObj G X] in
/-- The unit section `x ↦ (1, x)` of `G × X` followed by the projection is the identity. -/
theorem one_snd_left : ((λ_ X).inv ≫ η ▷ X).left ≫ (snd G X).left = 𝟙 X.left := by
  simp only [← Over.comp_left, Category.assoc, whiskerRight_snd, ← leftUnitor_hom,
    Iso.inv_hom_id, Over.id_left]

end FaceMaps

/-- A `G`-linearisation of a sheaf of modules `M` on `X`: an isomorphism `φ : a^* M ≅ pr₂^* M` of
sheaves of modules on `G × X`, where `a` is the action and `pr₂` the projection, satisfying the
cocycle condition `pr₂₃^* φ ∘ (1 × a)^* φ = (m × 1)^* φ` on `G × G × X` and the unit condition
that its pullback along the unit section `X ⟶ G × X` is the identity.

The pullbacks of `φ` are `Pseudofunctor.LocallyDiscreteOpToCat.pullHom` for the pseudofunctor of
sheaves of modules: the pullback of `φ` along `d : T ⟶ G × X` is read as a morphism
`(d ≫ a)^* M ⟶ (d ≫ pr₂)^* M`, so that both conditions are equations without further
identifications. -/
structure Linearization (M : X.left.Modules) where
  /-- The isomorphism `a^* M ≅ pr₂^* M` on `G × X`. -/
  iso : (pullback γ[G,X].left).obj M ≅ (pullback (snd G X).left).obj M
  /-- The cocycle condition on `G × G × X`. -/
  cocycle :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom
        ((α_ G G X).hom ≫ G ◁ γ[G,X]).left ((μ ▷ X).left ≫ γ[G,X].left)
        (((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ γ[G,X].left)
        (mul_smul_left G X) (whiskerLeft_smul_snd_left G X) ≫
      pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom
        ((α_ G G X).hom ≫ snd G (G ⊗ X)).left
        (((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ γ[G,X].left) ((μ ▷ X).left ≫ (snd G X).left)
        rfl (associator_snd_snd_left G X) =
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom (μ ▷ X).left
      ((μ ▷ X).left ≫ γ[G,X].left) ((μ ▷ X).left ≫ (snd G X).left) rfl rfl
  /-- The unit condition along the unit section `X ⟶ G × X`. -/
  unit :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left) iso.hom
      ((λ_ X).inv ≫ η ▷ X).left (𝟙 X.left) (𝟙 X.left) (one_smul_left G X) (one_snd_left G X) =
    𝟙 _

namespace Linearization

variable {G X}

/-- A linearisation is determined by its isomorphism. -/
@[ext]
theorem ext {M : X.left.Modules} {φ ψ : Linearization G X M} (h : φ.iso.hom = ψ.iso.hom) :
    φ = ψ := by
  obtain ⟨φ, _, _⟩ := φ
  obtain ⟨ψ, _, _⟩ := ψ
  obtain rfl : φ = ψ := Iso.ext h
  rfl

variable (G X) in
/-- The cocycle condition for `a^* 𝒪_X ≅ 𝒪_{G × X} ≅ pr₂^* 𝒪_X`, stated as the field
`Linearization.cocycle` with this isomorphism in place. -/
private theorem trivial_cocycle :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
        (pullbackObjUnitIso γ[G,X].left ≪≫ (pullbackObjUnitIso (snd G X).left).symm).hom
        ((α_ G G X).hom ≫ G ◁ γ[G,X]).left
        ((μ ▷ X).left ≫ γ[G,X].left) (((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ γ[G,X].left)
        (mul_smul_left G X) (whiskerLeft_smul_snd_left G X) ≫
      pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
        (pullbackObjUnitIso γ[G,X].left ≪≫ (pullbackObjUnitIso (snd G X).left).symm).hom
        ((α_ G G X).hom ≫ snd G (G ⊗ X)).left
        (((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ γ[G,X].left) ((μ ▷ X).left ≫ (snd G X).left)
        rfl (associator_snd_snd_left G X) =
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
      (pullbackObjUnitIso γ[G,X].left ≪≫ (pullbackObjUnitIso (snd G X).left).symm).hom
      (μ ▷ X).left ((μ ▷ X).left ≫ γ[G,X].left) ((μ ▷ X).left ≫ (snd G X).left) rfl rfl :=
  pullHom_pullbackObjUnitIso_comp_pullHom _ _ _ _ _ _ _ _ _ _ _ _ _ _

variable (G X) in
/-- The unit condition for `a^* 𝒪_X ≅ 𝒪_{G × X} ≅ pr₂^* 𝒪_X`. -/
private theorem trivial_unit :
    pullHom (F := modulesPseudofunctor)
      ((pullbackObjUnitIso γ[G,X].left).hom ≫ (pullbackObjUnitIso (snd G X).left).inv :
        (pullback γ[G,X].left).obj (𝟙_ X.left.Modules) ⟶
          (pullback (snd G X).left).obj (𝟙_ X.left.Modules))
      ((λ_ X).inv ≫ η ▷ X).left (𝟙 X.left) (𝟙 X.left) (one_smul_left G X) (one_snd_left G X) =
    𝟙 _ :=
  (pullHom_pullbackObjUnitIso _ _ _ _ _ _ _).trans (Iso.hom_inv_id _)

variable (G X) in
/-- The trivial linearisation of the structure sheaf, `a^* 𝒪_X ≅ 𝒪_{G × X} ≅ pr₂^* 𝒪_X`. -/
def trivial : Linearization G X (𝟙_ X.left.Modules) where
  iso := pullbackObjUnitIso γ[G,X].left ≪≫ (pullbackObjUnitIso (snd G X).left).symm
  cocycle := trivial_cocycle G X
  unit := trivial_unit G X

/-- The isomorphism of the trivial linearisation is `a^* 𝒪_X ≅ 𝒪_{G × X} ≅ pr₂^* 𝒪_X`. -/
@[simp]
lemma trivial_iso :
    (trivial G X).iso =
      pullbackObjUnitIso γ[G,X].left ≪≫ (pullbackObjUnitIso (snd G X).left).symm :=
  (rfl)

end Linearization

/-- The category of `G`-linearised sheaves of modules on `X`: sheaves of modules on `X`
together with a `G`-linearisation. -/
structure LinearizedModules where
  /-- The underlying sheaf of modules. -/
  obj : X.left.Modules
  /-- The linearisation of the underlying sheaf of modules. -/
  linearization : Linearization G X obj

namespace LinearizedModules

variable {G X}

/-- A morphism of `G`-linearised sheaves of modules: a morphism of the underlying sheaves of
modules whose pullbacks along the action and along the projection intertwine the
linearisations. -/
@[ext]
structure Hom (A B : LinearizedModules G X) where
  /-- The underlying morphism of sheaves of modules. -/
  hom : A.obj ⟶ B.obj
  /-- The underlying morphism intertwines the linearisations. -/
  comm : A.linearization.iso.hom ≫ (pullback (snd G X).left).map hom =
    (pullback γ[G,X].left).map hom ≫ B.linearization.iso.hom

attribute [reassoc] Hom.comm

instance : Category (LinearizedModules G X) where
  Hom := Hom
  id A := ⟨𝟙 A.obj, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    simp only [Functor.map_comp, Category.assoc]
    rw [f.comm_assoc, g.comm]⟩

/-- Morphisms of linearised sheaves are equal when their underlying morphisms are. -/
@[ext]
lemma hom_ext {A B : LinearizedModules G X} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The underlying morphism of the identity is the identity. -/
@[simp]
lemma id_hom (A : LinearizedModules G X) : Hom.hom (𝟙 A) = 𝟙 A.obj :=
  (rfl)

/-- The underlying morphism of a composite is the composite. -/
@[simp, reassoc]
lemma comp_hom {A B C : LinearizedModules G X} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  (rfl)

/-- A morphism of the underlying sheaves of modules intertwining the linearisations is a morphism
of linearised sheaves. -/
def homMk {A B : LinearizedModules G X} (f : A.obj ⟶ B.obj)
    (comm : A.linearization.iso.hom ≫ (pullback (snd G X).left).map f =
      (pullback γ[G,X].left).map f ≫ B.linearization.iso.hom) : A ⟶ B :=
  ⟨f, comm⟩

/-- The underlying morphism of `homMk f comm` is `f`. -/
@[simp]
lemma homMk_hom {A B : LinearizedModules G X} (f : A.obj ⟶ B.obj)
    (comm : A.linearization.iso.hom ≫ (pullback (snd G X).left).map f =
      (pullback γ[G,X].left).map f ≫ B.linearization.iso.hom) : (homMk f comm).hom = f :=
  (rfl)

/-- The inverse of an isomorphism of the underlying sheaves of modules intertwining the
linearisations intertwines them too. -/
lemma comm_inv {A B : LinearizedModules G X} (f : A.obj ⟶ B.obj) [IsIso f]
    (comm : A.linearization.iso.hom ≫ (pullback (snd G X).left).map f =
      (pullback γ[G,X].left).map f ≫ B.linearization.iso.hom) :
    B.linearization.iso.hom ≫ (pullback (snd G X).left).map (inv f) =
      (pullback γ[G,X].left).map (inv f) ≫ A.linearization.iso.hom := by
  rw [← cancel_mono ((pullback (snd G X).left).map f)]
  simp only [Category.assoc, comm, ← Functor.map_comp_assoc, ← Functor.map_comp,
    IsIso.inv_hom_id]
  simp

variable (G X) in
/-- The forgetful functor from linearised sheaves of modules to sheaves of modules. -/
@[expose, simps]
def forget : LinearizedModules G X ⥤ X.left.Modules where
  obj A := A.obj
  map f := f.hom

instance : (forget G X).Faithful where
  map_injective h := hom_ext h

/-- A morphism of linearised sheaves whose underlying morphism is an isomorphism is an
isomorphism: the inverse of the underlying morphism intertwines the linearisations. -/
instance : (forget G X).ReflectsIsomorphisms where
  reflects {A B} f hf := by
    have : IsIso f.hom := by rw [forget_map] at hf; exact hf
    exact ⟨⟨homMk (inv f.hom) (comm_inv f.hom f.comm), by ext; simp, by ext; simp⟩⟩

/-- An isomorphism of the underlying sheaves of modules intertwining the linearisations is an
isomorphism of linearised sheaves. -/
def isoMk {A B : LinearizedModules G X} (e : A.obj ≅ B.obj)
    (comm : A.linearization.iso.hom ≫ (pullback (snd G X).left).map e.hom =
      (pullback γ[G,X].left).map e.hom ≫ B.linearization.iso.hom) : A ≅ B where
  hom := homMk e.hom comm
  inv := homMk e.inv (by simpa using comm_inv e.hom comm)
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-- The underlying morphism of `isoMk e comm` is `e.hom`. -/
@[simp]
lemma isoMk_hom_hom {A B : LinearizedModules G X} (e : A.obj ≅ B.obj)
    (comm : A.linearization.iso.hom ≫ (pullback (snd G X).left).map e.hom =
      (pullback γ[G,X].left).map e.hom ≫ B.linearization.iso.hom) :
    (isoMk e comm).hom.hom = e.hom :=
  (rfl)

/-- The underlying morphism of the inverse of `isoMk e comm` is `e.inv`. -/
@[simp]
lemma isoMk_inv_hom {A B : LinearizedModules G X} (e : A.obj ≅ B.obj)
    (comm : A.linearization.iso.hom ≫ (pullback (snd G X).left).map e.hom =
      (pullback γ[G,X].left).map e.hom ≫ B.linearization.iso.hom) :
    (isoMk e comm).inv.hom = e.inv :=
  (rfl)

variable (G X) in
/-- The structure sheaf with its trivial linearisation. -/
@[expose]
def trivial : LinearizedModules G X :=
  ⟨𝟙_ X.left.Modules, Linearization.trivial G X⟩

/-- The underlying sheaf of modules of the trivial linearised sheaf is the structure sheaf. -/
@[simp]
lemma trivial_obj : (trivial G X).obj = 𝟙_ X.left.Modules :=
  (rfl)

/-- The linearisation of the trivial linearised sheaf is the trivial linearisation. -/
@[simp]
lemma trivial_linearization : (trivial G X).linearization = Linearization.trivial G X :=
  (rfl)

end LinearizedModules

/-- The linearised sheaves of modules whose underlying sheaf of modules is invertible. -/
abbrev LinearizedModules.isInvertible : ObjectProperty (LinearizedModules G X) :=
  (AlgebraicGeometry.SheafOfModules.isInvertible X.left).inverseImage
    (LinearizedModules.forget G X)

/-- The linearised sheaves of modules whose underlying sheaf of modules is quasi-coherent. -/
abbrev LinearizedModules.isQuasicoherent : ObjectProperty (LinearizedModules G X) :=
  (Scheme.Modules.isQuasicoherent X.left).inverseImage (LinearizedModules.forget G X)

/-- The linearised sheaves of modules whose underlying sheaf of modules is finite locally free. -/
abbrev LinearizedModules.isFiniteLocallyFree : ObjectProperty (LinearizedModules G X) :=
  (Scheme.Modules.isFiniteLocallyFree X.left).inverseImage (LinearizedModules.forget G X)

/-- The category of `G`-linearised quasi-coherent sheaves on `X`, a full subcategory of the
`G`-linearised sheaves of modules. -/
abbrev LinearizedQuasicoherentSheaf : Type _ :=
  (LinearizedModules.isQuasicoherent G X).FullSubcategory

/-- The category of `G`-linearised finite locally free sheaves on `X`, a full subcategory of the
`G`-linearised sheaves of modules. -/
abbrev LinearizedFiniteLocallyFreeSheaf : Type _ :=
  (LinearizedModules.isFiniteLocallyFree G X).FullSubcategory

/-- The category of `G`-linearised invertible sheaves on `X`, a full subcategory of the
`G`-linearised sheaves of modules. Its isomorphisms are the isomorphisms of invertible sheaves
compatible with the linearisations. -/
abbrev LinearizedInvertibleSheaf : Type _ :=
  (LinearizedModules.isInvertible G X).FullSubcategory

namespace LinearizedInvertibleSheaf

variable {G X}

variable (G X) in
/-- The structure sheaf with its trivial linearisation, as a linearised invertible sheaf. -/
@[expose]
def trivial : LinearizedInvertibleSheaf G X :=
  ⟨LinearizedModules.trivial G X, AlgebraicGeometry.SheafOfModules.isInvertible_tensorUnit X.left⟩

/-- The underlying linearised sheaf of the trivial linearised invertible sheaf is the trivial
linearised sheaf. -/
@[simp]
lemma trivial_obj : (trivial G X).obj = LinearizedModules.trivial G X :=
  rfl

/-- The sheaf of modules underlying a linearised invertible sheaf is invertible. -/
instance (L : LinearizedInvertibleSheaf G X) :
    AlgebraicGeometry.SheafOfModules.isInvertible X.left L.obj.obj :=
  L.property

variable (G X) in
/-- The forgetful functor from linearised invertible sheaves to invertible sheaves. -/
@[expose, simps!]
def forget : LinearizedInvertibleSheaf G X ⥤ AlgebraicGeometry.InvertibleSheaf X.left :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ LinearizedModules.forget G X) fun A ↦ A.property

instance : (forget G X).Faithful :=
  ObjectProperty.instFaithfulFullSubcategoryLift _ _ _

instance : (forget G X).ReflectsIsomorphisms :=
  have : (forget G X ⋙ ObjectProperty.ι _).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso (ObjectProperty.liftCompιIso _ _ _).symm
  reflectsIsomorphisms_of_comp _ (ObjectProperty.ι _)

end LinearizedInvertibleSheaf

namespace LinearizedQuasicoherentSheaf

variable {G X}

variable (G X) in
/-- The structure sheaf with its trivial linearisation, as a linearised quasi-coherent sheaf. -/
@[expose]
def trivial : LinearizedQuasicoherentSheaf G X :=
  ⟨LinearizedModules.trivial G X, AlgebraicGeometry.isQuasicoherent_unit X.left⟩

/-- The underlying linearised sheaf of the trivial linearised quasi-coherent sheaf is the trivial
linearised sheaf. -/
@[simp]
lemma trivial_obj : (trivial G X).obj = LinearizedModules.trivial G X :=
  rfl

variable (G X) in
/-- The forgetful functor from linearised quasi-coherent sheaves to quasi-coherent sheaves. -/
@[expose, simps!]
def forget : LinearizedQuasicoherentSheaf G X ⥤ AlgebraicGeometry.QuasicoherentSheaf X.left :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ LinearizedModules.forget G X) fun A ↦ A.property

-- The modules underlying `QuasicoherentSheaf X.left` lie in `SheafOfModules X.left.ringCatSheaf`.
-- Typeclass search does not identify its category structure with that of `X.left.Modules`.
instance : (forget G X).Faithful :=
  have : (forget G X ⋙ ObjectProperty.ι _).Faithful :=
    inferInstanceAs ((LinearizedModules.isQuasicoherent G X).ι ⋙
      LinearizedModules.forget G X).Faithful
  Functor.Faithful.of_comp _ (ObjectProperty.ι _)

instance : (forget G X).ReflectsIsomorphisms :=
  have : (forget G X ⋙ ObjectProperty.ι _).ReflectsIsomorphisms :=
    inferInstanceAs ((LinearizedModules.isQuasicoherent G X).ι ⋙
      LinearizedModules.forget G X).ReflectsIsomorphisms
  reflectsIsomorphisms_of_comp _ (ObjectProperty.ι _)

end LinearizedQuasicoherentSheaf

namespace LinearizedFiniteLocallyFreeSheaf

variable {G X}

variable (G X) in
/-- The structure sheaf with its trivial linearisation, as a linearised finite locally free
sheaf. -/
@[expose]
def trivial : LinearizedFiniteLocallyFreeSheaf G X :=
  ⟨LinearizedModules.trivial G X, ObjectProperty.prop_unit _⟩

/-- The underlying linearised sheaf of the trivial linearised finite locally free sheaf is the
trivial linearised sheaf. -/
@[simp]
lemma trivial_obj : (trivial G X).obj = LinearizedModules.trivial G X :=
  rfl

variable (G X) in
/-- The forgetful functor from linearised finite locally free sheaves to finite locally free
sheaves. -/
@[expose, simps!]
def forget :
    LinearizedFiniteLocallyFreeSheaf G X ⥤ AlgebraicGeometry.FiniteLocallyFreeSheaf X.left :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ LinearizedModules.forget G X) fun A ↦ A.property

instance : (forget G X).Faithful :=
  ObjectProperty.instFaithfulFullSubcategoryLift _ _ _

instance : (forget G X).ReflectsIsomorphisms :=
  have : (forget G X ⋙ ObjectProperty.ι _).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso (ObjectProperty.liftCompιIso _ _ _).symm
  reflectsIsomorphisms_of_comp _ (ObjectProperty.ι _)

end LinearizedFiniteLocallyFreeSheaf

end TauCeti.SchemeAction
