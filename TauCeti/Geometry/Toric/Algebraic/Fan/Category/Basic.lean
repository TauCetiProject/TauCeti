/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Equiv

/-!
# The category of finite toric fans

`TauCeti.Toric.FanCat` bundles a finite fan together with its integral lattice, its ambient real
vector space and the lattice map, so that fans and fan morphisms form a category. Isomorphisms in
this category are exactly fan equivalences: a fan morphism with an inverse carries the cones of its
source exactly onto the cones of its target.

This is not the category of cones of a single fan, which is the face poset `Φ.cones` used to index
the affine charts of a toric realization.

## Main definitions and results

* `TauCeti.Toric.FanCat`: the bundled category, with object constructor `FanCat.of`.
* `TauCeti.Toric.FanCat.Hom.hom` and `TauCeti.Toric.FanCat.ofHom`: conversions between categorical
  morphisms and fan morphisms, with `hom_id`, `hom_comp`, `hom_ofHom`, `ofHom_hom` and `hom_ext`.
* `TauCeti.Toric.FanCat.forgetLattice`: the faithful functor to abelian groups taking a fan to its
  integral lattice.
* `TauCeti.Toric.FanHom.map_mem_cones_of_comp_eq_id`: a fan morphism with an inverse on the real
  vector spaces carries cones to cones.
* `TauCeti.Toric.FanEquiv.toIso` and `CategoryTheory.Iso.toFanEquiv`: conversion between fan
  equivalences and categorical isomorphisms, with round-trip laws.

## Implementation notes

Both types in an object live in the same universe, so that `FanCat.{u}` is a large category with
morphisms in `Type u`.

There is no `ConcreteCategory` instance: a fan morphism is determined by its map of integral
vectors, but not every map of integral vectors is a fan morphism, so the conversion back that a
concrete category requires does not exist. The faithful functor `FanCat.forgetLattice` records the
underlying lattice maps instead.

## References

Fan morphisms follow §1.4 of W. Fulton, *Introduction to Toric Varieties*, and §3.3 of D. Cox,
J. Little and H. Schenck, *Toric Varieties*.
-/

@[expose] public section

open CategoryTheory

universe u

namespace TauCeti.Toric

/-- A finite fan, bundled with its integral lattice `N`, its ambient real vector space `V` and the
lattice map `i : N →+ V`. -/
structure FanCat where
  /-- The integral lattice. -/
  N : Type u
  /-- The ambient real vector space. -/
  V : Type u
  /-- The additive group structure on the integral lattice. -/
  [addCommGroupN : AddCommGroup N]
  /-- The additive group structure on the ambient space. -/
  [addCommGroupV : AddCommGroup V]
  /-- The real vector space structure on the ambient space. -/
  [moduleV : Module ℝ V]
  /-- The map of integral vectors into the ambient space. -/
  i : N →+ V
  /-- The underlying fan. -/
  fan : Fan i

attribute [instance] FanCat.addCommGroupN FanCat.addCommGroupV FanCat.moduleV

namespace FanCat

variable {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Bundle a finite fan as an object of `FanCat`. -/
abbrev of (Φ : Fan i) : FanCat.{u} := ⟨N, V, i, Φ⟩

/-- A morphism of bundled fans. -/
@[ext]
structure Hom (X Y : FanCat.{u}) where
  /-- The underlying fan morphism. Use `Hom.hom` to access it. -/
  hom' : FanHom X.fan Y.fan

instance : Category FanCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨FanHom.id X.fan⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

variable {X Y Z : FanCat.{u}}

/-- The fan morphism underlying a categorical morphism. -/
def Hom.hom (f : X ⟶ Y) : FanHom X.fan Y.fan := Hom.hom' f

/-- Regard a fan morphism as a categorical morphism. -/
def ofHom (f : FanHom X.fan Y.fan) : X ⟶ Y := ⟨f⟩

/-- The underlying fan morphism of the identity is the identity. -/
@[simp]
theorem hom_id : (𝟙 X : X ⟶ X).hom = FanHom.id X.fan := (rfl)

/-- The underlying fan morphism of a composite is the composite of the underlying morphisms. -/
@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom := (rfl)

/-- Constructing a categorical morphism preserves its underlying fan morphism. -/
@[simp]
theorem hom_ofHom (f : FanHom X.fan Y.fan) : (ofHom f).hom = f := (rfl)

/-- A categorical morphism is recovered from its underlying fan morphism. -/
@[simp]
theorem ofHom_hom (f : X ⟶ Y) : ofHom f.hom = f := (rfl)

/-- Converting the identity fan morphism gives the identity categorical morphism. -/
@[simp]
theorem ofHom_id : ofHom (FanHom.id X.fan) = 𝟙 X := (rfl)

/-- Converting a composite fan morphism gives the composite categorical morphism. -/
@[simp]
theorem ofHom_comp (f : FanHom X.fan Y.fan) (g : FanHom Y.fan Z.fan) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := (rfl)

/-- Categorical morphisms of fans are equal if their underlying fan morphisms agree. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

/-- The functor taking a fan to its integral lattice and a fan morphism to its map of integral
vectors. -/
def forgetLattice : FanCat.{u} ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of X.N
  map f := AddCommGrpCat.ofHom f.hom.latticeMap

/-- A fan morphism is determined by its map of integral vectors, so `forgetLattice` is faithful. -/
instance : forgetLattice.{u}.Faithful where
  map_injective h := hom_ext <| FanHom.ext <| congrArg AddCommGrpCat.Hom.hom h

end FanCat

/-! ### Isomorphisms and fan equivalences -/

namespace FanHom

variable {N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup V]
  [AddCommGroup V'] [Module ℝ V] [Module ℝ V'] {i : N →+ V} {i' : N' →+ V'}
  {Φ : Fan i} {Ψ : Fan i'}

/-- A fan morphism whose real-linear map has a left inverse underlying a fan morphism back carries
every cone of its source to a cone of its target. -/
theorem map_mem_cones_of_comp_eq_id (f : FanHom Φ Ψ) (g : FanHom Ψ Φ)
    (hgf : g.realMap ∘ₗ f.realMap = LinearMap.id) (hfg : f.realMap ∘ₗ g.realMap = LinearMap.id)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) : σ.map f.realMap ∈ Ψ.cones := by
  obtain ⟨τ, hτ, hστ⟩ := f.map_cone hσ
  obtain ⟨ρ, hρ, hτρ⟩ := g.map_cone hτ
  have hinj : Function.Injective f.realMap := Function.LeftInverse.injective (g := g.realMap)
    fun x ↦ congrArg (· x) hgf
  have hσρ : σ ≤ ρ := by
    have h : (σ.map f.realMap).map g.realMap ≤ ρ := (Submodule.map_mono hστ).trans hτρ
    rwa [PointedCone.map_map, hgf, PointedCone.map_id] at h
  have hτfρ : τ ≤ ρ.map f.realMap := by
    have h : (τ.map g.realMap).map f.realMap ≤ ρ.map f.realMap := Submodule.map_mono hτρ
    rwa [PointedCone.map_map, hfg, PointedCone.map_id] at h
  have hface := (Φ.isFaceOf_of_le hρ hσ hσρ).map f.realMap hinj
  exact Ψ.mem_of_isFaceOf hτ
    ⟨hστ, fun hx hy ha h ↦ hface.mem_of_smul_add_mem (hτfρ hx) (hτfρ hy) ha h⟩

end FanHom

namespace FanEquiv

variable {N N' V V' : Type u} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup V]
  [AddCommGroup V'] [Module ℝ V] [Module ℝ V'] {i : N →+ V} {i' : N' →+ V'}
  {Φ : Fan i} {Ψ : Fan i'}

/-- A fan equivalence gives an isomorphism of bundled fans. -/
def toIso (e : FanEquiv Φ Ψ) : FanCat.of Φ ≅ FanCat.of Ψ where
  hom := FanCat.ofHom e.toFanHom
  inv := FanCat.ofHom e.symm.toFanHom
  hom_inv_id := by
    rw [← FanCat.ofHom_comp, ← toFanHom_trans, self_trans_symm, toFanHom_refl]
    rfl
  inv_hom_id := by
    rw [← FanCat.ofHom_comp, ← toFanHom_trans, symm_trans_self, toFanHom_refl]
    rfl

/-- The forward morphism of the isomorphism of a fan equivalence is its fan morphism. -/
@[simp]
theorem toIso_hom_hom (e : FanEquiv Φ Ψ) : e.toIso.hom.hom = e.toFanHom := (rfl)

/-- The inverse morphism of the isomorphism of a fan equivalence is the inverse fan morphism. -/
@[simp]
theorem toIso_inv_hom (e : FanEquiv Φ Ψ) : e.toIso.inv.hom = e.symm.toFanHom := (rfl)

end FanEquiv

namespace FanCat

variable {X Y : FanCat.{u}}

/-- The real-linear maps of an isomorphism of bundled fans compose to the identity. -/
theorem realMap_inv_comp_realMap_hom (e : X ≅ Y) :
    e.inv.hom.realMap ∘ₗ e.hom.hom.realMap = LinearMap.id := by
  simpa only [hom_comp, hom_id, FanHom.comp_realMap, FanHom.id_realMap] using
    congrArg (fun f ↦ (Hom.hom f).realMap) e.hom_inv_id

/-- The lattice maps of an isomorphism of bundled fans compose to the identity. -/
theorem latticeMap_inv_comp_latticeMap_hom (e : X ≅ Y) :
    e.inv.hom.latticeMap.comp e.hom.hom.latticeMap = AddMonoidHom.id X.N := by
  simpa only [hom_comp, hom_id, FanHom.comp_latticeMap, FanHom.id_latticeMap] using
    congrArg (fun f ↦ (Hom.hom f).latticeMap) e.hom_inv_id

end FanCat

/-- An isomorphism of bundled fans gives a fan equivalence. -/
def _root_.CategoryTheory.Iso.toFanEquiv {X Y : FanCat.{u}} (e : X ≅ Y) :
    FanEquiv X.fan Y.fan where
  latticeEquiv := AddMonoidHom.toAddEquiv e.hom.hom.latticeMap e.inv.hom.latticeMap
    (FanCat.latticeMap_inv_comp_latticeMap_hom e)
    (FanCat.latticeMap_inv_comp_latticeMap_hom e.symm)
  realEquiv := LinearEquiv.ofLinearMap e.hom.hom.realMap e.inv.hom.realMap
    (FanCat.realMap_inv_comp_realMap_hom e.symm) (FanCat.realMap_inv_comp_realMap_hom e)
  map_lattice := e.hom.hom.map_lattice
  map_mem σ := by
    have hgf := FanCat.realMap_inv_comp_realMap_hom e
    have hfg := FanCat.realMap_inv_comp_realMap_hom e.symm
    refine ⟨fun h ↦ ?_, e.hom.hom.map_mem_cones_of_comp_eq_id e.inv.hom hgf hfg⟩
    have := e.inv.hom.map_mem_cones_of_comp_eq_id e.hom.hom hfg hgf h
    rwa [LinearEquiv.toLinearMap_ofLinearMap, PointedCone.map_map, hgf, PointedCone.map_id] at this

/-- The fan morphism of the fan equivalence of an isomorphism is its forward morphism. -/
@[simp]
theorem _root_.CategoryTheory.Iso.toFanEquiv_toFanHom {X Y : FanCat.{u}} (e : X ≅ Y) :
    e.toFanEquiv.toFanHom = e.hom.hom :=
  FanHom.ext (by rw [FanEquiv.toFanHom_latticeMap]; rfl)

/-- Converting a fan equivalence to an isomorphism and back recovers it. -/
@[simp]
theorem FanEquiv.toIso_toFanEquiv {N N' V V' : Type u} [AddCommGroup N] [AddCommGroup N']
    [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V'] {i : N →+ V} {i' : N' →+ V'}
    {Φ : Fan i} {Ψ : Fan i'} (e : FanEquiv Φ Ψ) : e.toIso.toFanEquiv = e :=
  FanEquiv.ext <| AddEquiv.ext fun n ↦ by
    simp [CategoryTheory.Iso.toFanEquiv]

/-- Converting an isomorphism of bundled fans to a fan equivalence and back recovers it. -/
@[simp]
theorem _root_.CategoryTheory.Iso.toFanEquiv_toIso {X Y : FanCat.{u}} (e : X ≅ Y) :
    e.toFanEquiv.toIso = e :=
  Iso.ext <| FanCat.hom_ext <| e.toFanEquiv_toFanHom

end TauCeti.Toric
