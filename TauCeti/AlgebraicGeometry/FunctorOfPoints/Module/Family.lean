/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Pseudofunctor
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ExtendScalars
public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal

/-!
# The module pseudofunctor on the affine test category

The affine test category of the algebraic sites is `(CommAlgCat R)ᵒᵖ`: an algebra map `A ⟶ B` is
the map of test objects `Spec B ⟶ Spec A`, so pseudofunctorial pullback goes from the fibre at `A`
to the fibre at `B`. Restricting Mathlib's `CommRingCat.moduleCatExtendScalarsPseudofunctor`
along `(CommAlgCat R)ᵒᵖᵒᵖ ⥤ CommRingCat` gives the module pseudofunctor `moduleFamily R` on this
category. Its fibre at `A` is `ModuleCat A`, pullback along `φ : A ⟶ B` is extension of scalars
`B ⊗_A -`, and its composition isomorphism for `A ⟶ B ⟶ D` is
`ModuleCat.extendScalarsComp : D ⊗_A M ≅ D ⊗_B (B ⊗_A M)`, which sends `1 ⊗ m` to
`1 ⊗ (1 ⊗ m)` (`ModuleCat.extendScalarsComp_hom_app_one_tmul`).

Restricting `TauCeti.CommRingCat.moduleCatAdjPseudofunctor` in the same way gives `moduleAdjFamily
R`, with values in `Adj Cat`: pullback along `φ` is the adjunction between extension and restriction
of scalars. Its left adjoints, identity and composition isomorphisms are those of `moduleFamily R`.
This is the form used to compare descent data with coalgebras.

If the algebras lie in the universe of `R`, the fibres of `moduleFamily R` are symmetric monoidal
for the tensor product over `A`, extension of scalars is braided monoidal, and `moduleFamily R` is a
monoidal pseudofunctor (`CategoryTheory.Pseudofunctor.IsMonoidal`).

## Main declarations

* `TauCeti.CommAlgCat.moduleFamily`: the module pseudofunctor on `(CommAlgCat R)ᵒᵖ`.
* `TauCeti.CommAlgCat.moduleAdjFamily`: its lift to adjunctions between extension and restriction
  of scalars.
* `TauCeti.CommAlgCat.moduleFamily_mapComp'_hom_app` and its `inv` version: the composition
  isomorphisms of `moduleFamily R` at arbitrary factorizations `f ≫ g = fg` are
  `ModuleCat.extendScalarsComp'`.
* `TauCeti.CommAlgCat.moduleAdjFamily_comp_forget₁_mapComp'_hom_app` and its `inv` version: the
  composition isomorphisms of `moduleAdjFamily R` at arbitrary factorizations `f ≫ g = fg` are
  `ModuleCat.extendScalarsComp'`.
-/

public section

universe v u

open CategoryTheory Opposite Bicategory ModuleCat

namespace TauCeti.CommAlgCat

variable (R : Type u) [CommRing R]

/-- The module pseudofunctor on the affine test category `(CommAlgCat R)ᵒᵖ`: the restriction of
`CommRingCat.moduleCatExtendScalarsPseudofunctor`. Its fibre at `A` is `ModuleCat A` and pullback
along an algebra map is extension of scalars. -/
-- The body is exposed so that the fibres and pullback functors are definitionally `ModuleCat A`
-- and extension of scalars, as needed to state the lemmas below.
@[expose]
noncomputable def moduleFamily : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ ⥤ᵖ Cat :=
  ((unopUnop (CommAlgCat.{v} R) ⋙ forget₂ (CommAlgCat.{v} R) CommRingCat.{v}).toPseudofunctor).comp
    CommRingCat.moduleCatExtendScalarsPseudofunctor

/-- The module pseudofunctor on `(CommAlgCat R)ᵒᵖ` with values in `Adj Cat`: the restriction of
`TauCeti.CommRingCat.moduleCatAdjPseudofunctor`. Pullback along an algebra map is the adjunction
between extension and restriction of scalars. -/
-- The body is exposed for the same reason as that of `moduleFamily`.
@[expose]
noncomputable def moduleAdjFamily : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ ⥤ᵖ Adj Cat :=
  ((unopUnop (CommAlgCat.{v} R) ⋙ forget₂ (CommAlgCat.{v} R) CommRingCat.{v}).toPseudofunctor).comp
    TauCeti.CommRingCat.moduleCatAdjPseudofunctor

variable {R}

@[simp]
lemma moduleFamily_obj (S : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ) :
    (moduleFamily R).obj S = Cat.of (ModuleCat.{v} S.as.unop.unop) :=
  rfl

@[simp]
lemma moduleFamily_map {S T : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ} (f : S ⟶ T) :
    (moduleFamily R).map f = (extendScalars f.as.unop.unop.hom.toRingHom).toCatHom :=
  rfl

@[simp]
lemma moduleFamily_mapId (S : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ) :
    (moduleFamily R).mapId S = Cat.Hom.isoMk (extendScalarsId S.as.unop.unop) :=
  rfl

@[simp]
lemma moduleFamily_mapComp {S T U : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ} (f : S ⟶ T)
    (g : T ⟶ U) :
    (moduleFamily R).mapComp f g = Cat.Hom.isoMk
      (extendScalarsComp f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom) :=
  rfl

/-- The composition isomorphisms of `moduleFamily R` at an arbitrary factorization `f ≫ g = fg` are
`ModuleCat.extendScalarsComp'` (hom part). -/
@[simp]
lemma moduleFamily_mapComp'_hom_app
    {S T U : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ} (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U)
    (h : f ≫ g = fg) (N : (moduleFamily R).obj S) :
    ((moduleFamily R).mapComp' f g fg h).hom.toNatTrans.app N =
      (extendScalarsComp' f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom
        fg.as.unop.unop.hom.toRingHom (by subst h; rfl)).hom.app N := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- `mapComp f g` is `extendScalarsComp` by definition (`moduleFamily_mapComp`).
  exact (congrArg (fun e ↦ e.hom.app N)
    (extendScalarsComp'_rfl f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom)).symm

/-- The composition isomorphisms of `moduleFamily R` at an arbitrary factorization `f ≫ g = fg` are
`ModuleCat.extendScalarsComp'` (inv part). -/
@[simp]
lemma moduleFamily_mapComp'_inv_app
    {S T U : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ} (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U)
    (h : f ≫ g = fg) (N : (moduleFamily R).obj S) :
    ((moduleFamily R).mapComp' f g fg h).inv.toNatTrans.app N =
      (extendScalarsComp' f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom
        fg.as.unop.unop.hom.toRingHom (by subst h; rfl)).inv.app N := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- `mapComp f g` is `extendScalarsComp` by definition (`moduleFamily_mapComp`).
  exact (congrArg (fun e ↦ e.inv.app N)
    (extendScalarsComp'_rfl f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom)).symm

@[simp]
lemma moduleAdjFamily_obj (S : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ) :
    (moduleAdjFamily R).obj S = .mk (Cat.of (ModuleCat.{v} S.as.unop.unop)) :=
  rfl

@[simp]
lemma moduleAdjFamily_map {S T : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ} (f : S ⟶ T) :
    (moduleAdjFamily R).map f = .mk (extendRestrictScalarsAdj f.as.unop.unop.hom.toRingHom).toCat :=
  rfl

@[simp]
lemma moduleAdjFamily_mapId_hom_τl (S : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ) :
    ((moduleAdjFamily R).mapId S).hom.τl = ((moduleFamily R).mapId S).hom :=
  rfl

@[simp]
lemma moduleAdjFamily_mapId_inv_τl (S : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ) :
    ((moduleAdjFamily R).mapId S).inv.τl = ((moduleFamily R).mapId S).inv :=
  rfl

@[simp]
lemma moduleAdjFamily_mapId_hom_τr (S : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ) :
    ((moduleAdjFamily R).mapId S).hom.τr = (Cat.Hom.isoMk (restrictScalarsId S.as.unop.unop)).inv :=
  rfl

@[simp]
lemma moduleAdjFamily_mapId_inv_τr (S : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ) :
    ((moduleAdjFamily R).mapId S).inv.τr = (Cat.Hom.isoMk (restrictScalarsId S.as.unop.unop)).hom :=
  rfl

@[simp]
lemma moduleAdjFamily_mapComp_hom_τl {S T U : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ}
    (f : S ⟶ T) (g : T ⟶ U) :
    ((moduleAdjFamily R).mapComp f g).hom.τl = ((moduleFamily R).mapComp f g).hom :=
  rfl

@[simp]
lemma moduleAdjFamily_mapComp_inv_τl {S T U : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ}
    (f : S ⟶ T) (g : T ⟶ U) :
    ((moduleAdjFamily R).mapComp f g).inv.τl = ((moduleFamily R).mapComp f g).inv :=
  rfl

@[simp]
lemma moduleAdjFamily_mapComp_hom_τr {S T U : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ}
    (f : S ⟶ T) (g : T ⟶ U) :
    ((moduleAdjFamily R).mapComp f g).hom.τr = (Cat.Hom.isoMk
      (restrictScalarsComp f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom)).inv :=
  rfl

@[simp]
lemma moduleAdjFamily_mapComp_inv_τr {S T U : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ}
    (f : S ⟶ T) (g : T ⟶ U) :
    ((moduleAdjFamily R).mapComp f g).inv.τr = (Cat.Hom.isoMk
      (restrictScalarsComp f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom)).hom :=
  rfl

/-- The composition isomorphisms of `moduleAdjFamily R` at an arbitrary factorization
`f ≫ g = fg` are `ModuleCat.extendScalarsComp'` (hom part). -/
@[simp]
lemma moduleAdjFamily_comp_forget₁_mapComp'_hom_app
    {S T U : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ} (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U)
    (h : f ≫ g = fg) (N : ((moduleAdjFamily R).comp Adj.forget₁).obj S) :
    (((moduleAdjFamily R).comp Adj.forget₁).mapComp' f g fg h).hom.toNatTrans.app N =
      (extendScalarsComp' f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom
        fg.as.unop.unop.hom.toRingHom (by subst h; rfl)).hom.app N := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact (congrArg (fun e ↦ e.hom.app N)
    (extendScalarsComp'_rfl f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom)).symm

/-- The composition isomorphisms of `moduleAdjFamily R` at an arbitrary factorization
`f ≫ g = fg` are `ModuleCat.extendScalarsComp'` (inv part). -/
@[simp]
lemma moduleAdjFamily_comp_forget₁_mapComp'_inv_app
    {S T U : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ} (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U)
    (h : f ≫ g = fg) (N : ((moduleAdjFamily R).comp Adj.forget₁).obj S) :
    (((moduleAdjFamily R).comp Adj.forget₁).mapComp' f g fg h).inv.toNatTrans.app N =
      (extendScalarsComp' f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom
        fg.as.unop.unop.hom.toRingHom (by subst h; rfl)).inv.app N := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact (congrArg (fun e ↦ e.inv.app N)
    (extendScalarsComp'_rfl f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom)).symm

/-! ### Tensor products -/

section Monoidal

/-- The fibre of `moduleFamily R` at `A` is monoidal for the tensor product over `A`. -/
noncomputable instance (S : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) :
    MonoidalCategory ((moduleFamily R).obj S) :=
  inferInstanceAs (MonoidalCategory (ModuleCat.{u} S.as.unop.unop))

/-- The fibre of `moduleFamily R` at `A` is symmetric for the tensor product over `A`. -/
noncomputable instance (S : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) :
    SymmetricCategory ((moduleFamily R).obj S) :=
  inferInstanceAs (SymmetricCategory (ModuleCat.{u} S.as.unop.unop))

/-- Pullback in `moduleFamily R` is braided monoidal, as extension of scalars is. -/
noncomputable instance {S T : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ} (f : S ⟶ T) :
    ((moduleFamily R).map f).toFunctor.Braided :=
  inferInstanceAs (ModuleCat.extendScalars.{u, u, u} f.as.unop.unop.hom.toRingHom).Braided

/-- The unit and composition isomorphisms of extension of scalars are monoidal, so
`moduleFamily R` is a monoidal pseudofunctor. -/
instance : (moduleFamily.{u} R).IsMonoidal :=
  .of_natTrans
    (fun S ↦ inferInstanceAs
      (NatTrans.IsMonoidal (ModuleCat.extendScalarsId.{u} S.as.unop.unop).hom))
    (fun f g ↦ inferInstanceAs (NatTrans.IsMonoidal (ModuleCat.extendScalarsComp.{u}
      f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom).hom))

end Monoidal

end TauCeti.CommAlgCat
