/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Basic facts about commutative algebras

A morphism `f : R ⟶ S` of commutative `k`-algebras makes `S` an `R`-algebra through
`f.hom.toRingHom.toAlgebra`. This file records the scalar tower `R → S → T` carried by these
algebra structures for morphisms `f : R ⟶ S`, `g : S ⟶ T` and `fg : R ⟶ T` with `f ≫ g = fg`.
The scalar tower `k → R → S` of a single morphism is Mathlib's `IsScalarTower.of_algHom f.hom`.

It also records that the forgetful functor from commutative `k`-algebras in any universe to
commutative rings reflects isomorphisms. Mathlib's `CommAlgCat.reflectsIsomorphisms_forget` covers
only algebras in the universe of `k`. In the same generality, the forgetful functor to types
reflects limits. The forgetful functor to algebras is full.

## Main statements

* `CommAlgCat.isScalarTower_toAlgebra_of_comp`: the scalar tower `R → S → T`.
* `CommAlgCat.reflectsIsomorphisms_forget₂CommRingCat`: the forgetful functor to commutative rings
  reflects isomorphisms.
* `CommAlgCat.reflectsLimitsOfSize_forget`: the forgetful functor to types reflects limits.
* `TauCeti.CommAlgCat.full_forget₂AlgCat`: the forgetful functor to algebras is full.
* `CommAlgCat.ofHom_isoEquivAlgEquiv` recovers the morphism of an isomorphism of algebras.
* `CommAlgCat.Hom.toRingHom_comp`: the ring map of a composite is the composite of the ring maps.
* `CommAlgCat.forgetSMul`: scaling by `l ∈ k`, a natural endomorphism of `forget (CommAlgCat k)`.
-/

public section

open CategoryTheory Limits

universe w w' v u

namespace CommAlgCat

variable {k : Type u} [CommRing k] {R S T : CommAlgCat.{v} k}

/-- The scalar tower `R → S → T` of the algebra structures given by morphisms `f : R ⟶ S`,
`g : S ⟶ T` and `fg : R ⟶ T` with `f ≫ g = fg`. -/
lemma isScalarTower_toAlgebra_of_comp (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg) :
    letI := f.hom.toRingHom.toAlgebra
    letI := g.hom.toRingHom.toAlgebra
    letI := fg.hom.toRingHom.toAlgebra
    IsScalarTower R S T :=
  letI := f.hom.toRingHom.toAlgebra
  letI := g.hom.toRingHom.toAlgebra
  letI := fg.hom.toRingHom.toAlgebra
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    subst h
    simp only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      CommAlgCat.hom_comp, AlgHom.comp_apply]

/-- The forgetful functor from commutative algebras to commutative rings reflects isomorphisms:
a morphism of algebras whose underlying ring map is an isomorphism is an isomorphism. -/
instance reflectsIsomorphisms_forget₂CommRingCat :
    (forget₂ (CommAlgCat.{v} k) CommRingCat.{v}).ReflectsIsomorphisms where
  reflects f _ :=
    let i := asIso ((forget CommRingCat.{v}).map ((forget₂ (CommAlgCat.{v} k) _).map f))
    (isoMk { f.hom, i.toEquiv with }).isIso_hom

/-- The forgetful functor from commutative algebras to types reflects limits. -/
instance reflectsLimitsOfSize_forget : ReflectsLimitsOfSize.{w, w'}
    (forget (CommAlgCat.{v} k)) where
  reflectsLimitsOfShape {J _} := ⟨fun {F} ↦ ⟨fun {c} hc ↦ by
    -- Elements of the limit are equal when all their projections are.
    have hext {x y : c.pt} (h : ∀ j, (c.π.app j).hom x = (c.π.app j).hom y) : x = y :=
      Concrete.isLimit_ext _ hc x y h
    have hfac (s : Cone F) (j : J) (x : s.pt) :
        (c.π.app j).hom (hc.lift ((forget (CommAlgCat.{v} k)).mapCone s) x) = (s.π.app j).hom x :=
      ConcreteCategory.congr_hom (hc.fac ((forget (CommAlgCat.{v} k)).mapCone s) j) x
    exact ⟨{
      lift s := ofHom {
        toFun := hc.lift ((forget (CommAlgCat.{v} k)).mapCone s)
        map_one' := hext fun j ↦ by simp [hfac]
        map_mul' _ _ := hext fun j ↦ by simp [hfac]
        map_zero' := hext fun j ↦ by simp [hfac]
        map_add' _ _ := hext fun j ↦ by simp [hfac]
        commutes' _ := hext fun j ↦ by simp [hfac] }
      fac s j := by ext x; exact hfac s j x
      uniq s m hm := by
        ext x
        exact hext fun j ↦ (congr($(hm j).hom x)).trans (hfac s j x).symm }⟩⟩⟩

/-- Bundling the forward map of the algebra equivalence associated to an isomorphism
recovers its forward morphism. -/
-- Simplify before the equivalence unfolds to the underlying algebra equivalence.
@[simp↓]
theorem ofHom_isoEquivAlgEquiv {X Y : Type v} [CommRing X] [Algebra k X]
    [CommRing Y] [Algebra k Y] (i : of k X ≅ of k Y) :
    ofHom (isoEquivAlgEquiv i).toAlgHom = i.hom := by
  have h := congrArg Iso.hom (isoEquivAlgEquiv.symm_apply_apply i)
  rw [isoEquivAlgEquiv_symm_apply, isoMk_hom] at h
  exact h

/-- The ring map underlying a composite of algebra maps is the composite of the ring maps. -/
lemma Hom.toRingHom_comp (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).hom.toRingHom = g.hom.toRingHom.comp f.hom.toRingHom := by
  simp only [hom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom]

/-- Scaling by `l`, a natural endomorphism of the forgetful functor `forget (CommAlgCat k)`. -/
noncomputable def forgetSMul (l : k) : forget (CommAlgCat.{v} k) ⟶ forget (CommAlgCat.{v} k) :=
  Functor.whiskerRight (l • 𝟙 (forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k) ⋙
    forget₂ (AlgCat.{v} k) (ModuleCat.{v} k))) (forget (ModuleCat.{v} k))

/-- The component of `forgetSMul l` at `A` multiplies by `l`. -/
@[simp]
theorem forgetSMul_app (l : k) (A : CommAlgCat.{v} k) :
    (forgetSMul l).app A = TypeCat.ofHom (fun a : A ↦ l • a) := by
  ext a; simp [forgetSMul]

end CommAlgCat

namespace TauCeti.CommAlgCat

variable {k : Type u} [CommRing k]

/-- The forgetful functor from commutative algebras to algebras is full. -/
instance full_forget₂AlgCat : (forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k)).Full where
  map_surjective f := ⟨CommAlgCat.ofHom f.hom, rfl⟩

end TauCeti.CommAlgCat
