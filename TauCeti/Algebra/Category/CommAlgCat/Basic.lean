/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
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
* `TauCeti.CommAlgCat.subsingleton_of_surjective_pi` gives disjointness of distinct factors
  in a product decomposition.
* `CommAlgCat.forgetSMul`: scaling by `l ∈ k`, a natural endomorphism of `forget (CommAlgCat k)`.
* `TauCeti.CommAlgCat.constantCurve`: the constant curve in a functor `G` on commutative algebras
  with a given value. Here a *curve* is a natural transformation from `forget (CommAlgCat k)`, the
  functor of points of the affine line, to `G`.
* `TauCeti.CommAlgCat.app_mem_of_app_X_mem`: a curve lies in a subfunctor if its value at the
  coordinate `X ∈ k[X]` does.
-/

public section

open CategoryTheory Limits Opposite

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
    exact ⟨.ofFaithful (forget (CommAlgCat.{v} k)) hc
      (fun s ↦ ofHom {
        toFun := hc.lift ((forget (CommAlgCat.{v} k)).mapCone s)
        map_one' := hext fun j ↦ by simp [hfac]
        map_mul' _ _ := hext fun j ↦ by simp [hfac]
        map_zero' := hext fun j ↦ by simp [hfac]
        map_add' _ _ := hext fun j ↦ by simp [hfac]
        commutes' _ := hext fun j ↦ by simp [hfac] })
      fun _ ↦ rfl⟩⟩⟩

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

/-! ### Curves in functors on commutative algebras -/

section Curve

variable {G : CommAlgCat.{u} k ⥤ Type u}

/-- A curve lies in the subfunctor `F` as soon as its value at the coordinate `X` of the affine line
does. -/
theorem app_mem_of_app_X_mem {F : Subfunctor G} {c : forget (CommAlgCat.{u} k) ⟶ G}
    (hc : c.app (.of k (Polynomial k)) (Polynomial.X : Polynomial k) ∈ F.obj _)
    (A : CommAlgCat.{u} k) (a : A) : c.app A a ∈ F.obj A := by
  let φ : CommAlgCat.of k (Polynomial k) ⟶ A := CommAlgCat.ofHom (Polynomial.aeval a)
  have h := NatTrans.naturality_apply c φ (Polynomial.X : Polynomial k)
  have hX : (forget (CommAlgCat.{u} k)).map φ (Polynomial.X : Polynomial k) = a :=
    Polynomial.aeval_X a
  rw [hX] at h
  exact h ▸ F.map φ hc

/-- The constant curve in `G` with value `x`. -/
noncomputable def constantCurve (x : G.obj (.of k k)) : forget (CommAlgCat.{u} k) ⟶ G where
  app A := ↾fun _ ↦ G.map (CommAlgCat.ofHom (Algebra.ofId k A)) x
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro _
    refine Eq.trans ?_ (Functor.map_comp_apply G (CommAlgCat.ofHom (Algebra.ofId k A)) f x)
    exact congrArg (G.map · x) (CommAlgCat.hom_ext (Subsingleton.elim _ _))

/-- The value of the constant curve on `A`-points is the image of `x` in `G(A)`. -/
@[simp]
theorem constantCurve_app (x : G.obj (.of k k)) (A : CommAlgCat.{u} k) (a : A) :
    dsimp% (constantCurve x).app A a = G.map (CommAlgCat.ofHom (Algebra.ofId k A)) x := (rfl)

end Curve

/-- Distinct factors of a surjective map to a product of algebras have zero overlap.
Any algebra receiving maps from both factors that agree on the source is trivial. -/
lemma subsingleton_of_surjective_pi {ι : Type*} {C : CommAlgCat.{v} k}
    {B : ι → CommAlgCat.{v} k} (π : ∀ i, C ⟶ B i)
    (hπ : Function.Surjective (RingHom.pi fun i ↦ (π i).hom.toRingHom))
    {i j : ι} (hij : i ≠ j) {Y : (CommAlgCat.{v} k)ᵒᵖ}
    {a : Y ⟶ op (B i)} {b : Y ⟶ op (B j)} (hab : a ≫ (π i).op = b ≫ (π j).op) :
    Subsingleton Y.unop := by
  classical
  -- Lift the characteristic idempotent of the i-th factor.
  obtain ⟨c, hc⟩ := hπ (Pi.single i 1)
  have hab' := congrArg (fun g ↦ g.unop c) hab
  simp only [unop_comp, Quiver.Hom.unop_op, _root_.CommAlgCat.hom_comp, AlgHom.comp_apply] at hab'
  have hci : π i c = 1 := (congrFun hc i).trans (Pi.single_eq_same i 1)
  have hcj : π j c = 0 := (congrFun hc j).trans (Pi.single_eq_of_ne' hij 1)
  rw [hci, hcj, map_one, map_zero] at hab'
  exact subsingleton_of_zero_eq_one hab'.symm

/-- The forgetful functor from commutative algebras to algebras is full. -/
instance full_forget₂AlgCat : (forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k)).Full where
  map_surjective f := ⟨CommAlgCat.ofHom f.hom, rfl⟩

end TauCeti.CommAlgCat
