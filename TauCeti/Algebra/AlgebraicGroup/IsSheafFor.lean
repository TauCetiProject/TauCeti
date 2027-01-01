/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.Algebra.Category.CommAlgCat.TensorModule
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.StructureSheaf

/-!
# Points of a Hopf algebra in a sheaf of algebras

Let `P` be a presheaf of commutative `k`-algebras on a category `C`, and let `H` be a Hopf algebra
over `k`. The points of `H` in `P` form the presheaf of groups `X ↦ (H →ₐ[k] P(X))`. This file
shows that if the presheaf of sets underlying `P` is a sheaf, for a presieve or for a Grothendieck
topology, then so is the presheaf of sets underlying the points. A compatible family of algebra maps
`H →ₐ[k] P(Xᵢ)` is glued value by value: for each `h : H` the values at `h` glue to one element of
`P(X)`, and the result is an algebra map in `h` because sections of a sheaf are determined locally.

There is no finiteness condition on `H`, and `H`, `k` and the values of `P` may live in different
universes.

In particular this applies to the sheaf of algebras `A ↦ A` on the affine site of a commutative
ring: the points of `H` in commutative algebras over a `k`-algebra form an fpqc sheaf of groups.

## Main results

* `CategoryTheory.Presieve.IsSheafFor.comp_pointsFunctor`: the sheaf condition for one presieve.
* `CategoryTheory.Presieve.IsSheaf.comp_pointsFunctor`: the sheaf condition for a topology.
* `TauCeti.HopfAlgebra.restrictScalars_pointsFunctor_map_apply`: the restriction maps of the
  presheaf of points in commutative algebras over a `k`-algebra `R`.
* `TauCeti.HopfAlgebra.isSheaf_restrictScalars_pointsFunctor`: the points of a Hopf algebra over `k`
  are an fpqc sheaf of groups on the affine site of every ring `R` over `k`.
* `TauCeti.HopfAlgebra.restrictScalarsPointsSheaf R H hJ`: this sheaf, for a topology `J` coarser
  than the fpqc topology.
-/

public section

open CategoryTheory Opposite TauCeti.HopfAlgebra

universe u v w

namespace CategoryTheory.Presieve

variable {C : Type*} [Category* C] {k : Type u} [CommRing k] {P : Cᵒᵖ ⥤ CommAlgCat.{w} k}

/-- **Points in a sheaf of algebras glue.** If the presheaf of sets underlying a presheaf `P` of
commutative `k`-algebras is a sheaf for the presieve `S`, then so is the presheaf `X ↦ H(P(X))` of
points of a Hopf algebra `H`. -/
theorem IsSheafFor.comp_pointsFunctor {X : C} {S : Presieve X}
    (hS : S.IsSheafFor (P ⋙ forget (CommAlgCat k))) (H : Type v) [Semiring H] [HopfAlgebra k H] :
    S.IsSheafFor ((P ⋙ pointsFunctor (R := k) (H := H)) ⋙ forget GrpCat) := by
  intro x hx
  -- The points `x f hf`, as algebra maps.
  let φ ⦃Y : C⦄ (f : Y ⟶ X) (hf : S f) : H →ₐ[k] P.obj (op Y) := WithConv.ofConv (x f hf)
  -- The values of the points at a fixed `h : H` are a compatible family in `P`.
  have hφ (h : H) : FamilyOfElements.Compatible (P := P ⋙ forget (CommAlgCat k))
      fun Y f (hf : S f) ↦ φ f hf h := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e ↦
    (pointsFunctor_map_apply_apply (P.map g₁.op) (x f₁ h₁) h).symm.trans
      ((congrArg (fun p : WithConv (H →ₐ[k] P.obj (op Z)) ↦ p.ofConv h)
        (hx g₁ g₂ h₁ h₂ e)).trans (pointsFunctor_map_apply_apply (P.map g₂.op) (x f₂ h₂) h))
  choose ψ hψ _ using fun h ↦ hS _ (hφ h)
  have hψ' (h : H) ⦃Y : C⦄ (f : Y ⟶ X) (hf : S f) : (P.map f.op).hom (ψ h) = φ f hf h :=
    hψ h f hf
  -- Two sections of `P` over `X` are equal if their restrictions along `S` are.
  have hext {a b : P.obj (op X)}
      (hab : ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → (P.map f.op).hom a = (P.map f.op).hom b) : a = b :=
    hS.isSeparatedFor.ext fun Y f hf ↦ hab f hf
  let Ψ : H →ₐ[k] P.obj (op X) :=
    { toFun := ψ
      map_one' := hext fun Y f hf ↦ by rw [hψ' _ f hf, map_one, map_one]
      map_mul' := fun a b ↦ hext fun Y f hf ↦ by simp only [map_mul, hψ' _ f hf]
      map_zero' := hext fun Y f hf ↦ by rw [hψ' _ f hf, map_zero, map_zero]
      map_add' := fun a b ↦ hext fun Y f hf ↦ by simp only [map_add, hψ' _ f hf]
      commutes' := fun r ↦ hext fun Y f hf ↦ by
        rw [hψ' _ f hf, AlgHom.commutes, AlgHom.commutes] }
  refine ⟨WithConv.toConv Ψ, fun Y f hf ↦ WithConv.ofConv_injective <| AlgHom.ext fun h ↦
    (pointsFunctor_map_apply_apply (P.map f.op) (WithConv.toConv Ψ) h).trans (hψ' h f hf),
    fun g hg ↦ WithConv.ofConv_injective <| AlgHom.ext fun h ↦ hext fun Y f hf ↦ ?_⟩
  exact ((pointsFunctor_map_apply_apply (P.map f.op) g h).symm.trans
    (congrArg (fun p : WithConv (H →ₐ[k] P.obj (op Y)) ↦ p.ofConv h) (hg f hf))).trans
      (hψ' h f hf).symm

/-- **Points in a sheaf of algebras form a sheaf.** If the presheaf of sets underlying a presheaf
`P` of commutative `k`-algebras is a sheaf for the topology `J`, then so is the presheaf
`X ↦ H(P(X))` of points of a Hopf algebra `H`. -/
theorem IsSheaf.comp_pointsFunctor {J : GrothendieckTopology C}
    (hP : IsSheaf J (P ⋙ forget (CommAlgCat k))) (H : Type v) [Semiring H] [HopfAlgebra k H] :
    IsSheaf J ((P ⋙ pointsFunctor (R := k) (H := H)) ⋙ forget GrpCat) :=
  fun _ S hS ↦ (hP S hS).comp_pointsFunctor H

end CategoryTheory.Presieve

section

attribute [local instance 10] CommAlgCat.baseAlgebra
attribute [local instance] CommAlgCat.baseScalarTower

/-- Let `R` be a commutative `k`-algebra and `H` a Hopf algebra over `k`. The presheaf of groups
`A ↦ (H →ₐ[k] A)` on the affine site of commutative `R`-algebras restricts a point along a map
`g : A → A'` of `R`-algebras to its composite with `g`. -/
-- Not `@[simp]`: `Functor.comp_map` rewrites the left-hand side; use it by name.
theorem TauCeti.HopfAlgebra.restrictScalars_pointsFunctor_map_apply {k : Type w} [CommRing k]
    {R : Type u} [CommRing R] [Algebra k R] (H : Type v) [Semiring H] [HopfAlgebra k H]
    {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ} (f : X ⟶ Y) (x : WithConv (H →ₐ[k] X.unop.unop)) :
    ((CommAlgCat.restrictScalars.{u} (algebraMap k R)).op.op ⋙ unopUnop _ ⋙
      pointsFunctor (R := k) (H := H)).map f x =
        AlgHom.mapValue (f.unop.unop.hom.restrictScalars k) x :=
  -- By definition, `CommAlgCat.restrictScalars` equips an `R`-algebra with the structure
  -- `CommAlgCat.baseAlgebra` of a `k`-algebra, and sends a map `g` to `g.restrictScalars k`.
  pointsFunctor_map_eq_mapValue
    ((CommAlgCat.restrictScalars.{u} (algebraMap k R)).map f.unop.unop) x

end

/-- **The points of a Hopf algebra form an fpqc sheaf of groups.** Let `f : k → R` be a homomorphism
of commutative rings and `H` a Hopf algebra over `k`. The presheaf of groups `A ↦ (H →ₐ[k] A)` on
the affine site of commutative `R`-algebras is a sheaf for every topology `J` coarser than the fpqc
topology. -/
theorem TauCeti.HopfAlgebra.isSheaf_restrictScalars_pointsFunctor {k : Type w} [CommRing k]
    {R : Type u} [CommRing R] (f : k →+* R) (H : Type v) [Semiring H] [HopfAlgebra k H]
    {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ} (hJ : J ≤ TauCeti.CommAlgCat.fpqcTopology R) :
    Presheaf.IsSheaf J ((CommAlgCat.restrictScalars.{u} f).op.op ⋙ unopUnop _ ⋙
      pointsFunctor (R := k) (H := H)) := by
  refine Presheaf.isSheaf_of_isSheaf_comp J _ (forget GrpCat) <|
    (isSheaf_iff_isSheaf_of_type _ _).mpr <| Presieve.IsSheaf.comp_pointsFunctor
      (P := unopUnop _ ⋙ CommAlgCat.restrictScalars.{u} f) ?_ H
  -- The presheaf of sets underlying `A ↦ A` is the one of `isSheaf_forget_fpqcTopology`, because
  -- restriction of scalars does not change the underlying sets.
  exact Presieve.isSheaf_of_le _ hJ <|
    (isSheaf_iff_isSheaf_of_type _ _).mp (TauCeti.CommAlgCat.isSheaf_forget_fpqcTopology R)

namespace TauCeti.HopfAlgebra

variable {k : Type w} [CommRing k] (R : Type u) [CommRing R] [Algebra k R] (H : Type v)
  [Semiring H] [HopfAlgebra k H] {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}

/-- The sheaf of groups `A ↦ (H →ₐ[k] A)` of points of a Hopf algebra `H` over `k`, on the affine
site of a commutative `k`-algebra `R`, for a topology `J` coarser than the fpqc topology. -/
@[expose, simps -isSimp]
noncomputable def restrictScalarsPointsSheaf (hJ : J ≤ CommAlgCat.fpqcTopology R) :
    Sheaf J GrpCat.{max v u} :=
  ⟨(CommAlgCat.restrictScalars.{u} (algebraMap k R)).op.op ⋙ unopUnop _ ⋙
      pointsFunctor (R := k) (H := H),
    isSheaf_restrictScalars_pointsFunctor (algebraMap k R) H hJ⟩

attribute [local instance 10] CommAlgCat.baseAlgebra
attribute [local instance] CommAlgCat.baseScalarTower

/-- The restriction maps of the sheaf of points are the composition with maps of algebras. -/
@[simp]
theorem restrictScalarsPointsSheaf_obj_map_apply (hJ : J ≤ CommAlgCat.fpqcTopology R)
    {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ} (f : X ⟶ Y) (x : WithConv (H →ₐ[k] X.unop.unop)) :
    (restrictScalarsPointsSheaf R H hJ).obj.map f x =
      AlgHom.mapValue (f.unop.unop.hom.restrictScalars k) x :=
  -- the presheaf underlying the sheaf is the one of the lemma by definition
  restrictScalars_pointsFunctor_map_apply H f x

end TauCeti.HopfAlgebra
