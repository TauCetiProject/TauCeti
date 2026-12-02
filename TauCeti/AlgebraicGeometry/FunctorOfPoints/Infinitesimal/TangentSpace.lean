/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# Tangent spaces of functors of points via dual numbers

For a presheaf `F : (CommAlgCat R)ᵒᵖᵒᵖ ⥤ Type u` on the algebraic affine site, an
`R`-algebra `A` and a point `x : F(A)`, the tangent space of `F` at `x` is the fibre over `x` of
the map `F(A[ε]) → F(A)` induced by the projection `π_A : A[ε] → A`, `ε ↦ 0`. Here `A[ε]` is
Mathlib's `DualNumber A` and `π_A` is `TrivSqZeroExt.fstHom`.

## Main declarations

* `TauCeti.FunctorOfPoints.tangentSpace F x`: the tangent space of `F` at `x`.
* `TauCeti.FunctorOfPoints.tangentMap α x`: the differential of a natural transformation
  `α : F ⟶ G` at `x`, with `tangentMap_id` and `tangentMap_comp`.
* `TauCeti.FunctorOfPoints.tangentSpaceCorepresentableEquiv`: for the affine functor
  `h_B = yoneda.obj (op B)` and a point `x : B →ₐ[R] A`, tangent vectors at `x` are the
  `R`-derivations `B → A`, where `A` is a `B`-module through `x`.
* `TauCeti.FunctorOfPoints.tangentSpaceCorepresentableEquivKaehler`: the same tangent space is
  equivalent to `Ω[B⁄R] →ₗ[B] A`, by the universal property of Kähler differentials.
* `TauCeti.FunctorOfPoints.tangentSpaceCorepresentableModule`: the `A`-module structure on
  the affine tangent space transported from derivations, together with the linear versions
  `tangentSpaceCorepresentableLinearEquiv` and `tangentSpaceCorepresentableLinearEquivKaehler`.

The transported module structure is a definition rather than an instance: the intrinsic module
structure on the tangent space of an infinitesimally linear functor is the general structure,
and it is compared with this one on representable functors.

## References

* M. Demazure and P. Gabriel, *Groupes algébriques*, Tome I, Chapitre II, §4.
-/

@[expose] public section

open CategoryTheory Opposite TrivSqZeroExt

namespace TauCeti.FunctorOfPoints

universe u

variable {R : Type u} [CommRing R]

/-- The projection `π_A : A[ε] → A`, `ε ↦ 0`, as a morphism of `CommAlgCat R`. This is
Mathlib's `TrivSqZeroExt.fstHom` on `DualNumber A`. -/
abbrev dualNumberFst (A : CommAlgCat.{u} R) : CommAlgCat.of R (DualNumber A) ⟶ A :=
  CommAlgCat.ofHom (fstHom R A A)

/-- The tangent space of a presheaf `F` on the algebraic affine site at a point `x : F(A)`:
the elements of `F(A[ε])` lying over `x` along `π_A : A[ε] → A`. -/
def tangentSpace (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) : Type u :=
  {v : F.obj (op (op (CommAlgCat.of R (DualNumber A)))) // F.map (dualNumberFst A).op.op v = x}

namespace tangentSpace

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {A : CommAlgCat.{u} R} {x : F.obj (op (op A))}

/-- The underlying point of `F(A[ε])` of a tangent vector. -/
abbrev val (v : tangentSpace F x) : F.obj (op (op (CommAlgCat.of R (DualNumber A)))) :=
  Subtype.val v

/-- A tangent vector lies over its base point. -/
lemma map_val (v : tangentSpace F x) : F.map (dualNumberFst A).op.op v.val = x :=
  Subtype.property v

@[ext]
lemma ext {v w : tangentSpace F x} (h : v.val = w.val) : v = w :=
  Subtype.ext h

end tangentSpace

section tangentMap

variable {F G H : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {A : CommAlgCat.{u} R}

/-- The differential of a natural transformation `α : F ⟶ G` at a point `x : F(A)`: apply `α`
at `A[ε]`. -/
def tangentMap (α : F ⟶ G) (x : F.obj (op (op A))) :
    tangentSpace F x → tangentSpace G (α.app _ x) :=
  fun v ↦ ⟨α.app _ v.val, by rw [← NatTrans.naturality_apply, v.map_val]⟩

@[simp]
lemma tangentMap_val (α : F ⟶ G) (x : F.obj (op (op A))) (v : tangentSpace F x) :
    (tangentMap α x v).val = α.app _ v.val :=
  rfl

/-- The differential of the identity is the identity. -/
@[simp]
lemma tangentMap_id (x : F.obj (op (op A))) (v : tangentSpace F x) :
    tangentMap (𝟙 F) x v = v :=
  rfl

/-- The differential of a composite is the composite of the differentials. -/
lemma tangentMap_comp (α : F ⟶ G) (β : G ⟶ H) (x : F.obj (op (op A))) (v : tangentSpace F x) :
    tangentMap (α ≫ β) x v = tangentMap β (α.app _ x) (tangentMap α x v) :=
  rfl

end tangentMap

section Corepresentable

variable {B A : CommAlgCat.{u} R}

/-- An `A`-point of `h_B` is a morphism `B ⟶ A` of `R`-algebras. -/
abbrev corepresentablePoint (x : (yoneda.obj (op B)).obj (op (op A))) : B →ₐ[R] A :=
  x.unop.hom

/-- The tangent vectors at `x` of the affine functor `h_B` are the `R`-algebra maps
`B → A[ε]` lifting `x` along `π_A`. -/
def tangentSpaceCorepresentableEquivLift (x : (yoneda.obj (op B)).obj (op (op A))) :
    tangentSpace (yoneda.obj (op B)) x ≃
      {ψ : B →ₐ[R] DualNumber A // (fstHom R A A).comp ψ = corepresentablePoint x} where
  toFun v := ⟨v.val.unop.hom, congrArg (fun y : op A ⟶ op B ↦ y.unop.hom) v.map_val⟩
  invFun ψ := ⟨(CommAlgCat.ofHom ψ.val).op, Quiver.Hom.unop_inj (CommAlgCat.hom_ext ψ.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma tangentSpaceCorepresentableEquivLift_apply (x : (yoneda.obj (op B)).obj (op (op A)))
    (v : tangentSpace (yoneda.obj (op B)) x) :
    (tangentSpaceCorepresentableEquivLift x v).val = v.val.unop.hom :=
  rfl

/-- The `B`-algebra structure on `A` through the point `x : B →ₐ[R] A`. Not an instance: it
depends on the point. -/
abbrev corepresentablePointAlgebra (x : (yoneda.obj (op B)).obj (op (op A))) : Algebra B A :=
  (corepresentablePoint x).toRingHom.toAlgebra

/-- The algebra structure through a point of `h_B` makes `R → B → A` a scalar tower. -/
lemma corepresentablePoint_isScalarTower (x : (yoneda.obj (op B)).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    IsScalarTower R B A :=
  letI := corepresentablePointAlgebra x
  IsScalarTower.of_algHom (corepresentablePoint x)

/-- **The affine case.** Tangent vectors of the affine functor `h_B = yoneda.obj (op B)` at a
point `x : B →ₐ[R] A` are the `R`-derivations `B → A`, for the `B`-module structure on `A`
through `x`. -/
noncomputable def tangentSpaceCorepresentableEquiv (x : (yoneda.obj (op B)).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    tangentSpace (yoneda.obj (op B)) x ≃ Derivation R B A :=
  letI := corepresentablePointAlgebra x
  haveI := corepresentablePoint_isScalarTower x
  (tangentSpaceCorepresentableEquivLift x).trans
    (derivationToTrivSqZeroExtEquivLift R B A).symm

@[simp]
lemma tangentSpaceCorepresentableEquiv_apply (x : (yoneda.obj (op B)).obj (op (op A)))
    (v : tangentSpace (yoneda.obj (op B)) x) (b : B) :
    tangentSpaceCorepresentableEquiv x v b = snd (v.val.unop.hom b) :=
  letI := corepresentablePointAlgebra x
  haveI := corepresentablePoint_isScalarTower x
  derivationToTrivSqZeroExtEquivLift_symm_apply _ b

@[simp]
lemma tangentSpaceCorepresentableEquiv_symm_apply (x : (yoneda.obj (op B)).obj (op (op A)))
    (d : letI := corepresentablePointAlgebra x; Derivation R B A) (b : B) :
    ((tangentSpaceCorepresentableEquiv x).symm d).val.unop.hom b =
      inl (corepresentablePoint x b) + inr (d b) := by
  let := corepresentablePointAlgebra x
  have := corepresentablePoint_isScalarTower x
  ext
  · rw [fst_add, fst_inl, fst_inr, add_zero]
    exact derivationToTrivSqZeroExtEquivLift_apply_fst (B := A) d b
  · rw [snd_add, snd_inl, snd_inr, zero_add]
    exact derivationToTrivSqZeroExtEquivLift_apply_snd (B := A) d b

/-- The tangent space of `h_B` at `x : B →ₐ[R] A` is `Ω[B⁄R] →ₗ[B] A`, by the universal
property of Kähler differentials. -/
noncomputable def tangentSpaceCorepresentableEquivKaehler
    (x : (yoneda.obj (op B)).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    tangentSpace (yoneda.obj (op B)) x ≃ (Ω[B⁄R] →ₗ[B] A) :=
  letI := corepresentablePointAlgebra x
  haveI := corepresentablePoint_isScalarTower x
  (tangentSpaceCorepresentableEquiv x).trans
    (KaehlerDifferential.linearMapEquivDerivation R B).toEquiv.symm

/-- The additive group structure on the tangent space of the affine functor `h_B` at `x`,
transported from `Derivation R B A` along `tangentSpaceCorepresentableEquiv`. -/
noncomputable abbrev tangentSpaceCorepresentableAddCommGroup
    (x : (yoneda.obj (op B)).obj (op (op A))) :
    AddCommGroup (tangentSpace (yoneda.obj (op B)) x) :=
  letI := corepresentablePointAlgebra x
  (tangentSpaceCorepresentableEquiv x).addCommGroup

/-- The `A`-module structure on the tangent space of the affine functor `h_B` at `x`,
transported from the `A`-module `Derivation R B A` along `tangentSpaceCorepresentableEquiv`. -/
noncomputable abbrev tangentSpaceCorepresentableModule
    (x : (yoneda.obj (op B)).obj (op (op A))) :
    letI := tangentSpaceCorepresentableAddCommGroup x
    Module A (tangentSpace (yoneda.obj (op B)) x) :=
  letI := corepresentablePointAlgebra x
  letI := tangentSpaceCorepresentableAddCommGroup x
  (tangentSpaceCorepresentableEquiv x).addEquiv.module A

/-- `tangentSpaceCorepresentableEquiv` is `A`-linear for the transported module structure. -/
noncomputable def tangentSpaceCorepresentableLinearEquiv
    (x : (yoneda.obj (op B)).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    letI := tangentSpaceCorepresentableAddCommGroup x
    letI := tangentSpaceCorepresentableModule x
    tangentSpace (yoneda.obj (op B)) x ≃ₗ[A] Derivation R B A :=
  letI := corepresentablePointAlgebra x
  letI := tangentSpaceCorepresentableAddCommGroup x
  (tangentSpaceCorepresentableEquiv x).addEquiv.linearEquiv A

/-- The tangent space of `h_B` at `x` is `A`-linearly equivalent to `Ω[B⁄R] →ₗ[B] A`, for the
transported module structure `tangentSpaceCorepresentableModule`. -/
noncomputable def tangentSpaceCorepresentableLinearEquivKaehler
    (x : (yoneda.obj (op B)).obj (op (op A))) :
    letI := corepresentablePointAlgebra x
    letI := tangentSpaceCorepresentableAddCommGroup x
    letI := tangentSpaceCorepresentableModule x
    tangentSpace (yoneda.obj (op B)) x ≃ₗ[A] (Ω[B⁄R] →ₗ[B] A) :=
  letI := corepresentablePointAlgebra x
  haveI := corepresentablePoint_isScalarTower x
  letI := tangentSpaceCorepresentableAddCommGroup x
  letI := tangentSpaceCorepresentableModule x
  (tangentSpaceCorepresentableLinearEquiv x).trans
    { (KaehlerDifferential.linearMapEquivDerivation R B).symm with
      map_smul' a d := (KaehlerDifferential.linearMapEquivDerivation R B).injective <| by
        ext b
        simp }

@[simp]
lemma tangentSpaceCorepresentableLinearEquivKaehler_apply_D
    (x : (yoneda.obj (op B)).obj (op (op A))) (v : tangentSpace (yoneda.obj (op B)) x) (b : B) :
    tangentSpaceCorepresentableLinearEquivKaehler x v (KaehlerDifferential.D R B b) =
      snd (v.val.unop.hom b) := by
  let := corepresentablePointAlgebra x
  have := corepresentablePoint_isScalarTower x
  exact (Derivation.liftKaehlerDifferential_comp_D _ b).trans
    (tangentSpaceCorepresentableEquiv_apply x v b)

end Corepresentable

end TauCeti.FunctorOfPoints
