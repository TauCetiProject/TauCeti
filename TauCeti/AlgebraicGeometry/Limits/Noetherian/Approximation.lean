/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.Algebra.Category.Ring.AdjoinFinset
public import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.RelativeSpec.Approximation
import TauCeti.CategoryTheory.Comma.Over

/-!
# Noetherian approximation of schemes affine over finite-type bases

Every commutative ring `A` is the filtered colimit of its finitely generated subrings `ℤ[s]`,
`s` a finite subset of `A` (`TauCeti.CommRingCat.isColimitAdjoinFinsetCocone`), and each `ℤ[s]`
is of finite presentation over `ℤ`. Since `Spec` is a right adjoint, `Spec A` is therefore the
cofiltered limit of the affine schemes `Spec ℤ[s]`, which are of finite presentation over `ℤ`,
with affine transition maps. This is the affine case of absolute Noetherian approximation
(Stacks, Proposition 32.5.4 (01ZA)).

Beyond the affine case, a scheme affine over a quasi-compact scheme `S` of finite type over `ℤ`
is a cofiltered limit of schemes affine and of finite type over `S`
(`AlgebraicGeometry.Scheme.Hom.exists_isLimit_finiteType_of_isAffineHom`). Since `S` is
Noetherian, these stages are Noetherian and of finite presentation over `ℤ`.

## Main declarations

* `AlgebraicGeometry.Scheme.exists_isLimit_noetherian_of_isAffine`: the affine stages in this
  approximation are Noetherian and retain their finite presentation over `ℤ`.
* `AlgebraicGeometry.Scheme.Hom.exists_isLimit_noetherian_of_isAffineHom`: a scheme affine over
  a scheme of finite type over `ℤ` has a Noetherian approximation, without requiring either
  scheme to be affine.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry

/-- A scheme affine over a scheme of finite type over `ℤ` is a cofiltered limit, with affine
transition maps, of Noetherian schemes of finite presentation over `ℤ`.
Compare Stacks, Proposition 32.5.4 (01ZA). -/
theorem Scheme.Hom.exists_isLimit_noetherian_of_isAffineHom
    {X S : Scheme.{u}} [CompactSpace S] (f : X ⟶ S) [IsAffineHom f]
    [LocallyOfFiniteType (terminal.from S)] :
    ∃ (I : Type u) (_ : SmallCategory I) (_ : IsCofiltered I) (D : I ⥤ Scheme.{u})
      (π : (Functor.const I).obj X ⟶ D), Nonempty (IsLimit (Cone.mk X π)) ∧
      (∀ ⦃i j : I⦄ (g : i ⟶ j), IsAffineHom (D.map g)) ∧
      ∀ i, IsNoetherian (D.obj i) ∧
        LocallyOfFinitePresentation (terminal.from (D.obj i)) := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (terminal.from S)
  have : IsNoetherian S := ⟨⟩
  obtain ⟨I, hI, hcof, D, p, π, hlim, _hcomp, htrans, hstage⟩ :=
    f.exists_isLimit_finiteType_of_isAffineHom
  let := hI
  let := hcof
  refine ⟨I, hI, hcof, D, π, hlim, htrans, fun i ↦ ?_⟩
  have := (hstage i).1
  have := (hstage i).2
  have : LocallyOfFiniteType (terminal.from (D.obj i)) := by
    rw [terminal.hom_ext (terminal.from (D.obj i)) (p.app i ≫ terminal.from S)]
    infer_instance
  exact ⟨TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (Y := S) (p.app i),
    inferInstance⟩

/-- Every affine scheme `X` is a cofiltered limit, with affine transition maps, of affine
Noetherian schemes of finite presentation over `ℤ`.
Stacks, Proposition 32.5.4 (01ZA), affine case. -/
theorem Scheme.exists_isLimit_noetherian_of_isAffine (X : Scheme.{u}) [IsAffine X] :
    ∃ (I : Type u) (_ : SmallCategory I) (_ : IsCofiltered I) (D : I ⥤ Scheme.{u})
      (π : (Functor.const I).obj X ⟶ D), Nonempty (IsLimit (Cone.mk X π)) ∧
      (∀ ⦃i j : I⦄ (f : i ⟶ j), IsAffineHom (D.map f)) ∧
      ∀ i, IsAffine (D.obj i) ∧ IsNoetherian (D.obj i) ∧
        LocallyOfFinitePresentation (terminal.from (D.obj i)) := by
  let A := Γ(X, ⊤)
  let c := Scheme.Spec.mapCone (TauCeti.CommRingCat.adjoinFinsetCocone ℤ A).op
  have hc : IsLimit c := isLimitOfPreserves Scheme.Spec
    (TauCeti.CommRingCat.isColimitAdjoinFinsetCocone ℤ A).op
  refine ⟨(Finset A)ᵒᵖ, inferInstance, inferInstance,
    (TauCeti.CommRingCat.adjoinFinsetDiagram ℤ A).op ⋙ Scheme.Spec, (c.extend X.isoSpec.hom).π,
    ⟨hc.ofIsoLimit (c.extendIso X.isoSpec.symm)⟩, fun _ _ _ ↦ ?_, fun _ ↦ ?_⟩
  · dsimp; infer_instance
  · dsimp
    rw [TauCeti.CommRingCat.adjoinFinsetDiagram_obj]
    refine ⟨inferInstance, ?_, inferInstance⟩
    constructor

end AlgebraicGeometry

namespace CategoryTheory.Over

/-- A test scheme affine over a Noetherian base is a cofiltered limit of Noetherian
schemes affine and locally of finite type over the base, with affine transition maps. -/
theorem exists_isLimit_noetherian_of_isAffineHom {S : Scheme.{u}} [IsNoetherian S]
    (T : Over S) [hT : IsAffineHom T.hom] :
    ∃ (I : Type u) (_ : SmallCategory I) (_ : IsCofiltered I) (D : I ⥤ Over S)
      (π : (Functor.const I).obj T ⟶ D),
      Nonempty (IsLimit (Cone.mk T π)) ∧
      (∀ ⦃i j : I⦄ (g : i ⟶ j), IsAffineHom (D.map g).left) ∧
      ∀ i, IsNoetherian (D.obj i).left ∧ IsAffineHom (D.obj i).hom ∧
        LocallyOfFiniteType (D.obj i).hom := by
  obtain ⟨Y, t, rfl⟩ := Over.mk_surjective T
  have : IsAffineHom t := hT
  obtain ⟨I, hI, hcof, D, p, π, ⟨hc⟩, hcomp, htrans, hstage⟩ :=
    t.exists_isLimit_finiteType_of_isAffineHom
  let := hI
  let := hcof
  have : Nonempty I := hcof.nonempty
  let c := Over.liftCone D p (Cone.mk Y π) t hcomp
  exact ⟨I, hI, hcof, Over.lift D p, c.π,
    ⟨Over.isLimitLiftCone D p (Cone.mk Y π) t hcomp hc⟩, htrans, fun i ↦ by
      have := (hstage i).1
      have := (hstage i).2
      exact ⟨TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (Y := S) (p.app i), hstage i⟩⟩

end CategoryTheory.Over
