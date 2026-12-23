/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.AlgCat.MonoidObject
public import TauCeti.AlgebraicGeometry.Modules.Algebra.SheafAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections

/-!
# Quasi-coherent sheaves of algebras on an affine scheme

For a commutative ring `R`, the functor `M ↦ M~` from `R`-modules to `𝒪_{Spec R}`-modules is strong
monoidal, so it takes an `R`-algebra `A`, not necessarily commutative, to a quasi-coherent sheaf of
algebras `A~` on `Spec R`. This is an equivalence between `R`-algebras and quasi-coherent sheaves of
algebras on `Spec R`, and pullback along `Spec S ⟶ Spec R` is the base change `A ↦ S ⊗[R] A`.

## Main declarations

* `TauCeti.AlgebraicGeometry.SheafAlgebra.tildeFunctor R`: the functor `A ↦ A~`, an equivalence of
  categories (`isEquivalence_tildeFunctor`).
* `TauCeti.AlgebraicGeometry.SheafAlgebra.ofAlgebra R A`: the sheaf of algebras `A~` of an unbundled
  `R`-algebra `A`, with `nonempty_ofAlgebra_iso_iff` and `exists_ofAlgebra_iso`.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.pullbackOfAlgebraIso`: the pullback of `A~` to `Spec S` is
  `(S ⊗[R] A)~`.

## References

* The Stacks Project, Section 59.62 (Tag 0A2J), for sheaves of algebras on a scheme.
-/

public section

open CategoryTheory MonoidalCategory
open ModuleCat.MonModuleEquivalenceAlgebra (inverse)
open scoped MonObj TensorProduct

namespace TauCeti.AlgebraicGeometry.SheafAlgebra

open _root_.AlgebraicGeometry

universe u

noncomputable section

section Functor

variable (R : CommRingCat.{u})

/-- The quasi-coherent sheaf of algebras `A~` on `Spec R` associated with an `R`-algebra `A`: the
image of `A`, as a monoid object in `R`-modules, under the monoidal functor `M ↦ M~`. -/
def tildeFunctor : AlgCat.{u} R ⥤ SheafAlgebra (Spec R) :=
  ObjectProperty.lift _ (inverse ⋙ (tilde.functor R).mapMon) fun A ↦
    inferInstanceAs ((tilde.functor R).obj (ModuleCat.of R A)).IsQuasicoherent

/-- The underlying module of `A~` is the sheaf associated with the module `A`. -/
@[simp]
theorem tildeFunctor_obj_obj_X (A : AlgCat.{u} R) :
    ((tildeFunctor R).obj A).obj.X = (tilde.functor R).obj (ModuleCat.of R A) :=
  (rfl)

/-- The monoid object underlying `A~` is the image of the monoid object `A` under the monoidal
functor `M ↦ M~`. -/
def tildeFunctorCompιIso :
    tildeFunctor R ⋙ ObjectProperty.ι _ ≅
      (ModuleCat.monModuleEquivalenceAlgebra (R := R)).inverse ⋙ (tilde.functor R).mapMon :=
  ObjectProperty.liftCompιIso _ _ _

/-- The functor `A ↦ A~` from `R`-algebras to sheaves of algebras on `Spec R` is fully faithful. -/
def fullyFaithfulTildeFunctor : (tildeFunctor R).FullyFaithful :=
  .ofCompFaithful (G := ObjectProperty.ι _)
    ((ModuleCat.monModuleEquivalenceAlgebra.fullyFaithfulInverse.comp
      (tilde.fullyFaithfulFunctor (R := R)).mapMon).ofIso (tildeFunctorCompιIso R).symm)

/-- `R`-algebras are equivalent to quasi-coherent sheaves of algebras on `Spec R`, by `A ↦ A~`. -/
instance isEquivalence_tildeFunctor : (tildeFunctor R).IsEquivalence where
  faithful := (fullyFaithfulTildeFunctor R).faithful
  full := (fullyFaithfulTildeFunctor R).full
  essSurj := ⟨fun A ↦ by
    have hA : (tilde.functor R).essImage A.obj.X := by
      rw [essImage_tilde]
      exact A.property
    obtain ⟨M, ⟨e⟩⟩ := (Functor.essImage_mapMon (F := tilde.functor R)).mpr hA
    exact ⟨ModuleCat.monModuleEquivalenceAlgebra.functor.obj M,
      ⟨ObjectProperty.isoMk _ ((tildeFunctorCompιIso R).app _ ≪≫
        (tilde.functor R).mapMon.mapIso
          (ModuleCat.monModuleEquivalenceAlgebra.unitIso.symm.app M) ≪≫ e)⟩⟩⟩

end Functor

section Unbundled

variable (R : Type u) [CommRing R]

/-- The quasi-coherent sheaf of algebras `A~` on `Spec R` associated with an `R`-algebra `A`. -/
def ofAlgebra (A : Type u) [Ring A] [Algebra R A] : SheafAlgebra (Spec (.of R)) :=
  (tildeFunctor (.of R)).obj (AlgCat.of R A)

lemma ofAlgebra_def (A : Type u) [Ring A] [Algebra R A] :
    ofAlgebra R A = (tildeFunctor (.of R)).obj (AlgCat.of R A) :=
  (rfl)

/-- The identification of `ofAlgebra R A` with the value of `tildeFunctor` at the bundled
algebra. -/
def ofAlgebraIsoTildeFunctorObj (A : Type u) [Ring A] [Algebra R A] :
    ofAlgebra R A ≅ (tildeFunctor (.of R)).obj (AlgCat.of R A) :=
  eqToIso (ofAlgebra_def R A)

variable {R} {A B : Type u} [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- An isomorphism of `R`-algebras induces an isomorphism of sheaves of algebras on `Spec R`. -/
def ofAlgebraIso (e : A ≃ₐ[R] B) : ofAlgebra R A ≅ ofAlgebra R B :=
  (tildeFunctor (.of R)).mapIso e.toAlgebraIso

/-- The sheaves of algebras on `Spec R` associated with two `R`-algebras are isomorphic exactly when
the algebras are. -/
theorem nonempty_ofAlgebra_iso_iff :
    Nonempty (ofAlgebra R A ≅ ofAlgebra R B) ↔ Nonempty (A ≃ₐ[R] B) :=
  ⟨fun ⟨e⟩ ↦ ⟨((fullyFaithfulTildeFunctor (.of R)).preimageIso e).toAlgEquiv⟩,
    fun ⟨e⟩ ↦ ⟨ofAlgebraIso e⟩⟩

/-- Every quasi-coherent sheaf of algebras on `Spec R` is associated with an `R`-algebra. -/
theorem exists_ofAlgebra_iso (F : SheafAlgebra (Spec (.of R))) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A), Nonempty (ofAlgebra R A ≅ F) :=
  -- The bundled target avoids unification through the coercion from `CommRingCat.of R`.
  have h (R' : CommRingCat.{u}) : (tildeFunctor R').EssSurj := inferInstance
  have ⟨A, ⟨e⟩⟩ := (h (.of R)).mem_essImage F
  ⟨A, inferInstance, inferInstance, ⟨e⟩⟩

end Unbundled

section BaseChange

/-- Let `φ : R ⟶ S` be a ring homomorphism, and `B` an `S`-algebra whose monoid object is identified
with the extension of scalars of the `R`-algebra `A`. Then the pullback of `A~` along `Spec φ` is
`B~`. -/
def pullbackTildeFunctorObjIso {R S : CommRingCat.{u}} (φ : R ⟶ S) (A : AlgCat.{u} R)
    (B : AlgCat.{u} S)
    (e : (ModuleCat.extendScalars.{u, u, u} φ.hom).mapMon.obj (inverse.obj A) ≅ inverse.obj B) :
    (pullback (Spec.map φ)).obj ((tildeFunctor R).obj A) ≅ (tildeFunctor S).obj B :=
  ObjectProperty.isoMk _ <|
    (pullbackCompιIso _).app ((tildeFunctor R).obj A) ≪≫
      (Scheme.Modules.pullback _).mapMon.mapIso ((tildeFunctorCompιIso R).app A) ≪≫
      Functor.mapMonCompIso.symm.app (inverse.obj A) ≪≫
      (Functor.mapMonNatIso (tildeFunctorCompPullbackIso φ)).app _ ≪≫
      Functor.mapMonCompIso.app (inverse.obj A) ≪≫
      (tilde.functor S).mapMon.mapIso e ≪≫
      ((tildeFunctorCompιIso S).app B).symm

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (A : Type u) [Ring A] [Algebra R A]

/-- **Pullback of sheaves of algebras along `Spec S ⟶ Spec R` is base change.** The pullback of the
sheaf of algebras `A~` of an `R`-algebra `A` is the sheaf of algebras of `S ⊗[R] A`. -/
def pullbackOfAlgebraIso :
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj (ofAlgebra R A) ≅
      ofAlgebra S (S ⊗[R] A) :=
  pullbackTildeFunctorObjIso _ _ _ (AlgCat.extendScalarsMapMonIso R A S)

end BaseChange

end

end TauCeti.AlgebraicGeometry.SheafAlgebra
