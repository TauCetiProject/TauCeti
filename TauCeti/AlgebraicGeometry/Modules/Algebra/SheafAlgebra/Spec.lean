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
  `R`-algebra `A`, functorial for isomorphisms by `ofAlgebraIso`, with
  `nonempty_ofAlgebra_iso_iff` and `exists_ofAlgebra_iso`.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.pullbackOfAlgebraIso`: the pullback of `A~` to `Spec S` is
  `(S ⊗[R] A)~`, naturally in `A`
  (`pullback_map_ofAlgebraIso_hom_comp_pullbackOfAlgebraIso_hom`).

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

/-- The underlying morphism of modules of the image of an algebra homomorphism `f` is the morphism
of sheaves associated with the linear map `f`, transported along `tildeFunctor_obj_obj_X`. -/
@[simp]
theorem tildeFunctor_map_hom_hom {A B : AlgCat.{u} R} (f : A ⟶ B) :
    ((tildeFunctor R).map f).hom.hom =
      eqToHom (tildeFunctor_obj_obj_X R A) ≫
        (tilde.functor R).map (ModuleCat.ofHom f.hom.toLinearMap) ≫
          eqToHom (tildeFunctor_obj_obj_X R B).symm :=
  -- The transports are identities here, where `tildeFunctor` unfolds.
  ((Category.id_comp (obj := (Spec R).Modules) _).trans
    (Category.comp_id (obj := (Spec R).Modules) _)).symm

/-- The monoid object underlying `A~` is the image of the monoid object `A` under the monoidal
functor `M ↦ M~`. -/
def tildeFunctorCompιIso :
    tildeFunctor R ⋙ ObjectProperty.ι _ ≅
      (ModuleCat.monModuleEquivalenceAlgebra (R := R)).inverse ⋙ (tilde.functor R).mapMon :=
  ObjectProperty.liftCompιIso _ _ _

@[simp]
theorem tildeFunctorCompιIso_hom_app_hom (A : AlgCat.{u} R) :
    ((tildeFunctorCompιIso R).hom.app A).hom = eqToHom (tildeFunctor_obj_obj_X R A) :=
  (rfl)

@[simp]
theorem tildeFunctorCompιIso_inv_app_hom (A : AlgCat.{u} R) :
    ((tildeFunctorCompιIso R).inv.app A).hom = eqToHom (tildeFunctor_obj_obj_X R A).symm :=
  (rfl)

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

/-- The underlying module of `ofAlgebra R A` is the sheaf associated with the module `A`. -/
@[simp]
theorem ofAlgebra_obj_X (A : Type u) [Ring A] [Algebra R A] :
    (ofAlgebra R A).obj.X = (tilde.functor (.of R)).obj (ModuleCat.of R A) :=
  (rfl)

/-- The identification of `ofAlgebra R A` with the value of `tildeFunctor` at the bundled
algebra. -/
def ofAlgebraIsoTildeFunctorObj (A : Type u) [Ring A] [Algebra R A] :
    ofAlgebra R A ≅ (tildeFunctor (.of R)).obj (AlgCat.of R A) :=
  eqToIso (ofAlgebra_def R A)

@[simp]
theorem ofAlgebraIsoTildeFunctorObj_hom_hom_hom (A : Type u) [Ring A] [Algebra R A] :
    (ofAlgebraIsoTildeFunctorObj R A).hom.hom.hom =
      eqToHom ((ofAlgebra_obj_X R A).trans (tildeFunctor_obj_obj_X (.of R) (.of R A)).symm) :=
  (rfl)

@[simp]
theorem ofAlgebraIsoTildeFunctorObj_inv_hom_hom (A : Type u) [Ring A] [Algebra R A] :
    (ofAlgebraIsoTildeFunctorObj R A).inv.hom.hom =
      eqToHom ((tildeFunctor_obj_obj_X (.of R) (.of R A)).trans (ofAlgebra_obj_X R A).symm) :=
  (rfl)

variable {R} {A B C : Type u} [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C] [Algebra R C]

/-- An isomorphism of `R`-algebras induces an isomorphism of sheaves of algebras on `Spec R`. -/
def ofAlgebraIso (e : A ≃ₐ[R] B) : ofAlgebra R A ≅ ofAlgebra R B :=
  (tildeFunctor (.of R)).mapIso e.toAlgebraIso

/-- `ofAlgebraIso e` is the image of `e` under `tildeFunctor`. -/
theorem ofAlgebraIso_hom (e : A ≃ₐ[R] B) :
    (ofAlgebraIso e).hom = (ofAlgebraIsoTildeFunctorObj R A).hom ≫
      (tildeFunctor (.of R)).map (AlgCat.ofHom (e : A →ₐ[R] B)) ≫
        (ofAlgebraIsoTildeFunctorObj R B).inv :=
  -- The transports are identities here, where `ofAlgebra` unfolds.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The underlying morphism of modules of `ofAlgebraIso e` is the morphism of sheaves associated
with the linear map `e`, transported along `ofAlgebra_obj_X`. -/
@[simp]
theorem ofAlgebraIso_hom_hom_hom (e : A ≃ₐ[R] B) :
    (ofAlgebraIso e).hom.hom.hom =
      eqToHom (ofAlgebra_obj_X R A) ≫
        (tilde.functor (.of R)).map (ModuleCat.ofHom (e : A →ₐ[R] B).toLinearMap) ≫
          eqToHom (ofAlgebra_obj_X R B).symm :=
  tildeFunctor_map_hom_hom (.of R) (AlgCat.ofHom (e : A →ₐ[R] B))

/-- The inverse of `ofAlgebraIso e` is that of the inverse isomorphism of algebras. -/
theorem ofAlgebraIso_inv (e : A ≃ₐ[R] B) : (ofAlgebraIso e).inv = (ofAlgebraIso e.symm).hom :=
  (rfl)

@[simp]
theorem ofAlgebraIso_symm (e : A ≃ₐ[R] B) : (ofAlgebraIso e).symm = ofAlgebraIso e.symm :=
  Iso.ext (ofAlgebraIso_inv e)

@[simp]
theorem ofAlgebraIso_refl : ofAlgebraIso (AlgEquiv.refl : A ≃ₐ[R] A) = Iso.refl (ofAlgebra R A) :=
  Iso.ext ((tildeFunctor (.of R)).map_id (AlgCat.of R A))

@[simp]
theorem ofAlgebraIso_trans (e : A ≃ₐ[R] B) (e' : B ≃ₐ[R] C) :
    ofAlgebraIso (e.trans e') = ofAlgebraIso e ≪≫ ofAlgebraIso e' :=
  Iso.ext ((tildeFunctor (.of R)).map_comp (AlgCat.ofHom (e : A →ₐ[R] B))
    (AlgCat.ofHom (e' : B →ₐ[R] C)))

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
private def pullbackTildeFunctorObjIso {R S : CommRingCat.{u}} (φ : R ⟶ S) (A : AlgCat.{u} R)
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

/-- The underlying morphism of modules of `pullbackTildeFunctorObjIso`. -/
private theorem pullbackTildeFunctorObjIso_hom_hom_hom {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (A : AlgCat.{u} R) (B : AlgCat.{u} S)
    (e : (ModuleCat.extendScalars.{u, u, u} φ.hom).mapMon.obj (inverse.obj A) ≅ inverse.obj B) :
    (pullbackTildeFunctorObjIso φ A B e).hom.hom.hom =
      eqToHom ((pullback_obj_X _ _).trans (congrArg _ (tildeFunctor_obj_obj_X R A))) ≫
        (tildeFunctorCompPullbackIso φ).hom.app (ModuleCat.of R A) ≫
          (tilde.functor S).map e.hom.hom ≫ eqToHom (tildeFunctor_obj_obj_X S B).symm := by
  -- The components of `Functor.mapMonCompIso` are identities.
  refine (show _ = ((pullbackCompιIso (Spec.map φ)).hom.app ((tildeFunctor R).obj A)).hom ≫
    (Scheme.Modules.pullback (Spec.map φ)).map (eqToHom (tildeFunctor_obj_obj_X R A)) ≫ 𝟙 _ ≫
      (tildeFunctorCompPullbackIso φ).hom.app (ModuleCat.of R A) ≫ 𝟙 _ ≫
        (tilde.functor S).map e.hom.hom ≫ eqToHom (tildeFunctor_obj_obj_X S B).symm
      from rfl).trans ?_
  simp only [pullbackCompιIso_hom_app_hom, eqToHom_map, Category.id_comp]
  exact eqToHom_trans_assoc _ _ _

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (A : Type u) [Ring A] [Algebra R A]

/-- **Pullback of sheaves of algebras along `Spec S ⟶ Spec R` is base change.** The pullback of the
sheaf of algebras `A~` of an `R`-algebra `A` is the sheaf of algebras of `S ⊗[R] A`. -/
def pullbackOfAlgebraIso :
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj (ofAlgebra R A) ≅
      ofAlgebra S (S ⊗[R] A) :=
  pullbackTildeFunctorObjIso _ _ _ (AlgCat.extendScalarsMapMonIso R A S)

/-- On underlying modules `pullbackOfAlgebraIso` is the comparison `tildeFunctorCompPullbackIso` of
the pullback of `A~` with the sheaf associated with the extension of scalars of `A`. -/
@[simp]
theorem pullbackOfAlgebraIso_hom_hom_hom :
    (pullbackOfAlgebraIso R S A).hom.hom.hom =
      eqToHom ((pullback_obj_X _ _).trans (congrArg _ (ofAlgebra_obj_X R A))) ≫
        (tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap R S))).hom.app
            (ModuleCat.of R A) ≫
          (tilde.functor (.of S)).map
              (ModuleCat.extendScalarsAlgebraMapIso (S := S) (ModuleCat.of R A)).hom ≫
            eqToHom (ofAlgebra_obj_X S (S ⊗[R] A)).symm :=
  (pullbackTildeFunctorObjIso_hom_hom_hom _ _ _ _).trans
    (congrArg (fun t ↦ eqToHom ((pullback_obj_X _ _).trans (congrArg _ (ofAlgebra_obj_X R A))) ≫
      (tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap R S))).hom.app
        (ModuleCat.of R A) ≫ (tilde.functor (.of S)).map t ≫
          eqToHom (ofAlgebra_obj_X S (S ⊗[R] A)).symm)
      (AlgCat.extendScalarsMapMonIso_hom_hom R A S))

variable {R A} {B : Type u} [Ring B] [Algebra R B]

/-- `pullbackOfAlgebraIso` is natural in the algebra: it takes the pullback of `ofAlgebraIso e` to
the isomorphism induced by the base change `S ⊗[R] e`. -/
@[reassoc]
theorem pullback_map_ofAlgebraIso_hom_comp_pullbackOfAlgebraIso_hom (e : A ≃ₐ[R] B) :
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map (ofAlgebraIso e).hom ≫
        (pullbackOfAlgebraIso R S B).hom =
      (pullbackOfAlgebraIso R S A).hom ≫
        (ofAlgebraIso (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e)).hom := by
  let F := tilde.functor (.of S)
  let G := Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))
  let c := (tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap R S))).hom
  let f : ModuleCat.of R A ⟶ ModuleCat.of R B := ModuleCat.ofHom (e : A →ₐ[R] B).toLinearMap
  let ε (M : ModuleCat.{u} R) := (ModuleCat.extendScalarsAlgebraMapIso (S := S) M).hom
  let g : ModuleCat.of S (S ⊗[R] A) ⟶ ModuleCat.of S (S ⊗[R] B) := ModuleCat.ofHom
    (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e : S ⊗[R] A →ₐ[S] _).toLinearMap
  -- The two comparisons that make up `pullbackOfAlgebraIso` are natural in the module.
  have hε : (ModuleCat.extendScalars (algebraMap R S)).map f ≫ ε _ = ε _ ≫ g :=
    (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality f).trans <|
      congrArg (ε _ ≫ ·) <| ModuleCat.hom_ext <| TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl
  have h : G.map ((tilde.functor (.of R)).map f) ≫ c.app _ ≫ F.map (ε _) =
      c.app _ ≫ F.map (ε _) ≫ F.map g := by
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ F.map (ε _)) (c.naturality f)).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (c.app _ ≫ ·) ?_)
    exact (F.map_comp _ _).symm.trans ((congrArg F.map hε).trans (F.map_comp _ _))
  refine hom_ext_of_hom ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, Mon.comp_hom', pullback_map_hom_hom,
    ofAlgebraIso_hom_hom_hom, pullbackOfAlgebraIso_hom_hom_hom, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg (eqToHom _ ≫ ·) (by simpa only [Category.assoc] using congrArg (· ≫ eqToHom _) h)

end BaseChange

end

end TauCeti.AlgebraicGeometry.SheafAlgebra
