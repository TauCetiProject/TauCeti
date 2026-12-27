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
  `R`-algebra `A`, functorial by `ofAlgebraHom` and `ofAlgebraIso`, with
  `nonempty_ofAlgebra_iso_iff` and `exists_ofAlgebra_iso`.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.pullbackOfAlgebraIso`: the pullback of `A~` to `Spec S` is
  `(S ⊗[R] A)~`, naturally in `A`
  (`pullback_map_ofAlgebraHom_comp_pullbackOfAlgebraIso_hom`).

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

/-- The unit of `A~` is the image under `M ↦ M~` of the structure map `R ⟶ A`, preceded by the
identification of the structure sheaf with `R~` and transported along `tildeFunctor_obj_obj_X`. -/
@[simp]
theorem tildeFunctor_obj_obj_one (A : AlgCat.{u} R) :
    η[((tildeFunctor R).obj A).obj.X] =
      (tildeSelf (R := R)).inv ≫ (tilde.functor R).map (ModuleCat.ofHom (Algebra.linearMap R A)) ≫
        eqToHom (tildeFunctor_obj_obj_X R A).symm := by
  rw [← tilde_ε]
  -- The unit of `F.mapMon.obj M` is `ε F ≫ F.map η` by definition, and the transport is an identity
  -- here, where `tildeFunctor` unfolds.
  exact congrArg (Functor.LaxMonoidal.ε (tilde.functor R) ≫ ·)
    (Category.comp_id (obj := (Spec R).Modules) _).symm

/-- The multiplication of `A~` is the image under `M ↦ M~` of the multiplication `A ⊗ A ⟶ A`,
preceded by the tensor comparison and transported along `tildeFunctor_obj_obj_X`. -/
@[simp]
theorem tildeFunctor_obj_obj_mul (A : AlgCat.{u} R) :
    μ[((tildeFunctor R).obj A).obj.X] =
      (eqToHom (tildeFunctor_obj_obj_X R A) ⊗ₘ eqToHom (tildeFunctor_obj_obj_X R A)) ≫
        Functor.LaxMonoidal.μ (tilde.functor R) (ModuleCat.of R A) (ModuleCat.of R A) ≫
          (tilde.functor R).map (ModuleCat.ofHom (LinearMap.mul' R A)) ≫
            eqToHom (tildeFunctor_obj_obj_X R A).symm := by
  -- The multiplication of `F.mapMon.obj M` is `μ F ≫ F.map μ` by definition, and the transports are
  -- identities here, where `tildeFunctor` unfolds.
  let F := tilde.functor R
  let M := ModuleCat.of R A
  let m : M ⊗ M ⟶ M := ModuleCat.ofHom (LinearMap.mul' R A)
  exact (by simp : (𝟙 (F.obj M) ⊗ₘ 𝟙 (F.obj M)) ≫ Functor.LaxMonoidal.μ F M M ≫ F.map m ≫ 𝟙 _ =
    Functor.LaxMonoidal.μ F M M ≫ F.map m).symm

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
    tildeFunctor R ⋙ ObjectProperty.ι _ ≅ inverse ⋙ (tilde.functor R).mapMon :=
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

/-- The unit of `ofAlgebra R A` is the image under `M ↦ M~` of the structure map `R ⟶ A`, preceded
by the identification of the structure sheaf with `R~` and transported along `ofAlgebra_obj_X`. -/
@[simp]
theorem ofAlgebra_obj_one (A : Type u) [Ring A] [Algebra R A] :
    η[(ofAlgebra R A).obj.X] =
      (tildeSelf (R := .of R)).inv ≫
        (tilde.functor (.of R)).map (ModuleCat.ofHom (Algebra.linearMap R A)) ≫
          eqToHom (ofAlgebra_obj_X R A).symm :=
  tildeFunctor_obj_obj_one (.of R) (.of R A)

/-- The multiplication of `ofAlgebra R A` is the image under `M ↦ M~` of the multiplication
`A ⊗ A ⟶ A`, preceded by the tensor comparison and transported along `ofAlgebra_obj_X`. -/
@[simp]
theorem ofAlgebra_obj_mul (A : Type u) [Ring A] [Algebra R A] :
    letI : (tilde.functor (.of R)).Braided := tildeBraided
    μ[(ofAlgebra R A).obj.X] =
      (eqToHom (ofAlgebra_obj_X R A) ⊗ₘ eqToHom (ofAlgebra_obj_X R A)) ≫
        Functor.LaxMonoidal.μ (tilde.functor (.of R)) (ModuleCat.of R A) (ModuleCat.of R A) ≫
          (tilde.functor (.of R)).map (ModuleCat.ofHom (LinearMap.mul' R A)) ≫
            eqToHom (ofAlgebra_obj_X R A).symm :=
  tildeFunctor_obj_obj_mul (.of R) (.of R A)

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

/-- A homomorphism of `R`-algebras induces a morphism of sheaves of algebras on `Spec R`. -/
def ofAlgebraHom (f : A →ₐ[R] B) : ofAlgebra R A ⟶ ofAlgebra R B :=
  (tildeFunctor (.of R)).map (AlgCat.ofHom f)

/-- `ofAlgebraHom f` is the image of `f` under `tildeFunctor`. -/
theorem ofAlgebraHom_eq (f : A →ₐ[R] B) :
    ofAlgebraHom f = (ofAlgebraIsoTildeFunctorObj R A).hom ≫
      (tildeFunctor (.of R)).map (AlgCat.ofHom f) ≫ (ofAlgebraIsoTildeFunctorObj R B).inv :=
  -- The transports are identities here, where `ofAlgebra` unfolds.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The underlying morphism of modules of `ofAlgebraHom f` is the morphism of sheaves associated
with the linear map `f`, transported along `ofAlgebra_obj_X`. -/
@[simp]
theorem ofAlgebraHom_hom_hom (f : A →ₐ[R] B) :
    (ofAlgebraHom f).hom.hom =
      eqToHom (ofAlgebra_obj_X R A) ≫
        (tilde.functor (.of R)).map (ModuleCat.ofHom f.toLinearMap) ≫
          eqToHom (ofAlgebra_obj_X R B).symm :=
  tildeFunctor_map_hom_hom (.of R) (AlgCat.ofHom f)

@[simp]
theorem ofAlgebraHom_id : ofAlgebraHom (AlgHom.id R A) = 𝟙 (ofAlgebra R A) :=
  (tildeFunctor (.of R)).map_id (AlgCat.of R A)

@[simp, reassoc]
theorem ofAlgebraHom_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    ofAlgebraHom (g.comp f) = ofAlgebraHom f ≫ ofAlgebraHom g :=
  (tildeFunctor (.of R)).map_comp (AlgCat.ofHom f) (AlgCat.ofHom g)

/-- An isomorphism of `R`-algebras induces an isomorphism of sheaves of algebras on `Spec R`. -/
def ofAlgebraIso (e : A ≃ₐ[R] B) : ofAlgebra R A ≅ ofAlgebra R B :=
  (tildeFunctor (.of R)).mapIso e.toAlgebraIso

/-- The morphism underlying `ofAlgebraIso e` is that induced by `e` as a homomorphism. -/
@[simp]
theorem ofAlgebraIso_hom (e : A ≃ₐ[R] B) : (ofAlgebraIso e).hom = ofAlgebraHom (e : A →ₐ[R] B) :=
  (rfl)

/-- The inverse of `ofAlgebraIso e` is induced by the inverse isomorphism of algebras. -/
@[simp]
theorem ofAlgebraIso_inv (e : A ≃ₐ[R] B) :
    (ofAlgebraIso e).inv = ofAlgebraHom (e.symm : B →ₐ[R] A) :=
  (rfl)

@[simp]
theorem ofAlgebraIso_symm (e : A ≃ₐ[R] B) : (ofAlgebraIso e).symm = ofAlgebraIso e.symm :=
  Iso.ext ((ofAlgebraIso_inv e).trans (ofAlgebraIso_hom e.symm).symm)

@[simp]
theorem ofAlgebraIso_refl : ofAlgebraIso (AlgEquiv.refl : A ≃ₐ[R] A) = Iso.refl (ofAlgebra R A) :=
  Iso.ext ((ofAlgebraIso_hom _).trans ofAlgebraHom_id)

@[simp]
theorem ofAlgebraIso_trans (e : A ≃ₐ[R] B) (e' : B ≃ₐ[R] C) :
    ofAlgebraIso (e.trans e') = ofAlgebraIso e ≪≫ ofAlgebraIso e' :=
  Iso.ext ((ofAlgebraIso_hom _).trans (ofAlgebraHom_comp (e : A →ₐ[R] B) (e' : B →ₐ[R] C)))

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

-- The carriers of `F.mapMon.obj M` and `inverse.obj A` are recognized as `F.obj M.X` and
-- `ModuleCat.of R A`, to compute composites.
attribute [local implicit_reducible] Functor.mapMon inverse in
/-- The underlying morphism of modules of `pullbackTildeFunctorObjIso`. -/
private theorem pullbackTildeFunctorObjIso_hom_hom_hom {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (A : AlgCat.{u} R) (B : AlgCat.{u} S)
    (e : (ModuleCat.extendScalars.{u, u, u} φ.hom).mapMon.obj (inverse.obj A) ≅ inverse.obj B) :
    (pullbackTildeFunctorObjIso φ A B e).hom.hom.hom =
      eqToHom ((pullback_obj_X _ _).trans (congrArg _ (tildeFunctor_obj_obj_X R A))) ≫
        (tildeFunctorCompPullbackIso φ).hom.app (ModuleCat.of R A) ≫
          (tilde.functor S).map e.hom.hom ≫ eqToHom (tildeFunctor_obj_obj_X S B).symm := by
  simp only [pullbackTildeFunctorObjIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Mon.comp_hom', Functor.mapIso_hom,
    Functor.mapMon_map_hom, Functor.mapMonCompIso_hom_app_hom, Functor.mapMonCompIso_inv_app_hom,
    Functor.mapMonNatIso_hom_app_hom, pullbackCompιIso_hom_app_hom,
    tildeFunctorCompιIso_hom_app_hom, tildeFunctorCompιIso_inv_app_hom, eqToHom_map,
    eqToHom_trans_assoc]
  -- The two components of `Functor.mapMonCompIso` remain. They are identities of `G.obj (F.obj M)`,
  -- while the composites are formed at the carriers of `(F ⋙ G).mapMon.obj _` and
  -- `(F.mapMon ⋙ G.mapMon).obj _`. These agree by definition but not syntactically, so
  -- `simp` and `rw` cannot apply `Category.id_comp`.
  exact congrArg (_ ≫ ·) ((Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _)))

-- As in `pullbackTildeFunctorObjIso_hom_hom_hom`, to rewrite with naturality squares.
attribute [local implicit_reducible] Functor.mapMon inverse in
/-- `pullbackTildeFunctorObjIso` is natural: it takes the pullback of the image of `f : A ⟶ A'` to
the image of `g : B ⟶ B'`, if `g` corresponds to the extension of scalars of `f`. -/
private theorem pullback_map_comp_pullbackTildeFunctorObjIso_hom {R S : CommRingCat.{u}} (φ : R ⟶ S)
    {A A' : AlgCat.{u} R} {B B' : AlgCat.{u} S}
    (e : (ModuleCat.extendScalars.{u, u, u} φ.hom).mapMon.obj (inverse.obj A) ≅ inverse.obj B)
    (e' : (ModuleCat.extendScalars.{u, u, u} φ.hom).mapMon.obj (inverse.obj A') ≅ inverse.obj B')
    (f : A ⟶ A') (g : B ⟶ B')
    (h : (ModuleCat.extendScalars.{u, u, u} φ.hom).map (ModuleCat.ofHom f.hom.toLinearMap) ≫
      e'.hom.hom = e.hom.hom ≫ ModuleCat.ofHom g.hom.toLinearMap) :
    (pullback (Spec.map φ)).map ((tildeFunctor R).map f) ≫
        (pullbackTildeFunctorObjIso φ A' B' e').hom =
      (pullbackTildeFunctorObjIso φ A B e).hom ≫ (tildeFunctor S).map g := by
  have c := (tildeFunctorCompPullbackIso φ).hom.naturality (ModuleCat.ofHom f.hom.toLinearMap)
  simp only [Functor.comp_map] at c
  refine hom_ext_of_hom ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, Mon.comp_hom', pullback_map_hom_hom,
    tildeFunctor_map_hom_hom, pullbackTildeFunctorObjIso_hom_hom_hom, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% c, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]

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
            eqToHom (ofAlgebra_obj_X S (S ⊗[R] A)).symm := by
  rw [pullbackOfAlgebraIso, pullbackTildeFunctorObjIso_hom_hom_hom,
    AlgCat.extendScalarsMapMonIso_hom_hom]
  -- `ofAlgebra` is the value of `tildeFunctor` at the bundled algebra by definition.
  rfl

variable {R A} {B : Type u} [Ring B] [Algebra R B]

/-- `pullbackOfAlgebraIso` is natural in the algebra: it takes the pullback of `ofAlgebraHom f` to
the morphism induced by the base change `S ⊗[R] f`. -/
@[reassoc]
theorem pullback_map_ofAlgebraHom_comp_pullbackOfAlgebraIso_hom (f : A →ₐ[R] B) :
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map (ofAlgebraHom f) ≫
        (pullbackOfAlgebraIso R S B).hom =
      (pullbackOfAlgebraIso R S A).hom ≫
        ofAlgebraHom (Algebra.TensorProduct.map (AlgHom.id S S) f) := by
  have h : (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).map
      (ModuleCat.ofHom f.toLinearMap) ≫ (AlgCat.extendScalarsMapMonIso R B S).hom.hom =
        (AlgCat.extendScalarsMapMonIso R A S).hom.hom ≫
          ModuleCat.ofHom (Algebra.TensorProduct.map (AlgHom.id S S) f).toLinearMap := by
    rw [AlgCat.extendScalarsMapMonIso_hom_hom, AlgCat.extendScalarsMapMonIso_hom_hom]
    refine (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (ModuleCat.ofHom _)).trans ?_
    -- Both linear maps underlying `S ⊗[R] f` are `s ⊗ₜ a ↦ s ⊗ₜ f a`.
    exact congrArg (_ ≫ ·) (ModuleCat.hom_ext (TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl))
  -- `ofAlgebraHom` is the value of `tildeFunctor` at the bundled homomorphism by definition.
  exact pullback_map_comp_pullbackTildeFunctorObjIso_hom (CommRingCat.ofHom (algebraMap R S))
    (A := .of R A) (A' := .of R B) (B := .of S (S ⊗[R] A)) (B' := .of S (S ⊗[R] B))
    (AlgCat.extendScalarsMapMonIso R A S) (AlgCat.extendScalarsMapMonIso R B S) (AlgCat.ofHom f)
    (AlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id S S) f)) h

end BaseChange

end

end TauCeti.AlgebraicGeometry.SheafAlgebra
