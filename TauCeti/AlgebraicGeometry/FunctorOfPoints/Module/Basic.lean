/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Elements
public import TauCeti.Algebra.Category.AlgCat.Sections
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Counit

/-!
# Modules over a functor on commutative algebras

Let `F : (CommAlgCat R)ᵒᵖᵒᵖ ⥤ Type u` be a presheaf on the algebraic affine site. A module over
`F` assigns an `A`-module `M_x` to every point `x ∈ F(A)` together with base change isomorphisms
`B ⊗_A M_x ≅ M_{F(φ) x}` for every algebra map `φ : A → B`, satisfying the unit and cocycle
conditions of the extension of scalars pseudofunctor
`CommRingCat.moduleCatExtendScalarsPseudofunctor` (Strickland, Formal schemes and formal groups,
Definition 2.42).

## Main definitions

* `TauCeti.FunctorOfPoints.Module F`: modules over `F`.
* `TauCeti.FunctorOfPoints.Module.Hom`: morphisms of modules, families of linear maps commuting
  with base change; these form a category.
* `TauCeti.FunctorOfPoints.Module.evalAt x`: evaluation at a point `x`.
* `TauCeti.FunctorOfPoints.Module.structureSheaf F`: the structure sheaf `x ↦ A`.
* `TauCeti.FunctorOfPoints.Module.pullback α`: pullback along a natural transformation
  `α : F ⟶ G`, with `pullbackId` and `pullbackComp`.
* `TauCeti.FunctorOfPoints.Module.sections M`: the global sections `Γ(F, M)`, compatible families
  of elements `s_x ∈ M_x`, a module over the ring `Γ(F, 𝒪)` of sections of the structure sheaf.

## Implementation notes

The unit and cocycle conditions use Mathlib's `ModuleCat.extendScalarsId` and
`ModuleCat.extendScalarsComp`, the unitor and compositor of
`CommRingCat.moduleCatExtendScalarsPseudofunctor`, in the forms `ModuleCat.extendScalarsId'` and
`ModuleCat.extendScalarsComp'` whose source is extension of scalars along `(𝟙 A).hom` and
`(φ ≫ ψ).hom` on the nose; the two forms agree only after unfolding, which rewriting cannot see
through. Since `F.map (𝟙 _) x` and `F.map (φ ≫ ψ) x` are only propositionally equal to `x` and
`F.map ψ (F.map φ x)`, these conditions also involve `eqToHom`.

The structure sheaf uses the unit isomorphism of the monoidal functor `ModuleCat.extendScalars`
as its base change isomorphism; its cocycle condition is the monoidality of
`ModuleCat.extendScalarsComp'`. Its `R`-algebra of global sections `Γ(F, 𝒪)` is
`sectionsSubalgebra F`, Mathlib's flat sections `AlgCat.sectionsSubalgebra` of the functor
`(A, x) ↦ A` on the category of elements of `F`; these are the global sections of
`structureSheaf F` (`mem_sectionsSubalgebra_iff`).

Global sections are indexed by all points of `F`, so they live in `Type (u + 1)`; no limit over
the large category of points is formed.
-/

@[expose] public section

open CategoryTheory Opposite MonoidalCategory
open scoped ChangeOfRings

universe u

namespace TauCeti

variable {R : Type u} [CommRing R]

namespace FunctorOfPoints

/-- A module over a presheaf `F` on the algebraic affine site: an `A`-module for every point
`x ∈ F(A)`, with base change isomorphisms `B ⊗_A M_x ≅ M_{F(φ) x}` satisfying the unit and
cocycle conditions of extension of scalars. -/
structure Module (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) where
  /-- The module at a point. -/
  obj : ∀ {A : CommAlgCat.{u} R}, F.obj (op (op A)) → ModuleCat.{u} A
  /-- The base change isomorphism along an algebra map. -/
  baseChange : ∀ {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A))),
    (ModuleCat.extendScalars (φ.hom : A →+* B)).obj (obj x) ≅ obj (F.map φ.op.op x)
  /-- Base change along the identity is the unitor of extension of scalars. -/
  baseChange_id : ∀ {A : CommAlgCat.{u} R} (x : F.obj (op (op A))),
    (baseChange (𝟙 A) x).hom =
      (ModuleCat.extendScalarsId' (rfl : ((𝟙 A : A ⟶ A).hom : A →+* A) = RingHom.id A)).hom.app
        (obj x) ≫ eqToHom (by simp)
  /-- Base change along a composite is the composite of base changes, through the compositor of
  extension of scalars. -/
  baseChange_comp : ∀ {A B C : CommAlgCat.{u} R} (φ : A ⟶ B) (ψ : B ⟶ C)
    (x : F.obj (op (op A))),
    (baseChange (φ ≫ ψ) x).hom =
      (ModuleCat.extendScalarsComp' (φ.hom : A →+* B) (ψ.hom : B →+* C)
        ((φ ≫ ψ).hom : A →+* C) rfl).hom.app (obj x) ≫
        (ModuleCat.extendScalars (ψ.hom : B →+* C)).map (baseChange φ x).hom ≫
          (baseChange ψ (F.map φ.op.op x)).hom ≫ eqToHom (by simp)

namespace Module

variable {F G H : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- The cocycle condition, with the intermediate point `F.map φ x` replaced by an equal point. -/
lemma baseChange_comp_of_eq (M : Module F) {A B C : CommAlgCat.{u} R} (φ : A ⟶ B) (ψ : B ⟶ C)
    (x : F.obj (op (op A))) (y : F.obj (op (op B))) (h : F.map φ.op.op x = y) :
    (M.baseChange (φ ≫ ψ) x).hom =
      (ModuleCat.extendScalarsComp' (φ.hom : A →+* B) (ψ.hom : B →+* C)
        ((φ ≫ ψ).hom : A →+* C) rfl).hom.app (M.obj x) ≫
        (ModuleCat.extendScalars (ψ.hom : B →+* C)).map
          ((M.baseChange φ x).hom ≫ eqToHom (by rw [h])) ≫
          (M.baseChange ψ y).hom ≫ eqToHom (by subst h; simp) := by
  subst h
  simp [M.baseChange_comp]

/-- A morphism of modules over `F`: a family of linear maps commuting with base change. -/
structure Hom (M N : Module F) where
  /-- The linear map at a point. -/
  app : ∀ {A : CommAlgCat.{u} R} (x : F.obj (op (op A))), M.obj x ⟶ N.obj x
  /-- Compatibility with base change. -/
  naturality : ∀ {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A))),
    (ModuleCat.extendScalars (φ.hom : A →+* B)).map (app x) ≫ (N.baseChange φ x).hom =
      (M.baseChange φ x).hom ≫ app (F.map φ.op.op x)

attribute [reassoc (attr := simp)] Hom.naturality

instance : Category (Module F) where
  Hom := Hom
  id M := ⟨fun _ ↦ 𝟙 _, fun _ _ ↦ by simp⟩
  comp f g := ⟨fun x ↦ f.app x ≫ g.app x, fun φ x ↦ by simp⟩

@[ext]
lemma hom_ext {M N : Module F} {f g : M ⟶ N}
    (h : ∀ {A : CommAlgCat.{u} R} (x : F.obj (op (op A))), f.app x = g.app x) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  have : @f = @g := by
    funext A x
    exact h x
  subst this
  rfl

@[simp]
lemma id_app (M : Module F) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    Hom.app (𝟙 M) x = 𝟙 _ :=
  rfl

@[simp, reassoc]
lemma comp_app {M N P : Module F} (f : M ⟶ N) (g : N ⟶ P) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) :
    (f ≫ g).app x = f.app x ≫ g.app x :=
  rfl

/-- Evaluation of modules over `F` at a point `x`. -/
@[simps, implicit_reducible]
def evalAt {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) : Module F ⥤ ModuleCat.{u} A where
  obj M := M.obj x
  map f := f.app x

/-- Build an isomorphism of modules from isomorphisms at every point commuting with base
change. -/
@[simps]
def isoMk {M N : Module F}
    (e : ∀ {A : CommAlgCat.{u} R} (x : F.obj (op (op A))), M.obj x ≅ N.obj x)
    (he : ∀ {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A))),
      (ModuleCat.extendScalars (φ.hom : A →+* B)).map (e x).hom ≫ (N.baseChange φ x).hom =
        (M.baseChange φ x).hom ≫ (e (F.map φ.op.op x)).hom) :
    M ≅ N where
  hom := ⟨fun x ↦ (e x).hom, he⟩
  inv := ⟨fun x ↦ (e x).inv, fun φ x ↦ by
    rw [← cancel_epi ((ModuleCat.extendScalars _).map (e x).hom), reassoc_of% (he φ x)]
    simp [← Functor.map_comp_assoc]⟩
  hom_inv_id := hom_ext fun x ↦ (e x).hom_inv_id
  inv_hom_id := hom_ext fun x ↦ (e x).inv_hom_id

section structureSheaf

variable (F) in
/-- The structure sheaf of `F`, sending a point `x ∈ F(A)` to `A`. Its base change isomorphisms
`B ⊗_A A ≅ B` are the unit isomorphisms of the monoidal functor `ModuleCat.extendScalars`. -/
@[simps]
noncomputable def structureSheaf : Module F where
  obj {A} _ := 𝟙_ (ModuleCat.{u} A)
  baseChange {A B} φ _ := (Functor.Monoidal.εIso (ModuleCat.extendScalars (φ.hom : A →+* B))).symm
  baseChange_id x := by
    ext a
    simp only [Iso.symm_hom, Functor.Monoidal.εIso_inv, eqToHom_refl, Category.comp_id]
    -- `erw`: the element `1 ⊗ₜ a` is typed in `ModuleCat.extendScalars (𝟙 A).hom` applied to
    -- `𝟙_ (ModuleCat A)`, while the lemmas are stated for `RingHom.id` and for `A` itself; the
    -- two agree only up to unfolding `(𝟙 A).hom` and the monoidal unit.
    erw [ModuleCat.extendScalars_η_tmul, ModuleCat.extendScalarsId'_hom_app, comp_apply]
    exact (mul_one _).trans
      (ModuleCat.extendScalarsId_hom_app_one_tmul (𝟙_ (ModuleCat.{u} _)) a).symm
  baseChange_comp {A B C} φ ψ x := by
    simp only [Iso.symm_hom, Functor.Monoidal.εIso_inv, eqToHom_refl, Category.comp_id]
    exact ModuleCat.extendScalars_η_eq_comp _ _ _ rfl

end structureSheaf

section pullback

/-- Pullback of modules along a natural transformation `α : F ⟶ G`: the module at a point `x` of
`F` is the module at the point `α x` of `G`. -/
@[simps]
noncomputable def pullbackObj (α : F ⟶ G) (M : Module G) : Module F where
  obj x := M.obj (α.app _ x)
  baseChange φ x :=
    M.baseChange φ (α.app _ x) ≪≫ eqToIso (by rw [NatTrans.naturality_apply])
  baseChange_id x := by
    rw [Iso.trans_hom, M.baseChange_id]
    simp
  baseChange_comp φ ψ x := by
    rw [Iso.trans_hom, M.baseChange_comp_of_eq φ ψ _ _ (NatTrans.naturality_apply α φ.op.op x).symm]
    simp

/-- Pullback of modules along a natural transformation `α : F ⟶ G`. -/
@[simps]
noncomputable def pullback (α : F ⟶ G) : Module G ⥤ Module F where
  obj := pullbackObj α
  map f := ⟨fun x ↦ f.app (α.app _ x), fun φ x ↦ by
    dsimp [pullbackObj]
    simp⟩

variable (F) in
/-- Pullback along the identity is the identity. -/
@[simps! hom_app_app inv_app_app]
noncomputable def pullbackId : pullback (𝟙 F) ≅ 𝟭 (Module F) :=
  NatIso.ofComponents (fun M ↦ isoMk (fun _ ↦ Iso.refl (M.obj _))
    (fun _ _ ↦ by
      -- `erw`: `((pullback (𝟙 F)).obj M).obj x` is `M.obj x` only up to unfolding `pullbackObj`
      -- and `(𝟙 F).app _ x`, so `simp` cannot match `Functor.map_id` here.
      erw [CategoryTheory.Functor.map_id, Category.id_comp]))
    (fun _ ↦ hom_ext fun _ ↦ rfl)

/-- Pullback along a composite is the composite of pullbacks. -/
@[simps! hom_app_app inv_app_app]
noncomputable def pullbackComp (α : F ⟶ G) (β : G ⟶ H) :
    pullback (α ≫ β) ≅ pullback β ⋙ pullback α :=
  NatIso.ofComponents (fun M ↦ isoMk (fun _ ↦ Iso.refl (M.obj _))
    (fun _ _ ↦ by
      -- `erw` and an explicit term: both sides are `M.baseChange` followed by `eqToHom`s, but the
      -- intermediate objects `((pullback (α ≫ β)).obj M).obj x` and
      -- `((pullback α).obj ((pullback β).obj M)).obj x` agree only up to unfolding, which makes the
      -- goal ill-typed for `simp` and `rw` at reducible transparency.
      erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.refl_hom, Category.comp_id]
      exact (Category.assoc _ _ _).trans (whisker_eq _ (eqToHom_trans
        (by simp only [pullback_obj, pullbackObj_obj, NatTrans.naturality_apply])
        (by simp only [pullback_obj, pullbackObj_obj, NatTrans.naturality_apply])))))
    (fun _ ↦ hom_ext fun _ ↦ rfl)

end pullback

section sections

/-- The `φ`-semilinear map `M_x → M_{F(φ) x}`, `m ↦ 1 ⊗ m`, underlying the base change
isomorphism along `φ`. -/
noncomputable def baseChangeSemilinearMap (M : Module F) {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : F.obj (op (op A))) : M.obj x →ₛₗ[(φ.hom : A →+* B)] M.obj (F.map φ.op.op x) :=
  ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _ (M.baseChange φ x).hom

lemma baseChangeSemilinearMap_apply (M : Module F) {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : F.obj (op (op A))) (m : M.obj x) :
    M.baseChangeSemilinearMap φ x m =
      (M.baseChange φ x).hom ((1 : B) ⊗ₜ[A, (φ.hom : A →+* B)] m) :=
  ModuleCat.extendScalarsHomEquivSemilinearMap_apply _ _ m

open TensorProduct in
/-- The base change isomorphism `A' ⊗_A M_x ≅ M_{F(φ) x}` as a linear equivalence, for the
algebra structure given by `φ`. -/
noncomputable def objMapLinearEquiv (M : Module F) {A A' : CommAlgCat.{u} R} (φ : A ⟶ A')
    (x : F.obj (op (op A))) :
    letI := φ.hom.toRingHom.toAlgebra
    A' ⊗[A] M.obj x ≃ₗ[A'] M.obj (F.map φ.op.op x) :=
  letI := φ.hom.toRingHom.toAlgebra
  ((ModuleCat.extendScalarsAlgebraMapIso (M.obj x)).symm ≪≫ M.baseChange φ x).toLinearEquiv

open TensorProduct in
/-- `objMapLinearEquiv` sends `a' ⊗ m` to `a'` times the base change of `m`. -/
@[simp]
theorem objMapLinearEquiv_tmul (M : Module F) {A A' : CommAlgCat.{u} R} (φ : A ⟶ A')
    (x : F.obj (op (op A))) (a' : A') (m : M.obj x) :
    letI := φ.hom.toRingHom.toAlgebra
    M.objMapLinearEquiv φ x (a' ⊗ₜ m) = a' • M.baseChangeSemilinearMap φ x m := by
  let := φ.hom.toRingHom.toAlgebra
  simp only [objMapLinearEquiv, baseChangeSemilinearMap_apply]
  refine (congrArg (M.baseChange φ x).hom.hom ?_).trans (map_smul _ _ _)
  exact (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (M.obj x) a' m).trans
    (congrArg (· ⊗ₜ m) (mul_one a').symm)

/-- The global sections `Γ(F, M)` of a module `M` over `F`: the families `(s_x ∈ M_x)_x` indexed
by all points `x` of `F` that are compatible with base change, `1 ⊗ s_x ↦ s_{F(φ) x}`. They form
an additive subgroup of the product of all the modules `M_x`, in `Type (u + 1)`. -/
noncomputable def sections (M : Module F) :
    AddSubgroup (∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))), M.obj x) where
  carrier := {s | ∀ {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A))),
    M.baseChangeSemilinearMap φ x (s A x) = s B (F.map φ.op.op x)}
  add_mem' {s t} hs ht _ _ φ x := by
    simp only [Pi.add_apply, map_add, hs φ x, ht φ x]
  zero_mem' φ x := by
    simp only [Pi.zero_apply, map_zero]
  neg_mem' {s} hs _ _ φ x := by
    simp only [Pi.neg_apply, map_neg, hs φ x]

lemma mem_sections_iff (M : Module F) (s : ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))),
    M.obj x) :
    s ∈ M.sections ↔ ∀ {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A))),
      M.baseChangeSemilinearMap φ x (s A x) = s B (F.map φ.op.op x) :=
  Iff.rfl

@[simp]
lemma structureSheaf_baseChangeSemilinearMap_apply {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : F.obj (op (op A))) (a : A) :
    (structureSheaf F).baseChangeSemilinearMap φ x a = φ.hom a :=
  ((structureSheaf F).baseChangeSemilinearMap_apply φ x a).trans
    ((ModuleCat.extendScalars_η_tmul (φ.hom : A →+* B) 1 a).trans (mul_one _))

variable (F) in
/-- The functor on the category of elements of `F` sending a point `x ∈ F(A)` to the algebra
`A`. -/
noncomputable def pointAlgebraFunctor : F.Elements ⥤ AlgCat.{u} R :=
  Functor.Elements.π F ⋙ unopUnop _ ⋙ forget₂ (CommAlgCat.{u} R) (AlgCat.{u} R)

variable (F) in
/-- The `R`-algebra `Γ(F, 𝒪)` of global sections of the structure sheaf: the flat sections of
`pointAlgebraFunctor F`, that is the families `(a_x ∈ A)_x` indexed by all points `x ∈ F(A)` with
`φ (a_x) = a_{F(φ) x}`. These are the global sections of `structureSheaf F`
(`mem_sectionsSubalgebra_iff`). -/
noncomputable abbrev sectionsSubalgebra : Subalgebra R (∀ j, (pointAlgebraFunctor F).obj j) :=
  AlgCat.sectionsSubalgebra (pointAlgebraFunctor F)

/-- The value at a point `x ∈ F(A)` of a global section of the structure sheaf, as an element
of `A`. -/
noncomputable def sectionsApply (a : sectionsSubalgebra F) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) : A :=
  a.val (F.elementsMk (op (op A)) x)

lemma map_sectionsApply (a : sectionsSubalgebra F) {A B : CommAlgCat.{u} R}
    (φ : A ⟶ B) (x : F.obj (op (op A))) :
    φ.hom (sectionsApply a x) = sectionsApply a (F.map φ.op.op x) :=
  AlgCat.mem_sectionsSubalgebra.1 a.property
    (show F.elementsMk (op (op A)) x ⟶ F.elementsMk (op (op B)) (F.map φ.op.op x) from
      ⟨φ.op.op, rfl⟩)

/-- `Γ(F, 𝒪)` consists of the global sections of the structure sheaf. -/
lemma mem_sectionsSubalgebra_iff (a : ∀ j, (pointAlgebraFunctor F).obj j) :
    a ∈ sectionsSubalgebra F ↔
      (fun (A : CommAlgCat.{u} R) (x : F.obj (op (op A))) ↦ a (F.elementsMk (op (op A)) x)) ∈
        (structureSheaf F).sections := by
  refine AlgCat.mem_sectionsSubalgebra.trans ⟨fun h A B φ x ↦ ?_, ?_⟩
  · exact (structureSheaf_baseChangeSemilinearMap_apply φ x _).trans
      (h (show F.elementsMk (op (op A)) x ⟶ F.elementsMk (op (op B)) (F.map φ.op.op x) from
        ⟨φ.op.op, rfl⟩))
  · intro h j j' f
    obtain @⟨Y, y⟩ := j'
    -- The type of `a ⟨z⟩` does not depend on `z`, so `a` can be transported along `f.map_val`.
    have hy := congrArg (fun z : F.obj Y ↦
      (show (pointAlgebraFunctor F).obj (F.elementsMk Y y) from a ⟨z⟩)) f.map_val
    exact ((structureSheaf_baseChangeSemilinearMap_apply f.hom.unop.unop j.val _).symm.trans
      (h f.hom.unop.unop j.val)).trans hy

noncomputable instance (M : Module F) : SMul (sectionsSubalgebra F) M.sections where
  smul a s := ⟨fun _ x ↦ sectionsApply a x •
      (s : ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))), M.obj x) _ x, fun φ x ↦ by
    rw [map_smulₛₗ, (mem_sections_iff M _).1 s.property φ x]
    exact congrArg (· • _) (map_sectionsApply a φ x)⟩

@[simp]
lemma coe_smul (M : Module F) (a : sectionsSubalgebra F) (s : M.sections) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) :
    ((a • s : M.sections) : ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))), M.obj x) A x =
      sectionsApply a x • (s : ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))), M.obj x) A x :=
  rfl

/-- The global sections of a module over `F` form a module over the `R`-algebra `Γ(F, 𝒪)` of
global sections of the structure sheaf. -/
noncomputable instance (M : Module F) : _root_.Module (sectionsSubalgebra F) M.sections where
  one_smul _ := Subtype.ext <| funext₂ fun _ _ ↦ one_smul _ _
  mul_smul _ _ _ := Subtype.ext <| funext₂ fun _ _ ↦ mul_smul _ _ _
  smul_zero _ := Subtype.ext <| funext₂ fun _ _ ↦ smul_zero _
  smul_add _ _ _ := Subtype.ext <| funext₂ fun _ _ ↦ smul_add _ _ _
  add_smul _ _ _ := Subtype.ext <| funext₂ fun _ _ ↦ add_smul _ _ _
  zero_smul _ := Subtype.ext <| funext₂ fun _ _ ↦ zero_smul _ _

end sections

end Module

end FunctorOfPoints

end TauCeti
