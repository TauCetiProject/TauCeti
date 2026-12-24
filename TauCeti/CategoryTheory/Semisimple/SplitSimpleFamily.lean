/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import TauCeti.Algebra.Category.FGModuleCat.Zero
public import TauCeti.CategoryTheory.GradedObject.FiniteSupport
public import TauCeti.CategoryTheory.Linear.Endomorphism
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
public import TauCeti.CategoryTheory.Pi.NatTransSplitSimple
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.CategoryTheory.Simple.Classes
/-!
# Split simple families over a field and finite semisimple categories

A split simple family `S : ι → C` (`TauCeti.IsSplitSimpleFamily k S`) asks that each `S i` has
endomorphisms the scalars, that there are no nonzero morphisms between distinct members, and that
every object is a finite biproduct of members. The notion makes sense over a commutative ring and
needs no abelian structure. Over a field `k`, this file compares it with the definitions of finite
semisimple abelian categories (`TauCeti.IsFiniteSemisimpleCategory`) and of their simple classes
(`TauCeti.SimpleClasses`), and shows that a category with a split simple family is abelian.

Over any nontrivial commutative semiring, every simple object is isomorphic to a member
(`TauCeti.IsSplitSimpleFamily.exists_nonempty_iso`), since it is a nonzero biproduct of members
and the inclusion of any summand is a nonzero monomorphism. Hence, over a commutative semiring with
the strong rank condition, simple objects have one-dimensional endomorphism algebras
(`TauCeti.IsSplitSimpleFamily.finrank_end_eq_one`). Over a field, every member of a split simple
family is simple (`TauCeti.IsSplitSimpleFamily.simple`): a nonzero monomorphism `m` into `S i` is
nonzero after precomposition with some morphism `f` out of a member, which must be `S i` itself, so
`f ≫ m` is a nonzero scalar and `m` is a split epimorphism. The members are pairwise
non-isomorphic, so they are indexed by the simple classes.

The functor `TauCeti.IsSplitSimpleFamily.homFunctor`, sending `X` to the `ι`-graded family of
finitely generated modules `S i ⟶ X`, is fully faithful, and over a field its essential image
consists of the finitely supported families. So `C` is equivalent to the category `⊕_{i ∈ ι} Vec_k`
of finitely supported `ι`-graded finite-dimensional vector spaces, which is abelian, and
transporting along this equivalence makes `C` abelian with its given addition of morphisms
(`TauCeti.IsSplitSimpleFamily.abelian`). This applies to categories which are not given as
abelian categories, such as the Deligne tensor product `TauCeti.DeligneProduct`, an additive
envelope in which a split simple family is known.

In an abelian category, a family `S` is a split simple family if and only if the category is finite
semisimple, `S` represents the simple classes bijectively, and every simple object has
one-dimensional endomorphism algebra (`TauCeti.isSplitSimpleFamily_iff`). Over a commutative ring
which is not a field, a split simple family need not consist of simple objects: in graded free
modules of finite rank over `ℤ`, the monomorphism `2 • 𝟙` of a rank-one module is not an
isomorphism.

## Main declarations

* `TauCeti.IsSplitSimpleFamily.exists_nonempty_iso` and
  `TauCeti.IsSplitSimpleFamily.finrank_end_eq_one`: every simple object is isomorphic to a member,
  so simple objects have scalar endomorphisms.
* `TauCeti.IsSplitSimpleFamily.simple`: over a field the members are simple.
* `TauCeti.IsSplitSimpleFamily.simpleClassesEquiv`: over a field a split simple family is indexed
  by the simple classes.
* `TauCeti.IsSplitSimpleFamily.homFunctor`: the functor `X ↦ (i ↦ (S i ⟶ X))` to graded
  finitely generated modules, fully faithful over any commutative ring, and over a field an
  equivalence onto the finitely supported graded finite-dimensional vector spaces.
* `TauCeti.IsSplitSimpleFamily.abelian`: the abelian structure on `C` with the given addition of
  morphisms (`TauCeti.IsSplitSimpleFamily.abelian_toPreadditive`).
* `TauCeti.IsSplitSimpleFamily.isFiniteSemisimpleCategory`: a category with a split simple family
  is finite semisimple for any abelian structure.
* `TauCeti.IsSplitSimpleFamily.of_isFiniteSemisimpleCategory`: in a finite semisimple category,
  representatives of the simple classes with one-dimensional endomorphism algebras form a split
  simple family.
* `TauCeti.natIsoOfSimpleClasses`: isomorphisms between the values of two additive linear
  functors extend uniquely when the chosen simple representatives form a split simple family.
* `TauCeti.isSplitSimpleFamily_iff`: the characterization.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §1.5, §1.8 and
  §4.1, for semisimple categories over a field whose simple objects have scalar endomorphisms.
* [P. Deligne, *Catégories tannakiennes*][deligne1990], §5
-/
public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe w v u

variable {k : Type w} [Field k]

section NatIsoOfSimpleClasses

variable {R : Type*} [CommSemiring R]
variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear R D] [HasFiniteBiproducts D]
variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear R E]
variable {F G : D ⥤ E} [F.Additive] [F.Linear R] [G.Additive] [G.Linear R]
variable (hS : IsSplitSimpleFamily R (fun S : SimpleClasses D ↦ S.repr))
variable (e : ∀ S : SimpleClasses D, F.obj S.repr ≅ G.obj S.repr)

private noncomputable def natIsoOfSimpleClassesPiHom :
    Pi.eval (fun _ : Unit ↦ D) () ⋙ F ⟶ Pi.eval (fun _ : Unit ↦ D) () ⋙ G :=
  (IsSplitSimpleFamily.natTransEquiv _ _ (fun _ : Unit ↦ hS)).symm
    (fun s ↦ (e (s ())).hom)

private theorem natIsoOfSimpleClassesPiHom_app (s : Unit → SimpleClasses D) :
    (natIsoOfSimpleClassesPiHom hS e).app (fun t ↦ (s t).repr) = (e (s ())).hom :=
  IsSplitSimpleFamily.natTransEquiv_symm_apply_app_self
    (Φ := Pi.eval (fun _ : Unit ↦ D) () ⋙ F)
    (Ψ := Pi.eval (fun _ : Unit ↦ D) () ⋙ G)
    (fun _ : Unit ↦ hS) (fun s ↦ (e (s ())).hom) s

private noncomputable def natIsoOfSimpleClassesPiInv :
    Pi.eval (fun _ : Unit ↦ D) () ⋙ G ⟶ Pi.eval (fun _ : Unit ↦ D) () ⋙ F :=
  natIsoOfSimpleClassesPiHom hS (fun S ↦ (e S).symm)

private theorem natIsoOfSimpleClassesPiInv_app (s : Unit → SimpleClasses D) :
    (natIsoOfSimpleClassesPiInv hS e).app (fun t ↦ (s t).repr) = (e (s ())).inv :=
  natIsoOfSimpleClassesPiHom_app hS (fun S ↦ (e S).symm) s

private theorem natIsoOfSimpleClassesPiHom_comp
    (d : ∀ S : SimpleClasses D, G.obj S.repr ≅ F.obj S.repr)
    (h : ∀ S, (e S).hom ≫ (d S).hom = 𝟙 _) :
    natIsoOfSimpleClassesPiHom hS e ≫ natIsoOfSimpleClassesPiHom hS d = 𝟙 _ := by
  apply (IsSplitSimpleFamily.natTransEquiv _ _ (fun _ : Unit ↦ hS)).injective
  funext s
  simp only [IsSplitSimpleFamily.natTransEquiv_apply, NatTrans.comp_app, NatTrans.id_app]
  -- `erw` unfolds the `Unit`-indexed tuple aliases in the two components, whose displayed
  -- objects are definitionally, but not syntactically, the representatives `(s ()).repr`.
  erw [natIsoOfSimpleClassesPiHom_app, natIsoOfSimpleClassesPiHom_app]
  exact h (s ())

private noncomputable def natIsoOfSimpleClassesPiIso :
    Pi.eval (fun _ : Unit ↦ D) () ⋙ F ≅ Pi.eval (fun _ : Unit ↦ D) () ⋙ G where
  hom := natIsoOfSimpleClassesPiHom hS e
  inv := natIsoOfSimpleClassesPiInv hS e
  hom_inv_id := natIsoOfSimpleClassesPiHom_comp hS e (fun S ↦ (e S).symm)
    (fun S ↦ (e S).hom_inv_id)
  inv_hom_id := natIsoOfSimpleClassesPiHom_comp hS (fun S ↦ (e S).symm) e
    (fun S ↦ (e S).inv_hom_id)

/-- Isomorphisms prescribed on a split family of representatives of simple classes extend to a
natural isomorphism between additive linear functors. -/
noncomputable def natIsoOfSimpleClasses : F ≅ G :=
  NatIso.ofComponents (fun X ↦ (natIsoOfSimpleClassesPiIso hS e).app (fun _ : Unit ↦ X))
    (fun f ↦ (natIsoOfSimpleClassesPiIso hS e).hom.naturality (fun _ : Unit ↦ f))

/-- The forward component of `natIsoOfSimpleClasses` at a chosen simple representative is the
prescribed forward isomorphism. -/
@[simp] theorem natIsoOfSimpleClasses_hom_app_repr (S : SimpleClasses D) :
    (natIsoOfSimpleClasses hS e).hom.app S.repr = (e S).hom := by
  simp only [natIsoOfSimpleClasses, NatIso.ofComponents_hom_app, Iso.app_hom,
    natIsoOfSimpleClassesPiIso]
  exact natIsoOfSimpleClassesPiHom_app hS e (fun _ ↦ S)

/-- The inverse component of `natIsoOfSimpleClasses` at a chosen simple representative is the
prescribed inverse isomorphism. -/
@[simp] theorem natIsoOfSimpleClasses_inv_app_repr (S : SimpleClasses D) :
    (natIsoOfSimpleClasses hS e).inv.app S.repr = (e S).inv := by
  simp only [natIsoOfSimpleClasses, NatIso.ofComponents_inv_app, Iso.app_inv,
    natIsoOfSimpleClassesPiIso]
  exact natIsoOfSimpleClassesPiInv_app hS e (fun _ ↦ S)

/-- An isomorphism agreeing with prescribed components on a split family of simple
representatives is the extension `natIsoOfSimpleClasses`. -/
theorem eq_natIsoOfSimpleClasses (a : F ≅ G) (ha : ∀ S, a.app S.repr = e S) :
    a = natIsoOfSimpleClasses hS e := by
  apply Iso.ext
  ext X
  obtain ⟨K, _, s, p, q, hpq⟩ := hS.exists_sum_comp_eq_id X
  rw [← Category.id_comp (a.hom.app X), ← Category.id_comp ((natIsoOfSimpleClasses hS e).hom.app X),
    ← F.map_id, ← hpq, F.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [F.map_comp, Category.assoc, a.hom.naturality]
  have hi : a.hom.app (s i).repr = (natIsoOfSimpleClasses hS e).hom.app (s i).repr := by
    rw [← Iso.app_hom, ha]
    exact (natIsoOfSimpleClasses_hom_app_repr hS e (s i)).symm
  rw [hi, Category.assoc, ← (natIsoOfSimpleClasses hS e).hom.naturality]

end NatIsoOfSimpleClasses

namespace IsSplitSimpleFamily

section Semiring

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)
include hS

/-- **Every simple object is isomorphic to a member of a split simple family.** It is a nonzero
finite biproduct of members, and the inclusion of any summand is a nonzero monomorphism. -/
theorem exists_nonempty_iso [Nontrivial R] (X : C) [Simple X] : ∃ i, Nonempty (S i ≅ X) := by
  obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    exact absurd ((isZero_biproduct_of_isEmpty _).of_iso e) (Simple.not_isZero X)
  | inr h =>
    obtain ⟨l⟩ := h
    let m : S (f l) ⟶ X := biproduct.ι (fun l ↦ S (f l)) l ≫ e.inv
    have hm : m ≫ e.hom ≫ biproduct.π (fun l ↦ S (f l)) l = 𝟙 _ := by simp [m]
    have : IsSplitMono m := IsSplitMono.mk' ⟨_, hm⟩
    have hm0 : m ≠ 0 := fun h ↦ hS.id_ne_zero (f l) (by rw [← hm, h, zero_comp])
    have := isIso_of_mono_of_ne_zero hm0
    exact ⟨f l, ⟨asIso m⟩⟩

/-- **Simple objects have one-dimensional endomorphism algebras** in a category with a split
simple family over a commutative semiring with the strong rank condition, because each is
isomorphic to a member. -/
theorem finrank_end_eq_one [StrongRankCondition R] (X : C) [Simple X] :
    Module.finrank R (End X) = 1 := by
  obtain ⟨i, ⟨e⟩⟩ := hS.exists_nonempty_iso X
  rw [← (End.linearEquiv.trans ((Linear.homCongr R e e).trans End.linearEquiv.symm)).finrank_eq]
  exact Module.finrank_of_bijective_algebraMap (hS.bijective_algebraMap i)

end Semiring

section Linear

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily k S)
include hS

/-- **Over a field, the members of a split simple family are simple.** A nonzero monomorphism
`m` into `S i` is nonzero after precomposition with a morphism out of some member, which must be
`S i` itself; this composite is a nonzero scalar, so `m` is a split epimorphism. -/
theorem simple (i : ι) : Simple (S i) where
  mono_isIso_iff_nonzero {Y} m _ := by
    refine ⟨fun _ hm ↦ hS.id_ne_zero i ?_, fun hm ↦ ?_⟩
    · rw [← IsIso.inv_hom_id m]
      simp [hm]
    obtain ⟨j, f, hf⟩ : ∃ j, ∃ f : S j ⟶ Y, f ≫ m ≠ 0 := by
      by_contra! h
      exact hm (hS.hom_ext fun j f ↦ by rw [h j f, comp_zero])
    obtain rfl : j = i := by
      by_contra hji
      exact hf (hS.homOrthogonal.eq_zero hji _)
    obtain ⟨c, hc⟩ := End.exists_smul_id_eq_of_surjective (hS.bijective_algebraMap j).2 (f ≫ m)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hf (by rw [← hc, zero_smul])
    have : IsIso (f ≫ m) := Linear.isIso_of_smul_eq_id (c := c⁻¹) <| by
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have : IsSplitEpi m := IsSplitEpi.mk' ⟨inv (f ≫ m) ≫ f, by simp⟩
    exact isIso_of_mono_of_isSplitEpi m
/-- A split simple family over a field is indexed by the simple classes: `i` is sent to the class
of `S i`, characterized by `TauCeti.IsSplitSimpleFamily.simpleClassesEquiv_eq_iff`. Distinct
members are not isomorphic, since there are no nonzero morphisms between them. -/
def simpleClassesEquiv : ι ≃ SimpleClasses C := by
  haveI := hS.simple
  refine SimpleClasses.equivOfFamily S ?_ ?_
  · intro X _
    obtain ⟨i, ⟨e⟩⟩ := hS.exists_nonempty_iso X
    exact ⟨i, ⟨e.symm⟩⟩
  · rintro i j ⟨e⟩
    by_contra hij
    exact hS.id_ne_zero i (by rw [← e.hom_inv_id, hS.homOrthogonal.eq_zero hij e.hom, zero_comp])

/-- The simple class indexed by `i` is the class of `S i`. -/
@[simp]
theorem simpleClassesEquiv_apply (i : ι) :
    hS.simpleClassesEquiv i = (have := hS.simple i; SimpleClasses.classOf (S i)) := by
  simp only [simpleClassesEquiv, SimpleClasses.equivOfFamily_apply]

/-- The simple class indexed by `i` is the class of `S i`. -/
theorem simpleClassesEquiv_eq_iff (i : ι) (T : SimpleClasses C) :
    hS.simpleClassesEquiv i = T ↔ Nonempty (S i ≅ T.repr) := by
  have := hS.simple
  rw [simpleClassesEquiv_apply, SimpleClasses.eq_iff_nonempty_iso]
  exact ⟨fun ⟨φ⟩ ↦ ⟨(SimpleClasses.classOfReprIso (S i)).symm ≪≫ φ⟩,
    fun ⟨φ⟩ ↦ ⟨SimpleClasses.classOfReprIso (S i) ≪≫ φ⟩⟩

/-- The member `S i` is isomorphic to the representative of the simple class indexed by `i`. -/
theorem nonempty_iso_simpleClassesEquiv (i : ι) :
    Nonempty (S i ≅ (hS.simpleClassesEquiv i).repr) :=
  (hS.simpleClassesEquiv_eq_iff i _).1 rfl

end Linear

section CommRing

variable {R : Type w} [CommRing R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)
include hS

variable (R) in
/-- The functor sending `X` to the `ι`-graded family of finitely generated `R`-modules
`S i ⟶ X`, acting on morphisms by postcomposition. Over a field these are finite-dimensional
vector spaces. -/
@[expose]
def homFunctor : C ⥤ GradedObject ι (FGModuleCat.{v} R) where
  obj X i := ⟨ModuleCat.of R (S i ⟶ X), (ModuleCat.isFG_iff _).2 (hS.free_finite_hom i X).2⟩
  map f i := ObjectProperty.homMk (ModuleCat.ofHom (Linear.rightComp R (S i) f))

/-- The component of `homFunctor` at `X` in degree `i` is the space `S i ⟶ X`. -/
@[simp]
theorem homFunctor_obj_obj (X : C) (i : ι) :
    ((homFunctor R hS).obj X i).obj = ModuleCat.of R (S i ⟶ X) :=
  (rfl)

/-- The functor `homFunctor` acts on morphisms by postcomposition. -/
@[simp]
theorem homFunctor_map_hom {X Y : C} (f : X ⟶ Y) (i : ι) :
    ((homFunctor R hS).map f i).hom = ModuleCat.ofHom (Linear.rightComp R (S i) f) :=
  (rfl)

/-- The component in degree `i` of a morphism between objects in the image of `homFunctor`, as a
linear map of morphism spaces. -/
private def homFunctorApp {X Y : C} (φ : (homFunctor R hS).obj X ⟶ (homFunctor R hS).obj Y)
    (i : ι) : (S i ⟶ X) →ₗ[R] (S i ⟶ Y) :=
  (φ i).hom.hom

private theorem homFunctorApp_map {X Y : C} (f : X ⟶ Y) (i : ι) (g : S i ⟶ X) :
    homFunctorApp hS ((homFunctor R hS).map f) i g = g ≫ f :=
  (rfl)

private theorem homFunctor_hom_ext {X Y : C}
    {φ ψ : (homFunctor R hS).obj X ⟶ (homFunctor R hS).obj Y}
    (h : ∀ i, homFunctorApp hS φ i = homFunctorApp hS ψ i) : φ = ψ :=
  funext fun i ↦ FGModuleCat.hom_ext (h i)

/-- A morphism between objects in the image of `homFunctor` commutes with precomposition by
morphisms between members: these are scalars or zero. -/
private theorem comp_homFunctorApp {X Y : C}
    (φ : (homFunctor R hS).obj X ⟶ (homFunctor R hS).obj Y) {i j : ι} (h : S i ⟶ S j)
    (u : S j ⟶ X) : h ≫ homFunctorApp hS φ j u = homFunctorApp hS φ i (h ≫ u) := by
  by_cases hij : i = j
  · subst hij
    obtain ⟨c, rfl⟩ := End.exists_smul_id_eq_of_surjective (hS.bijective_algebraMap i).2 h
    rw [Linear.smul_comp, Linear.smul_comp, Category.id_comp, Category.id_comp, map_smul]
  · rw [hS.homOrthogonal.eq_zero hij h, zero_comp, zero_comp, map_zero]

/-- `homFunctor` is faithful. -/
instance : (homFunctor R hS).Faithful where
  map_injective {X Y f g} h := hS.hom_ext fun i u ↦ by
    rw [← homFunctorApp_map hS f, ← homFunctorApp_map hS g, h]

/-- `homFunctor` is full. -/
instance : (homFunctor R hS).Full where
  map_surjective {X Y} φ := by
    -- Writing `X` as a finite biproduct of members, `φ` is postcomposition with the morphism whose
    -- restriction to each summand is the image under `φ` of its inclusion.
    obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
    let F := fun a ↦ homFunctorApp hS φ (f a) (biproduct.ι (fun a ↦ S (f a)) a ≫ e.inv)
    refine ⟨e.hom ≫ biproduct.desc F, homFunctor_hom_ext hS fun i ↦ LinearMap.ext fun g ↦ ?_⟩
    rw [homFunctorApp_map]
    calc g ≫ e.hom ≫ biproduct.desc F
        = ∑ a, (g ≫ e.hom ≫ biproduct.π _ a) ≫ F a := by
          simp only [biproduct.desc_eq, Preadditive.comp_sum, Category.assoc]
      _ = ∑ a, homFunctorApp hS φ i
            (g ≫ e.hom ≫ biproduct.π _ a ≫ biproduct.ι (fun a ↦ S (f a)) a ≫ e.inv) := by
          simp_rw [F, comp_homFunctorApp hS φ, Category.assoc]
      _ = homFunctorApp hS φ i g := by
          rw [← map_sum]
          simp_rw [← Preadditive.comp_sum, ← Category.assoc, ← Preadditive.sum_comp,
            Category.assoc, biproduct.total, Category.id_comp, Iso.hom_inv_id, Category.comp_id]

/-- The image of `homFunctor` is finitely supported. -/
theorem homFunctor_obj_hasFiniteSupport (X : C) :
    ((homFunctor R hS).obj X).HasFiniteSupport := by
  obtain ⟨s, hs⟩ := hS.exists_finset_hom_eq_zero X
  refine (GradedObject.hasFiniteSupport_iff _).2 ⟨s, fun i hi ↦ ?_⟩
  rw [FGModuleCat.isZero_iff_subsingleton]
  exact ⟨fun a b ↦ (hs i hi a).trans (hs i hi b).symm⟩

end CommRing

section Field

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily k S)
include hS

/-- Every finitely supported family of finite-dimensional vector spaces is in the image of
`homFunctor`. -/
instance : (ObjectProperty.lift _ (homFunctor k hS) hS.homFunctor_obj_hasFiniteSupport).EssSurj
    where
  mem_essImage V := by
    -- If `V` vanishes outside the finite set `s`, it is the image of the biproduct of `dim V i`
    -- copies of `S i` over `i ∈ s`: the dimensions agree in every degree.
    classical
    obtain ⟨s, hs⟩ := (GradedObject.hasFiniteSupport_iff _).1 V.property
    let g : (Σ i : s, Fin (Module.finrank k (V.obj i))) → C := fun a ↦ S a.1
    refine ⟨⨁ g, ⟨ObjectProperty.isoMk _ (GradedObject.isoMk _ _ fun i ↦ ?_)⟩⟩
    by_cases hi : i ∈ s
    · have := (hS.free_finite_hom i (⨁ g)).2
      have h : Module.finrank k (S i ⟶ ⨁ g) = Module.finrank k (V.obj i) := by
        have (a : Σ i : s, Fin (Module.finrank k (V.obj i))) := (hS.free_finite_hom i (g a)).2
        rw [finrank_homTo_biproduct, Fintype.sum_sigma, Finset.sum_eq_single ⟨i, hi⟩]
        · simp [g, hS.finrank_hom_self]
        · intro x _ hx
          refine Finset.sum_eq_zero fun _ _ ↦ hS.finrank_hom_of_ne fun h ↦ hx ?_
          exact Subtype.ext h.symm
        · simp
      exact ObjectProperty.isoMk _ (LinearEquiv.ofFinrankEq _ _ h).toModuleIso
    · refine IsZero.iso ?_ (hs i hi)
      rw [FGModuleCat.isZero_iff_subsingleton]
      have (a : Σ i : s, Fin (Module.finrank k (V.obj i))) : Subsingleton (S i ⟶ g a) :=
        hS.homOrthogonal fun h ↦ hi (h ▸ a.1.property)
      exact (homToBiproductLinearEquiv k g (S i)).toEquiv.subsingleton

/-- `homFunctor` is an equivalence from `C` to the finitely supported graded finite-dimensional
vector spaces. -/
instance :
    (ObjectProperty.lift _ (homFunctor k hS) hS.homFunctor_obj_hasFiniteSupport).IsEquivalence where

/-- **A category with a split simple family over a field is abelian**, with its given addition of
morphisms (`TauCeti.IsSplitSimpleFamily.abelian_toPreadditive`), transported from the equivalent
abelian category of finitely supported graded finite-dimensional vector spaces. The body is
exposed so that this agreement holds by unfolding, which lets instances stated over the given
preadditive structure, such as the linear structure, be used together with it. -/
@[expose, instance_reducible]
def abelian : Abelian C :=
  abelianOfEquivalence (ObjectProperty.lift _ (homFunctor k hS) hS.homFunctor_obj_hasFiniteSupport)

/-- The abelian structure `TauCeti.IsSplitSimpleFamily.abelian` has the given addition of
morphisms. -/
theorem abelian_toPreadditive : hS.abelian.toPreadditive = ‹Preadditive C› :=
  rfl

end Field

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C}

/-- **An abelian category with a split simple family over a field is finite semisimple**, since
the members of the family are simple. -/
theorem isFiniteSemisimpleCategory (hS : IsSplitSimpleFamily k S) :
    IsFiniteSemisimpleCategory C where
  exists_biproduct_simples X := by
    obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
    exact ⟨κ, inferInstance, fun l ↦ S (f l), fun l ↦ hS.simple (f l), inferInstance, ⟨e⟩⟩

/-- **Representatives of the simple classes form a split simple family** in a finite semisimple
category over a field, as soon as their endomorphism algebras are one-dimensional. -/
theorem of_isFiniteSemisimpleCategory [IsFiniteSemisimpleCategory C] (e : ι ≃ SimpleClasses C)
    (he : ∀ i, Nonempty (S i ≅ (e i).repr)) (hend : ∀ i, Module.finrank k (End (S i)) = 1) :
    IsSplitSimpleFamily k S where
  bijective_algebraMap i := Algebra.finrank_eq_one_iff_bijective_algebraMap.1 (hend i)
  homOrthogonal i j hij := by
    -- A nonzero morphism `S i ⟶ S j` between simple objects is an isomorphism, so the simple
    -- classes `e i` and `e j` agree.
    suffices ∀ f : S i ⟶ S j, f = 0 from ⟨fun f g ↦ (this f).trans (this g).symm⟩
    intro f
    by_contra hf
    obtain ⟨φ⟩ := he i
    obtain ⟨ψ⟩ := he j
    have := Simple.of_iso φ
    have := Simple.of_iso ψ
    have := isIso_of_hom_simple hf
    exact hij (e.injective ((SimpleClasses.eq_iff_nonempty_iso _ _).2 ⟨φ.symm ≪≫ asIso f ≪≫ ψ⟩))
  exists_iso_biproduct X := by
    obtain ⟨κ, _, f, _, _, ⟨i⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
    have hf (l : κ) : Nonempty (S (e.symm (SimpleClasses.classOf (f l))) ≅ f l) := by
      obtain ⟨φ⟩ := he (e.symm (SimpleClasses.classOf (f l)))
      rw [e.apply_symm_apply] at φ
      exact ⟨φ ≪≫ SimpleClasses.classOfReprIso (f l)⟩
    exact ⟨κ, inferInstance, fun l ↦ e.symm (SimpleClasses.classOf (f l)),
      ⟨i ≪≫ biproduct.mapIso fun l ↦ (hf l).some.symm⟩⟩

end Abelian

end IsSplitSimpleFamily

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C}

/-- **Split simple families in abelian categories over a field.** A family `S` is a split simple
family if and only if the category is finite semisimple, `S` represents the simple classes
bijectively, and every simple object has one-dimensional endomorphism algebra. -/
theorem isSplitSimpleFamily_iff :
    IsSplitSimpleFamily k S ↔ IsFiniteSemisimpleCategory C ∧
      (∃ e : ι ≃ SimpleClasses C, ∀ i, Nonempty (S i ≅ (e i).repr)) ∧
      ∀ X : C, Simple X → Module.finrank k (End X) = 1 := by
  refine ⟨fun hS ↦ ⟨hS.isFiniteSemisimpleCategory, ⟨hS.simpleClassesEquiv,
    hS.nonempty_iso_simpleClassesEquiv⟩, fun X _ ↦ hS.finrank_end_eq_one X⟩,
    fun ⟨_, ⟨e, he⟩, hend⟩ ↦ IsSplitSimpleFamily.of_isFiniteSemisimpleCategory e he fun i ↦ ?_⟩
  obtain ⟨φ⟩ := he i
  exact hend _ (Simple.of_iso φ)

end TauCeti
