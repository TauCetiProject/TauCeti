/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.Algebra.Category.FGModuleCat.Zero
public import TauCeti.CategoryTheory.GradedObject.FiniteSupport
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.CategoryTheory.Simple.Classes

/-!
# Categories with a split simple family over a field are abelian and semisimple

Let `C` be a `k`-linear category with finite biproducts over a field `k`, and let `S : ι → C` be a
split simple family (`TauCeti.IsSplitSimpleFamily k S`): every `S i` has endomorphisms `k`, there
are no nonzero morphisms between distinct members, and every object is a finite biproduct of
members. No abelian structure on `C` and no finiteness of `ι` are assumed.

The functor `TauCeti.IsSplitSimpleFamily.homFunctor`, sending `X` to the `ι`-graded family of
finite-dimensional vector spaces `S i ⟶ X`, is fully faithful, and its essential image consists of
the finitely supported families. So `C` is equivalent to the category `⊕_{i ∈ ι} Vec_k` of
finitely supported `ι`-graded finite-dimensional vector spaces, which is abelian, and transporting
along this equivalence makes `C` abelian with its given addition of morphisms
(`TauCeti.IsSplitSimpleFamily.abelian`). The members of the family are simple, every simple object
is isomorphic to one of them, and for any abelian structure on `C` every object is a finite
biproduct of simple objects. Hence `C` is finite semisimple and its simple isomorphism classes are
indexed by `ι`.

This applies to categories which are not given as abelian categories, such as the Deligne tensor
product `TauCeti.DeligneProduct`, an additive envelope in which a split simple family is known.

## Main declarations

* `TauCeti.IsSplitSimpleFamily.simple`: the members of a split simple family over a field are
  simple;
* `TauCeti.IsSplitSimpleFamily.exists_nonempty_iso_of_simple`: every simple object is isomorphic
  to a member;
* `TauCeti.IsSplitSimpleFamily.simpleClassesEquiv`: the bijection `ι ≃ SimpleClasses C`;
* `TauCeti.IsSplitSimpleFamily.homFunctor`: the functor `X ↦ (i ↦ (S i ⟶ X))` to graded
  finitely generated modules, fully faithful over any commutative ring, and over a field an
  equivalence onto the finitely supported graded finite-dimensional vector spaces;
* `TauCeti.IsSplitSimpleFamily.abelian`: the abelian structure on `C` with the given addition of
  morphisms (`TauCeti.IsSplitSimpleFamily.abelian_toPreadditive`);
* `TauCeti.IsSplitSimpleFamily.isFiniteSemisimpleCategory`: `C` is finite semisimple for every
  abelian structure.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §1.5 and §1.8
* [P. Deligne, *Catégories tannakiennes*][deligne1990], §5
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace TauCeti.IsSplitSimpleFamily

section Field

variable {k : Type w} [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily k S)
include hS

/-- **The members of a split simple family over a field are simple.** -/
theorem simple (i : ι) : Simple (S i) where
  mono_isIso_iff_nonzero {Y} f _ := by
    -- A nonzero monomorphism into `S i` receives a nonzero morphism from a member, which must be
    -- `S i` itself; the composite is then an invertible scalar, so `f` is a split epimorphism.
    refine ⟨fun _ hf ↦ hS.id_ne_zero i ?_, fun hf ↦ ?_⟩
    · subst hf
      rw [← IsIso.inv_hom_id (0 : Y ⟶ S i), comp_zero]
    obtain ⟨j, g, hg⟩ : ∃ j, ∃ g : S j ⟶ Y, g ≫ f ≠ 0 := by
      by_contra! h
      exact hf (hS.hom_ext fun j g ↦ by rw [h j g, comp_zero])
    obtain rfl : j = i := by
      by_contra hji
      exact hg (hS.homOrthogonal.eq_zero hji _)
    obtain ⟨c, hc⟩ := End.exists_smul_id_eq_of_surjective (hS.bijective_algebraMap j).2 (g ≫ f)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hg (by rw [← hc, zero_smul])
    have : IsSplitEpi f := IsSplitEpi.mk' ⟨c⁻¹ • g, by
      rw [Linear.smul_comp, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
    exact isIso_of_mono_of_isSplitEpi f

/-- **Every simple object is isomorphic to a member of a split simple family over a field.** -/
theorem exists_nonempty_iso_of_simple (X : C) [Simple X] : ∃ i, Nonempty (S i ≅ X) := by
  -- A nonzero morphism `g` from a member pairs nontrivially with some morphism back, since the
  -- composition pairing is perfect, so `g` is a split monomorphism into a simple object.
  obtain ⟨j, g, hg⟩ : ∃ j, ∃ g : S j ⟶ X, g ≠ 0 := by
    by_contra! h
    exact CategoryTheory.id_ne_zero X (hS.hom_ext fun j g ↦ by simp [h j g])
  let p := homPairingOfBijective (hS.bijective_algebraMap j) X
  obtain ⟨h, hh⟩ : ∃ h : X ⟶ S j, p g h ≠ 0 := by
    by_contra! H
    exact hg ((hS.isPerfPair_homPairingOfBijective j X).bijective_left.injective
      (LinearMap.ext fun h ↦ by rw [H h, map_zero, LinearMap.zero_apply]))
  have : IsSplitMono g := IsSplitMono.mk' ⟨(p g h)⁻¹ • h, by
    rw [Linear.comp_smul, ← homPairingOfBijective_smul_id (hS := hS.bijective_algebraMap j),
      smul_smul, inv_mul_cancel₀ hh, one_smul]⟩
  exact ⟨j, ⟨have := isIso_of_mono_of_ne_zero hg; asIso g⟩⟩

/-- The simple isomorphism classes of `C` are indexed by a split simple family over a field: `i`
goes to the class of `S i`. -/
def simpleClassesEquiv : ι ≃ SimpleClasses C :=
  Equiv.ofBijective (fun i ↦ have := hS.simple i; SimpleClasses.classOf (S i)) <| by
    refine ⟨fun i j hij ↦ ?_, fun T ↦ ?_⟩
    · have := hS.simple i
      have := hS.simple j
      obtain ⟨e⟩ := (SimpleClasses.classOf_eq_iff_nonempty_iso (S i) (S j)).1 hij
      by_contra h
      exact hS.id_ne_zero i (by rw [← e.hom_inv_id, hS.homOrthogonal.eq_zero h e.hom, zero_comp])
    · obtain ⟨i, ⟨e⟩⟩ := hS.exists_nonempty_iso_of_simple T.repr
      have := hS.simple i
      refine ⟨i, ?_⟩
      rw [← SimpleClasses.classOf_repr T, SimpleClasses.classOf_eq_iff_nonempty_iso]
      exact ⟨e⟩

/-- The simple class indexed by `i` is the class of `S i`. -/
@[simp]
theorem simpleClassesEquiv_apply (i : ι) :
    hS.simpleClassesEquiv i = (have := hS.simple i; SimpleClasses.classOf (S i)) :=
  (rfl)

/-- The representative of the simple class indexed by `i` is isomorphic to `S i`. -/
theorem nonempty_iso_simpleClassesEquiv_repr (i : ι) :
    Nonempty ((hS.simpleClassesEquiv i).repr ≅ S i) :=
  have := hS.simple i
  ⟨SimpleClasses.classOfReprIso (S i)⟩

end Field

section CommRing

variable {k : Type w} [CommRing k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily k S)
include hS

variable (k) in
/-- The functor sending `X` to the `ι`-graded family of finitely generated `k`-modules
`S i ⟶ X`, acting on morphisms by postcomposition. Over a field these are finite-dimensional
vector spaces. -/
@[expose]
def homFunctor : C ⥤ GradedObject ι (FGModuleCat.{v} k) where
  obj X i := ⟨ModuleCat.of k (S i ⟶ X), (ModuleCat.isFG_iff _).2 (hS.free_finite_hom i X).2⟩
  map f i := ObjectProperty.homMk (ModuleCat.ofHom (Linear.rightComp k (S i) f))

/-- The component of `homFunctor` at `X` in degree `i` is the space `S i ⟶ X`. -/
@[simp]
theorem homFunctor_obj_obj (X : C) (i : ι) :
    ((homFunctor k hS).obj X i).obj = ModuleCat.of k (S i ⟶ X) :=
  (rfl)

/-- The functor `homFunctor` acts on morphisms by postcomposition. -/
@[simp]
theorem homFunctor_map_hom {X Y : C} (f : X ⟶ Y) (i : ι) :
    ((homFunctor k hS).map f i).hom = ModuleCat.ofHom (Linear.rightComp k (S i) f) :=
  (rfl)

/-- The component in degree `i` of a morphism between objects in the image of `homFunctor`, as a
linear map of morphism spaces. -/
private def homFunctorApp {X Y : C} (φ : (homFunctor k hS).obj X ⟶ (homFunctor k hS).obj Y)
    (i : ι) : (S i ⟶ X) →ₗ[k] (S i ⟶ Y) :=
  (φ i).hom.hom

private theorem homFunctorApp_map {X Y : C} (f : X ⟶ Y) (i : ι) (g : S i ⟶ X) :
    homFunctorApp hS ((homFunctor k hS).map f) i g = g ≫ f :=
  (rfl)

private theorem homFunctor_hom_ext {X Y : C}
    {φ ψ : (homFunctor k hS).obj X ⟶ (homFunctor k hS).obj Y}
    (h : ∀ i, homFunctorApp hS φ i = homFunctorApp hS ψ i) : φ = ψ :=
  funext fun i ↦ FGModuleCat.hom_ext (h i)

/-- A morphism between objects in the image of `homFunctor` commutes with precomposition by
morphisms between members: these are scalars or zero. -/
private theorem comp_homFunctorApp {X Y : C}
    (φ : (homFunctor k hS).obj X ⟶ (homFunctor k hS).obj Y) {i j : ι} (h : S i ⟶ S j)
    (u : S j ⟶ X) : h ≫ homFunctorApp hS φ j u = homFunctorApp hS φ i (h ≫ u) := by
  by_cases hij : i = j
  · subst hij
    obtain ⟨c, rfl⟩ := End.exists_smul_id_eq_of_surjective (hS.bijective_algebraMap i).2 h
    rw [Linear.smul_comp, Linear.smul_comp, Category.id_comp, Category.id_comp, map_smul]
  · rw [hS.homOrthogonal.eq_zero hij h, zero_comp, zero_comp, map_zero]

/-- `homFunctor` is faithful. -/
instance : (homFunctor k hS).Faithful where
  map_injective {X Y f g} h := hS.hom_ext fun i u ↦ by
    rw [← homFunctorApp_map hS f, ← homFunctorApp_map hS g, h]

/-- `homFunctor` is full. -/
instance : (homFunctor k hS).Full where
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
    ((homFunctor k hS).obj X).HasFiniteSupport := by
  obtain ⟨s, hs⟩ := hS.exists_finset_hom_eq_zero X
  refine (GradedObject.hasFiniteSupport_iff _).2 ⟨s, fun i hi ↦ ?_⟩
  rw [FGModuleCat.isZero_iff_subsingleton]
  exact ⟨fun a b ↦ (hs i hi a).trans (hs i hi b).symm⟩

end CommRing

section Field

variable {k : Type w} [Field k]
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

variable {k : Type w} [Field k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C}

/-- **A category with a split simple family over a field is finite semisimple**, for any abelian
structure. -/
theorem isFiniteSemisimpleCategory (hS : IsSplitSimpleFamily k S) :
    IsFiniteSemisimpleCategory C where
  exists_biproduct_simples X := by
    obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
    exact ⟨κ, inferInstance, fun a ↦ S (f a), fun a ↦ hS.simple (f a), inferInstance, ⟨e⟩⟩

end Abelian

end TauCeti.IsSplitSimpleFamily
