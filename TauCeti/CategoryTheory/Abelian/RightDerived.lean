/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import TauCeti.Algebra.Homology.HomotopyCategory.Functor
public import TauCeti.Algebra.Homology.HomotopyCategory.Linear
public import TauCeti.Algebra.Homology.HomotopyCategory.PreservesHomology
public import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic

/-!
# Additivity, commutation with exact functors, and dimension shifting for right derived functors

Injective resolutions are additive after passing to the homotopy category: the sum of
two lifts is a lift of the sum, and lifts of the same morphism are homotopic. Thus right
derived functors of additive functors are additive. In the same way, over an `R`-linear
category a scalar multiple of a lift is a lift of the scalar multiple, so right derived functors
of `R`-linear functors are `R`-linear (`CategoryTheory.Functor.linear_rightDerived`). If the
functor is exact, its positive right derived functors vanish.

`CategoryTheory.NatIso.rightDerived` transports a natural isomorphism to right derived
functors, with the induced transformations as its hom and inverse.

Right derived functors also commute with exact functors which preserve injective objects
(`CategoryTheory.Functor.rightDerivedCompIso`): if `F ⋙ G ≅ H ⋙ F'` where `G` preserves
homology and `H` preserves homology and injective objects, then `RⁿF ⋙ G ≅ H ⋙ RⁿF'`.

The proof uses Mathlib's `InjectiveResolution.descHomotopy`, the uniqueness theorem for
lifts between injective resolutions.

## Dimension shifting

For a short exact sequence `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective, an injective resolution of `Q`
extends to one of `X` (`CategoryTheory.InjectiveResolution.ofShortExact`), which shifts the
right derived functors by one degree:

* `R^{n+2} G (X) ≅ R^{n+1} G (Q)` (`CategoryTheory.Functor.rightDerivedObjX₁IsoOfShortExact`), so
  `R^{n+1} G (Q)` vanishes if and only if `R^{n+2} G (X)` does
  (`CategoryTheory.Functor.isZero_rightDerived_obj_X₃_iff`);
* if `G` is left exact, then `R¹ G (X)` is the cokernel of `G I ⟶ G Q`
  (`CategoryTheory.Functor.rightDerivedOneIsoCokernel`), naturally in maps of such sequences
  (`CategoryTheory.Functor.rightDerivedOneIsoCokernel_inv_naturality`), so `G I ⟶ G Q` is an
  epimorphism if and only if `R¹ G (X)` vanishes
  (`CategoryTheory.Functor.epi_map_g_iff_isZero_rightDerived_one`), and
  `0 ⟶ G X ⟶ G I ⟶ G Q ⟶ 0` is short exact if and only if `R¹ G (X)` vanishes
  (`CategoryTheory.Functor.shortExact_map_iff_isZero_rightDerived_one`).

These are the dimension-shifting steps of inductive arguments on vanishing derived functors,
such as Leray's acyclicity theorem.

The composition comparison is computed on arbitrary chosen resolutions by
`Functor.rightDerivedCompIso_app_injectiveResolution`. On the class of a cocycle `P ⟶ Iⁿ` of any
injective resolution `I` it is given by the isomorphism `F ⋙ G ≅ H ⋙ F'` at `P`
(`Functor.map_liftCycles_comp_rightDerivedCompIso_hom_app`). It is natural in all four functors, for
transformations compatible with the given isomorphisms `F ⋙ G ≅ H ⋙ F'`
(`Functor.hcomp_comp_rightDerivedCompIso_hom`), in particular in `G` and `H`
(`Functor.app_rightDerived_obj_comp_rightDerivedCompIso_hom_app`).
Its special case with the identity as the
outer functor, `RⁿF ≅ H' ⋙ RⁿF''` for `F ≅ H' ⋙ F''`, is `Functor.rightDerivedPrecompIso`; in
degree zero it is compatible with the canonical maps `F ⟶ R⁰F` and `F'' ⟶ R⁰F''`
(`Functor.toRightDerivedZero_app_comp_rightDerivedPrecompIso_hom_app`).
-/

public section

open CategoryTheory

universe v u

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]

/-- Choosing injective resolutions preserves addition in the homotopy category. -/
instance additive_injectiveResolutions : (injectiveResolutions C).Additive where
  map_add {X Y} f g := by
    let I := injectiveResolution X
    let J := injectiveResolution Y
    have h := InjectiveResolution.descHomotopy (f + g)
      (InjectiveResolution.desc (f + g) J I)
      (InjectiveResolution.desc f J I + InjectiveResolution.desc g J I)
      (by simp) (by simp [Preadditive.comp_add, Preadditive.add_comp])
    exact (HomotopyCategory.eq_of_homotopy _ _ h).trans
      (Functor.map_add (HomotopyCategory.quotient C (ComplexShape.up ℕ)))

/-- Choosing injective resolutions preserves scalar multiplication in the homotopy category. -/
instance linear_injectiveResolutions (R : Type*) [Semiring R] [Linear R C] :
    (injectiveResolutions C).Linear R where
  map_smul {X Y} f a := by
    let I := injectiveResolution X
    let J := injectiveResolution Y
    have h := InjectiveResolution.descHomotopy (a • f)
      (InjectiveResolution.desc (a • f) J I) (a • InjectiveResolution.desc f J I)
      (by simp) (by
        rw [Linear.comp_smul, InjectiveResolution.desc_commutes]
        -- morphisms out of `X[0]` are determined by their component in degree `0`
        refine HomologicalComplex.from_single_hom_ext ?_
        simp only [HomologicalComplex.comp_f, HomologicalComplex.smul_f_apply,
          HomologicalComplex.single_map_f_self, Linear.smul_comp, Linear.comp_smul,
          Category.assoc])
    exact (HomotopyCategory.eq_of_homotopy _ _ h).trans
      (Functor.map_smul (HomotopyCategory.quotient C (ComplexShape.up ℕ)) _ _)

variable {C} {D : Type*} [Category* D] [Abelian D]

/-- On an object with a chosen injective resolution `P`, the transformation of right derived
functors induced by `α : F ⟶ G` is the map induced by `α` on the cohomology of `F (P)` and
`G (P)`. -/
@[reassoc]
lemma InjectiveResolution.isoRightDerivedObj_inv_comp_rightDerived_app {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) {X : C} (P : InjectiveResolution X) (n : ℕ) :
    (P.isoRightDerivedObj F n).inv ≫ (NatTrans.rightDerived α n).app X =
      HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex α _).app P.cocomplex) n ≫
        (P.isoRightDerivedObj G n).inv := by
  rw [P.rightDerived_app_eq, Iso.inv_hom_id_assoc, HomologicalComplex.homologyFunctor_map]

/-- Right derived functors of an additive functor are additive. -/
instance Functor.additive_rightDerived (F : C ⥤ D) [F.Additive] (q : ℕ) :
    (F.rightDerived q).Additive :=
  inferInstanceAs ((injectiveResolutions C ⋙ F.mapHomotopyCategory _ ⋙
    HomotopyCategory.homologyFunctor D _ q).Additive)

/-- Right derived functors of a linear functor are linear. -/
instance Functor.linear_rightDerived (R : Type*) [Semiring R] [CategoryTheory.Linear R C]
    [CategoryTheory.Linear R D] (F : C ⥤ D) [F.Additive] [F.Linear R] (q : ℕ) :
    (F.rightDerived q).Linear R :=
  inferInstanceAs ((injectiveResolutions C ⋙ F.mapHomotopyCategory _ ⋙
    HomotopyCategory.homologyFunctor D _ q).Linear R)

/-- A natural isomorphism between additive functors induces an isomorphism between their
right derived functors in each degree. -/
noncomputable def NatIso.rightDerived {F G : C ⥤ D} [F.Additive] [G.Additive]
    (e : F ≅ G) (n : ℕ) : F.rightDerived n ≅ G.rightDerived n where
  hom := e.hom.rightDerived n
  inv := e.inv.rightDerived n
  hom_inv_id := by rw [← NatTrans.rightDerived_comp, e.hom_inv_id, NatTrans.rightDerived_id]
  inv_hom_id := by rw [← NatTrans.rightDerived_comp, e.inv_hom_id, NatTrans.rightDerived_id]

/-- The forward map of the derived isomorphism is the derived forward transformation. -/
@[simp]
lemma NatIso.rightDerived_hom {F G : C ⥤ D} [F.Additive] [G.Additive]
    (e : F ≅ G) (n : ℕ) : (NatIso.rightDerived e n).hom = e.hom.rightDerived n :=
  (rfl)

/-- The inverse map of the derived isomorphism is the derived inverse transformation. -/
@[simp]
lemma NatIso.rightDerived_inv {F G : C ⥤ D} [F.Additive] [G.Additive]
    (e : F ≅ G) (n : ℕ) : (NatIso.rightDerived e n).inv = e.inv.rightDerived n :=
  (rfl)

/-- A transformation that is an isomorphism on injective objects induces isomorphisms on right
derived functors. -/
lemma NatTrans.isIso_rightDerived {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)
    (hτ : ∀ (X : C) [Injective X], IsIso (τ.app X)) (n : ℕ) : IsIso (τ.rightDerived n) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun X ↦ ?_
  let t := (NatTrans.mapHomologicalComplex τ _).app (injectiveResolution X).cocomplex
  have (i : ℕ) : IsIso (t.f i) := by
    rw [NatTrans.mapHomologicalComplex_app_f]
    exact hτ _
  have := HomologicalComplex.Hom.isIso_of_components t
  rw [(injectiveResolution X).rightDerived_app_eq]
  infer_instance

/-- The canonical transformation `F ⟶ R⁰F` induces isomorphisms `RⁿF ⟶ Rⁿ(R⁰F)`. -/
instance Functor.isIso_rightDerived_toRightDerivedZero (F : C ⥤ D) [F.Additive] (n : ℕ) :
    IsIso (F.toRightDerivedZero.rightDerived n) :=
  F.toRightDerivedZero.isIso_rightDerived (fun _ _ ↦ inferInstance) n

/-- An exact additive functor has no positive right derived functors. -/
theorem Functor.isZero_rightDerived_succ (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (X : C) (q : ℕ) : Limits.IsZero ((F.rightDerived (q + 1)).obj X) := by
  let I := injectiveResolution X
  refine Limits.IsZero.of_iso ?_ (I.isoRightDerivedObj F (q + 1))
  rw [HomologicalComplex.homologyFunctor_obj,
    ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 1 + 1) (by simp) (by simp)]
  exact (I.exact_succ q).map F

/-- **Right derived functors commute with exact functors preserving injective objects.**
Let `F : C ⥤ D` and `F' : C' ⥤ D'` be additive functors, `G : D ⥤ D'` an additive functor
preserving homology, and `H : C ⥤ C'` an additive functor preserving homology and injective
objects, with `F ⋙ G ≅ H ⋙ F'`. Then `RⁿF ⋙ G ≅ H ⋙ RⁿF'` for every `n`.

Indeed `H` sends an injective resolution of `X` to an injective resolution of `H.obj X`, and `G`
commutes with taking homology. -/
noncomputable def Functor.rightDerivedCompIso {C' : Type*} [Category* C'] [Abelian C']
    [HasInjectiveResolutions C'] {D' : Type*} [Category* D'] [Abelian D']
    (F : C ⥤ D) [F.Additive] (G : D ⥤ D') [G.Additive] [G.PreservesHomology]
    (H : C ⥤ C') [H.Additive] [H.PreservesInjectiveObjects] [H.PreservesHomology]
    (F' : C' ⥤ D') [F'.Additive] (e : F ⋙ G ≅ H ⋙ F') (n : ℕ) :
    F.rightDerived n ⋙ G ≅ H ⋙ F'.rightDerived n :=
  -- `RⁿF` is `injectiveResolutions C ⋙ F.mapHomotopyCategory _ ⋙ homologyFunctor _ _ n`
  Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (injectiveResolutions C ⋙ F.mapHomotopyCategory _)
      (G.mapHomotopyCategoryCompHomologyFunctorIso _ n).symm ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (injectiveResolutions C)
      ((Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight (Functor.mapHomotopyCategoryCompIso e _ ≪≫
          (Functor.mapHomotopyCategoryCompIso (Iso.refl (H ⋙ F')) _).symm) _ ≪≫
        Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight H.injectiveResolutionsCompIso _ ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft H (Functor.associator _ _ _).symm

/-! ### Dimension shifting

Let `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` be a short exact sequence with `I` injective. An injective resolution
`Q ⟶ R⁰ ⟶ R¹ ⟶ ⋯` of `Q` extends to the injective resolution `X ⟶ I ⟶ R⁰ ⟶ R¹ ⟶ ⋯` of `X`
(`InjectiveResolution.ofShortExact`). Computing the right derived functors of `G` with these two
resolutions shifts degrees by one, without the long exact sequence of right derived functors. -/

section DimensionShift

open Limits

namespace Functor

variable (G : C ⥤ D) [G.Additive] {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂]

include hS in
/-- **Dimension shifting.** For a short exact sequence `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective,
`R^{n+2} G (X) ≅ R^{n+1} G (Q)`: an injective resolution of `Q` computes the right side, and its
extension `X ⟶ I ⟶ R⁰ ⟶ R¹ ⟶ ⋯` (`InjectiveResolution.ofShortExact`) computes the left side,
with the same differentials one degree higher. -/
noncomputable def rightDerivedObjX₁IsoOfShortExact (n : ℕ) :
    (G.rightDerived (n + 2)).obj S.X₁ ≅ (G.rightDerived (n + 1)).obj S.X₃ :=
  let R := injectiveResolution S.X₃
  (R.ofShortExact hS).isoRightDerivedObj G (n + 2) ≪≫
    HomologicalComplex.homologyIsoSc' _ (n + 1) (n + 2) (n + 3) (by simp) (by simp) ≪≫
    -- the short complexes in degrees `n + 2` and `n + 1` agree by unfolding `augment`
    (HomologicalComplex.homologyIsoSc' ((G.mapHomologicalComplex _).obj R.cocomplex) n (n + 1)
      (n + 2) (by simp) (by simp)).symm ≪≫
    (R.isoRightDerivedObj G (n + 1)).symm

include hS in
/-- **Dimension shifting.** For a short exact sequence `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective,
`R^{n+1} G (Q)` vanishes if and only if `R^{n+2} G (X)` does. -/
theorem isZero_rightDerived_obj_X₃_iff (n : ℕ) :
    IsZero ((G.rightDerived (n + 1)).obj S.X₃) ↔ IsZero ((G.rightDerived (n + 2)).obj S.X₁) :=
  (G.rightDerivedObjX₁IsoOfShortExact hS n).isZero_iff.symm

omit [HasInjectiveResolutions C] in
/-- For an injective resolution `R` of `Q`, the short complex in degree one of `G` applied to the
resolution `X ⟶ I ⟶ R⁰ ⟶ R¹ ⟶ ⋯` (`InjectiveResolution.ofShortExact`) is
`G I ⟶ G (R⁰) ⟶ G (R¹)`, with differentials `G (S.g ≫ R.ι₀)` and `G (R⁰ ⟶ R¹)`. -/
-- The degree `n + 1` object of `CochainComplex.augment` is the degree `n` object of `R`, and its
-- differentials in degrees `0 ⟶ 1` and `1 ⟶ 2` are `S.g ≫ R.ι₀` and `R.cocomplex.d 0 1`, all by
-- unfolding `augment`, so the components are identities.
noncomputable def mapOfShortExactScOneIso (R : InjectiveResolution S.X₃) :
    ((G.mapHomologicalComplex _).obj (R.ofShortExact hS).cocomplex).sc' 0 1 2 ≅
      ShortComplex.mk (G.map (S.g ≫ R.ι₀)) (G.map (R.cocomplex.d 0 1))
        (by rw [← G.map_comp]; simp) :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

omit [HasInjectiveResolutions C] in
/-- The middle component of the inverse of `mapOfShortExactScOneIso` is the identity of
`G (R⁰)`. -/
lemma comp_mapOfShortExactScOneIso_inv_τ₂ (R : InjectiveResolution S.X₃) {Z : D}
    (f : Z ⟶ G.obj (R.cocomplex.X 0)) :
    f ≫ (G.mapOfShortExactScOneIso hS R).inv.τ₂ = f :=
  Category.comp_id f

include hS in
/-- **The first right derived functor as a cokernel.** For a left exact functor `G` and a short
exact sequence `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective, `R¹ G (X)` is the cokernel of
`G I ⟶ G Q`. Its inverse is described by `Functor.π_rightDerivedOneIsoCokernel_inv`. -/
noncomputable def rightDerivedOneIsoCokernel [PreservesFiniteLimits G] :
    (G.rightDerived 1).obj S.X₁ ≅ cokernel (G.map S.g) :=
  let R := injectiveResolution S.X₃
  -- `G (R⁰)` has kernel `G Q` along `G (R⁰ ⟶ R¹)`, as `G` is left exact.
  let T := ShortComplex.mk (G.map R.ι₀) (G.map (R.cocomplex.d 0 1))
    (by rw [← G.map_comp]; simp)
  have hT : T.Exact := R.exact_ι₀.map_of_mono_of_preservesKernel G inferInstance inferInstance
  have : Mono T.f := inferInstanceAs (Mono (G.map R.ι₀))
  have : Epi (kernel.lift T.g T.f T.zero) := hT.epi_kernelLift
  have : IsIso (kernel.lift T.g T.f T.zero) := isIso_of_mono_of_epi _
  -- `G` applied to the resolution `X ⟶ I ⟶ R⁰ ⟶ R¹ ⟶ ⋯` has short complex `G I ⟶ G (R⁰) ⟶ G (R¹)`
  -- in degree one (`mapOfShortExactScOneIso`).
  let T' := ShortComplex.mk (G.map (S.g ≫ R.ι₀)) (G.map (R.cocomplex.d 0 1))
    (by rw [← G.map_comp]; simp)
  (R.ofShortExact hS).isoRightDerivedObj G 1 ≪≫
    HomologicalComplex.homologyIsoSc' _ 0 1 2 (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (G.mapOfShortExactScOneIso hS R) ≪≫
    (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel T').homologyIso ≪≫
    cokernelIsoOfEq (show kernel.lift T'.g T'.f T'.zero = G.map S.g ≫ kernel.lift T.g T.f T.zero by
      ext; simp [T, T']) ≪≫
    cokernelCompIsIso _ _

/-- The inverse of `rightDerivedOneIsoCokernel` sends the class of a section of `G Q` to the class
of its image in `G (R⁰)`, a cycle in degree one of `G` applied to the injective resolution
`X ⟶ I ⟶ R⁰ ⟶ R¹ ⟶ ⋯` of `X` extending the chosen resolution `Q ⟶ R⁰ ⟶ R¹ ⟶ ⋯` of `Q`. -/
@[reassoc (attr := simp)]
lemma π_rightDerivedOneIsoCokernel_inv [PreservesFiniteLimits G] :
    cokernel.π (G.map S.g) ≫ (G.rightDerivedOneIsoCokernel hS).inv =
      ((G.mapHomologicalComplex _).obj
          ((injectiveResolution S.X₃).ofShortExact hS).cocomplex).liftCycles
        (G.map (injectiveResolution S.X₃).ι₀) 2 (by simp)
        (show G.map _ ≫ G.map ((injectiveResolution S.X₃).cocomplex.d 0 1) = 0 by
          rw [← G.map_comp]; simp) ≫
      HomologicalComplex.homologyπ _ 1 ≫
      (((injectiveResolution S.X₃).ofShortExact hS).isoRightDerivedObj G 1).inv := by
  simp only [rightDerivedOneIsoCokernel, Iso.trans_inv, ShortComplex.homologyMapIso_inv,
    cokernelCompIsIso_inv, Category.assoc, cokernel.π_desc_assoc,
    π_comp_cokernelIsoOfEq_inv_assoc]
  have h := (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
    (ShortComplex.mk (G.map (S.g ≫ (injectiveResolution S.X₃).ι₀))
      (G.map ((injectiveResolution S.X₃).cocomplex.d 0 1))
      (by rw [← G.map_comp]; simp))).π_comp_homologyIso_inv
  rw [ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel_π] at h
  rw [reassoc_of% h, ShortComplex.homologyπ_naturality_assoc,
    HomologicalComplex.π_homologyIsoSc'_inv_assoc]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) (congrArg (· ≫ _) ?_)
  rw [← cancel_mono (HomologicalComplex.iCycles _ 1)]
  -- `G.map R.ι₀` is stated as a morphism into the degree-one object `G (R⁰)` of the mapped
  -- complex, so `liftCycles_i` is applied by unification rather than by rewriting.
  refine Eq.trans ?_ (HomologicalComplex.liftCycles_i _ _ _ _ _).symm
  refine Eq.trans ?_ (G.comp_mapOfShortExactScOneIso_inv_τ₂ hS _ (G.map _))
  simp

/-- The inverse of the cokernel presentation of `R¹ G` is natural in a map between short exact
sequences with injective middle terms. -/
@[reassoc]
theorem rightDerivedOneIsoCokernel_inv_naturality [PreservesFiniteLimits G] {T : ShortComplex C}
    (hT : T.ShortExact) [Injective T.X₂] (φ : S ⟶ T) :
    cokernel.map (G.map S.g) (G.map T.g) (G.map φ.τ₂) (G.map φ.τ₃)
        (by rw [← G.map_comp, φ.comm₂₃, G.map_comp]) ≫
      (G.rightDerivedOneIsoCokernel hT).inv =
        (G.rightDerivedOneIsoCokernel hS).inv ≫ (G.rightDerived 1).map φ.τ₁ := by
  let R := injectiveResolution S.X₃
  let Q := injectiveResolution T.X₃
  let ψ := R.ofShortExactMap hS hT φ Q
  rw [← cancel_epi (cokernel.π (G.map S.g)), cokernel.map, cokernel.π_desc_assoc,
    Category.assoc, G.π_rightDerivedOneIsoCokernel_inv_assoc hS,
    G.π_rightDerivedOneIsoCokernel_inv hT]
  -- From here on the goal contains `G.map R.ι₀` and `G.map Q.ι₀`, whose targets `G (R⁰)` and
  -- `G (Q⁰)` are the degree-one objects of the mapped extended resolutions only up to unfolding
  -- `augment`. The goal is therefore not type-correct at the transparency `rw` uses to abstract
  -- patterns, and these rewrites need `erw`.
  erw [(R.ofShortExact hS).isoRightDerivedObj_inv_naturality φ.τ₁ _ ψ
      (R.ofShortExact_ι_f_zero_comp_ofShortExactMap_f_zero hS hT φ Q) G 1,
    Functor.comp_map, HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  -- Both maps into the target cycles have the same composite with the cycle inclusion.
  simp only [← Category.assoc]
  apply congrArg (· ≫ _)
  apply congrArg (· ≫ _)
  -- `erw` for the same reason: `liftCycles_i` must match `G.map Q.ι₀` against a morphism into the
  -- degree-one object of the mapped extended resolution.
  erw [← cancel_mono (((G.mapHomologicalComplex _).obj (Q.ofShortExact hT).cocomplex).iCycles 1),
    Category.assoc, HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
  -- The degree-one component of the extended comparison is the degree-zero tail comparison.
  -- The goal composes through the degree-one objects of the extended resolutions, which are
  -- `R⁰` and `Q⁰` only up to unfolding `augment`, so the equation is applied by unification.
  rw [Functor.mapHomologicalComplex_map_f, InjectiveResolution.ofShortExactMap_f_succ]
  exact (G.map_comp _ _).symm.trans ((congrArg G.map
    (InjectiveResolution.ι₀_comp_desc_f_zero φ.τ₃ Q R).symm).trans (G.map_comp _ _))

include hS in
/-- **Dimension shifting in degree one.** For a left exact functor `G` and a short exact sequence
`0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective, `G I ⟶ G Q` is an epimorphism if and only if `R¹ G (X)`
vanishes. -/
theorem epi_map_g_iff_isZero_rightDerived_one [PreservesFiniteLimits G] :
    Epi (G.map S.g) ↔ IsZero ((G.rightDerived 1).obj S.X₁) :=
  (Preadditive.epi_iff_isZero_cokernel _).trans (G.rightDerivedOneIsoCokernel hS).isZero_iff.symm

include hS in
/-- For a left exact functor `G` and a short exact sequence `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I`
injective, `0 ⟶ G X ⟶ G I ⟶ G Q ⟶ 0` is short exact if and only if `R¹ G (X)` vanishes. -/
theorem shortExact_map_iff_isZero_rightDerived_one [PreservesFiniteLimits G] :
    (S.map G).ShortExact ↔ IsZero ((G.rightDerived 1).obj S.X₁) :=
  ⟨fun h ↦ (G.epi_map_g_iff_isZero_rightDerived_one hS).1 h.epi_g, fun h ↦
    { exact := hS.exact.map_of_mono_of_preservesKernel G hS.mono_f inferInstance
      mono_f := have := hS.mono_f; inferInstanceAs (Mono (G.map S.f))
      epi_g := (G.epi_map_g_iff_isZero_rightDerived_one hS).2 h }⟩

end Functor

end DimensionShift

end CategoryTheory

/-! ### Chosen-resolution computation of the native composition comparison -/

universe u' v' u₂ v₂ u₃ v₃

namespace CategoryTheory.Functor
variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

/-- The chosen-resolution derived-object isomorphism factors through homotopy homology. -/
theorem _root_.CategoryTheory.InjectiveResolution.isoRightDerivedObj_eq_mapIso
    {X : C} (I : InjectiveResolution X) (F : C ⥤ D) [F.Additive] (n : ℕ) :
    I.isoRightDerivedObj F n =
      (HomotopyCategory.homologyFunctor D (ComplexShape.up ℕ) n).mapIso
        ((F.mapHomotopyCategory (ComplexShape.up ℕ)).mapIso I.iso) ≪≫
      (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℕ) n).app
        ((F.mapHomologicalComplex _).obj I.cocomplex) := by
  apply Iso.ext
  -- The chosen-resolution object iso is defined through the quotient homology factorization.
  change (HomotopyCategory.homologyFunctor D (ComplexShape.up ℕ) n).map
      ((F.mapHomotopyCategory (ComplexShape.up ℕ)).map I.iso.hom ≫
        (F.mapHomotopyCategoryFactors (ComplexShape.up ℕ)).hom.app I.cocomplex) ≫ _ = _
  erw [CategoryTheory.Functor.mapHomotopyCategoryFactors_hom_app, Category.comp_id]
  rfl

section Component
variable {C' : Type u₂} [Category.{v₂} C'] [Abelian C'] [HasInjectiveResolutions C']
  {D' : Type u₃} [Category.{v₃} D'] [Abelian D']
  (F : C ⥤ D) [F.Additive]
  (G : D ⥤ D') [G.Additive] [G.PreservesHomology]
  (H' : C ⥤ C') [H'.Additive] [H'.PreservesInjectiveObjects] [H'.PreservesHomology]
  (F' : C' ⥤ D') [F'.Additive] (e : F ⋙ G ≅ H' ⋙ F')

private def comparisonComplexIso (K : CochainComplex C ℕ) :
    (G.mapHomologicalComplex _).obj ((F.mapHomologicalComplex _).obj K) ≅
      (F'.mapHomologicalComplex _).obj ((H'.mapHomologicalComplex _).obj K) :=
  (CategoryTheory.Functor.mapHomologicalComplexCompIso e _).app K ≪≫
    ((CategoryTheory.Functor.mapHomologicalComplexCompIso (Iso.refl (H' ⋙ F')) _).app K).symm

private noncomputable def comparisonHomotopyIso (n : ℕ) :
    (F.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
      HomotopyCategory.homologyFunctor D (ComplexShape.up ℕ) n) ⋙ G ≅
      H'.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
        F'.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
          HomotopyCategory.homologyFunctor D' (ComplexShape.up ℕ) n :=
  CategoryTheory.Functor.associator _ _ _ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (F.mapHomotopyCategory _)
      (G.mapHomotopyCategoryCompHomologyFunctorIso _ n).symm ≪≫
    (CategoryTheory.Functor.associator _ _ _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight
      (CategoryTheory.Functor.mapHomotopyCategoryCompIso e _ ≪≫
        (CategoryTheory.Functor.mapHomotopyCategoryCompIso (Iso.refl (H' ⋙ F')) _).symm) _ ≪≫
    CategoryTheory.Functor.associator _ _ _

private theorem derivedComparison_homotopy_canonical (X : C) (n : ℕ) :
    (CategoryTheory.Functor.rightDerivedCompIso F G H' F' e n).hom.app X =
      (comparisonHomotopyIso F G H' F' e n).hom.app ((injectiveResolutions C).obj X) ≫
        (F'.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
          HomotopyCategory.homologyFunctor D' (ComplexShape.up ℕ) n).map
            (H'.injectiveResolutionsCompIso.hom.app X) := by
  dsimp [CategoryTheory.Functor.rightDerivedCompIso, comparisonHomotopyIso,
    CategoryTheory.Functor.associator, CategoryTheory.Functor.rightDerived,
    CategoryTheory.Functor.rightDerivedToHomotopyCategory]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]


private theorem derivedComparison_homotopy_arbitrary {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (CategoryTheory.Functor.rightDerivedCompIso F G H' F' e n).hom.app X ≫
        (F'.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
          HomotopyCategory.homologyFunctor D' (ComplexShape.up ℕ) n).map
            (H'.mapInjectiveResolution I).iso.hom =
      G.map ((HomotopyCategory.homologyFunctor D (ComplexShape.up ℕ) n).map
        ((F.mapHomotopyCategory (ComplexShape.up ℕ)).map I.iso.hom)) ≫
      (comparisonHomotopyIso F G H' F' e n).hom.app
        ((HomotopyCategory.quotient C (ComplexShape.up ℕ)).obj I.cocomplex) := by
  let T := F'.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
    HomotopyCategory.homologyFunctor D' (ComplexShape.up ℕ) n
  -- After the canonical rewrite, the source is `(F.rightDerived n ⋙ G).obj X`, which is the
  -- homotopy-category homology of the chosen resolution only once `rightDerived` is unfolded;
  -- `rw [Category.assoc]` then fails with a motive type mismatch, so `erw` is needed.
  erw [derivedComparison_homotopy_canonical, Category.assoc, ← T.map_comp,
    injectiveResolutionsCompIso_hom_app_comp_iso_hom]
  exact ((comparisonHomotopyIso F G H' F' e n).hom.naturality I.iso.hom).symm


omit [HasInjectiveResolutions C]
  [HasInjectiveResolutions C'] [H'.PreservesInjectiveObjects] [H'.PreservesHomology] in
private theorem comparisonHomotopy_complex_component (K : CochainComplex C ℕ) (n : ℕ) :
    (comparisonHomotopyIso F G H' F' e n).app
        ((HomotopyCategory.quotient C (ComplexShape.up ℕ)).obj K) =
      G.mapIso ((HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℕ) n).app
          ((F.mapHomologicalComplex _).obj K)) ≪≫
        ((G.mapHomologicalComplexCompHomologyFunctorIso _ n).app
          ((F.mapHomologicalComplex _).obj K)).symm ≪≫
        (HomologicalComplex.homologyFunctor D' (ComplexShape.up ℕ) n).mapIso
          (comparisonComplexIso F G H' F' e K) ≪≫
        ((HomotopyCategory.homologyFunctorFactors D' (ComplexShape.up ℕ) n).app
          ((F'.mapHomologicalComplex _).obj ((H'.mapHomologicalComplex _).obj K))).symm := by
  apply Iso.ext
  simp only [comparisonHomotopyIso, comparisonComplexIso, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp, Category.comp_id, Iso.app_inv,
    Functor.mapIso_hom]
  -- `F.mapHomotopyCategory` sends the class of `K` to the class of `F` applied to `K`.
  have hG : (G.mapHomotopyCategoryCompHomologyFunctorIso (ComplexShape.up ℕ) n).inv.app
      ((F.mapHomotopyCategory (ComplexShape.up ℕ)).obj
        ((HomotopyCategory.quotient C (ComplexShape.up ℕ)).obj K)) = _ :=
    G.mapHomotopyCategoryCompHomologyFunctorIso_inv_app _ n ((F.mapHomologicalComplex _).obj K)
  have hn := (HomotopyCategory.homologyFunctorFactors D' (ComplexShape.up ℕ) n).inv.naturality
    ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℕ)).hom.app K ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (H' ⋙ F')) (ComplexShape.up ℕ)).inv.app K)
  simp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [hG, mapHomotopyCategoryCompIso_hom_app_quotient_obj,
    mapHomotopyCategoryCompIso_inv_app_quotient_obj,
    ← Functor.map_comp]
  simp only [Category.assoc]
  -- The remaining square is naturality of `homologyFunctorFactors` for the comparison map.
  rw [← hn]

/-- Compute the native derived composition comparison using any injective resolution. -/
theorem rightDerivedCompIso_app_injectiveResolution {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (CategoryTheory.Functor.rightDerivedCompIso F G H' F' e n).app X =
      G.mapIso (I.isoRightDerivedObj F n) ≪≫
        ((G.mapHomologicalComplexCompHomologyFunctorIso _ n).app
          ((F.mapHomologicalComplex _).obj I.cocomplex)).symm ≪≫
        (HomologicalComplex.homologyFunctor D' (ComplexShape.up ℕ) n).mapIso
          ((Functor.mapHomologicalComplexCompIso e _).app I.cocomplex ≪≫
            ((Functor.mapHomologicalComplexCompIso (Iso.refl (H' ⋙ F')) _).app I.cocomplex).symm) ≪≫
        ((H'.mapInjectiveResolution I).isoRightDerivedObj F' n).symm := by
  apply Iso.ext
  -- `derivedComparison_homotopy_arbitrary` computes the comparison after the homotopy-homology
  -- image of the chosen-resolution iso of `H'.mapInjectiveResolution I`; move that iso across.
  have t : (rightDerivedCompIso F G H' F' e n).hom.app X = _ ≫
      (F'.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
        HomotopyCategory.homologyFunctor D' (ComplexShape.up ℕ) n).map
          (H'.mapInjectiveResolution I).iso.inv :=
    (Iso.eq_comp_inv ((F'.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
      HomotopyCategory.homologyFunctor D' (ComplexShape.up ℕ) n).mapIso
        (H'.mapInjectiveResolution I).iso)).2 (derivedComparison_homotopy_arbitrary F G H' F' e I n)
  have q := congrArg Iso.hom (comparisonHomotopy_complex_component F G H' F' e I.cocomplex n)
  have hI := congrArg Iso.hom (I.isoRightDerivedObj_eq_mapIso F n)
  have hJ := congrArg Iso.inv ((H'.mapInjectiveResolution I).isoRightDerivedObj_eq_mapIso F' n)
  simp only [Iso.app_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.mapIso_inv] at q hI hJ
  -- `(H'.mapInjectiveResolution I).cocomplex` is `H'` applied to `I.cocomplex` by definition; in
  -- that form the last two factors of the right side are the composite `hJ`.
  have hlast : ((HomologicalComplex.homologyFunctor D' (ComplexShape.up ℕ) n).mapIso
        (comparisonComplexIso F G H' F' e I.cocomplex) ≪≫
        ((H'.mapInjectiveResolution I).isoRightDerivedObj F' n).symm).hom =
      (HomologicalComplex.homologyFunctor D' (ComplexShape.up ℕ) n).map
        (comparisonComplexIso F G H' F' e I.cocomplex).hom
        ≫ (HomotopyCategory.homologyFunctorFactors D' (ComplexShape.up ℕ) n).inv.app
          ((F'.mapHomologicalComplex (ComplexShape.up ℕ)).obj
            ((H'.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) ≫
        (F'.mapHomotopyCategory (ComplexShape.up ℕ) ⋙
          HomotopyCategory.homologyFunctor D' (ComplexShape.up ℕ) n).map
            (H'.mapInjectiveResolution I).iso.inv :=
    congrArg (_ ≫ ·) hJ
  dsimp only [Iso.app_hom, Iso.trans_hom, Functor.mapIso_hom]
  rw [t, q, hI, Iso.symm_hom]
  unfold comparisonComplexIso at hlast
  rw [hlast]
  rw [Iso.app_inv]
  -- The two sides agree up to `Functor.map_comp` and reassociation. Some of the intermediate
  -- objects agree only after unfolding `Functor.mapHomotopyCategory` and
  -- `Functor.mapInjectiveResolution`, so the steps are assembled by unification, not by `rw`:
  -- four `Category.assoc` steps reassociate the left side, then `G.map_comp` merges its first
  -- two factors.
  exact ((Category.assoc _ _ _).trans <| whisker_eq _ <| (Category.assoc _ _ _).trans <|
      whisker_eq _ <| (Category.assoc _ _ _).trans <| whisker_eq _ (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans (eq_whisker (G.map_comp _ _).symm _))

/-- On any injective resolution `I`, the comparison of derived functors is induced by an
isomorphism of complexes `G(F(I)) ≅ F'(H'(I))` that is `e : F ⋙ G ≅ H' ⋙ F'` in every degree. -/
private lemma exists_rightDerivedCompIso_hom_app_eq {X : C} (I : InjectiveResolution X) (n : ℕ) :
    ∃ E : (G.mapHomologicalComplex _).obj ((F.mapHomologicalComplex _).obj I.cocomplex) ≅
        (F'.mapHomologicalComplex _).obj (H'.mapInjectiveResolution I).cocomplex,
      (∀ i, E.hom.f i = e.hom.app (I.cocomplex.X i)) ∧
      (F.rightDerivedCompIso G H' F' e n).hom.app X = G.map (I.isoRightDerivedObj F n).hom ≫
        (G.mapHomologicalComplexCompHomologyFunctorIso _ n).inv.app _ ≫
        HomologicalComplex.homologyMap E.hom n ≫
        ((H'.mapInjectiveResolution I).isoRightDerivedObj F' n).inv :=
  -- `(H'.mapInjectiveResolution I).cocomplex` is `H'` applied to `I.cocomplex` by definition.
  ⟨comparisonComplexIso F G H' F' e I.cocomplex, fun i ↦ by
    dsimp only [comparisonComplexIso, Iso.trans_hom, HomologicalComplex.comp_f,
      NatTrans.mapHomologicalComplex_app_f, mapHomologicalComplexCompIso_inv_app_f,
      Iso.refl_inv, NatTrans.id_app]
    -- The second comparison is the identity of `F'.obj (H'.obj (I.cocomplex.X i))` in degree `i`.
    exact Category.comp_id _,
    -- The homology functor acts on morphisms by `HomologicalComplex.homologyMap`.
    congrArg Iso.hom (F.rightDerivedCompIso_app_injectiveResolution G H' F' e I n)⟩

variable {G₁ G₂ : D ⥤ D'} [G₁.Additive] [G₁.PreservesHomology]
  [G₂.Additive] [G₂.PreservesHomology] {H₁ H₂ : C ⥤ C'} [H₁.Additive]
  [H₁.PreservesInjectiveObjects] [H₁.PreservesHomology] [H₂.Additive]
  [H₂.PreservesInjectiveObjects] [H₂.PreservesHomology]

/-- The comparison of right derived functors for a square `Fᵢ ⋙ Gᵢ ≅ Hᵢ ⋙ Pᵢ` is natural in
compatible transformations of all four functors. Here `Gᵢ` and `Hᵢ` preserve homology, and `Hᵢ`
preserves injective objects.

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians. -/
@[reassoc]
theorem hcomp_comp_rightDerivedCompIso_hom {F₁ F₂ : C ⥤ D} [F₁.Additive] [F₂.Additive]
    {P₁ P₂ : C' ⥤ D'} [P₁.Additive] [P₂.Additive]
    (e₁ : F₁ ⋙ G₁ ≅ H₁ ⋙ P₁) (e₂ : F₂ ⋙ G₂ ≅ H₂ ⋙ P₂)
    (τ : F₁ ⟶ F₂) (α : G₁ ⟶ G₂) (η : H₁ ⟶ H₂) (β : P₁ ⟶ P₂)
    (h : (τ ◫ α) ≫ e₂.hom = e₁.hom ≫ (η ◫ β)) (n : ℕ) :
    (τ.rightDerived n ◫ α) ≫ (F₂.rightDerivedCompIso G₂ H₂ P₂ e₂ n).hom =
      (F₁.rightDerivedCompIso G₁ H₁ P₁ e₁ n).hom ≫ (η ◫ β.rightDerived n) := by
  ext X
  let I := injectiveResolution X
  obtain ⟨E₁, hE₁, h₁⟩ := F₁.exists_rightDerivedCompIso_hom_app_eq G₁ H₁ P₁ e₁ I n
  obtain ⟨E₂, hE₂, h₂⟩ := F₂.exists_rightDerivedCompIso_hom_app_eq G₂ H₂ P₂ e₂ I n
  let t := (NatTrans.mapHomologicalComplex τ (.up ℕ)).app I.cocomplex
  -- These cocomplexes are `H₁` and `H₂` applied to `I.cocomplex` by definition.
  let φ : (H₁.mapInjectiveResolution I).cocomplex ⟶ (H₂.mapInjectiveResolution I).cocomplex :=
    (NatTrans.mapHomologicalComplex η _).app I.cocomplex
  have hφ (i : ℕ) : φ.f i = η.app (I.cocomplex.X i) := NatTrans.mapHomologicalComplex_app_f _ _ _ _
  have comm : (G₁.mapHomologicalComplex _).map t ≫
      (NatTrans.mapHomologicalComplex α _).app _ ≫ E₂.hom =
      E₁.hom ≫ (NatTrans.mapHomologicalComplex β _).app _ ≫
        (P₂.mapHomologicalComplex _).map φ := by
    ext i
    simp only [HomologicalComplex.comp_f, mapHomologicalComplex_map_f, hφ, hE₁, hE₂]
    simpa [t, mapInjectiveResolution] using congr_app h (I.cocomplex.X i)
  -- The composite functor `P₂.mapHomologicalComplex _ ⋙ homologyFunctor` is applied to `φ`.
  have hJ : ((H₁.mapInjectiveResolution I).isoRightDerivedObj P₂ n).inv ≫
      (P₂.rightDerived n).map (η.app X) =
        HomologicalComplex.homologyMap ((P₂.mapHomologicalComplex _).map φ) n ≫
          ((H₂.mapInjectiveResolution I).isoRightDerivedObj P₂ n).inv :=
    InjectiveResolution.isoRightDerivedObj_inv_naturality (η.app X) _ _ φ (by
      rw [mapInjectiveResolution_ι_f_zero, mapInjectiveResolution_ι_f_zero, hφ]
      -- The augmentation `I.ι.f 0` starts at `X` and ends at `I.cocomplex.X 0`.
      exact η.naturality (I.ι.f 0)) P₂ n
  have ht := (G₁.mapHomologicalComplexCompHomologyFunctorIso (.up ℕ) n).inv.naturality t
  dsimp only [comp_map, HomologicalComplex.homologyFunctor_map] at ht
  simp only [NatTrans.comp_app, NatTrans.hcomp_app]
  rw [h₁, h₂]
  simp only [Category.assoc, ← α.naturality_assoc, ← G₁.map_comp_assoc, I.rightDerived_app_eq,
    Iso.inv_hom_id, Category.comp_id, HomologicalComplex.homologyFunctor_map,
    InjectiveResolution.isoRightDerivedObj_inv_comp_rightDerived_app_assoc, hJ,
    HomologicalComplex.homologyFunctor_obj]
  rw [NatTrans.app_homology_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc
    _ n α, G₁.map_comp, Category.assoc, reassoc_of% ht]
  simp only [← HomologicalComplex.homologyMap_comp_assoc, comm]

/-- The comparison `Rⁿ F ⋙ G ≅ H ⋙ Rⁿ F'` of `Functor.rightDerivedCompIso` is natural in the exact
functors `G` and `H` when the latter preserve injectives. Natural transformations `G₁ ⟶ G₂` and
`H₁ ⟶ H₂` that are compatible with the isomorphisms
`F ⋙ Gᵢ ≅ Hᵢ ⋙ F'` are compatible with the comparisons of the derived functors.

For the left-derived analogue with projective resolutions and isomorphisms
`F ⋙ Uᵢ ≅ Gᵢ` for homology-preserving additive functors `Uᵢ`, see
`Functor.leftDerivedCompIso_naturality_right`.

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians. -/
@[reassoc]
theorem app_rightDerived_obj_comp_rightDerivedCompIso_hom_app (e₁ : F ⋙ G₁ ≅ H₁ ⋙ F')
    (e₂ : F ⋙ G₂ ≅ H₂ ⋙ F') (α : G₁ ⟶ G₂) (β : H₁ ⟶ H₂)
    (h : ∀ X, α.app (F.obj X) ≫ e₂.hom.app X = e₁.hom.app X ≫ F'.map (β.app X)) (n : ℕ) (X : C) :
    α.app ((F.rightDerived n).obj X) ≫ (F.rightDerivedCompIso G₂ H₂ F' e₂ n).hom.app X =
      (F.rightDerivedCompIso G₁ H₁ F' e₁ n).hom.app X ≫ (F'.rightDerived n).map (β.app X) := by
  simpa using congr_app (hcomp_comp_rightDerivedCompIso_hom e₁ e₂ (𝟙 F) α β (𝟙 F') (by
    ext X
    simpa using h X) n) X

/-- The derived composition comparison on the class of a cocycle. Let `e : F ⋙ G ≅ H' ⋙ F'`, where
`G` preserves homology and `H'` preserves homology and injective objects. A cocycle `x : P ⟶ Iⁿ` in
an injective resolution `I` of `X` gives a map `F(P) ⟶ RⁿF(X)`, the class of `F(x)`. The comparison
identifies `G` of this map with `e` at `P` followed by the class of `F'(H'(x))` in the resolution
`H'(I)` of `H'(X)`. -/
@[reassoc]
theorem map_liftCycles_comp_rightDerivedCompIso_hom_app {X P : C} (I : InjectiveResolution X)
    {n : ℕ} (x : P ⟶ I.cocomplex.X n) (m : ℕ) (hm : n + 1 = m) (hx : x ≫ I.cocomplex.d n m = 0) :
    G.map (((F.mapHomologicalComplex _).obj I.cocomplex).liftCycles (F.map x) m (by simp [hm])
        (F.map_comp_mapHomologicalComplex_d hx) ≫
      ((F.mapHomologicalComplex _).obj I.cocomplex).homologyπ n ≫
        (I.isoRightDerivedObj F n).inv) ≫ (F.rightDerivedCompIso G H' F' e n).hom.app X =
      e.hom.app P ≫ ((F'.mapHomologicalComplex _).obj
        (H'.mapInjectiveResolution I).cocomplex).liftCycles (F'.map (H'.map x)) m (by simp [hm])
          -- This cocomplex is `(H'.mapHomologicalComplex _).obj I.cocomplex` by definition.
          (F'.map_comp_mapHomologicalComplex_d (K := (H'.mapInjectiveResolution I).cocomplex)
            (H'.map_comp_mapHomologicalComplex_d hx)) ≫
        ((F'.mapHomologicalComplex _).obj (H'.mapInjectiveResolution I).cocomplex).homologyπ n ≫
          ((H'.mapInjectiveResolution I).isoRightDerivedObj F' n).inv := by
  subst m
  obtain ⟨E, hE, hcomp⟩ := F.exists_rightDerivedCompIso_hom_app_eq G H' F' e I n
  have hx' := F.map_comp_mapHomologicalComplex_d hx
  -- This cocomplex is `(H'.mapHomologicalComplex _).obj I.cocomplex` by definition.
  have hy := F'.map_comp_mapHomologicalComplex_d (K := (H'.mapInjectiveResolution I).cocomplex)
    (H'.map_comp_mapHomologicalComplex_d hx)
  have hcycles : G.map (HomologicalComplex.liftCycles _ _ _ (CochainComplex.next ℕ n) hx') ≫
      ((((F.mapHomologicalComplex _).obj I.cocomplex).sc n).mapCyclesIso G).inv ≫
        HomologicalComplex.cyclesMap E.hom n =
      e.hom.app P ≫ ((F'.mapHomologicalComplex _).obj
        (H'.mapInjectiveResolution I).cocomplex).liftCycles _ _ (CochainComplex.next ℕ n) hy := by
    simp only [← cancel_mono (HomologicalComplex.iCycles _ n), Category.assoc,
      HomologicalComplex.cyclesMap_i, G.mapCyclesIso_inv_comp_iCycles_assoc,
      ← G.map_comp_assoc (HomologicalComplex.liftCycles _ _ _ _ _), HomologicalComplex.liftCycles_i]
    rw [hE]
    -- The terms in degree `n` are `F (Iⁿ)` and `F' (H' (Iⁿ))`.
    exact e.hom.naturality x
  rw [hcomp, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc, ← G.map_comp_assoc (I.isoRightDerivedObj F n).inv
    (I.isoRightDerivedObj F n).hom, Iso.inv_hom_id, G.map_id, Category.id_comp,
    G.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc]
  rw [HomologicalComplex.homologyπ_naturality_assoc]
  exact (reassoc_of% hcycles) _

/-- The derived composition comparison in degree zero commutes with the augmentation
maps from the underived functors. -/
@[reassoc]
theorem map_toRightDerivedZero_app_comp_rightDerivedCompIso_hom_app (X : C) :
    G.map (F.toRightDerivedZero.app X) ≫ (F.rightDerivedCompIso G H' F' e 0).hom.app X =
      e.hom.app X ≫ F'.toRightDerivedZero.app (H'.obj X) := by
  let I := injectiveResolution X
  rw [I.toRightDerivedZero_eq F, (H'.mapInjectiveResolution I).toRightDerivedZero_eq F']
  simp only [HomologicalComplex.isoHomologyπ_hom, InjectiveResolution.toRightDerivedZero',
    H'.mapInjectiveResolution_ι_f_zero]
  -- The source of `I.ι.f 0` is `X`, the term in degree zero of the single complex.
  exact F.map_liftCycles_comp_rightDerivedCompIso_hom_app G H' F' e I (I.ι.f 0) 1 rfl
    I.ι_f_zero_comp_complex_d

/-- If `F ≅ H' ⋙ F''` where `H'` preserves homology and injective objects, then
`RⁿF ≅ H' ⋙ RⁿF''`. This is `rightDerivedCompIso` with the identity functor as `G`. -/
noncomputable def rightDerivedPrecompIso (F'' : C' ⥤ D) [F''.Additive] (e' : F ≅ H' ⋙ F'')
    (n : ℕ) : F.rightDerived n ≅ H' ⋙ F''.rightDerived n :=
  (Functor.rightUnitor (F.rightDerived n)).symm ≪≫
    Functor.rightDerivedCompIso F (𝟭 D) H' F'' (Functor.rightUnitor F ≪≫ e') n

/-- The component of the precomposition comparison is the comparison with the identity
postcomposition functor. -/
theorem rightDerivedPrecompIso_hom_app (F'' : C' ⥤ D) [F''.Additive]
    (e' : F ≅ H' ⋙ F'') (n : ℕ) (X : C) :
    (rightDerivedPrecompIso F H' F'' e' n).hom.app X =
      (F.rightDerivedCompIso (𝟭 D) H' F'' (Functor.rightUnitor F ≪≫ e') n).hom.app X := by
  simp only [rightDerivedPrecompIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Functor.rightUnitor_inv_app, Category.id_comp]

/-- `rightDerivedPrecompIso` acts by the comparison cochain map on any chosen resolution. -/
theorem rightDerivedPrecompIso_app_hom (F'' : C' ⥤ D) [F''.Additive]
    (e' : F ≅ H' ⋙ F'') {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (rightDerivedPrecompIso F H' F'' e' n).hom.app X ≫
      ((H'.mapInjectiveResolution I).isoRightDerivedObj F'' n).hom =
    (I.isoRightDerivedObj F n).hom ≫ HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex e'.hom _).app I.cocomplex ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (H' ⋙ F'')) _).inv.app I.cocomplex) n := by
  rw [rightDerivedPrecompIso_hom_app]
  simp_rw [← Iso.app_hom]
  rw [Functor.rightDerivedCompIso_app_injectiveResolution F (𝟭 D) H' F''
    (Functor.rightUnitor F ≪≫ e') I n]
  dsimp only [CategoryTheory.Functor.mapInjectiveResolution, Iso.app_hom,
    Functor.rightUnitor]
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.id_map, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  dsimp only [Iso.app_inv]
  rw [CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_id_inv_app,
    HomologicalComplex.homologyFunctor_map, ← HomologicalComplex.homologyMap_comp]
  congr 2
  ext j
  simp

/-- In degree zero `rightDerivedPrecompIso` is compatible with the canonical maps to the zeroth
right derived functors: `F(X) ⟶ R⁰F(X) ≅ R⁰F''(H'(X))` is `F(X) ≅ F''(H'(X)) ⟶ R⁰F''(H'(X))`. -/
@[reassoc]
theorem toRightDerivedZero_app_comp_rightDerivedPrecompIso_hom_app (F'' : C' ⥤ D)
    [F''.Additive] (e' : F ≅ H' ⋙ F'') (X : C) :
    F.toRightDerivedZero.app X ≫ (rightDerivedPrecompIso F H' F'' e' 0).hom.app X =
      e'.hom.app X ≫ F''.toRightDerivedZero.app (H'.obj X) := by
  rw [rightDerivedPrecompIso_hom_app]
  have hunitor : (Functor.rightUnitor F ≪≫ e').hom.app X = e'.hom.app X := by
    rw [Iso.trans_hom, NatTrans.comp_app, Functor.rightUnitor_hom_app]
    exact Category.id_comp _
  simpa only [Functor.id_map, hunitor]
    using map_toRightDerivedZero_app_comp_rightDerivedCompIso_hom_app F (𝟭 D) H' F''
      (Functor.rightUnitor F ≪≫ e') X

end Component
end CategoryTheory.Functor
