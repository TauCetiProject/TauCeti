/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Retract
import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Basic
public import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Basic

/-!
# Restriction of additive functors

Precomposition with an additive functor induces a functor on additive functor categories.
When the precomposing functor is full and every target object is a retract of an image object,
restriction reflects additivity. This lets an equivalence on ordinary functor categories
restrict to the additive functors. Restriction along a functor `J` is an equivalence as soon as
`G ⋙ K ≅ J ⋙ L` with restriction along `G`, `K` and `L` equivalences
(`CategoryTheory.Functor.isEquivalence_additiveWhiskeringLeft_of_iso`).

Restriction along an `R`-linear functor `J` preserves the scalar identities `r • 𝟙 X`
(`CategoryTheory.AdditiveFunctor.additiveWhiskeringLeft_obj_map_smul_id`). Hence it is itself
`R`-linear for the actions of `R` through the sources, `CategoryTheory.AdditiveFunctor.sourceLinear`
(`CategoryTheory.AdditiveFunctor.additiveWhiskeringLeft_linear`).
-/

public section

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D] [Preadditive D]
  {E : Type*} [Category* E] [Preadditive E]

/-- Precomposition with an additive functor on the categories of additive functors. -/
-- The source and target in `additiveWhiskeringLeft_map_hom` use the object formula by reduction.
@[expose]
def additiveWhiskeringLeft (J : C ⥤ D) [J.Additive] (E : Type*) [Category* E] [Preadditive E] :
    (D ⥤+ E) ⥤ (C ⥤+ E) :=
  ObjectProperty.lift _ ((additiveFunctor D E).ι ⋙ (whiskeringLeft C D E).obj J)
    (fun F ↦ (additiveFunctor_iff (J ⋙ F.obj)).2 inferInstance)

@[simp]
theorem additiveWhiskeringLeft_obj_obj (J : C ⥤ D) [J.Additive] (F : D ⥤+ E) :
    ((J.additiveWhiskeringLeft E).obj F).obj = J ⋙ F.obj :=
  (rfl)

@[simp]
theorem additiveWhiskeringLeft_map_hom (J : C ⥤ D) [J.Additive] {F G : D ⥤+ E} (φ : F ⟶ G) :
    ((J.additiveWhiskeringLeft E).map φ).hom = whiskerLeft J φ.hom :=
  (rfl)

/-- Precomposition with an additive functor is additive on the additive functor categories. -/
instance (J : C ⥤ D) [J.Additive] : (J.additiveWhiskeringLeft E).Additive :=
  inferInstanceAs (ObjectProperty.lift _ (_ ⋙ (whiskeringLeft C D E).obj J) _).Additive

/-- Restriction along a composite of additive functors is successive restriction. -/
theorem additiveWhiskeringLeft_comp {B : Type*} [Category* B] [Preadditive B]
    (J : C ⥤ D) (K : D ⥤ B) [J.Additive] [K.Additive] :
    (J ⋙ K).additiveWhiskeringLeft E =
      K.additiveWhiskeringLeft E ⋙ J.additiveWhiskeringLeft E :=
  (rfl)

/-- Isomorphic additive functors induce naturally isomorphic restriction functors. -/
def _root_.CategoryTheory.NatIso.additiveWhiskeringLeft
    {J K : C ⥤ D} [J.Additive] [K.Additive] (e : J ≅ K) :
    J.additiveWhiskeringLeft E ≅ K.additiveWhiskeringLeft E :=
  NatIso.ofComponents
    (fun F ↦ (additiveFunctor C E).isoMk (isoWhiskerRight e F.obj))
    (fun f ↦ by
      ext X
      exact (f.hom.naturality (e.hom.app X)).symm)

/-- The forward component of the restriction isomorphism is whiskering on the right. -/
@[simp]
theorem _root_.CategoryTheory.NatIso.additiveWhiskeringLeft_hom_app_hom
    {J K : C ⥤ D} [J.Additive] [K.Additive] (e : J ≅ K) (F : D ⥤+ E) :
    ((NatIso.additiveWhiskeringLeft (E := E) e).hom.app F).hom = whiskerRight e.hom F.obj :=
  (rfl)

/-- The inverse component of the restriction isomorphism is whiskering on the right. -/
@[simp]
theorem _root_.CategoryTheory.NatIso.additiveWhiskeringLeft_inv_app_hom
    {J K : C ⥤ D} [J.Additive] [K.Additive] (e : J ≅ K) (F : D ⥤+ E) :
    ((NatIso.additiveWhiskeringLeft (E := E) e).inv.app F).hom = whiskerRight e.inv F.obj :=
  (rfl)

variable (E) in
/-- Restriction along `J` is an equivalence when `G ⋙ K ≅ J ⋙ L` and restriction along `G`, `K`
and `L` are equivalences. -/
theorem isEquivalence_additiveWhiskeringLeft_of_iso {C' : Type*} [Category* C'] [Preadditive C']
    {B : Type*} [Category* B] [Preadditive B] {J : C ⥤ D} {G : C ⥤ C'} {K : C' ⥤ B} {L : D ⥤ B}
    [J.Additive] [G.Additive] [K.Additive] [L.Additive] (e : G ⋙ K ≅ J ⋙ L)
    [(G.additiveWhiskeringLeft E).IsEquivalence] [(K.additiveWhiskeringLeft E).IsEquivalence]
    [(L.additiveWhiskeringLeft E).IsEquivalence] : (J.additiveWhiskeringLeft E).IsEquivalence := by
  have h₁ : ((G ⋙ K).additiveWhiskeringLeft E).IsEquivalence := by
    rw [additiveWhiskeringLeft_comp]
    infer_instance
  have h₂ := (isEquivalence_iff_of_iso (NatIso.additiveWhiskeringLeft (E := E) e)).1 h₁
  rw [additiveWhiskeringLeft_comp] at h₂
  exact isEquivalence_of_comp_left (L.additiveWhiskeringLeft E) _

/-- Fully faithful precomposition remains fully faithful on additive functors. -/
def fullyFaithfulAdditiveWhiskeringLeft (J : C ⥤ D) [J.Additive]
    (h : ((whiskeringLeft C D E).obj J).FullyFaithful) :
    (J.additiveWhiskeringLeft E).FullyFaithful :=
  FullyFaithful.ofCompFaithful (G := (additiveFunctor C E).ι)
    (((additiveFunctor D E).fullyFaithfulι.comp h).ofIso
      ((additiveFunctor C E).liftCompιIso _ _).symm)

/-- Precomposition preserves epimorphisms when the target has pushouts.
The restricted component at `X` is the original component at `J.obj X`. -/
instance (J : C ⥤ D) [J.Additive] [Limits.HasPushouts E] :
    (J.additiveWhiskeringLeft E).PreservesEpimorphisms where
  preserves p _ := by
    have hp : Epi p.hom := (additiveFunctor D E).ι.map_epi p
    apply (additiveFunctor C E).ι.epi_of_epi_map
    rw [ObjectProperty.ι_map, additiveWhiskeringLeft_map_hom]
    exact (NatTrans.epi_iff_epi_app _).2 fun X ↦ (NatTrans.epi_iff_epi_app _).1 hp (J.obj X)

/-- If every object of the target of a full additive functor `J` is a retract of some `J.obj X`,
then additivity of a functor out of the target can be tested by precomposing with `J`. -/
theorem additive_of_full_comp_of_retract (J : C ⥤ D) [J.Full] [J.Additive]
    (hJ : ∀ X, ∃ Y, Nonempty (Retract X (J.obj Y))) (G : D ⥤ E)
    [(J ⋙ G).Additive] : G.Additive where
  map_add {X Y f g} := by
    obtain ⟨X', ⟨rX⟩⟩ := hJ X
    obtain ⟨Y', ⟨rY⟩⟩ := hJ Y
    obtain ⟨f', hf⟩ := J.map_surjective (rX.r ≫ f ≫ rY.i)
    obtain ⟨g', hg⟩ := J.map_surjective (rX.r ≫ g ≫ rY.i)
    have h : G.map (rX.r ≫ (f + g) ≫ rY.i) =
        G.map (rX.r ≫ f ≫ rY.i) + G.map (rX.r ≫ g ≫ rY.i) := by
      rw [Preadditive.add_comp, Preadditive.comp_add, ← hf, ← hg, ← J.map_add]
      exact (J ⋙ G).map_add
    rw [← cancel_epi (rX.map G).r, ← cancel_mono (rY.map G).i]
    simp only [Retract.map_r, Retract.map_i, Category.assoc, Preadditive.add_comp,
      Preadditive.comp_add]
    simpa only [Functor.map_comp] using h

/-- An equivalence given by precomposition with a full additive functor restricts to the additive
functor categories if every object of its target category is a retract of an image object. -/
theorem isEquivalence_additiveWhiskeringLeft_of_retract (J : C ⥤ D) [J.Full] [J.Additive]
    (hJ : ∀ X, ∃ Y, Nonempty (Retract X (J.obj Y)))
    [((whiskeringLeft C D E).obj J).IsEquivalence] :
    (J.additiveWhiskeringLeft E).IsEquivalence := by
  let : (additiveFunctor C E).IsClosedUnderIsomorphisms :=
    ⟨fun i h ↦ by
      have := (additiveFunctor_iff _).1 h
      exact Functor.additive_of_iso i⟩
  let e := ((whiskeringLeft C D E).obj J).asEquivalence
  have h : (additiveFunctor C E).inverseImage e.functor = additiveFunctor D E := by
    ext G
    exact ⟨fun (_ : (J ⋙ G).Additive) ↦ J.additive_of_full_comp_of_retract hJ G,
      fun (_ : G.Additive) ↦ (inferInstance : (J ⋙ G).Additive)⟩
  exact (e.congrFullSubcategory h).isEquivalence_functor

/-- Restriction along an additive equivalence is an equivalence of additive functor categories. -/
instance (J : C ⥤ D) [J.Additive] [J.IsEquivalence] :
    (J.additiveWhiskeringLeft E).IsEquivalence := by
  let : J.asEquivalence.functor.Additive := by
    rw [Functor.asEquivalence_functor]
    infer_instance
  exact (J.asEquivalence.additiveCongrLeft (E := E)).isEquivalence_inverse

end CategoryTheory.Functor

namespace CategoryTheory.AdditiveFunctor

variable {D' : Type*} [Category* D'] [Preadditive D'] {D : Type*} [Category* D] [Preadditive D]
  {E : Type*} [Category* E] [Preadditive E]

/-- Restricting an additive functor along an `R`-linear functor `J` preserves the scalar
identities: `r • 𝟙 X` acts on the restriction as `r • 𝟙 (J.obj X)` acts on the original functor. -/
theorem additiveWhiskeringLeft_obj_map_smul_id (R : Type*) [Semiring R] [Linear R D']
    [Linear R D] (F : D ⥤+ E) (J : D' ⥤ D) [J.Additive] [J.Linear R] (X : D') (r : R) :
    ((J.additiveWhiskeringLeft E).obj F).obj.map (r • 𝟙 X) = F.obj.map (r • 𝟙 (J.obj X)) :=
  -- The restriction acts on morphisms through `J.map` (`Functor.additiveWhiskeringLeft_obj_obj`).
  congrArg F.obj.map (by rw [Functor.map_smul, Functor.map_id])

section SourceLinear

attribute [local instance] sourceLinear

/-- Restriction of additive functors along an `R`-linear functor `J` is `R`-linear for the linear
structures `sourceLinear R` induced by the sources. -/
instance additiveWhiskeringLeft_linear (R : Type*) [Ring R] [Linear R D'] [Linear R D]
    (J : D' ⥤ D) [J.Additive] [J.Linear R] : (J.additiveWhiskeringLeft E).Linear R where
  map_smul {F G} φ r := by
    ext X : 3
    simp only [Functor.additiveWhiskeringLeft_map_hom, sourceLinear_smul_hom_app,
      Functor.whiskerLeft_app]
    exact congrArg (φ.hom.app (J.obj X) ≫ ·)
      (additiveWhiskeringLeft_obj_map_smul_id R G J X r).symm

end SourceLinear

end CategoryTheory.AdditiveFunctor
