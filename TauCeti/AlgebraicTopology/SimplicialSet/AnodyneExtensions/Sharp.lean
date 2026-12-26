/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import TauCeti.AlgebraicTopology.Quasicategory.Core
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Extending families of diagrams along an anodyne extension

A map `X ⊗ Y ⟶ Q` is sharp in the parameter `X` if the corresponding family
of `Y`-diagrams in `Q` takes values in the core. For a quasicategory `Q`,
equivalences are detected pointwise, so this is the condition that each
edge in the first factor at a fixed vertex of the second goes to an equivalence.

Restriction along a monomorphism `V ⟶ Y` is a Kan fibration on cores. Hence
sharp families extend along an anodyne extension `U ⟶ X` relative to a given
sharp family on `X ⊗ V`. This is the lifting problem for the individual cells
in the proof of Liu–Zheng, Lemma 5.35.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.35.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial HomotopicalAlgebra

namespace SSet

variable {X Y U V Q : SSet.{u}}

/-- The family of `Y`-diagrams classified by `f` factors through the core. -/
@[expose]
def IsSharp (f : X ⊗ Y ⟶ Q) : Prop :=
  Subcomplex.range (curry ((β_ Y X).hom ≫ f)) ≤ ((ihom Y).obj Q).core

/-- Sharpness in the parameter of a family of diagrams is detected at vertices. -/
lemma isSharp_iff [Q.Quasicategory] (f : X ⊗ Y ⟶ Q) :
    IsSharp f ↔ ∀ (e : X _⦋1⦌) (y : Y _⦋0⦌),
      (Edge.mk' (f.app _ (e, Y.σ 0 y))).IsEquivalence := by
  rw [IsSharp, range_le_core_iff]
  refine forall_congr' fun e ↦ ?_
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  refine forall_congr' fun y ↦ Edge.isEquivalence_iff_of_edge_eq ?_
  rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, evalAt_app_curry_app,
    const_app_one, Edge.id_edge]
  rfl

namespace IsSharp

variable {f : X ⊗ Y ⟶ Q}

/-- A change of parameter preserves sharpness. -/
lemma whiskerRight (hf : IsSharp f) (a : U ⟶ X) : IsSharp (a ▷ Y ≫ f) := by
  rw [IsSharp, ← BraidedCategory.braiding_naturality_right_assoc, curry_natural_left]
  exact (Subfunctor.range_comp_le _ _).trans hf

/-- Restricting the diagram shape preserves sharpness. -/
lemma whiskerLeft (hf : IsSharp f) (b : V ⟶ Y) : IsSharp (X ◁ b ≫ f) := by
  rw [IsSharp, ← BraidedCategory.braiding_naturality_left_assoc, ← curry_pre_app,
    Subcomplex.range_comp]
  exact (Subcomplex.image_monotone _ hf).trans (image_core_le _)

/-- Sharpness is preserved under simultaneous precomposition in both factors. -/
lemma comp (hf : IsSharp f) (a : U ⟶ X) (b : V ⟶ Y) : IsSharp ((a ⊗ₘ b) ≫ f) := by
  rw [tensorHom_def_assoc]
  exact (hf.whiskerLeft b).whiskerRight a

/-- Postcomposing a sharp family preserves sharpness. -/
lemma postcomp {R : SSet.{u}} (hf : IsSharp f) (g : Q ⟶ R) : IsSharp (f ≫ g) := by
  rw [IsSharp, ← Category.assoc, curry_natural_right, Subcomplex.range_comp]
  exact (Subcomplex.image_monotone _ hf).trans (image_core_le _)

end IsSharp

/-- To glue sharp families, it suffices to check sharpness after restriction along
a collection of maps whose images cover the vertices of the diagram shape. -/
lemma isSharp_iff_of_vertex_cover [Q.Quasicategory] {ι : Type*} {Z : ι → SSet.{u}}
    (b : ∀ i, Z i ⟶ Y) (hb : ∀ y : Y _⦋0⦌, ∃ i, ∃ z : Z i _⦋0⦌, (b i).app _ z = y)
    (f : X ⊗ Y ⟶ Q) : IsSharp f ↔ ∀ i, IsSharp (X ◁ b i ≫ f) := by
  refine ⟨fun hf i ↦ hf.whiskerLeft _, fun h ↦ (isSharp_iff f).mpr ?_⟩
  intro e y
  obtain ⟨i, z, rfl⟩ := hb y
  have he := (isSharp_iff _).mp (h i) e z
  change (Edge.mk' (f.app _ (e, (b i).app _ ((Z i).σ 0 z)))).IsEquivalence at he
  rwa [SSet.σ_naturality_apply] at he

/-- Sharp families are maps to the core of the functor simplicial set. -/
noncomputable def sharpEquiv (X Y Q : SSet.{u}) :
    {f : X ⊗ Y ⟶ Q // IsSharp f} ≃ (X ⟶ ((ihom Y).obj Q).core) :=
  let e : (X ⊗ Y ⟶ Q) ≃ (X ⟶ (ihom Y).obj Q) :=
    (β_ Y X).symm.homFromEquiv.trans ((ihom.adjunction Y).homEquiv X Q)
  (e.subtypeEquiv fun _ ↦ Iff.rfl).trans (Subfunctor.homEquiv X _).symm

lemma sharpEquiv_symm_apply_coe (g : X ⟶ ((ihom Y).obj Q).core) :
    ((sharpEquiv X Y Q).symm g).val = (β_ Y X).inv ≫ uncurry (g ≫ ((ihom Y).obj Q).core.ι) :=
  congrArg (fun h ↦ (β_ Y X).inv ≫ uncurry h) (Subfunctor.homEquiv_apply_coe g)

@[reassoc (attr := simp)]
lemma sharpEquiv_ι (f : {f : X ⊗ Y ⟶ Q // IsSharp f}) :
    sharpEquiv X Y Q f ≫ ((ihom Y).obj Q).core.ι = curry ((β_ Y X).hom ≫ f.val) := by
  apply uncurry_injective
  rw [uncurry_curry, ← cancel_epi (β_ Y X).inv, ← sharpEquiv_symm_apply_coe,
    Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]

variable {f : X ⊗ Y ⟶ Q}

/-- The classification of sharp families is natural in the parameter. -/
lemma sharpEquiv_whiskerRight (hf : IsSharp f) (a : U ⟶ X) :
    sharpEquiv U Y Q ⟨_, hf.whiskerRight a⟩ = a ≫ sharpEquiv X Y Q ⟨_, hf⟩ := by
  rw [← cancel_mono ((ihom Y).obj Q).core.ι, sharpEquiv_ι, Category.assoc, sharpEquiv_ι,
    ← BraidedCategory.braiding_naturality_right_assoc, curry_natural_left]

/-- The classification of sharp families is natural in the diagram shape. -/
lemma sharpEquiv_whiskerLeft (hf : IsSharp f) (b : V ⟶ Y) :
    sharpEquiv X V Q ⟨_, hf.whiskerLeft b⟩ =
      sharpEquiv X Y Q ⟨_, hf⟩ ≫ core.map ((pre b).app Q) := by
  rw [← cancel_mono ((ihom V).obj Q).core.ι, sharpEquiv_ι, Category.assoc,
    core.map_ι, sharpEquiv_ι_assoc, curry_pre_app, BraidedCategory.braiding_naturality_left_assoc]

/-- The classification of sharp families is natural in the target. -/
lemma sharpEquiv_postcomp {R : SSet.{u}} (hf : IsSharp f) (g : Q ⟶ R) :
    sharpEquiv X Y R ⟨_, hf.postcomp g⟩ =
      sharpEquiv X Y Q ⟨_, hf⟩ ≫ core.map ((ihom Y).map g) := by
  rw [← cancel_mono ((ihom Y).obj R).core.ι, sharpEquiv_ι, Category.assoc, core.map_ι,
    sharpEquiv_ι_assoc, ← curry_natural_right, Category.assoc]

open modelCategoryQuillen

/-- Extend a sharp family along an anodyne extension while prescribing the restriction
of the extended family to a subsimplicial set of the diagram shape. -/
theorem exists_isSharp_extension [Q.Quasicategory] (i : U ⟶ X) (hi : anodyneExtensions i)
    (j : V ⟶ Y) [Mono j] (u : U ⊗ Y ⟶ Q) (v : X ⊗ V ⟶ Q)
    (hu : IsSharp u) (hv : IsSharp v) (w : U ◁ j ≫ u = i ▷ V ≫ v) :
    ∃ f : X ⊗ Y ⟶ Q, IsSharp f ∧ i ▷ Y ≫ f = u ∧ X ◁ j ≫ f = v := by
  have sq : CommSq (sharpEquiv U Y Q ⟨u, hu⟩) i (core.map ((pre j).app Q))
      (sharpEquiv X V Q ⟨v, hv⟩) := ⟨by
    rw [← sharpEquiv_whiskerLeft, ← sharpEquiv_whiskerRight]
    exact congrArg _ (Subtype.ext w)⟩
  have := hi _ (mem_fibrations (core.map ((pre j).app Q)))
  obtain ⟨⟨f, hf⟩, h⟩ := (sharpEquiv X Y Q).surjective sq.lift
  refine ⟨f, hf, ?_, ?_⟩
  · have e : sharpEquiv U Y Q ⟨_, hf.whiskerRight i⟩ = sharpEquiv U Y Q ⟨u, hu⟩ := by
      rw [sharpEquiv_whiskerRight hf, h, sq.fac_left]
    exact congrArg Subtype.val ((sharpEquiv U Y Q).injective e)
  · have e : sharpEquiv X V Q ⟨_, hf.whiskerLeft j⟩ = sharpEquiv X V Q ⟨v, hv⟩ := by
      rw [sharpEquiv_whiskerLeft hf, h, sq.fac_right]
    exact congrArg Subtype.val ((sharpEquiv X V Q).injective e)

end SSet
