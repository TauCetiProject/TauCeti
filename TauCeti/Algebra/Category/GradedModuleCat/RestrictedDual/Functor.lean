/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.RestrictedDual.Basic

/-!
# Contravariant functoriality of the restricted graded dual

A degree-preserving morphism pulls back functionals without enlarging their degree
support. This supplies the functor on the opposite category of graded modules.

Adapted from the unpublished `RestrictedDualFunctor.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

open TauCeti TauCeti.GradedModuleCat CategoryTheory
universe u v
variable {k : Type u} {A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
    (e : B →ₐ[k] Aᵐᵒᵖ) (he : ∀ i (b : B), b ∈ ℬ i → (e b).unop ∈ 𝒜 i)
    (hℬ : ⨆ i, ℬ i = ⊤)
    {M N : GradedModuleCat.{v} 𝒜}

namespace TauCeti.GradedModuleCat

/-- Precomposition by a graded map preserves finite degree support. -/
theorem restrictedDual_precomp_mem (g : M ⟶ N) {f : Module.Dual k N}
    (hf : f ∈ restrictedDualCarrier N) :
    (g.hom.restrictScalars k).dualMap f ∈ restrictedDualCarrier M := by
  rw [LinearMap.dualMap_apply']
  obtain ⟨s, hs⟩ := (N.grading.mem_range_coeLinearMap_homPiece_iff k f).mp hf
  exact (M.grading.mem_range_coeLinearMap_homPiece_iff k _).mpr
    ⟨s, fun j x hx hj ↦ hs j _ (map_mem g hx) hj⟩

end TauCeti.GradedModuleCat

namespace AlgHom

private def restrictedDualMapLinear (g : M ⟶ N) :
    restrictedDual e he hℬ N →ₗ[k] restrictedDual e he hℬ M :=
  (restrictedDualRealize e he hℬ M).symm.toLinearMap ∘ₗ
    (g.hom.restrictScalars k).dualMap.restrict (fun _ hf ↦ restrictedDual_precomp_mem g hf) ∘ₗ
      (restrictedDualRealize e he hℬ N).toLinearMap

private theorem restrictedDualEval_mapLinear (g : M ⟶ N) (f : restrictedDual e he hℬ N) :
    restrictedDualEval e he hℬ M (restrictedDualMapLinear e he hℬ g f) =
      (restrictedDualEval e he hℬ N f).comp (g.hom.restrictScalars k) :=
  LinearMap.ext fun m ↦ by simp [restrictedDualMapLinear]

/-- The contravariant map given by precomposition. -/
def restrictedDualMap (g : M ⟶ N) : restrictedDual e he hℬ N ⟶ restrictedDual e he hℬ M :=
  ofHom {
    toAddHom := (restrictedDualMapLinear e he hℬ g).toAddHom
    map_smul' b f := restrictedDual_ext fun m ↦ by simp [restrictedDualEval_mapLinear] }
    (LinearMap.isHomogeneous_def.mpr fun p f hf ↦ by
      rw [mem_restrictedDual_piece_iff, ← InternalGrading.mem_homPiece_iff] at hf
      rw [add_zero, mem_restrictedDual_piece_iff, ← InternalGrading.mem_homPiece_iff]
      simpa only [LinearMap.coe_mk, LinearMap.coe_toAddHom, restrictedDualEval_mapLinear,
        zero_add] using (g.isHomogeneous.restrictScalars k).comp_mem_homPiece hf)

/-- Evaluating the contravariant image precomposes the original functional. -/
@[simp] theorem restrictedDualEval_map (g : M ⟶ N) (f : restrictedDual e he hℬ N) (m : M) :
    restrictedDualEval e he hℬ M ((restrictedDualMap e he hℬ g).hom f) m =
      restrictedDualEval e he hℬ N f (g.hom m) := by
  simp [restrictedDualMap, restrictedDualEval_mapLinear]

/-- Evaluation intertwines graded pullback with the ordinary dual map. -/
theorem restrictedDualEval_map_eq_dualMap (g : M ⟶ N) (f : restrictedDual e he hℬ N) :
    restrictedDualEval e he hℬ M ((restrictedDualMap e he hℬ g).hom f) =
      (g.hom.restrictScalars k).dualMap (restrictedDualEval e he hℬ N f) :=
  LinearMap.ext fun _ ↦ by simp

/-- The restricted-dual functor on the opposite category of graded modules.
The projections reduce in implicit arguments so that the adjunction and Ext formulas match
the corresponding expressions on restricted duals. -/
@[expose, implicit_reducible]
def restrictedDualFunctor : (GradedModuleCat.{v} 𝒜)ᵒᵖ ⥤ GradedModuleCat.{max u v} ℬ where
  obj M := restrictedDual e he hℬ M.unop
  map g := restrictedDualMap e he hℬ g.unop
  map_id M := hom_ext <| LinearMap.ext fun f ↦ restrictedDual_ext fun m ↦ by simp
  map_comp g h := hom_ext <| LinearMap.ext fun f ↦ restrictedDual_ext fun m ↦ by simp

/-- Dualizing an object of the opposite category takes its restricted dual. -/
@[simp] theorem restrictedDualFunctor_obj (X : (GradedModuleCat.{v} 𝒜)ᵒᵖ) :
    (restrictedDualFunctor e he hℬ).obj X = restrictedDual e he hℬ X.unop := (rfl)

/-- Dualizing a morphism pulls back restricted forms along the original map. -/
@[simp] theorem restrictedDualFunctor_map {X Y : (GradedModuleCat.{v} 𝒜)ᵒᵖ} (f : X ⟶ Y) :
    (restrictedDualFunctor e he hℬ).map f = restrictedDualMap e he hℬ f.unop := (rfl)

/-- Dualizing the identity gives the identity. -/
@[simp] theorem restrictedDualMap_id (M : GradedModuleCat.{v} 𝒜) :
    restrictedDualMap e he hℬ (𝟙 M) = 𝟙 (restrictedDual e he hℬ M) :=
  (restrictedDualFunctor e he hℬ).map_id (Opposite.op M)

/-- Dualizing a composite reverses the order of its factors. -/
@[simp] theorem restrictedDualMap_comp {P : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) (g : N ⟶ P) :
    restrictedDualMap e he hℬ (f ≫ g) = restrictedDualMap e he hℬ g ≫ restrictedDualMap e he hℬ f :=
  (restrictedDualFunctor e he hℬ).map_comp g.op f.op

/-- Precomposition distributes over addition of the original morphisms. -/
@[simp] theorem restrictedDualMap_add (f g : M ⟶ N) :
    restrictedDualMap e he hℬ (f + g) = restrictedDualMap e he hℬ f + restrictedDualMap e he hℬ g :=
  hom_ext <| LinearMap.ext fun t ↦ restrictedDual_ext fun x ↦ by simp

/-- The contravariant functor on graded modules is additive. -/
instance restrictedDualFunctor_additive : (restrictedDualFunctor.{u, v} e he hℬ).Additive where
  map_add {_ _} f g := restrictedDualMap_add e he hℬ f.unop g.unop

/-- Dualizing a zero morphism gives a zero morphism. -/
@[simp] theorem restrictedDualMap_zero : restrictedDualMap e he hℬ (0 : M ⟶ N) = 0 :=
  (restrictedDualFunctor e he hℬ).map_zero (Opposite.op N) (Opposite.op M)

end AlgHom
