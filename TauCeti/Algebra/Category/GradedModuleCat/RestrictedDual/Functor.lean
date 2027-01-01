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

namespace TauCeti.GradedModuleCat

open CategoryTheory MulOpposite
universe u v
variable {k : Type u} {A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ]
    (e : B →ₐ[k] Aᵐᵒᵖ) (he : ∀ i (b : B), b ∈ ℬ i → (e b).unop ∈ 𝒜 i)
    {M N : GradedModuleCat.{v} 𝒜}

/-- Precomposition by a graded map preserves finite degree support. -/
theorem restrictedDual_precomp_mem (g : M ⟶ N) {f : Module.Dual k N}
    (hf : f ∈ restrictedDualCarrier N) :
    f.comp (g.hom.restrictScalars k) ∈ restrictedDualCarrier M := by
  obtain ⟨s, hs⟩ := (N.grading.mem_range_coeLinearMap_homPiece_iff k f).mp hf
  exact (M.grading.mem_range_coeLinearMap_homPiece_iff k _).mpr
    ⟨s, fun j x hx hj ↦ hs j _ (map_mem g hx) hj⟩

/-- The contravariant map given by precomposition. -/
def restrictedDualMap (g : M ⟶ N) : restrictedDual e he N ⟶ restrictedDual e he M := by
  let val (f : restrictedDual e he N) := restrictedDualLift e he
    ((restrictedDualEval e he N f).comp (g.hom.restrictScalars k))
    (restrictedDual_precomp_mem g (restrictedDualEval_mem e he N f))
  have hv (f : restrictedDual e he N) (m : M) :
      restrictedDualEval e he M (val f) m = restrictedDualEval e he N f (g.hom m) :=
    LinearMap.congr_fun (restrictedDualEval_lift _ _ _ _) m
  exact ofHom {
    toFun := val
    map_add' f f' := restrictedDualEval_injective e he M (LinearMap.ext fun m => by
      simp [hv, LinearMap.add_apply])
    map_smul' b f := restrictedDualEval_injective e he M (LinearMap.ext fun m => by
      -- Expose the local function in the scalar law of the unbundled map.
      change restrictedDualEval e he M (val (b • f)) m = restrictedDualEval e he M (b • val f) m
      rw [hv, restrictedDualEval_smul, restrictedDualEval_smul, hv, g.hom.map_smul]) }
    (by
      apply LinearMap.isHomogeneous_def.mpr
      intro p f hf
      rw [add_zero]
      apply (mem_restrictedDual_piece_iff e he M p _).2
      intro j m hm hj
      exact (hv f m).trans ((mem_restrictedDual_piece_iff e he N p f).1 hf j _ (map_mem g hm) hj))

/-- Evaluating the contravariant image precomposes the original functional. -/
@[simp] theorem restrictedDualEval_map (g : M ⟶ N) (f : restrictedDual e he N) (m : M) :
    restrictedDualEval e he M ((restrictedDualMap e he g).hom f) m =
      restrictedDualEval e he N f (g.hom m) := by
  unfold restrictedDualMap
  rw [hom_ofHom]
  apply LinearMap.congr_fun (restrictedDualEval_lift _ _ _ _) m

/-- The restricted-dual functor on the opposite category of graded modules.
The adjunction uses the object and map projections definitionally to type its hom equivalence. -/
@[expose] def restrictedDualFunctor : (GradedModuleCat.{v} 𝒜)ᵒᵖ ⥤ GradedModuleCat.{max u v} ℬ where
  obj M := restrictedDual e he M.unop
  map g := restrictedDualMap e he g.unop
  map_id M := hom_ext (LinearMap.ext fun f =>
    restrictedDualEval_injective e he _ (LinearMap.ext fun m => by simp))
  map_comp g h := hom_ext (LinearMap.ext fun f =>
    restrictedDualEval_injective e he _ (LinearMap.ext fun m => by simp))

/-- Dualizing an object of the opposite category takes its restricted dual. -/
@[simp] theorem restrictedDualFunctor_obj (X : (GradedModuleCat.{v} 𝒜)ᵒᵖ) :
    (restrictedDualFunctor e he).obj X = restrictedDual e he X.unop := (rfl)

/-- Dualizing a morphism pulls back restricted forms along the original map. -/
@[simp] theorem restrictedDualFunctor_map {X Y : (GradedModuleCat.{v} 𝒜)ᵒᵖ} (f : X ⟶ Y) :
    (restrictedDualFunctor e he).map f = restrictedDualMap e he f.unop := (rfl)

/-- Precomposition distributes over addition of the original morphisms. -/
@[simp] theorem restrictedDualMap_add (f g : M ⟶ N) :
    restrictedDualMap e he (f + g) = restrictedDualMap e he f + restrictedDualMap e he g := by
  apply hom_ext
  apply LinearMap.ext
  intro t
  apply restrictedDualEval_injective e he M
  apply LinearMap.ext
  intro x
  rw [hom_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
  calc
    _ = restrictedDualEval e he N t ((f + g).hom x) := restrictedDualEval_map e he _ _ _
    _ = restrictedDualEval e he N t (f.hom x) + restrictedDualEval e he N t (g.hom x) := by
      rw [hom_add, LinearMap.add_apply, map_add]
    _ = _ := congrArg₂ (· + ·) (restrictedDualEval_map e he f t x).symm
      (restrictedDualEval_map e he g t x).symm

/-- The contravariant functor on graded modules is additive. -/
instance restrictedDualFunctor_additive : (restrictedDualFunctor.{u, v} e he).Additive where
  map_add {_ _} f g := restrictedDualMap_add e he f.unop g.unop

end TauCeti.GradedModuleCat
