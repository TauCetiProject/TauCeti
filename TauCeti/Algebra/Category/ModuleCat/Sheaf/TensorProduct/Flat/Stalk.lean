/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.CategoryTheory
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Germ
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Skyscraper
import TauCeti.CategoryTheory.Abelian.Exact

/-!
# Flatness of sheaves of modules on stalks

Let `R` be a sheaf of commutative rings on a topological space `X`. A sheaf of `R`-modules `F` is
flat, that is, tensoring with `F` is exact, if and only if every stalk `F_x` is a flat `R_x`-module.

That the stalks of a flat sheaf of modules are flat is seen by tensoring with skyscraper sheaves:
the stalk at `x` of `x_* T ⊗ F` is `T ⊗ F_x` for every `R_x`-module `T`. Conversely, exactness is
tested on stalks, and stalks commute with tensor products.

## Main declarations

* `SheafOfModules.flat_stalkFunctor_obj`: the stalks of a flat sheaf of modules are flat.
* `SheafOfModules.preservesFiniteLimits_tensorLeft_iff_forall_flat_stalkFunctor_obj`: a sheaf of
  modules is flat exactly when all its stalks are.

## References

* [Stacks Project, Lemma 17.17.2](https://stacks.math.columbia.edu/tag/05NE)
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace
open TauCeti TauCeti.SheafOfModules

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (x : X)

/-- The stalks of a flat sheaf of modules are flat. -/
instance flat_stalkFunctor_obj (F : SheafOfModules.{u} (ringCatSheaf R))
    [PreservesFiniteLimits (tensorLeft F)] :
    Module.Flat (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)
      ((stalkFunctor R x).obj F) := by
  refine Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr fun T T' _ _ _ _ f hf ↦ ?_
  let g := skyscraperHomEquiv x T' (skyscraper R x T)
    (f ∘ₗ (skyscraperStalkEquiv R x T).toLinearMap)
  have : Mono g := mono_skyscraperHomEquiv_comp_skyscraperStalkEquiv x hf
  have : Mono (g ▷ F) := by
    have := Functor.PreservesMonomorphisms.of_iso (BraidedCategory.tensorLeftIsoTensorRight F)
    exact inferInstanceAs (Mono ((tensorRight F).map g))
  have h := (mono_iff_forall_injective_stalkMapCommRing _).mp this x
  -- `f ⊗ F_x` is the stalk map of `x_* f ▷ F`
  have hfg : (f.rTensor ((stalkFunctor R x).obj F)) =
      (tensorSkyscraperStalkEquiv x T' F).toLinearMap ∘ₗ
        PresheafOfModules.stalkMapCommRing (S := R.obj) x (g ▷ F).val ∘ₗ
          (tensorSkyscraperStalkEquiv x T F).symm.toLinearMap :=
    TensorProduct.ext' fun t m ↦ ((LinearEquiv.eq_symm_apply _).mp
      (stalkMapCommRing_whiskerRight_tensorSkyscraperStalkEquiv_symm_tmul x F f t m)).symm
  rw [hfg]
  exact (tensorSkyscraperStalkEquiv x T' F).injective.comp
    (h.comp (tensorSkyscraperStalkEquiv x T F).symm.injective)

variable {R} in
/-- **Flatness is a condition on stalks.** Tensoring with a sheaf of modules `F` is exact if and
only if the stalk `F_x` is a flat `R_x`-module for every point `x`. -/
theorem preservesFiniteLimits_tensorLeft_iff_forall_flat_stalkFunctor_obj
    (F : SheafOfModules.{u} (ringCatSheaf R)) :
    PreservesFiniteLimits (tensorLeft F) ↔
      ∀ x, Module.Flat (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)
        ((stalkFunctor R x).obj F) := by
  simp only [Module.Flat.iff_preservesFiniteLimits_tensorLeft]
  refine ⟨fun _ x ↦ inferInstance, fun h ↦ ?_⟩
  -- `F ⊗ -` is right exact, so it is enough that it preserves monomorphisms, which is tested on
  -- stalks, where `F ⊗ -` becomes `F_x ⊗ -`
  have : (tensorLeft F).PreservesMonomorphisms := ⟨fun g _ ↦ by
    refine (mono_iff_forall_injective_stalkMapCommRing _).mpr fun x ↦ ?_
    have := Functor.PreservesMonomorphisms.of_iso
      (Functor.Monoidal.commTensorLeft (stalkFunctor R x) F)
    have h := (ModuleCat.mono_iff_injective _).mp
      (Functor.map_mono (tensorLeft F ⋙ stalkFunctor R x) g)
    rw [Functor.comp_map] at h
    exact (funext (stalkFunctor_map_apply ((tensorLeft F).map g))) ▸ h⟩
  exact Functor.preservesFiniteLimits_of_preservesMonomorphisms _

end SheafOfModules
