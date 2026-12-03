/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.ModuleCat.Replete
public import TauCeti.Algebra.Category.ModuleCat.Tower.Exact
public import TauCeti.Algebra.Category.ModuleCat.Tower.TowerLim
public import TauCeti.CategoryTheory.Abelian.Tower.SixTerm

/-!
# The categorical and the concrete connecting maps of towers of modules

Countable products of modules are exact, so a short exact sequence of towers of modules has the
categorical connecting morphism `CategoryTheory.ShortComplex.ShortExact.towerLimδ` of
`TauCeti.CategoryTheory.Abelian.Tower.SixTerm`, besides the concrete connecting map
`TauCeti.ModuleTower.connecting` of `TauCeti.Algebra.Category.ModuleCat.Tower.Exact`. Through the
isomorphisms `TauCeti.ModuleTower.towerLimIso` and `TauCeti.ModuleTower.towerLimOneIso` the two
agree, so the categorical six-term sequence is the concrete one.

## Main declarations

* `TauCeti.ModuleTower.towerLimδ_comp_towerLimOneIso_hom`: the categorical connecting morphism
  is the concrete connecting map.
-/

public section

namespace TauCeti

namespace ModuleTower

open CategoryTheory Limits Opposite

universe v u

variable {R : Type u} [Ring R] {S : ShortComplex (ModuleTower.{v} R)}

/-- **The categorical connecting morphism is the concrete one.** Through `towerLimIso` and
`towerLimOneIso`, the connecting morphism `lim F₃ ⟶ lim¹ F₁` of the categorical six-term sequence
of a short exact sequence of towers of modules is `ModuleTower.connecting`. -/
theorem towerLimδ_comp_towerLimOneIso_hom (hS : S.ShortExact)
    (hf : ∀ n, Function.Injective (S.f.app (op n)).hom)
    (hfg : ∀ n, Function.Exact (S.f.app (op n)).hom (S.g.app (op n)).hom)
    (hg : ∀ n, Function.Surjective (S.g.app (op n)).hom) :
    hS.towerLimδ ≫ S.X₁.towerLimOneIso.hom =
      S.X₃.towerLimIso.hom ≫ ModuleCat.ofHom (connecting S.f S.g hf hfg hg) := by
  -- The coordinates of the image under `ModuleCat.piIsoPi` are the categorical projections.
  have π_eq {F : ModuleTower.{v} R} (y : ↑(∏ᶜ fun n : ℕ ↦ F.obj (op n))) (k : ℕ) :
      (ModuleCat.piIsoPi fun n : ℕ ↦ F.obj (op n)).hom y k =
        Pi.π (fun n : ℕ ↦ F.obj (op n)) k y := by
    simpa using ModuleCat.piIsoPi_hom_ker_subtype_apply (fun n : ℕ ↦ F.obj (op n)) k y
  refine ConcreteCategory.hom_ext _ _ fun c ↦ ?_
  obtain ⟨b, hb⟩ := productMap_surjective hg (S.X₃.towerLimIso.hom c : S.X₃.Product)
  obtain ⟨a, ha⟩ := (exact_productMap hfg (S.X₂.shift b)).1 (by
    rw [← shift_natural_apply, hb]
    exact LinearMap.mem_ker.1 (S.X₃.lim_eq_ker ▸ (S.X₃.towerLimIso.hom c).property))
  have h₂ : (Limits.Pi.map fun n ↦ S.g.app (op n)) ((ModuleCat.piIsoPi _).inv b) =
      kernel.ι S.X₃.towerDifference c := by
    apply (ConcreteCategory.bijective_of_isIso (ModuleCat.piIsoPi _).hom).1
    funext k
    rw [π_eq, π_eq, ← towerLimIso_hom_apply_coe, ← hb, productMap_apply,
      ← ConcreteCategory.comp_apply, Limits.Pi.map_π, ConcreteCategory.comp_apply,
      ModuleCat.piIsoPi_inv_kernel_ι_apply]
  have h₁ : (Limits.Pi.map fun n ↦ S.f.app (op n)) ((ModuleCat.piIsoPi _).inv a) =
      S.X₂.towerDifference ((ModuleCat.piIsoPi _).inv b) := by
    apply (ConcreteCategory.bijective_of_isIso (ModuleCat.piIsoPi _).hom).1
    rw [← ConcreteCategory.comp_apply S.X₂.towerDifference, towerDifference_comp_piIsoPi_hom,
      ConcreteCategory.comp_apply, Iso.inv_hom_id_apply, ModuleCat.ofHom_apply, ← ha]
    funext k
    rw [π_eq, productMap_apply, ← ConcreteCategory.comp_apply, Limits.Pi.map_π,
      ConcreteCategory.comp_apply, ModuleCat.piIsoPi_inv_kernel_ι_apply]
  have key : hS.towerLimδ c = cokernel.π S.X₁.towerDifference ((ModuleCat.piIsoPi _).inv a) := by
    rw [hS.towerLimδ_eq_δ]
    exact hS.towerLimSnakeInput.δ_apply c _ _ h₂ h₁
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, key, ← ConcreteCategory.comp_apply,
    π_towerLimOneIso_hom]
  simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
    Function.comp_apply, Iso.inv_hom_id_apply, Submodule.mkQ_apply]
  exact (connecting_apply S.f S.g hf hfg hg _ b hb a ha).symm

end ModuleTower

end TauCeti
