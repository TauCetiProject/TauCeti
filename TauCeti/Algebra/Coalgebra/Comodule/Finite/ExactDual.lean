/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Dual
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# The duality functor of finite-dimensional comodules is exact

Let `H` be a Hopf algebra over a field `k`. Sending a finite-dimensional `H`-comodule to
its linear dual, with the coaction twisted by the antipode, and a morphism to its transpose, is a
contravariant functor. This file defines it, with values in the opposite category, and proves that
it is exact.

## Main declarations

* `TauCeti.FGComoduleCat.dualFunctor`: the duality functor.
* `TauCeti.FGComoduleCat.shortExact_dual`: the transposes of a short exact sequence
  `0 → X₁ → X₂ → X₃ → 0` form a short exact sequence `0 → X₃* → X₂* → X₁* → 0`.
* The instances that `dualFunctor` is additive and preserves finite limits and finite colimits.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.FGComoduleCat

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

attribute [local instance] Comodule.dual

variable (k H) in
/-- **The duality functor** of finite-dimensional comodules: a comodule is sent to its linear dual,
with the coaction twisted by the antipode, and a morphism to its transpose. -/
@[expose]
noncomputable def dualFunctor : FGComoduleCat.{u, v, u} k H ⥤ (FGComoduleCat.{u, v, u} k H)ᵒᵖ where
  obj M := .op (dual k H M)
  map f := (ofHom f.hom.dualMap).op
  map_id M := congrArg (fun f ↦ (ofHom f).op) (Comodule.Hom.dualMap_id k H M)
  map_comp f g := congrArg (fun f ↦ (ofHom f).op) (Comodule.Hom.dualMap_comp g.hom f.hom)

/-- The duality functor sends a comodule to its dual. -/
@[simp]
theorem dualFunctor_obj (M : FGComoduleCat.{u, v, u} k H) :
    (dualFunctor k H).obj M = .op (dual k H M) :=
  rfl

/-- The duality functor sends a morphism to its transpose. -/
@[simp]
theorem dualFunctor_map {M N : FGComoduleCat.{u, v, u} k H} (f : M ⟶ N) :
    (dualFunctor k H).map f = (ofHom f.hom.dualMap).op :=
  rfl

instance : (dualFunctor k H).Additive where
  map_add {M N f g} := by
    refine Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ fun φ ↦ ?_)
    refine (Comodule.Hom.dualMap_apply (f + g).hom φ).trans ?_
    exact (LinearMap.comp_add f.hom.toLinearMap g.hom.toLinearMap φ).trans (congrArg₂ (· + ·)
      (Comodule.Hom.dualMap_apply f.hom φ).symm (Comodule.Hom.dualMap_apply g.hom φ).symm)

/-- **The dual of a short exact sequence** `0 → X₁ → X₂ → X₃ → 0` of finite-dimensional comodules is
the short exact sequence `0 → X₃* → X₂* → X₁* → 0` of the transposes. -/
theorem shortExact_dual {S : ShortComplex (FGComoduleCat.{u, v, u} k H)} (hS : S.ShortExact) :
    (S.map (dualFunctor k H)).unop.ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hfg : Function.Exact S.f.hom.toLinearMap S.g.hom.toLinearMap :=
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _ |>.mp
      (hS.map_of_exact (forget₂ (FGComoduleCat.{u, v, u} k H) (ModuleCat.{u} k))).exact
  have hf : (ofHom S.f.hom.dualMap : dual k H S.X₂ ⟶ dual k H S.X₁).hom.toLinearMap =
      S.f.hom.toLinearMap.dualMap := Comodule.Hom.dualMap_toLinearMap S.f.hom
  have hg : (ofHom S.g.hom.dualMap : dual k H S.X₃ ⟶ dual k H S.X₂).hom.toLinearMap =
      S.g.hom.toLinearMap.dualMap := Comodule.Hom.dualMap_toLinearMap S.g.hom
  refine .mk' ?_ (ConcreteCategory.mono_of_injective _ ?_)
    (ConcreteCategory.epi_of_surjective _ ?_)
  · rw [← ShortComplex.exact_map_iff_of_faithful _
      (forget₂ (FGComoduleCat.{u, v, u} k H) (ModuleCat.{u} k)),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    have h : Function.Exact S.g.hom.toLinearMap.dualMap S.f.hom.toLinearMap.dualMap := by
      rw [LinearMap.exact_iff, LinearMap.ker_dualMap_eq_dualAnnihilator_range,
        LinearMap.range_dualMap_eq_dualAnnihilator_ker, hfg.linearMap_ker_eq]
    rw [← hf, ← hg] at h
    exact h
  · exact (congrArg (fun l : _ →ₗ[k] _ ↦ Function.Injective l) hg).mpr
      (LinearMap.dualMap_injective_of_surjective (surjective_of_epi S.g))
  · exact (congrArg (fun l : _ →ₗ[k] _ ↦ Function.Surjective l) hf).mpr
      (LinearMap.dualMap_surjective_of_injective (injective_of_mono S.f))

private theorem preservesFiniteLimits_and_colimits_dualFunctor :
    PreservesFiniteLimits (dualFunctor k H) ∧ PreservesFiniteColimits (dualFunctor k H) :=
  ((dualFunctor k H).exact_tfae.out 1 4).mp fun _ hS ↦ (shortExact_dual hS).op

/-- The duality functor preserves finite limits: it sends them to finite colimits. -/
instance : PreservesFiniteLimits (dualFunctor k H) :=
  preservesFiniteLimits_and_colimits_dualFunctor.1

/-- The duality functor preserves finite colimits: it sends them to finite limits. -/
instance : PreservesFiniteColimits (dualFunctor k H) :=
  preservesFiniteLimits_and_colimits_dualFunctor.2

end TauCeti.FGComoduleCat
