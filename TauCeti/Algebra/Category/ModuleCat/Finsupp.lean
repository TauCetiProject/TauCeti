/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Finitely supported functions as a functor on modules

For a type `α`, the functor `TauCeti.ModuleCat.finsuppFunctor R α` sends an `R`-module `M` to the
module `α →₀ M` of finitely supported functions from `α` to `M`. It is left adjoint to the functor
that sends `N` to the module `α → N` of all functions, so it preserves all colimits.

## Main definitions and results

* `TauCeti.ModuleCat.finsuppFunctor`: the functor `M ↦ (α →₀ M)`.
* `TauCeti.ModuleCat.isLeftAdjoint_finsuppFunctor`: this functor is a left adjoint.
* `TauCeti.ModuleCat.finsuppFunctor_preservesColimitsOfSize`: this functor preserves colimits of
  every size.
-/

public section

noncomputable section

open CategoryTheory Limits

universe t₁ t₂ v u

namespace TauCeti.ModuleCat

open _root_.ModuleCat

variable (R : Type u) [Ring R] (α : Type v)

/-- The functor that sends a module `M` to the module `α →₀ M` of finitely supported functions from
`α` to `M`. A linear map acts on the values. -/
@[expose, simps]
def finsuppFunctor : ModuleCat.{v} R ⥤ ModuleCat.{v} R where
  obj M := of R (α →₀ M)
  map f := ofHom (Finsupp.mapRange.linearMap f.hom)
  map_id _ := hom_ext Finsupp.mapRange.linearMap_id
  map_comp f g := hom_ext (Finsupp.mapRange.linearMap_comp g.hom f.hom)

/-- The functor `M ↦ (α →₀ M)` is left adjoint to `N ↦ (α → N)`: a linear map `(α →₀ M) → N` is a
family of linear maps `M → N`, indexed by `α`. -/
instance isLeftAdjoint_finsuppFunctor : (finsuppFunctor.{v} R α).IsLeftAdjoint :=
  -- The module `(finsuppFunctor R α).obj M` is `α →₀ M` by definition. The three proofs below are
  -- statements about `Finsupp.single a x`, and they use this.
  (Adjunction.adjunctionOfEquivRight (F := finsuppFunctor.{v} R α) (G_obj := fun N ↦ of R (α → N))
    (fun _ N ↦
      { toFun g := ofHom (LinearMap.pi fun a ↦ g.hom ∘ₗ Finsupp.lsingle a)
        invFun h := ofHom (Finsupp.lsum ℕ fun a ↦ LinearMap.proj (φ := fun _ : α ↦ N) a ∘ₗ h.hom)
        left_inv g := hom_ext <| Finsupp.lhom_ext fun a x ↦
          Finsupp.lsum_single ℕ (fun a ↦ g.hom ∘ₗ Finsupp.lsingle a) a x
        right_inv h := hom_ext <| LinearMap.ext fun x ↦ funext fun a ↦
          Finsupp.lsum_single ℕ (fun a ↦ LinearMap.proj (φ := fun _ : α ↦ N) a ∘ₗ h.hom) a x })
    (fun _ _ _ f g ↦ hom_ext <| LinearMap.ext fun _ ↦ funext fun _ ↦
      congrArg g.hom (Finsupp.mapRange_single (hf := map_zero f.hom)))).isLeftAdjoint

/-- Finitely supported functions with values in a colimit of modules are the colimit of the finitely
supported functions. -/
instance finsuppFunctor_preservesColimitsOfSize :
    PreservesColimitsOfSize.{t₁, t₂} (finsuppFunctor.{v} R α) :=
  (Adjunction.ofIsLeftAdjoint (finsuppFunctor.{v} R α)).leftAdjoint_preservesColimits

end TauCeti.ModuleCat
