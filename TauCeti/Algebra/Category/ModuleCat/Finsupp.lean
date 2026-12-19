/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Finitely supported functions as a functor on modules

For a type `α`, the functor `TauCeti.ModuleCat.finsuppFunctor R α` sends an `R`-module `M` to the
module `α →₀ M` of finitely supported functions from `α` to `M`. It is a direct sum of copies of
the identity functor, so it preserves all colimits.

## Main definitions and results

* `TauCeti.ModuleCat.finsuppFunctor`: the functor `M ↦ (α →₀ M)`.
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

/-- Finitely supported functions with values in a colimit of modules are the colimit of the finitely
supported functions. -/
instance finsuppFunctor_preservesColimitsOfSize :
    PreservesColimitsOfSize.{t₁, t₂} (finsuppFunctor.{v} R α) where
  preservesColimitsOfShape {J} _ := ⟨fun {K} ↦ ⟨fun {c} hc ↦ by
    -- The objects `(finsuppFunctor R α).obj M` are the modules `α →₀ M` by definition. The
    -- steps with `exact` use this.
    let d (s : Cocone (K ⋙ finsuppFunctor R α)) (a : α) : Cocone K :=
      { pt := s.pt
        ι :=
          { app j := ofHom ((s.ι.app j).hom ∘ₗ Finsupp.lsingle a)
            naturality i j f := by
              refine hom_ext (LinearMap.ext fun x ↦ ?_)
              have h := congr(($(s.w f)).hom (Finsupp.single a x))
              exact (congrArg (s.ι.app j).hom
                (Finsupp.mapRange_single (hf := map_zero (K.map f).hom)).symm).trans h } }
    let e (s : Cocone (K ⋙ finsuppFunctor R α)) : (α →₀ c.pt) →ₗ[R] s.pt :=
      Finsupp.lsum ℕ fun a ↦ (hc.desc (d s a)).hom
    have he (s : Cocone (K ⋙ finsuppFunctor R α)) (a : α) (y : c.pt) :
        e s (Finsupp.single a y) = (hc.desc (d s a)).hom y :=
      Finsupp.lsum_single ℕ _ a y
    exact ⟨{
      desc s := ofHom (e s)
      fac s j := by
        refine hom_ext (Finsupp.lhom_ext' fun a ↦ LinearMap.ext fun x ↦ ?_)
        exact (congrArg (e s)
          (Finsupp.mapRange_single (hf := map_zero (c.ι.app j).hom))).trans
            ((he s a _).trans congr(($(hc.fac (d s a) j)).hom x))
      uniq s m hm := by
        refine hom_ext (Finsupp.lhom_ext' fun a ↦ LinearMap.ext fun x ↦ ?_)
        let m' : (α →₀ c.pt) →ₗ[R] s.pt := m.hom
        have h : ofHom (m' ∘ₗ Finsupp.lsingle a) = hc.desc (d s a) :=
          hc.uniq (d s a) _ fun j ↦ hom_ext (LinearMap.ext fun y ↦
            (congrArg m' (Finsupp.mapRange_single (hf := map_zero (c.ι.app j).hom)).symm).trans
              congr(($(hm j)).hom (Finsupp.single a y)))
        exact congr(($h).hom x).trans (he s a x).symm }⟩⟩⟩

end TauCeti.ModuleCat
