/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Left resolutions of comodules

Let `C` be a coalgebra over a commutative ring `R`. An augmented chain complex
`⋯ → K₂ → K₁ → K₀ → V` of `C`-comodules is a left resolution of `V` if the sequence
`⋯ → K₂ → K₁ → K₀ → V → 0` of underlying modules is exact. The complex may be unbounded. As `C` is
not assumed to be flat over `R`, the category of comodules need not be abelian, and exactness is
stated on the underlying modules.

## Main definitions

* `TauCeti.ComoduleCat.IsLeftResolution`: an augmentation `K₀ → V` makes `K` a left resolution.

## Main results

* `TauCeti.ComoduleCat.IsLeftResolution.comp_iso`: invariance under isomorphisms of `V`.
* `TauCeti.ComoduleCat.IsLeftResolution.corestrict`: corestriction along a coalgebra map preserves
  left resolutions.
-/

public section

open CategoryTheory

namespace TauCeti.ComoduleCat

universe u v w x

variable {R : Type u} [CommRing R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- An augmented chain complex `⋯ → K₂ → K₁ → K₀ → V` of comodules is a **left resolution** of `V`
when the sequence of underlying modules `⋯ → K₂ → K₁ → K₀ → V → 0` is exact. -/
structure IsLeftResolution {K : ChainComplex (ComoduleCat.{u, v, w} R C) ℕ}
    {V : ComoduleCat.{u, v, w} R C} (ε : K.X 0 ⟶ V) : Prop where
  /-- The augmentation is surjective. -/
  surjective : Function.Surjective ε
  /-- The complex is exact at `K₀`. -/
  exact_zero : Function.Exact (K.d 1 0) ε
  /-- The complex is exact in positive degrees. -/
  exact_succ (n : ℕ) : Function.Exact (K.d (n + 2) (n + 1)) (K.d (n + 1) n)

/-- Composing the augmentation of a left resolution of `V` with an isomorphism `V ≅ W` gives a left
resolution of `W`. -/
theorem IsLeftResolution.comp_iso {K : ChainComplex (ComoduleCat.{u, v, w} R C) ℕ}
    {V W : ComoduleCat.{u, v, w} R C} {ε : K.X 0 ⟶ V} (h : IsLeftResolution ε) (e : V ≅ W) :
    IsLeftResolution (ε ≫ e.hom) where
  surjective := by
    rw [ConcreteCategory.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso e.hom).surjective.comp h.surjective
  exact_zero := by
    rw [ConcreteCategory.coe_comp]
    exact h.exact_zero.comp_injective _ (ConcreteCategory.bijective_of_isIso e.hom).injective
      (map_zero _)
  exact_succ := h.exact_succ

/-- Corestriction along a morphism of coalgebras carries left resolutions to left resolutions. -/
theorem IsLeftResolution.corestrict {D : Type x} [AddCommMonoid D] [Module R D] [Coalgebra R D]
    (f : C →ₗc[R] D) {K : ChainComplex (ComoduleCat.{u, v, w} R C) ℕ}
    {V : ComoduleCat.{u, v, w} R C} {ε : K.X 0 ⟶ V} (h : IsLeftResolution ε) :
    IsLeftResolution (K := ((ComoduleCat.corestrict f).mapHomologicalComplex _).obj K)
      ((ComoduleCat.corestrict f).map ε) where
  -- By definition, `corestrict f` changes neither the underlying modules nor the underlying
  -- functions of morphisms (`corestrict_obj` and `corestrict_map_apply`). So each condition for the
  -- images under `corestrict f` is the condition for the original morphisms.
  surjective := h.surjective
  exact_zero := by
    rw [Functor.mapHomologicalComplex_obj_d]
    exact h.exact_zero
  exact_succ n := by
    rw [Functor.mapHomologicalComplex_obj_d, Functor.mapHomologicalComplex_obj_d]
    exact h.exact_succ n

end TauCeti.ComoduleCat
