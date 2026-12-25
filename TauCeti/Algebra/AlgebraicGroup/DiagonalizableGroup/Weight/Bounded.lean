/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

/-!
# Comodules with bounded matrix coefficients have finitely many weights

Let `f : C → R[G]` be a coalgebra map to a monoid algebra, for instance the restriction of
functions from an affine group scheme to a split torus with character lattice `G`. If a `C`-comodule
is projective over `R` and its matrix coefficients lie in a finitely generated submodule `E ≤ C`,
then its weights along `f` lie in a finite subset of `G` which depends on `E` and `f` only, and not
on the comodule.

## Main results

* `TauCeti.DiagonalizableGroup.exists_finset_forall_weightSpace_eq_bot`: the finite set of weights.
-/

public section

namespace TauCeti.DiagonalizableGroup

open Comodule

variable {R C G : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Let `f : C → R[G]` be a coalgebra map and `E ≤ C` a finitely generated submodule. There is a
finite set `S` of weights such that every `C`-comodule which is projective over `R` and has its
matrix coefficients in `E` has, along `f`, no nonzero vector of weight outside `S`. -/
theorem exists_finset_forall_weightSpace_eq_bot (f : C →ₗc[R] MonoidAlgebra R G)
    {E : Submodule R C} (hE : E.FG) :
    ∃ S : Finset G, ∀ (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R C M]
      [Module.Projective R M], (∀ (φ : Module.Dual R M) (m : M), matrixCoefficient φ m ∈ E) →
        ∀ g ∉ S, weightSpace M f g = ⊥ := by
  classical
  obtain ⟨t, rfl⟩ := hE
  refine ⟨t.biUnion fun c ↦ (f c).coeff.support, fun M _ _ _ _ hM g hg ↦ ?_⟩
  -- The coefficient of `f c` at `g` vanishes for `c ∈ E`.
  have hE : Submodule.span R (t : Set C) ≤ LinearMap.ker (monoidCoeff R G g ∘ₗ f.toLinearMap) :=
    Submodule.span_le.mpr fun c hc ↦ by
      simpa using fun h ↦ hg (Finset.mem_biUnion.mpr ⟨c, hc, Finsupp.mem_support_iff.mpr h⟩)
  refine (Submodule.eq_bot_iff _).mpr fun m hm ↦ ?_
  refine (Module.forall_dual_apply_eq_zero_iff R m).mp fun φ ↦ ?_
  have h' : monoidCoeff R G g (f (matrixCoefficient φ m)) = 0 := hE (hM φ m)
  simpa [map_matrixCoefficient_of_mem_weightSpace f hm φ] using h'

end TauCeti.DiagonalizableGroup
