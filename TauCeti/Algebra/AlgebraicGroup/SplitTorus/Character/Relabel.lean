/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Data.Finsupp.Basic

/-!
# Relabelling the characters of a split torus

A permutation `τ` of the index set `sigma` of the rank-`sigma` split torus permutes its
coordinates, hence acts on its character lattice `sigma →₀ ℤ`, written multiplicatively, by
sending a character `χ` to `χ ∘ τ⁻¹`. This action is bundled here as a homomorphism from the
permutation group into the automorphism group of the lattice, so that it can also twist the
semidirect product `ℤ^sigma ⋊ S_sigma`.

The same lattice is the exponent lattice of the Laurent ring in the variables `sigma`, where the
relabelling is the effect of renaming the variables on the exponents of monomials. This file
imports no algebraic geometry, so that it can serve both uses; the induced maps of the coordinate
Hopf algebra and of the group scheme are in `TauCeti.Algebra.AlgebraicGroup.SplitTorus.Relabel`.

## Main declarations

* `TauCeti.SplitTorus.characterRelabel`: the action of the permutations of `sigma` on the
  character lattice.
-/

public section

namespace TauCeti.SplitTorus

universe u

variable {sigma : Type u}

/-- **Relabelling the characters of the rank-`sigma` split torus along permutations of `sigma`.**
The permutation `τ` sends the character `χ` to `χ ∘ τ⁻¹`. -/
noncomputable def characterRelabel : Equiv.Perm sigma →* MulAut (Multiplicative (sigma →₀ ℤ)) where
  toFun τ := AddEquiv.toMultiplicative (Finsupp.domCongr τ)
  map_one' := by
    ext m : 1
    simp [Equiv.Perm.one_def]
  map_mul' τ ν := by
    ext m : 1
    simp [Equiv.Perm.mul_def, ← Finsupp.domCongr_trans]

/-- Relabelling a character reindexes its coordinate function. -/
@[simp]
theorem characterRelabel_apply (τ : Equiv.Perm sigma) (x : Multiplicative (sigma →₀ ℤ)) :
    characterRelabel τ x =
      Multiplicative.ofAdd (Finsupp.equivMapDomain τ (Multiplicative.toAdd x)) := (rfl)

/-- Relabelling an additively written character. -/
theorem characterRelabel_ofAdd (τ : Equiv.Perm sigma) (f : sigma →₀ ℤ) :
    characterRelabel τ (Multiplicative.ofAdd f) =
      Multiplicative.ofAdd (Finsupp.equivMapDomain τ f) := (rfl)

/-- Relabelling sends a multiple of the coordinate character of `a` to the same multiple of the
coordinate character of `τ a`. -/
theorem characterRelabel_ofAdd_single (τ : Equiv.Perm sigma) (a : sigma) (n : ℤ) :
    characterRelabel τ (Multiplicative.ofAdd (Finsupp.single a n)) =
      Multiplicative.ofAdd (Finsupp.single (τ a) n) := by
  rw [characterRelabel_ofAdd, Finsupp.equivMapDomain_single]

end TauCeti.SplitTorus
