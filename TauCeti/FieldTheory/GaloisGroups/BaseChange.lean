/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.Solvable

/-!
# The Galois group of a polynomial after an extension of scalars

Let `p` be a polynomial over a field `F` and `K` an extension of `F`. The splitting field `L` of
`p.map (algebraMap F K)` over `K` is generated over `K` by the roots of `p`, so an automorphism of
`L` over `K` is determined by its action on those roots, and it permutes them as an automorphism
of the splitting field of `p` over `F` does. This gives an injective homomorphism
`(p.map (algebraMap F K)).Gal →* p.Gal`: the Galois group can only shrink under an extension of
scalars. The classical instance is a polynomial over `ℚ` regarded over `ℚ_p` or over a larger
number field, whose Galois group becomes a subgroup of the original one.

## Main results

* `Polynomial.Gal.isSolvable_map`: solvability of the Galois group survives an extension of
  scalars.
-/

public section

open Polynomial

namespace Polynomial.Gal

variable {F : Type*} [Field F] (p : F[X]) (K : Type*) [Field K] [Algebra F K]

/-- If `p` has a solvable Galois group over `F`, then so does `p.map (algebraMap F K)` over any
extension `K` of `F`: restriction to the roots of `p` embeds the second group in the first. -/
theorem isSolvable_map [Group.IsSolvable p.Gal] :
    Group.IsSolvable (p.map (algebraMap F K)).Gal := by
  set L := (p.map (algebraMap F K)).SplittingField
  have : Fact ((p.map (algebraMap F L)).Splits) := ⟨by
    rw [IsScalarTower.algebraMap_eq F K L, ← map_map]
    exact SplittingField.splits _⟩
  -- `(p.map (algebraMap F K)).Gal` is by definition `Gal(L/K)`; stating the goal there lets the
  -- coercions of `AlgEquiv` to functions apply to its elements. An automorphism of `L` over `K` is
  -- determined by its action on the roots of `p`, which generate `L` over `K`.
  change Group.IsSolvable Gal(L/K)
  refine Group.isSolvable_of_isSolvable_injective
    (f := (restrict p L).comp (AlgEquiv.restrictScalarsHom F : Gal(L/K) →* Gal(L/F)))
    fun σ τ h ↦ Polynomial.Gal.ext _ fun x hx ↦ ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, AlgEquiv.restrictScalarsHom_apply,
    AlgEquiv.restrictScalarsHom_apply] at h
  rw [rootSet_map] at hx
  have hσ := restrict_smul (σ.restrictScalars F) ⟨x, hx⟩
  rw [h, restrict_smul] at hσ
  exact hσ.symm

end Polynomial.Gal
