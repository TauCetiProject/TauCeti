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
`Polynomial.Gal.restrictMap p K : (p.map (algebraMap F K)).Gal →* p.Gal`: the Galois group can
only shrink under an extension of scalars. The classical instance is a polynomial over `ℚ`
regarded over `ℚ_p` or over a larger number field, whose Galois group becomes a subgroup of the
original one.

## Main definitions

* `Polynomial.Gal.restrictMap`: the restriction homomorphism
  `(p.map (algebraMap F K)).Gal →* p.Gal`.

## Main results

* `Polynomial.Gal.restrictMap_smul`: `restrictMap p K σ` acts on the roots of `p` as `σ` does.
* `Polynomial.Gal.restrictMap_injective`: the restriction homomorphism is injective.
* `Polynomial.Gal.isSolvable_map`: solvability of the Galois group survives an extension of
  scalars.
-/

public section

open Polynomial

namespace Polynomial.Gal

variable {F : Type*} [Field F] (p : F[X]) (K : Type*) [Field K] [Algebra F K]

/-- `p` splits in the splitting field over `K` of `p.map (algebraMap F K)`. -/
instance fact_splits_map_splittingField :
    Fact ((p.map (algebraMap F (p.map (algebraMap F K)).SplittingField)).Splits) :=
  ⟨by
    rw [IsScalarTower.algebraMap_eq F K (p.map (algebraMap F K)).SplittingField, ← map_map]
    exact SplittingField.splits _⟩

/-- Restriction of the Galois group of `p` over an extension `K` of `F` to the Galois group of `p`
over `F`. It is characterised by its action on the roots of `p`, see
`Polynomial.Gal.restrictMap_smul`. -/
noncomputable def restrictMap : (p.map (algebraMap F K)).Gal →* p.Gal :=
  -- `(p.map (algebraMap F K)).Gal` is by definition `Gal(L/K)`, for `L` its splitting field.
  (restrict p (p.map (algebraMap F K)).SplittingField).comp
    (AlgEquiv.restrictScalarsHom F : Gal((p.map (algebraMap F K)).SplittingField/K) →* _)

variable {p K}

/-- `Polynomial.Gal.restrictMap p K σ` acts on the roots of `p` as `σ` does. -/
@[simp]
theorem restrictMap_smul (σ : (p.map (algebraMap F K)).Gal)
    (x : p.rootSet (p.map (algebraMap F K)).SplittingField) :
    ↑(restrictMap p K σ • x) = σ (x : (p.map (algebraMap F K)).SplittingField) :=
  -- Restricting the scalars of `σ` from `K` to `F` does not change the underlying function.
  restrict_smul (AlgEquiv.restrictScalars F
    (σ : Gal((p.map (algebraMap F K)).SplittingField/K))) x

variable (p K)

/-- The Galois group of `p` over an extension `K` of `F` embeds in the Galois group of `p` over
`F`: an automorphism of the splitting field over `K` is determined by its action on the roots of
`p`. -/
theorem restrictMap_injective : Function.Injective (restrictMap p K) := by
  intro σ τ h
  ext x hx
  rw [rootSet_map] at hx
  rw [← restrictMap_smul σ ⟨x, hx⟩, h, restrictMap_smul]

/-- If `p` has a solvable Galois group over `F`, then so does `p.map (algebraMap F K)` over any
extension `K` of `F`: restriction to the roots of `p` embeds the second group in the first. -/
theorem isSolvable_map [Group.IsSolvable p.Gal] :
    Group.IsSolvable (p.map (algebraMap F K)).Gal :=
  Group.isSolvable_of_isSolvable_injective (restrictMap_injective p K)

end Polynomial.Gal
