/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Groups
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Root.Borel
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Reductive

/-!
# The standard pinning of `GSp₂ₘ`

The diagonal torus of `GSp₂ₘ`, the Borel subgroup of the similitudes which are upper triangular in
the order `e₁, …, eₘ, fₘ, …, f₁` of the standard symplectic basis, and the differentials of the root
subgroups form a pinning of `GSp₂ₘ` over every commutative ring with connected spectrum.
This includes `ℤ` and fields of characteristic two, and `m = 0`, where `GSp₀ = 𝔾ₘ` and there are no
simple roots.

In the coordinates `e_t, e₁, …, eₘ` of the character lattice of the torus, where `e_t` is the
multiplier, the simple roots are `eᵢ - eᵢ₊₁` for `1 ≤ i < m` and `2eₘ - e_t`. They are numbered as
the simple roots of `Sp₂ₘ` in `TauCeti.Symplectic.standardPinning`.

The inclusion `Sp₂ₘ → GSp₂ₘ` compares the two pinnings. The Borel subgroup of `GSp₂ₘ` restricts to
that of `Sp₂ₘ`
(`TauCeti.SymplecticSimilitude.borelHopfIdeal_map_kernelInclusionCoordinateMap`), and the
differential of the inclusion sends root vectors to root vectors.

## Main declarations

In the namespace `TauCeti.SymplecticSimilitude`:

* `standardPinning`: the pinning, with `standardPinning_torus` and `standardPinning_borel`.
* `standardPinningSimpleRootEquiv`: the numbering of the simple roots, with the values
  `standardPinningSimpleRootEquiv_apply_of_lt` and `standardPinningSimpleRootEquiv_apply_of_not_lt`.
* `standardPinning_rootSpaceEquiv_apply_coe`: the trivializations of the simple root spaces.
* `standardPinning_rootVector`: the root vectors are the differentials of the root subgroups.
* `dualCotangentMap_symplecticStandardPinning_rootVector`: the root vectors are the images of those
  of the standard pinning of `Sp₂ₘ`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §5.1.
* J. S. Milne, *Algebraic Groups* (2017), §21.1 and §24.6.
-/

public section

open CategoryTheory
open TauCeti.ConstantFormSimilitude (kernelInclusionCoordinateMap)

namespace TauCeti.SymplecticSimilitude

universe u

section Definition

variable (R : Type u) [CommRing R] (m : ℕ)

private theorem reductive_of :
    reductiveCommHopfAlgPropertyOver R
      (FiniteTypeCommHopfAlgCat.of R (coordinateHopfAlgebra R m)) :=
  finiteTypeCoordinateHopfAlgebra_eq_of R m ▸
    reductiveCommHopfAlgPropertyOver_finiteTypeCoordinateHopfAlgebra R m

variable [ConnectedSpace (PrimeSpectrum R)]

private theorem rootVector_mem_lieSubalgebra_iff (root : GLSymplecticFin.RootSubgroupIndex m) :
    (rootGroups R m).rootVector root ∈ (borelHopfIdeal R m).lieSubalgebra ↔
      (splitBase.{u} m).IsPos root :=
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  rootGroups_rootVector_mem_lieSubalgebra_borelHopfIdeal_iff root

/-- **The standard pinning of `GSp₂ₘ`**: the diagonal torus, the Borel subgroup of the similitudes
which preserve the standard complete isotropic flag, and the differentials of the root subgroups. -/
noncomputable def standardPinning : Pinning R (coordinateHopfAlgebra R m) (m + 1) :=
  (rootGroups R m).pinning (reductive_of R m) (isBorelOver_borelHopfIdeal R m)
    (borelHopfIdeal_le_splitMaximalTorus_definingIdeal R m)

/-- The torus of the standard pinning is the diagonal torus. -/
@[simp]
theorem standardPinning_torus : (standardPinning R m).torus = splitMaximalTorus R m :=
  SplitMaximalTorus.RootGroups.pinning_torus ..

/-- The Borel subgroup of the standard pinning is the stabilizer of the standard flag. -/
@[simp]
theorem standardPinning_borel : (standardPinning R m).borel = borelHopfIdeal R m :=
  SplitMaximalTorus.RootGroups.pinning_borel ..

/-- **The numbering of the simple roots of `GSp₂ₘ`**: `e₁ - e₂, …, eₘ₋₁ - eₘ, 2eₘ - e_t`, in this
order. -/
noncomputable def standardPinningSimpleRootEquiv :
    Fin m ≃ {α // (standardPinning R m).torus.IsSimpleRoot (standardPinning R m).borel α} :=
  (splitBaseSupportEquiv.{u} m).trans
    ((rootGroups R m).pinningSimpleRootEquiv (reductive_of R m) (isBorelOver_borelHopfIdeal R m)
      (borelHopfIdeal_le_splitMaximalTorus_definingIdeal R m)
      (rootVector_mem_lieSubalgebra_iff R m))

/-- The numbering of the simple roots is that of the members of `splitBase`, followed by the
passage to simple roots of the pinning. -/
private theorem standardPinningSimpleRootEquiv_apply_eq (i : Fin m) :
    standardPinningSimpleRootEquiv R m i =
      (rootGroups R m).pinningSimpleRootEquiv (reductive_of R m) (isBorelOver_borelHopfIdeal R m)
        (borelHopfIdeal_le_splitMaximalTorus_definingIdeal R m)
        (rootVector_mem_lieSubalgebra_iff R m) (splitBaseSupportEquiv.{u} m i) :=
  rfl

end Definition

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {m : ℕ}

/-- The simple root with number `i` is the weight of the root subgroup with index
`TauCeti.Symplectic.diagonalSimpleRootIndex m i`. -/
@[simp]
theorem standardPinningSimpleRootEquiv_apply (i : Fin m) :
    (standardPinningSimpleRootEquiv R m i).val =
      weightEquiv.{u} m (rootWeight (Symplectic.diagonalSimpleRootIndex m i)) := by
  rw [standardPinningSimpleRootEquiv_apply_eq]
  refine ((rootGroups R m).coe_pinningSimpleRootEquiv_apply ..).trans ?_
  rw [coe_splitBaseSupportEquiv_apply, splitRootDatum_root]

/-- Before the last node, the simple root with number `i : Fin m` is `eᵢ₊₁ - eᵢ₊₂`, because `i`
counts from `0`. The coordinate `0` of the character lattice is that of the multiplier `e_t`, and
`i.succ` that of `eᵢ₊₁`. -/
theorem standardPinningSimpleRootEquiv_apply_of_lt (i : Fin m) (h : (i : ℕ) + 1 < m) :
    (standardPinningSimpleRootEquiv R m i).val =
      Finsupp.single (ULift.up i.succ) 1 -
        Finsupp.single (ULift.up (⟨i + 1, h⟩ : Fin m).succ) 1 := by
  rw [standardPinningSimpleRootEquiv_apply, Symplectic.diagonalSimpleRootIndex_of_lt i h,
    rootWeight_difference, map_sub, weightEquiv_standardWeight, weightEquiv_standardWeight]

/-- At the last node, where `i + 1 = m`, the simple root is `2eₘ - e_t`. -/
theorem standardPinningSimpleRootEquiv_apply_of_not_lt (i : Fin m) (h : ¬(i : ℕ) + 1 < m) :
    (standardPinningSimpleRootEquiv R m i).val =
      2 • Finsupp.single (ULift.up i.succ) 1 - Finsupp.single (ULift.up 0) 1 := by
  rw [standardPinningSimpleRootEquiv_apply, Symplectic.diagonalSimpleRootIndex_of_not_lt i h,
    rootWeight_positiveLong, map_sub, map_nsmul, weightEquiv_standardWeight,
    weightEquiv_multiplierWeight]

/-- The trivialization of the root space of a simple root in the standard pinning sends `c` to `c`
times the differential of the root subgroup of that simple root. The
attribute is `simp↓` so that `simp` applies it before it rewrites the torus of the pinning in the
type of the left side. -/
@[simp↓]
theorem standardPinning_rootSpaceEquiv_apply_coe
    (α : {α // (standardPinning R m).torus.IsSimpleRoot (standardPinning R m).borel α}) (c : R) :
    ((standardPinning R m).rootSpaceEquiv α c :
        Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R m))) =
      c • Derivation.cotangentLinearEquiv.symm ((rootGroups R m).rootVector
        (Symplectic.diagonalSimpleRootIndex m ((standardPinningSimpleRootEquiv R m).symm α))) := by
  obtain ⟨i, rfl⟩ := (standardPinningSimpleRootEquiv R m).surjective α
  rw [Equiv.symm_apply_apply, standardPinningSimpleRootEquiv_apply_eq]
  refine ((rootGroups R m).coe_pinning_rootSpaceEquiv_apply_eq_smul_rootVector
    (hB := rootVector_mem_lieSubalgebra_iff R m) ..).trans ?_
  rw [Equiv.symm_apply_apply, coe_splitBaseSupportEquiv_apply]

/-- **The root vectors of the standard pinning** are the differentials of the root subgroups of the
simple roots. -/
@[simp↓]
theorem standardPinning_rootVector (i : Fin m) :
    (standardPinning R m).rootVector (standardPinningSimpleRootEquiv R m i) =
      Derivation.cotangentLinearEquiv.symm
        ((rootGroups R m).rootVector (Symplectic.diagonalSimpleRootIndex m i)) := by
  rw [Pinning.rootVector_def, standardPinning_rootSpaceEquiv_apply_coe, one_smul,
    Equiv.symm_apply_apply]

/-- **The inclusion `Sp₂ₘ → GSp₂ₘ` sends the root vectors of the standard pinning of `Sp₂ₘ` to those
of the standard pinning of `GSp₂ₘ`.** -/
theorem dualCotangentMap_symplecticStandardPinning_rootVector [Nontrivial R] (i : Fin m) :
    Derivation.dualCotangentMap (kernelInclusionCoordinateMap R (m + m) (JFin m R)).hom
        ((Symplectic.standardPinning R m).rootVector
          (Symplectic.standardPinningSimpleRootEquiv i)) =
      (standardPinning R m).rootVector (standardPinningSimpleRootEquiv R m i) := by
  rw [Symplectic.standardPinning_rootVector, standardPinning_rootVector, rootGroups_rootVector,
    Derivation.dualCotangentMap_cotangentLinearEquiv_symm]

end TauCeti.SymplecticSimilitude
