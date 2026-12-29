/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree
import TauCeti.Algebra.Algebra.Pi
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced

/-!
# The root pairing of a Dynkin type over an ordered field

The pinned root datum `TauCeti.DynkinType.simplyConnectedRootDatum` of a valid Dynkin type `t` lives
on the lattices `Fin t.rank → ℤ`. Bruhat–Tits theory uses its roots as linear forms on a real vector
space, or on a vector space over another ordered field `R`. This file names the base change
`TauCeti.DynkinType.rootPairingOver` of the pinned datum to `R`, on the spaces `Fin t.rank → R`,
and constructs a vector `TauCeti.DynkinType.heightVector` of the coroot space on which every root
takes its height as value. So the positive roots of the pinned base are the roots that are positive
on this vector.

## Main definitions

* `TauCeti.DynkinType.rootPairingOver`: the pinned root datum with scalars extended to `R`.
* `TauCeti.DynkinType.heightVector`: the vector on which each root takes its height as value.

## Main results

* `TauCeti.DynkinType.root'_rootPairingOver_heightVector`: the value of a root on the height vector
  is its height.
* `TauCeti.DynkinType.root'_rootPairingOver_heightVector_pos_iff` and
  `TauCeti.DynkinType.root'_rootPairingOver_heightVector_neg_iff`: a root is positive or negative on
  the height vector exactly when it is positive or negative for the pinned base.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

namespace TauCeti.DynkinType

open _root_.Matrix

variable (t : DynkinType) (ht : t.Valid) (R : Type*)

/-- The pinned simply connected root datum of a valid Dynkin type with scalars extended to a
commutative ring `R` of characteristic zero. Both spaces are `Fin t.rank → R`, paired by the dot
product. -/
noncomputable abbrev rootPairingOver [CommRing R] [CharZero R] :
    RootPairing (Fin t.numRoots) R (Fin t.rank → R) (Fin t.rank → R) :=
  rootPairingBaseChange R (t.simplyConnectedRootDatum ht)
    (toLinearMap_simplyConnectedRootDatum_apply_apply t ht)

/-- Extending scalars preserves and reflects integral root relations `d = j a + k b` with natural
coefficients `j` and `k`. -/
theorem root_rootPairingOver_eq_nsmul_add_nsmul_iff [CommRing R] [CharZero R]
    (a b d : Fin t.numRoots) (j k : ℕ) :
    (t.rootPairingOver ht R).root d =
        j • (t.rootPairingOver ht R).root a + k • (t.rootPairingOver ht R).root b ↔
      (t.simplyConnectedRootDatum ht).root d =
        j • (t.simplyConnectedRootDatum ht).root a +
          k • (t.simplyConnectedRootDatum ht).root b := by
  simp only [root_rootPairingBaseChange, ← map_nsmul, ← map_add,
    (piAlgebraMap_injective R).eq_iff]

/-- The root pairing over `R` is reduced, so no root is twice another. -/
theorem root_rootPairingOver_ne_two_smul [CommRing R] [CharZero R] (i j : Fin t.numRoots) :
    (t.rootPairingOver ht R).root j ≠ (2 : R) • (t.rootPairingOver ht R).root i := by
  rw [ofNat_smul_eq_nsmul R 2, root_rootPairingBaseChange, root_rootPairingBaseChange, ← map_nsmul,
    (piAlgebraMap_injective R).ne_iff]
  have := t.isReduced_simplyConnectedRootDatum ht
  exact fun h ↦ (t.simplyConnectedRootDatum ht).nsmul_notMem_range_root (n := 2) ⟨j, h⟩

/-- If a root over an ordered ring `R` is not a negative multiple of another, then the two integral
roots are not opposite. -/
theorem root_add_root_ne_zero_of_rootPairingOver_ne_neg_smul [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] {i j : Fin t.numRoots}
    (hij : ∀ c : R, 0 < c →
      (t.rootPairingOver ht R).root j ≠ -(c • (t.rootPairingOver ht R).root i)) :
    (t.simplyConnectedRootDatum ht).root i + (t.simplyConnectedRootDatum ht).root j ≠ 0 := by
  refine fun h ↦ hij 1 one_pos ?_
  rw [one_smul, root_rootPairingBaseChange, root_rootPairingBaseChange, ← map_neg,
    eq_neg_of_add_eq_zero_right h]

/-- The vector of the coroot space over `R` on which every root takes its height, relative to the
pinned base, as value. Its coordinates are the degrees of the fundamental weights. -/
noncomputable def heightVector [DivisionRing R] : Fin t.rank → R :=
  fun i ↦ (t.weightDegree ht (Pi.single i 1) : R)

/-- A coordinate of the height vector is the degree of a fundamental weight. -/
theorem heightVector_apply [DivisionRing R] (i : Fin t.rank) :
    t.heightVector ht R i = (t.weightDegree ht (Pi.single i 1) : R) :=
  (rfl)

variable [Field R]

/-- The value of a root on the height vector is its height relative to the pinned base. -/
theorem root'_rootPairingOver_heightVector [CharZero R] (γ : Fin t.numRoots) :
    (t.rootPairingOver ht R).root' γ (t.heightVector ht R) =
      ((t.rationalBase ht).height γ : R) := by
  have h : t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ) =
      ∑ i, ((t.simplyConnectedRootDatum ht).root γ i : ℚ) * t.weightDegree ht (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single ((t.simplyConnectedRootDatum ht).root γ), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← zsmul_eq_mul, ← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [weightDegree_root] at h
  have h' := congrArg (Rat.cast : ℚ → R) h
  rw [Rat.cast_intCast] at h'
  rw [h', RootPairing.root', toLinearMap_rootPairingBaseChange, dotProduct, Rat.cast_sum]
  simp [heightVector_apply, piAlgebraMap_apply]

variable [LinearOrder R] [IsStrictOrderedRing R] {t ht}

/-- A root is positive on the height vector exactly when it is positive for the pinned base. -/
theorem root'_rootPairingOver_heightVector_pos_iff {γ : Fin t.numRoots} :
    0 < (t.rootPairingOver ht R).root' γ (t.heightVector ht R) ↔
      γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  rw [root'_rootPairingOver_heightVector, ← t.weightDegree_root_pos_iff ht, weightDegree_root,
    Int.cast_pos, Int.cast_pos]

/-- A root is negative on the height vector exactly when it is negative for the pinned base. -/
theorem root'_rootPairingOver_heightVector_neg_iff {γ : Fin t.numRoots} :
    (t.rootPairingOver ht R).root' γ (t.heightVector ht R) < 0 ↔
      γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  rw [root'_rootPairingOver_heightVector, ← t.weightDegree_root_neg_iff ht, weightDegree_root,
    Int.cast_lt_zero, Int.cast_lt_zero]

end TauCeti.DynkinType
