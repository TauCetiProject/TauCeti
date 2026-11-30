/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.NonBased
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.Standard

/-!
# Surjective-Frobenius criteria for standard and based endomorphisms

When `iterateFrobenius A p k` is surjective (without requiring a global `PerfectRing A p` instance),
`D.frobenius p k A` is based (`ChevalleyDatum.isBased_frobenius_of_surjective`) and
`D.weylFrobenius i p k A` is standard (`ChevalleyDatum.isStandard_weylFrobenius_of_surjective`).

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.isBased_frobenius_of_surjective`: Frobenius is based whenever
  `iterateFrobenius A p k` is surjective.
* `TauCeti.DynkinType.ChevalleyDatum.isStandard_frobenius_of_surjective`: Frobenius is standard
  whenever `iterateFrobenius A p k` is surjective.
* `TauCeti.DynkinType.ChevalleyDatum.isStandard_weylFrobenius_of_surjective`: `D.weylFrobenius` is
  standard whenever `iterateFrobenius A p k` is surjective.

## References

* R. Steinberg, *Endomorphisms of Linear Algebraic Groups*, Mem. Amer. Math. Soc. **80** (1968),
  §§10–11.
* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 10.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*,
  §§1.15–1.17.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (A : Type v) [CommRing A]

private theorem map_range_rootSubgroupPoints_frobenius_of_surjective (p k : ℕ) [ExpChar A p]
    (hsurj : Function.Surjective (iterateFrobenius A p k)) (α : Fin t.numRoots) :
    (D.rootSubgroupPoints α A).range.map (D.frobenius p k A) =
      (D.rootSubgroupPoints α A).range :=
  D.map_range_rootSubgroupPoints_of_comp_eq (f := (iterateFrobenius A p k).toAddMonoidHom)
    hsurj (D.frobenius_rootSubgroupPoints p k A α)

/-- Frobenius is a based endomorphism whenever the iterated Frobenius on `A` is surjective. -/
theorem isBased_frobenius_of_surjective (p k : ℕ) [ExpChar A p]
    (hsurj : Function.Surjective (iterateFrobenius A p k)) :
    D.IsBased (D.frobenius p k A) :=
  (D.isBased_def _).mpr
    ⟨(D.isStandard_def _).mpr
      ⟨⟨(p ^ k : ℕ) • 1, fun _ _ h => nsmul_right_injective (pow_ne_zero k (expChar_ne_zero A p))
          (by simpa only [LinearMap.smul_apply, one_apply_eq_self] using h),
          D.isCharacterMap_frobenius p k A⟩,
        fun α => ⟨α, D.map_range_rootSubgroupPoints_frobenius_of_surjective A p k hsurj α⟩⟩,
      fun α hα => ⟨α, hα, D.map_range_rootSubgroupPoints_frobenius_of_surjective A p k hsurj α⟩⟩

/-- Frobenius is a standard endomorphism whenever the iterated Frobenius on `A` is surjective. -/
theorem isStandard_frobenius_of_surjective (p k : ℕ) [ExpChar A p]
    (hsurj : Function.Surjective (iterateFrobenius A p k)) :
    D.IsStandard (D.frobenius p k A) :=
  (D.isBased_frobenius_of_surjective A p k hsurj).isStandard

/-- `D.weylFrobenius i p k A` is standard whenever `iterateFrobenius A p k` is surjective. -/
theorem isStandard_weylFrobenius_of_surjective (i : Fin t.rank) (p k : ℕ) [ExpChar A p]
    (hsurj : Function.Surjective (iterateFrobenius A p k)) :
    D.IsStandard (D.weylFrobenius i p k A) := by
  rw [D.weylFrobenius_def i p k A]
  exact (D.isStandard_conj_weylElement i A).comp
    (D.isStandard_frobenius_of_surjective A p k hsurj)

end TauCeti.DynkinType.ChevalleyDatum
