/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# The word basis of a free algebra

Mathlib's free-monoid basis vector is the ordered product of the generators in its word.
This identity converts basis evaluations into ordered word products, for instance when
proving that word moments determine a linear functional on a free algebra.

The coefficient of a word `w` in `f` is `(FreeAlgebra.basisFreeMonoid R X).repr f w`. This file
computes the coefficients of a scalar and of a product `ι x * f`. Together these allow arguments
that compare coefficients letter by letter from the left.

## References

The coefficient lemmas are adapted from
`EnumerativeCombinatorics/Permutation/CDIndex/BetaDescent.lean` in
[AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0, by Colin Defant).
-/

public section

namespace TauCeti

/-- A free-monoid basis vector is the ordered product of the generators in its word. -/
@[simp]
theorem basisFreeMonoid_apply (R ι : Type*) [CommSemiring R] (w : FreeMonoid ι) :
    FreeAlgebra.basisFreeMonoid R ι w = (w.toList.map (FreeAlgebra.ι R)).prod := by
  simp [FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid,
    FreeMonoid.lift_apply]

variable {R X : Type*} [CommSemiring R]

/-- The constant term of a scalar is the scalar. -/
@[simp]
theorem basisFreeMonoid_repr_algebraMap_one (r : R) :
    (FreeAlgebra.basisFreeMonoid R X).repr (algebraMap R (FreeAlgebra R X) r) 1 = r := by
  simp [FreeAlgebra.basisFreeMonoid, MonoidAlgebra.coeff_single]

/-- A scalar has coefficient zero on every word with a first letter. -/
@[simp]
theorem basisFreeMonoid_repr_algebraMap_of_mul (r : R) (x : X) (w : FreeMonoid X) :
    (FreeAlgebra.basisFreeMonoid R X).repr (algebraMap R (FreeAlgebra R X) r)
      (FreeMonoid.of x * w) = 0 := by
  simp [FreeAlgebra.basisFreeMonoid, MonoidAlgebra.coeff_single]

end TauCeti

namespace FreeAlgebra

variable {R X : Type*} [CommSemiring R]

/-- Left multiplication by a generator prepends that letter to every word. -/
theorem basisFreeMonoid_repr_ι_mul (f : FreeAlgebra R X) (x : X) :
    (basisFreeMonoid R X).repr (ι R x * f) =
      ((basisFreeMonoid R X).repr f).mapDomain (FreeMonoid.of x * ·) := by
  have h : (basisFreeMonoid R X).repr.toLinearMap ∘ₗ LinearMap.mulLeft R (ι R x) =
      Finsupp.lmapDomain R R (FreeMonoid.of x * ·) ∘ₗ (basisFreeMonoid R X).repr.toLinearMap := by
    refine (basisFreeMonoid R X).ext fun w => ?_
    have hw : ι R x * basisFreeMonoid R X w = basisFreeMonoid R X (FreeMonoid.of x * w) := by
      simp
    simp [hw, -TauCeti.basisFreeMonoid_apply]
  exact LinearMap.congr_fun h f

/-- A left multiple of a generator has constant term zero. -/
@[simp]
theorem basisFreeMonoid_repr_ι_mul_one (f : FreeAlgebra R X) (x : X) :
    (basisFreeMonoid R X).repr (ι R x * f) 1 = 0 := by
  rw [basisFreeMonoid_repr_ι_mul]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

/-- The coefficient of `ι x * f` on a word with first letter `y` is that of `f` on the rest of the
word if `x = y`, and zero otherwise. -/
@[simp]
theorem basisFreeMonoid_repr_ι_mul_of_mul [DecidableEq X] (f : FreeAlgebra R X) (x y : X)
    (w : FreeMonoid X) :
    (basisFreeMonoid R X).repr (ι R x * f) (FreeMonoid.of y * w) =
      if x = y then (basisFreeMonoid R X).repr f w else 0 := by
  rw [basisFreeMonoid_repr_ι_mul]
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply_of_injective (mul_right_injective _) _ _
  · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨v, hv⟩
    exact h (List.cons.inj (congrArg FreeMonoid.toList hv)).1

end FreeAlgebra
