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
computes the coefficients of a product of generators, of a scalar and of a product `ι x * f`. The
last two allow arguments that compare coefficients letter by letter from the left. The file also
shows that extending the scalars of a polynomial applies the scalar map to its coefficients, and
that the value of a polynomial lies in every subalgebra that contains the values of the letters of
its words.

## References

The lemmas on the coefficients of a scalar and of a product `ι x * f` are adapted from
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

/-- An ordered product of generators has coefficient one on its own word and zero on the others. -/
@[simp]
theorem _root_.List.basisFreeMonoid_repr_prod_map_ι (w : List X) :
    (basisFreeMonoid R X).repr (w.map (ι R)).prod = Finsupp.single (.ofList w) 1 := by
  rw [← (basisFreeMonoid R X).repr_self, TauCeti.basisFreeMonoid_apply, FreeMonoid.toList_ofList]

/-- The product `ι x * f` has constant term zero. -/
@[simp]
theorem basisFreeMonoid_repr_ι_mul_one (f : FreeAlgebra R X) (x : X) :
    (basisFreeMonoid R X).repr (ι R x * f) 1 = 0 := by
  simp [basisFreeMonoid, equivMonoidAlgebraFreeMonoid]

/-- The coefficient of `ι x * f` on a word with first letter `y` is that of `f` on the rest of the
word if `x = y`, and zero otherwise. -/
@[simp]
theorem basisFreeMonoid_repr_ι_mul_of_mul [DecidableEq X] (f : FreeAlgebra R X) (x y : X)
    (w : FreeMonoid X) :
    (basisFreeMonoid R X).repr (ι R x * f) (FreeMonoid.of y * w) =
      if x = y then (basisFreeMonoid R X).repr f w else 0 := by
  split_ifs with h
  · subst h
    simp [basisFreeMonoid, equivMonoidAlgebraFreeMonoid]
  · have hne (v : FreeMonoid X) : FreeMonoid.of x * v ≠ FreeMonoid.of y * w := fun hv => by
      have hv' := congrArg FreeMonoid.toList hv
      simp only [FreeMonoid.toList_of_mul, List.cons.injEq] at hv'
      exact h hv'.1
    simp [basisFreeMonoid, equivMonoidAlgebraFreeMonoid, hne]

/-- Extending the scalars of a noncommutative polynomial applies the scalar map to its
coefficients. -/
@[simp]
theorem basisFreeMonoid_repr_lift_ι {S : Type*} [CommSemiring S] [Algebra R S]
    (f : FreeAlgebra R X) (w : FreeMonoid X) :
    (basisFreeMonoid S X).repr (lift R (ι S) f) w =
      algebraMap R S ((basisFreeMonoid R X).repr f w) := by
  have h : (equivMonoidAlgebraFreeMonoid.toAlgHom.restrictScalars R).comp (lift R (ι S)) =
      (MonoidAlgebra.mapAlgHom (FreeMonoid X) (Algebra.ofId R S)).comp
        equivMonoidAlgebraFreeMonoid.toAlgHom := by
    ext
    simp [equivMonoidAlgebraFreeMonoid]
  simpa [basisFreeMonoid] using congr(($h f).coeff w)

/-- The value of a noncommutative polynomial at a family `F` lies in every subalgebra that contains
`F x` for all letters `x` of the words with nonzero coefficient. -/
theorem lift_mem {A : Type*} [Semiring A] [Algebra R A] (f : FreeAlgebra R X)
    {S : Subalgebra R A} {F : X → A}
    (h : ∀ w, (basisFreeMonoid R X).repr f w ≠ 0 → ∀ x ∈ w.toList, F x ∈ S) :
    lift R F f ∈ S := by
  rw [← (basisFreeMonoid R X).linearCombination_repr f, Finsupp.linearCombination_apply,
    map_finsuppSum]
  refine AddSubmonoidClass.finsuppSum_mem _ _ _ fun w hw => ?_
  simpa [map_list_prod] using S.smul_mem (list_prod_mem (List.forall_mem_map.2 (h w hw))) _

end FreeAlgebra
