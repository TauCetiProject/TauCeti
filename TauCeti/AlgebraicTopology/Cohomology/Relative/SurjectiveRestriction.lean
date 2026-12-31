/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

/-!
# Pairs with surjective restriction on cohomology

If restriction from a space `X` to a subspace `A` is surjective on cohomology in the degrees `n - 1`
and `n`, the long exact sequence of the pair `(X, A)` splits in degree `n` into the short exact
sequence `0 → Hⁿ(X, A) → Hⁿ(X) → Hⁿ(A) → 0`
(`TopPair.shortExact_singularCohomology_of_surjective`). This is the companion of
`TopPair.shortExact_singularCohomology_of_injective`, whose hypothesis is on `Hⁿ(X, A) → Hⁿ(X)`.

Over a field, restriction is surjective on cohomology exactly when the push-forward along the
inclusion is injective on homology (`TopCat.surjective_singularCohomologyMap_iff`, for arbitrary
continuous maps), because the universal coefficient theorem identifies one with the transpose of
the other.

## Main results

* `TopPair.shortExact_singularCohomology_of_surjective`: the long exact sequence of a pair splits
  where restriction to the subspace is surjective.
* `TopCat.surjective_singularCohomologyMap_iff`: over a field, `f^*` is surjective if and only if
  `f_*` is injective.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1.
-/

public section

open AlgebraicTopology CategoryTheory Limits Module

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (P : TopPair.{w}) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **Splitting the long exact sequence of a pair by surjective restriction.** If restriction from
the ambient space of `P = (X, A)` to the subspace is surjective on cohomology in degree `n`, and in
degree `n - 1` when `n` is positive, then `0 → Hⁿ(X, A) → Hⁿ(X) → Hⁿ(A) → 0` is exact. -/
theorem shortExact_singularCohomology_of_surjective {n : ℕ}
    (h : Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map n))
    (h' : ∀ m, m + 1 = n →
      Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map m)) :
    (ShortComplex.mk (P.singularCohomologyπ R k M n) (TopCat.singularCohomologyMap P.map n)
      (P.singularCohomologyπ_comp_singularCohomologyMap R k M n)).ShortExact := by
  have hmono : Mono (P.singularCohomologyπ R k M n) := by
    cases n with
    | zero => infer_instance
    | succ m =>
      have := (ModuleCat.epi_iff_surjective _).2 (h' m rfl)
      -- The connecting morphism vanishes, since it is preceded by a surjective map to zero.
      exact (P.singularCohomology_exact_relative R k M m (m + 1)).mono_g
        (zero_of_epi_comp _ (P.singularCohomologyMap_comp_singularCohomologyδ R k M m (m + 1)))
  exact { exact := P.singularCohomology_exact_space R k M n
          mono_f := hmono
          epi_g := (ModuleCat.epi_iff_surjective _).2 h }

end TopPair

namespace TopCat

variable {k : Type w} [Field k] {X Y : TopCat.{w}}

/-- **Over a field, a map is surjective on cohomology exactly when it is injective on homology**:
for a continuous map `f : X ⟶ Y`, the pull-back `Hⁿ(Y; k) ⟶ Hⁿ(X; k)` is the transpose of the
push-forward `Hₙ(X; k) ⟶ Hₙ(Y; k)`. -/
theorem surjective_singularCohomologyMap_iff (f : X ⟶ Y) (n : ℕ) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) f n) ↔
      Function.Injective
        (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map f) := by
  have h : X.singularCohomologyDualEquiv n ∘ TopCat.singularCohomologyMap (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k) f n = Dual.transpose (((singularHomologyFunctor
        (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map f).hom ∘ Y.singularCohomologyDualEquiv n :=
    funext (singularCohomologyDualEquiv_singularCohomologyMap f n)
  rw [← EquivLike.comp_surjective _ (X.singularCohomologyDualEquiv n), h,
    EquivLike.surjective_comp]
  exact LinearMap.dualMap_surjective_iff

end TopCat
