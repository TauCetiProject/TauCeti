/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.CuntzFamily
public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Map

/-!
# Cuntz families on Hilbert direct sums

Let `E` be a Hilbert C⋆-module over `A` and `κ` an index set. A bijection `e : ι × κ ≃ κ` with `ι`
finite splits `κ` into the pieces `e ({i} × κ)`, each in bijection with `κ`. Extension by zero along
`k ↦ e (i, k)` then gives a Cuntz family `(S i)` of adjointable isometries of the Hilbert direct sum
of `κ` copies of `E`. For `ι = Fin 2`, `κ = ℕ` and `e (i, n) = 2 * n + i` these are the two
isometries of `ℓ²(ℕ, E)` onto the even and the odd coordinates.

## Main declarations

* `TauCeti.hilbertSum.isCuntzFamily_extendByZero`: the Cuntz family attached to `e : ι × κ ≃ κ`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Section 15.6.
-/

public section

namespace TauCeti.hilbertSum

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  {ι κ : Type*} [Fintype ι]

/-- A bijection `e : ι × κ ≃ κ` with `ι` finite defines a Cuntz family of adjointable operators on
the Hilbert direct sum of `κ` copies of `E`: the `i`-th isometry puts the `k`-th coordinate in the
coordinate `e (i, k)` and `0` in the coordinates which are not of this form. -/
theorem isCuntzFamily_extendByZero (e : ι × κ ≃ κ) :
    IsCuntzFamily (D := AdjointableMap A (hilbertSum A fun _ : κ ↦ E) (hilbertSum A fun _ : κ ↦ E))
      fun i ↦ extendByZero A (fun _ ↦ E) (e.injective.comp (Prod.mk_right_injective i)) where
  star_mul_self i := by
    rw [AdjointableMap.star_eq_adjoint, AdjointableMap.mul_def,
      adjoint_extendByZero_comp_extendByZero, AdjointableMap.one_def]
  star_mul_of_ne {i j} h := by
    rw [AdjointableMap.star_eq_adjoint, AdjointableMap.mul_def]
    refine adjoint_extendByZero_comp_extendByZero_of_disjoint _ _ ?_
    rw [Set.disjoint_range_iff]
    exact fun k l hkl ↦ h (congrArg Prod.fst (e.injective hkl))
  sum_mul_star := by
    ext y k
    obtain ⟨⟨j, l⟩, rfl⟩ := e.surjective k
    simp only [AdjointableMap.star_eq_adjoint, AdjointableMap.mul_def]
    -- Only the `j`-th summand has a nonzero coordinate at `e (j, l)`.
    suffices ∑ i, extendByZero A (fun _ ↦ E) (e.injective.comp (Prod.mk_right_injective i))
        ((extendByZero A (fun _ ↦ E) (e.injective.comp (Prod.mk_right_injective i))).adjoint y)
          (e (j, l)) = y (e (j, l)) by simpa using this
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp)).trans ?_
    · refine extendByZero_apply_of_notMem_range _ _ ?_
      rintro ⟨k, hk⟩
      exact hij (congrArg Prod.fst (e.injective hk))
    · exact (extendByZero_apply (e.injective.comp (Prod.mk_right_injective j)) _ l).trans (by simp)

end TauCeti.hilbertSum
