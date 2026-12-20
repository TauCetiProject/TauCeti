/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.NewtonPolytope
import TauCeti.Algebra.MonoidAlgebra.ConvexHull

/-!
# The Newton polytope of a Laurent polynomial

A Laurent polynomial in the variables `σ` is an element of `AddMonoidAlgebra R (σ →₀ ℤ)`. Its
exponents are points of `σ → ℝ` (`TauCeti.LaurentRing.latticePoint`), and its **Newton polytope**
is their convex hull (`AddMonoidAlgebra.newtonPolytope`).

This set does not contain the origin in general. The Newton polytope at the origin,
`TauCeti.LaurentRing.newtonPolytope`, is the convex hull of the origin and of the exponents
(`AddMonoidAlgebra.convexHull_insert_zero_newtonPolytope`). Ostrowski's theorem
(`AddMonoidAlgebra.newtonPolytope_mul`), that the polytope of `f g` is the Minkowski sum of those of
`f` and `g` if the coefficients have no zero divisors, fails for the polytope at the origin: for
`x * x⁻¹ = 1` the two segments `[0, 1]` and `[-1, 0]` have the sum `[-1, 1]`.

## Main definitions

* `AddMonoidAlgebra.newtonPolytope f`: the convex hull of the exponents of `f`.

## Main results

* `AddMonoidAlgebra.newtonPolytope_subset_iff`: a convex set contains the Newton polytope of `f`
  exactly when it contains every exponent of `f`.
* `AddMonoidAlgebra.newtonPolytope_eq_empty_iff`: the Newton polytope is empty exactly for `f = 0`.
* `AddMonoidAlgebra.newtonPolytope_single`: the Newton polytope of a monomial is a point.
* `AddMonoidAlgebra.newtonPolytope_mul_subset`: `New(f g) ⊆ New(f) + New(g)`.
* `AddMonoidAlgebra.newtonPolytope_mul`: `New(f g) = New(f) + New(g)`, without zero divisors.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics
  and its Applications 77, Cambridge University Press, 2000, §1.10, Definition 9, p. 88, and
  Theorem 18, p. 89.
* B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>,
  `POLY/Irreducibility/NewtonPolytope.lean`.
-/

public section

open TauCeti.LaurentRing (latticePoint latticePoint_injective)
open scoped Pointwise

namespace AddMonoidAlgebra

variable {R σ : Type*} [Semiring R]

/-- The Newton polytope of a Laurent polynomial `f` in the variables `σ`: the convex hull in
`σ → ℝ` of the exponents of the monomials of `f` with nonzero coefficient. The origin is not
adjoined, in contrast to `TauCeti.LaurentRing.newtonPolytope`. -/
noncomputable def newtonPolytope (f : R[σ →₀ ℤ]) : Set (σ → ℝ) :=
  convexHull ℝ (latticePoint '' (f.coeff.support : Set (σ →₀ ℤ)))

/-- Unfolds `AddMonoidAlgebra.newtonPolytope` to the convex hull of the exponents. -/
theorem newtonPolytope_def (f : R[σ →₀ ℤ]) :
    newtonPolytope f = convexHull ℝ (latticePoint '' (f.coeff.support : Set (σ →₀ ℤ))) :=
  (rfl)

/-- The Newton polytope is convex. -/
theorem convex_newtonPolytope (f : R[σ →₀ ℤ]) : Convex ℝ (newtonPolytope f) := by
  rw [newtonPolytope_def]
  exact convex_convexHull ℝ _

/-- A convex set contains the Newton polytope of `f` exactly when it contains every exponent of
`f`. -/
theorem newtonPolytope_subset_iff {f : R[σ →₀ ℤ]} {C : Set (σ → ℝ)} (hC : Convex ℝ C) :
    newtonPolytope f ⊆ C ↔ ∀ m ∈ f.coeff.support, latticePoint m ∈ C := by
  simp [newtonPolytope_def, hC.convexHull_subset_iff, Set.subset_def]

/-- Every exponent of `f` lies in its Newton polytope. -/
theorem latticePoint_mem_newtonPolytope {f : R[σ →₀ ℤ]} {m : σ →₀ ℤ} (hm : m ∈ f.coeff.support) :
    latticePoint m ∈ newtonPolytope f :=
  (newtonPolytope_subset_iff (convex_newtonPolytope f)).1 subset_rfl m hm

/-- The convex hull of the origin and of the Newton polytope is the Newton polytope at the
origin. -/
theorem convexHull_insert_zero_newtonPolytope (f : R[σ →₀ ℤ]) :
    convexHull ℝ (insert 0 (newtonPolytope f)) = TauCeti.LaurentRing.newtonPolytope f := by
  rw [newtonPolytope_def, TauCeti.LaurentRing.newtonPolytope_def, Set.insert_eq, Set.insert_eq]
  exact (convexHull ℝ).closure_sup_closure_right _ _

/-- The Newton polytope of `0` is empty. -/
@[simp]
theorem newtonPolytope_zero : newtonPolytope (0 : R[σ →₀ ℤ]) = ∅ := by
  simp [newtonPolytope_def]

/-- The Newton polytope of `f` is empty exactly when `f = 0`. -/
@[simp]
theorem newtonPolytope_eq_empty_iff {f : R[σ →₀ ℤ]} : newtonPolytope f = ∅ ↔ f = 0 := by
  simp [newtonPolytope_def]

/-- The Newton polytope of `f` is nonempty exactly when `f ≠ 0`. -/
@[simp]
theorem newtonPolytope_nonempty_iff {f : R[σ →₀ ℤ]} : (newtonPolytope f).Nonempty ↔ f ≠ 0 := by
  rw [← Set.ne_empty_iff_nonempty, Ne, newtonPolytope_eq_empty_iff]

/-- The Newton polytope of a monomial `r x^m` with `r ≠ 0` is the point `m`. -/
theorem newtonPolytope_single {m : σ →₀ ℤ} {r : R} (hr : r ≠ 0) :
    newtonPolytope (single m r) = {latticePoint m} := by
  rw [newtonPolytope_def, coeff_single, Finsupp.support_single _ hr, Finset.coe_singleton,
    Set.image_singleton, convexHull_singleton]

/-- The Newton polytope of `1` over a nontrivial semiring is the origin. -/
@[simp]
theorem newtonPolytope_one [Nontrivial R] : newtonPolytope (1 : R[σ →₀ ℤ]) = {0} := by
  rw [one_def, newtonPolytope_single one_ne_zero, map_zero]

/-- The Newton polytope of a product of Laurent polynomials lies in the Minkowski sum of the Newton
polytopes, over any semiring. -/
theorem newtonPolytope_mul_subset (f g : R[σ →₀ ℤ]) :
    newtonPolytope (f * g) ⊆ newtonPolytope f + newtonPolytope g := by
  simpa only [newtonPolytope_def] using convexHull_image_support_mul_subset latticePoint f g

/-- **Ostrowski's theorem for Laurent polynomials** (Schinzel, §1.10, Theorem 18, p. 89): over a
semiring without zero divisors, the Newton polytope of a product is the Minkowski sum of the Newton
polytopes. -/
@[simp]
theorem newtonPolytope_mul [NoZeroDivisors R] (f g : R[σ →₀ ℤ]) :
    newtonPolytope (f * g) = newtonPolytope f + newtonPolytope g := by
  simpa only [newtonPolytope_def] using convexHull_image_support_mul latticePoint_injective f g

end AddMonoidAlgebra
