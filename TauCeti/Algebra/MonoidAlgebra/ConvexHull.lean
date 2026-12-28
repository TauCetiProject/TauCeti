/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import TauCeti.Analysis.Convex.Extreme

/-!
# The convex hull of the support of a product

Let `e` be an additive map from `M` to a vector space `E` over a linearly ordered field, and `f`
an element of the additive monoid algebra `R[M]`. The convex hull of the image under `e` of the
support of `f` is a polytope in `E`. For Laurent polynomials in the variables `σ`, with `M = σ →₀ ℤ`
and `E = σ → ℝ`, and for polynomials, with `M = σ →₀ ℕ`, it is the Newton polytope of `f`.

The polytope of `f g` lies in the Minkowski sum of the polytopes of `f` and `g`. If `e` is injective
and `R` has no zero divisors, the two are equal: at an extreme point of the sum, the coefficient of
`f g` is a single product of a coefficient of `f` and a coefficient of `g`.

## Main results

* `AddMonoidAlgebra.convexHull_image_support_mul_subset`: the inclusion, over every semiring.
* `AddMonoidAlgebra.coeff_mul_of_mem_extremePoints`: the coefficient of `f g` at an extreme point of
  the Minkowski sum.
* `AddMonoidAlgebra.convexHull_image_support_mul`: the equality, without zero divisors.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics
  and its Applications 77, Cambridge University Press, 2000, §1.10, Theorem 18 and Corollary 3,
  p. 89.
* B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>,
  `POLY/Irreducibility/NewtonPolytope.lean`, for the form with an injective additive map `e`.
-/

public section

open scoped Pointwise

namespace AddMonoidAlgebra

variable {𝕜 R M E F : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [Semiring R] [Add M] [FunLike F M E] [AddHomClass F M E]

/-- For an additive map `e`, the convex hull of the image of the support of `f g` lies in the
Minkowski sum of those of `f` and `g`. -/
theorem convexHull_image_support_mul_subset (e : F) (f g : R[M]) :
    convexHull 𝕜 (e '' ((f * g).coeff.support : Set M)) ⊆
      convexHull 𝕜 (e '' (f.coeff.support : Set M)) +
        convexHull 𝕜 (e '' (g.coeff.support : Set M)) := by
  classical
  rw [← convexHull_add, ← Set.image_add, ← Finset.coe_add]
  exact convexHull_mono (Set.image_mono (Finset.coe_subset.2 (support_coeff_mul_subset f g)))

/-- If `a` and `b` lie in the supports of `f` and `g`, and `e (a + b)` is an extreme point of the
Minkowski sum of the convex hulls of the images of the supports under the injective additive map
`e`, the coefficient of `f g` at `a + b` is the product of the coefficients of `f` at `a` and of `g`
at `b`. -/
theorem coeff_mul_of_mem_extremePoints {e : F} (he : Function.Injective e) {f g : R[M]} {a b : M}
    (ha : a ∈ f.coeff.support) (hb : b ∈ g.coeff.support)
    (h : e (a + b) ∈ (convexHull 𝕜 (e '' (f.coeff.support : Set M)) +
      convexHull 𝕜 (e '' (g.coeff.support : Set M))).extremePoints 𝕜) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  rw [map_add] at h
  have hmem {s : Finset M} {c : M} (hc : c ∈ s) : e c ∈ convexHull 𝕜 (e '' (s : Set M)) :=
    subset_convexHull 𝕜 _ (Set.mem_image_of_mem e hc)
  refine coeff_mul_add_of_uniqueAdd fun c d hc hd hcd ↦ ?_
  obtain ⟨h₁, h₂⟩ := TauCeti.eq_and_eq_of_add_eq_of_mem_extremePoints_add (hmem ha) (hmem hb)
    (hmem hc) (hmem hd) h (by rw [← map_add, ← map_add, hcd])
  exact ⟨he h₁, he h₂⟩

/-- For an injective additive map `e` and coefficients without zero divisors, the convex hull of the
image of the support of `f g` is the Minkowski sum of those of `f` and `g`. -/
theorem convexHull_image_support_mul [NoZeroDivisors R] {e : F} (he : Function.Injective e)
    (f g : R[M]) :
    convexHull 𝕜 (e '' ((f * g).coeff.support : Set M)) =
      convexHull 𝕜 (e '' (f.coeff.support : Set M)) +
        convexHull 𝕜 (e '' (g.coeff.support : Set M)) := by
  refine (convexHull_image_support_mul_subset e f g).antisymm ?_
  -- The sum is the convex hull of its extreme points. Each of them is `e (a + b)` with `a` and `b`
  -- in the supports, and the coefficient of `f g` at `a + b` is `f_a g_b ≠ 0`.
  rw [← convexHull_add, ← ((f.coeff.support.finite_toSet.image e).add
    (g.coeff.support.finite_toSet.image e)).convexHull_extremePoints_convexHull]
  refine convexHull_mono fun v hv ↦ ?_
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := extremePoints_convexHull_subset hv
  rw [convexHull_add] at hv
  beta_reduce at hv ⊢
  rw [← map_add e] at hv ⊢
  refine Set.mem_image_of_mem e (Finsupp.mem_support_iff.2 ?_)
  rw [coeff_mul_of_mem_extremePoints he ha hb hv]
  exact mul_ne_zero (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb)

end AddMonoidAlgebra
