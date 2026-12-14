/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Bracket
public import TauCeti.Algebra.Vertex.Truncation

/-!
# Nested finite sums for the mode bracket

Nested and iterated generator brackets expand into double finite OPE sums
with a common cutoff.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [CommRing 𝕜] [BinomialRing 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The left-nested generator bracket as a genuinely finite pair sum. -/
theorem bracket_generator_nested_eq_sum (A : FormalVertexAxioms 𝕜 V)
    (a b c : V) (m k l : ℤ) {N : ℕ}
    (hbc : ∀ j : ℕ, N ≤ j → ((A.field b)[[(j : ℤ)]]) c = 0)
    (habc : ∀ i j : ℕ, N ≤ i →
      ((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c) = 0) :
    bracket A (generator A a m) (bracket A (generator A b k) (generator A c l)) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (Ring.choose (m : 𝕜) i * Ring.choose (k : 𝕜) j) •
          generator A (((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c))
            (m + k + l - i - j) := by
  rw [bracket_generator_eq_sum A b c k l hbc, map_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, bracket_generator_eq_sum A a (((A.field b)[[(j : ℤ)]]) c)
    m (k + l - j) (fun i hi ↦ habc i j hi), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- Flatten the nested loop index to the common total-depth index of the pair sum.
  -- These rewrites do not reassociate integer subtraction, so give that equality explicitly.
  rw [smul_smul, mul_comm, show m + (k + l - (j : ℤ)) - i =
    m + k + l - i - j by ring]

/-- The bracket of an inner product with a third generator as a finite pair sum. -/
theorem bracket_generator_iterated_eq_sum (A : FormalVertexAxioms 𝕜 V)
    (a b c : V) (m k l : ℤ) {N : ℕ}
    (hab : ∀ t : ℕ, N ≤ t → ((A.field a)[[(t : ℤ)]]) b = 0)
    (habc : ∀ t p : ℕ, N ≤ p →
      ((A.field (((A.field a)[[(t : ℤ)]]) b))[[(p : ℤ)]]) c = 0) :
    bracket A (bracket A (generator A a m) (generator A b k)) (generator A c l) =
      ∑ t ∈ Finset.range N, ∑ p ∈ Finset.range N,
        (Ring.choose (m : 𝕜) t * Ring.choose ((m + k - t : ℤ) : 𝕜) p) •
          generator A (((A.field (((A.field a)[[(t : ℤ)]]) b))[[(p : ℤ)]]) c)
            (m + k + l - t - p) := by
  rw [bracket_generator_eq_sum A a b m k hab, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply,
    bracket_generator_eq_sum A (((A.field a)[[(t : ℤ)]]) b) c (m + k - t) l
      (fun p hp ↦ habc t p hp), Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    -- Move the iterated loop index to the same total-depth form used in the statement.
    -- This explicit arithmetic equality aligns the generator after smul_smul.
    rw [smul_smul, show m + k - (t : ℤ) + l - p = m + k + l - t - p by ring]

end TauCeti.FormalVertexAxioms.ModeQuotient
