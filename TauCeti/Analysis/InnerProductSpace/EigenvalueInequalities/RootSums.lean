/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.WeylMajorant
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.Triangularization
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic

/-!
# Weyl's inequalities for sums over characteristic roots

A selection of eigenvalues with algebraic multiplicity is a submultiset of the roots of the
characteristic polynomial. We bound sums over such selections directly, without choosing an
enumeration or sorting the roots. Schur triangularization realizes the selection on an invariant
subspace. Weyl's inequality there and the singular value bound for restrictions give the result.

* `LinearMap.sum_comp_norm_le_of_le_roots_charpoly` gives the increasing, convex-after-exponential
  form of Weyl's inequalities for a selection of roots.
* `LinearMap.sum_norm_rpow_le_of_le_roots_charpoly` bounds their power sums for all real
  exponents `p ≥ 0`, including the range `0 < p < 1`.
* `LinearMap.norm_trace_pow_le_sum_singularValues_pow` bounds the trace of each power using
  the singular values of the original operator.

## References

* R. Bhatia, *Matrix Analysis*, Springer (1997), (II.24) and (II.25), p. 43.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press
  (1991), Theorem 3.3.13, pp. 175–176.
-/

public section

open Module

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (T : E →ₗ[ℂ] E)

/-- For any selection of `k` characteristic roots, the sum of `φ` on their moduli is bounded by
the sum of `φ` on the largest `k` singular values, provided `φ` is increasing on the nonnegative
axis and `φ ∘ exp` is convex. No continuity at zero is required. -/
theorem sum_comp_norm_le_of_le_roots_charpoly {s : Multiset ℂ} (hs : s ≤ T.charpoly.roots)
    {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Set.Ici 0)) (hc : ConvexOn ℝ Set.univ (φ ∘ Real.exp)) :
    (s.map fun z ↦ φ ‖z‖).sum ≤ ∑ i ∈ Finset.range s.card, φ (T.singularValues i) := by
  obtain ⟨V, hV, hdim, hroots⟩ := T.exists_invariant_finrank_eq_roots_charpoly_restrict hs
  have hmap := (T.restrict hV).map_norm_roots_charpoly
  rw [hroots, hdim] at hmap
  calc
    _ = ∑ i ∈ Finset.range s.card, φ ((T.restrict hV).eigenvalueModuli i) := by
      simpa only [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum,
        Finset.range_val] using congrArg (fun t ↦ (Multiset.map φ t).sum) hmap
    _ ≤ _ := ((T.restrict hV).sum_comp_eigenvalueModuli_le hφ hc s.card).trans <|
      Finset.sum_le_sum fun i _ ↦ hφ ((T.restrict hV).singularValues_nonneg i)
        (T.singularValues_nonneg i) (T.singularValues_restrict_le hV i)

/-- **Weyl's power sum inequality** for any submultiset of the characteristic roots.
At exponent zero each selected root contributes one, including zero roots. -/
theorem sum_norm_rpow_le_of_le_roots_charpoly {s : Multiset ℂ} (hs : s ≤ T.charpoly.roots)
    {p : ℝ} (hp : 0 ≤ p) :
    (s.map fun z ↦ ‖z‖ ^ p).sum ≤ ∑ i ∈ Finset.range s.card, T.singularValues i ^ p := by
  refine T.sum_comp_norm_le_of_le_roots_charpoly hs
    (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hp) ?_
  refine (convexOn_exp.comp_linearMap (p • LinearMap.id : ℝ →ₗ[ℝ] ℝ)).congr fun x _ ↦ ?_
  simp [mul_comm p, Real.exp_mul]

/-- The absolute trace of the `m`-th power is bounded by the sum of the `m`-th powers of the
singular values. For `m = 1` this bounds the absolute trace by the nuclear norm. -/
theorem norm_trace_pow_le_sum_singularValues_pow (m : ℕ) :
    ‖trace ℂ E (T ^ m)‖ ≤ ∑ i ∈ Finset.range (finrank ℂ E), T.singularValues i ^ m := by
  have hroots : (T ^ m).charpoly.roots = T.charpoly.roots.map (· ^ m) := by
    simpa [Polynomial.aroots_def] using T.aroots_charpoly_pow (S := ℂ) (IsAlgClosed.splits _) m
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _), hroots]
  refine (norm_multiset_sum_le _).trans ?_
  simpa only [Multiset.map_map, Function.comp_def, norm_pow, Real.rpow_natCast,
    IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree] using
    T.sum_norm_rpow_le_of_le_roots_charpoly le_rfl (Nat.cast_nonneg (α := ℝ) m)

end LinearMap
