/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.Morse.Inequalities

/-!
# The coefficientwise Morse polynomial identity

For a Morse function on a compact boundaryless manifold, a single polynomial `Q : ℕ[X]`
expresses the strong Morse inequalities in every degree, including degrees above the dimension:

`cⱼ = bⱼ + coeff ((1 + X) * Q) j`.

Since the critical counts and the Betti numbers both vanish above the dimension `m` of the
manifold, `Q` has degree below `m`; for `m = 0` this says `Q = 0`.

Here `cⱼ` is the extended-natural count of critical points of index `j` and `bⱼ` is the
rank of native singular homology. In particular the identity itself asserts that each
critical count is finite. Finiteness of the homology is supplied by
`TauCeti.IsMorse.finite_singularHomology`; no infinite-dimensional homology is assigned a finite
Betti number in applying the identity.

`TauCeti.IsMorse.exists_criticalCount_mul_eq_finrank_add_coeff` allows coefficients in any
finite module over a noetherian ring with rank–nullity, such as `ℤ` or a division ring.
`TauCeti.morse_inequalities` uses the ring itself as coefficients, so that the left side is the
critical count without a factor.

The polynomial `Q` is determined by the identity, since `1 + X` is not a zero divisor
(`TauCeti.forall_criticalCount_eq_bettiNumber_add_coeff_iff`). So in examples where the critical
counts and the Betti numbers are known, `Q` can be computed: it is `0` for the height function on a
sphere, and `X` for the moment function on `ℝP²` over `ℚ` (see
`TauCeti.Geometry.Manifold.Morse.Perfect`).

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, Section 5.
-/

public section

open Module Polynomial
open scoped ContDiff Manifold

universe u

namespace TauCeti

/-- **The Morse polynomial is unique.** If the Morse polynomial identity
`cⱼ = bⱼ + coeff ((1 + X) * Q₀) j` holds in every degree, then it holds for `Q` exactly when
`Q = Q₀`, since `1 + X` is not a zero divisor. So computing the critical counts and the Betti
numbers of one example determines its polynomial `Q`. -/
theorem forall_criticalCount_eq_bettiNumber_add_coeff_iff {E H : Type*} {M : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {k : Type u} [Ring k] {Q Q₀ : ℕ[X]}
    (h₀ : ∀ j : ℕ, criticalCount I f j =
      ((bettiNumber k M j + ((1 + X) * Q₀).coeff j : ℕ) : ℕ∞)) :
    (∀ j : ℕ, criticalCount I f j = ((bettiNumber k M j + ((1 + X) * Q).coeff j : ℕ) : ℕ∞)) ↔
      Q = Q₀ := by
  refine ⟨fun h ↦ mul_left_cancel₀ (a := 1 + X) (fun h1 ↦ by simpa using congrArg (·.coeff 0) h1)
    ?_, fun h ↦ h ▸ h₀⟩
  ext j
  exact Nat.add_left_cancel (Nat.cast_injective ((h j).symm.trans (h₀ j)))

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}
  {k : Type u} [Ring k] [IsNoetherianRing k] [HasRankNullity.{u} k]

/-- **The coefficientwise Morse polynomial identity with module coefficients.** There is one
polynomial `Q` with natural coefficients such that, in every degree, the critical count times
`rank V` is the rank of singular homology plus the coefficient of `(1 + X) * Q`, and `Q` has
degree below `dim M`. The equality is in `ℕ∞`, retaining the original critical counts rather than
their `toNat` values.
-/
theorem IsMorse.exists_criticalCount_mul_eq_finrank_add_coeff (hf : IsMorse I f)
    (V : ModuleCat.{u} k) [Module.Finite k V] :
    ∃ Q : ℕ[X], (∀ j : ℕ,
      criticalCount I f j * (finrank k V : ℕ∞) =
        ((finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) j).obj V).obj
          (TopCat.of M)) + ((1 + X) * Q).coeff j : ℕ) : ℕ∞)) ∧
      Q.degree < finrank ℝ E := by
  classical
  obtain ⟨Q, hQ, -, hdeg⟩ := hf.exists_sum_range_monomial_eq_add_mul V (n := finrank ℝ E) le_rfl
  -- Both coefficient sequences vanish above the dimension; the same Q therefore works
  -- without a truncation or a degree hypothesis on j.
  have hcount (j : ℕ) : (criticalCount I f j).toNat * finrank k V =
      (∑ i ∈ Finset.range (finrank ℝ E + 1),
        monomial i ((criticalCount I f i).toNat * finrank k V)).coeff j := by
    by_cases hj : j < finrank ℝ E + 1
    · simp [Finsupp.single_apply, Finset.mem_range, hj]
    · rw [criticalCount_eq_zero_of_finrank_lt (by omega)]
      simp [Finsupp.single_apply, Finset.mem_range, hj]
  have hbetti (j : ℕ) :
      (∑ i ∈ Finset.range (finrank ℝ E + 1), monomial i
        (finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj V).obj
          (TopCat.of M)))).coeff j =
      finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) j).obj V).obj
        (TopCat.of M)) := by
    by_cases hj : j < finrank ℝ E + 1
    · simp [Finsupp.single_apply, Finset.mem_range, hj]
    · simp [Finsupp.single_apply, Finset.mem_range, hj,
        hf.finrank_singularHomology_eq_zero_of_finrank_lt V (by omega : finrank ℝ E < j)]
  refine ⟨Q, fun j ↦ ?_, (degree_lt_iff_coeff_zero Q _).2 hdeg⟩
  have hj := hcount j
  rw [hQ, coeff_add, hbetti] at hj
  -- Compact Morse critical sets are finite, so casting back recovers the actual counts.
  have hcast := congrArg (fun n : ℕ ↦ (n : ℕ∞)) hj
  simpa only [Nat.cast_mul, ENat.natCast_toNat (hf.criticalCount_ne_top j)] using hcast

/-- **The strong Morse inequalities in polynomial form.** For a Morse function on a compact
boundaryless manifold and coefficients in a noetherian ring with rank–nullity, such as `ℤ` or a
division ring, the extended-natural number of index-`j` critical points equals the `j`-th
singular Betti number (the rank of singular homology) plus the `j`-th coefficient of
`(1 + X) * Q`, for one polynomial `Q : ℕ[X]` and every `j`. In particular every critical count
is finite, and `Q` has degree below `dim M`. -/
theorem morse_inequalities (hf : IsMorse I f) (k : Type u) [Ring k] [IsNoetherianRing k]
    [HasRankNullity.{u} k] :
    ∃ Q : ℕ[X], (∀ j : ℕ,
      criticalCount I f j =
        ((bettiNumber k M j + ((1 + X) * Q).coeff j : ℕ) : ℕ∞)) ∧
      Q.degree < finrank ℝ E := by
  simpa [bettiNumber_def] using
    hf.exists_criticalCount_mul_eq_finrank_add_coeff (ModuleCat.of k k)

end TauCeti
