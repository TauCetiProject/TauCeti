/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Inequalities
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Betti

/-!
# The Morse inequalities for de Rham cohomology

Let `f` be a Morse function on a compact Hausdorff smooth manifold `M` without boundary. Write
`bᵢ = dim Hⁱ_dR(M)` for the de Rham Betti numbers and `cᵢ` for the number of critical points of `f`
of Morse index `i`. This file proves the weak Morse inequalities `bᵢ ≤ cᵢ`
(`TauCeti.IsMorse.finrank_deRhamCohomology_le`) and the strong Morse inequalities
`b_N - b_{N-1} + ⋯ ± b₀ ≤ c_N - c_{N-1} + ⋯ ± c₀`
(`TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_deRhamCohomology_le`).

The manifold need not be orientable, and no Riemannian metric enters. The proof is topological: the
de Rham theorem and the universal coefficient theorem over a field give
`dim Hⁱ_dR(M) = dim Hᵢ(M; ℝ)`
(`TauCeti.finrank_deRhamCohomology_eq_finrank_singularHomology`), and the Morse inequalities for
singular homology come from the handles attached along the sublevel sets of `f`
(`TauCeti.IsMorse.finrank_singularHomology_le`,
`TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_le`).
Witten's analytic proof, for oriented manifolds with a metric that is Euclidean near the critical
points, is in
`TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.MorseInequalities`.

## Main results

* `TauCeti.IsMorse.finrank_deRhamCohomology_le`: the weak Morse inequalities for de Rham cohomology
  of a compact Hausdorff smooth manifold without boundary.
* `TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_deRhamCohomology_le`: the strong Morse
  inequalities for de Rham cohomology of a compact Hausdorff smooth manifold without boundary.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 5.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M] {f : M → ℝ}

omit [T2Space M] [I.Boundaryless] [CompactSpace M] in
/-- The de Rham cohomology of the empty manifold has dimension `0`. -/
private theorem finrank_deRhamCohomology_of_isEmpty [IsEmpty M] (i : ℕ) :
    finrank ℝ (deRhamCohomology I M i) = 0 := by
  have : Subsingleton (SmoothForm I M ℝ i) := ⟨fun _ _ ↦ Subtype.ext (funext isEmptyElim)⟩
  have h : Limits.IsZero ((deRhamComplex I M).X i) :=
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℝ (SmoothForm I M ℝ i))).of_iso
      (deRhamComplexXIso I i)
  have h' : IsZero ((deRhamComplex I M).homology i) :=
    ShortComplex.isZero_homology_of_isZero_X₂ ((deRhamComplex I M).sc i) h
  have := ModuleCat.subsingleton_of_isZero h'
  exact finrank_zero_of_subsingleton

/-- **The weak Morse inequalities for de Rham cohomology.** For a Morse function `f` on a compact
Hausdorff smooth manifold `M` without boundary, the dimension of the `i`-th de Rham cohomology of
`M` is at most the number of critical points of `f` of Morse index `i`. The manifold need not be
orientable. -/
theorem IsMorse.finrank_deRhamCohomology_le (hf : IsMorse I f) (i : ℕ) :
    finrank ℝ (deRhamCohomology I M i) ≤
      {x ∈ criticalPoints I f | manifoldMorseIndex I f x = i}.ncard := by
  cases isEmpty_or_nonempty M
  · simp [finrank_deRhamCohomology_of_isEmpty]
  -- a nonempty compact manifold is modelled on a finite-dimensional space
  have := FiniteDimensional.of_locallyCompact_manifold (𝕜 := ℝ) M I
  rw [finrank_deRhamCohomology_eq_finrank_singularHomology]
  have h := hf.finrank_singularHomology_le (ModuleCat.of ℝ ℝ) i
  rwa [ModuleCat.finrank_of_self, mul_one, criticalCount_def, ← Set.ncard_def] at h

/-- **The strong Morse inequalities for de Rham cohomology.** For a Morse function `f` on a compact
Hausdorff smooth manifold `M` without boundary, write `bᵢ` for the dimension of the `i`-th de Rham
cohomology of `M` and `cᵢ` for the number of critical points of `f` of Morse index `i`. Then
`b_N - b_{N-1} + ⋯ ± b₀ ≤ c_N - c_{N-1} + ⋯ ± c₀` for every `N`. The manifold need not be
orientable. -/
theorem IsMorse.sum_range_neg_one_pow_mul_finrank_deRhamCohomology_le (hf : IsMorse I f) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - i) * finrank ℝ (deRhamCohomology I M i) ≤
      ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - i) *
        {x ∈ criticalPoints I f | manifoldMorseIndex I f x = i}.ncard := by
  cases isEmpty_or_nonempty M
  · simp [finrank_deRhamCohomology_of_isEmpty, Set.eq_empty_of_isEmpty]
  have := FiniteDimensional.of_locallyCompact_manifold (𝕜 := ℝ) M I
  simp only [finrank_deRhamCohomology_eq_finrank_singularHomology]
  have h := hf.sum_range_neg_one_pow_mul_finrank_singularHomology_le (ModuleCat.of ℝ ℝ) N
  rw [ModuleCat.finrank_of_self, Nat.cast_one, one_mul] at h
  simpa only [criticalCount_def, ← Set.ncard_def] using h

end TauCeti
