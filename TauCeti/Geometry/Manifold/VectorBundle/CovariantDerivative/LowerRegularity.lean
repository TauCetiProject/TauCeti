/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame

/-!
# Lowering the regularity of an unbundled covariant derivative

`CovariantDerivative.ContMDiffCovariantDerivative.of_le` shows that a `C^n` connection on a
`C^(n+1)` finite-rank real vector bundle is `C^m` for every `m ≤ n`. This file states the same for
a covariant derivative `cov` given as a function together with a proof that it is a covariant
derivative on the whole manifold (`IsCovariantDerivativeOn F cov univ`), the form used when the
regularity order is lowered inside an induction.

## Main results

* `ContMDiffCovariantDerivativeOn.of_le`: a `C^n` covariant derivative on the whole manifold is
  `C^m` for `m ≤ n ≤ ∞`.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- On a `C^(n+1)` finite-rank real vector bundle over a finite-dimensional Hausdorff smooth
manifold, a covariant derivative on the whole manifold which is `C^n` is `C^m` for every
`m ≤ n ≤ ∞`. This is `CovariantDerivative.ContMDiffCovariantDerivative.of_le` for a covariant
derivative which is not bundled. -/
theorem ContMDiffCovariantDerivativeOn.of_le {m n : ℕ∞ω} [ENat.LEInfty n]
    [ContMDiffVectorBundle (n + 1) F V I]
    {cov : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
    (hcov : IsCovariantDerivativeOn F cov univ) (h : ContMDiffCovariantDerivativeOn F n cov univ)
    (hmn : m ≤ n) : ContMDiffCovariantDerivativeOn F m cov univ :=
  (CovariantDerivative.ContMDiffCovariantDerivative.of_le (cov := ⟨cov, hcov⟩) ⟨h⟩ hmn).contMDiff
