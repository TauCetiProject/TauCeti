/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.GaugeExponential
import TauCeti.Analysis.Calculus.LocalSlice

/-!
# The nonlinear Coulomb slice for one-forms of Sobolev class

Let `∇` be a smooth metric connection on a vector bundle `V` over a compact Riemannian manifold `M`,
`Q` a smooth bilinear bundle map which turns a one-form `a` and a section `ξ` of `V` into the
one-form `Q(a, ξ)`, and `∇_a ξ = ∇ ξ + Q(a, ξ)`. For `dim M < 2 s`, a section `ξ` of class
`H^(s + 1)` acts on one-forms `a` of class `H^s` by `exp(ξ) · a`, the time-one flow of `a ↦ ∇_a ξ`
(`CovariantDerivative.sobolevGaugeExp`). The infinitesimal action at `a₀` is `∇_{a₀}`, whose kernel,
the infinitesimal stabilizer of `a₀`, is finite-dimensional, and

`H^s(T*M ⊗ V) = ∇_{a₀} H^(s + 1)(V) ⊕ ker ∇_{a₀}*`

(`CovariantDerivative.IsMetricCompatible.isTopCompl_range_ker_sobolevCovariantDerivativeAddCLM`).
By the inverse function theorem the affine subspace `a₀ + ker ∇_{a₀}*` is then a local slice for the
exponentials: for a closed complement `N` of the infinitesimal stabilizer,
`(ξ, b) ↦ exp(ξ) · (a₀ + b)` is a local analytic diffeomorphism from `N × ker ∇_{a₀}*` to
`H^s(T*M ⊗ V)` at `(0, 0)`. Equivalently, the Coulomb gauge equation
`∇_{a₀}* (exp(ξ) · a - a₀) = 0` has a unique small solution `ξ ∈ N` for every `a` near `a₀`.

## Main results

* `CovariantDerivative.IsMetricCompatible.finiteDimensional_ker_sobolevCovariantDerivativeAddCLM`,
  `CovariantDerivative.IsMetricCompatible.exists_isTopCompl_ker_sobolevCovariantDerivativeAddCLM`:
  the infinitesimal stabilizer is finite-dimensional and has a closed complement.
* `CovariantDerivative.IsMetricCompatible.exists_openPartialHomeomorph_sobolevGaugeExp`: the slice.
* `CovariantDerivative.IsMetricCompatible.exists_contDiffAt_sobolevGaugeExp_sub_mem_ker`: Coulomb
  gauge.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2 (the slice `A + ker d_A*`).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 (Coulomb slices for the action of the gauge group on Sobolev spaces of connections).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module TauCeti
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

/-- The operator norm on bilinear maps `F × E → F`, the instance that is found by unification.
Instance search does not reach it inside the space of trilinear maps below. -/
local instance instNormedAddCommGroupBilinearCLMCoulombSlice {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (F →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The companion of `CovariantDerivative.instNormedAddCommGroupBilinearCLMCoulombSlice` for scalar
multiplication. -/
local instance instNormedSpaceBilinearCLMCoulombSlice {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section Slice

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) F V}
  [ContMDiffCovariantDerivative cov ∞]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n);
    (CoordinateSpace n →L[ℝ] F) →L[ℝ] F →L[ℝ] CoordinateSpace n →L[ℝ] F,
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x) →L[ℝ] V x →L[ℝ]
      TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] V x⟯)
  {s : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V]
  (a₀ : B.sobolevSpace s)

namespace IsMetricCompatible

/-- **Infinitesimal stabilizers are finite-dimensional**: for a smooth metric connection `∇` and
`a₀ ∈ H^s(T*M ⊗ V)`, `dim M < 2 s`, the space of `ξ ∈ H^(s + 1)(V)` with `∇_{a₀} ξ = 0` is
finite-dimensional. -/
theorem finiteDimensional_ker_sobolevCovariantDerivativeAddCLM (hcov : cov.IsMetricCompatible) :
    FiniteDimensional ℝ (cov.sobolevCovariantDerivativeAddCLM A B B Q (le_refl (s + 1)) hs
      (lt_add_one s).le le_rfl a₀).ker := by
  rw [← hcov.ker_sobolevFormalAdjointAddCLM_comp A B B Q hs a₀]
  exact (cov.isFredholm_sobolevFormalAdjointAddCLM_comp A B B Q hs a₀).finite_ker

/-- The infinitesimal stabilizer `ker ∇_{a₀}` has a closed complement in `H^(s + 1)(V)`. -/
theorem exists_isTopCompl_ker_sobolevCovariantDerivativeAddCLM (hcov : cov.IsMetricCompatible) :
    ∃ N : Submodule ℝ (A.sobolevSpace (s + 1)), N.IsTopCompl
      (cov.sobolevCovariantDerivativeAddCLM A B B Q (le_refl (s + 1)) hs (lt_add_one s).le le_rfl
        a₀).ker := by
  rw [← hcov.ker_sobolevFormalAdjointAddCLM_comp A B B Q hs a₀]
  obtain ⟨N, hN⟩ := (cov.isFredholm_sobolevFormalAdjointAddCLM_comp A B B Q hs
    a₀).closedComplemented_ker.exists_isTopCompl
  exact ⟨N, hN.symm⟩

/-- **The nonlinear Coulomb slice.** Let `∇` be a smooth metric connection on `V`, `dim M < 2 s` and
`a₀ ∈ H^s(T*M ⊗ V)`. For a closed complement `N` of the infinitesimal stabilizer `ker ∇_{a₀}` in
`H^(s + 1)(V)`, the map `(ξ, b) ↦ exp(ξ) · (a₀ + b)` restricts to an analytic diffeomorphism with
analytic inverse from a neighbourhood of `0` in `N × ker ∇_{a₀}*` to an open subset of
`H^s(T*M ⊗ V)`. So `a₀ + ker ∇_{a₀}*` is a local slice for the exponentials of infinitesimal gauge
transformations. -/
theorem exists_openPartialHomeomorph_sobolevGaugeExp (hcov : cov.IsMetricCompatible)
    {N : Submodule ℝ (A.sobolevSpace (s + 1))}
    (hN : N.IsTopCompl (cov.sobolevCovariantDerivativeAddCLM A B B Q (le_refl (s + 1)) hs
      (lt_add_one s).le le_rfl a₀).ker) :
    ∃ e : OpenPartialHomeomorph (N × (cov.sobolevFormalAdjointAddCLM A B B Q
        (sub_add_cancel s 1).le hs le_rfl (sub_one_lt s).le a₀).ker) (B.sobolevSpace s),
      0 ∈ e.source ∧ (∀ p, e p = cov.sobolevGaugeExp A B Q hs p.1.val (a₀ + p.2.val)) ∧
      ContDiffOn ℝ ω e e.source ∧ ContDiffOn ℝ ω e.symm e.target := by
  exact ContDiff.exists_openPartialHomeomorph_slice
    (f := fun p : A.sobolevSpace (s + 1) × B.sobolevSpace s ↦ cov.sobolevGaugeExp A B Q hs p.1 p.2)
    (cov.contDiff_sobolevGaugeExp A B Q hs) (by simp)
    (cov.hasFDerivAt_sobolevGaugeExp_zero A B Q hs a₀) hN
    (hcov.isTopCompl_range_ker_sobolevCovariantDerivativeAddCLM A B B Q hs a₀)

/-- **Coulomb gauge.** Let `∇`, `a₀` and `N` be as in
`CovariantDerivative.IsMetricCompatible.exists_openPartialHomeomorph_sobolevGaugeExp`. Every `a`
close to `a₀` in `H^s(T*M ⊗ V)` is moved by some `exp(ξ(a))`, `ξ(a) ∈ N`, into Coulomb gauge
relative to `a₀`: `∇_{a₀}* (exp(ξ(a)) · a - a₀) = 0`. Here `ξ(a)` depends analytically on `a` at
`a₀`, vanishes at `a₀`, and is the only small solution in `N`. -/
theorem exists_contDiffAt_sobolevGaugeExp_sub_mem_ker (hcov : cov.IsMetricCompatible)
    {N : Submodule ℝ (A.sobolevSpace (s + 1))}
    (hN : N.IsTopCompl (cov.sobolevCovariantDerivativeAddCLM A B B Q (le_refl (s + 1)) hs
      (lt_add_one s).le le_rfl a₀).ker) :
    ∃ ξ : B.sobolevSpace s → N, ξ a₀ = 0 ∧ ContDiffAt ℝ ω ξ a₀ ∧
      (∀ᶠ a in 𝓝 a₀, cov.sobolevFormalAdjointAddCLM A B B Q (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le a₀ (cov.sobolevGaugeExp A B Q hs (ξ a).val a - a₀) = 0) ∧
      ∀ᶠ p : N × B.sobolevSpace s in 𝓝 (0, a₀),
        cov.sobolevFormalAdjointAddCLM A B B Q (sub_add_cancel s 1).le hs le_rfl
          (sub_one_lt s).le a₀ (cov.sobolevGaugeExp A B Q hs p.1.val p.2 - a₀) = 0 →
          p.1 = ξ p.2 := by
  exact ContDiff.exists_contDiffAt_sub_mem_slice
    (f := fun p : A.sobolevSpace (s + 1) × B.sobolevSpace s ↦ cov.sobolevGaugeExp A B Q hs p.1 p.2)
    (cov.contDiff_sobolevGaugeExp A B Q hs) (by simp)
    (cov.hasFDerivAt_sobolevGaugeExp_zero A B Q hs a₀) (cov.sobolevGaugeExp_zero A B Q hs a₀)
    (cov.sobolevGaugeExp_neg_sobolevGaugeExp A B Q hs) hN
    (hcov.isTopCompl_range_ker_sobolevCovariantDerivativeAddCLM A B B Q hs a₀)

end IsMetricCompatible

end Slice

end CovariantDerivative
