/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.HaarAverage
public import TauCeti.Analysis.Pseudodifferential.Manifold.Kernel
public import TauCeti.Analysis.Pseudodifferential.Manifold.SmoothKernel
public import TauCeti.Analysis.Pseudodifferential.Manifold.Smoothing

/-!
# Averaging operators of order `-∞` over a compact group of diffeomorphisms

Let a compact manifold `G` with a group structure, for instance a compact Lie group, act on a
manifold `M` modelled on `ℝⁿ` by diffeomorphisms `ρ g`, with `(g, x) ↦ (ρ g)⁻¹ x` smooth, and let
`ν` be a finite measure on `G`. This file shows that averaging over `G` preserves the operators of
order `-∞` (`TauCeti.smoothingPseudodifferentialOperators`), in two settings.

* `exists_mem_smoothingPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator`, in
  the namespace `TauCeti`: for a boundaryless `G` and smooth weights `c` and `D`, the weighted Haar
  average `u ↦ ∫ c(g, ·) ((ρ g)_* P) (D(g, ·) u) dν(g)` of an operator `P` of order `-∞` has
  order `-∞`. Neither compactness of `M` nor a measure on `M` is needed: the average is classical of
  every order `m`
  (`exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator`).
* `TauCeti.exists_mem_smoothingPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`:
  on a compact `M`, for a compact `G` which may have a boundary and a measure `μ` on `M` that has
  smooth nonvanishing densities in the charts and is preserved by the action, such as the Riemannian
  volume of an invariant metric, the Haar average of an operator of order `-∞` has order `-∞`.

## The kernel of the average

In the second setting an operator of order `-∞` is an integral operator
`P u (x) = ∫ K(x, y) u(y) dμ(y)` with a smooth kernel `K`
(`TauCeti.exists_contMDiff_forall_apply_eq_integral_of_mem_smoothingPseudodifferentialOperators`).
Since `ρ g` preserves `μ`, its pushforward has the kernel `K((ρ g)⁻¹ x, (ρ g)⁻¹ y)`, and Fubini's
theorem gives the kernel of the average,

`K_ν(x, y) = ∫ K((ρ g)⁻¹ x, (ρ g)⁻¹ y) dν(g)`

(`TauCeti.integral_pushforwardOperator_apply_eq_integral`). It is smooth by differentiation under
the integral over the compact parameter manifold `G` (`TauCeti.contMDiff_integral_symm_symm`,
from `ContMDiff.parametric_integral`), so the average is the integral operator of a smooth kernel,
which has order `-∞` (`TauCeti.smoothKernelOperator_mem_smoothingPseudodifferentialOperators`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (the operators
  of order `-∞` are those with smooth kernels).
-/

public section

noncomputable section

open MeasureTheory Diffeomorph
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [Group G]
  {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [NeZero n] [T2Space M] [TopologicalSpace G]
  [ChartedSpace H G] [IsManifold I ∞ G] [T2Space G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] (ν : Measure G) [IsFiniteMeasure ν]

/-- **Weighted Haar averages of operators of order `-∞` have order `-∞`.** In the setting of
`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator`,
the weighted Haar average of an operator `P` of order `-∞` has order `-∞`: it is the average of `P`
as an operator of every order `m`. In contrast to
`TauCeti.exists_mem_smoothingPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`,
`M` need not be compact and need not carry an invariant measure, but `G` is boundaryless. -/
theorem exists_mem_smoothingPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator
    [FiniteDimensional ℝ E] [I.Boundaryless]
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) {c : G → M → ℂ}
    (hc : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ c p.1 p.2)
    {D : G → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ D p.1 p.2)
    (hP : P ∈ smoothingPseudodifferentialOperators) :
    ∃ Q ∈ smoothingPseudodifferentialOperators, ∀ u x,
      Integrable (fun g ↦ c g x * (ρ g).pushforwardOperator P (D g * u) x) ν ∧
        Q u x = ∫ g, c g x * (ρ g).pushforwardOperator P (D g * u) x ∂ν := by
  choose Q hQ hQeq using fun m : ℝ ↦
    exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator ν hρ
      hc hD (mem_smoothingPseudodifferentialOperators_iff.1 hP m)
  refine ⟨Q 0, mem_smoothingPseudodifferentialOperators_iff.2 fun m ↦ ?_, hQeq 0⟩
  convert hQ m using 1
  ext u x
  rw [(hQeq 0 u x).2, (hQeq m u x).2]

/-- **The Haar average of an operator of order `-∞` has order `-∞`.** Let `M` be a compact
manifold of positive dimension with a measure `μ` that has smooth nonvanishing densities in the
charts, and let a compact manifold `G` act on `M` by diffeomorphisms `ρ g` preserving `μ`, with
smooth inverse action `(g, x) ↦ (ρ g)⁻¹ x`. For every finite measure `ν` on `G` and every operator
`P` of order `-∞`, the Haar average `u ↦ ∫ ((ρ g)_* P) u dν(g)`, whose integrand is integrable, is
an operator of order `-∞`. -/
theorem exists_mem_smoothingPseudodifferentialOperators_apply_eq_integral_pushforwardOperator
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hμρ : ∀ g, MeasurePreserving (ρ g) μ μ)
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hP : P ∈ smoothingPseudodifferentialOperators) :
    ∃ Q ∈ smoothingPseudodifferentialOperators, ∀ u x,
      Integrable (fun g ↦ (ρ g).pushforwardOperator P u x) ν ∧
        Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain ⟨K, hK, hPK⟩ :=
    exists_contMDiff_forall_apply_eq_integral_of_mem_smoothingPseudodifferentialOperators hμ hP
  have hKν := contMDiff_integral_symm_symm ν hK hρ
  have hKνc : HasCompactSupport fun p : M × M ↦ ∫ g, K ((ρ g).symm p.1, (ρ g).symm p.2) ∂ν :=
    .of_compactSpace _
  refine ⟨smoothKernelOperator μ hKν hKνc,
    smoothKernelOperator_mem_smoothingPseudodifferentialOperators
      (fun e he ↦ (hμ e he).imp fun _ h ↦ ⟨h.1, h.2.2⟩) hKν hKνc, fun u x ↦
        ⟨integrable_pushforwardOperator_apply ν hμρ hK.continuous hρ.continuous hPK u x, ?_⟩⟩
  rw [smoothKernelOperator_apply, integral_pushforwardOperator_apply_eq_integral ν hμρ
    hK.continuous hρ.continuous hPK]

end TauCeti
