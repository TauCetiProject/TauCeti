/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Kernel
public import TauCeti.Analysis.Pseudodifferential.Manifold.SmoothKernel
public import TauCeti.Geometry.Diffeomorphism.PushforwardOperator
public import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic

/-!
# Averaging operators of order `-∞` over a compact group of diffeomorphisms

Let `M` be a manifold modelled on `ℝⁿ` and `ρ : G →* (M ≃ₘ M)` an action of a group `G` on `M` by
diffeomorphisms. An operator `P` on the complex-valued smooth functions on `M` is moved by `g ∈ G`
to its pushforward `(ρ g)_* P : u ↦ P (u ∘ ρ g) ∘ (ρ g)⁻¹` (`Diffeomorph.pushforwardOperator`).
For a finite group the average `|G|⁻¹ ∑_g (ρ g)_* P` is handled in
`TauCeti.Analysis.Pseudodifferential.Manifold.Averaging`. Here `G` is a compact manifold, for
instance a compact Lie group, carrying a finite measure `ν` such as its normalized Haar measure,
and the action is smooth: `(g, x) ↦ (ρ g)⁻¹ x` is smooth on `G × M`. The **Haar average** of `P` is
the operator

`avg(P) u (x) = ∫ ((ρ g)_* P) u (x) dν(g)`.

This file treats the operators of order `-∞` (`TauCeti.smoothingPseudodifferentialOperators`) on a
compact manifold `M`, with a measure `μ` that has smooth nonvanishing densities in the charts and
is preserved by the action, such as the Riemannian volume of an invariant metric:

* `TauCeti.exists_mem_smoothingPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`:
  **the Haar average of an operator of order `-∞` is an operator of order `-∞`.**
* `TauCeti.pushforwardOperator_eq_of_forall_apply_eq_integral`: for a left-invariant measure `ν`,
  the Haar average of any operator commutes with the action, `(ρ h)_* avg(P) = avg(P)`.
* `TauCeti.integral_pushforwardOperator_apply_of_forall_eq`: for a probability measure `ν`, the
  Haar average of an invariant operator is the operator itself; in particular, for the trivial
  action, averaging does nothing.

## The argument

An operator of order `-∞` on a compact manifold is an integral operator
`P u (x) = ∫ K(x, y) u(y) dμ(y)` with a smooth kernel `K`
(`TauCeti.exists_contMDiff_forall_apply_eq_integral_of_mem_smoothingPseudodifferentialOperators`).
Since `ρ g` preserves `μ`, its pushforward has the kernel `K((ρ g)⁻¹ x, (ρ g)⁻¹ y)`, and Fubini's
theorem gives the kernel of the average,

`K_ν(x, y) = ∫ K((ρ g)⁻¹ x, (ρ g)⁻¹ y) dν(g)`

(`TauCeti.integral_pushforwardOperator_apply_eq_integral`). It is smooth by differentiation under
the integral over the compact parameter manifold `G` (`TauCeti.contMDiff_integral_symm_symm`,
from `ContMDiff.parametric_integral`), so the average is the integral operator of a smooth kernel,
which has order `-∞` (`TauCeti.smoothKernelOperator_mem_smoothingPseudodifferentialOperators`).
The invariance of the average under the action is the left invariance of `ν`, through
`(ρ h)_* (ρ g)_* = (ρ (h g))_*`.

A Lie group acting smoothly on `M` satisfies the smoothness hypothesis on the inverse action, since
`(ρ g)⁻¹ = ρ g⁻¹` and inversion is smooth.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (the operators
  of order `-∞` are those with smooth kernels).
-/

public section

noncomputable section

open MeasureTheory Set Function Diffeomorph
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [Group G]
  {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {P Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-! ### The averaged kernel -/

section Kernel

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (ν : Measure G) [IsFiniteMeasure ν] {K : M × M → ℂ}

/-- **The averaged kernel is smooth.** If `K` is a smooth function on `M × M` and the inverse
action `(g, x) ↦ (ρ g)⁻¹ x` of a compact manifold `G` on `M` is smooth, then the average
`(x, y) ↦ ∫ K((ρ g)⁻¹ x, (ρ g)⁻¹ y) dν(g)` is smooth, for every finite measure `ν` on `G`. -/
theorem contMDiff_integral_symm_symm [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    [ChartedSpace H G] [IsManifold I ∞ G] [T2Space G]
    (hK : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ K)
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) :
    ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun p : M × M ↦ ∫ g, K ((ρ g).symm p.1, (ρ g).symm p.2) ∂ν :=
  ContMDiff.parametric_integral (f := fun (p : M × M) (g : G) ↦
      K ((ρ g).symm p.1, (ρ g).symm p.2))
    (hK.comp ((hρ.comp (contMDiff_snd.prodMk (contMDiff_fst.comp contMDiff_fst))).prodMk
      (hρ.comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)))))

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **The kernel of the Haar average.** Let `P u (x) = ∫ K(x, y) u(y) dμ(y)` be an integral
operator with a continuous kernel on a compact manifold `M` with a finite measure `μ`, and let
every `ρ g` preserve `μ`. Then the Haar average of `P` is the integral operator with the averaged
kernel:

`∫ ((ρ g)_* P) u (x) dν(g) = ∫ (∫ K((ρ g)⁻¹ x, (ρ g)⁻¹ y) dν(g)) u(y) dμ(y)`. -/
theorem integral_pushforwardOperator_apply_eq_integral [CompactSpace M] [IsFiniteMeasure μ]
    (hμρ : ∀ g, MeasurePreserving (ρ g) μ μ) (hK : Continuous K)
    (hρ : Continuous fun p : G × M ↦ (ρ p.1).symm p.2)
    (hP : ∀ u x, P u x = ∫ y, K (x, y) * u y ∂μ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    ∫ g, (ρ g).pushforwardOperator P u x ∂ν =
      ∫ y, (∫ g, K ((ρ g).symm x, (ρ g).symm y) ∂ν) * u y ∂μ := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  -- Since `ρ g` preserves `μ`, the pushforward has the kernel `K((ρ g)⁻¹ x, (ρ g)⁻¹ y)`.
  have hg (g : G) : (ρ g).pushforwardOperator P u x =
      ∫ y, K ((ρ g).symm x, (ρ g).symm y) * u y ∂μ := by
    rw [pushforwardOperator_apply_apply, hP]
    simpa using ((hμρ g).integral_comp (ρ g).toHomeomorph.measurableEmbedding
      fun y ↦ K ((ρ g).symm x, (ρ g).symm y) * u y)
  simp_rw [hg, ← integral_mul_const]
  -- The integrand is continuous on the compact space `G × M`, so Fubini's theorem applies.
  refine integral_integral_swap (Continuous.integrable_of_hasCompactSupport ?_
    (.of_compactSpace _))
  exact (hK.comp ((hρ.comp (continuous_fst.prodMk continuous_const)).prodMk hρ)).mul
    (u.contMDiff.continuous.comp continuous_snd)

/-- **The Haar average of an operator of order `-∞` has order `-∞`.** Let `M` be a compact
manifold of positive dimension with a measure `μ` that has smooth nonvanishing densities in the
charts, and let a compact manifold `G` act on `M` by diffeomorphisms `ρ g` preserving `μ`, with
smooth inverse action `(g, x) ↦ (ρ g)⁻¹ x`. For every finite measure `ν` on `G` and every operator
`P` of order `-∞`, the Haar average `u ↦ ∫ ((ρ g)_* P) u dν(g)` is an operator of order `-∞`. -/
theorem exists_mem_smoothingPseudodifferentialOperators_apply_eq_integral_pushforwardOperator
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [NeZero n]
    [IsFiniteMeasureOnCompacts μ] [ChartedSpace H G] [IsManifold I ∞ G] [T2Space G]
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
      Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν := by
  obtain ⟨K, hK, hPK⟩ :=
    exists_contMDiff_forall_apply_eq_integral_of_mem_smoothingPseudodifferentialOperators hμ hP
  have hKν := contMDiff_integral_symm_symm ν hK hρ
  have hKνc : HasCompactSupport fun p : M × M ↦ ∫ g, K ((ρ g).symm p.1, (ρ g).symm p.2) ∂ν :=
    .of_compactSpace _
  refine ⟨smoothKernelOperator μ hKν hKνc,
    smoothKernelOperator_mem_smoothingPseudodifferentialOperators
      (fun e he ↦ (hμ e he).imp fun _ h ↦ ⟨h.1, h.2.2⟩) hKν hKνc, fun u x ↦ ?_⟩
  rw [smoothKernelOperator_apply, integral_pushforwardOperator_apply_eq_integral ν hμρ
    hK.continuous hρ.continuous hPK]

end Kernel

/-! ### Invariance of the average -/

section Invariance

variable [MeasurableSpace G] {ν : Measure G}

/-- **The Haar average is invariant.** If `ν` is left-invariant and `Q` is the Haar average of
`P`, that is `Q u (x) = ∫ ((ρ g)_* P) u (x) dν(g)` for all `u` and `x`, then `Q` commutes with the
action: `(ρ h)_* Q = Q` for every `h ∈ G`. -/
theorem pushforwardOperator_eq_of_forall_apply_eq_integral [MeasurableMul G]
    [ν.IsMulLeftInvariant]
    (hQ : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) (h : G) :
    (ρ h).pushforwardOperator Q = Q := by
  ext u x
  rw [pushforwardOperator_apply_apply, hQ, hQ]
  refine Eq.trans ?_ (integral_mul_left_eq_self
    (fun g ↦ (ρ g).pushforwardOperator P u x) h)
  congr 1
  ext g
  have hmul : (ρ h * ρ g).pushforwardOperator P =
      (ρ h).pushforwardOperator ((ρ g).pushforwardOperator P) := by
    simpa using DFunLike.congr_fun
      (map_mul (pushforwardOperatorHom 𝓘(ℝ, CoordinateSpace n) M ∞) (ρ h) (ρ g)) P
  rw [map_mul, hmul, pushforwardOperator_apply_apply (ρ h)]

/-- **Averaging fixes invariant operators.** For a probability measure `ν`, the Haar average
`u ↦ ∫ ((ρ g)_* P) u dν(g)` of an operator `P` with `(ρ g)_* P = P` for every `g` is `P`. In
particular averaging over the trivial action does nothing. -/
theorem integral_pushforwardOperator_apply_of_forall_eq [IsProbabilityMeasure ν]
    (hP : ∀ g, (ρ g).pushforwardOperator P = P)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    ∫ g, (ρ g).pushforwardOperator P u x ∂ν = P u x := by
  simp [hP]

end Invariance

end TauCeti
