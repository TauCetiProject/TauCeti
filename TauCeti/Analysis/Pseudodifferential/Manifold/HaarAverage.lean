/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Kernel
public import TauCeti.Analysis.Pseudodifferential.Manifold.SmoothKernel
public import TauCeti.Geometry.Diffeomorphism.HaarAverage
public import TauCeti.Analysis.Pseudodifferential.Manifold.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.Diffeomorph
public import TauCeti.Analysis.Pseudodifferential.Manifold.Smoothing
public import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Complex.Tietze
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.NearIdentity
import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Average
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Splitting
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Analysis.Pseudodifferential.Manifold.SymbolQuantization

/-!
# Averaging pseudodifferential operators over a compact group of diffeomorphisms

Let `M` be a manifold modelled on `ℝⁿ` and `ρ : G →* (M ≃ₘ M)` an action of a group `G` on `M` by
diffeomorphisms. An operator `P` on the complex-valued smooth functions on `M` is moved by `g ∈ G`
to its pushforward `(ρ g)_* P : u ↦ P (u ∘ ρ g) ∘ (ρ g)⁻¹` (`Diffeomorph.pushforwardOperator`).
For a finite group the average `|G|⁻¹ ∑_g (ρ g)_* P` is handled in
`TauCeti.Analysis.Pseudodifferential.Manifold.Averaging`. Here `G` is a compact manifold, for
instance a compact Lie group, carrying a finite measure `ν` such as its normalized Haar measure,
and the action is smooth: `(g, x) ↦ (ρ g)⁻¹ x` is smooth on `G × M`. The **Haar average** of `P` is
the operator

`avg(P) u (x) = ∫ ((ρ g)_* P) u (x) dν(g)`.

This file shows that Haar averaging preserves the operators of order `-∞` and the classical
pseudodifferential operators of every order `m`, on a compact manifold `M` with a measure `μ` that
has smooth nonvanishing densities in the charts and is preserved by the action, such as the
Riemannian volume of an invariant metric:

* `TauCeti.exists_mem_smoothingPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`:
  **the Haar average of an operator of order `-∞` is an operator of order `-∞`;**
* `TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`:
  **the Haar average of a classical pseudodifferential operator of order `m`
  (`TauCeti.classicalPseudodifferentialOperators`) is one,** for a boundaryless compact `G` such as
  a compact Lie group.

Its principal symbol is the average of the principal symbol of `P` over the action of `G` on the
cotangent bundle, which needs no measure on `M`:

* `TauCeti.classicalPrincipalSymbol_eq_integral_of_apply_eq_integral`: **the principal symbol of
  the Haar average** is `σ_m(avg P)(x, ξ) = ∫ σ_m(P)((ρ g)⁻¹ x, ξ ∘ d(ρ g)) dν(g)`, with an
  integrand continuous in `g` (`TauCeti.continuous_classicalPrincipalSymbol_symm_comp_mfderiv`);
* `TauCeti.classicalPrincipalSymbol_eq_of_apply_eq_integral_of_forall_eq`: for a probability
  measure `ν`, averaging fixes a principal symbol invariant under the cotangent action;
* `TauCeti.re_classicalPrincipalSymbol_pos_of_apply_eq_integral`,
  `TauCeti.isClassicalElliptic_of_apply_eq_integral`: for `ν ≠ 0`, averaging keeps a principal
  symbol with positive real part at nonzero covectors, and its result is then elliptic.

The invariance of the Haar average of any operator under the action, the fact that averaging
fixes invariant operators, and the kernel of the Haar average of an integral operator and its
smoothness hold for any manifold and are in `TauCeti.Geometry.Diffeomorphism.HaarAverage`.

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

A Lie group acting smoothly on `M` satisfies the smoothness hypothesis on the inverse action, since
`(ρ g)⁻¹ = ρ g⁻¹` and inversion is smooth.

For a classical operator `P`, cutoffs `r_x` in charts adding up to `1`, and `χ_x = 1` near the
support of `r_x`, the chart pieces `r_x P χ_x` are chart quantizations, and `P - ∑_x r_x P χ_x`
has order `-∞` (`TauCeti.sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators`).
For a chart piece in a chart `e`, near each `g₀ ∈ G` the transition maps
`y ↦ e((ρ g)⁻¹ (ρ g₀ (e⁻¹ y)))` are the identity at `g = g₀`, so near the supports of the cutoffs
they agree with homeomorphisms `κ_p` of `ℝⁿ` close to the identity and smooth in the chart
coordinate `p` of `g` (`TauCeti.exists_homeomorph_family_eq_of_eventually_eq_id`). The average over
`g` near `g₀`, against a weight, moved back by `ρ g₀`, is then an average of the chart symbol of
`P` transported by the `κ_p`, which is the quantization of a classical symbol of order `m` by
Kuranishi's trick for families of changes of coordinates
(`TauCeti.ClassicalSymbol.exists_integral_quantizeSchwartzValue_comp_eq`). So it is the
pushforward by `ρ g₀` of a chart quantization, which is classical of order `m`
(`OpenPartialHomeomorph.chartQuantization_mem_classicalPseudodifferentialOperators`,
`TauCeti.pushforwardOperator_mem_classicalPseudodifferentialOperators`). A partition of unity on
the compact group adds these up.

The principal symbol of the averaged chart symbol is the weighted average of the principal symbols
of the transported chart symbols, read at `ρ g₀ y` through the principal symbols of a pushforward
(`TauCeti.classicalPrincipalSymbol_pushforwardOperator_apply`) and of a chart quantization
(`OpenPartialHomeomorph.classicalPrincipalSymbol_chartQuantization`). The same construction with
the Dirac measure at `g`, and a weight equal to `1` at `g`, returns the moved piece
`(ρ g)_* (r P χ)` itself, so the transported principal symbol at `g` is the principal symbol of
`(ρ g)_* (r P χ)`.
This identifies the principal symbol of the weighted average with the weighted average of the
principal symbols of the moved pieces, and shows that these depend continuously on `g`. On a
compact manifold `P` is exactly a finite sum of chart pieces
(`TauCeti.exists_forall_eq_sum_mulLeft_comp_comp_mulLeft`), and the principal symbol is additive.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (the operators
  of order `-∞` are those with smooth kernels; Theorem 18.1.17, invariance of the classical
  operators under changes of coordinates, and Kuranishi's trick).
-/

public section

noncomputable section

open MeasureTheory Set Function Diffeomorph Filter Metric
open scoped ContDiff Manifold Distributions SchwartzMap Topology NNReal ENNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [Group G]
  {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

section Smoothing

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (ν : Measure G) [IsFiniteMeasure ν] [T2Space M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **The Haar average of an operator of order `-∞` has order `-∞`.** Let `M` be a compact
manifold of positive dimension with a measure `μ` that has smooth nonvanishing densities in the
charts, and let a compact manifold `G` act on `M` by diffeomorphisms `ρ g` preserving `μ`, with
smooth inverse action `(g, x) ↦ (ρ g)⁻¹ x`. For every finite measure `ν` on `G` and every operator
`P` of order `-∞`, the Haar average `u ↦ ∫ ((ρ g)_* P) u dν(g)`, whose integrand is integrable, is
an operator of order `-∞`. -/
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


end Smoothing

/-! ### Classical operators -/

section Classical

/-- The pushforward of a piece `r P χ` of `P` between two functions, at `x`, is the piece applied
to `u ∘ Φ` at `Φ⁻¹ x`. -/
private theorem pushforwardOperator_mulLeft_comp_comp_mulLeft_apply
    (Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)
    (f g u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    Φ.pushforwardOperator (LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g) u x =
      f (Φ.symm x) * P (g * compRightComplexAlgEquiv Φ u) (Φ.symm x) := by
  rw [pushforwardOperator_apply_apply]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply]

/-- The transition maps `y ↦ e((ρ g)⁻¹ (ρ g₀ (e⁻¹ y)))`, with `g` read in the chart of `G` at
`g₀`, are smooth jointly in `y` and the chart coordinate of `g` on the open set where they are
defined. -/
private theorem isOpen_and_contDiffOn_transition [TopologicalSpace G] [I.Boundaryless]
    [ChartedSpace H G] [IsManifold I ∞ G]
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (g₀ : G) :
    IsOpen ((e.target ×ˢ (extChartAt I g₀).target) ∩ (fun q : CoordinateSpace n × E ↦
        (ρ ((extChartAt I g₀).symm q.2)).symm (ρ g₀ (e.symm q.1))) ⁻¹' e.source) ∧
      ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × E ↦
        e ((ρ ((extChartAt I g₀).symm q.2)).symm (ρ g₀ (e.symm q.1))))
        ((e.target ×ˢ (extChartAt I g₀).target) ∩ (fun q : CoordinateSpace n × E ↦
          (ρ ((extChartAt I g₀).symm q.2)).symm (ρ g₀ (e.symm q.1))) ⁻¹' e.source) := by
  have h1 : ContMDiffOn 𝓘(ℝ, CoordinateSpace n × E) I ∞
      (fun q : CoordinateSpace n × E ↦ (extChartAt I g₀).symm q.2)
      (e.target ×ˢ (extChartAt I g₀).target) :=
    (contMDiffOn_extChartAt_symm g₀).comp contDiff_snd.contMDiff.contMDiffOn fun q hq ↦ hq.2
  have h2 : ContMDiffOn 𝓘(ℝ, CoordinateSpace n × E) 𝓘(ℝ, CoordinateSpace n) ∞
      (fun q : CoordinateSpace n × E ↦ ρ g₀ (e.symm q.1)) (e.target ×ˢ (extChartAt I g₀).target) :=
    (ρ g₀).contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
      contDiff_fst.contMDiff.contMDiffOn fun q hq ↦ hq.1)
  have hΦ := hρ.comp_contMDiffOn (h1.prodMk h2)
  refine ⟨hΦ.continuousOn.isOpen_inter_preimage (e.open_target.prod
    (isOpen_extChartAt_target g₀)) e.open_source, contMDiffOn_iff_contDiffOn.1 ?_⟩
  exact (contMDiffOn_of_mem_maximalAtlas he).comp (hΦ.mono inter_subset_left) fun q hq ↦ hq.2

/-- **The transition maps near `g₀` as homeomorphisms close to the identity.** For a compact set
`L` in the target of a chart `e` and `δ > 0`, there are homeomorphisms `κ p` of `ℝⁿ`, smooth in
`(y, p)` with inverses continuous in `(z, p)`, moving points by at most `δ` and with invertible
derivatives and averaged derivatives (`hadamardFactor`), such that for `g` near `g₀` the
transition map `y ↦ e((ρ g)⁻¹ (ρ g₀ (e⁻¹ y)))` is defined on `L` and agrees there with `κ (c g)`,
where `c` is the chart of `G` at `g₀`. -/
private theorem exists_homeomorph_family_transition [TopologicalSpace G]
    [FiniteDimensional ℝ E] [I.Boundaryless] [ChartedSpace H G]
    [IsManifold I ∞ G] (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) {L : Set (CoordinateSpace n)}
    (hL : IsCompact L) (hLt : L ⊆ e.target) {δ : ℝ} (hδ : 0 < δ) (g₀ : G) :
    ∃ κ : E → CoordinateSpace n ≃ₜ CoordinateSpace n,
      ContDiff ℝ ∞ (fun q : CoordinateSpace n × E ↦ κ q.2 q.1) ∧ (∀ p, ContDiff ℝ ∞ (κ p).symm) ∧
      Continuous (fun q : CoordinateSpace n × E ↦ (κ q.2).symm q.1) ∧
      (∀ p z, dist ((κ p).symm z) z ≤ δ) ∧ (∀ p z, IsUnit (fderiv ℝ (κ p) z)) ∧
      (∀ p x z, IsUnit (hadamardFactor (κ p) z x)) ∧
      ∀ᶠ g in 𝓝 g₀, g ∈ (extChartAt I g₀).source ∧ ∀ y ∈ L,
        (ρ g).symm (ρ g₀ (e.symm y)) ∈ e.source ∧
          κ (extChartAt I g₀ g) y = e ((ρ g).symm (ρ g₀ (e.symm y))) := by
  set c := extChartAt I g₀
  obtain ⟨hO, hF⟩ := isOpen_and_contDiffOn_transition hρ he g₀
  have hcg₀ : c.symm (c g₀) = g₀ := extChartAt_to_inv g₀
  have hLO : ∀ y ∈ L, (y, c g₀) ∈ (e.target ×ˢ c.target) ∩ (fun q : CoordinateSpace n × E ↦
      (ρ (c.symm q.2)).symm (ρ g₀ (e.symm q.1))) ⁻¹' e.source := fun y hy ↦
    ⟨⟨hLt hy, mem_extChartAt_target g₀⟩, by
      simp only [mem_preimage, hcg₀, Diffeomorph.symm_apply_apply]
      exact e.map_target (hLt hy)⟩
  have hF₀ : ∀ᶠ y in 𝓝ˢ L, e ((ρ (c.symm (c g₀))).symm (ρ g₀ (e.symm y))) = y := by
    filter_upwards [e.open_target.mem_nhdsSet.2 hLt] with y hy
    rw [hcg₀, Diffeomorph.symm_apply_apply, e.right_inv hy]
  obtain ⟨W, hW, κ, hκ, hκsymm, hκs, hκF, hκδ, hκu, hκh⟩ :=
    exists_homeomorph_family_eq_of_eventually_eq_id hO hF hL hLO hF₀ hδ
  refine ⟨κ, hκ, hκsymm, hκs, fun p z ↦ ?_, hκu, hκh, ?_⟩
  · have := hκδ p ((κ p).symm z)
    rwa [Homeomorph.apply_symm_apply, ← dist_eq_norm, dist_comm] at this
  -- The transition maps are defined on `L` for `g` near `g₀`, by compactness of `L`.
  have hev : ∀ᶠ g in 𝓝 g₀, ∀ y ∈ L, (ρ g).symm (ρ g₀ (e.symm y)) ∈ e.source := by
    refine hL.eventually_forall_mem_of_continuousWithinAt
      (F := fun g y ↦ (ρ g).symm (ρ g₀ (e.symm y))) (subset_univ _) e.open_source
      (fun y hy ↦ (hρ.continuous.continuousAt.comp (continuousAt_fst.prodMk
        ((ρ g₀).continuous.continuousAt.comp ((e.continuousAt_symm (hLt hy)).comp
          continuousAt_snd)))).continuousWithinAt) fun y hy ↦ ?_
    simpa using e.map_target (hLt hy)
  filter_upwards [extChartAt_source_mem_nhds (I := I) g₀,
    (continuousAt_extChartAt g₀).preimage_mem_nhds hW, hev] with g hgc hgW hg
  refine ⟨hgc, fun y hy ↦ ⟨hg y hy, ?_⟩⟩
  rw [hκF _ hgW y hy, c.left_inv hgc]

/-- The input of `P` in the transported piece: if a Schwartz function `v` satisfies
`v (κ z) = u (ρ g₀ (e⁻¹ z))` near the support of `χ`, for a homeomorphism `κ` moving points by at
most `δ` that is the transition map `y ↦ e((ρ g)⁻¹ (ρ g₀ (e⁻¹ y)))` on `L`, then
`(χ v) ∘ e = χ · (u ∘ ρ g)` on `M`. -/
private theorem complexCutoffPullback_ofContDiff_eq_mul_compRight [T2Space M]
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    {g₀ g : G} {κ : CoordinateSpace n ≃ₜ CoordinateSpace n} {L : Set (CoordinateSpace n)} {δ : ℝ}
    (hκL : ∀ y ∈ L, (ρ g).symm (ρ g₀ (e.symm y)) ∈ e.source ∧
      κ y = e ((ρ g).symm (ρ g₀ (e.symm y))))
    (hκδ : ∀ z, dist (κ.symm z) z ≤ δ) (hδχ : cthickening δ (tsupport χ) ⊆ L)
    {v : 𝓢(CoordinateSpace n, ℂ)}
    (hv : ∀ z ∈ cthickening δ (tsupport χ), v (κ z) = u (ρ g₀ (e.symm z))) :
    e.complexCutoffPullback he χ (ContMDiffMap.ofContDiff v (v.smooth ⊤)) =
      e.complexCutoffPullback he χ 1 * compRightComplexAlgEquiv (ρ g) u := by
  ext p
  rw [ContMDiffMap.coe_mul, Pi.mul_apply]
  by_cases hps : p ∈ e.source
  · rw [OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hps,
      OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hps,
      ContMDiffMap.coe_ofContDiff, compRightComplexAlgEquiv_apply]
    by_cases hpχ : χ (e p) = 0
    · simp [hpχ]
    -- The point `z = κ⁻¹ (e p)` is within `δ` of `supp χ`, and `(ρ g)⁻¹ (ρ g₀ (e⁻¹ z)) = p`.
    set z := κ.symm (e p)
    have hzδ : z ∈ cthickening δ (tsupport χ) :=
      mem_cthickening_of_dist_le z (e p) δ _ (subset_tsupport _ hpχ) (hκδ _)
    obtain ⟨hzs, hzκ⟩ := hκL z (hδχ hzδ)
    have hHz : (ρ g).symm (ρ g₀ (e.symm z)) = p :=
      e.injOn hzs hps (by rw [← hzκ, κ.apply_symm_apply])
    have hvp : v (e p) = u (ρ g p) := by
      rw [← κ.apply_symm_apply (e p), hv z hzδ, ← hHz, Diffeomorph.apply_symm_apply]
    rw [hvp]
    simp
  · rw [OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem he _ _ hps,
      OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem he _ _ hps]
    simp

/-- **The transported piece, pointwise.** Let `a` be the symbol of the chart compression of `P` by
cutoffs `r`, `χ` in a chart `e`, and `T = r P χ`. Let `κ` be a homeomorphism moving points by at
most `δ` that agrees on `L` with the transition map `y ↦ e((ρ g)⁻¹ (ρ g₀ (e⁻¹ y)))`, where `L`
contains the `δ`-thickenings of the supports of `r` and `χ`, and assume that `(ρ g)⁻¹ ∘ ρ g₀` maps
no point outside `e⁻¹(L)` into `e⁻¹(supp r)`. Then at `ρ g₀ y`, for `y` in the chart source,
`(ρ g)_* T` applied to `u` is `φ'(e y) Op(a) v (κ (e y))`, for any `φ'` equal to `1` on `L` and any
Schwartz function `v` with `v (κ z) = u (ρ g₀ (e⁻¹ z))` near the support of `χ`. -/
private theorem pushforwardOperator_mulLeft_comp_comp_mulLeft_apply_eq_smul [T2Space M] {m : ℝ}
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he r χ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) {g₀ g : G}
    {κ : CoordinateSpace n ≃ₜ CoordinateSpace n} {L : Set (CoordinateSpace n)} {δ : ℝ}
    (hκL : ∀ y ∈ L, (ρ g).symm (ρ g₀ (e.symm y)) ∈ e.source ∧
      κ y = e ((ρ g).symm (ρ g₀ (e.symm y))))
    (hgr : ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r → y ∈ e.source ∧ e y ∈ L)
    (hκδ : ∀ z, dist (κ.symm z) z ≤ δ) (hδr : cthickening δ (tsupport r) ⊆ L)
    (hδχ : cthickening δ (tsupport χ) ⊆ L) {φ' : CoordinateSpace n → ℝ}
    (hφ' : ∀ z ∈ L, φ' z = 1) {v : 𝓢(CoordinateSpace n, ℂ)}
    (hv : ∀ z ∈ cthickening δ (tsupport χ), v (κ z) = u (ρ g₀ (e.symm z))) {y : M}
    (hy : y ∈ e.source) :
    (ρ g).pushforwardOperator (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) u (ρ g₀ y) =
      φ' (e y) • quantizeSchwartzValue a.toSymbol.coefficient v (κ (e y)) := by
  rw [pushforwardOperator_mulLeft_comp_comp_mulLeft_apply]
  by_cases hyL : e y ∈ L
  · -- The transported quantization is the compression of `P` at `(ρ g)⁻¹ (ρ g₀ y)`.
    obtain ⟨hzs, hκy⟩ := hκL (e y) hyL
    rw [e.left_inv hy] at hzs hκy
    rw [hκy, ha]
    simp [hφ' _ hyL, OpenPartialHomeomorph.complexChartCompression_apply, e.left_inv hzs,
      OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hzs,
      complexCutoffPullback_ofContDiff_eq_mul_compRight he χ u hκL hκδ hδχ hv]
  · -- Both sides vanish, since `e y` is farther than `δ` from the support of `r`.
    have hr0 : e.complexCutoffPullback he r 1 ((ρ g).symm (ρ g₀ y)) = 0 := by
      by_contra h
      exact hyL (hgr y ((e.tsupport_complexCutoffPullback_subset he r 1 (subset_tsupport _ h)))).2
    have hq0 : quantizeSchwartzValue a.toSymbol.coefficient v (κ (e y)) = 0 := by
      rw [ha, OpenPartialHomeomorph.complexChartCompression_apply]
      by_cases hr : r (κ (e y)) = 0
      · rw [hr, zero_smul]
      refine absurd (hδr (mem_cthickening_of_dist_le (e y) (κ (e y)) δ _ (subset_tsupport _ hr)
        ?_)) hyL
      simpa using hκδ (κ (e y))
    rw [hr0, zero_mul, hq0, smul_zero]

/-- Off the chart source, the transported piece vanishes at `ρ g₀ y` when `(ρ g)⁻¹ ∘ ρ g₀` maps
no point outside the chart source into `e⁻¹(supp r)`. -/
private theorem pushforwardOperator_mulLeft_comp_comp_mulLeft_apply_eq_zero [T2Space M]
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    {g₀ g : G} (hgr : ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r → y ∈ e.source) {y : M}
    (hy : y ∉ e.source) :
    (ρ g).pushforwardOperator (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
      LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) u (ρ g₀ y) = 0 := by
  rw [pushforwardOperator_mulLeft_comp_comp_mulLeft_apply]
  by_cases hr0 : e.complexCutoffPullback he r 1 ((ρ g).symm (ρ g₀ y)) = 0
  · rw [hr0, zero_mul]
  · exact absurd (hgr y (e.tsupport_complexCutoffPullback_subset he r 1 (subset_tsupport _ hr0)))
      hy

/-- **The weighted average of the transported piece, at one point.** In the setting of
`pushforwardOperator_mulLeft_comp_comp_mulLeft_apply_eq_smul`, with homeomorphisms `κ g` for the
`g` in the support of a weight `θ ≥ 0`, let `v g = (ψ uA) ∘ (κ g)⁻¹` with
`uA = ψ' · (u ∘ ρ g₀) ∘ e⁻¹`, where `ψ = 1` near the `δ`-thickening of `supp χ` and `ψ' = 1` on
`supp ψ`. If the average of
`Op(a) (v g) (κ g (e y))` against `θ ν` is `Op(b) uA (e y)`, then the pushforward by `ρ g₀` of the
chart quantization of `b` at `ρ g₀ y` is the weighted average of `(ρ g)_* (r P χ)` there. -/
private theorem integrable_and_pushforwardOperator_chartQuantization_eq_integral [T2Space M]
    [TopologicalSpace G] [MeasurableSpace G]
    (ν : Measure G) {m : ℝ}
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a b : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he r χ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    {g₀ : G} {κ : G → CoordinateSpace n ≃ₜ CoordinateSpace n} {L : Set (CoordinateSpace n)}
    {δ : ℝ} (hδr : cthickening δ (tsupport r) ⊆ L) (hδχ : cthickening δ (tsupport χ) ⊆ L)
    (hκδ : ∀ g z, dist ((κ g).symm z) z ≤ δ) {θ : G → ℝ} (hθ0 : ∀ g, 0 ≤ θ g)
    (hθm : Measurable fun g ↦ (θ g).toNNReal)
    (hgood : ∀ g ∈ tsupport θ, (∀ y ∈ L, (ρ g).symm (ρ g₀ (e.symm y)) ∈ e.source ∧
      κ g y = e ((ρ g).symm (ρ g₀ (e.symm y)))) ∧
      ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r → y ∈ e.source ∧ e y ∈ L)
    {ψ ψ' φ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hψ : ∀ z ∈ cthickening δ (tsupport χ), ψ z = 1) (hψ' : ∀ z ∈ tsupport ψ, ψ' z = 1)
    (hφ' : ∀ z ∈ L, φ' z = 1) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : M)
    {v : G → 𝓢(CoordinateSpace n, ℂ)} (hv : ∀ g z, v g z = ψ ((κ g).symm z) •
      e.cutoffPushforwardSchwartz he ψ' (compRightComplexAlgEquiv (ρ g₀) u) ((κ g).symm z))
    (hint : Integrable (fun g ↦ quantizeSchwartzValue a.toSymbol.coefficient (v g) (κ g (e y)))
      (ν.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)))
    (heq : ∫ g, quantizeSchwartzValue a.toSymbol.coefficient (v g) (κ g (e y))
        ∂(ν.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)) =
      quantizeSchwartzValue b.toSymbol.coefficient
        (e.cutoffPushforwardSchwartz he ψ' (compRightComplexAlgEquiv (ρ g₀) u)) (e y)) :
    Integrable (fun g ↦ θ g • (ρ g).pushforwardOperator (LinearMap.mulLeft ℂ
      (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ
        (e.complexCutoffPullback he χ 1)) u (ρ g₀ y)) ν ∧
      (ρ g₀).pushforwardOperator (e.chartQuantization he φ' ψ' b) u (ρ g₀ y) =
        ∫ g, θ g • (ρ g).pushforwardOperator (LinearMap.mulLeft ℂ
          (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ
            (e.complexCutoffPullback he χ 1)) u (ρ g₀ y) ∂ν := by
  rw [pushforwardOperator_apply_apply, Diffeomorph.symm_apply_apply]
  by_cases hys : y ∈ e.source
  swap
  · -- Off the chart source both sides vanish.
    have h0 (g : G) : θ g • (ρ g).pushforwardOperator (LinearMap.mulLeft ℂ
        (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ
          (e.complexCutoffPullback he χ 1)) u (ρ g₀ y) = 0 := by
      by_cases hg : g ∈ tsupport θ
      · rw [pushforwardOperator_mulLeft_comp_comp_mulLeft_apply_eq_zero he r χ u
          (fun y hy ↦ ((hgood g hg).2 y hy).1) hys, smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]
    refine ⟨(integrable_zero G ℂ ν).congr (.of_forall fun g ↦ (h0 g).symm), ?_⟩
    rw [e.chartQuantization_apply_of_notMem he φ' ψ' b _ hys]
    exact (integral_eq_zero_of_ae (.of_forall h0)).symm
  -- On the chart source, the integrand is `θ(g) φ'(e y) Op(a) (v g) (κ g (e y))`.
  have hpt (g : G) : θ g • (ρ g).pushforwardOperator (LinearMap.mulLeft ℂ
      (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ
        (e.complexCutoffPullback he χ 1)) u (ρ g₀ y) =
      (θ g).toNNReal • (φ' (e y) • quantizeSchwartzValue a.toSymbol.coefficient (v g)
        (κ g (e y))) := by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hθ0 g)]
    by_cases hg : g ∈ tsupport θ
    · rw [pushforwardOperator_mulLeft_comp_comp_mulLeft_apply_eq_smul he ha u (hgood g hg).1
        (hgood g hg).2 (hκδ g) hδr hδχ hφ' (fun z hz ↦ ?_) hys]
      simp [hv, hψ z hz, hψ' z (subset_tsupport _ (by simp [hψ z hz])),
        OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply]
    · rw [image_eq_zero_of_notMem_tsupport hg, zero_smul, zero_smul]
  refine ⟨((integrable_withDensity_iff_integrable_smul hθm).1 (hint.smul (φ' (e y)))).congr
    (.of_forall fun g ↦ (hpt g).symm), ?_⟩
  rw [e.chartQuantization_apply_of_mem he φ' ψ' b _
      (OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply he ψ' _) hys, ← heq,
    ← integral_smul, integral_withDensity_eq_integral_smul hθm]
  exact integral_congr_ae (.of_forall fun g ↦ (hpt g).symm)

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace G] [ChartedSpace H G]
  [IsManifold I ∞ G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (ν : Measure G) [IsFiniteMeasure ν]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
/-- **The transition data near `g₀`.** For cutoffs `r`, `χ` in a chart `e`, there are a compact set
`L` in the chart target containing the `δ`-thickenings of the supports of `r` and `χ`, the
homeomorphisms `κ` of `exists_homeomorph_family_transition` for `L` and `δ`, and an open
neighbourhood `U` of `g₀` on which the transition maps agree with `κ` on `L` and `(ρ g)⁻¹ ∘ ρ g₀`
maps no point outside `e⁻¹(L)` into `e⁻¹(supp r)`. -/
private theorem exists_transition_data
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (g₀ : G) :
    ∃ L : Set (CoordinateSpace n), IsCompact L ∧ L ⊆ e.target ∧ ∃ δ : ℝ,
      cthickening δ (tsupport r) ⊆ L ∧ cthickening δ (tsupport χ) ⊆ L ∧
      ∃ κ : E → CoordinateSpace n ≃ₜ CoordinateSpace n,
        ContDiff ℝ ∞ (fun q : CoordinateSpace n × E ↦ κ q.2 q.1) ∧ (∀ p, ContDiff ℝ ∞ (κ p).symm) ∧
        Continuous (fun q : CoordinateSpace n × E ↦ (κ q.2).symm q.1) ∧
        (∀ p z, dist ((κ p).symm z) z ≤ δ) ∧ (∀ p z, IsUnit (fderiv ℝ (κ p) z)) ∧
        (∀ p x z, IsUnit (hadamardFactor (κ p) z x)) ∧ ∃ U : Set G, IsOpen U ∧ g₀ ∈ U ∧
          ∀ g ∈ U, g ∈ (extChartAt I g₀).source ∧ (∀ y ∈ L,
            (ρ g).symm (ρ g₀ (e.symm y)) ∈ e.source ∧
              κ (extChartAt I g₀ g) y = e ((ρ g).symm (ρ g₀ (e.symm y)))) ∧
            ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r → y ∈ e.source ∧ e y ∈ L := by
  have hKrχ := r.hasCompactSupport.isCompact.union χ.hasCompactSupport.isCompact
  obtain ⟨L, hL, hLint, hLt⟩ := exists_compact_between hKrχ e.open_target
    (union_subset r.tsupport_subset χ.tsupport_subset)
  obtain ⟨δ, hδ, hδL⟩ := hKrχ.exists_cthickening_subset_open isOpen_interior hLint
  obtain ⟨κ, hκ, hκsymm, hκs, hκδ, hκu, hκh, hev⟩ :=
    exists_homeomorph_family_transition hρ he hL hLt hδ g₀
  have hCΩ : e.symm '' tsupport r ⊆ e.source ∩ e ⁻¹' interior L := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨e.map_target (r.tsupport_subset hy), ?_⟩
    rw [mem_preimage, e.right_inv (r.tsupport_subset hy)]
    exact hLint (.inl hy)
  -- Near `g₀`, `(ρ g)⁻¹ ∘ ρ g₀` maps the compact set `M \ e⁻¹(interior L)` off `e⁻¹(supp r)`.
  have hev₂ : ∀ᶠ g in 𝓝 g₀, ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r →
      y ∈ e.source ∩ e ⁻¹' interior L := by
    refine ((e.continuousOn.isOpen_inter_preimage e.open_source
      isOpen_interior).isClosed_compl.isCompact.eventually_forall_mem_of_continuousWithinAt
      (F := fun g y ↦ (ρ g).symm (ρ g₀ y)) (subset_univ _)
      (e.isCompact_symm_image_tsupport r).isClosed.isOpen_compl
      (fun y _ ↦ (hρ.continuous.comp (continuous_fst.prodMk
        ((ρ g₀).continuous.comp continuous_snd))).continuousWithinAt)
      fun y hy ↦ ?_).mono fun g hg y hy ↦ by_contra fun h ↦ hg y h hy
    simpa using fun h ↦ hy (hCΩ h)
  refine ⟨L, hL, hLt, δ,
    ((cthickening_subset_of_subset δ subset_union_left).trans hδL).trans interior_subset,
    ((cthickening_subset_of_subset δ subset_union_right).trans hδL).trans interior_subset,
    κ, hκ, hκsymm, hκs, hκδ, hκu, hκh, _, isOpen_interior,
    mem_interior_iff_mem_nhds.2 (hev.and hev₂), fun g hg ↦ ?_⟩
  obtain ⟨⟨hgc, hgL⟩, hgr⟩ := interior_subset hg
  exact ⟨hgc, hgL, fun y hy ↦ ⟨(hgr y hy).1, interior_subset (hgr y hy).2⟩⟩

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ G] [T2Space G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
open Classical in
/-- The principal symbol of `a` transported by `κ_p`, at the chart coordinate `p` of `g` at `g₀`,
read at the chart point of `(ρ g₀)⁻¹ x` and the chart frequency of `ξ ∘ d(ρ g₀)` and multiplied by
the cutoffs `φ' ψ' ψ` there; it is `0` when `(ρ g₀)⁻¹ x` lies outside the chart `e`. -/
private def transportedChartPrincipalSymbol {m : ℝ}
    {e : OpenPartialHomeomorph M (CoordinateSpace n)} (g₀ : G)
    (φ' ψ' ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m)
    (κ : E → CoordinateSpace n ≃ₜ CoordinateSpace n) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (g : G) : ℂ :=
  if (ρ g₀).symm x ∈ e.source then
    ((φ' (e ((ρ g₀).symm x)) * ψ' (e ((ρ g₀).symm x)) * ψ (e ((ρ g₀).symm x)) : ℝ) : ℂ) *
      a.principal.coefficient (κ (extChartAt I g₀ g) (e ((ρ g₀).symm x)),
        ContinuousLinearMap.adjoint
          (Ring.inverse (fderiv ℝ (κ (extChartAt I g₀ g)) (e ((ρ g₀).symm x))))
          ((InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
            ((ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g₀)
              ((ρ g₀).symm x))).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n) e ((ρ g₀).symm x)).inverse))) 1
    else 0

omit [CompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ G] [T2Space G] in
/-- **The principal symbol of a moved chart quantization of an averaged symbol.** Let `b` be a
classical symbol whose principal symbol is `ψ` times the average against `θ ν'` of the principal
symbol of `a` transported by homeomorphisms `κ_p`, at the chart coordinates `p = ι g` of the group
elements `g` near `g₀`. Then the principal symbol of the pushforward by `ρ g₀` of the chart
quantization `Op_e(b)` at `(x, ξ)` is the same average of `φ' ψ' ψ` times the transported principal
symbol of `a`, read at `(ρ g₀)⁻¹ x` and the chart frequency of `ξ ∘ d(ρ g₀)`. -/
private theorem classicalPrincipalSymbol_pushforwardOperator_chartQuantization_eq_integral
    {m : ℝ} {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (g₀ : G)
    (φ' ψ' ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {a b : ClassicalSymbol n ℂ ℂ m}
    {κ : E → CoordinateSpace n ≃ₜ CoordinateSpace n}
    (hκ : ContDiff ℝ ∞ fun q : CoordinateSpace n × E ↦ κ q.2 q.1)
    (hκu : ∀ p z, IsUnit (fderiv ℝ (κ p) z)) (ν' : Measure G) [IsFiniteMeasure ν'] {θ : G → ℝ}
    (hθc : Continuous θ) (hθ0 : ∀ g, 0 ≤ θ g) {ι : G → E} (hι : Continuous ι)
    (hιc : ∀ g ∈ tsupport θ, ι g = extChartAt I g₀ g)
    (hbσ : ∀ z η, b.principal.coefficient (z, η) = ψ z • ∫ g, a.principal.coefficient
      (κ (ι g) z, ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ (ι g)) z)) η)
        ∂(ν'.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞))) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol m ((ρ g₀).pushforwardOperator (e.chartQuantization he φ' ψ' b)) x ξ =
      ∫ g, θ g • transportedChartPrincipalSymbol (ρ := ρ) (I := I) g₀ φ' ψ' ψ a κ x ξ g ∂ν' := by
  unfold transportedChartPrincipalSymbol
  have hθm : Measurable fun g ↦ (θ g).toNNReal := hθc.measurable.real_toNNReal
  have : IsFiniteMeasure (ν'.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity_ofReal
      (hθc.integrable_of_hasCompactSupport (.of_compactSpace _)).hasFiniteIntegral
  -- Read the principal symbol of the pushforward at `(ρ g₀)⁻¹ x`, and that of `Op_e(b)` from
  -- the principal symbol of `b`.
  rw [classicalPrincipalSymbol_pushforwardOperator_apply]
  by_cases h : (ρ g₀).symm x ∈ e.source
  swap
  · simp only [h, ite_false, smul_zero, integral_zero]
    exact e.classicalPrincipalSymbol_chartQuantization_of_notMem he φ' ψ' b h _
  have hint : Integrable (fun g ↦ a.principal.coefficient (κ (ι g) (e ((ρ g₀).symm x)),
      ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ (ι g)) (e ((ρ g₀).symm x))))
        ((InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g₀)
            ((ρ g₀).symm x))).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n) e ((ρ g₀).symm x)).inverse))))
      (ν'.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)) :=
    ((a.principal.continuous_coefficient_adjoint_ringInverse_fderiv (κ := fun p ↦ κ p)
      (hκ.of_le (by simp)) (fun p ↦ hκu p _) _).comp hι).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [e.classicalPrincipalSymbol_chartQuantization he φ' ψ' b h, hbσ,
    _root_.smul_apply, ContinuousLinearMap.integral_apply hint 1,
    integral_withDensity_eq_integral_smul hθm, ← integral_smul, ← integral_const_mul]
  -- Off the support of `θ` both integrands vanish; on it `ι` is the chart of `G` at `g₀`.
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  by_cases hg : g ∈ tsupport θ
  · simp only [hιc g hg, NNReal.smul_def, Real.coe_toNNReal _ (hθ0 g),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  · simp [image_eq_zero_of_notMem_tsupport hg]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ G] [T2Space G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
/-- The transported chart principal symbol `transportedChartPrincipalSymbol` is continuous in `g`
on the source of the chart of `G` at `g₀`. -/
private theorem continuousOn_transportedChartPrincipalSymbol {m : ℝ}
    {e : OpenPartialHomeomorph M (CoordinateSpace n)} (g₀ : G)
    (φ' ψ' ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m)
    {κ : E → CoordinateSpace n ≃ₜ CoordinateSpace n}
    (hκ : ContDiff ℝ ∞ fun q : CoordinateSpace n × E ↦ κ q.2 q.1)
    (hκu : ∀ p z, IsUnit (fderiv ℝ (κ p) z)) {U : Set G} (hU : U ⊆ (extChartAt I g₀).source)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    ContinuousOn (transportedChartPrincipalSymbol (ρ := ρ) (I := I) g₀ φ' ψ' ψ a κ x ξ) U := by
  unfold transportedChartPrincipalSymbol
  split_ifs
  · exact continuousOn_const.mul
      (((a.principal.continuous_coefficient_adjoint_ringInverse_fderiv (κ := fun p ↦ κ p)
        (hκ.of_le (by simp)) (fun p ↦ hκu p _) _).clm_apply continuous_const).comp_continuousOn
          ((continuousOn_extChartAt g₀).mono hU))
  · exact continuousOn_const

/-- **The Haar average of a chart piece, near one group element.** Let `P` be a classical
pseudodifferential operator of order `m` and `T = r P χ` its piece between two cutoffs `r`, `χ`
in a chart `e`. Every `g₀ ∈ G` has an open neighbourhood `U` with the following property. For every
finite measure `ν'` on `G` and every continuous `θ ≥ 0` supported in `U`, the weighted average
`u ↦ ∫ θ(g) ((ρ g)_* T) u dν'(g)` is a classical pseudodifferential operator of order `m`, with
integrable integrand, and its principal symbol at `(x, ξ)` is `∫ θ(g) H(x, ξ, g) dν'(g)` for a
function `H` continuous in `g ∈ U` that depends neither on `ν'` nor on `θ`.

Near `g₀` the transition maps `y ↦ e((ρ g)⁻¹ (ρ g₀ (e⁻¹ y)))` agree on a compact neighbourhood
`L` of the supports of `r` and `χ` with homeomorphisms `κ_p` close to the identity, smooth in the
chart coordinate `p` of `g` (`exists_transition_data`). Moved back by `ρ g₀`, the weighted average
is an average of transported chart quantizations of the symbol `a` of `T`, which is the
quantization of a classical symbol `b` of order `m`
(`TauCeti.ClassicalSymbol.exists_integral_quantizeSchwartzValue_comp_eq`). So the weighted average
is the pushforward by `ρ g₀` of a chart quantization of `b`
(`integrable_and_pushforwardOperator_chartQuantization_eq_integral`), whose principal symbol is
read from that of `b`, the average of the principal symbols of `a` transported by the `κ_p`. -/
private theorem exists_isOpen_forall_exists_mem_classical_integral_smul {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) (g₀ : G) :
    ∃ U : Set G, IsOpen U ∧ g₀ ∈ U ∧
      ∃ H : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → G → ℂ,
        (∀ x ξ, ContinuousOn (H x ξ) U) ∧
        ∀ (ν' : Measure G) [IsFiniteMeasure ν'] (θ : G → ℝ), Continuous θ → (∀ g, 0 ≤ θ g) →
          tsupport θ ⊆ U → ∃ Q ∈ classicalPseudodifferentialOperators m,
            (∀ u x, Integrable (fun g ↦ θ g • (ρ g).pushforwardOperator
                (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
                  LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) u x) ν' ∧
              Q u x = ∫ g, θ g • (ρ g).pushforwardOperator
                (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
                  LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) u x ∂ν') ∧
            ∀ x ξ, classicalPrincipalSymbol m Q x ξ = ∫ g, θ g • H x ξ g ∂ν' := by
  obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hP).2 e he r χ
  obtain ⟨K, hK, haK⟩ := Symbol.hasCompactSpatialSupport_iff.1
    (hasCompactSpatialSupport_of_eq_complexChartCompression he ha)
  obtain ⟨L, hL, hLt, δ, hδr, hδχ, κ, hκ, hκsymm, hκs, hκδ, hκu, hκh, U, hUo, hgU, hU⟩ :=
    exists_transition_data hρ he r χ g₀
  -- Cutoffs: `ψ = 1` near the `δ`-thickening of `supp χ`, `ψ' = 1` near `supp ψ`, `φ' = 1` on `L`.
  obtain ⟨ψ, hψ1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) χ.hasCompactSupport.isCompact.cthickening (hδχ.trans hLt)
  obtain ⟨ψ', hψ'1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  obtain ⟨φ', hφ'1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) hL hLt
  refine ⟨U, hUo, hgU, transportedChartPrincipalSymbol (ρ := ρ) (I := I) g₀ φ' ψ' ψ a κ,
    continuousOn_transportedChartPrincipalSymbol g₀ φ' ψ' ψ a hκ hκu fun g hg ↦ (hU g hg).1,
    fun ν' _ θ hθc hθ0 hθU ↦ ?_⟩
  -- A continuous `ι : G → E` equal to the chart of `G` at `g₀` on the support of `θ`.
  obtain ⟨ι, hι⟩ := ContinuousMap.exists_restrict_eq (isClosed_tsupport θ)
    ⟨fun g ↦ extChartAt I g₀ g.val,
      ((continuousOn_extChartAt g₀).mono fun g hg ↦ (hU g (hθU hg)).1).domRestrict⟩
  have hιc (g : G) (hg : g ∈ tsupport θ) : ι g = extChartAt I g₀ g := DFunLike.congr_fun hι ⟨g, hg⟩
  have : IsFiniteMeasure (ν'.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity_ofReal
      (hθc.integrable_of_hasCompactSupport (.of_compactSpace _)).hasFiniteIntegral
  obtain ⟨b, hbσ, hb⟩ := ClassicalSymbol.exists_integral_quantizeSchwartzValue_comp_eq a hK haK
    (ν'.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)) κ hκ hκs ι.continuous ψ.contDiff
    ψ.hasCompactSupport (fun y z _ ↦ hκu _ z) fun y x _ z _ ↦ hκh _ x z
  refine ⟨(ρ g₀).pushforwardOperator (e.chartQuantization he φ' ψ' b),
    pushforwardOperator_mem_classicalPseudodifferentialOperators _
      (e.chartQuantization_mem_classicalPseudodifferentialOperators he φ' ψ' b),
    fun u x ↦ ?_, fun x ξ ↦ ?_⟩
  · obtain ⟨y, rfl⟩ : ∃ y, ρ g₀ y = x := ⟨(ρ g₀).symm x, (ρ g₀).apply_symm_apply x⟩
    -- The inputs `v g = (ψ uA) ∘ (κ (ι g))⁻¹`, as Schwartz functions.
    set uA := e.cutoffPushforwardSchwartz he ψ' (compRightComplexAlgEquiv (ρ g₀) u)
    have hvs (g : G) :=
      (ψ.contDiff.comp (hκsymm (ι g))).smul ((uA.smooth ⊤).comp (hκsymm (ι g)))
    set v : G → 𝓢(CoordinateSpace n, ℂ) := fun g ↦
      ((ψ.hasCompactSupport.comp_homeomorph (κ (ι g)).symm).smul_right).toSchwartzMap (hvs g)
    obtain ⟨hint, heq⟩ := hb uA v (fun g z ↦ by simp [v, Homeomorph.symm_apply_apply]) (e y)
    exact integrable_and_pushforwardOperator_chartQuantization_eq_integral ν' he ha hδr hδχ
      (fun g ↦ hκδ (ι g)) hθ0 hθc.measurable.real_toNNReal (fun g hg ↦ by
        rw [hιc g hg]; exact (hU g (hθU hg)).2) (fun z hz ↦ hψ1.self_of_nhdsSet z hz)
      (fun z hz ↦ hψ'1.self_of_nhdsSet z hz) (fun z hz ↦ hφ'1.self_of_nhdsSet z hz) u y
      (fun g z ↦ by simp [v, uA, OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply]) hint heq
  exact classicalPrincipalSymbol_pushforwardOperator_chartQuantization_eq_integral he g₀ φ' ψ' ψ hκ
    hκu ν' hθc hθ0 ι.continuous hιc hbσ x ξ

/-- **The principal symbol of the Haar average of a chart piece, near one group element.** In the
situation of `exists_isOpen_forall_exists_mem_classical_integral_smul`, the principal symbol of the
moved piece `(ρ g)_* T` depends continuously on `g ∈ U`, and that of a weighted average is the
weighted average of these principal symbols: the function `H` there is the principal symbol of
`(ρ g₁)_* T` at every `g₁ ∈ U`, since averaging against the Dirac measure at `g₁` with a weight
equal to `1` at `g₁` gives `(ρ g₁)_* T` itself. -/
private theorem exists_isOpen_continuousOn_forall_exists_mem_classical_integral_smul {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) (g₀ : G) :
    ∃ U : Set G, IsOpen U ∧ g₀ ∈ U ∧
      (∀ x ξ, ContinuousOn (fun g ↦ classicalPrincipalSymbol m ((ρ g).pushforwardOperator
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ) U) ∧
      ∀ (ν' : Measure G) [IsFiniteMeasure ν'] (θ : G → ℝ), Continuous θ → (∀ g, 0 ≤ θ g) →
        tsupport θ ⊆ U → ∃ Q ∈ classicalPseudodifferentialOperators m,
          (∀ u x, Integrable (fun g ↦ θ g • (ρ g).pushforwardOperator
              (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
                LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) u x) ν' ∧
            Q u x = ∫ g, θ g • (ρ g).pushforwardOperator
              (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
                LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) u x ∂ν') ∧
          ∀ x ξ, classicalPrincipalSymbol m Q x ξ = ∫ g, θ g • classicalPrincipalSymbol m
            ((ρ g).pushforwardOperator (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ
              P ∘ₗ LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ ∂ν' := by
  obtain ⟨U, hUo, hgU, H, hH, hU⟩ :=
    exists_isOpen_forall_exists_mem_classical_integral_smul hP he r χ hρ g₀
  -- On `U`, `H` is the principal symbol of the moved piece: average against a Dirac measure.
  have hHU (g : G) (hg : g ∈ U) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      classicalPrincipalSymbol m ((ρ g).pushforwardOperator
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ = H x ξ g := by
    obtain ⟨θ, hθU, hθ1, hθ01⟩ := exists_tsupport_one_of_isOpen_isClosed hUo
      isClosed_closure.isCompact isClosed_singleton (singleton_subset_iff.2 hg)
    obtain ⟨Q, -, hQ, hQσ⟩ := hU (Measure.dirac g) θ θ.continuous (fun g ↦ (hθ01 g).1) hθU
    have hθg : θ g = 1 := hθ1 rfl
    have hQg : Q = (ρ g).pushforwardOperator
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) :=
      LinearMap.ext fun u ↦ ContMDiffMap.ext fun x ↦ by
        rw [(hQ u x).2, integral_dirac, hθg, one_smul]
    rw [← hQg, hQσ, integral_dirac, hθg, one_smul]
  refine ⟨U, hUo, hgU, fun x ξ ↦ (hH x ξ).congr fun g hg ↦ hHU g hg x ξ,
    fun ν' _ θ hθc hθ0 hθU ↦ ?_⟩
  obtain ⟨Q, hQ, hQeq, hQσ⟩ := hU ν' θ hθc hθ0 hθU
  refine ⟨Q, hQ, hQeq, fun x ξ ↦ ?_⟩
  rw [hQσ]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  by_cases hg : θ g = 0
  · simp [hg]
  · rw [hHU g (hθU (subset_tsupport _ hg)) x ξ]

/-- The principal symbol of the moved piece `(ρ g)_* (r P χ)` of a classical pseudodifferential
operator `P` depends continuously on `g ∈ G`. -/
private theorem continuous_classicalPrincipalSymbol_pushforwardOperator_mulLeft_comp_comp_mulLeft
    {m : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    Continuous fun g ↦ classicalPrincipalSymbol m ((ρ g).pushforwardOperator
      (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ := by
  choose U hUo hgU hUc _ using
    exists_isOpen_continuousOn_forall_exists_mem_classical_integral_smul hP he r χ hρ
  exact continuous_iff_continuousAt.2 fun g ↦ (hUc g x ξ).continuousAt ((hUo g).mem_nhds (hgU g))

/-- **The Haar average of a chart piece.** For a classical pseudodifferential operator `P` of
order `m` and cutoffs `r`, `χ` in a chart `e`, the Haar average of the piece `T = r P χ` is a
classical pseudodifferential operator of order `m`, with integrable integrand, whose principal
symbol is the average of the principal symbols of the moved pieces `(ρ g)_* T`: a partition of
unity on the compact group subordinate to the neighbourhoods of
`exists_isOpen_continuousOn_forall_exists_mem_classical_integral_smul` splits it into finitely
many weighted averages. -/
private theorem exists_mem_classical_integral_pushforwardOperator_mulLeft_comp_comp_mulLeft
    {m : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) :
    ∃ Q ∈ classicalPseudodifferentialOperators m, (∀ u x,
      Integrable (fun g ↦ (ρ g).pushforwardOperator
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) u x) ν ∧
      Q u x = ∫ g, (ρ g).pushforwardOperator
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) u x ∂ν) ∧
      ∀ x ξ, classicalPrincipalSymbol m Q x ξ = ∫ g, classicalPrincipalSymbol m
        ((ρ g).pushforwardOperator (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ ∂ν := by
  set T := LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
    LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)
  choose U hUo hgU _ hU using
    exists_isOpen_continuousOn_forall_exists_mem_classical_integral_smul hP he r χ hρ
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun g _ ↦ mem_iUnion.2 ⟨g, hgU g⟩
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i : t ↦ U i)
    (fun i ↦ hUo i) fun g hg ↦ by
      obtain ⟨i, hi, hgi⟩ := mem_iUnion₂.1 (ht hg)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hgi⟩
  choose Q hQ hQeq hQσ using fun i : t ↦ hU i ν (f i) (f i).continuous (f.nonneg i) (hf i)
  have hsplit (F : G → ℂ) (g : G) : F g = ∑ i, f i g • F g := by
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_fintype, f.sum_eq_one (mem_univ g), one_smul]
  refine ⟨∑ i, Q i, Submodule.sum_mem _ fun i _ ↦ hQ i, fun u x ↦ ?_, fun x ξ ↦ ?_⟩
  · have hs : (fun g ↦ (ρ g).pushforwardOperator T u x) =
        fun g ↦ ∑ i, f i g • (ρ g).pushforwardOperator T u x :=
      funext (hsplit fun g ↦ (ρ g).pushforwardOperator T u x)
    rw [hs]
    refine ⟨integrable_finsetSum _ fun i _ ↦ (hQeq i u x).1, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ (hQeq i u x).1]
    simp [Finset.sum_apply, fun i ↦ (hQeq i u x).2]
  · have hc := continuous_classicalPrincipalSymbol_pushforwardOperator_mulLeft_comp_comp_mulLeft
      hP he r χ hρ x ξ
    have hint : ∀ i ∈ (Finset.univ : Finset t), Integrable
        (fun g ↦ f i g • classicalPrincipalSymbol m ((ρ g).pushforwardOperator T) x ξ) ν :=
      fun i _ ↦ ((f i).continuous.smul hc).integrable_of_hasCompactSupport (.of_compactSpace _)
    calc classicalPrincipalSymbol m (∑ i, Q i) x ξ
        = ∑ i, ∫ g, f i g • classicalPrincipalSymbol m ((ρ g).pushforwardOperator T) x ξ ∂ν := by
          rw [classicalPrincipalSymbol_sum _ fun i _ ↦ hQ i]
          exact Finset.sum_congr rfl fun i _ ↦ hQσ i x ξ
      _ = ∫ g, ∑ i, f i g • classicalPrincipalSymbol m ((ρ g).pushforwardOperator T) x ξ ∂ν :=
          (integral_finsetSum _ hint).symm
      _ = ∫ g, classicalPrincipalSymbol m ((ρ g).pushforwardOperator T) x ξ ∂ν :=
          integral_congr_ae (.of_forall fun g ↦ (hsplit
            (fun g ↦ classicalPrincipalSymbol m ((ρ g).pushforwardOperator T) x ξ) g).symm)

/-! ### The principal symbol of the Haar average -/

omit [CompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace G]
  [ChartedSpace H G] [IsManifold I ∞ G] [T2Space G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
/-- For a splitting `P = ∑ i, rᵢ P χᵢ` of `P` into pieces in charts, the principal symbols of the
moved pieces `(ρ g)_* (rᵢ P χᵢ)` at `(x, ξ)` add up to the moved principal symbol
`σ_m(P)((ρ g)⁻¹ x, ξ ∘ d(ρ g))`. -/
private theorem sum_classicalPrincipalSymbol_pushforwardOperator_mulLeft_comp_comp_mulLeft
    {m : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m) {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (hsplit : P = ∑ i, LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (φ i) 1) ∘ₗ P ∘ₗ
      LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (ψ i) 1))
    (g : G) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    ∑ i, classicalPrincipalSymbol m ((ρ g).pushforwardOperator
        (LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (φ i) 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (ψ i) 1))) x ξ =
      classicalPrincipalSymbol m P ((ρ g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g)
          ((ρ g).symm x))) := by
  rw [← classicalPrincipalSymbol_sum _ fun i _ ↦
    pushforwardOperator_mem_classicalPseudodifferentialOperators _
      (mulLeft_comp_mem_classicalPseudodifferentialOperators
        (comp_mulLeft_mem_classicalPseudodifferentialOperators hP _) _), ← map_sum, ← hsplit,
    classicalPrincipalSymbol_pushforwardOperator_apply]

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- **The moved principal symbol is continuous in the group element.** Let a compact boundaryless
manifold `G` act on a compact manifold `M` by diffeomorphisms `ρ g`, with smooth inverse action
`(g, x) ↦ (ρ g)⁻¹ x`. For a classical pseudodifferential operator `P` of order `m`, a point `x`
and a covector `ξ ∈ T*ₓM`, the principal symbol `σ_m(P)((ρ g)⁻¹ x, ξ ∘ d(ρ g))` of the pushforward
`(ρ g)_* P` at `(x, ξ)` is a continuous function of `g`. -/
theorem continuous_classicalPrincipalSymbol_symm_comp_mfderiv {m : ℝ}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hP : P ∈ classicalPseudodifferentialOperators m) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    Continuous fun g ↦ classicalPrincipalSymbol m P ((ρ g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x))) := by
  -- In dimension `0` the function is `0`.
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact continuous_const.congr fun g ↦ (classicalPrincipalSymbol_eq_zero_of_subsingleton _ _).symm
  have : NeZero n := ⟨hn.ne'⟩
  -- The private piece lemmas average against a measure on `G`; use the Borel structure.
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  -- Split `P` exactly into finitely many pieces `rᵢ P χᵢ` in charts.
  obtain ⟨ι, _, e, he, φ, ψ, hsplit⟩ :=
    exists_forall_eq_sum_mulLeft_comp_comp_mulLeft (E := CoordinateSpace n) (M := M)
  simp_rw [← sum_classicalPrincipalSymbol_pushforwardOperator_mulLeft_comp_comp_mulLeft hP he φ ψ
    (hsplit P)]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_classicalPrincipalSymbol_pushforwardOperator_mulLeft_comp_comp_mulLeft hP (he i)
      (φ i) (ψ i) hρ x ξ

/-- **The principal symbol of the Haar average.** Let a compact boundaryless manifold `G` act on a
compact manifold `M` by diffeomorphisms `ρ g`, with smooth inverse action
`(g, x) ↦ (ρ g)⁻¹ x`, and let `ν` be a finite measure on `G`, such as its normalized Haar measure.
If `Q` is the Haar average `u ↦ ∫ ((ρ g)_* P) u dν(g)` of a classical pseudodifferential operator
`P` of order `m`, then its principal symbol is the average of the principal symbol of `P` over the
action of `G` on the cotangent bundle:

`σ_m(Q)(x, ξ) = ∫ σ_m(P)((ρ g)⁻¹ x, ξ ∘ d(ρ g)) dν(g)`,

where the integrand is continuous in `g`
(`TauCeti.continuous_classicalPrincipalSymbol_symm_comp_mfderiv`). -/
theorem classicalPrincipalSymbol_eq_integral_of_apply_eq_integral {m : ℝ}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol m Q x ξ = ∫ g, classicalPrincipalSymbol m P ((ρ g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x)))
        ∂ν := by
  -- In dimension `0` both sides are `0`.
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [classicalPrincipalSymbol_eq_zero_of_subsingleton]
    exact (integral_eq_zero_of_ae (.of_forall fun g ↦
      classicalPrincipalSymbol_eq_zero_of_subsingleton _ _)).symm
  have : NeZero n := ⟨hn.ne'⟩
  -- Split `P` exactly into finitely many pieces `Tᵢ = rᵢ P χᵢ` in charts, and average each piece.
  obtain ⟨ι, _, e, he, φ, ψ, hsplit⟩ :=
    exists_forall_eq_sum_mulLeft_comp_comp_mulLeft (E := CoordinateSpace n) (M := M)
  choose QT hQT hQTeq hQTσ using fun i ↦
    exists_mem_classical_integral_pushforwardOperator_mulLeft_comp_comp_mulLeft ν hP (he i) (φ i)
      (ψ i) hρ
  have hpush (g : G) : (ρ g).pushforwardOperator P = ∑ i, (ρ g).pushforwardOperator
      (LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (φ i) 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (ψ i) 1)) := by
    rw [← map_sum, ← hsplit P]
  -- `Q` is the sum of the averages of the pieces.
  have hQsum : Q = ∑ i, QT i := LinearMap.ext fun u ↦ ContMDiffMap.ext fun y ↦ by
    rw [hQ, integral_congr_ae (.of_forall fun g ↦ by rw [hpush g])]
    simp only [LinearMap.sum_apply, ContMDiffMap.coe_sum, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hQTeq i u y).1]
    exact Finset.sum_congr rfl fun i _ ↦ ((hQTeq i u y).2).symm
  rw [hQsum, classicalPrincipalSymbol_sum _ fun i _ ↦ hQT i,
    Finset.sum_congr rfl fun i _ ↦ hQTσ i x ξ, ← integral_finsetSum _ fun i _ ↦
      (continuous_classicalPrincipalSymbol_pushforwardOperator_mulLeft_comp_comp_mulLeft hP (he i)
        (φ i) (ψ i) hρ x ξ).integrable_of_hasCompactSupport (.of_compactSpace _)]
  exact integral_congr_ae (.of_forall fun g ↦
    sum_classicalPrincipalSymbol_pushforwardOperator_mulLeft_comp_comp_mulLeft hP he φ ψ (hsplit P)
      g x ξ)

omit [IsFiniteMeasure ν] in
/-- **Haar averaging fixes invariant principal symbols.** If the principal symbol of a classical
pseudodifferential operator `P` of order `m` is invariant under the cotangent action of `G`,
`σ_m(P)(ρ g y, ξ) = σ_m(P)(y, ξ ∘ d(ρ g)_y)`, then the Haar average `u ↦ ∫ ((ρ g)_* P) u dν(g)` for
a probability measure `ν`, such as the normalized Haar measure, has the same principal symbol as
`P`. -/
theorem classicalPrincipalSymbol_eq_of_apply_eq_integral_of_forall_eq [IsProbabilityMeasure ν]
    {m : ℝ}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hσ : ∀ (g : G) (y : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (ρ g y) →L[ℝ] ℝ),
      classicalPrincipalSymbol m P (ρ g y) ξ =
        classicalPrincipalSymbol m P y
          (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) y)))
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol m Q x ξ = classicalPrincipalSymbol m P x ξ := by
  have h (g : G) : classicalPrincipalSymbol m P ((ρ g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x))) =
        classicalPrincipalSymbol m P x ξ := by
    have h := hσ g ((ρ g).symm x) ξ
    rw [(ρ g).apply_symm_apply] at h
    exact h.symm
  rw [classicalPrincipalSymbol_eq_integral_of_apply_eq_integral ν hρ hP hQ, integral_congr_ae
    (.of_forall h)]
  simp

/-- **Haar averaging preserves positive principal symbols.** If the principal symbol of a classical
pseudodifferential operator `P` of order `m` has positive real part at every nonzero covector, so
does the principal symbol of its Haar average `u ↦ ∫ ((ρ g)_* P) u dν(g)` for a nonzero finite
measure `ν`. -/
theorem re_classicalPrincipalSymbol_pos_of_apply_eq_integral [NeZero ν] {m : ℝ}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hpos : ∀ (y : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ξ ≠ 0 →
      0 < (classicalPrincipalSymbol m P y ξ).re)
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    0 < (classicalPrincipalSymbol m Q x ξ).re := by
  have hc := continuous_classicalPrincipalSymbol_symm_comp_mfderiv hρ hP x ξ
  rw [classicalPrincipalSymbol_eq_integral_of_apply_eq_integral ν hρ hP hQ,
    ← RCLike.re_to_complex, ← integral_re (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [RCLike.re_to_complex]
  have hpos' (g : G) : 0 < (classicalPrincipalSymbol m P ((ρ g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g)
        ((ρ g).symm x)))).re :=
    hpos _ _ fun h ↦ hξ (((ρ g).comp_mfderiv_eq_zero_iff (by simp) _).1 h)
  rw [integral_pos_iff_support_of_nonneg (fun g ↦ (hpos' g).le)
    ((Complex.continuous_re.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)),
    Function.support_eq_univ fun g ↦ (hpos' g).ne']
  exact Measure.measure_univ_pos.2 (NeZero.ne ν)

/-- **Haar averaging preserves positive ellipticity.** If the principal symbol of a classical
pseudodifferential operator `P` of order `m` has positive real part at every nonzero covector,
then its Haar average `u ↦ ∫ ((ρ g)_* P) u dν(g)` for a nonzero finite measure `ν` is elliptic. -/
theorem isClassicalElliptic_of_apply_eq_integral [NeZero ν] {m : ℝ}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hpos : ∀ (y : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ξ ≠ 0 →
      0 < (classicalPrincipalSymbol m P y ξ).re)
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) :
    IsClassicalElliptic m Q :=
  isClassicalElliptic_iff.2 fun _ ↦ isClassicalEllipticAt_iff.2 fun _ hξ h ↦
    (re_classicalPrincipalSymbol_pos_of_apply_eq_integral ν hρ hP hpos hQ hξ).ne'
      (by rw [h, Complex.zero_re])

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **The Haar average of a classical pseudodifferential operator is classical.** Let `M` be a
compact manifold of positive dimension with a measure `μ` that has smooth nonvanishing densities in
the charts, and let a compact boundaryless manifold `G` act on `M` by diffeomorphisms `ρ g`
preserving `μ`, with smooth inverse action `(g, x) ↦ (ρ g)⁻¹ x`; for instance a compact Lie group
acting smoothly and preserving a Riemannian volume. For every finite measure `ν` on `G`, such as
its normalized Haar measure, and every classical pseudodifferential operator `P` of order `m`, the
Haar average `u ↦ ∫ ((ρ g)_* P) u dν(g)`, whose integrand is integrable, is a classical
pseudodifferential operator of order `m`. -/
theorem exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator
    [NeZero n] [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hμρ : ∀ g, MeasurePreserving (ρ g) μ μ)
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    {m : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m) :
    ∃ Q ∈ classicalPseudodifferentialOperators m, ∀ u x,
      Integrable (fun g ↦ (ρ g).pushforwardOperator P u x) ν ∧
        Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν := by
  -- Cutoffs `rₓ` in charts adding up to `1`, `χₓ = 1` near `supp rₓ` and `ψₓ = 1` near `supp χₓ`.
  have he (x : M) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) x
  obtain ⟨s, r, hr⟩ := exists_sum_complexCutoffPullback_eq_one
    (fun x : M ↦ chartAt (CoordinateSpace n) x) he (mem_chart_source _)
  choose χ hχ _ using fun x ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(chartAt (CoordinateSpace n) x).target, (chartAt (CoordinateSpace n) x).open_target⟩)
    (r x).hasCompactSupport.isCompact (r x).tsupport_subset
  choose ψ hψ _ using fun x ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(chartAt (CoordinateSpace n) x).target, (chartAt (CoordinateSpace n) x).open_target⟩)
    (χ x).hasCompactSupport.isCompact (χ x).tsupport_subset
  choose a ha using fun x ↦ (mem_classicalPseudodifferentialOperators_iff.1 hP).2 _ (he x) (r x)
    (χ x)
  have hχ' (x : M) : EqOn (χ x) 1 (tsupport (r x)) := fun z hz ↦ (hχ x).self_of_nhdsSet z hz
  have hψ' (x : M) : EqOn (ψ x) 1 (tsupport (χ x)) := fun z hz ↦ (hψ x).self_of_nhdsSet z hz
  -- The chart quantization of `aₓ` is the piece `rₓ P χₓ`, so `P - ∑ₓ rₓ P χₓ` has order `-∞`.
  have hR := sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators hP hr
    (fun x _ ↦ hχ x) (fun x _ ↦ ha x) (fun x _ ↦ hχ' x) fun x _ ↦ hψ' x
  rw [Finset.sum_congr rfl fun x _ ↦
    (chartAt _ x).chartQuantization_eq_mulLeft_comp_comp_mulLeft (he x) (ha x) (hχ' x) (hψ' x)]
    at hR
  choose QT hQT hQTeq _ using fun x ↦
    exists_mem_classical_integral_pushforwardOperator_mulLeft_comp_comp_mulLeft ν hP (he x) (r x)
      (χ x) hρ
  obtain ⟨QR, hQR, hQReq⟩ :=
    exists_mem_smoothingPseudodifferentialOperators_apply_eq_integral_pushforwardOperator ν hμ hμρ
      hρ hR
  refine ⟨∑ x ∈ s, QT x + QR, add_mem (Submodule.sum_mem _ fun x _ ↦ hQT x)
    (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m hQR),
    fun u y ↦ ?_⟩
  have hi := integrable_finsetSum s fun x _ ↦ (hQTeq x u y).1
  have hsplit (g : G) : (ρ g).pushforwardOperator P u y = ∑ x ∈ s,
      (ρ g).pushforwardOperator (LinearMap.mulLeft ℂ ((chartAt _ x).complexCutoffPullback (he x)
        (r x) 1) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ ((chartAt _ x).complexCutoffPullback (he x) (χ x) 1))
          u y +
      (ρ g).pushforwardOperator (P - ∑ x ∈ s, LinearMap.mulLeft ℂ
        ((chartAt _ x).complexCutoffPullback (he x) (r x) 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ ((chartAt _ x).complexCutoffPullback (he x) (χ x) 1)) u y := by
    simp [map_sub, map_sum]
  refine ⟨(hi.add (hQReq u y).1).congr (.of_forall fun g ↦ (hsplit g).symm), ?_⟩
  rw [integral_congr_ae (.of_forall hsplit), integral_add hi (hQReq u y).1,
    integral_finsetSum s fun x _ ↦ (hQTeq x u y).1, ← (hQReq u y).2]
  simp [Finset.sum_apply, fun x ↦ (hQTeq x u y).2]

end Classical

end TauCeti
