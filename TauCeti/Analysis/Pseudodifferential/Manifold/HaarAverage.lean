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
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Complex.Tietze
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.NearIdentity
import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Average
import TauCeti.Analysis.Pseudodifferential.Manifold.SymbolQuantization
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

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
  a compact Lie group;
* `TauCeti.classicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral`: **its principal
  symbol is the average of the principal symbol of `P` over the action of `G` on the cotangent
  bundle,**

  `σ_m(avg(P))(x, ξ) = ∫ σ_m(P)((ρ g)⁻¹ x, ξ ∘ d(ρ g)_{(ρ g)⁻¹ x}) dν(g)`,

  whose integrand is integrable (`TauCeti.integrable_classicalPrincipalSymbol_symm_apply`). This is
  the compact-group form of `TauCeti.classicalPrincipalSymbol_averageMap`. So if the principal
  symbol of `P` is invariant under the action, that of `avg(P)` is `ν(G) σ_m(P)`
  (`TauCeti.classicalPrincipalSymbol_eq_measureReal_univ_smul_of_forall_apply_eq_integral`): for
  the normalized Haar measure, averaging makes `P` equivariant without changing its principal
  symbol.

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

Kuranishi's trick also gives the principal symbol of the averaged symbol: it is the average of the
principal symbol of the chart symbol of `r_x P χ_x` transported by the cotangent maps of the
transition maps `κ`. Since `κ` is the transition map `e ∘ (ρ g)⁻¹ ∘ ρ g₀ ∘ e⁻¹`, the chain rule
reads these transported principal symbols on `M` as the principal symbols of the
`(ρ g)_* (r_x P χ_x)` (`TauCeti.classicalPrincipalSymbol_pushforwardOperator`). They depend
continuously on `g`, hence are integrable. Adding up over the partition of unity and over the
chart pieces, and since operators of order `-∞` have principal symbol `0`, the principal symbol of
the Haar average is the average of the principal symbols of the `(ρ g)_* P`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (the operators
  of order `-∞` are those with smooth kernels; Theorem 18.1.17, invariance of the classical
  operators under changes of coordinates and of their principal symbols, and Kuranishi's trick).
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

/-- A covector `ζ` at `y`, read as a frequency in a chart `e` at `y` and transported by the inverse
adjoint of the derivative of `e ∘ Φ ∘ e⁻¹` at `e y`, is the covector `ζ ∘ d(Φ⁻¹)_x` at
`x = Φ y` read in `e`: the chain rule for the chart `e ∘ Φ⁻¹`. -/
private theorem innerSL_adjoint_ringInverse_fderiv_comp_mvfderiv
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) {x y : M}
    (hxy : Φ.symm x = y) (hx : x ∈ e.source) (hy : y ∈ e.source)
    (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ) :
    (innerSL ℝ (ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (e ∘ Φ ∘ e.symm) (e y)))
        ((InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ζ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e y).inverse)))).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x) =
      ζ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) Φ.symm x) := by
  subst hxy
  have he' : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  -- The chart `e₁ = e ∘ Φ⁻¹`, whose transition map to `e` is `e ∘ Φ ∘ e⁻¹`.
  set e₁ := Φ.symm.toHomeomorph.transOpenPartialHomeomorph e
  have he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp)
      (Φ.symm.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl he)
  have hx₁ : x ∈ e₁.source := by simpa [e₁] using hy
  have he₁x : e₁ x = e (Φ.symm x) := by simp [e₁]
  have htr : (e₁.symm.trans e : CoordinateSpace n → CoordinateSpace n) = e ∘ Φ ∘ e.symm := by
    funext z
    simp [e₁]
  have hchain : mvfderiv 𝓘(ℝ, CoordinateSpace n) e₁ x =
      (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (Φ.symm x)).comp
        (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) Φ.symm x) :=
    (Φ.symm.isLocalDiffeomorph x).mvfderiv_comp (by simp) e
  rw [← he₁x, ← htr, ← toDual_symm_comp_inverse_mvfderiv he₁ he' hx₁ hx,
    innerSL_toDual_symm_comp_inverse_mvfderiv he' hx, hchain, ← ContinuousLinearMap.comp_assoc,
    innerSL_toDual_symm_comp_inverse_mvfderiv he' hy]

/-- The chain rule `mfderiv_comp_of_eq` read on a covector `ξ` at `Φ₀ y`: if `F = Φ₀ ∘ Ψ` and
`Ψ x = y`, then `(ξ ∘ dΦ₀_y) ∘ dΨ_x = ξ ∘ dF_x`. The point equation is substituted before the
derivatives are composed, so that `ξ ∘ dΦ₀_y` is read at `Ψ x`. -/
private theorem comp_mfderiv_comp_mfderiv_of_eq {Φ₀ Ψ F : M → M} {x y : M} (h : Ψ x = y)
    (hF : F = Φ₀ ∘ Ψ) (hΦ₀ : MDifferentiableAt 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) Φ₀ y)
    (hΨ : MDifferentiableAt 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) Ψ x)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (Φ₀ y) →L[ℝ] ℝ) :
    (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) Φ₀ y)).comp
        (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) Ψ x) =
      ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) F x) := by
  subst h hF
  rw [mfderiv_comp x hΦ₀ hΨ, ContinuousLinearMap.comp_assoc]

/-- For homeomorphisms `κ g` of `ℝⁿ` with invertible derivatives, depending continuously on `g`
together with their derivatives at a point `z`, the principal symbol of a classical symbol `a`,
transported to `κ g z` and the frequency `(Dκ_g(z)*)⁻¹ η`, depends continuously on `g`. -/
private theorem continuous_coefficient_principal_adjoint_ringInverse_fderiv {m : ℝ} {X : Type*}
    [TopologicalSpace X] (a : ClassicalSymbol n ℂ ℂ m)
    {κ : X → CoordinateSpace n ≃ₜ CoordinateSpace n} {z η : CoordinateSpace n}
    (hκc : ∀ z, Continuous fun g ↦ κ g z) (hκd : ∀ z, Continuous fun g ↦ fderiv ℝ (κ g) z)
    (hκu : ∀ g z, IsUnit (fderiv ℝ (κ g) z)) :
    Continuous fun g ↦ a.principal.coefficient (κ g z,
      ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ g) z)) η) 1 := by
  by_cases hη : η = 0
  · simpa [hη] using continuous_const
  have hinv : Continuous fun g ↦ Ring.inverse (fderiv ℝ (κ g) z) :=
    continuous_iff_continuousAt.2 fun g ↦ ContinuousAt.comp' (g := Ring.inverse)
      (by rw [← (hκu g z).unit_spec]; exact NormedRing.inverse_continuousAt _)
      (hκd z).continuousAt
  -- The transported frequency is nonzero, since the inverse adjoint of `Dκ_g(z)` is invertible.
  have hne (g : X) : ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ g) z)) η ≠ 0 := by
    intro h
    obtain ⟨u, hu⟩ := (hκu g z).ringInverse.star
    rw [ContinuousLinearMap.star_eq_adjoint] at hu
    have hη' := congrArg (fun A : CoordinateSpace n →L[ℝ] CoordinateSpace n ↦ A η) u.inv_mul
    simp [hu, h] at hη'
    exact hη hη'.symm
  exact (a.principal.continuousOn_coefficient.comp_continuous ((hκc z).prodMk
    ((ContinuousLinearMap.adjoint.continuous.comp hinv).clm_apply continuous_const)) hne).clm_apply
    continuous_const

/-- **The transported principal symbol, at one group element.** In the setting of
`pushforwardOperator_mulLeft_comp_comp_mulLeft_apply_eq_smul`, let `ψ = 1` on the `δ`-thickening
of the support of `χ`, with support in the interior of `L`. For `y` in the chart source and a
covector `ξ` at `ρ g₀ y`, let `η` be the frequency of the covector `ξ ∘ d(ρ g₀)_y` in the chart
`e`. Then the principal symbol of the symbol `a` of `T = r P χ`, at `κ (e y)` and the frequency
`(Dκ(e y)*)⁻¹ η`, times `ψ(e y)`, is the principal symbol of `(ρ g)_* T` at `(ρ g₀ y, ξ)`. -/
private theorem smul_coefficient_principal_eq_classicalPrincipalSymbol_pushforwardOperator
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he r χ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    {g₀ g : G} {κ : CoordinateSpace n ≃ₜ CoordinateSpace n} {L : Set (CoordinateSpace n)}
    {δ : ℝ} (hκL : ∀ y ∈ L, (ρ g).symm (ρ g₀ (e.symm y)) ∈ e.source ∧
      κ y = e ((ρ g).symm (ρ g₀ (e.symm y))))
    (hgr : ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r → y ∈ e.source ∧ e y ∈ L)
    (hκδ : ∀ z, dist (κ.symm z) z ≤ δ) (hδχ : cthickening δ (tsupport χ) ⊆ interior L)
    {ψ : CoordinateSpace n → ℝ} (hψ : ∀ z ∈ cthickening δ (tsupport χ), ψ z = 1)
    (hψL : tsupport ψ ⊆ interior L) {y : M} (hy : y ∈ e.source)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (ρ g₀ y) →L[ℝ] ℝ) :
    ψ (e y) • a.principal.coefficient (κ (e y), ContinuousLinearMap.adjoint
        (Ring.inverse (fderiv ℝ κ (e y))) ((InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g₀) y)).comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace n) e y).inverse))) 1 =
      classicalPrincipalSymbol m ((ρ g).pushforwardOperator (LinearMap.mulLeft ℂ
        (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ
          (e.complexCutoffPullback he χ 1))) (ρ g₀ y) ξ := by
  set w := (ρ g).symm (ρ g₀ y) with hw
  rw [classicalPrincipalSymbol_pushforwardOperator_apply,
    classicalPrincipalSymbol_mulLeft_comp_comp_mulLeft he r χ hP]
  -- On `L`, `κ` is the transition map, so `κ (e y) = e w`.
  have hκw (hyL : e y ∈ L) : w ∈ e.source ∧ κ (e y) = e w := by
    simpa [e.left_inv hy] using hκL (e y) hyL
  by_cases hrχ : e.complexCutoffPullback he r 1 w * e.complexCutoffPullback he χ 1 w = 0
  · -- Both sides vanish: the principal symbol of `a` at `e w` carries the factor `r χ (e w)`.
    rw [hrχ, zero_mul]
    by_cases hψy : ψ (e y) = 0
    · simp [hψy]
    obtain ⟨hws, hκ⟩ := hκw (interior_subset (hψL (subset_tsupport _ hψy)))
    have h0 : ((r (e w) * χ (e w) : ℝ) : ℂ) = 0 := by
      simpa [OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hws] using hrχ
    rw [hκ, coefficient_principal_eq_classicalPrincipalSymbol hP he r χ ha hws, h0]
    simp
  obtain ⟨hr0, hχ0⟩ := mul_ne_zero_iff.1 hrχ
  obtain ⟨-, hyL⟩ := hgr y (e.tsupport_complexCutoffPullback_subset he r 1 (subset_tsupport _ hr0))
  obtain ⟨hws, hκ⟩ := hκw hyL
  -- `e w` lies in the support of `χ`, and `e y = κ⁻¹ (e w)` within `δ` of it, so `ψ(e y) = 1`.
  have hχw : e w ∈ tsupport χ := by
    obtain ⟨z, hz, hzw⟩ := e.tsupport_complexCutoffPullback_subset he χ 1 (subset_tsupport _ hχ0)
    rwa [← hzw, e.right_inv (χ.tsupport_subset hz)]
  have hyδ : e y ∈ cthickening δ (tsupport χ) :=
    mem_cthickening_of_dist_le (e y) (e w) δ _ hχw (by simpa [← hκ] using hκδ (κ (e y)))
  rw [hψ _ hyδ, one_smul, hκ, coefficient_principal_eq_classicalPrincipalSymbol hP he r χ ha hws]
  -- Near `e y`, `κ` is the transition map `e ∘ Φ ∘ e⁻¹` for `Φ = (ρ g)⁻¹ ∘ ρ g₀`, which maps `y`
  -- to `w`, and `ρ g = ρ g₀ ∘ Φ⁻¹`.
  set Φ := (ρ g₀).trans (ρ g).symm
  have hfd : fderiv ℝ κ (e y) = fderiv ℝ (e ∘ Φ ∘ e.symm) (e y) :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
      (isOpen_interior.mem_nhds (hδχ hyδ)) fun z hz ↦ (hκL z (interior_subset hz)).2)
  have hcov := (innerSL_adjoint_ringInverse_fderiv_comp_mvfderiv Φ he (Φ.symm_apply_apply y) hws hy
    (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g₀) y))).trans
    (comp_mfderiv_comp_mfderiv_of_eq (Φ.symm_apply_apply y)
      (funext fun z ↦ ((ρ g₀).apply_symm_apply (ρ g z)).symm)
      ((ρ g₀).contMDiff.mdifferentiable (by simp) y)
      (Φ.symm.contMDiff.mdifferentiable (by simp) w) ξ)
  have hΦy : Φ y = w := rfl
  rw [← hfd, hΦy] at hcov
  rw [hcov, ← hw]
  simp [OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hws]

/-- Off the chart source, the principal symbol of the transported piece vanishes at `ρ g₀ y`,
against a weight `θ` such that `(ρ g)⁻¹ ∘ ρ g₀` maps no point outside the chart source into
`e⁻¹(supp r)` for `g` in the support of `θ`. -/
private theorem smul_classicalPrincipalSymbol_pushforwardOperator_eq_zero
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [TopologicalSpace G] {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {g₀ : G} {θ : G → ℝ}
    (hgr : ∀ g ∈ tsupport θ, ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r → y ∈ e.source)
    {y : M} (hy : y ∉ e.source) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (ρ g₀ y) →L[ℝ] ℝ)
    (g : G) :
    θ g • classicalPrincipalSymbol m ((ρ g).pushforwardOperator (LinearMap.mulLeft ℂ
      (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ
        (e.complexCutoffPullback he χ 1))) (ρ g₀ y) ξ = 0 := by
  by_cases hg : g ∈ tsupport θ
  · rw [classicalPrincipalSymbol_pushforwardOperator_apply,
      classicalPrincipalSymbol_mulLeft_comp_comp_mulLeft he r χ hP]
    have hr : e.complexCutoffPullback he r 1 ((ρ g).symm (ρ g₀ y)) = 0 := by
      by_contra h
      exact hy (hgr g hg y (e.tsupport_complexCutoffPullback_subset he r 1 (subset_tsupport _ h)))
    simp [hr]
  · rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]

/-- **The principal symbol of the weighted average of the transported piece.** In the setting of
`integrable_and_pushforwardOperator_chartQuantization_eq_integral`, let the homeomorphisms `κ g`
and their derivatives depend continuously on `g`, and let `b` be a classical symbol whose principal
symbol is `ψ` times the average against `θ ν` of the principal symbols of `a` transported by the
`κ g`, where `ψ = 1` on the `δ`-thickening of the support of `χ` and is supported in the interior
of `L`. Then the principal symbol of the pushforward by `ρ g₀` of the chart quantization of `b` is
the average of the principal symbols of the `(ρ g)_* (r P χ)` against `θ ν`, whose integrand is
integrable. -/
private theorem integrable_and_classicalPrincipalSymbol_pushforwardOperator_eq_integral
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (ν : Measure G) [IsFiniteMeasure ν] {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a b : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he r χ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    {g₀ : G} {κ : G → CoordinateSpace n ≃ₜ CoordinateSpace n} {L : Set (CoordinateSpace n)}
    {δ : ℝ} (hκc : ∀ z, Continuous fun g ↦ κ g z)
    (hκd : ∀ z, Continuous fun g ↦ fderiv ℝ (κ g) z) (hκu : ∀ g z, IsUnit (fderiv ℝ (κ g) z))
    (hκδ : ∀ g z, dist ((κ g).symm z) z ≤ δ) (hδχ : cthickening δ (tsupport χ) ⊆ interior L)
    {θ : G → ℝ} (hθc : Continuous θ) (hθ0 : ∀ g, 0 ≤ θ g)
    (hgood : ∀ g ∈ tsupport θ, (∀ y ∈ L, (ρ g).symm (ρ g₀ (e.symm y)) ∈ e.source ∧
      κ g y = e ((ρ g).symm (ρ g₀ (e.symm y)))) ∧
      ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r → y ∈ e.source ∧ e y ∈ L)
    {ψ ψ' φ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hψ : ∀ z ∈ cthickening δ (tsupport χ), ψ z = 1) (hψL : tsupport ψ ⊆ interior L)
    (hψ' : ∀ z ∈ tsupport ψ, ψ' z = 1) (hφ' : ∀ z ∈ L, φ' z = 1)
    (hb : ∀ z η, b.principal.coefficient (z, η) = ψ z • ∫ g, a.principal.coefficient (κ g z,
      ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ g) z)) η)
        ∂(ν.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)))
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    Integrable (fun g ↦ θ g • classicalPrincipalSymbol m ((ρ g).pushforwardOperator
      (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ
        (e.complexCutoffPullback he χ 1))) x ξ) ν ∧
      classicalPrincipalSymbol m ((ρ g₀).pushforwardOperator (e.chartQuantization he φ' ψ' b))
          x ξ =
        ∫ g, θ g • classicalPrincipalSymbol m ((ρ g).pushforwardOperator
          (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ
            (e.complexCutoffPullback he χ 1))) x ξ ∂ν := by
  obtain ⟨y, rfl⟩ : ∃ y, ρ g₀ y = x := ⟨(ρ g₀).symm x, (ρ g₀).apply_symm_apply x⟩
  rw [classicalPrincipalSymbol_pushforwardOperator]
  by_cases hys : y ∈ e.source
  swap
  · -- Off the chart source both sides vanish.
    have h0 := smul_classicalPrincipalSymbol_pushforwardOperator_eq_zero hP he r χ
      (fun g hg y hy ↦ ((hgood g hg).2 y hy).1) hys ξ
    refine ⟨(integrable_zero G ℂ ν).congr (.of_forall fun g ↦ (h0 g).symm), ?_⟩
    rw [e.classicalPrincipalSymbol_chartQuantization_of_notMem he φ' ψ' b hys]
    exact (integral_eq_zero_of_ae (.of_forall h0)).symm
  -- The transported principal symbols of `a`, at `e y` and the frequency `η` of `ξ ∘ d(ρ g₀)_y`.
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    ((ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g₀) y)).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace n) e y).inverse)
  set F : G → ℂ := fun g ↦ a.principal.coefficient (κ g (e y),
    ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ g) (e y))) η) 1
  have hpt (g : G) : θ g • classicalPrincipalSymbol m ((ρ g).pushforwardOperator
      (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ
        (e.complexCutoffPullback he χ 1))) (ρ g₀ y) ξ = θ g • (ψ (e y) • F g) := by
    by_cases hg : g ∈ tsupport θ
    · rw [← smul_coefficient_principal_eq_classicalPrincipalSymbol_pushforwardOperator hP he ha
        (hgood g hg).1 (hgood g hg).2 (hκδ g) hδχ hψ hψL hys ξ]
    · simp [image_eq_zero_of_notMem_tsupport hg]
  have hF : Continuous F :=
    continuous_coefficient_principal_adjoint_ringInverse_fderiv a hκc hκd hκu
  refine ⟨(Continuous.integrable_of_hasCompactSupport (f := fun g ↦ θ g • (ψ (e y) • F g))
    (hθc.smul (hF.const_smul (ψ (e y)))) (.of_compactSpace _)).congr
      (.of_forall fun g ↦ (hpt g).symm), ?_⟩
  have hid (g : G) : a.principal.coefficient (κ g (e y),
      ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ g) (e y))) η) =
      F g • ContinuousLinearMap.id ℂ ℂ :=
    ContinuousLinearMap.ext_ring (by simp [F])
  -- `φ' ψ' ψ = ψ` at `e y`, since `ψ' = 1` on the support of `ψ` and `φ' = 1` on `L`.
  have hψy : φ' (e y) * ψ' (e y) * ψ (e y) = ψ (e y) := by
    by_cases h : ψ (e y) = 0
    · simp [h]
    rw [hφ' _ (interior_subset (hψL (subset_tsupport _ h))), hψ' _ (subset_tsupport _ h)]
    ring
  rw [integral_congr_ae (.of_forall hpt),
    e.classicalPrincipalSymbol_chartQuantization he φ' ψ' b hys, hb,
    integral_congr_ae (.of_forall hid), integral_smul_const,
    integral_withDensity_eq_integral_smul hθc.measurable.real_toNNReal]
  have hψF : ∫ g, θ g • ψ (e y) • F g ∂ν = ψ (e y) • ∫ g, (θ g).toNNReal • F g ∂ν := by
    simp_rw [smul_comm (θ _) (ψ (e y))]
    simp only [NNReal.smul_def, fun g ↦ Real.coe_toNNReal _ (hθ0 g)]
    exact integral_smul _ _
  rw [hψF]
  simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, Complex.real_smul,
    smul_eq_mul, mul_one]
  rw [← mul_assoc, ← Complex.ofReal_mul, hψy]

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace G] [ChartedSpace H G]
  [IsManifold I ∞ G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (ν : Measure G) [IsFiniteMeasure ν]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space G] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
/-- **The transition data near `g₀`.** For cutoffs `r`, `χ` in a chart `e`, there are a compact set
`L` in the chart target whose interior contains the `δ`-thickenings of the supports of `r` and
`χ`, the homeomorphisms `κ` of `exists_homeomorph_family_transition` for `L` and `δ`, and an open
neighbourhood `U` of `g₀` on which the transition maps agree with `κ` on `L` and `(ρ g)⁻¹ ∘ ρ g₀`
maps no point outside `e⁻¹(L)` into `e⁻¹(supp r)`. -/
private theorem exists_transition_data
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (g₀ : G) :
    ∃ L : Set (CoordinateSpace n), IsCompact L ∧ L ⊆ e.target ∧ ∃ δ : ℝ,
      cthickening δ (tsupport r) ⊆ interior L ∧ cthickening δ (tsupport χ) ⊆ interior L ∧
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
    (cthickening_subset_of_subset δ subset_union_left).trans hδL,
    (cthickening_subset_of_subset δ subset_union_right).trans hδL,
    κ, hκ, hκsymm, hκs, hκδ, hκu, hκh, _, isOpen_interior,
    mem_interior_iff_mem_nhds.2 (hev.and hev₂), fun g hg ↦ ?_⟩
  obtain ⟨⟨hgc, hgL⟩, hgr⟩ := interior_subset hg
  exact ⟨hgc, hgL, fun y hy ↦ ⟨(hgr y hy).1, interior_subset (hgr y hy).2⟩⟩

/-- **The Haar average of a chart piece, near one group element.** Let `P` be a classical
pseudodifferential operator of order `m` and `T = r P χ` its piece between two cutoffs `r`, `χ`
in a chart `e`. Every `g₀ ∈ G` has an open neighbourhood `U` such that, for every continuous
`θ ≥ 0` supported in `U`, the weighted average `u ↦ ∫ θ(g) ((ρ g)_* T) u dν(g)` is a classical
pseudodifferential operator of order `m`, with integrable integrand, whose principal symbol is the
weighted average `∫ θ(g) σ_m((ρ g)_* T) dν(g)`, again with integrable integrand.

Near `g₀` the transition maps `y ↦ e((ρ g)⁻¹ (ρ g₀ (e⁻¹ y)))` agree on a compact neighbourhood
`L` of the supports of `r` and `χ` with homeomorphisms `κ_p` close to the identity, smooth in the
chart coordinate `p` of `g` (`exists_transition_data`). Moved back by `ρ g₀`, the weighted average
is an average of transported chart quantizations of the symbol `a` of `T`, which is the
quantization of a classical symbol `b` of order `m`
(`TauCeti.ClassicalSymbol.exists_integral_quantizeSchwartzValue_comp_eq`). So the weighted average
is the pushforward by `ρ g₀` of a chart quantization of `b`
(`integrable_and_pushforwardOperator_chartQuantization_eq_integral`), and the principal symbol of
`b` is the average of the transported principal symbols of `a`
(`integrable_and_classicalPrincipalSymbol_pushforwardOperator_eq_integral`). -/
private theorem exists_isOpen_forall_exists_mem_classical_integral_smul {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) (g₀ : G) :
    ∃ U : Set G, IsOpen U ∧ g₀ ∈ U ∧ ∀ θ : G → ℝ, Continuous θ → (∀ g, 0 ≤ θ g) →
      tsupport θ ⊆ U → ∃ Q ∈ classicalPseudodifferentialOperators m, (∀ u x,
        Integrable (fun g ↦ θ g • (ρ g).pushforwardOperator
          (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
            LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) u x) ν ∧
        Q u x = ∫ g, θ g • (ρ g).pushforwardOperator
          (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
            LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) u x ∂ν) ∧ ∀ x ξ,
        Integrable (fun g ↦ θ g • classicalPrincipalSymbol m ((ρ g).pushforwardOperator
          (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
            LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ) ν ∧
        classicalPrincipalSymbol m Q x ξ = ∫ g, θ g • classicalPrincipalSymbol m
          ((ρ g).pushforwardOperator (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
            LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ ∂ν := by
  obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1 hP).2 e he r χ
  obtain ⟨K, hK, haK⟩ := Symbol.hasCompactSpatialSupport_iff.1
    (hasCompactSpatialSupport_of_eq_complexChartCompression he ha)
  obtain ⟨L, hL, hLt, δ, hδr, hδχ, κ, hκ, hκsymm, hκs, hκδ, hκu, hκh, U, hUo, hgU, hU⟩ :=
    exists_transition_data hρ he r χ g₀
  refine ⟨U, hUo, hgU, fun θ hθc hθ0 hθU ↦ ?_⟩
  -- A continuous `ι : G → E` equal to the chart of `G` at `g₀` on the support of `θ`.
  obtain ⟨ι, hι⟩ := ContinuousMap.exists_restrict_eq (isClosed_tsupport θ)
    ⟨fun g ↦ extChartAt I g₀ g.val,
      ((continuousOn_extChartAt g₀).mono fun g hg ↦ (hU g (hθU hg)).1).domRestrict⟩
  have hιc (g : G) (hg : g ∈ tsupport θ) : ι g = extChartAt I g₀ g := DFunLike.congr_fun hι ⟨g, hg⟩
  have : IsFiniteMeasure (ν.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity_ofReal
      (hθc.integrable_of_hasCompactSupport (.of_compactSpace _)).hasFiniteIntegral
  -- Cutoffs: `ψ = 1` near the `δ`-thickening of `supp χ`, supported in the interior of `L`,
  -- `ψ' = 1` near `supp ψ`, `φ' = 1` on `L`.
  obtain ⟨ψ, -, hψ1, hψL⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) χ.hasCompactSupport.isCompact.cthickening isOpen_interior hδχ
    (interior_subset.trans hLt)
  obtain ⟨ψ', hψ'1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  obtain ⟨φ', hφ'1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) hL hLt
  obtain ⟨b, hbσ, hb⟩ := ClassicalSymbol.exists_integral_quantizeSchwartzValue_comp_eq a hK haK
    (ν.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)) κ hκ hκs ι.continuous ψ.contDiff
    ψ.hasCompactSupport (fun y z _ ↦ hκu _ z) fun y x _ z _ ↦ hκh _ x z
  have hgood (g : G) (hg : g ∈ tsupport θ) := hιc g hg ▸ (hU g (hθU hg)).2
  refine ⟨(ρ g₀).pushforwardOperator (e.chartQuantization he φ' ψ' b),
    pushforwardOperator_mem_classicalPseudodifferentialOperators _
      (e.chartQuantization_mem_classicalPseudodifferentialOperators he φ' ψ' b), fun u x ↦ ?_,
    integrable_and_classicalPrincipalSymbol_pushforwardOperator_eq_integral ν hP he ha
      (fun z ↦ hκ.continuous.comp (continuous_const.prodMk ι.continuous))
      (fun z ↦ ((hκ.comp (contDiff_snd.prodMk contDiff_fst)).fderiv (f := fun p x ↦ κ p x)
        (contDiff_const : ContDiff ℝ 0 fun _ : E ↦ z) (by simp)).continuous.comp ι.continuous)
      (fun g z ↦ hκu _ z) (fun g ↦ hκδ (ι g)) hδχ hθc hθ0 hgood
      (fun z hz ↦ hψ1.self_of_nhdsSet z hz) hψL (fun z hz ↦ hψ'1.self_of_nhdsSet z hz)
      (fun z hz ↦ hφ'1.self_of_nhdsSet z hz) hbσ⟩
  obtain ⟨y, rfl⟩ : ∃ y, ρ g₀ y = x := ⟨(ρ g₀).symm x, (ρ g₀).apply_symm_apply x⟩
  -- The inputs `v g = (ψ uA) ∘ (κ (ι g))⁻¹`, as Schwartz functions.
  set uA := e.cutoffPushforwardSchwartz he ψ' (compRightComplexAlgEquiv (ρ g₀) u)
  have hvs (g : G) := (ψ.contDiff.comp (hκsymm (ι g))).smul ((uA.smooth ⊤).comp (hκsymm (ι g)))
  set v : G → 𝓢(CoordinateSpace n, ℂ) := fun g ↦
    ((ψ.hasCompactSupport.comp_homeomorph (κ (ι g)).symm).smul_right).toSchwartzMap (hvs g)
  obtain ⟨hint, heq⟩ := hb uA v (fun g z ↦ by simp [v, Homeomorph.symm_apply_apply]) (e y)
  exact integrable_and_pushforwardOperator_chartQuantization_eq_integral ν he ha
    (hδr.trans interior_subset) (hδχ.trans interior_subset) (fun g ↦ hκδ (ι g)) hθ0
    hθc.measurable.real_toNNReal hgood (fun z hz ↦ hψ1.self_of_nhdsSet z hz)
    (fun z hz ↦ hψ'1.self_of_nhdsSet z hz) (fun z hz ↦ hφ'1.self_of_nhdsSet z hz) u y
    (fun g z ↦ by simp [v, uA, OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply]) hint heq

/-- **The Haar average of a chart piece.** For a classical pseudodifferential operator `P` of
order `m` and cutoffs `r`, `χ` in a chart `e`, the Haar average of the piece `T = r P χ` is a
classical pseudodifferential operator of order `m`, with integrable integrand, whose principal
symbol is the Haar average of the principal symbols of the `(ρ g)_* T`: a partition of unity on
the compact group subordinate to the neighbourhoods of
`exists_isOpen_forall_exists_mem_classical_integral_smul` splits it into finitely many weighted
averages. -/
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
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) u x ∂ν) ∧ ∀ x ξ,
      Integrable (fun g ↦ classicalPrincipalSymbol m ((ρ g).pushforwardOperator
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ) ν ∧
      classicalPrincipalSymbol m Q x ξ = ∫ g, classicalPrincipalSymbol m ((ρ g).pushforwardOperator
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ ∂ν := by
  set T := LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
    LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)
  choose U hUo hgU hU using exists_isOpen_forall_exists_mem_classical_integral_smul ν hP he r χ hρ
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun g _ ↦ mem_iUnion.2 ⟨g, hgU g⟩
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i : t ↦ U i)
    (fun i ↦ hUo i) fun g hg ↦ by
      obtain ⟨i, hi, hgi⟩ := mem_iUnion₂.1 (ht hg)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hgi⟩
  choose Q hQ hQeq hQσ using fun i : t ↦ hU i (f i) (f i).continuous (f.nonneg i) (hf i)
  have hsplit (F : G → ℂ) (g : G) : F g = ∑ i, f i g • F g := by
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_fintype, f.sum_eq_one (mem_univ g), one_smul]
  refine ⟨∑ i, Q i, Submodule.sum_mem _ fun i _ ↦ hQ i, fun u x ↦ ?_, fun x ξ ↦ ?_⟩
  · rw [funext (hsplit fun g ↦ (ρ g).pushforwardOperator T u x)]
    refine ⟨integrable_finsetSum _ fun i _ ↦ (hQeq i u x).1, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ (hQeq i u x).1]
    simp [Finset.sum_apply, fun i ↦ (hQeq i u x).2]
  · rw [funext (hsplit fun g ↦ classicalPrincipalSymbol m ((ρ g).pushforwardOperator T) x ξ),
      classicalPrincipalSymbol_sum _ fun i _ ↦ hQ i]
    refine ⟨integrable_finsetSum _ fun i _ ↦ (hQσ i x ξ).1, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ (hQσ i x ξ).1]
    exact Finset.sum_congr rfl fun i _ ↦ (hQσ i x ξ).2

omit [CompactSpace M] [TopologicalSpace G] [T2Space G] [CompactSpace G] [OpensMeasurableSpace G]
  [IsFiniteMeasure ν] in
/-- **Adding up the principal symbols of the pieces.** Let `P` be the sum of operators `Tᵢ` of
order `m` up to an operator of order `-∞`, and let `Qᵢ` be operators of order `m` whose principal
symbols at `(x, ξ)` are the averages of those of the `(ρ g)_* Tᵢ`. Then for every operator `R` of
order `-∞`, the principal symbol of `∑ᵢ Qᵢ + R` at `(x, ξ)` is the average of those of the
`(ρ g)_* P`, whose integrand is integrable. -/
private theorem integrable_and_classicalPrincipalSymbol_sum_add_eq_integral {m : ℝ} {ι : Type*}
    {s : Finset ι} {T Q : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {R : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hT : ∀ i ∈ s, T i ∈ classicalPseudodifferentialOperators m)
    (hPT : P - ∑ i ∈ s, T i ∈ smoothingPseudodifferentialOperators)
    (hQ : ∀ i ∈ s, Q i ∈ classicalPseudodifferentialOperators m)
    (hR : R ∈ smoothingPseudodifferentialOperators) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hQσ : ∀ i ∈ s, Integrable (fun g ↦ classicalPrincipalSymbol m
        ((ρ g).pushforwardOperator (T i)) x ξ) ν ∧
      classicalPrincipalSymbol m (Q i) x ξ =
        ∫ g, classicalPrincipalSymbol m ((ρ g).pushforwardOperator (T i)) x ξ ∂ν) :
    Integrable (fun g ↦ classicalPrincipalSymbol m ((ρ g).pushforwardOperator P) x ξ) ν ∧
      classicalPrincipalSymbol m (∑ i ∈ s, Q i + R) x ξ =
        ∫ g, classicalPrincipalSymbol m ((ρ g).pushforwardOperator P) x ξ ∂ν := by
  -- The principal symbol of `(ρ g)_* P` is the sum of those of the `(ρ g)_* Tᵢ`.
  have hsum (g : G) : classicalPrincipalSymbol m ((ρ g).pushforwardOperator P) x ξ =
      ∑ i ∈ s, classicalPrincipalSymbol m ((ρ g).pushforwardOperator (T i)) x ξ := by
    simp only [classicalPrincipalSymbol_pushforwardOperator_apply]
    rw [← add_sub_cancel (∑ i ∈ s, T i) P, classicalPrincipalSymbol_add_of_mem_sub_one
      (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators (m - 1) hPT),
      classicalPrincipalSymbol_sum _ hT]
  refine ⟨(integrable_finsetSum s fun i hi ↦ (hQσ i hi).1).congr
    (.of_forall fun g ↦ (hsum g).symm), ?_⟩
  rw [classicalPrincipalSymbol_add (Submodule.sum_mem _ hQ)
      (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m hR),
    classicalPrincipalSymbol_eq_zero_of_mem_smoothingPseudodifferentialOperators hR, add_zero,
    classicalPrincipalSymbol_sum _ hQ, integral_congr_ae (.of_forall hsum),
    integral_finsetSum s fun i hi ↦ (hQσ i hi).1]
  exact Finset.sum_congr rfl fun i hi ↦ (hQσ i hi).2

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- The Haar average of a classical pseudodifferential operator, with the principal symbol of the
Haar average: the statements of
`exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator` and
`classicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral`. -/
private theorem exists_mem_classical_apply_eq_integral_and_classicalPrincipalSymbol_eq_integral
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
    ∃ Q ∈ classicalPseudodifferentialOperators m, (∀ u x,
      Integrable (fun g ↦ (ρ g).pushforwardOperator P u x) ν ∧
        Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) ∧ ∀ x ξ,
      Integrable (fun g ↦ classicalPrincipalSymbol m ((ρ g).pushforwardOperator P) x ξ) ν ∧
        classicalPrincipalSymbol m Q x ξ =
          ∫ g, classicalPrincipalSymbol m ((ρ g).pushforwardOperator P) x ξ ∂ν := by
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
  -- The chart quantization of `aₓ` is the piece `Tₓ = rₓ P χₓ`, so `P - ∑ₓ Tₓ` has order `-∞`.
  have hR := sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators hP hr
    (fun x _ ↦ hχ x) (fun x _ ↦ ha x) (fun x _ ↦ hχ' x) fun x _ ↦ hψ' x
  set T : M → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun x ↦
    LinearMap.mulLeft ℂ ((chartAt _ x).complexCutoffPullback (he x) (r x) 1) ∘ₗ P ∘ₗ
      LinearMap.mulLeft ℂ ((chartAt _ x).complexCutoffPullback (he x) (χ x) 1)
  have hT (x : M) : (chartAt _ x).chartQuantization (he x) (χ x) (ψ x) (a x) = T x :=
    (chartAt _ x).chartQuantization_eq_mulLeft_comp_comp_mulLeft (he x) (ha x) (hχ' x) (hψ' x)
  rw [Finset.sum_congr rfl fun x _ ↦ hT x] at hR
  choose QT hQT hQTeq hQTσ using fun x ↦
    exists_mem_classical_integral_pushforwardOperator_mulLeft_comp_comp_mulLeft ν hP (he x) (r x)
      (χ x) hρ
  obtain ⟨QR, hQR, hQReq⟩ :=
    exists_mem_smoothingPseudodifferentialOperators_apply_eq_integral_pushforwardOperator ν hμ hμρ
      hρ hR
  refine ⟨∑ x ∈ s, QT x + QR, add_mem (Submodule.sum_mem _ fun x _ ↦ hQT x)
    (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m hQR),
    fun u y ↦ ?_, fun y ξ ↦ ?_⟩
  · have hi := integrable_finsetSum s fun x _ ↦ (hQTeq x u y).1
    have hsplit (g : G) : (ρ g).pushforwardOperator P u y = ∑ x ∈ s,
        (ρ g).pushforwardOperator (T x) u y + (ρ g).pushforwardOperator (P - ∑ x ∈ s, T x) u y := by
      simp [map_sub, map_sum]
    refine ⟨(hi.add (hQReq u y).1).congr (.of_forall fun g ↦ (hsplit g).symm), ?_⟩
    rw [integral_congr_ae (.of_forall hsplit), integral_add hi (hQReq u y).1,
      integral_finsetSum s fun x _ ↦ (hQTeq x u y).1, ← (hQReq u y).2]
    simp [Finset.sum_apply, fun x ↦ (hQTeq x u y).2]
  exact integrable_and_classicalPrincipalSymbol_sum_add_eq_integral ν (fun x _ ↦
    (hT x).subst (motive := (· ∈ classicalPseudodifferentialOperators m))
      ((chartAt _ x).chartQuantization_mem_classicalPseudodifferentialOperators (he x) _ _ (a x)))
    hR (fun x _ ↦ hQT x) hQR fun x _ ↦ hQTσ x y ξ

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
        Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν :=
  (exists_mem_classical_apply_eq_integral_and_classicalPrincipalSymbol_eq_integral ν hμ hμρ hρ
    hP).imp fun _ ⟨hQ, h, _⟩ ↦ ⟨hQ, h⟩

/-- **The principal symbols of the transported operators are integrable.** In the setting of
`exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`, for every
covector `ξ` at `x` the function `g ↦ σ_m(P)((ρ g)⁻¹ x, ξ ∘ d(ρ g))`, the principal symbol of
`(ρ g)_* P` at `(x, ξ)`, is integrable for `ν`. -/
theorem integrable_classicalPrincipalSymbol_symm_apply
    [NeZero n] [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hμρ : ∀ g, MeasurePreserving (ρ g) μ μ)
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    {m : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    Integrable (fun g ↦ classicalPrincipalSymbol m P ((ρ g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x))))
      ν := by
  obtain ⟨_, _, _, h⟩ :=
    exists_mem_classical_apply_eq_integral_and_classicalPrincipalSymbol_eq_integral ν hμ hμρ hρ hP
  simpa using (h x ξ).1

/-- **The principal symbol of the Haar average.** In the setting of
`exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`, let `Q` be
the Haar average of a classical pseudodifferential operator `P` of order `m`,
`Q u (x) = ∫ ((ρ g)_* P) u (x) dν(g)`. Its principal symbol is the average of the principal symbol
of `P` over the action of `G` on the cotangent bundle:

`σ_m(Q)(x, ξ) = ∫ σ_m(P)((ρ g)⁻¹ x, ξ ∘ d(ρ g)_{(ρ g)⁻¹ x}) dν(g)`.

This is the compact-group form of `TauCeti.classicalPrincipalSymbol_averageMap`. -/
theorem classicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral
    [NeZero n] [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hμρ : ∀ g, MeasurePreserving (ρ g) μ μ)
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    {m : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m)
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol m Q x ξ = ∫ g, classicalPrincipalSymbol m P ((ρ g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x)))
      ∂ν := by
  obtain ⟨Q₀, -, hQ₀, h⟩ :=
    exists_mem_classical_apply_eq_integral_and_classicalPrincipalSymbol_eq_integral ν hμ hμρ hρ hP
  obtain rfl : Q = Q₀ := LinearMap.ext fun u ↦ ContMDiffMap.ext fun x ↦
    (hQ u x).trans (hQ₀ u x).2.symm
  simpa using (h x ξ).2

/-- **Haar averaging keeps invariant principal symbols.** In the setting of
`classicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral`, if the principal symbol of `P`
is invariant under the action of `G` on the cotangent bundle, `σ_m(P)(ρ g y, ξ) =
σ_m(P)(y, ξ ∘ d(ρ g)_y)`, then the Haar average `Q` has the principal symbol `ν(G) σ_m(P)`; for the
normalized Haar measure, the principal symbol of `P`. So `Q - ν(G) P` has order `m - 1`. -/
theorem classicalPrincipalSymbol_eq_measureReal_univ_smul_of_forall_apply_eq_integral
    [NeZero n] [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hμρ : ∀ g, MeasurePreserving (ρ g) μ μ)
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    {m : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m)
    (hσ : ∀ (g : G) (y : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (ρ g y) →L[ℝ] ℝ),
      classicalPrincipalSymbol m P (ρ g y) ξ =
        classicalPrincipalSymbol m P y
          (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) y)))
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol m Q x ξ = ν.real univ • classicalPrincipalSymbol m P x ξ := by
  have h (g : G) : classicalPrincipalSymbol m P ((ρ g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x))) =
        classicalPrincipalSymbol m P x ξ := by
    have h := hσ g ((ρ g).symm x) ξ
    rw [(ρ g).apply_symm_apply] at h
    exact h.symm
  rw [classicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral ν hμ hμρ hρ hP hQ,
    integral_congr_ae (.of_forall h), integral_const]

end Classical

end TauCeti
