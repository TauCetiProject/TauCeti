/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.HaarAverage
public import TauCeti.Analysis.Pseudodifferential.Manifold.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.Diffeomorph
public import TauCeti.Analysis.Pseudodifferential.Manifold.SymbolQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Complex.Tietze
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.NearIdentity
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Average
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Manifold.DimensionZero
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Classical
import TauCeti.Geometry.Diffeomorphism.Action
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Splitting
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Covector
import TauCeti.Topology.Discrete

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

This file shows that Haar averaging preserves the classical pseudodifferential operators of every
order `m`. The manifold `M` need not be compact, and no measure on `M` is needed:

* `TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`:
  **the Haar average of a classical pseudodifferential operator of order `m`
  (`TauCeti.classicalPseudodifferentialOperators`) is one,** for a boundaryless compact `G` such as
  a compact Lie group.

More generally, for weights `c g x` and `D g x` smooth jointly in `g ∈ G` and `x ∈ M`, the
**weighted Haar average**

`u ↦ ∫ c(g, ·) ((ρ g)_* P) (D(g, ·) u) dν(g)`

of a classical pseudodifferential operator of order `m` is one:
`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator`.
The Haar average is the case `c = D = 1`. Such weights appear when an operator between vector
bundles, moved by a fibrewise-linear action of `G`, is read in frames: they are the matrix
coefficients of the action on the fibres.

The principal symbol of the average is the average of the principal symbol of `P` over the action
of `G` on the cotangent bundle, which needs no measure on `M` either:

* `TauCeti.integrable_and_classicalPrincipalSymbol_eq_integral_mul_of_forall_apply_eq_integral`,
  `TauCeti.integrable_and_classicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral`:
  `σ_m(avg P)(x, ξ) = ∫ c(g, x) σ_m(P)((ρ g)⁻¹ x, ξ ∘ dρ_g) D(g, x) dν(g)`, and its case
  `c = D = 1`, with an integrand continuous in `g`
  (`TauCeti.continuous_classicalPrincipalSymbol_symm_comp_mfderiv`);
* `TauCeti.classicalPrincipalSymbol_eq_measureReal_univ_mul_of_forall_eq`: **Haar averaging
  fixes invariant principal symbols,** up to the total mass `ν(G)`;
* `sub_smul_mem_classicalPseudodifferentialOperators_of_apply_eq_integral_pushforwardOperator`:
  if `σ_m(P)` is invariant under the cotangent action,
  then `avg P - ν(G) P` has order `m - 1`. For the normalized Haar measure, averaging thus makes an
  operator with invariant principal symbol equivariant without changing its principal symbol;
* `TauCeti.re_classicalPrincipalSymbol_pos_of_apply_eq_integral`,
  `TauCeti.isClassicalElliptic_of_apply_eq_integral`: for `ν ≠ 0`, averaging keeps a principal
  symbol with positive real part at nonzero covectors, and its result is then elliptic.

The averages of operators of order `-∞` are treated in
`TauCeti.Analysis.Pseudodifferential.Manifold.HaarAverage.Smoothing`, and the finite-group versions
of these statements in `TauCeti.Analysis.Pseudodifferential.Manifold.Averaging`. The invariance of
the Haar average of any operator under the action, the fact that averaging fixes invariant
operators, and the kernel of the Haar average of an integral operator and its smoothness hold for
any manifold and are in `TauCeti.Geometry.Diffeomorphism.HaarAverage`.

A Lie group acting smoothly on `M` satisfies the smoothness hypothesis on the inverse action, since
`(ρ g)⁻¹ = ρ g⁻¹` and inversion is smooth.

## The argument

Since `G` is compact, every compact set `K ⊆ M` lies in a compact set invariant under the action
(`Diffeomorph.exists_isCompact_superset_forall_apply_mem_iff`). Over `K` the average of a classical
operator `P` is therefore that of `f P θ`, for compactly supported smooth functions `f` and `θ` with
`f = 1` near the invariant compact set and `f P θ = f P`. This operator is split exactly into
finitely many pieces `r P χ` between cutoffs in charts
(`TauCeti.exists_forall_mulLeft_comp_comp_mulLeft_eq_of_hasCompactSupport`), so no remainder of
order `-∞`, and no measure on `M`, is needed. The average is properly supported, again by invariant
compact sets, so the operators found over the compact sets patch to one on `M`
(`TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_apply_eq`).

The splitting uses charts containing two distant points, so it needs `n ≠ 0`. In dimension `0` the
manifold `M` is discrete, and the integrand is continuous in `g` because `P` is a finite linear
combination of values (`TauCeti.IsProperlySupported.continuous_apply_of_discreteTopology`). Every
function on `M` is smooth and every properly supported operator is classical of every order.

For a chart piece in a chart `e`, near each `g₀ ∈ G` the transition maps
`y ↦ e((ρ g)⁻¹ (ρ g₀ (e⁻¹ y)))` are the identity at `g = g₀`, so near the supports of the cutoffs
they agree with homeomorphisms `κ_p` of `ℝⁿ` close to the identity and smooth in the chart
coordinate `p` of `g` (`TauCeti.exists_homeomorph_family_eq_of_eventually_eq_id`). The average over
`g` near `g₀`, against a cutoff in `g`, moved back by `ρ g₀`, is then an average of the chart
symbol of `P` transported by the `κ_p`. The weights `c` and `D`, read in the chart of `M` and in
the chart of `G` at `g₀`, act as smooth maps of the fibres `ℂ` on its output and its input. It is
the quantization of a classical symbol of order `m` by Kuranishi's trick for families of changes
of coordinates with maps of the fibres
(`TauCeti.ClassicalSymbol.exists_integral_apply_quantizeSchwartzValue_comp_eq`). So it is the
pushforward by `ρ g₀` of a chart quantization, which is classical of order `m`
(`OpenPartialHomeomorph.chartQuantization_mem_classicalPseudodifferentialOperators`,
`TauCeti.pushforwardOperator_mem_classicalPseudodifferentialOperators`). A partition of unity on
the compact group adds these up.

The symbol given by Kuranishi's trick has principal symbol
`∫ c σ(a)(κ_p y, (Dκ_p(y)*)⁻¹ η) D`, the weighted average of the principal symbol `σ(a)` of the
chart symbol transported by the cotangent maps of the `κ_p`. Since `κ_p` is the coordinate
expression of `(ρ g)⁻¹ ∘ ρ g₀` near the cutoffs, these are the principal symbols of the
`(ρ g)_* (r P χ)` read in the chart (`TauCeti.toDual_symm_comp_mfderiv_comp_inverse_mvfderiv`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (Theorem 18.1.17, invariance of the classical operators under changes of coordinates, and
  Kuranishi's trick).
-/

public section

noncomputable section

open MeasureTheory Set Function Diffeomorph Filter Metric
open scoped ContDiff Manifold Distributions SchwartzMap Topology NNReal ENNReal

namespace TauCeti

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [Group G]
  {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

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

/-- The map `(y, p) ↦ (c⁻¹ p, ρ g₀ (e⁻¹ y))`, where `c` is the extended chart of `G` at `g₀`, is
smooth on the product of the targets of `e` and `c`. -/
private theorem contMDiffOn_extChartAt_symm_prodMk_comp_symm [TopologicalSpace G]
    [ChartedSpace H G] [IsManifold I ∞ G] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (g₀ : G) :
    ContMDiffOn 𝓘(ℝ, CoordinateSpace n × E) (I.prod 𝓘(ℝ, CoordinateSpace n)) ∞
      (fun q : CoordinateSpace n × E ↦ ((extChartAt I g₀).symm q.2, ρ g₀ (e.symm q.1)))
      (e.target ×ˢ (extChartAt I g₀).target) := by
  refine .prodMk ?_ ?_
  · exact (contMDiffOn_extChartAt_symm g₀).comp contDiff_snd.contMDiff.contMDiffOn fun _ hq ↦ hq.2
  · exact (ρ g₀).contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
      contDiff_fst.contMDiff.contMDiffOn fun _ hq ↦ hq.1)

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
  have hΦ := hρ.comp_contMDiffOn (contMDiffOn_extChartAt_symm_prodMk_comp_symm (ρ := ρ) he g₀)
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

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **The weighted average of the transported piece, at one point.** In the setting of
`pushforwardOperator_mulLeft_comp_comp_mulLeft_apply_eq_smul`, with homeomorphisms `κ (ι g)` for
the `g` in the support of a weight `θ ≥ 0`, let `c g x` and `D g x` be weights read in the chart
through functions `Wc` on `L` and `Wd` on the support of `ψ`, and let
`v g (κ (ι g) z) = ψ(z) Wd(z, ι g) uA(z)` with `uA = ψ' · (u ∘ ρ g₀) ∘ e⁻¹`, where `ψ = 1` near
the `δ`-thickening of `supp χ` and `ψ' = 1` on `supp ψ`. If the average of
`Wc(e y, ι g) Op(a) (v g) (κ (ι g) (e y))` against `θ ν` is `Op(b) uA (e y)`, then the pushforward
by `ρ g₀` of the chart quantization of `b` at `ρ g₀ y` is the weighted average of
`c(g, ·) ((ρ g)_* (r P χ)) (D(g, ·) u)` there. -/
private theorem integrable_and_pushforwardOperator_chartQuantization_eq_integral [T2Space M]
    [TopologicalSpace G] [MeasurableSpace G] (ν : Measure G) {m : ℝ}
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a b : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he r χ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    {g₀ : G} {κ : E → CoordinateSpace n ≃ₜ CoordinateSpace n} {ι : G → E}
    {L : Set (CoordinateSpace n)} {δ : ℝ} (hδr : cthickening δ (tsupport r) ⊆ L)
    (hδχ : cthickening δ (tsupport χ) ⊆ L) (hκδ : ∀ p z, dist ((κ p).symm z) z ≤ δ)
    {θ : G → ℝ} (hθ0 : ∀ g, 0 ≤ θ g) (hθm : Measurable fun g ↦ (θ g).toNNReal)
    (hgood : ∀ g ∈ tsupport θ, (∀ y ∈ L, (ρ g).symm (ρ g₀ (e.symm y)) ∈ e.source ∧
      κ (ι g) y = e ((ρ g).symm (ρ g₀ (e.symm y)))) ∧
      ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r → y ∈ e.source ∧ e y ∈ L)
    {ψ ψ' φ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hψ : ∀ z ∈ cthickening δ (tsupport χ), ψ z = 1) (hψ' : ∀ z ∈ tsupport ψ, ψ' z = 1)
    (hφ' : ∀ z ∈ L, φ' z = 1) {c : G → M → ℂ}
    {D : G → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {Wc Wd : CoordinateSpace n × E → ℂ}
    (hWc : ∀ g ∈ tsupport θ, ∀ z ∈ L, Wc (z, ι g) = c g (ρ g₀ (e.symm z)))
    (hWd : ∀ g ∈ tsupport θ, ∀ z ∈ tsupport ψ, Wd (z, ι g) = D g (ρ g₀ (e.symm z)))
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : M)
    {v : G → 𝓢(CoordinateSpace n, ℂ)} (hv : ∀ g z, v g (κ (ι g) z) = ψ z • (Wd (z, ι g) *
      e.cutoffPushforwardSchwartz he ψ' (compRightComplexAlgEquiv (ρ g₀) u) z))
    (hint : Integrable (fun g ↦ (Wc (e y, ι g) • ContinuousLinearMap.id ℂ ℂ)
      (quantizeSchwartzValue a.toSymbol.coefficient (v g) (κ (ι g) (e y))))
      (ν.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)))
    (heq : ∫ g, (Wc (e y, ι g) • ContinuousLinearMap.id ℂ ℂ)
        (quantizeSchwartzValue a.toSymbol.coefficient (v g) (κ (ι g) (e y)))
        ∂(ν.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)) =
      quantizeSchwartzValue b.toSymbol.coefficient
        (e.cutoffPushforwardSchwartz he ψ' (compRightComplexAlgEquiv (ρ g₀) u)) (e y)) :
    Integrable (fun g ↦ θ g • (c g (ρ g₀ y) * (ρ g).pushforwardOperator
      (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) (D g * u) (ρ g₀ y))) ν ∧
      (ρ g₀).pushforwardOperator (e.chartQuantization he φ' ψ' b) u (ρ g₀ y) =
        ∫ g, θ g • (c g (ρ g₀ y) * (ρ g).pushforwardOperator
          (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
            LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) (D g * u) (ρ g₀ y)) ∂ν := by
  set T := LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
    LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)
  -- Near the support of `χ`, `v g` is `D(g, ·) u` moved to the chart.
  have hv' (g : G) (hg : g ∈ tsupport θ) (z : CoordinateSpace n)
      (hz : z ∈ cthickening δ (tsupport χ)) :
      v g (κ (ι g) z) = (D g * u) (ρ g₀ (e.symm z)) := by
    have hzψ : z ∈ tsupport ψ := subset_tsupport _ (by simp [hψ z hz])
    simp [hv, hψ z hz, hψ' z hzψ, hWd g hg z hzψ,
      OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply]
  by_cases hys : y ∈ e.source
  swap
  · -- Off the chart source both sides vanish.
    have h0 (g : G) : θ g • (c g (ρ g₀ y) * (ρ g).pushforwardOperator T (D g * u) (ρ g₀ y)) =
        0 := by
      by_cases hg : g ∈ tsupport θ
      · rw [pushforwardOperator_mulLeft_comp_comp_mulLeft_apply_eq_zero he r χ (D g * u)
          (fun y hy ↦ ((hgood g hg).2 y hy).1) hys, mul_zero, smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]
    refine ⟨(integrable_zero G ℂ ν).congr (.of_forall fun g ↦ (h0 g).symm), ?_⟩
    rw [pushforwardOperator_apply_apply, Diffeomorph.symm_apply_apply,
      e.chartQuantization_apply_of_notMem he φ' ψ' b _ hys]
    exact (integral_eq_zero_of_ae (.of_forall h0)).symm
  -- On the chart source, the integrand is `θ(g) φ'(e y) c(g, ρ g₀ y) Op(a) (v g) (κ (ι g) (e y))`.
  have hpt (g : G) : θ g • (c g (ρ g₀ y) * (ρ g).pushforwardOperator T (D g * u) (ρ g₀ y)) =
      (θ g).toNNReal • (φ' (e y) • (Wc (e y, ι g) • ContinuousLinearMap.id ℂ ℂ)
        (quantizeSchwartzValue a.toSymbol.coefficient (v g) (κ (ι g) (e y)))) := by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hθ0 g)]
    by_cases hg : g ∈ tsupport θ
    swap
    · rw [image_eq_zero_of_notMem_tsupport hg, zero_smul, zero_smul]
    -- The transported piece is `φ'(e y) Op(a) (v g) (κ (ι g) (e y))`, and it vanishes for
    -- `e y ∉ L`: replace `φ'` by the indicator of `L`.
    have h1 := pushforwardOperator_mulLeft_comp_comp_mulLeft_apply_eq_smul he ha (D g * u)
      (hgood g hg).1 (hgood g hg).2 (hκδ (ι g)) hδr hδχ (φ' := φ') hφ' (hv' g hg) hys
    have h2 := pushforwardOperator_mulLeft_comp_comp_mulLeft_apply_eq_smul he ha (D g * u)
      (hgood g hg).1 (hgood g hg).2 (hκδ (ι g)) hδr hδχ (φ' := L.indicator 1)
      (fun z hz ↦ by simp [hz]) (hv' g hg) hys
    congr 1
    rw [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_comm, ← h1]
    by_cases hyL : e y ∈ L
    · rw [hWc g hg (e y) hyL, e.left_inv hys, smul_eq_mul]
    · rw [h2, indicator_of_notMem hyL, zero_smul, mul_zero, smul_zero]
  refine ⟨((integrable_withDensity_iff_integrable_smul hθm).1 (hint.smul (φ' (e y)))).congr
    (.of_forall fun g ↦ (hpt g).symm), ?_⟩
  rw [pushforwardOperator_apply_apply, Diffeomorph.symm_apply_apply,
    e.chartQuantization_apply_of_mem he φ' ψ' b _
      (OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply he ψ' _) hys, ← heq,
    ← integral_smul, integral_withDensity_eq_integral_smul hθm]
  exact integral_congr_ae (.of_forall fun g ↦ (hpt g).symm)

/-! ### Principal symbols of Haar averages -/

/-- The principal symbol of the pushforward of a piece `r P χ` vanishes at the points whose
preimage lies off `e⁻¹(supp r)`. -/
private theorem classicalPrincipalSymbol_pushforwardOperator_mulLeft_comp_comp_mulLeft_eq_zero
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M} {x : M}
    (hx : Φ.symm x ∉ e.symm '' tsupport r) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol m (Φ.pushforwardOperator (LinearMap.mulLeft ℂ
      (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ
        (e.complexCutoffPullback he χ 1))) x ξ = 0 := by
  rw [classicalPrincipalSymbol_pushforwardOperator_apply,
    classicalPrincipalSymbol_mulLeft_comp_comp_mulLeft he r χ hP,
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (e.tsupport_complexCutoffPullback_subset he r 1 h)]
  simp

/-- Off `interior L`, where `interior L` contains the `δ`-thickening of `supp r` and
`(ρ g)⁻¹ ∘ ρ g₀` maps no point outside `e⁻¹(interior L)` into `e⁻¹(supp r)`, the principal symbol of
`(ρ g)_* (r P χ)` at `ρ g₀ y` vanishes, and so does that of `a` at `κ (e y)`, which lies off the
support of `r` for a homeomorphism `κ` moving points by at most `δ`. -/
private theorem classicalPrincipalSymbol_pushforwardOperator_eq_zero_of_notMem_interior
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he r χ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    {g₀ g : G} {κ : CoordinateSpace n ≃ₜ CoordinateSpace n} {L : Set (CoordinateSpace n)} {δ : ℝ}
    (hgr : ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r → y ∈ e.source ∧ e y ∈ interior L)
    (hκδ : ∀ z, dist (κ.symm z) z ≤ δ) (hδr : cthickening δ (tsupport r) ⊆ interior L) {y : M}
    (hyL : e y ∉ interior L) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (ρ g₀ y) →L[ℝ] ℝ) :
    classicalPrincipalSymbol m ((ρ g).pushforwardOperator
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) (ρ g₀ y) ξ = 0 ∧
      ∀ η, a.principal.coefficient (κ (e y), η) = 0 := by
  have hκr : κ (e y) ∉ tsupport r := fun h ↦ hyL (hδr (mem_cthickening_of_dist_le (e y)
    (κ (e y)) δ _ h (by simpa using hκδ (κ (e y)))))
  exact ⟨classicalPrincipalSymbol_pushforwardOperator_mulLeft_comp_comp_mulLeft_eq_zero hP he r χ
    (fun h ↦ hyL (hgr y h).2) ξ,
    a.coefficient_principal_eq_zero_of_forall_quantizeSchwartzValue_eq_zero fun u _ ↦ by
      rw [ha, OpenPartialHomeomorph.complexChartCompression_apply,
        image_eq_zero_of_notMem_tsupport hκr, zero_smul]⟩

/-- **The principal symbol of a transported piece.** In the setting of
`pushforwardOperator_mulLeft_comp_comp_mulLeft_apply_eq_smul`, with `interior L` containing the
`δ`-thickening of `supp r`, let `y` be a point of the chart source and `ξ` a covector at `ρ g₀ y`,
and let `η` be the frequency of the covector `ξ ∘ dρ_{g₀}` read through `e` at `y`. Then the
principal symbol of `(ρ g)_* (r P χ)` at `(ρ g₀ y, ξ)` is the principal symbol of `a` at `κ (e y)`
and the transported frequency `(Dκ(e y)*)⁻¹ η`, times the values at `e y` of cutoffs `φ'`, `ψ'`,
`ψ` that are `1` wherever this principal symbol does not vanish. -/
private theorem classicalPrincipalSymbol_pushforwardOperator_mulLeft_comp_comp_mulLeft_eq_mul
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he r χ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    {g₀ g : G} {κ : CoordinateSpace n ≃ₜ CoordinateSpace n} {L : Set (CoordinateSpace n)} {δ : ℝ}
    (hκL : ∀ y ∈ L, (ρ g).symm (ρ g₀ (e.symm y)) ∈ e.source ∧
      κ y = e ((ρ g).symm (ρ g₀ (e.symm y))))
    (hgr : ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r → y ∈ e.source ∧ e y ∈ interior L)
    (hκδ : ∀ z, dist (κ.symm z) z ≤ δ) (hδr : cthickening δ (tsupport r) ⊆ interior L)
    (hδχ : cthickening δ (tsupport χ) ⊆ L) {ψ ψ' φ' : CoordinateSpace n → ℝ}
    (hψ : ∀ z ∈ cthickening δ (tsupport χ), ψ z = 1) (hψ' : ∀ z ∈ tsupport ψ, ψ' z = 1)
    (hφ' : ∀ z ∈ L, φ' z = 1) {y : M} (hy : y ∈ e.source)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (ρ g₀ y) →L[ℝ] ℝ) :
    classicalPrincipalSymbol m ((ρ g).pushforwardOperator
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) (ρ g₀ y) ξ =
      (φ' (e y) * ψ' (e y) * ψ (e y) : ℝ) * a.principal.coefficient (κ (e y),
        ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ κ (e y)))
          ((InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
            ((ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g₀) y)).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n) e y).inverse))) 1 := by
  by_cases hyL : e y ∉ interior L
  · -- Off `interior L` both sides vanish.
    obtain ⟨h₁, h₂⟩ := classicalPrincipalSymbol_pushforwardOperator_eq_zero_of_notMem_interior hP
      he ha hgr hκδ hδr hyL ξ
    rw [h₁, h₂]
    simp
  rw [not_not] at hyL
  -- Write `ρ g = Φ ≫ ρ g₀` with `Φ = ρ g ≫ (ρ g₀)⁻¹`, and `y = Φ z`; then `e z = κ (e y)`.
  set Φ := (ρ g).trans (ρ g₀).symm
  have hΦ : Φ.trans (ρ g₀) = ρ g := by ext p; simp [Φ]
  obtain ⟨z, rfl⟩ : ∃ z, Φ z = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
  obtain ⟨hzs, hκz⟩ := hκL (e (Φ z)) (interior_subset hyL)
  have hz : (ρ g).symm (ρ g₀ (Φ z)) = z := by simp [Φ]
  rw [e.left_inv hy, hz] at hzs hκz
  set ζ := ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g₀) (Φ z))
  rw [← hΦ, pushforwardOperator_trans, AlgEquiv.trans_apply,
    classicalPrincipalSymbol_pushforwardOperator (ρ g₀) (Φ z),
    classicalPrincipalSymbol_pushforwardOperator Φ z,
    classicalPrincipalSymbol_mulLeft_comp_comp_mulLeft he r χ hP]
  -- Read through `e` at `z`, the covector `ζ ∘ dΦ_z` has the frequency `(Dκ(e y)*)⁻¹ η`, since
  -- `κ` is the coordinate expression of `Φ⁻¹` near `e y`.
  have hκe : fderiv ℝ κ (e (Φ z)) = fderiv ℝ (fun w ↦ e (Φ.symm (e.symm w))) (e (Φ z)) := by
    refine Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hyL)
      fun w hw ↦ ?_)
    rw [(hκL w (interior_subset hw)).2]
    simp [Φ]
  have hη := toDual_symm_comp_mfderiv_comp_inverse_mvfderiv (by simp) Φ
    (IsManifold.maximalAtlas_subset_of_le (by simp) he)
    (IsManifold.maximalAtlas_subset_of_le (by simp) he) hzs hy ζ
  rw [← hκe] at hη
  rw [← hη, hκz, coefficient_principal_apply_eq_classicalPrincipalSymbol hP he r χ ha hzs,
    OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hzs,
    OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hzs]
  -- Where the symbol does not vanish, `e y` is within `δ` of `supp χ`, so the cutoffs are `1`.
  by_cases h0 : r (e z) * χ (e z) = 0
  · rcases mul_eq_zero.1 h0 with h | h <;> simp [h]
  have hmem : e (Φ z) ∈ cthickening δ (tsupport χ) :=
    mem_cthickening_of_dist_le _ (e z) δ _ (subset_tsupport _ (right_ne_zero_of_mul h0))
      (by simpa [κ.symm_apply_eq.2 hκz.symm] using hκδ (e z))
  have hψ1 := hψ _ hmem
  rw [hψ1, hψ' _ (subset_tsupport _ (Function.mem_support.2 (by rw [hψ1]; exact one_ne_zero))),
    hφ' _ (hδχ hmem)]
  simp [ζ]

/-- **The principal symbol of a weighted average of a transported piece.** In the setting of
`pushforwardOperator_mulLeft_comp_comp_mulLeft_apply_eq_smul`, with `interior L` containing
the `δ`-thickening of `supp r` and homeomorphisms `κ (ι g)` from a smooth family `κ` with a
continuous parameter `ι`, let `c g x` and `D g x` be weights, read in the charts through continuous
functions `Wc`, `Wd` on the support of `ψ`, and let `b` be a classical symbol whose principal
symbol at `(x, η)` is `ψ(x)` times the `θ ν`-average of `Wc(x, ι g) Wd(x, ι g)` times the principal
symbols of `a` at `κ_{ι g} x` and `(Dκ_{ι g}(x)*)⁻¹ η`. Then the principal symbol of the pushforward
by `ρ g₀` of the chart quantization of `b` is the weighted average of `c(g, ·) D(g, ·)` times the
principal symbols of `(ρ g)_* (r P χ)`, whose integrand is continuous in `g`. -/
private theorem continuous_and_classicalPrincipalSymbol_pushforwardOperator_chartQuantization
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (ν : Measure G) [IsFiniteMeasure ν] {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {a b : ClassicalSymbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u x =
        e.complexChartCompression he r χ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    {g₀ : G} {κ : E → CoordinateSpace n ≃ₜ CoordinateSpace n}
    (hκ : ContDiff ℝ ∞ fun q : CoordinateSpace n × E ↦ κ q.2 q.1)
    (hκu : ∀ p z, IsUnit (fderiv ℝ (κ p) z)) {ι : G → E} (hι : Continuous ι)
    {L : Set (CoordinateSpace n)} {δ : ℝ} (hδr : cthickening δ (tsupport r) ⊆ interior L)
    (hδχ : cthickening δ (tsupport χ) ⊆ L) (hκδ : ∀ p z, dist ((κ p).symm z) z ≤ δ)
    {θ : G → ℝ} (hθc : Continuous θ) (hθ0 : ∀ g, 0 ≤ θ g)
    (hgood : ∀ g ∈ tsupport θ, (∀ y ∈ L, (ρ g).symm (ρ g₀ (e.symm y)) ∈ e.source ∧
      κ (ι g) y = e ((ρ g).symm (ρ g₀ (e.symm y)))) ∧
      ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r → y ∈ e.source ∧ e y ∈ interior L)
    {ψ ψ' φ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hψ : ∀ z ∈ cthickening δ (tsupport χ), ψ z = 1) (hψ' : ∀ z ∈ tsupport ψ, ψ' z = 1)
    (hφ' : ∀ z ∈ L, φ' z = 1) {c D : G → M → ℂ} {Wc Wd : CoordinateSpace n × E → ℂ}
    (hWc : Continuous Wc) (hWd : Continuous Wd)
    (hWceq : ∀ g ∈ tsupport θ, ∀ z ∈ tsupport ψ, Wc (z, ι g) = c g (ρ g₀ (e.symm z)))
    (hWdeq : ∀ g ∈ tsupport θ, ∀ z ∈ tsupport ψ, Wd (z, ι g) = D g (ρ g₀ (e.symm z)))
    (hb : ∀ x η, b.principal.coefficient (x, η) = ψ x • ∫ g,
      (Wc (x, ι g) • ContinuousLinearMap.id ℂ ℂ) ∘L a.principal.coefficient
        (κ (ι g) x, ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ (ι g)) x)) η) ∘L
          (Wd (x, ι g) • ContinuousLinearMap.id ℂ ℂ)
        ∂(ν.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)))
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    Continuous (fun g ↦ θ g • (c g x * classicalPrincipalSymbol m ((ρ g).pushforwardOperator
      (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
        LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ * D g x)) ∧
      classicalPrincipalSymbol m ((ρ g₀).pushforwardOperator (e.chartQuantization he φ' ψ' b))
          x ξ =
        ∫ g, θ g • (c g x * classicalPrincipalSymbol m ((ρ g).pushforwardOperator
          (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
            LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ * D g x) ∂ν := by
  set T := LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
    LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)
  obtain ⟨y, rfl⟩ : ∃ y, ρ g₀ y = x := ⟨(ρ g₀).symm x, (ρ g₀).apply_symm_apply x⟩
  by_cases hys : y ∉ e.source
  · -- Off the chart source both sides vanish.
    have h0 (g : G) : θ g • (c g (ρ g₀ y) *
        classicalPrincipalSymbol m ((ρ g).pushforwardOperator T) (ρ g₀ y) ξ * D g (ρ g₀ y)) =
        0 := by
      by_cases hg : g ∈ tsupport θ
      · rw [classicalPrincipalSymbol_pushforwardOperator_mulLeft_comp_comp_mulLeft_eq_zero hP he r
          χ (fun h ↦ hys ((hgood g hg).2 y h).1), mul_zero, zero_mul, smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]
    refine ⟨continuous_const.congr fun g ↦ (h0 g).symm, ?_⟩
    rw [classicalPrincipalSymbol_pushforwardOperator (ρ g₀) y,
      e.classicalPrincipalSymbol_chartQuantization_of_notMem he φ' ψ' b hys,
      integral_eq_zero_of_ae (.of_forall h0)]
  rw [not_not] at hys
  rw [classicalPrincipalSymbol_pushforwardOperator (ρ g₀) y,
    e.classicalPrincipalSymbol_chartQuantization he φ' ψ' b hys, hb]
  -- The frequency `η` of `ξ ∘ dρ_{g₀}` read through `e` at `y`, and the weighted principal symbols
  -- `F g` of `a` at the transported frequencies, continuous in `g`.
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    ((ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g₀) y)).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace n) e y).inverse) with hη
  set F : G → ℂ →L[ℂ] ℂ := fun g ↦ (Wc (e y, ι g) • ContinuousLinearMap.id ℂ ℂ) ∘L
    a.principal.coefficient (κ (ι g) (e y),
      ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ (ι g)) (e y))) η) ∘L
        (Wd (e y, ι g) • ContinuousLinearMap.id ℂ ℂ) with hFdef
  have hF : Continuous F :=
    ((hWc.comp (continuous_const.prodMk hι)).smul continuous_const).clm_comp
      ((a.principal.continuous_coefficient_adjoint_ringInverse_fderiv (κ := fun g ↦ κ (ι g))
        ((hκ.continuous.comp (continuous_const.prodMk continuous_id)).comp hι)
        ((ContDiff.fderiv (f := fun p z ↦ κ p z) (n := 0)
          (hκ.comp (contDiff_snd.prodMk contDiff_fst)) contDiff_const (by simp)).continuous.comp
            hι) (fun g ↦ hκu (ι g) (e y)) η).clm_comp
          ((hWd.comp (continuous_const.prodMk hι)).smul continuous_const))
  have hint : Integrable (fun g ↦ θ g • F g) ν :=
    (hθc.smul hF).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpt (g : G) : θ g • (c g (ρ g₀ y) *
      classicalPrincipalSymbol m ((ρ g).pushforwardOperator T) (ρ g₀ y) ξ * D g (ρ g₀ y)) =
      (φ' (e y) * ψ' (e y) * ψ (e y) : ℝ) * (θ g • F g) 1 := by
    by_cases hg : g ∈ tsupport θ
    · rw [classicalPrincipalSymbol_pushforwardOperator_mulLeft_comp_comp_mulLeft_eq_mul hP he ha
        (hgood g hg).1 (hgood g hg).2 (hκδ (ι g)) hδr hδχ hψ hψ' hφ' hys]
      by_cases hψy : ψ (e y) = 0
      · simp [hψy]
      -- Where `ψ ≠ 0`, the weights read in the charts are `c` and `D`.
      have hyψ : e y ∈ tsupport ψ := subset_tsupport _ hψy
      have hcy := hWceq g hg (e y) hyψ
      have hDy := hWdeq g hg (e y) hyψ
      rw [e.left_inv hys] at hcy hDy
      -- A complex-linear map of `ℂ` is multiplication by its value at `1`.
      have hlin (A : ℂ →L[ℂ] ℂ) (z : ℂ) : A z = z * A 1 := by simpa using A.map_smul z 1
      simp only [hFdef, hη, ContinuousLinearMap.comp_apply, _root_.smul_apply,
        ContinuousLinearMap.id_apply, hcy, hDy, Complex.real_smul, smul_eq_mul, mul_one]
      rw [hlin _ (D g (ρ g₀ y))]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hg]
  refine ⟨(continuous_const.mul ((hθc.smul hF).clm_apply continuous_const)).congr
    fun g ↦ (hpt g).symm, ?_⟩
  have hw : ∫ g, F g ∂(ν.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)) = ∫ g, θ g • F g ∂ν := by
    rw [integral_withDensity_eq_integral_smul hθc.measurable.real_toNNReal]
    exact integral_congr_ae (.of_forall fun g ↦ by
      dsimp only
      rw [NNReal.smul_def, Real.coe_toNNReal _ (hθ0 g)])
  rw [hw, integral_congr_ae (.of_forall hpt), integral_const_mul, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.integral_apply hint, Complex.real_smul]
  push_cast
  ring

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace G] [ChartedSpace H G]
  [IsManifold I ∞ G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (ν : Measure G) [IsFiniteMeasure ν]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
/-- **The transition data near `g₀`.** For cutoffs `r`, `χ` in a chart `e`, there are a compact set
`L` in the chart target whose interior contains the `δ`-thickenings of the supports of `r` and
`χ`, the homeomorphisms `κ` of `exists_homeomorph_family_transition` for `L` and `δ`, and an open
neighbourhood `U` of `g₀` on which the transition maps agree with `κ` on `L` and `(ρ g)⁻¹ ∘ ρ g₀`
maps no point outside `e⁻¹(interior L)` into `e⁻¹(supp r)`. -/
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
            ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r → y ∈ e.source ∧ e y ∈ interior L := by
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
  -- A point which some `(ρ g)⁻¹ ∘ ρ g₀` maps into `e⁻¹(supp r)` lies in an invariant compact set
  -- `K`. Near `g₀`, `(ρ g)⁻¹ ∘ ρ g₀` maps the compact set `K \ e⁻¹(interior L)` off `e⁻¹(supp r)`.
  obtain ⟨K, hK, hCK, hKρ⟩ := exists_isCompact_superset_forall_apply_mem_iff hρ.continuous
    (e.isCompact_symm_image_tsupport r)
  have hev₂ : ∀ᶠ g in 𝓝 g₀, ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r →
      y ∈ e.source ∩ e ⁻¹' interior L := by
    refine ((hK.diff (e.continuousOn.isOpen_inter_preimage e.open_source
      isOpen_interior)).eventually_forall_mem_of_continuousWithinAt
      (F := fun g y ↦ (ρ g).symm (ρ g₀ y)) (subset_univ _)
      (e.isCompact_symm_image_tsupport r).isClosed.isOpen_compl
      (fun y _ ↦ (hρ.continuous.comp (continuous_fst.prodMk
        ((ρ g₀).continuous.comp continuous_snd))).continuousWithinAt)
      fun y hy ↦ ?_).mono fun g hg y hy ↦ by_contra fun h ↦ hg y ⟨?_, h⟩ hy
    · simpa using fun h ↦ hy.2 (hCΩ h)
    · rw [← hKρ g₀, ← (ρ g).apply_symm_apply (ρ g₀ y), hKρ g]
      exact hCK hy
  refine ⟨L, hL, hLt, δ, (cthickening_subset_of_subset δ subset_union_left).trans hδL,
    (cthickening_subset_of_subset δ subset_union_right).trans hδL, κ, hκ, hκsymm, hκs, hκδ, hκu,
    hκh, _, isOpen_interior, mem_interior_iff_mem_nhds.2 (hev.and hev₂), fun g hg ↦ ?_⟩
  obtain ⟨⟨hgc, hgL⟩, hgr⟩ := interior_subset hg
  exact ⟨hgc, hgL, hgr⟩

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [T2Space G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- **A weight read in charts.** Let `w g x` be smooth jointly in `g ∈ G` and `x ∈ M`, let `e` be a
chart of `M`, and let `ι : G → E` agree with the chart `c` of `G` at `g₀` on a compact set `S` in
the source of `c`. There is a smooth function `W` on `ℝⁿ × E` with
`W (z, ι g) = w g (ρ g₀ (e⁻¹ z))` for `z` in a compact subset of the target of `e` and `g ∈ S`: a
smooth extension of the weight read through `c⁻¹` and `ρ g₀ ∘ e⁻¹`. -/
private theorem exists_contDiff_eq_weight {w : G → M → ℂ}
    (hw : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ w p.1 p.2)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) (g₀ : G)
    {Kz : Set (CoordinateSpace n)} (hKz : IsCompact Kz) (hKze : Kz ⊆ e.target) {S : Set G}
    (hS : IsCompact S) (hSc : S ⊆ (extChartAt I g₀).source) {ι : G → E}
    (hιS : ∀ g ∈ S, ι g = extChartAt I g₀ g) :
    ∃ W : CoordinateSpace n × E → ℂ, ContDiff ℝ ∞ W ∧ ∀ z ∈ Kz, ∀ g ∈ S,
      W (z, ι g) = w g (ρ g₀ (e.symm z)) := by
  have hf : ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × E ↦
      w ((extChartAt I g₀).symm q.2) (ρ g₀ (e.symm q.1))) (e.target ×ˢ (extChartAt I g₀).target) :=
    contMDiffOn_iff_contDiffOn.1
      (hw.comp_contMDiffOn (contMDiffOn_extChartAt_symm_prodMk_comp_symm he g₀))
  obtain ⟨W, hW, -, -, -, hWK⟩ := hf.exists_contDiff_eventuallyEq_on_isCompact
    (hKz.prod (hS.image_of_continuousOn ((continuousOn_extChartAt g₀).mono hSc)))
    (e.open_target.prod (isOpen_extChartAt_target g₀))
    (prod_mono hKze (image_subset_iff.2 fun g hg ↦ (extChartAt I g₀).map_source (hSc hg)))
  refine ⟨W, hW, fun z hz g hg ↦ ?_⟩
  rw [hιS g hg, (hWK (z, _) ⟨hz, mem_image_of_mem _ hg⟩).eq_of_nhds]
  dsimp only
  rw [(extChartAt I g₀).left_inv (hSc hg)]

/-- **The weighted Haar average of a chart piece, near one group element.** Let `P` be a classical
pseudodifferential operator of order `m`, `T = r P χ` its piece between two cutoffs `r`, `χ` in a
chart `e`, and let `c g x` and `D g x` be weights, smooth jointly in `g ∈ G` and `x ∈ M`. Every
`g₀ ∈ G` has an open neighbourhood `U` such that, for every continuous `θ ≥ 0` supported in `U`, the
weighted average `u ↦ ∫ θ(g) c(g, ·) ((ρ g)_* T) (D(g, ·) u) dν(g)` is a classical
pseudodifferential operator of order `m`, with integrable integrand, whose principal symbol is the
weighted average of `c(g, ·) D(g, ·)` times the principal symbols of the `(ρ g)_* T`, with an
integrand continuous in `g`.

Near `g₀` the transition maps `y ↦ e((ρ g)⁻¹ (ρ g₀ (e⁻¹ y)))` agree on a compact neighbourhood
`L` of the supports of `r` and `χ` with homeomorphisms `κ_p` close to the identity, smooth in the
chart coordinate `p` of `g` (`exists_transition_data`). Moved back by `ρ g₀`, the weighted average
is an average of transported chart quantizations of the symbol `a` of `T`, with the weights read
in the charts (`exists_contDiff_eq_weight`) acting as maps of the fibres `ℂ` on the output and the
input. It is the quantization of a classical symbol `b` of order `m`
(`TauCeti.ClassicalSymbol.exists_integral_apply_quantizeSchwartzValue_comp_eq`), so the weighted
average is the pushforward by `ρ g₀` of a chart quantization of `b`, and the principal symbol of
`b` is the weighted average of the transported principal symbols of `a`
(`continuous_and_classicalPrincipalSymbol_pushforwardOperator_chartQuantization`). -/
private theorem exists_isOpen_forall_exists_mem_classical_integral_smul {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) {c : G → M → ℂ}
    (hc : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ c p.1 p.2)
    {D : G → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ D p.1 p.2)
    (g₀ : G) :
    ∃ U : Set G, IsOpen U ∧ g₀ ∈ U ∧ ∀ θ : G → ℝ, Continuous θ → (∀ g, 0 ≤ θ g) →
      tsupport θ ⊆ U → ∃ Q ∈ classicalPseudodifferentialOperators m, (∀ u x,
        Integrable (fun g ↦ θ g • (c g x * (ρ g).pushforwardOperator
          (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
            LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) (D g * u) x)) ν ∧
        Q u x = ∫ g, θ g • (c g x * (ρ g).pushforwardOperator
          (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
            LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) (D g * u) x) ∂ν) ∧
        ∀ x ξ, Continuous (fun g ↦ θ g • (c g x * classicalPrincipalSymbol m
          ((ρ g).pushforwardOperator (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ
            P ∘ₗ LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ * D g x)) ∧
          classicalPrincipalSymbol m Q x ξ = ∫ g, θ g • (c g x * classicalPrincipalSymbol m
            ((ρ g).pushforwardOperator (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ
              P ∘ₗ LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ * D g x) ∂ν := by
  set T := LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
    LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)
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
  have hιg (g : G) (hg : g ∈ tsupport θ) : ι g = extChartAt I g₀ g :=
    DFunLike.congr_fun hι ⟨g, hg⟩
  have hgood (g : G) (hg : g ∈ tsupport θ) : (∀ y ∈ L, (ρ g).symm (ρ g₀ (e.symm y)) ∈ e.source ∧
      κ (ι g) y = e ((ρ g).symm (ρ g₀ (e.symm y)))) ∧
      ∀ y, (ρ g).symm (ρ g₀ y) ∈ e.symm '' tsupport r → y ∈ e.source ∧ e y ∈ interior L := by
    rw [hιg g hg]
    exact (hU g (hθU hg)).2
  have : IsFiniteMeasure (ν.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity_ofReal
      (hθc.integrable_of_hasCompactSupport (.of_compactSpace _)).hasFiniteIntegral
  have hθm : Measurable fun g ↦ (θ g).toNNReal := hθc.measurable.real_toNNReal
  -- Cutoffs: `ψ = 1` near the `δ`-thickening of `supp χ`, `ψ' = 1` near `supp ψ`, `φ' = 1` on `L`.
  obtain ⟨ψ, hψ1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) χ.hasCompactSupport.isCompact.cthickening
    ((hδχ.trans interior_subset).trans hLt)
  obtain ⟨ψ', hψ'1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  obtain ⟨φ', hφ'1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) hL hLt
  -- The weights read in the charts, on `L ∪ supp ψ` and `supp θ`.
  obtain ⟨Wc, hWc, hWceq⟩ := exists_contDiff_eq_weight (ρ := ρ) hc he g₀
    (hL.union ψ.hasCompactSupport.isCompact) (union_subset hLt ψ.tsupport_subset)
    (isClosed_tsupport θ).isCompact (fun g hg ↦ (hU g (hθU hg)).1) hιg
  obtain ⟨Wd, hWd, hWdeq⟩ := exists_contDiff_eq_weight (ρ := ρ) (w := fun g x ↦ D g x) hD he g₀
    (hL.union ψ.hasCompactSupport.isCompact) (union_subset hLt ψ.tsupport_subset)
    (isClosed_tsupport θ).isCompact (fun g hg ↦ (hU g (hθU hg)).1) hιg
  obtain ⟨b, hbσ, hb⟩ := ClassicalSymbol.exists_integral_apply_quantizeSchwartzValue_comp_eq a hK
    haK (ν.withDensity fun g ↦ ((θ g).toNNReal : ℝ≥0∞)) κ hκ hκs ι.continuous ψ.contDiff
    ψ.hasCompactSupport (fun y z _ ↦ hκu _ z) (fun y x _ z _ ↦ hκh _ x z)
    (L := fun q ↦ Wc q • ContinuousLinearMap.id ℂ ℂ) (hWc.smul contDiff_const)
    (R := fun q ↦ Wd q • ContinuousLinearMap.id ℂ ℂ) (hWd.smul contDiff_const)
  refine ⟨(ρ g₀).pushforwardOperator (e.chartQuantization he φ' ψ' b),
    pushforwardOperator_mem_classicalPseudodifferentialOperators _
      (e.chartQuantization_mem_classicalPseudodifferentialOperators he φ' ψ' b), fun u x ↦ ?_,
    continuous_and_classicalPrincipalSymbol_pushforwardOperator_chartQuantization ν hP he ha hκ hκu
      ι.continuous hδr (hδχ.trans interior_subset) hκδ hθc hθ0 hgood
      (fun z hz ↦ hψ1.self_of_nhdsSet z hz) (fun z hz ↦ hψ'1.self_of_nhdsSet z hz)
      (fun z hz ↦ hφ'1.self_of_nhdsSet z hz) hWc.continuous hWd.continuous
      (fun g hg z hz ↦ hWceq z (.inr hz) g hg) (fun g hg z hz ↦ hWdeq z (.inr hz) g hg) hbσ⟩
  obtain ⟨y, rfl⟩ : ∃ y, ρ g₀ y = x := ⟨(ρ g₀).symm x, (ρ g₀).apply_symm_apply x⟩
  -- The inputs `v g = (ψ (D(g, ·) uA)) ∘ (κ (ι g))⁻¹`, as Schwartz functions.
  set uA := e.cutoffPushforwardSchwartz he ψ' (compRightComplexAlgEquiv (ρ g₀) u)
  have hvs (g : G) : ContDiff ℝ ∞ fun z ↦ ψ ((κ (ι g)).symm z) •
      (Wd ((κ (ι g)).symm z, ι g) * uA ((κ (ι g)).symm z)) :=
    (ψ.contDiff.comp (hκsymm (ι g))).smul ((hWd.comp ((hκsymm (ι g)).prodMk contDiff_const)).mul
      ((uA.smooth ⊤).comp (hκsymm (ι g))))
  set v : G → 𝓢(CoordinateSpace n, ℂ) := fun g ↦
    ((ψ.hasCompactSupport.comp_homeomorph (κ (ι g)).symm).smul_right).toSchwartzMap (hvs g)
  have hv (g : G) (z : CoordinateSpace n) : v g (κ (ι g) z) = ψ z • (Wd (z, ι g) * uA z) := by
    simp [v, Homeomorph.symm_apply_apply]
  obtain ⟨hint, heq⟩ := hb uA v (fun g z ↦ by simp [hv]) (e y)
  exact integrable_and_pushforwardOperator_chartQuantization_eq_integral ν he ha
    (hδr.trans interior_subset) (hδχ.trans interior_subset) hκδ hθ0 hθm
    (fun g hg ↦ ⟨(hgood g hg).1, fun y hy ↦
      ((hgood g hg).2 y hy).imp_right fun h ↦ interior_subset h⟩)
    (fun z hz ↦ hψ1.self_of_nhdsSet z hz) (fun z hz ↦ hψ'1.self_of_nhdsSet z hz)
    (fun z hz ↦ hφ'1.self_of_nhdsSet z hz)
    (fun g hg z hz ↦ hWceq z (.inl hz) g hg) (fun g hg z hz ↦ hWdeq z (.inr hz) g hg) u y hv hint
    heq

/-- **The weighted Haar average of a chart piece.** For a classical pseudodifferential operator `P`
of order `m`, cutoffs `r`, `χ` in a chart `e` and weights `c g x`, `D g x` smooth jointly in
`g ∈ G` and `x ∈ M`, the weighted Haar average `u ↦ ∫ c(g, ·) ((ρ g)_* (r P χ)) (D(g, ·) u) dν(g)`
is a classical pseudodifferential operator of order `m`, with integrable integrand, whose principal
symbol is the Haar average of `c(g, ·) D(g, ·)` times the principal symbols of the
`(ρ g)_* (r P χ)`, which are continuous in `g`: a partition of unity on the compact group
subordinate to the neighbourhoods of `exists_isOpen_forall_exists_mem_classical_integral_smul`
splits it into finitely many local averages. -/
private theorem exists_mem_classical_integral_pushforwardOperator_mulLeft_comp_comp_mulLeft
    {m : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (r χ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) {c : G → M → ℂ}
    (hc : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ c p.1 p.2)
    {D : G → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ D p.1 p.2) :
    ∃ Q ∈ classicalPseudodifferentialOperators m, (∀ u x,
      Integrable (fun g ↦ c g x * (ρ g).pushforwardOperator
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) (D g * u) x) ν ∧
      Q u x = ∫ g, c g x * (ρ g).pushforwardOperator
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)) (D g * u) x ∂ν) ∧
      ∀ x ξ, Continuous (fun g ↦ c g x * classicalPrincipalSymbol m ((ρ g).pushforwardOperator
        (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ * D g x) ∧
        classicalPrincipalSymbol m Q x ξ = ∫ g, c g x * classicalPrincipalSymbol m
          ((ρ g).pushforwardOperator (LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ
            P ∘ₗ LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1))) x ξ * D g x ∂ν := by
  set T := LinearMap.mulLeft ℂ (e.complexCutoffPullback he r 1) ∘ₗ P ∘ₗ
    LinearMap.mulLeft ℂ (e.complexCutoffPullback he χ 1)
  choose U hUo hgU hU using
    exists_isOpen_forall_exists_mem_classical_integral_smul ν hP he r χ hρ hc hD
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun g _ ↦ mem_iUnion.2 ⟨g, hgU g⟩
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i : t ↦ U i)
    (fun i ↦ hUo i) fun g hg ↦ by
      obtain ⟨i, hi, hgi⟩ := mem_iUnion₂.1 (ht hg)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hgi⟩
  choose Q hQ hQeq hQσ using fun i : t ↦ hU i (f i) (f i).continuous (f.nonneg i) (hf i)
  have hsplit (F : G → ℂ) (g : G) : F g = ∑ i, f i g • F g := by
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_fintype, f.sum_eq_one (mem_univ g), one_smul]
  refine ⟨∑ i, Q i, Submodule.sum_mem _ fun i _ ↦ hQ i, fun u x ↦ ?_, fun x ξ ↦ ?_⟩
  swap
  · -- The principal symbols split along the partition of unity in the same way.
    rw [funext (hsplit fun g ↦
      c g x * classicalPrincipalSymbol m ((ρ g).pushforwardOperator T) x ξ * D g x),
      classicalPrincipalSymbol_sum _ fun i _ ↦ hQ i]
    refine ⟨continuous_finsetSum _ fun i _ ↦ (hQσ i x ξ).1, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦
      (hQσ i x ξ).1.integrable_of_hasCompactSupport (.of_compactSpace _)]
    exact Finset.sum_congr rfl fun i _ ↦ (hQσ i x ξ).2
  rw [funext (hsplit fun g ↦ c g x * (ρ g).pushforwardOperator T (D g * u) x)]
  refine ⟨integrable_finsetSum _ fun i _ ↦ (hQeq i u x).1, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ (hQeq i u x).1]
  simp [Finset.sum_apply, fun i ↦ (hQeq i u x).2]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace G]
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

/-! ### Localizing the average over compact sets -/

/-- **The weighted Haar average of an operator split into chart pieces.** Let `P` be a classical
pseudodifferential operator of order `m` that is a finite sum of its pieces `rᵢ P χᵢ` between
cutoffs in charts. Then its weighted Haar average, whose integrand is integrable, is classical of
order `m`, and its principal symbol is the weighted average of the moved principal symbol of `P`,
which is continuous in the group element. -/
private theorem exists_mem_classical_integral_of_eq_sum {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m) {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (r χ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (hsplit : P = ∑ i, LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (r i) 1) ∘ₗ P ∘ₗ
      LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (χ i) 1))
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) {c : G → M → ℂ}
    (hc : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ c p.1 p.2)
    {D : G → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ D p.1 p.2) :
    ∃ Q ∈ classicalPseudodifferentialOperators m,
      (∀ u x, Integrable (fun g ↦ c g x * (ρ g).pushforwardOperator P (D g * u) x) ν ∧
        Q u x = ∫ g, c g x * (ρ g).pushforwardOperator P (D g * u) x ∂ν) ∧
      ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
        Continuous (fun g ↦ c g x * classicalPrincipalSymbol m P ((ρ g).symm x)
          (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g)
            ((ρ g).symm x))) * D g x) ∧
          classicalPrincipalSymbol m Q x ξ =
            ∫ g, c g x * classicalPrincipalSymbol m P ((ρ g).symm x)
              (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g)
                ((ρ g).symm x))) * D g x ∂ν := by
  choose Q hQ hQeq hQσ using fun i ↦
    exists_mem_classical_integral_pushforwardOperator_mulLeft_comp_comp_mulLeft ν hP (he i)
      (r i) (χ i) hρ hc hD
  have hs (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) (g : G) :
      c g x * (ρ g).pushforwardOperator P (D g * u) x = ∑ i, c g x * (ρ g).pushforwardOperator
        (LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (r i) 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (χ i) 1)) (D g * u) x := by
    conv_lhs => rw [hsplit]
    simp [map_sum, Finset.mul_sum]
  refine ⟨∑ i, Q i, Submodule.sum_mem _ fun i _ ↦ hQ i, fun u x ↦ ?_, fun x ξ ↦ ?_⟩
  · rw [funext (hs u x)]
    refine ⟨integrable_finsetSum _ fun i _ ↦ (hQeq i u x).1, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ (hQeq i u x).1]
    simp [Finset.sum_apply, fun i ↦ (hQeq i u x).2]
  · simp_rw [← sum_classicalPrincipalSymbol_pushforwardOperator_mulLeft_comp_comp_mulLeft hP he r χ
      hsplit, Finset.mul_sum, Finset.sum_mul]
    refine ⟨continuous_finsetSum _ fun i _ ↦ (hQσ i x ξ).1, ?_⟩
    rw [classicalPrincipalSymbol_sum _ fun i _ ↦ hQ i, integral_finsetSum _ fun i _ ↦
      (hQσ i x ξ).1.integrable_of_hasCompactSupport (.of_compactSpace _)]
    exact Finset.sum_congr rfl fun i _ ↦ (hQσ i x ξ).2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [ChartedSpace H G] [IsManifold I ∞ G] [T2Space G]
  [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- **Localizing an operator along the orbits of a compact set.** Let `P` be a classical
pseudodifferential operator of order `m` and `K` a compact set. There is a classical
pseudodifferential operator `P'` of order `m` which is a finite sum of its pieces between cutoffs in
charts, and whose outputs agree with those of `P` near `(ρ g)⁻¹ x` for all `g ∈ G` and `x ∈ K`. It
is `f P θ` for compactly supported smooth functions `f` and `θ`, where `f = 1` near an invariant
compact set containing `K` and `f P θ = f P`. -/
private theorem exists_eq_sum_and_eventually_apply_eq [NeZero n] {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hρ : Continuous fun p : G × M ↦ (ρ p.1).symm p.2) {K : Set M} (hK : IsCompact K) :
    ∃ P' ∈ classicalPseudodifferentialOperators m,
      (∃ (ι : Type u) (_ : Fintype ι) (e : ι → OpenPartialHomeomorph M (CoordinateSpace n))
        (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (r χ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
        P' = ∑ i, LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (r i) 1) ∘ₗ P' ∘ₗ
          LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (χ i) 1)) ∧
      ∀ (g : G), ∀ x ∈ K, ∀ᶠ y in 𝓝 ((ρ g).symm x), ∀ u, P' u y = P u y := by
  obtain ⟨K', hK', hKK', hK'ρ⟩ := exists_isCompact_superset_forall_apply_mem_iff hρ hK
  obtain ⟨f, hfc, hf⟩ := hK'.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  have hfc' := ContMDiffMap.hasCompactSupport_ofReal.2 hfc
  obtain ⟨θ, hθc, hθ⟩ := (mem_classicalPseudodifferentialOperators_iff.1
    hP).1.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq hfc'
  obtain ⟨ι, hι, e, he, r, χ, hsplit⟩ :=
    exists_forall_mulLeft_comp_comp_mulLeft_eq_of_hasCompactSupport hfc' hθc
  refine ⟨LinearMap.mulLeft ℂ (ContMDiffMap.ofReal f) ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ θ,
    mulLeft_comp_mem_classicalPseudodifferentialOperators
      (comp_mulLeft_mem_classicalPseudodifferentialOperators hP _) _,
    ⟨ι, hι, e, he, r, χ, ?_⟩, fun g x hx ↦ ?_⟩
  · -- Multiplication by `f` and `θ` commutes with the cutoffs.
    conv_lhs => rw [hsplit P]
    ext u x
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sum_apply, Finset.mul_sum,
      mul_left_comm]
  · have hxK' : (ρ g).symm x ∈ K' := by
      rw [← hK'ρ g, (ρ g).apply_symm_apply]
      exact hKK' hx
    refine (hf.filter_mono (nhds_le_nhdsSet hxK')).mono fun y hy u ↦ ?_
    rw [hθ]
    simp [hy]

/-- **The weighted Haar average over a compact set.** For a classical pseudodifferential operator
`P` of order `m` and a compact set `K`, there is a classical pseudodifferential operator of order
`m` that agrees on `K` with the weighted Haar average of `P`, and whose principal symbol over `K` is
the weighted average of the moved principal symbol of `P`, which is continuous in the group element.
It is the average of an operator as in `exists_eq_sum_and_eventually_apply_eq`. -/
private theorem exists_mem_classical_integral_of_isCompact [NeZero n] {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) {c : G → M → ℂ}
    (hc : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ c p.1 p.2)
    {D : G → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ D p.1 p.2)
    {K : Set M} (hK : IsCompact K) :
    ∃ Q ∈ classicalPseudodifferentialOperators m,
      (∀ u, ∀ x ∈ K, Integrable (fun g ↦ c g x * (ρ g).pushforwardOperator P (D g * u) x) ν ∧
        Q u x = ∫ g, c g x * (ρ g).pushforwardOperator P (D g * u) x ∂ν) ∧
      ∀ x ∈ K, ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ,
        Continuous (fun g ↦ c g x * classicalPrincipalSymbol m P ((ρ g).symm x)
          (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g)
            ((ρ g).symm x))) * D g x) ∧
          classicalPrincipalSymbol m Q x ξ =
            ∫ g, c g x * classicalPrincipalSymbol m P ((ρ g).symm x)
              (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g)
                ((ρ g).symm x))) * D g x ∂ν := by
  obtain ⟨P', hP', ⟨ι, _, e, he, r, χ, hsplit⟩, hP'P⟩ :=
    exists_eq_sum_and_eventually_apply_eq hP hρ.continuous hK
  obtain ⟨Q, hQ, hQeq, hQσ⟩ :=
    exists_mem_classical_integral_of_eq_sum ν hP' he r χ hsplit hρ hc hD
  refine ⟨Q, hQ, fun u x hx ↦ ?_, fun x hx ξ ↦ ?_⟩
  · simpa only [pushforwardOperator_apply_apply, (hP'P _ x hx).self_of_nhds] using hQeq u x
  · simpa only [classicalPrincipalSymbol_eq_of_eventually_apply_eq hP' hP (hP'P _ x hx)]
      using hQσ x ξ

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless]
  [ChartedSpace H G] [IsManifold I ∞ G] [T2Space G] [OpensMeasurableSpace G]
  [IsFiniteMeasure ν] in
/-- **The weighted Haar average is properly supported.** Let `P` be properly supported and let `K`
be a compact set, contained in the invariant compact set `K₁`. If `K₂` controls the supports of `P`
for `K₁`, then an invariant compact set `K'` containing `K₂` controls those of the average for
`K`. -/
private theorem exists_isCompact_integral_pushforwardOperator_eq_zero (hP : IsProperlySupported P)
    (hρ : Continuous fun p : G × M ↦ (ρ p.1).symm p.2) (c : G → M → ℂ)
    (D : G → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) {K : Set M} (hK : IsCompact K) :
    ∃ K' : Set M, IsCompact K' ∧
      (∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, tsupport u ⊆ K → ∀ x ∉ K',
        ∫ g, c g x * (ρ g).pushforwardOperator P (D g * u) x ∂ν = 0) ∧
      ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, (∀ᶠ y in 𝓝ˢ K', u y = 0) → ∀ x ∈ K,
        ∫ g, c g x * (ρ g).pushforwardOperator P (D g * u) x ∂ν = 0 := by
  obtain ⟨K₁, hK₁, hKK₁, hK₁ρ⟩ := exists_isCompact_superset_forall_apply_mem_iff hρ hK
  obtain ⟨K₂, hK₂, hP₁, hP₂⟩ := isProperlySupported_iff.1 hP K₁ hK₁
  obtain ⟨K', hK', hK₂K', hK'ρ⟩ := exists_isCompact_superset_forall_apply_mem_iff hρ hK₂
  refine ⟨K', hK', fun u hu x hx ↦ ?_, fun u hu x hx ↦ ?_⟩ <;>
    refine integral_eq_zero_of_ae (.of_forall fun g ↦ mul_eq_zero_of_right _ ?_) <;>
    rw [pushforwardOperator_apply_apply]
  · -- `(D(g, ·) u) ∘ ρ g` is supported in `K₁`, and `(ρ g)⁻¹ x` is not in `K₂`.
    refine image_eq_zero_of_notMem_tsupport fun h ↦ hx ?_
    rw [← (ρ g).apply_symm_apply x, hK'ρ g]
    refine hK₂K' (hP₁ _ (closure_minimal (fun y hy ↦ ?_) hK₁.isClosed) h)
    refine (hK₁ρ g y).1 (hKK₁ (hu (subset_tsupport _ fun h0 ↦ hy ?_)))
    simp [h0]
  · -- `(D(g, ·) u) ∘ ρ g` vanishes near `K₂`, and `(ρ g)⁻¹ x` is in `K₁`.
    refine hP₂ _ (((ρ g).continuous.tendsto_nhdsSet fun y hy ↦ (hK'ρ g y).2 (hK₂K' hy)).eventually
      hu |>.mono fun y hy ↦ by simp [hy]) _ ?_
    rw [← hK₁ρ g, (ρ g).apply_symm_apply]
    exact hKK₁ hx

/-! ### Dimension zero -/

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless]
  [ChartedSpace H G] [IsManifold I ∞ G] [T2Space G] in
/-- **The weighted Haar average in dimension `0`.** On a manifold modelled on `ℝ⁰` every function is
smooth, so the average of a properly supported operator is an operator on smooth functions. It is
properly supported, hence classical of every order. -/
private theorem exists_mem_classical_integral_of_dim_eq_zero (hn : n = 0)
    (hP : IsProperlySupported P) (hρ : Continuous fun p : G × M ↦ (ρ p.1).symm p.2)
    {c : G → M → ℂ} (hc : Continuous fun p : G × M ↦ c p.1 p.2)
    {D : G → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : Continuous fun p : G × M ↦ D p.1 p.2) (m : ℝ) :
    ∃ Q ∈ classicalPseudodifferentialOperators m, ∀ u x,
      Integrable (fun g ↦ c g x * (ρ g).pushforwardOperator P (D g * u) x) ν ∧
        Q u x = ∫ g, c g x * (ρ g).pushforwardOperator P (D g * u) x ∂ν := by
  have : DiscreteTopology M := by
    subst hn
    exact ChartedSpace.discreteTopology (CoordinateSpace 0) M
  have hint (u x) : Integrable (fun g ↦ c g x * (ρ g).pushforwardOperator P (D g * u) x) ν := by
    have hv (y : M) : Continuous fun g ↦ (ρ g).compRightComplexAlgEquiv (D g * u) y := by
      -- `ρ g` is the inverse of `(ρ g)⁻¹`, whose values are continuous in `g` by `hρ`.
      have hsymm (z : M) : Continuous fun g ↦ (ρ g).toEquiv.symm z := by
        simpa only [toEquiv_coe_symm, comp_def] using hρ.comp (.prodMk_left z)
      have hy : Continuous fun g ↦ ρ g y := by
        simpa only [Equiv.symm_symm, coe_toEquiv] using continuous_equiv_symm_apply hsymm y
      simp only [compRightComplexAlgEquiv_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
      exact (hD.comp (continuous_id.prodMk hy)).mul (u.contMDiff.continuous.comp hy)
    simp only [pushforwardOperator_apply_apply]
    exact ((hc.comp (.prodMk_left x)).mul (hP.continuous_apply_of_discreteTopology hv
      (hρ.comp (.prodMk_left x)))).integrable_of_hasCompactSupport (.of_compactSpace _)
  let T (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨fun x ↦ ∫ g, c g x * (ρ g).pushforwardOperator P (D g * u) x ∂ν,
      contMDiff_of_discreteTopology⟩
  have hT (u x) : T u x = ∫ g, c g x * (ρ g).pushforwardOperator P (D g * u) x ∂ν :=
    congrFun (ContMDiffMap.coeFn_mk _ contMDiff_of_discreteTopology) x
  let Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    { toFun := T
      map_add' u v := by
        ext x
        simp only [ContMDiffMap.coe_add, Pi.add_apply, hT, mul_add, map_add]
        exact integral_add (hint u x) (hint v x)
      map_smul' a u := by
        ext x
        simp only [RingHom.id_apply, ContMDiffMap.complex_smul_apply, hT, mul_smul_comm, map_smul,
          mul_left_comm _ a, integral_const_mul] }
  refine ⟨Q, mem_classicalPseudodifferentialOperators_of_dim_eq_zero hn
    (isProperlySupported_iff.2 fun K hK ↦ ?_) m, fun u x ↦ ⟨hint u x, hT u x⟩⟩
  obtain ⟨K', hK', h₁, h₂⟩ :=
    exists_isCompact_integral_pushforwardOperator_eq_zero ν hP hρ c D hK
  exact ⟨K', hK', fun u hu ↦ closure_minimal (fun x hx ↦ by_contra fun h ↦
    hx ((hT u x).trans (h₁ u hu x h))) hK'.isClosed, fun u hu x hx ↦ (hT u x).trans (h₂ u hu x hx)⟩

/-! ### The Haar average is classical -/

/-- **Weighted Haar averages of classical pseudodifferential operators are classical.** Let `M` be a
manifold, not necessarily compact, and let a compact boundaryless manifold `G` act on `M` by
diffeomorphisms `ρ g`, with smooth inverse action `(g, x) ↦ (ρ g)⁻¹ x`; for instance a compact Lie
group acting smoothly. Let `c g x` and `D g x` be weights, smooth jointly in `g ∈ G` and
`x ∈ M`. For every finite measure `ν` on `G` and every classical pseudodifferential operator `P` of
order `m`, the weighted Haar average

`u ↦ ∫ c(g, ·) ((ρ g)_* P) (D(g, ·) u) dν(g)`,

whose integrand is integrable, is a classical pseudodifferential operator of order `m`. No measure
on `M` is needed. Its principal symbol is computed by
`TauCeti.integrable_and_classicalPrincipalSymbol_eq_integral_mul_of_forall_apply_eq_integral`.

The weights are what a fibrewise-linear action of `G` on vector bundles contributes when the moved
operators `g ∘ P ∘ g⁻¹` between bundles are read in frames: there `c` and `D` are matrix
coefficients of the actions on the fibres. -/
theorem exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) {c : G → M → ℂ}
    (hc : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ c p.1 p.2)
    {D : G → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ D p.1 p.2)
    {m : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m) :
    ∃ Q ∈ classicalPseudodifferentialOperators m, ∀ u x,
      Integrable (fun g ↦ c g x * (ρ g).pushforwardOperator P (D g * u) x) ν ∧
        Q u x = ∫ g, c g x * (ρ g).pushforwardOperator P (D g * u) x ∂ν := by
  rcases eq_or_ne n 0 with hn | hn
  · exact exists_mem_classical_integral_of_dim_eq_zero ν hn
      (mem_classicalPseudodifferentialOperators_iff.1 hP).1 hρ.continuous hc.continuous
      hD.continuous m
  have : NeZero n := ⟨hn⟩
  obtain ⟨Q, hQ, hQeq⟩ := exists_mem_classicalPseudodifferentialOperators_forall_apply_eq
    (fun K hK ↦ exists_isCompact_integral_pushforwardOperator_eq_zero ν
      (mem_classicalPseudodifferentialOperators_iff.1 hP).1 hρ.continuous c D hK) fun K hK ↦ by
      obtain ⟨Q, hQ, hQeq, -⟩ := exists_mem_classical_integral_of_isCompact ν hP hρ hc hD hK
      exact ⟨Q, hQ, fun u x hx ↦ (hQeq u x hx).2⟩
  refine ⟨Q, hQ, fun u x ↦ ⟨?_, hQeq u x⟩⟩
  obtain ⟨_, -, hint, -⟩ :=
    exists_mem_classical_integral_of_isCompact ν hP hρ hc hD (isCompact_singleton (x := x))
  exact (hint u x rfl).1

/-- **The Haar average of a classical pseudodifferential operator is classical.** Let `M` be a
manifold, not necessarily compact, and let a compact boundaryless manifold `G` act on `M` by
diffeomorphisms `ρ g`, with smooth inverse action `(g, x) ↦ (ρ g)⁻¹ x`; for instance a compact Lie
group acting smoothly. For every finite measure `ν` on `G`, such as its normalized Haar
measure, and every classical pseudodifferential operator `P` of order `m`, the Haar average
`u ↦ ∫ ((ρ g)_* P) u dν(g)`, whose integrand is integrable, is a classical pseudodifferential
operator of order `m`. This is the case `c = D = 1` of
`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator`.
-/
theorem exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    {m : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m) :
    ∃ Q ∈ classicalPseudodifferentialOperators m, ∀ u x,
      Integrable (fun g ↦ (ρ g).pushforwardOperator P u x) ν ∧
        Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν := by
  simpa using
    exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator ν hρ
      (c := fun _ _ ↦ 1) contMDiff_const (D := fun _ ↦ 1) (by simpa using contMDiff_const) hP

/-! ### The principal symbol of the Haar average -/

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- **The moved principal symbol is continuous in the group element.** Let a compact boundaryless
manifold `G` act on a manifold `M` by diffeomorphisms `ρ g`, with smooth inverse action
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
  -- The local average is taken against a measure on `G`; use the Borel structure.
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨_, -, -, hσ⟩ := exists_mem_classical_integral_of_isCompact (0 : Measure G) hP hρ
    (c := fun _ _ ↦ 1) contMDiff_const (D := fun _ ↦ 1) (by simpa using contMDiff_const)
    (isCompact_singleton (x := x))
  simpa using (hσ x rfl ξ).1

/-- **The principal symbol of a weighted Haar average.** Let a compact boundaryless manifold `G`,
for instance a compact Lie group, act on a manifold `M` by diffeomorphisms `ρ g`, with
smooth inverse action `(g, x) ↦ (ρ g)⁻¹ x`, let `c g x` and `D g x` be weights, smooth jointly in
`g ∈ G` and `x ∈ M`, let `ν` be a finite measure on `G` and let `P` be a classical
pseudodifferential operator of order `m`. If `Q` is the weighted Haar average of `P`,
`Q u (x) = ∫ c(g, x) ((ρ g)_* P) (D(g, ·) u) (x) dν(g)` for all `u` and `x`, then the principal
symbol of `Q` is the weighted average of the principal symbol of `P` over the action of `G` on the
cotangent bundle, whose integrand is integrable:

`σ_m(Q)(x, ξ) = ∫ c(g, x) σ_m(P)((ρ g)⁻¹ x, ξ ∘ dρ_g) D(g, x) dν(g)`.

No measure on `M` is needed. `Q` is a classical pseudodifferential operator of order `m` by
`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator`.
-/
theorem integrable_and_classicalPrincipalSymbol_eq_integral_mul_of_forall_apply_eq_integral
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) {c : G → M → ℂ}
    (hc : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ c p.1 p.2)
    {D : G → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦ D p.1 p.2)
    {m : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m)
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : ∀ u x, Q u x = ∫ g, c g x * (ρ g).pushforwardOperator P (D g * u) x ∂ν) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    Integrable (fun g ↦ c g x * classicalPrincipalSymbol m P ((ρ g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g)
        ((ρ g).symm x))) * D g x) ν ∧
      classicalPrincipalSymbol m Q x ξ = ∫ g, c g x * classicalPrincipalSymbol m P ((ρ g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g)
          ((ρ g).symm x))) * D g x ∂ν := by
  have hcx : Continuous fun g ↦ c g x :=
    hc.continuous.comp (continuous_id.prodMk continuous_const)
  have hDx : Continuous fun g ↦ D g x :=
    hD.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨((hcx.mul (continuous_classicalPrincipalSymbol_symm_comp_mfderiv hρ hP x ξ)).mul
    hDx).integrable_of_hasCompactSupport (.of_compactSpace _), ?_⟩
  -- In dimension `0` both sides are `0`.
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [classicalPrincipalSymbol_eq_zero_of_subsingleton]
    exact (integral_eq_zero_of_ae (.of_forall fun g ↦ by
      simp [classicalPrincipalSymbol_eq_zero_of_subsingleton])).symm
  have : NeZero n := ⟨hn.ne'⟩
  -- `Q` is classical, and near `x` it agrees with a classical operator whose principal symbol at
  -- `x` is the weighted average.
  have hQm : Q ∈ classicalPseudodifferentialOperators m := by
    obtain ⟨Q₀, hQ₀, hQ₀eq⟩ :=
      exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator ν hρ
        hc hD hP
    convert hQ₀
    ext u y
    rw [hQ, (hQ₀eq u y).2]
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨Q', hQ', hQ'eq, hQ'σ⟩ := exists_mem_classical_integral_of_isCompact ν hP hρ hc hD hK
  rw [classicalPrincipalSymbol_eq_of_eventually_apply_eq hQm hQ' (Filter.mem_of_superset hKx
    fun y hy u ↦ by rw [hQ, (hQ'eq u y hy).2])]
  exact (hQ'σ x (mem_of_mem_nhds hKx) ξ).2

/-- **The principal symbol of the Haar average.** Let a compact boundaryless manifold `G`, for
instance a compact Lie group, act on a manifold `M` by diffeomorphisms `ρ g`, with smooth
inverse action `(g, x) ↦ (ρ g)⁻¹ x`, let `ν` be a finite measure on `G`, such as its normalized
Haar measure, and let `P` be a classical pseudodifferential operator of order `m`. If `Q` is the
Haar average of `P`, `Q u (x) = ∫ ((ρ g)_* P) u (x) dν(g)` for all `u` and `x`, then the principal
symbol of `Q` is the average of the principal symbol of `P` over the action of `G` on the
cotangent bundle, whose integrand is integrable:

`σ_m(Q)(x, ξ) = ∫ σ_m(P)((ρ g)⁻¹ x, ξ ∘ dρ_g) dν(g)`.

The integrand is even continuous in `g`
(`TauCeti.continuous_classicalPrincipalSymbol_symm_comp_mfderiv`). No measure on `M` is needed.
`Q` is a classical pseudodifferential operator of order `m` by
`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`;
this is the Haar-measure form of `TauCeti.classicalPrincipalSymbol_averageMap` for finite groups,
and the case `c = D = 1` of
`TauCeti.integrable_and_classicalPrincipalSymbol_eq_integral_mul_of_forall_apply_eq_integral`. -/
theorem integrable_and_classicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    {m : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m)
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    Integrable (fun g ↦ classicalPrincipalSymbol m P ((ρ g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g)
        ((ρ g).symm x)))) ν ∧
      classicalPrincipalSymbol m Q x ξ = ∫ g, classicalPrincipalSymbol m P ((ρ g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g)
          ((ρ g).symm x))) ∂ν := by
  simpa using integrable_and_classicalPrincipalSymbol_eq_integral_mul_of_forall_apply_eq_integral ν
    hρ (c := fun _ _ ↦ 1) contMDiff_const (D := fun _ ↦ 1) (by simpa using contMDiff_const) hP
    (by simpa using hQ) x ξ

/-- **Haar averaging fixes invariant principal symbols.** In the setting of
`TauCeti.integrable_and_classicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral`, if the
principal symbol of `P` is invariant under the cotangent action of `G`,
`σ_m(P)(ρ g y, ξ) = σ_m(P)(y, ξ ∘ dρ_g)`, then the principal symbol of the Haar average `Q` of `P`
is `ν(G) σ_m(P)`. For the normalized Haar measure, `Q` has the same principal symbol as `P`. -/
theorem classicalPrincipalSymbol_eq_measureReal_univ_mul_of_forall_eq
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    {m : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m)
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν)
    (hσ : ∀ (g : G) (y : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (ρ g y) →L[ℝ] ℝ),
      classicalPrincipalSymbol m P (ρ g y) ξ =
        classicalPrincipalSymbol m P y
          (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) y)))
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol m Q x ξ = ν.real univ * classicalPrincipalSymbol m P x ξ := by
  have h (g : G) : classicalPrincipalSymbol m P ((ρ g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x))) =
        classicalPrincipalSymbol m P x ξ := by
    have h := hσ g ((ρ g).symm x) ξ
    rw [(ρ g).apply_symm_apply] at h
    exact h.symm
  rw [(integrable_and_classicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral ν hρ hP hQ x
    ξ).2, integral_congr_ae (.of_forall h), integral_const, Complex.real_smul]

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
  rw [(integrable_and_classicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral ν hρ hP hQ x
      ξ).2, ← RCLike.re_to_complex,
    ← integral_re (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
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

/-- **Haar averaging changes an operator with invariant principal symbol only in lower order.** In
the setting of
`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`, if
the principal symbol of `P` is invariant under the action of `G` on the cotangent bundle, then the
Haar average `Q` of `P` differs from `ν(G) P` by an operator of order `m - 1`. For a probability
measure `ν`, such as the normalized Haar measure, averaging thus turns `P` into an operator with
the same principal symbol; when `P` is elliptic so is its average. -/
theorem sub_smul_mem_classicalPseudodifferentialOperators_of_apply_eq_integral_pushforwardOperator
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    {m : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m)
    (hσ : ∀ (g : G) (y : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) (ρ g y) →L[ℝ] ℝ),
      classicalPrincipalSymbol m P (ρ g y) ξ =
        classicalPrincipalSymbol m P y
          (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) y)))
    {Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) :
    Q - (ν.real univ : ℂ) • P ∈ classicalPseudodifferentialOperators (m - 1) := by
  obtain ⟨Q₀, hQ₀, hQ₀eq⟩ :=
    exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator ν hρ hP
  have hQm : Q ∈ classicalPseudodifferentialOperators m := by
    convert hQ₀
    ext u y
    rw [hQ, (hQ₀eq u y).2]
  exact sub_mem_classicalPseudodifferentialOperators_of_classicalPrincipalSymbol_eq hQm
    (Submodule.smul_mem _ _ hP) fun x ξ ↦ by
      rw [classicalPrincipalSymbol_eq_measureReal_univ_mul_of_forall_eq ν hρ hP hQ hσ,
        classicalPrincipalSymbol_smul hP]

end Classical

end TauCeti
