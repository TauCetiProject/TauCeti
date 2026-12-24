/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.MeanValue
public import TauCeti.Geometry.Symplectic.Floer.Compactness.BoundedDensity
import TauCeti.Analysis.Hofer
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Compactness of Floer solutions in a compact set off finitely many points

Let `ω` be a nondegenerate two-form on a boundaryless Hausdorff manifold `M`, let `Q ⊆ M` be
compact, and let `u : ℝ × ℝ → M` be a map with values in `Q` which solves the Floer equation
`(du - X_K)^{0,1} = 0` for a perturbation `K = K_s ds + K_t dt` and domain-dependent almost complex
structures `J(z, x)` tamed by `ω` at the points of `Q`. For a closed manifold `M`, such as a closed
symplectic manifold, take `Q = M`. When `M` is not compact, as for the completion of a Liouville
domain, an a priori bound such as a maximum principle provides `Q`. The compactness theorems of
`TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold` and the mean-value inequality of
`TauCeti.Geometry.Symplectic.Floer.Compactness.MeanValue` hold for solutions whose images stay in
one chart. This file removes that condition: a sequence of solutions of bounded energy, with
arbitrary images in `Q`, converges off finitely many bubbling points.

Sizes in `M` are measured through a map `e : M → F` into a normed space which is differentiable at
the points of `Q` and injective on `Q`, such as the Whitney embedding of a closed manifold
(`TauCeti.SmoothEmbedding.exists_nonempty_euclidean_of_compact`), as in
`TauCeti.Geometry.Symplectic.Floer.Compactness.BoundedDensity`. The data are read in the charts
of `M`, where they are assumed `C²`; for the Hamiltonian vector fields this holds as soon as the
Hamiltonians are `C³` (`IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt`), and then
the energy density of a `C¹` map for one member of the family is continuous
(`continuousOn_floerEnergyDensity_of_parametric`). The results are in the namespace
`TauCeti.SmoothTwoForm`.

* **The mean-value inequality on a compact set.** Since `e` embeds the compact set `Q`, a Lebesgue
  number `l` of a finite cover of `e(Q)` by images of chart pieces places every set of points of `Q`
  whose image under `e` has radius less than `l` in one chart piece. So a closed disc
  `closedBall z₀ r` whose image under `e ∘ u` lies within `l` of `e(u(z₀))` satisfies the mean-value
  inequality in a chart, with constants uniform over the finite cover:
  `r² ρ(z₀) ≤ C (r² + ∫_{B_r(z₀)} ρ)` once `r² + ∫_{B_r(z₀)} ρ` is small, for the Floer energy
  density `ρ = ω(∂ₛu - X_{K_s}, ∂ₜu - X_{K_t})`
  (`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_dist_lt`).
* **Energy concentration at blow-up points.** If the densities `ρᵢ` of solutions `uᵢ` blow up at
  points `zᵢ → z₀`, every disc about `z₀` eventually carries energy at least a fixed `δ > 0`
  (`IsNondegenerate.exists_pos_forall_eventually_le_setIntegral_floerEnergyDensity_ball`).
  Hofer's lemma (`TauCeti.exists_tendsto_hofer`) applied to `√ρᵢ` gives centres `cᵢ → z₀` with
  `ρᵢ ≤ 4 Nᵢ²` on discs of radii `sᵢ`, where `Nᵢ² = ρᵢ(cᵢ) → ∞` and `sᵢ Nᵢ → ∞`. On the disc of
  radius `rᵢ = σ / Nᵢ` about `cᵢ` the derivative of `e ∘ uᵢ` is then of order `Nᵢ`
  (`IsNondegenerate.norm_fderiv_comp_le`), so for a small fixed `σ` its image under `e ∘ uᵢ` has
  radius less than `l`. The mean-value inequality on that disc reads
  `σ² = rᵢ² ρᵢ(cᵢ) ≤ C (rᵢ² + ∫_{B_{rᵢ}(cᵢ)} ρᵢ)`. Since `rᵢ → 0`, the energy of the disc, and
  hence of every disc about `z₀`, is eventually at least a threshold `δ` small compared with
  `σ² / C`.
* **Small energy on a small disc, small scaled energy density.** For every `η > 0` there is
  `δ > 0` such that a solution on a closed disc `closedBall z₀ s` with `s² + ∫_{B_s(z₀)} ρ < δ` has
  `s² ρ(z₀) < η`, whatever the image of the disc
  (`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_of_sq_add_setIntegral_lt`).
  Hofer's lemma (`TauCeti.hofer_of_continuousOn_closedBall`) and the disc estimate above first give
  `s √ρ < 8 σ` on `closedBall z₀ (s / 2)` for a fixed `σ`. Then `e ∘ u` is Lipschitz with constant
  of order `1 / s` there, so a disc of radius proportional to `s` about `z₀` has image of radius
  less than `l`, and the mean-value inequality on it gives the bound. This is the form in which
  small energy enters the analysis of the necks between a bubble and its attachment point.
* **Compactness off finitely many points.** A sequence of solutions on an open set `Ω` with Floer
  energy at most `E₀` has a subsequence converging off a finite set `Z ⊆ Ω` of bubbling points with
  `#Z * δ ≤ E₀`: energy at least `δ` concentrates at every point of `Z`, the energy densities are
  bounded on compact subsets of `Ω \ Z`, and the solutions converge there to a continuous map,
  locally uniformly after applying `e` and pointwise in `M`
  (`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_of_mapsTo`,
  and, for a closed manifold,
  `IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset`).
  The counting argument is `TauCeti.exists_strictMono_finset_forall_le_of_concentration`, and the
  convergence where the densities are bounded is
  `IsNondegenerate.exists_strictMono_tendstoLocallyUniformlyOn_comp`.

**Compact parameter windows.** All of this holds uniformly over a compact window `C` of
parameters `p` in a finite-dimensional normed space `P`, for data `J_p`, `K_{s,p}`, `K_{t,p}` that
are jointly `C²` in the parameter, the domain point and the chart coordinate: one threshold `δ`
serves every parameter of `C`, and the subsequence can be chosen so that its parameters converge
in `C`
(`IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_of_mapsTo`,
and, for a closed manifold,
`IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset`).
The constants of the mean-value inequality in each chart are uniform over the window
(`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_small_energy_parametric`), and
the convergence where the densities are bounded already allows the data to vary along the sequence.
This is the compactness off finitely many points, over a compact domain window, that families of
Floer data over a finite-dimensional parameter space, such as continuation homotopies, need; the
breaking and the bubbles at `Z` that their boundary counts also require are not treated. A single
datum is the constant family over a one-point window.

The bubbles at the points of `Z`, the regularity of the limit and breaking along cylindrical ends
are not treated.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.3
  (the mean-value inequality), Section 4.6 (bubbling off finitely many points) and Section 8.1
  (inhomogeneous equations).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

section ParametricEnergy

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [TopologicalSpace P] {ω : SmoothTwoForm I M}
  {Ks Kt : P → ℝ × ℝ → M → ℝ}

/-- The Floer energy density of a `C¹` map for one member `K_p` of a family is continuous on an
open set `Ω` with `{p} × Ω ⊆ W`, where the Hamiltonian vector fields of the family, read in every
chart, are jointly continuous in the parameter and chart coordinate. -/
theorem continuousOn_floerEnergyDensity_of_parametric {W : Set (P × (ℝ × ℝ))}
    {Ω : Set (ℝ × ℝ)} {p : P} {u : ℝ × ℝ → M}
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hΩ : IsOpen Ω) (hpΩ : ∀ y ∈ Ω, (p, y) ∈ W) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u Ω) :
    ContinuousOn (ω.floerEnergyDensity (Ks p) (Kt p) u) Ω :=
  ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ hu
    (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXs α)
      fun y hy ↦ ⟨hpΩ y.1 hy.1, hy.2⟩)
    (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXt α)
      fun y hy ↦ ⟨hpΩ y.1 hy.1, hy.2⟩)

/-- The energy density `ε² ρ(z + ε v)` of the rescaling `v ↦ u(z + ε v)` of a `C¹` map `u` on an
open set `Ω`, for one member `K_p` of a family as in
`continuousOn_floerEnergyDensity_of_parametric`, is continuous on every set `s` whose rescaled
image `z + ε • s` lies in `Ω` and in the open slice `{y | (p, y) ∈ W}`. -/
theorem continuousOn_floerEnergyDensity_rescale_of_parametric {W : Set (P × (ℝ × ℝ))}
    {Ω s : Set (ℝ × ℝ)} {p : P} {u : ℝ × ℝ → M} {z : ℝ × ℝ} {ε : ℝ}
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hW : IsOpen ((fun y ↦ (p, y)) ⁻¹' W)) (hΩ : IsOpen Ω)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u Ω)
    (hs : ∀ v ∈ s, z + ε • v ∈ Ω ∧ (p, z + ε • v) ∈ W) :
    ContinuousOn (fun v ↦ ε ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u (z + ε • v)) s :=
  continuousOn_const.mul ((continuousOn_floerEnergyDensity_of_parametric hXs hXt
    (hΩ.inter hW) (fun _ hy ↦ hy.2) (hu.mono inter_subset_left)).comp
      (by fun_prop) hs)

end ParametricEnergy

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [IsManifold I (⊤ : ℕ∞) M] [T2Space M] in
/-- About the chart point of `α`, a closed ball of chart coordinates in the chart target, whose
points that are coordinates of points of a closed set `Q` form a compact set. -/
private theorem exists_pos_closedBall_subset_target_and_isCompact_inter {Q : Set M}
    (hQ : IsClosed Q) (α : M) :
    ∃ ρ > 0, closedBall (extChartAt I α α) ρ ⊆ (extChartAt I α).target ∧
      IsCompact (closedBall (extChartAt I α α) ρ ∩ (extChartAt I α).symm ⁻¹' Q) := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := I) α) _
    (mem_extChartAt_target (I := I) α)
  have hρt := (closedBall_subset_ball (half_lt_self hρ)).trans hsub
  exact ⟨ρ / 2, half_pos hρ, hρt, (isCompact_closedBall _ _).of_isClosed_subset
    (((continuousOn_extChartAt_symm α).mono hρt).preimage_isClosed_of_isClosed
      isClosed_closedBall hQ) inter_subset_left⟩

/-- A finite atlas adapted to the mean-value inequality over a compact parameter window: there are
`l > 0` and constants `δ`, `C` such that for every `x ∈ Q` the points of `Q` whose images under `e`
are within `l` of `e x` lie in the source of one chart, with coordinates in a compact set `K` on
which the mean-value inequality in the chart
(`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_small_energy_parametric`) holds
with these constants for every parameter of the window. -/
private theorem IsNondegenerate.exists_pos_forall_exists_chart_mean_value
    (hω : ω.IsNondegenerate) {Q : Set M} (hQ : IsCompact Q) {X : Type*} [MetricSpace X]
    {e : M → X} (he : ContinuousOn e Q) (he_inj : InjOn e Q)
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J p z x)) :
    ∃ l > 0, ∃ δ > 0, ∃ C' ≥ 0, ∀ x ∈ Q, ∃ α : M, ∃ K : Set E,
      (∀ y ∈ Q, dist (e y) (e x) < l → y ∈ (extChartAt I α).source ∩ extChartAt I α ⁻¹' K) ∧
      ∀ ⦃p : P⦄ ⦃u : ℝ × ℝ → M⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃r : ℝ⦄, p ∈ C → 0 ≤ r → ball z₀ r ⊆ D →
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ r) →
        ContinuousOn (fun y ↦ fderiv ℝ (extChartAt I α ∘ u) y stdComplexLineReal)
          (closedBall z₀ r) →
        (∀ y ∈ ball z₀ r, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
          (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
        MapsTo u (ball z₀ r) ((extChartAt I α).source ∩ extChartAt I α ⁻¹' K) →
        IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ r) →
        r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y < δ →
        r ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u z₀ ≤
          C' * (r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y) := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · exact ⟨1, one_pos, 1, one_pos, 0, le_rfl, fun x hx ↦ hx.elim⟩
  -- About the chart point of every `α`, a closed ball of chart coordinates in the chart target. On
  -- the compact set `S α` of its points which are coordinates of points of `Q`, the mean-value
  -- inequality in the chart at `α` holds.
  choose ρ hρ hρt hS using
    exists_pos_closedBall_subset_target_and_isCompact_inter (I := I) hQ.isClosed
  set S : M → Set E := fun α ↦
    closedBall (extChartAt I α α) (ρ α) ∩ (extChartAt I α).symm ⁻¹' Q
  have hSt (α : M) : S α ⊆ (extChartAt I α).target := inter_subset_left.trans (hρt α)
  have hmv (α : M) := hω.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_small_energy_parametric
    α (hW.prod (isOpen_extChartAt_target (I := I) α)) (hJ α) (hXs α) (hXt α) hC hD
    (hS α) (hSt α) (prod_mono hCDW (hSt α)) fun p hp z hz _ hy ↦ hJt p hp z hz _ hy.2
  choose δ' hδ' C' hC' hmv using hmv
  -- Finitely many of the open pieces `O α` of the charts cover `Q`, and a Lebesgue number for
  -- them through the restriction of `e` to `Q` localizes small images.
  set O : M → Set M := fun α ↦
    (extChartAt I α).source ∩ extChartAt I α ⁻¹' ball (extChartAt I α α) (ρ α)
  have hO (α : M) : IsOpen (O α) := (continuousOn_extChartAt (I := I) α).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := I) α) isOpen_ball
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover O hO fun x _ ↦
    mem_iUnion.2 ⟨x, mem_extChartAt_source (I := I) x, mem_ball_self (hρ x)⟩
  have htne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hQne
    obtain ⟨α, hα, -⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨α, hα⟩
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  obtain ⟨l, hl, hleb⟩ := exists_pos_forall_exists_forall_dist_lt_mem he.domRestrict
    he_inj.injective (W := fun α : t ↦ ((↑) : Q → M) ⁻¹' O α)
    (fun α ↦ (hO α).preimage continuous_subtypeVal) fun x _ ↦ by
      obtain ⟨α, hαt, hx⟩ := mem_iUnion₂.1 (ht x.property)
      exact mem_iUnion.2 ⟨⟨α, hαt⟩, hx⟩
  refine ⟨l, hl, t.inf' htne δ', (Finset.lt_inf'_iff htne).2 fun α _ ↦ hδ' α,
    ∑ α ∈ t, C' α, Finset.sum_nonneg fun α _ ↦ hC' α, fun x hx ↦ ?_⟩
  obtain ⟨⟨α, hαt⟩, hα⟩ := hleb ⟨x, hx⟩
  refine ⟨α, S α, fun y hyQ hy ↦ ?_, fun p u z₀ r hp hr hrD hu hcont hfl hmaps hint hE ↦ ?_⟩
  · obtain ⟨hys, hyb⟩ := hα ⟨y, hyQ⟩ hy
    exact ⟨hys, ball_subset_closedBall hyb, by
      rwa [mem_preimage, (extChartAt I α).left_inv hys]⟩
  have hmem {y : ℝ × ℝ} (hy : y ∈ ball z₀ r) : u y ∈ Q :=
    (extChartAt I α).left_inv (hmaps hy).1 ▸ (hmaps hy).2.2
  have hI0 : 0 ≤ r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y :=
    add_nonneg (sq_nonneg r) (setIntegral_nonneg measurableSet_ball fun y hy ↦
      floerEnergyDensity_nonneg hω (hJt p hp y (hrD hy) _ (hmem hy)) (hfl y hy))
  calc r ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u z₀
      ≤ C' α * (r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y) :=
        hmv α hp hr hrD hu hcont hfl hmaps hint (hE.trans_le (Finset.inf'_le _ hαt))
    _ ≤ (∑ α ∈ t, C' α) * (r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y) :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun α _ ↦ hC' α) hαt) hI0

/-- **The mean-value inequality for Floer solutions in a compact set, over a compact parameter
window.** Let `ω` be a nondegenerate two-form on a boundaryless Hausdorff manifold `M`, and let
`Q ⊆ M` be compact, such as `M` itself for a closed manifold. Let the structures `J_p(z, x)` and the
Hamiltonian vector fields of `K_{s,p}` and `K_{t,p}` depend on a parameter `p` of a
finite-dimensional normed space `P`, and, read in the chart at every point `α`, be jointly `C²` on
`W × (extChartAt I α).target` for an open set `W ⊆ P × (ℝ × ℝ)` containing `C × D`, for a compact
window `C` of parameters and a compact window `D` of the domain, with `J_p(z, x)` tamed by `ω` for
`p ∈ C`, `z ∈ D` and `x ∈ Q`. Let `e : M → X` be a map into a metric space, continuous and injective
on `Q`, such as an embedding into a Euclidean space. There are `l > 0`, a threshold `δ > 0` and a
constant `C'`, the same for every parameter `p ∈ C`, with the following property. Let `u` be `C³` on
an open set `Ω` containing the closed ball `closedBall z₀ r ⊆ D` of `ℝ × ℝ`, map this ball into `Q`
and solve the Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p(z, u)` on the open ball, and let
`e(u(y))` lie within `l` of `e(u(z₀))` for `y ∈ closedBall z₀ r`. If the Floer energy density
`ρ = ω(∂ₛu - X_{K_{s,p}}, ∂ₜu - X_{K_{t,p}})` of `u` is integrable on the open ball `B_r(z₀)` and
`r² + ∫_{B_r(z₀)} ρ < δ`, then

`r² ρ(z₀) ≤ C' (r² + ∫_{B_r(z₀)} ρ)`.

Balls of `ℝ × ℝ` are squares for its sup norm. For a single datum, take a one-point parameter
space. -/
theorem IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_dist_lt
    (hω : ω.IsNondegenerate) {Q : Set M} (hQ : IsCompact Q) {X : Type*} [MetricSpace X]
    {e : M → X} (he : ContinuousOn e Q) (he_inj : InjOn e Q)
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J p z x)) :
    ∃ l > 0, ∃ δ > 0, ∃ C' ≥ 0, ∀ ⦃p : P⦄ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃z₀ : ℝ × ℝ⦄
      ⦃r : ℝ⦄, p ∈ C → IsOpen Ω → 0 ≤ r → closedBall z₀ r ⊆ Ω → closedBall z₀ r ⊆ D →
      MapsTo u (closedBall z₀ r) Q → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ ball z₀ r, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      (∀ y ∈ closedBall z₀ r, dist (e (u y)) (e (u z₀)) < l) →
      IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ r) →
      r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y < δ →
      r ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u z₀ ≤
        C' * (r ^ 2 + ∫ y in ball z₀ r, ω.floerEnergyDensity (Ks p) (Kt p) u y) := by
  obtain ⟨l, hl, δ, hδ, C', hC', hchart⟩ :=
    hω.exists_pos_forall_exists_chart_mean_value hQ he he_inj hW hC hD hCDW hJ hXs hXt hJt
  refine ⟨l, hl, δ, hδ, C', hC', fun p u Ω z₀ r hp hΩ hr hrΩ hrD huQ hu hfl hdist hint hE ↦ ?_⟩
  obtain ⟨α, K, hK, hmv⟩ := hchart (u z₀) (huQ (mem_closedBall_self hr))
  have huK {y : ℝ × ℝ} (hy : y ∈ closedBall z₀ r) := hK _ (huQ hy) (hdist y hy)
  -- The derivative of the coordinate expression is continuous on the open set of points of `Ω`
  -- mapped into the chart source, which contains the closed ball.
  set V := Ω ∩ u ⁻¹' (extChartAt I α).source
  have hV : IsOpen V :=
    hu.continuousOn.isOpen_inter_preimage hΩ (isOpen_extChartAt_source (I := I) α)
  have hcd : ContDiffOn ℝ 3 (extChartAt I α ∘ u) V :=
    contMDiffOn_iff_contDiffOn.1 <| (contMDiffOn_extChartAt (n := 3)).comp
      (hu.mono inter_subset_left) fun y hy ↦ by
        rw [mem_preimage, ← extChartAt_source I]
        exact hy.2
  have hcont : ContinuousOn (fun y ↦ fderiv ℝ (extChartAt I α ∘ u) y stdComplexLineReal)
      (closedBall z₀ r) :=
    ((hcd.continuousOn_fderiv_of_isOpen hV (by norm_num)).clm_apply continuousOn_const).mono
      fun y hy ↦ ⟨hrΩ hy, (huK hy).1⟩
  exact hmv hp hr (ball_subset_closedBall.trans hrD)
    (hu.mono (ball_subset_closedBall.trans hrΩ)) hcont hfl
    (fun y hy ↦ huK (ball_subset_closedBall hy)) hint hE

/-- The arithmetic of the radius `σ / N`, for `σ = l / (2 (2 √(4 / c) + 1))`: the Lipschitz
constant `2 (√(4 N² / c) + B)` of `e ∘ u` on a disc where the density is at most `4 N²`, times the
radius, is less than `l` once `2 B ≤ N`. -/
private theorem two_mul_sqrt_add_mul_div_lt {c N B l : ℝ} (hc : 0 < c) (hN : 0 < N)
    (hBN : 2 * B ≤ N) (hl : 0 < l) :
    2 * (√(4 * N ^ 2 / c) + B) * (l / (2 * (2 * √(4 / c) + 1)) / N) < l := by
  set σ := l / (2 * (2 * √(4 / c) + 1)) with hσ
  have hσ0 : 0 < σ := by positivity
  have hsq : √(4 * N ^ 2 / c) = √(4 / c) * N := by
    rw [show 4 * N ^ 2 / c = 4 / c * N ^ 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hN.le]
  have hBr : 2 * B * (σ / N) ≤ σ := by
    rw [← mul_div_assoc, div_le_iff₀ hN]
    nlinarith
  have hNr : √(4 / c) * N * (σ / N) = √(4 / c) * σ := by field_simp
  have hσK : (2 * √(4 / c) + 1) * σ = l / 2 := by
    rw [hσ]
    field_simp
  rw [hsq]
  nlinarith

/-- **The mean-value inequality at the scale of Hofer's lemma.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_le_setIntegral_floerEnergyDensity_of_sqrt_le`, there are `σ > 0`,
`δ > 0` and `C' ≥ 0` with the following property, for every parameter `p ∈ C`. Let `u` be a solution
with values in `Q` on an open set `Ω ⊆ D` containing the closed disc of radius `σ / N` about `z₀`,
with `N > 0` and `2 B ≤ N`, on which `√ρ ≤ 2 N`. If `(σ / N)² + ∫_{B_{σ/N}(z₀)} ρ < δ`, then
`(σ / N)² ρ(z₀) ≤ C' ((σ / N)² + ∫_{B_{σ/N}(z₀)} ρ)`. On such a disc `e ∘ u` is Lipschitz with
constant of order `N`, so the image of the disc lies within the Lebesgue number of the mean-value
inequality `IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_dist_lt`. -/
private theorem IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_sqrt_le
    (hω : ω.IsNondegenerate) {Q : Set M} (hQ : IsCompact Q) {e : M → F}
    (he : ∀ x ∈ Q, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e Q)
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ σ > 0, ∃ δ > 0, ∃ C' ≥ 0, ∀ ⦃p : P⦄ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃N : ℝ⦄,
      p ∈ C → IsOpen Ω → Ω ⊆ D → MapsTo u Ω Q → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      0 < N → 2 * B ≤ N → closedBall z₀ (σ / N) ⊆ Ω →
      (∀ y ∈ closedBall z₀ (σ / N), √(ω.floerEnergyDensity (Ks p) (Kt p) u y) ≤ 2 * N) →
      IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ (σ / N)) →
      (σ / N) ^ 2 + ∫ y in ball z₀ (σ / N), ω.floerEnergyDensity (Ks p) (Kt p) u y < δ →
      (σ / N) ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u z₀ ≤
        C' * ((σ / N) ^ 2 + ∫ y in ball z₀ (σ / N), ω.floerEnergyDensity (Ks p) (Kt p) u y) := by
  obtain ⟨l, hl, δ, hδ, C', hC', hmv⟩ :=
    hω.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_dist_lt
      hQ (fun x hx ↦ (he x hx).continuousAt.continuousWithinAt) he_inj hW hC hD hCDW hJ hXs hXt
      hJt
  refine ⟨l / (2 * (2 * √(4 / c) + 1)), by positivity, δ, hδ, C', hC',
    fun p u Ω z₀ N hp hΩ hΩD huQ hu hfl hN0 hBN hrΩ hρ hint hE ↦ ?_⟩
  set σ := l / (2 * (2 * √(4 / c) + 1))
  have hr0 : 0 < σ / N := div_pos (by positivity) hN0
  have hρ0 {y : ℝ × ℝ} (hy : y ∈ Ω) : 0 ≤ ω.floerEnergyDensity (Ks p) (Kt p) u y :=
    floerEnergyDensity_nonneg hω (hJt p hp y (hΩD hy) _ (huQ hy)) (hfl y hy)
  -- Since `ρ ≤ 4 N²` on the disc, `e ∘ u` is Lipschitz there with constant `L` of order `N`, and
  -- `L σ / N < l`.
  have hLip := hω.lipschitzOnWith_comp_of_floerEnergyDensity_le (A := 4 * N ^ 2)
    (convex_closedBall z₀ (σ / N)) (fun y ↦ J p y (u y)) hc (fun y hy ↦ he _ (huQ (hrΩ hy)))
    (fun y hy ↦ ((hu.mdifferentiableOn (by norm_num)).mdifferentiableAt (hΩ.mem_nhds (hrΩ hy))))
    (fun y hy ↦ hJc p hp y (hΩD (hrΩ hy)) _ (huQ (hrΩ hy)))
    (fun y hy ↦ hBs p hp y (hΩD (hrΩ hy)) _ (huQ (hrΩ hy)))
    (fun y hy ↦ hBt p hp y (hΩD (hrΩ hy)) _ (huQ (hrΩ hy)))
    (fun y hy ↦ hfl y (hrΩ hy)) fun y hy ↦ by
      rw [← Real.sq_sqrt (hρ0 (hrΩ hy))]
      nlinarith [hρ y hy, Real.sqrt_nonneg (ω.floerEnergyDensity (Ks p) (Kt p) u y)]
  have hB0 : 0 ≤ B :=
    (norm_nonneg _).trans (hBs p hp z₀ (hΩD (hrΩ (mem_closedBall_self hr0.le))) (u z₀)
      (huQ (hrΩ (mem_closedBall_self hr0.le))))
  have hdist (y : ℝ × ℝ) (hy : y ∈ closedBall z₀ (σ / N)) : dist (e (u y)) (e (u z₀)) < l := by
    refine (hLip.dist_le_mul y hy z₀ (mem_closedBall_self hr0.le)).trans_lt ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall.1 hy) (by positivity)).trans_lt
      (two_mul_sqrt_add_mul_div_lt hc hN0 hBN hl)
  exact hmv hp hΩ hr0.le hrΩ (hrΩ.trans hΩD) (huQ.mono_left hrΩ) hu
    (fun y hy ↦ hfl y (hrΩ (ball_subset_closedBall hy))) hdist hint hE

/-- **Energy on the discs of Hofer's lemma, over a compact parameter window.** Under the hypotheses
of the mean-value inequality on a compact set `Q ⊆ M`
(`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_dist_lt`), with the structures
uniformly tame at the points of `Q` with respect to a map `e : M → F`, differentiable at the points
of `Q` and injective on `Q`, `c ‖d e v‖² ≤ ω(v, J_p v)`, and the pushforwards of the Hamiltonian
vector fields at most `B` there, there are `σ > 0`, `δ > 0` and `κ > 0` with the following property,
for every parameter `p ∈ C`. Let `N = √ρ(z₀)` for the Floer energy density `ρ` of a solution `u` for
`K_p` and `J_p` with values in `Q`, with `N > 0` and `2 B ≤ N`, and let `√ρ ≤ 2 N` on the closed
disc of radius `σ / N` about `z₀`. If the radius is small, `(σ / N)² < κ`, then every measurable set
`T ⊆ Ω` containing the disc carries energy `∫_T ρ ≥ δ`. The discs are those produced by Hofer's
lemma (`TauCeti.hofer_of_continuousOn_closedBall`) applied to `√ρ`. -/
theorem IsNondegenerate.exists_pos_forall_le_setIntegral_floerEnergyDensity_of_sqrt_le
    (hω : ω.IsNondegenerate) {Q : Set M} (hQ : IsCompact Q) {e : M → F}
    (he : ∀ x ∈ Q, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e Q)
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ σ > 0, ∃ δ > 0, ∃ κ > 0, ∀ ⦃p : P⦄ ⦃u : ℝ × ℝ → M⦄ ⦃Ω T : Set (ℝ × ℝ)⦄ ⦃z₀ : ℝ × ℝ⦄
      ⦃N : ℝ⦄, p ∈ C → IsOpen Ω → Ω ⊆ D → MapsTo u Ω Q → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      MeasurableSet T → T ⊆ Ω → IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) T →
      √(ω.floerEnergyDensity (Ks p) (Kt p) u z₀) = N → 0 < N → 2 * B ≤ N →
      closedBall z₀ (σ / N) ⊆ T →
      (∀ y ∈ closedBall z₀ (σ / N), √(ω.floerEnergyDensity (Ks p) (Kt p) u y) ≤ 2 * N) →
      (σ / N) ^ 2 < κ → δ ≤ ∫ y in T, ω.floerEnergyDensity (Ks p) (Kt p) u y := by
  obtain ⟨σ, hσ, δ, hδ, C', hC', hmv⟩ :=
    hω.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_sqrt_le hQ he he_inj hW hC hD hCDW hJ hXs
      hXt hJt hc hJc hBs hBt
  refine ⟨σ, hσ, min (δ / 2) (σ ^ 2 / (4 * (C' + 1))), by positivity,
    min (δ / 2) (σ ^ 2 / (2 * (C' + 1))), by positivity,
    fun p u Ω T z₀ N hp hΩ hΩD huQ hu hfl hT hTΩ hint hN hN0 hBN hrT hρ hκ ↦ ?_⟩
  by_contra! hE
  have hr0 : 0 < σ / N := div_pos hσ hN0
  have hrΩ : closedBall z₀ (σ / N) ⊆ Ω := hrT.trans hTΩ
  have hρ0 {y : ℝ × ℝ} (hy : y ∈ Ω) : 0 ≤ ω.floerEnergyDensity (Ks p) (Kt p) u y :=
    floerEnergyDensity_nonneg hω (hJt p hp y (hΩD hy) _ (huQ hy)) (hfl y hy)
  -- The energy of the open disc is at most that of `T`, which is small.
  have hI : ∫ y in ball z₀ (σ / N), ω.floerEnergyDensity (Ks p) (Kt p) u y ≤
      ∫ y in T, ω.floerEnergyDensity (Ks p) (Kt p) u y :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem hT fun y hy ↦ hρ0 (hTΩ hy))
      (Eventually.of_forall fun y hy ↦ hrT (ball_subset_closedBall hy))
  have hδE := hE.trans_le (min_le_left _ _)
  have hκδ := hκ.trans_le (min_le_left _ _)
  have h := hmv hp hΩ hΩD huQ hu hfl hN0 hBN hrΩ hρ
    (hint.mono_set (ball_subset_closedBall.trans hrT)) (by linarith)
  -- So `σ² = (σ / N)² ρ(z₀) ≤ C' ((σ / N)² + ∫_T ρ) ≤ σ² / 2 + σ² / 4`.
  have hcentre : (σ / N) ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u z₀ = σ ^ 2 := by
    rw [← Real.sq_sqrt (hρ0 (hrΩ (mem_closedBall_self hr0.le))), hN]
    field_simp
  have h₁ := (le_div_iff₀ (by positivity)).1 (hκ.le.trans (min_le_right _ _))
  have h₂ := (le_div_iff₀ (by positivity)).1 (hE.le.trans (min_le_right _ _))
  nlinarith [mul_le_mul_of_nonneg_left hI hC', sq_nonneg (σ / N), pow_pos hσ 2,
    setIntegral_nonneg (μ := volume) hT fun y hy ↦ hρ0 (hTΩ hy)]

/-- **Energy concentrates where Floer solutions in a compact set blow up, uniformly over a compact
parameter window.** Let `ω` be a nondegenerate two-form on a boundaryless Hausdorff manifold `M`,
and let `Q ⊆ M` be compact, such as `M` itself for a closed manifold. Let the structures `J_p(z, x)`
and the Hamiltonian vector fields of `K_{s,p}` and `K_{t,p}` depend on a parameter `p` of a
finite-dimensional normed space `P`, and, read in the chart at every point `α`, be jointly `C²` on
`W × (extChartAt I α).target` for an open set `W ⊆ P × (ℝ × ℝ)` containing `C × D`, for a compact
window `C` of parameters and a compact window `D` of the domain, with `J_p(z, x)` tamed by `ω` for
`p ∈ C`, `z ∈ D` and `x ∈ Q`. Let `e : M → F` be a map into a normed space, differentiable at the
points of `Q` and injective on `Q`, such as the Whitney embedding of a closed manifold, with the
structures uniformly tame with respect to `e` at the points of `Q`, `c ‖d e v‖² ≤ ω(v, J_p v)` with
`c > 0`, and the pushforwards `d e (X_{K_{s,p}})`, `d e (X_{K_{t,p}})` at most `B` there. There is a
threshold `δ > 0` with the following property. Let `uᵢ` be `C³` solutions of the Floer equation
`(du - X_{K_{pᵢ}})^{0,1} = 0` for `J_{pᵢ}(z, u)` on an open set `Ω ⊆ D`, with values in `Q`, for
parameters `pᵢ ∈ C`, with integrable Floer energy densities `ρᵢ`, and let `ρᵢ(zᵢ) → ∞` along points
`zᵢ → z₀ ∈ Ω`. Then for every `ε > 0`, eventually `∫_{B_ε(z₀) ∩ Ω} ρᵢ ≥ δ`. For a single datum, take
a one-point parameter space.

This is the energy concentration hypothesis of the counting lemma
`TauCeti.exists_strictMono_finset_forall_le_of_concentration`. -/
theorem IsNondegenerate.exists_pos_forall_eventually_le_setIntegral_floerEnergyDensity_ball
    (hω : ω.IsNondegenerate) {Q : Set M} (hQ : IsCompact Q) {e : M → F}
    (he : ∀ x ∈ Q, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e Q)
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ι → P⦄ ⦃u : ι → ℝ × ℝ → M⦄
      ⦃z : ι → ℝ × ℝ⦄ ⦃z₀ : ℝ × ℝ⦄, IsOpen Ω → Ω ⊆ D → (∀ i, p i ∈ C) →
      (∀ i, MapsTo (u i) Ω Q) → (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) Ω) →
      (∀ i, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p i) y (u i y))
        (ω.perturbedMFDeriv (Ks (p i)) (Kt (p i)) (u i) y).toLinearMap) →
      (∀ i, IntegrableOn (ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i)) Ω) → z₀ ∈ Ω →
      Tendsto z l (𝓝 z₀) →
      Tendsto (fun i ↦ ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i) (z i)) l atTop →
      ∀ ε > 0, ∀ᶠ i in l,
        δ ≤ ∫ y in ball z₀ ε ∩ Ω, ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i) y := by
  obtain ⟨σ, -, δ, hδ, κ, hκ, hdisc⟩ :=
    hω.exists_pos_forall_le_setIntegral_floerEnergyDensity_of_sqrt_le hQ he he_inj hW hC hD hCDW hJ
      hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun ι l Ω p u z z₀ hΩ hΩD hpC huQ hu hfl hint hz₀ hz hblow ε hε ↦ ?_⟩
  set ρ : ι → ℝ × ℝ → ℝ := fun i ↦ ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i)
  -- Suppose that frequently `B_ε(z₀) ∩ Ω` carries energy less than `δ`, and restrict the filter
  -- to these indices.
  by_contra! hcon
  set S := {i | ∫ y in ball z₀ ε ∩ Ω, ρ i y < δ}
  have : (l ⊓ 𝓟 S).NeBot := frequently_iff_neBot.1 hcon
  -- The energy densities are continuous on `Ω`.
  have hρc (i : ι) : ContinuousOn (ρ i) Ω :=
    continuousOn_floerEnergyDensity_of_parametric
      (fun α ↦ (hXs α).continuousOn) (fun α ↦ (hXt α).continuousOn) hΩ
      (fun y hy ↦ hCDW ⟨hpC i, hΩD hy⟩) ((hu i).of_le (by norm_num))
  -- Hofer's lemma for `√ρᵢ` gives centres `cᵢ → z₀` and radii `sᵢ` on whose discs
  -- `√ρᵢ ≤ 2 Nᵢ`, where `Nᵢ = √(ρᵢ(cᵢ)) → ∞` and `sᵢ Nᵢ → ∞`.
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hz₀)
  obtain ⟨cen, s, -, hcen, -, hsN, hev⟩ := exists_tendsto_hofer (l := l ⊓ 𝓟 S) hr₀
    (ϕ := fun i y ↦ √(ρ i y)) (fun i ↦ Real.continuous_sqrt.comp_continuousOn ((hρc i).mono hr₀Ω))
    (fun _ _ _ ↦ Real.sqrt_nonneg _) (hz.mono_left inf_le_left)
    (Real.tendsto_sqrt_atTop.comp (hblow.mono_left inf_le_left))
  set N : ι → ℝ := fun i ↦ √(ρ i (cen i))
  have hN : Tendsto N (l ⊓ 𝓟 S) atTop := tendsto_atTop_mono' _ (hev.mono fun i h ↦ h.1)
    (Real.tendsto_sqrt_atTop.comp (hblow.mono_left inf_le_left))
  have hr : Tendsto (fun i ↦ σ / N i) (l ⊓ 𝓟 S) (𝓝 0) := tendsto_const_nhds.div_atTop hN
  -- Eventually the disc `closedBall cᵢ (σ / Nᵢ)` is small and lies in `B_ε(z₀) ∩ Ω`, which then
  -- carries energy at least `δ`.
  have hfalse : ∀ᶠ _ in l ⊓ 𝓟 S, False := by
    filter_upwards [hev, hN.eventually_ge_atTop (max 1 (2 * B)), hsN.eventually_ge_atTop σ,
      (by simpa using (tendsto_iff_dist_tendsto_zero.1 hcen).add hr :
        Tendsto (fun i ↦ dist (cen i) z₀ + σ / N i) _ (𝓝 0)).eventually
          (gt_mem_nhds (lt_min hr₀ hε)),
      (by simpa using hr.pow 2 : Tendsto (fun i ↦ (σ / N i) ^ 2) _ (𝓝 0)).eventually
        (gt_mem_nhds hκ), mem_inf_of_right (mem_principal_self S)]
      with i hevi hNi hsi hnear hr2 hSi
    have hN0 : 0 < N i := one_pos.trans_le ((le_max_left _ _).trans hNi)
    have hsub : closedBall (cen i) (σ / N i) ⊆ ball z₀ ε ∩ Ω := fun y hy ↦ by
      have hd : dist y z₀ < min r₀ ε := (dist_triangle y (cen i) z₀).trans_lt
        (by linarith [mem_closedBall.1 hy])
      exact ⟨mem_ball.2 (hd.trans_le (min_le_right _ _)),
        hr₀Ω (mem_closedBall.2 (hd.trans_le (min_le_left _ _)).le)⟩
    refine (hdisc (hpC i) hΩ hΩD (huQ i) (hu i) (hfl i) (measurableSet_ball.inter hΩ.measurableSet)
      inter_subset_right ((hint i).mono_set inter_subset_right) rfl hN0
      ((le_max_right _ _).trans hNi) hsub (fun y hy ↦ hevi.2 y ((mem_closedBall'.1 hy).trans
        ((div_le_iff₀ hN0).2 (by simpa [mul_comm] using hsi)))) hr2).not_gt hSi
  exact hfalse.exists.elim fun _ h ↦ h

/-- If `s² < (σ / (|B| + 1))²` with `s, σ > 0`, then `2 B ≤ 4 σ / s`. This is the radius condition
under which the bound `2 B ≤ N` of
`IsNondegenerate.exists_pos_forall_le_setIntegral_floerEnergyDensity_of_sqrt_le` holds for
`N ≥ 4 σ / s`. -/
private theorem two_mul_le_four_mul_div_of_sq_lt {s σ B : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    (h : s ^ 2 < (σ / (|B| + 1)) ^ 2) : 2 * B ≤ 4 * σ / s := by
  have hsB : s * (|B| + 1) < σ := (lt_div_iff₀ (by positivity)).1 <|
    (pow_lt_pow_iff_left₀ hs.le (by positivity) two_ne_zero).1 h
  rw [le_div_iff₀ hs]
  nlinarith [le_abs_self B, abs_nonneg B, mul_le_mul_of_nonneg_right (le_abs_self B) hs.le]

/-- **Hofer's lemma bounds the scaled energy density on discs of small energy.** Under the
hypotheses of `IsNondegenerate.exists_pos_forall_le_setIntegral_floerEnergyDensity_of_sqrt_le`,
there are `σ > 0` and `δ > 0` with the following property, for every parameter `p ∈ C`. Let `u` be a
solution with values in `Q` on an open set `Ω ⊆ D` containing the closed disc `closedBall z₀ s`,
with integrable Floer energy density `ρ` on the open disc. If `s² < δ` and `∫_{B_s(z₀)} ρ < δ`, then
`s √ρ(z₀) < 4 σ`. Otherwise Hofer's lemma for `√ρ` on the disc of radius `3 s / 4` gives a point
`x'` and a disc of radius `σ / √ρ(x') ≤ s / 4` about it, inside `B_s(z₀)`, on which `√ρ` is at most
`2 √ρ(x')`; such a disc carries energy at least `δ`. -/
private theorem IsNondegenerate.exists_pos_forall_mul_sqrt_floerEnergyDensity_lt
    (hω : ω.IsNondegenerate) {Q : Set M} (hQ : IsCompact Q) {e : M → F}
    (he : ∀ x ∈ Q, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e Q)
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ σ > 0, ∃ δ > 0, ∀ ⦃p : P⦄ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃s : ℝ⦄,
      p ∈ C → IsOpen Ω → Ω ⊆ D → MapsTo u Ω Q → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      closedBall z₀ s ⊆ Ω → IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ s) →
      s ^ 2 < δ → ∫ y in ball z₀ s, ω.floerEnergyDensity (Ks p) (Kt p) u y < δ →
      s * √(ω.floerEnergyDensity (Ks p) (Kt p) u z₀) < 4 * σ := by
  obtain ⟨σ, hσ, δ, hδ, κ, hκ, hdisc⟩ :=
    hω.exists_pos_forall_le_setIntegral_floerEnergyDensity_of_sqrt_le hQ he he_inj hW hC hD hCDW hJ
      hXs hXt hJt hc hJc hBs hBt
  refine ⟨σ, hσ, min (min δ κ) ((σ / (|B| + 1)) ^ 2), by positivity,
    fun p u Ω z₀ s hp hΩ hΩD huQ hu hfl hsΩ hint hs hE ↦ ?_⟩
  by_contra! hge
  set ρ := ω.floerEnergyDensity (Ks p) (Kt p) u
  have hs0 : 0 < s := by
    by_contra! h
    nlinarith [Real.sqrt_nonneg (ρ z₀)]
  have hρc : ContinuousOn ρ Ω :=
    continuousOn_floerEnergyDensity_of_parametric
      (fun α ↦ (hXs α).continuousOn) (fun α ↦ (hXt α).continuousOn) hΩ
      (fun y hy ↦ hCDW ⟨hp, hΩD hy⟩) (hu.of_le (by norm_num))
  -- Hofer's lemma for `√ρ` on the disc of radius `3 s / 4` about `z₀`.
  obtain ⟨ε', hε', x', hε's, hx', hle, hball⟩ := hofer_of_continuousOn_closedBall z₀
    (by positivity : 0 < s / 4) (ϕ := fun y ↦ √(ρ y))
    (Real.continuous_sqrt.comp_continuousOn
      (hρc.mono ((closedBall_subset_closedBall (by linarith)).trans hsΩ)))
    fun _ _ ↦ Real.sqrt_nonneg _
  set N := √(ρ x')
  have hσN : σ ≤ ε' * N := by
    linarith [show s / 4 * √(ρ z₀) = s * √(ρ z₀) / 4 by ring]
  have hN0 : 0 < N := pos_of_mul_pos_right (hσ.trans_le hσN) hε'.le
  have hrs : σ / N ≤ s / 4 := ((div_le_iff₀ hN0).2 hσN).trans hε's
  -- The bound `s² < (σ / (|B| + 1))²` gives `2 B ≤ 4 σ / s ≤ N`.
  have hBN : 2 * B ≤ N := (two_mul_le_four_mul_div_of_sq_lt hs0 hσ
    (hs.trans_le (min_le_right _ _))).trans ((div_le_iff₀ hs0).2 (by
      linarith [mul_le_mul_of_nonneg_right hε's hN0.le]))
  have hsub : closedBall x' (σ / N) ⊆ ball z₀ s := fun y hy ↦ mem_ball.2 <| by
    linarith [dist_triangle y x' z₀, mem_closedBall.1 hy]
  have hκ' : (σ / N) ^ 2 < κ := by
    have h₁ : (σ / N) ^ 2 ≤ (s / 4) ^ 2 := pow_le_pow_left₀ (by positivity) hrs 2
    nlinarith [(hs.trans_le (min_le_left _ _)).trans_le (min_le_right δ κ)]
  have hδE := hdisc hp hΩ hΩD huQ hu hfl measurableSet_ball (ball_subset_closedBall.trans hsΩ) hint
    rfl hN0 hBN hsub
    (fun y hy ↦ hball y ((dist_comm x' y).trans_le ((mem_closedBall.1 hy).trans
      ((div_le_iff₀ hN0).2 hσN)))) hκ'
  linarith [hE.trans_le ((min_le_left _ _).trans (min_le_left δ κ))]

/-- **Hofer's bound on the disc of half the radius.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_mul_sqrt_floerEnergyDensity_lt`, there are `σ > 0` and `δ > 0`
such that, for every parameter `p ∈ C`, a solution with values in `Q` on an open set `Ω ⊆ D`
containing the closed disc `closedBall z₀ s`, with integrable Floer energy density `ρ` on the open
disc and `s² + ∫_{B_s(z₀)} ρ < δ`, has `s √ρ(y) < 8 σ` at every point `y` of
`closedBall z₀ (s / 2)`: the closed disc of radius `s / 2` about `y` lies in `closedBall z₀ s`. -/
private theorem IsNondegenerate.exists_pos_forall_mul_sqrt_floerEnergyDensity_lt_closedBall_half
    (hω : ω.IsNondegenerate) {Q : Set M} (hQ : IsCompact Q) {e : M → F}
    (he : ∀ x ∈ Q, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e Q)
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ σ > 0, ∃ δ > 0, ∀ ⦃p : P⦄ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃s : ℝ⦄,
      p ∈ C → IsOpen Ω → Ω ⊆ D → MapsTo u Ω Q → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      closedBall z₀ s ⊆ Ω → IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ s) →
      s ^ 2 + ∫ y in ball z₀ s, ω.floerEnergyDensity (Ks p) (Kt p) u y < δ →
      ∀ y ∈ closedBall z₀ (s / 2), s * √(ω.floerEnergyDensity (Ks p) (Kt p) u y) < 8 * σ := by
  obtain ⟨σ, hσ, δ, hδ, hhof⟩ := hω.exists_pos_forall_mul_sqrt_floerEnergyDensity_lt hQ he he_inj
    hW hC hD hCDW hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨σ, hσ, δ, hδ, fun p u Ω z₀ s hp hΩ hΩD huQ hu hfl hsΩ hint hE y hy ↦ ?_⟩
  have hyz := mem_closedBall.1 hy
  have hb : ball y (s / 2) ⊆ ball z₀ s := ball_subset_ball' (by linarith)
  have hint0 : 0 ≤ᵐ[volume.restrict (ball z₀ s)] ω.floerEnergyDensity (Ks p) (Kt p) u :=
    ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦
      floerEnergyDensity_nonneg hω (hJt p hp w (hΩD (hsΩ (ball_subset_closedBall hw))) _
        (huQ (hsΩ (ball_subset_closedBall hw)))) (hfl w (hsΩ (ball_subset_closedBall hw)))
  have hE0 := integral_nonneg_of_ae hint0
  have h := hhof hp hΩ hΩD huQ hu hfl ((closedBall_subset_closedBall' (by linarith)).trans hsΩ)
    (hint.mono_set hb) (by nlinarith [sq_nonneg s])
    ((setIntegral_mono_set hint hint0 (Eventually.of_forall hb)).trans_lt
      (by linarith [sq_nonneg s]))
  linarith

/-- The arithmetic closing the bound on the scaled energy density: from the mean-value inequality
`(λ s)² ρ ≤ C' X` on the disc of radius `λ s`, with `X ≤ s² + E` and `s² + E < η λ² / (C' + 1)`,
it follows that `s² ρ < η`. -/
private theorem sq_mul_lt_of_mul_sq_mul_le {lam s ρ C' X E η : ℝ} (hlam : 0 < lam) (hC' : 0 ≤ C')
    (hE0 : 0 ≤ s ^ 2 + E) (h : (lam * s) ^ 2 * ρ ≤ C' * X) (hX : X ≤ s ^ 2 + E)
    (hsE : s ^ 2 + E < η * lam ^ 2 / (C' + 1)) : s ^ 2 * ρ < η := by
  have h₁ := (lt_div_iff₀ (by positivity : (0 : ℝ) < C' + 1)).1 hsE
  have h₂ : lam ^ 2 * (s ^ 2 * ρ) < lam ^ 2 * η := by
    nlinarith [mul_le_mul_of_nonneg_left hX hC']
  exact lt_of_mul_lt_mul_left h₂ (by positivity)

/-- **Small energy on a small disc bounds the scaled energy density of Floer solutions in a compact
set, uniformly over a compact parameter window.** Let `ω` be a nondegenerate two-form on a
boundaryless Hausdorff manifold `M`, and let `Q ⊆ M` be compact, such as `M` itself for a closed
manifold. Let the structures `J_p(z, x)` and the Hamiltonian vector fields of `K_{s,p}` and
`K_{t,p}` depend on a parameter `p` of a finite-dimensional normed space `P`, and, read in the chart
at every point `α`, be jointly `C²` on `W × (extChartAt I α).target` for an open set
`W ⊆ P × (ℝ × ℝ)` containing `C × D`, for a compact window `C` of parameters and a compact window
`D` of the domain, with `J_p(z, x)` tamed by `ω` for `p ∈ C`, `z ∈ D` and `x ∈ Q`. Let `e : M → F`
be a map into a normed space, differentiable at the points of `Q` and injective on `Q`, such as the
Whitney embedding of a closed manifold, with the structures uniformly tame with respect to `e` at
the points of `Q`, `c ‖d e v‖² ≤ ω(v, J_p v)` with `c > 0`, and the pushforwards
`d e (X_{K_{s,p}})`, `d e (X_{K_{t,p}})` at most `B` there.

For every `η > 0` there is `δ > 0` with the following property. Let `u` be a `C³` solution of the
Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p(z, u)` on an open set `Ω ⊆ D`, with values in
`Q`, for a parameter `p ∈ C`, and let `Ω` contain the closed disc `closedBall z₀ s`, `s ≥ 0`. If
`s² + ∫_{B_s(z₀)} ρ < δ` for the Floer energy density `ρ = ω(∂ₛu - X_{K_{s,p}}, ∂ₜu - X_{K_{t,p}})`,
then `s² ρ(z₀) < η`.

The image of the disc need not be small, unlike the mean-value inequality
`IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_dist_lt`. Discs are balls for the
sup norm of `ℝ × ℝ`. For the unperturbed equation and a fixed structure this is the scale-invariant
statement `IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_of_setIntegral_lt`; here
the radius is assumed small as well, as in the mean-value inequality for the perturbed equation,
whose constant terms do not scale with the disc. -/
theorem IsNondegenerate.exists_pos_forall_sq_mul_floerEnergyDensity_lt_of_sq_add_setIntegral_lt
    (hω : ω.IsNondegenerate) {Q : Set M} (hQ : IsCompact Q) {e : M → F}
    (he : ∀ x ∈ Q, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e Q)
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ⦃p : P⦄ ⦃u : ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃s : ℝ⦄,
      p ∈ C → IsOpen Ω → Ω ⊆ D → MapsTo u Ω Q → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω →
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      0 ≤ s → closedBall z₀ s ⊆ Ω →
      s ^ 2 + ∫ y in ball z₀ s, ω.floerEnergyDensity (Ks p) (Kt p) u y < δ →
      s ^ 2 * ω.floerEnergyDensity (Ks p) (Kt p) u z₀ < η := by
  obtain ⟨σ, hσ, δ₀, hδ₀, hhalf⟩ :=
    hω.exists_pos_forall_mul_sqrt_floerEnergyDensity_lt_closedBall_half hQ he he_inj hW hC hD hCDW
      hJ hXs hXt hJt hc hJc hBs hBt
  obtain ⟨σ₀, hσ₀, δ₂, hδ₂, C', hC', hmv⟩ :=
    hω.exists_pos_forall_sq_mul_floerEnergyDensity_le_of_sqrt_le hQ he he_inj hW hC hD hCDW hJ hXs
      hXt hJt hc hJc hBs hBt
  /- By `hhalf`, `√ρ ≤ 2 N` on `closedBall z₀ (s / 2)` for `N = 4 σ₁ / s` with `σ₁ = max σ σ₀`, so
  the mean-value inequality `hmv` applies on the disc of radius `σ₀ / N = λ s` about `z₀`. -/
  set σ₁ := max σ σ₀
  have hσ₁ : 0 < σ₁ := hσ.trans_le (le_max_left _ _)
  set lam := σ₀ / (4 * σ₁) with hlamdef
  have hlam : 0 < lam := by positivity
  refine ⟨min (min δ₀ δ₂) (min ((σ₁ / (|B| + 1)) ^ 2) (η * lam ^ 2 / (C' + 1))), by positivity,
    fun p u Ω z₀ s hp hΩ hΩD huQ hu hfl hs hsΩ hE ↦ ?_⟩
  rcases hs.eq_or_lt with rfl | hs0
  · simpa using hη
  set ρ := ω.floerEnergyDensity (Ks p) (Kt p) u
  have hint : IntegrableOn ρ (ball z₀ s) :=
    (((continuousOn_floerEnergyDensity_of_parametric
      (fun α ↦ (hXs α).continuousOn) (fun α ↦ (hXt α).continuousOn) hΩ
      (fun y hy ↦ hCDW ⟨hp, hΩD hy⟩) (hu.of_le (by norm_num))).mono hsΩ).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hint0 : 0 ≤ᵐ[volume.restrict (ball z₀ s)] ρ :=
    ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦
      floerEnergyDensity_nonneg hω (hJt p hp y (hΩD (hsΩ (ball_subset_closedBall hy))) _
        (huQ (hsΩ (ball_subset_closedBall hy)))) (hfl y (hsΩ (ball_subset_closedBall hy)))
  have hE0 := integral_nonneg_of_ae hint0
  have hEδ := hE.trans_le (min_le_left _ _)
  have hEδ' := hE.trans_le (min_le_right _ _)
  set N := 4 * σ₁ / s with hNdef
  have hN0 : 0 < N := by positivity
  have hlam1 : lam ≤ 1 / 4 := (div_le_iff₀ (by positivity)).2 (by linarith [le_max_right σ σ₀])
  have hrl : σ₀ / N = lam * s := by
    rw [hNdef, hlamdef]
    field_simp
  have hrs : σ₀ / N ≤ s / 2 := by nlinarith
  have hBN : 2 * B ≤ N := two_mul_le_four_mul_div_of_sq_lt hs0 hσ₁ (by
    linarith [min_le_left ((σ₁ / (|B| + 1)) ^ 2) (η * lam ^ 2 / (C' + 1))])
  have hbr : ball z₀ (σ₀ / N) ⊆ ball z₀ s := ball_subset_ball (hrs.trans (by linarith))
  have hr2 : (σ₀ / N) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) (hrs.trans (by linarith)) 2
  have hIr := setIntegral_mono_set hint hint0 (Eventually.of_forall hbr)
  have h := hmv hp hΩ hΩD huQ hu hfl hN0 hBN
    ((closedBall_subset_closedBall (hrs.trans (by linarith))).trans hsΩ) (fun y hy ↦ by
      have h := hhalf hp hΩ hΩD huQ hu hfl hsΩ hint (hEδ.trans_le (min_le_left _ _)) y
        (closedBall_subset_closedBall hrs hy)
      rw [hNdef, show 2 * (4 * σ₁ / s) = 8 * σ₁ / s by ring, le_div_iff₀ hs0]
      nlinarith [le_max_left σ σ₀])
    (hint.mono_set hbr) (by linarith [min_le_right δ₀ δ₂])
  exact sq_mul_lt_of_mul_sq_mul_le hlam hC' (add_nonneg (sq_nonneg s) hE0)
    (by rw [← hrl]; exact h) (add_le_add hr2 hIr) (hEδ'.trans_le (min_le_right _ _))

/-- **Gromov–Floer compactness in a compact set off finitely many points, over a compact parameter
window.** Let `ω` be a nondegenerate two-form on a boundaryless Hausdorff manifold `M`, and let
`Q ⊆ M` be compact, such as a sublevel set in the completion of a Liouville domain. Let the
structures `J_p(z, x)` and the Hamiltonian vector fields of `K_{s,p}` and `K_{t,p}` depend on a
parameter `p` of a finite-dimensional normed space `P`, and, read in the chart at every point `α`,
be jointly `C²` on `W × (extChartAt I α).target` for an open set `W ⊆ P × (ℝ × ℝ)` containing
`C × D`, for a compact window `C` of parameters and a compact window `D` of the domain, with
`J_p(z, x)` tamed by `ω` for `p ∈ C`, `z ∈ D` and `x ∈ Q`. Let `e : M → F` be a map into a normed
space, differentiable at the points of `Q` and injective on `Q`, with the structures uniformly tame
with respect to `e` at the points of `Q`, `c ‖d e v‖² ≤ ω(v, J_p v)` with `c > 0`, and the
pushforwards `d e (X_{K_{s,p}})`, `d e (X_{K_{t,p}})` at most `B` there. There is a threshold
`δ > 0` with the following property. Let `uₖ` be `C³` solutions of the Floer equation
`(du - X_{K_{pₖ}})^{0,1} = 0` for `J_{pₖ}(z, u)` on an open set `Ω ⊆ D`, with values in `Q`, for
parameters `pₖ ∈ C`, with integrable Floer energy densities `ρₖ` and Floer energy `∫_Ω ρₖ ≤ E₀`.
Then there are a subsequence `φ`, a limit `p₀ ∈ C` of the parameters `p_{φ n}`, and a finite set
`Z ⊆ Ω` of bubbling points with `#Z * δ ≤ E₀` such that, along `φ`,

* energy at least `δ` concentrates at every point of `Z`: every disc about it eventually carries
  energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `Ω \ Z`;
* the solutions converge on `Ω \ Z` to a continuous map `v` with values in `Q`, locally uniformly
  after applying `e` and pointwise in `M`.

The threshold `δ` does not depend on the parameters, and no condition is put on the images of the
solutions beyond their lying in `Q`. For a closed manifold `M` and `Q = M` this is
`IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset`. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_of_mapsTo
    (hω : ω.IsNondegenerate) {Q : Set M} (hQ : IsCompact Q) {e : M → F}
    (he : ∀ x ∈ Q, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e Q)
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, p k ∈ C) → (∀ k, MapsTo (u k) Ω Q) → (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) Ω) →
      (∀ k, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) y (u k y))
        (ω.perturbedMFDeriv (Ks (p k)) (Kt (p k)) (u k) y).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k)) Ω) →
      (∀ k, ∫ y in Ω, ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k) y ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ Ω \ ↑Z →
          ∃ A, ∀ n, ∀ y ∈ L, ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y ≤ A) ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) Q ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨δ, hδ, hconc⟩ :=
    hω.exists_pos_forall_eventually_le_setIntegral_floerEnergyDensity_ball hQ he he_inj hW hC hD
      hCDW hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun Ω p u E₀ hΩ hΩD hpC huQ hu hfl hint hE ↦ ?_⟩
  -- First make the parameters converge.
  obtain ⟨p₀, hp₀, ψ₀, hψ₀, hlim₀⟩ := hC.tendsto_subseq hpC
  set ρ : ℕ → ℝ × ℝ → ℝ := fun k ↦ ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k)
  have hρc (k : ℕ) : ContinuousOn (ρ k) Ω :=
    continuousOn_floerEnergyDensity_of_parametric
      (fun α ↦ (hXs α).continuousOn) (fun α ↦ (hXt α).continuousOn) hΩ
      (fun y hy ↦ hCDW ⟨hpC k, hΩD hy⟩) ((hu k).of_le (by norm_num))
  -- Energy concentrates wherever the densities blow up, so they are bounded on compact sets off
  -- finitely many concentration points.
  obtain ⟨φ, hφ, Z, hZΩ, hcard, hZ, hbd⟩ := exists_strictMono_finset_forall_le_of_concentration
    hΩ.measurableSet hδ (fun k ↦ hρc (ψ₀ k))
    (fun k y hy ↦ floerEnergyDensity_nonneg hω (hJt _ (hpC _) y (hΩD hy) _ (huQ _ hy)) (hfl _ y hy))
    (fun k ↦ hint (ψ₀ k)) (fun k ↦ hE (ψ₀ k))
    fun φ _ _ _ _ hz₀ hz hblow ↦ hconc hΩ hΩD (fun n ↦ hpC _) (fun n ↦ huQ _) (fun n ↦ hu _)
      (fun n ↦ hfl _) (fun n ↦ hint _) hz₀ hz hblow
  -- Off them, the solutions converge along a further subsequence.
  have hΩZ : Ω \ ↑Z ⊆ Ω := sdiff_subset
  obtain ⟨ψ, hψ, v, hv, hvQ, hconv, hpt⟩ := hω.exists_strictMono_tendstoLocallyUniformlyOn_comp
    hQ he he_inj (hΩ.sdiff Z.finite_toSet.isClosed)
    (u := fun n ↦ u (ψ₀ (φ n))) (Ks := fun n ↦ Ks (p (ψ₀ (φ n))))
    (Kt := fun n ↦ Kt (p (ψ₀ (φ n)))) (fun n z ↦ J (p (ψ₀ (φ n))) z (u (ψ₀ (φ n)) z)) hc
    (fun n z hz ↦ ((hu _).mdifferentiableOn (by norm_num)).mdifferentiableAt
      (hΩ.mem_nhds (hΩZ hz)))
    (fun _ ↦ (huQ _).mono_left hΩZ)
    (fun n z hz ↦ hJc _ (hpC _) z (hΩD (hΩZ hz)) _ (huQ _ (hΩZ hz)))
    (fun n z hz ↦ hBs _ (hpC _) z (hΩD (hΩZ hz)) _ (huQ _ (hΩZ hz)))
    (fun n z hz ↦ hBt _ (hpC _) z (hΩD (hΩZ hz)) _ (huQ _ (hΩZ hz)))
    (fun n z hz ↦ hfl _ z (hΩZ hz)) fun L hL hLΩ ↦ (hbd L hL hLΩ).imp fun A hA n ↦ hA n
  refine ⟨ψ₀ ∘ φ ∘ ψ, hψ₀.comp (hφ.comp hψ), p₀, hp₀,
    hlim₀.comp (hφ.comp hψ).tendsto_atTop, Z, hZΩ, hcard,
    fun z hz ε hε ↦ hψ.tendsto_atTop.eventually (hZ z hz ε hε),
    fun L hL hLΩ ↦ (hbd L hL hLΩ).imp fun A hA n ↦ hA (ψ n), v, hv, hvQ, hconv, hpt⟩

/-- **Gromov–Floer compactness in a compact set off finitely many points.** Let `ω` be a
nondegenerate two-form on a boundaryless Hausdorff manifold `M`, let `Q ⊆ M` be compact, and let the
structures `J(z, x)` and the Hamiltonian vector fields of `K_s` and `K_t`, read in the chart at
every point, be `C²` on `U × (extChartAt I α).target` for an open set `U` of the domain containing a
compact window `D`, with `J(z, x)` tamed by `ω` for `z ∈ D` and `x ∈ Q`. Let `e : M → F` be a map
into a normed space, differentiable at the points of `Q` and injective on `Q`, with the structures
uniformly tame with respect to `e` at the points of `Q`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and
the pushforwards `d e (X_{K_s})`, `d e (X_{K_t})` at most `B` there. There is a threshold `δ > 0`
with the following property. Let `uₖ` be `C³` solutions of the Floer equation `(du - X_K)^{0,1} = 0`
on an open set `Ω ⊆ D`, with values in `Q`, with integrable Floer energy densities `ρₖ` and Floer
energy `∫_Ω ρₖ ≤ E₀`. Then there are a subsequence `φ` and a finite set `Z ⊆ Ω` of bubbling points
with `#Z * δ ≤ E₀` such that, along `φ`,

* energy at least `δ` concentrates at every point of `Z`: every disc about it eventually carries
  energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `Ω \ Z`;
* the solutions converge on `Ω \ Z` to a continuous map `v` with values in `Q`, locally uniformly
  after applying `e` and pointwise in `M`.

Unlike the compactness theorems in one chart
(`TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold`), no condition is put on the images of the
solutions beyond their lying in `Q`. This is the case of a one-point parameter window of
`IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_of_mapsTo`. -/
theorem IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_of_mapsTo
    {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hω : ω.IsNondegenerate) {Q : Set M} (hQ : IsCompact Q) {e : M → F}
    (he : ∀ x ∈ Q, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e Q)
    {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x ∈ Q, ∀ v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x ∈ Q, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, MapsTo (u k) Ω Q) → (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) Ω) →
      (∀ k, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u k y))
        (ω.perturbedMFDeriv Ks Kt (u k) y).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) Ω) →
      (∀ k, ∫ y in Ω, ω.floerEnergyDensity Ks Kt (u k) y ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) Q ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  -- The constant family over the one-point parameter space `Unit`, on `W = univ × U`.
  have hπ (α : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ U) ×ˢ (extChartAt I α).target) (U ×ˢ (extChartAt I α).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_of_mapsTo
      (J := fun _ ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (C := univ) hQ he he_inj
      (isOpen_univ.prod hU) isCompact_univ hD (prod_mono subset_rfl hDU)
      (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hπ α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α) (hπ α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α) (hπ α))
      (fun _ _ ↦ hJt) hc (fun _ _ ↦ hJc)
      (fun _ _ ↦ hBs) fun _ _ ↦ hBt
  refine ⟨δ, hδ, fun Ω u E₀ hΩ hΩD huQ hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, -, -, -, Z, hZΩ, hcard, hZ, hbd, v, hv, hvQ, hconv, hpt⟩ :=
    h (p := fun _ ↦ ()) hΩ hΩD (fun _ ↦ mem_univ _) huQ hu hfl hint hE
  exact ⟨φ, hφ, Z, hZΩ, hcard, hZ, hbd, v, hv, hvQ, hconv, hpt⟩

section CompactSpace

variable [CompactSpace M]

omit [T2Space M] in
/-- **Gromov–Floer compactness in a closed manifold off finitely many points, over a compact
parameter window.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`,
such as a closed symplectic manifold. Let the structures `J_p(z, x)` and the Hamiltonian vector
fields of `K_{s,p}` and `K_{t,p}` depend on a parameter `p` of a finite-dimensional normed space
`P`, and, read in the chart at every point `α`, be jointly `C²` on `W × (extChartAt I α).target` for
an open set `W ⊆ P × (ℝ × ℝ)` containing `C × D`, for a compact window `C` of parameters and a
compact window `D` of the domain, with `J_p(z, x)` tamed by `ω` for `p ∈ C` and `z ∈ D`. Let
`e : M → F` be an injective differentiable map into a normed space, such as the Whitney embedding,
with the structures uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J_p v)` with `c > 0`, and
the pushforwards `d e (X_{K_{s,p}})`, `d e (X_{K_{t,p}})` at most `B`. There is a threshold `δ > 0`
with the following property. Let `uₖ` be `C³` solutions of the Floer equation
`(du - X_{K_{pₖ}})^{0,1} = 0` for `J_{pₖ}(z, u)` on an open set `Ω ⊆ D`, for parameters `pₖ ∈ C`,
with integrable Floer energy densities `ρₖ` and Floer energy `∫_Ω ρₖ ≤ E₀`. Then there are a
subsequence `φ`, a limit `p₀ ∈ C` of the parameters `p_{φ n}`, and a finite set `Z ⊆ Ω` of bubbling
points with `#Z * δ ≤ E₀` such that, along `φ`,

* energy at least `δ` concentrates at every point of `Z`: every disc about it eventually carries
  energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `Ω \ Z`;
* the solutions converge on `Ω \ Z` to a continuous map `v`, locally uniformly after applying `e`
  and pointwise in `M`.

The threshold `δ` does not depend on the parameters, and no condition is put on the images of the
solutions. This is the case `Q = M` of
`IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_of_mapsTo`. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hC : IsCompact C) (hD : IsCompact D) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, p k ∈ C) → (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) Ω) →
      (∀ k, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) y (u k y))
        (ω.perturbedMFDeriv (Ks (p k)) (Kt (p k)) (u k) y).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k)) Ω) →
      (∀ k, ∫ y in Ω, ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k) y ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ Ω \ ↑Z →
          ∃ A, ∀ n, ∀ y ∈ L, ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y ≤ A) ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have : T2Space M := .of_injective_continuous he_inj
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_of_mapsTo
      isCompact_univ (fun x _ ↦ he x) he_inj.injOn hW hC hD hCDW hJ hXs hXt
      (fun p hp z hz x _ ↦ hJt p hp z hz x) hc (fun p hp z hz x _ ↦ hJc p hp z hz x)
      (fun p hp z hz x _ ↦ hBs p hp z hz x) fun p hp z hz x _ ↦ hBt p hp z hz x
  refine ⟨δ, hδ, fun Ω p u E₀ hΩ hΩD hpC hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hlim, Z, hZΩ, hcard, hZ, hbd, v, hv, -, hconv, hpt⟩ :=
    h hΩ hΩD hpC (fun _ ↦ mapsTo_univ _ _) hu hfl hint hE
  exact ⟨φ, hφ, p₀, hp₀, hlim, Z, hZΩ, hcard, hZ, hbd, v, hv, hconv, hpt⟩

omit [T2Space M] in
/-- **Gromov–Floer compactness in a closed manifold off finitely many points.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed symplectic
manifold, and let the structures `J(z, x)` and the Hamiltonian vector fields of `K_s` and `K_t`,
read in the chart at every point, be `C²` on `U × (extChartAt I α).target` for an open set `U` of
the domain containing a compact window `D`, with `J(z, x)` tamed by `ω` for `z ∈ D`. Let
`e : M → F` be an injective differentiable map into a normed space, such as the Whitney embedding,
with the structures uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and
the pushforwards `d e (X_{K_s})`, `d e (X_{K_t})` at most `B`. There is a threshold `δ > 0` with
the following property. Let `uₖ` be `C³` solutions of the Floer equation `(du - X_K)^{0,1} = 0` on
an open set `Ω ⊆ D`, with integrable Floer energy densities `ρₖ` and Floer energy
`∫_Ω ρₖ ≤ E₀`. Then there are a subsequence `φ` and a finite set `Z ⊆ Ω` of bubbling points with
`#Z * δ ≤ E₀` such that, along `φ`,

* energy at least `δ` concentrates at every point of `Z`: every disc about it eventually carries
  energy at least `δ`;
* the energy densities are uniformly bounded on every compact subset of `Ω \ Z`;
* the solutions converge on `Ω \ Z` to a continuous map `v`, locally uniformly after applying `e`
  and pointwise in `M`.

Unlike the compactness theorems in one chart
(`TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold`), no condition is put on the images of the
solutions. This is the case `Q = M` of
`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_of_mapsTo`. -/
theorem IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset
    {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : IsCompact D) (hDU : D ⊆ U)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) Ω) →
      (∀ k, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u k y))
        (ω.perturbedMFDeriv Ks Kt (u k) y).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) Ω) →
      (∀ k, ∫ y in Ω, ω.floerEnergyDensity Ks Kt (u k) y ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity Ks Kt (u (φ n)) y ≤ A) ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have : T2Space M := .of_injective_continuous he_inj
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_of_mapsTo
      isCompact_univ (fun x _ ↦ he x) he_inj.injOn hU hD hDU hJ hXs hXt
      (fun z hz x _ ↦ hJt z hz x) hc (fun z hz x _ ↦ hJc z hz x) (fun z hz x _ ↦ hBs z hz x)
      fun z hz x _ ↦ hBt z hz x
  refine ⟨δ, hδ, fun Ω u E₀ hΩ hΩD hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, Z, hZΩ, hcard, hZ, hbd, v, hv, -, hconv, hpt⟩ :=
    h hΩ hΩD (fun _ ↦ mapsTo_univ _ _) hu hfl hint hE
  exact ⟨φ, hφ, Z, hZΩ, hcard, hZ, hbd, v, hv, hconv, hpt⟩

end CompactSpace

end TauCeti.SmoothTwoForm
