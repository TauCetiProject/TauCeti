/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Family
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Approximation

/-!
# Continuous homotopies of principal symbols

Let `M` be a compact manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M`
with finite-dimensional model fibres. Consider a homotopy `p ↦ H p`, `p ∈ [0, 1]`, of families of
linear maps `H p (x, ξ) : E_x → F_x` indexed by covectors `ξ ∈ T*ₓM`, positively homogeneous of
degree `m` and bijective at nonzero covectors, whose readings in trivializations and charts depend
continuously on the parameter, the position and the nonzero frequency. The intermediate `H p` need
not be smooth at all. Straight lines through symbols that are only continuous, such as the external
product of two symbols, which is not smooth along the zero sections of its factors, are homotopies
of this kind.

This file shows that when the ends `H 0` and `H 1` are smooth homogeneous symbols `s₀` and `s₁`
(`TauCeti.sectionHomogeneousCotangentSymbols`), they are also joined by a **jointly smooth**
homotopy of elliptic symbols
(`TauCeti.exists_contDiffOn_homotopy_of_continuous_homotopy`): a family `p ↦ a p` of smooth
homogeneous symbols, equal to `s₀` for `p ≤ 0` and to `s₁` for `1 ≤ p` and bijective at nonzero
covectors, whose readings are smooth in the parameter, the position and the nonzero frequency
together. In particular `p ↦ a p` is continuous in every seminorm of homogeneous symbols
(`Bundle.Trivialization.continuous_chartHomogeneousSymbol_of_contDiffOn`). This is the bundle
counterpart of `TauCeti.HomogeneousSymbol.exists_contDiffOn_isElliptic_homotopy` on `ℝⁿ`. Jointly
smooth homotopies are what the homotopy invariance theorems for the index and the equivariant
index take (`TauCeti.index_sectionChartSobolevExtension_eq_of_contDiffOn_homotopy`,
`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_contDiffOn_homotopy`); in the equivariant case
every intermediate symbol must be the principal symbol of an equivariant operator, so it must be
smooth.

Consequently the index of an elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
order `m`, extended to a Fredholm operator `H^s(M; E) → H^{s - m}(M; F)`, is invariant along
homotopies of principal symbols that are merely continuous
(`TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`): only the endpoints `H 0`
and `H 1` need to be principal symbols.

## The argument

Fix charts `cᵢ` with cutoffs `θᵢ` whose pullbacks add up to `1`, each over the base sets of
trivializations of `E` and `F`. Read in them, `H p` is a continuous matrix-valued function of the
parameter, the position and the frequency. By compactness of the parameters `p ∈ [0, 1]`, the
positions in the support of `θᵢ` and the unit frequencies, there is a margin `δᵢ > 0` such that
every matrix within `δᵢ` of a reading of some `H p` there is invertible, and a step `1 / (L + 1)`
over which the readings move by less than `δᵢ / 2`.

At each node `qₖ = k / (L + 1)` with `0 < k ≤ L`, the readings of `H qₖ` at unit frequencies are
approximated within `δᵢ / 2` by those of the principal symbol `aₖ` of a classical operator
(`TauCeti.exists_mem_forall_dist_chartFrameReading_lt`); put `a₀ = s₀` and `a_{L+1} = s₁`.
Consecutive symbols `aₖ` and `aₖ₊₁` then have readings within `δᵢ` of the common `H qₖ₊₁`, so the
straight line between them is elliptic (`TauCeti.bijective_smul_add_smul_of_dist_lt`). With the
smooth transition `λ` from `0` on `(-∞, 0]` to `1` on `[1, ∞)` (`Real.smoothTransition`),

`a p = a₀ + ∑_{k ≤ L} λ((L + 1) p - k) (aₖ₊₁ - aₖ)`

runs along these straight lines, from `aₖ` at `qₖ` to `aₖ₊₁` at `qₖ₊₁`, and is `a₀` for `p ≤ 0`
and `a_{L+1}` for `1 ≤ p`. As a finite combination of fixed smooth symbols with coefficients
smooth in `p`, it has jointly smooth readings.

## Main results

* `TauCeti.exists_contDiffOn_homotopy_of_continuous_homotopy`: smooth ends of a continuous
  homotopy of elliptic symbols are joined by a jointly smooth homotopy of elliptic symbols.
* `TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`: the index is invariant
  along continuous homotopies of elliptic principal symbols.

The readings in charts and frames are `Bundle.Trivialization.chartFrameReading`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, (6.2) (homotopy invariance of the index in the symbol).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §19.2.
-/

public section

noncomputable section

open Bundle Set Metric Filter TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  {m : ℝ}

namespace TauCeti

open Bundle.Trivialization (frameReading_apply chartFrameReading chartFrameReading_apply
  chartFrameReading_eq_of_forall_ne_zero)

/-! ### Readings of a continuous family -/

section Continuity

variable [T2Space M] {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']

variable {θ : 𝓓(⟨c.target, c.open_target⟩, ℝ)}

include hc in
/-- **Continuity of the readings of a family.** If the scalar readings of a family `H p` of linear
maps `E_x → F_x`, cut off in the frames, depend continuously on the parameter, the position and the
nonzero frequency in every chart, then so do its matrix readings over the support of a cutoff `θ`
in a chart `c` whose image lies in the base sets of the frames. -/
private theorem continuousOn_chartFrameReading
    (hθT : c.symm '' tsupport θ ⊆ t.baseSet ∩ t'.baseSet)
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hH : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
      ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
        chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
          (H q.1 x ξ (t₀.symm x v)))) e₀ q.2)
        (Icc 0 1 ×ˢ (e₀.target ×ˢ {η | η ≠ 0}))) :
    ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading t t' c (H q.1) q.2) (Icc 0 1 ×ˢ (tsupport θ ×ˢ {u | u ≠ 0})) := by
  -- A cutoff `ρ` on `M`, equal to `1` over the support of `θ`, supported in the base sets.
  obtain ⟨ρ, hρ, hρθ⟩ := c.exists_tsupport_subset_eq_one hc θ
    (t.open_baseSet.inter t'.open_baseSet) hθT
  set S := Icc (0 : ℝ) 1 ×ˢ (tsupport θ ×ˢ {u : CoordinateSpace n | u ≠ 0})
  have hS : S ⊆ Icc 0 1 ×ˢ (c.target ×ˢ {η | η ≠ 0}) :=
    prod_mono subset_rfl (prod_mono θ.tsupport_subset subset_rfl)
  rw [continuousOn_clm_apply]
  intro v
  set b := Module.finBasis ℂ W
  -- Each coordinate of the reading is a cut-off scalar reading of `H`.
  have hcoord (j : Fin (Module.finrank ℂ W)) : ContinuousOn (fun q : ℝ × CoordinateSpace n ×
      CoordinateSpace n ↦ b.coord j (chartFrameReading t t' c (H q.1) q.2 v)) S := by
    refine ((hH t ρ (hρ.trans inter_subset_left) v t' ρ (hρ.trans inter_subset_right)
      (LinearMap.toContinuousLinearMap (b.coord j)) c hc).mono hS).congr fun q hq ↦ ?_
    have hq₁ := hρθ _ hq.2.1
    have hb := hθT (mem_image_of_mem _ hq.2.1)
    simp only [chartCotangentSymbol_apply, hq₁, mul_one, Complex.ofReal_one, one_mul,
      chartFrameReading_apply, frameReading_apply, t.symmL_apply hb.1,
      LinearMap.coe_toContinuousLinearMap']
  have hsum : ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      ∑ j, b.coord j (chartFrameReading t t' c (H q.1) q.2 v) • b j) S :=
    continuousOn_finsetSum Finset.univ fun j _ ↦ (hcoord j).smul continuousOn_const
  exact hsum.congr fun q _ ↦ (b.sum_repr _).symm

omit [T2Space M] in
include hc in
/-- **A uniform margin of invertibility.** If the readings of a family `H p` of linear maps are
continuous, and `H p` is bijective at every nonzero covector for `p ∈ [0, 1]`, then every map
within some fixed distance `δ > 0` of a reading at a unit frequency over the support of `θ` is
invertible. -/
private theorem exists_forall_dist_chartFrameReading_lt_isInvertible
    (hθT : c.symm '' tsupport θ ⊆ t.baseSet ∩ t'.baseSet)
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hHc : ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading t t' c (H q.1) q.2) (Icc 0 1 ×ˢ (tsupport θ ×ˢ sphere 0 1)))
    (hHb : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (H p x ξ)) :
    ∃ δ > 0, ∀ p ∈ Icc (0 : ℝ) 1, ∀ y ∈ tsupport θ, ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      ∀ B : V →L[ℂ] W, dist B (chartFrameReading t t' c (H p) (y, u)) < δ → B.IsInvertible := by
  have hc₁ : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hc
  -- The readings over the compact set form a compact set of invertible maps.
  have hK := (isCompact_Icc.prod (θ.hasCompactSupport.isCompact.prod
    (isCompact_sphere 0 1))).image_of_continuousOn hHc
  have hKinv : (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading t t' c (H q.1) q.2) '' (Icc (0 : ℝ) 1 ×ˢ (tsupport θ ×ˢ
        sphere (0 : CoordinateSpace n) 1)) ⊆ {B : V →L[ℂ] W | B.IsInvertible} := by
    rintro _ ⟨⟨p, y, u⟩, ⟨hp, hy, hu⟩, rfl⟩
    have hb := hθT (mem_image_of_mem _ hy)
    have hx : c.symm y ∈ c.source := c.map_target (θ.tsupport_subset hy)
    refine t.isInvertible_of_bijective_conj hb.1 hb.2
      (hHb p hp _ ((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm y))) ?_)
      fun v ↦ by simp only [chartFrameReading_apply, frameReading_apply, t.symmL_apply hb.1]
    rw [Ne, innerSL_comp_mvfderiv_eq_zero_iff hc₁ hx]
    exact ne_zero_of_mem_unit_sphere ⟨u, hu⟩
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open
    ContinuousLinearMap.isOpen_setOfPred_isInvertible hKinv
  refine ⟨δ, hδ, fun p hp y hy u hu B hB ↦ hδK (mem_thickening_iff.2 ?_)⟩
  exact ⟨_, ⟨(p, y, u), ⟨hp, hy, by simpa using hu⟩, rfl⟩, hB⟩

omit [FiniteDimensional ℂ W] [T2Space M] in
/-- **Uniform continuity in the parameter.** If the readings of a family `H p` are continuous, then
for every `ε > 0` parameters closer than some `δ > 0` give readings within `ε` of each other at
every unit frequency over the support of `θ`. -/
private theorem exists_forall_dist_chartFrameReading_lt
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hHc : ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading t t' c (H q.1) q.2) (Icc 0 1 ×ˢ (tsupport θ ×ˢ sphere 0 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1, |p - p'| < δ → ∀ y ∈ tsupport θ,
      ∀ u : CoordinateSpace n, ‖u‖ = 1 →
        dist (chartFrameReading t t' c (H p) (y, u)) (chartFrameReading t t' c (H p') (y, u)) <
          ε := by
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod (θ.hasCompactSupport.isCompact.prod
      (isCompact_sphere 0 1))).uniformContinuousOn_of_continuous hHc) ε hε
  refine ⟨δ, hδ, fun p hp p' hp' hpp' y hy u hu ↦ hδf (p, y, u) ⟨hp, hy, by simpa using hu⟩
    (p', y, u) ⟨hp', hy, by simpa using hu⟩ ?_⟩
  rwa [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]

end Continuity

/-! ### Jointly smooth homotopies -/

section Smoothing

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

omit [NormedSpace ℂ V] [VectorBundle ℂ V E] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [∀ x, Module ℝ (F x)]
  [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **Smooth combinations of symbols.** For smooth homogeneous symbols `a` and `sᵢ` and smooth real
functions `wᵢ`, the readings of `p ↦ a + ∑ᵢ wᵢ(p) sᵢ` in all trivializations, read in every chart
of the maximal atlas, are jointly smooth in the parameter, the position and the nonzero
frequency. -/
private theorem contDiffOn_chartCotangentSymbol_add_sum_smul {ι : Type*} (I : Finset ι)
    (a : sectionHomogeneousCotangentSymbols n V E W F m)
    (s : ι → sectionHomogeneousCotangentSymbols n V E W F m) {w : ι → ℝ → ℝ}
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
    (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet)
    (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) :
    ContDiffOn ℝ ∞ (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
        ((a + ∑ i ∈ I, ((w i q.1 : ℝ) : ℂ) • s i :
          sectionHomogeneousCotangentSymbols n V E W F m).val x ξ (t₀.symm x v)))) e₀ q.2)
      (univ ×ˢ (e₀.target ×ˢ {η | η ≠ 0})) := by
  -- The reading of a smooth homogeneous symbol is smooth over the chart target.
  have hr (s : sectionHomogeneousCotangentSymbols n V E W F m) :
      ContDiffOn ℝ ∞ (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
        chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
          (s.val x ξ (t₀.symm x v)))) e₀ q.2)
        (univ ×ˢ (e₀.target ×ˢ {η | η ≠ 0})) :=
    ((mem_homogeneousCotangentSymbols_iff.1
      (mem_sectionHomogeneousCotangentSymbols_iff.1 s.property t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ)).2.2 e₀
        he₀).comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2
  -- The reading is linear in the symbol.
  refine ((hr a).add (ContDiffOn.sum (s := I) fun i _ ↦
    (Complex.ofRealCLM.contDiff.comp ((hw i).comp contDiff_fst)).contDiffOn.mul (hr (s i)))).congr
    fun q _ ↦ ?_
  simp only [chartCotangentSymbol_apply, Submodule.coe_add, Submodule.coe_sum,
    Submodule.coe_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum, map_smul, smul_eq_mul, mul_add,
    Finset.mul_sum, Function.comp_apply, Complex.ofRealCLM_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- **Approximation of a continuous homotopy at evenly spaced parameters.** Over charts `cᵢ` with
cutoffs `θᵢ` whose pullbacks add up to `1`, each over the base sets of trivializations of `E` and
`F`, let `H` be a homotopy of homogeneous families with continuous readings whose ends agree with
smooth homogeneous symbols `s₀` and `s₁` at nonzero covectors. For every `L` and all `εᵢ > 0` there
are smooth homogeneous symbols `a 0 = s₀, a 1, …, a (L + 1) = s₁` whose readings at unit
frequencies over the supports of the `θᵢ` are within `εᵢ` of those of `H (k / (L + 1))`. The
intermediate `a k` are principal symbols. -/
private theorem exists_forall_dist_chartFrameReading_lt_nodes {N : ℕ}
    {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    (T : Fin N → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
    (T' : Fin N → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet)
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hHc : ∀ i, ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading (T i) (T' i) (c i) (H q.1) q.2)
        (Icc 0 1 ×ˢ (tsupport (θ i) ×ˢ sphere 0 1)))
    (hHh : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ (r : ℝ), 0 < r →
      H p x (r • ξ) = ((r ^ m : ℝ) : ℂ) • H p x ξ)
    {s₀ s₁ : sectionHomogeneousCotangentSymbols n V E W F m}
    (hs₀ : ∀ x ξ, ξ ≠ 0 → s₀.val x ξ = H 0 x ξ) (hs₁ : ∀ x ξ, ξ ≠ 0 → s₁.val x ξ = H 1 x ξ)
    (L : ℕ) {ε : Fin N → ℝ} (hε : ∀ i, 0 < ε i) :
    ∃ a : ℕ → sectionHomogeneousCotangentSymbols n V E W F m, a 0 = s₀ ∧ a (L + 1) = s₁ ∧
      ∀ k ≤ L + 1, ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
        dist (chartFrameReading (T i) (T' i) (c i) (a k) (y, u))
          (chartFrameReading (T i) (T' i) (c i) (H (k / (L + 1))) (y, u)) < ε i := by
  -- Principal symbols `σ(B k)` approximating `H (q k)`, for `q k = min (k / (L + 1)) 1`.
  set q : ℕ → ℝ := fun k ↦ min (k / (L + 1 : ℝ)) 1
  have hq (k : ℕ) : q k ∈ Icc (0 : ℝ) 1 := ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  choose B _ hBH using fun k ↦ exists_mem_forall_dist_chartFrameReading_lt hc T T' hθ hθT
    (hHh (q k) (hq k)) (fun i ↦ ContinuousOn.comp (g := fun q : ℝ × CoordinateSpace n ×
      CoordinateSpace n ↦ chartFrameReading (T i) (T' i) (c i) (H q.1) q.2)
      (f := fun z : CoordinateSpace n × CoordinateSpace n ↦ (q k, z)) (hHc i)
      (continuousOn_const.prodMk continuousOn_id) fun _ hz ↦ ⟨hq k, hz⟩) hε
  -- The ends `s₀` and `s₁` have exactly the readings of `H 0` and `H 1`.
  refine ⟨fun k ↦ if k = 0 then s₀ else if k = L + 1 then s₁ else
    ⟨sectionClassicalPrincipalSymbol m (B k),
      sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols⟩,
    by simp, by simp, fun k hk i y hy u hu ↦ ?_⟩
  have hend {s' : sectionHomogeneousCotangentSymbols n V E W F m} {p : ℝ}
      (hs' : ∀ x ξ, ξ ≠ 0 → s'.val x ξ = H p x ξ) :
      dist (chartFrameReading (T i) (T' i) (c i) s' (y, u))
        (chartFrameReading (T i) (T' i) (c i) (H p) (y, u)) < ε i := by
    rw [Bundle.Trivialization.chartFrameReading_eq_of_forall_ne_zero (T i) (T' i)
      (IsManifold.maximalAtlas_subset_of_le (by simp) (hc i)) hs' ((θ i).tsupport_subset hy)
      (ne_zero_of_norm_ne_zero (by rw [hu]; exact one_ne_zero)), dist_self]
    exact hε i
  rcases eq_or_ne k 0 with rfl | hk₀
  · simpa using hend hs₀
  rcases eq_or_ne k (L + 1) with rfl | hkL
  · simpa [div_self (by positivity : (L + 1 : ℝ) ≠ 0)] using hend hs₁
  have hqk : q k = k / (L + 1 : ℝ) :=
    min_eq_left ((div_le_one (by positivity)).2 (by exact_mod_cast hk))
  simpa [hk₀, hkL, hqk] using hBH k i y hy u hu

/-- **Elliptic segments through approximations of a continuous homotopy.** Over charts `cᵢ` with
cutoffs `θᵢ` whose pullbacks add up to `1`, each over the base sets of trivializations of `E` and
`F`, let `H` be a homotopy of elliptic families with continuous readings whose ends agree with
smooth homogeneous symbols `s₀` and `s₁` at nonzero covectors. Then there are smooth homogeneous
symbols `a 0 = s₀, a 1, …, a (L + 1) = s₁` such that the straight line between any two consecutive
ones is bijective at every nonzero covector. -/
private theorem exists_bijective_smul_add_smul_chain {N : ℕ}
    {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    (T : Fin N → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
    (T' : Fin N → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet)
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hHc : ∀ i, ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading (T i) (T' i) (c i) (H q.1) q.2)
        (Icc 0 1 ×ˢ (tsupport (θ i) ×ˢ sphere 0 1)))
    (hHh : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ (r : ℝ), 0 < r →
      H p x (r • ξ) = ((r ^ m : ℝ) : ℂ) • H p x ξ)
    (hHb : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (H p x ξ))
    {s₀ s₁ : sectionHomogeneousCotangentSymbols n V E W F m}
    (hs₀ : ∀ x ξ, ξ ≠ 0 → s₀.val x ξ = H 0 x ξ) (hs₁ : ∀ x ξ, ξ ≠ 0 → s₁.val x ξ = H 1 x ξ) :
    ∃ (L : ℕ) (a : ℕ → sectionHomogeneousCotangentSymbols n V E W F m), a 0 = s₀ ∧
      a (L + 1) = s₁ ∧ ∀ j ≤ L, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 →
        Function.Bijective (((1 - τ : ℝ) : ℂ) • (a j).val x ξ + (τ : ℂ) • (a (j + 1)).val x ξ) := by
  -- A margin of invertibility `δᵢ`, a step `1 / (L + 1)` over which the readings of `H` move by
  -- less than `δᵢ / 2`, and symbols `a k` within `δᵢ / 2` of `H (k / (L + 1))`.
  choose δ hδ hδinv using fun i ↦ exists_forall_dist_chartFrameReading_lt_isInvertible (hc i)
    (T i) (T' i) (hθT i) (hHc i) hHb
  choose η hη hηH using fun i ↦ exists_forall_dist_chartFrameReading_lt (T i) (T' i) (hHc i)
    (half_pos (hδ i))
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ i, 1 / (L + 1 : ℝ) < η i :=
    (Filter.eventually_all.2 fun i ↦
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (hη i))).exists
  obtain ⟨a, ha₀, haL, ha⟩ := exists_forall_dist_chartFrameReading_lt_nodes hc T T' hθ hθT hHc
    hHh hs₀ hs₁ L fun i ↦ half_pos (hδ i)
  have hq {k : ℕ} (hk : k ≤ L + 1) : (k / (L + 1) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hk)⟩
  -- Consecutive symbols are within `δᵢ` of the common `H ((j + 1) / (L + 1))`.
  refine ⟨L, a, ha₀, haL, fun j hj τ hτ x ξ hξ ↦
    bijective_smul_add_smul_of_dist_lt hc T T' hθ hθT (hδinv · _ (hq (Nat.succ_le_succ hj)))
      (fun x ξ r hr ↦
        apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols (a j).property x ξ hr)
      (fun x ξ r hr ↦
        apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols (a (j + 1)).property x ξ hr)
      (fun i y hy u hu ↦ ?_) (fun i y hy u hu ↦ (ha (j + 1) (Nat.succ_le_succ hj) i y hy u
        hu).trans (half_lt_self (hδ i))) hτ x hξ⟩
  have hj' : j ≤ L + 1 := hj.trans (Nat.le_succ L)
  have hstep : |(j / (L + 1) : ℝ) - ((j + 1 : ℕ) / (L + 1) : ℝ)| < η i := by
    rw [abs_sub_comm, ← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
    exact hL i
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (ha j hj' i y hy u hu)
    (hηH i _ (hq hj') _ (hq (Nat.succ_le_succ hj)) hstep y hy u hu)).trans_eq (add_halves _))

omit [NormedSpace ℂ V] [VectorBundle ℂ V E] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [∀ x, Module ℝ (F x)]
  [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **The interpolation on one segment.** With the smooth transition `λ` from `0` on `(-∞, 0]` to
`1` on `[1, ∞)`, the symbol `a 0 + ∑_{i ≤ L} λ(x - i) (a (i + 1) - a i)` is the convex combination
`(1 - τ) a j + τ a (j + 1)`, with `τ = λ(x - j)`, whenever `j ≤ L` and `j ≤ x ≤ j + 1`: the terms
`i < j` have weight `1` and telescope to `a j - a 0`, and the terms `i > j` have weight `0`. -/
private theorem add_sum_smoothTransition_smul_sub_eq
    (a : ℕ → sectionHomogeneousCotangentSymbols n V E W F m) {L j : ℕ} (hj : j < L + 1) {x : ℝ}
    (hjx : (j : ℝ) ≤ x) (hxj : x ≤ j + 1) :
    a 0 + ∑ i ∈ Finset.range (L + 1),
      ((Real.smoothTransition (x - i) : ℝ) : ℂ) • (a (i + 1) - a i) =
    ((1 - Real.smoothTransition (x - j) : ℝ) : ℂ) • a j +
      ((Real.smoothTransition (x - j) : ℝ) : ℂ) • a (j + 1) := by
  have hlt : ∑ i ∈ Finset.range j,
      ((Real.smoothTransition (x - i) : ℝ) : ℂ) • (a (i + 1) - a i) = a j - a 0 := by
    rw [← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi : (i : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.1 hi
    rw [Real.smoothTransition.one_of_one_le (by linarith), Complex.ofReal_one, one_smul]
  have hgt : ∑ i ∈ Finset.Ico (j + 1) (L + 1),
      ((Real.smoothTransition (x - i) : ℝ) : ℂ) • (a (i + 1) - a i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), Complex.ofReal_zero, zero_smul]
  rw [← Finset.sum_range_add_sum_Ico _ hj, Finset.sum_range_succ, hlt, hgt]
  push_cast
  module

omit [NormedSpace ℂ V] [VectorBundle ℂ V E] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [∀ x, Module ℝ (F x)]
  [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **Smooth interpolation along a chain of elliptic segments.** Let `a 0, …, a (L + 1)` be smooth
homogeneous symbols such that the straight line between any two consecutive ones is bijective at
every nonzero covector. With the smooth transition `λ` from `0` on `(-∞, 0]` to `1` on `[1, ∞)`,
the family `p ↦ a 0 + ∑_{i ≤ L} λ((L + 1) p - i) (a (i + 1) - a i)` runs along these straight
lines, from `a j` at `p = j / (L + 1)` to `a (j + 1)` at `p = (j + 1) / (L + 1)`. It joins `a 0` to
`a (L + 1)`, its readings are jointly smooth, and it is bijective at nonzero covectors for
`p ∈ [0, 1]`. -/
private theorem exists_contDiffOn_homotopy_of_bijective_smul_add_smul {L : ℕ}
    (a : ℕ → sectionHomogeneousCotangentSymbols n V E W F m)
    (ha : ∀ j ≤ L, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 →
      Function.Bijective (((1 - τ : ℝ) : ℂ) • (a j).val x ξ + (τ : ℂ) • (a (j + 1)).val x ξ)) :
    ∃ b : ℝ → sectionHomogeneousCotangentSymbols n V E W F m, (∀ p ≤ 0, b p = a 0) ∧
      (∀ p, 1 ≤ p → b p = a (L + 1)) ∧
      (∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
        (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
        (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
        (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
        (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
        (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
        ContDiffOn ℝ ∞ (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
          chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) *
            ℓ (t₀'.continuousLinearMapAt ℂ x ((b q.1).val x ξ (t₀.symm x v)))) e₀ q.2)
          (univ ×ˢ (e₀.target ×ˢ {η | η ≠ 0}))) ∧
      ∀ p x ξ, ξ ≠ 0 → Function.Bijective ((b p).val x ξ) := by
  -- Below `p = 0` every weight is `0`, and above `p = 1` every weight is `1`.
  have h₀ (p : ℝ) (hp : p ≤ 0) : a 0 + ∑ i ∈ Finset.range (L + 1),
      ((Real.smoothTransition ((L + 1 : ℝ) * p - i) : ℝ) : ℂ) • (a (i + 1) - a i) = a 0 := by
    refine add_eq_left.2 (Finset.sum_eq_zero fun i _ ↦ ?_)
    have hLp := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ L + 1) hp
    rw [Real.smoothTransition.zero_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) i]),
      Complex.ofReal_zero, zero_smul]
  have h₁ (p : ℝ) (hp : 1 ≤ p) : a 0 + ∑ i ∈ Finset.range (L + 1),
      ((Real.smoothTransition ((L + 1 : ℝ) * p - i) : ℝ) : ℂ) • (a (i + 1) - a i) = a (L + 1) := by
    rw [Finset.sum_congr rfl fun i hi ↦ ?_, Finset.sum_range_sub, add_sub_cancel]
    have hi : (i : ℝ) + 1 ≤ L + 1 := by exact_mod_cast Finset.mem_range.1 hi
    rw [Real.smoothTransition.one_of_one_le (by nlinarith), Complex.ofReal_one, one_smul]
  refine ⟨fun p ↦ a 0 + ∑ i ∈ Finset.range (L + 1),
    ((Real.smoothTransition ((L + 1 : ℝ) * p - i) : ℝ) : ℂ) • (a (i + 1) - a i), h₀, h₁,
    fun t₀ _ ψ₀ hψ₀ v t₀' _ χ₀ hχ₀ ℓ e₀ he₀ ↦ contDiffOn_chartCotangentSymbol_add_sum_smul _ _ _
      (fun i ↦ Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const)) t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ e₀ he₀, fun p x ξ hξ ↦ ?_⟩
  -- Outside `[0, 1]` the family is `a 0` or `a (L + 1)`, the ends of the first and last segments.
  rcases le_or_gt p 0 with hp0 | hp0
  · simpa [h₀ p hp0] using ha 0 (Nat.zero_le L) 0 ⟨le_rfl, zero_le_one⟩ x ξ hξ
  rcases le_or_gt 1 p with hp1 | hp1
  · simpa [h₁ p hp1] using ha L le_rfl 1 ⟨zero_le_one, le_rfl⟩ x ξ hξ
  -- Otherwise `p` lies on the segment `[j / (L + 1), (j + 1) / (L + 1)]`.
  obtain ⟨j, hj, hjp, hpj⟩ : ∃ j < L + 1, (j : ℝ) ≤ (L + 1 : ℝ) * p ∧ (L + 1 : ℝ) * p ≤ j + 1 := by
    have hp0 : 0 ≤ (L + 1 : ℝ) * p := mul_nonneg (by positivity) hp0.le
    refine ⟨min ⌊(L + 1 : ℝ) * p⌋₊ L, Nat.lt_succ_of_le (min_le_right _ _),
      (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hp0), ?_⟩
    rcases min_cases ⌊(L + 1 : ℝ) * p⌋₊ L with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact (Nat.lt_floor_add_one _).le
    · simpa using mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ L + 1) hp1.le
  simpa only [add_sum_smoothTransition_smul_sub_eq a hj hjp hpj, Submodule.coe_add,
    Submodule.coe_smul, Pi.add_apply, Pi.smul_apply] using ha j (Nat.lt_succ_iff.1 hj) _
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ x ξ hξ

variable [CompactSpace M]

/-- **Jointly smooth homotopies from continuous ones.** On a compact manifold, let `p ↦ H p`,
`p ∈ [0, 1]`, be a family of linear maps `H p (x, ξ) : E_x → F_x` indexed by covectors, positively
homogeneous of degree `m` and bijective at every nonzero covector, whose readings
`χ(x) ψ(x) ℓ(t'ₓ (H p (x, ξ) (t⁻¹ₓ v)))` in all trivializations, read in every chart of the maximal
atlas, depend continuously on the parameter, the position and the nonzero frequency. Let `s₀` and
`s₁` be smooth positively homogeneous `Hom(E, F)`-valued symbols of degree `m` agreeing with `H 0`
and `H 1` at nonzero covectors. Then there is a family `p ↦ a p` of smooth positively homogeneous
symbols of degree `m`, indexed by all real `p`, equal to `s₀` for `p ≤ 0` and to `s₁` for `1 ≤ p`,
bijective at every nonzero covector, whose readings are jointly smooth in the parameter, the
position and the nonzero frequency. -/
theorem exists_contDiffOn_homotopy_of_continuous_homotopy
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hH : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
      ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
        chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
          (H q.1 x ξ (t₀.symm x v)))) e₀ q.2)
        (Icc 0 1 ×ˢ (e₀.target ×ˢ {η | η ≠ 0})))
    (hHh : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ (r : ℝ), 0 < r →
      H p x (r • ξ) = ((r ^ m : ℝ) : ℂ) • H p x ξ)
    (hHb : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (H p x ξ))
    {s₀ s₁ : sectionHomogeneousCotangentSymbols n V E W F m}
    (hs₀ : ∀ x ξ, ξ ≠ 0 →
      (s₀ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) x ξ =
        H 0 x ξ)
    (hs₁ : ∀ x ξ, ξ ≠ 0 →
      (s₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) x ξ =
        H 1 x ξ) :
    ∃ a : ℝ → sectionHomogeneousCotangentSymbols n V E W F m, (∀ p ≤ 0, a p = s₀) ∧
      (∀ p, 1 ≤ p → a p = s₁) ∧
      (∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
        (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
        (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
        (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
        (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
        (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
        ContDiffOn ℝ ∞ (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
          chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) *
            ℓ (t₀'.continuousLinearMapAt ℂ x ((a q.1 : (x : M) →
              (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
                x ξ (t₀.symm x v)))) e₀ q.2)
          (univ ×ˢ (e₀.target ×ˢ {η | η ≠ 0}))) ∧
      ∀ p x ξ, ξ ≠ 0 → Function.Bijective
        ((a p : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
          x ξ) := by
  -- Charts with cutoffs summing to `1`, each over the base sets of trivializations of `E`, `F`.
  obtain ⟨N, x₀, θ, hθU, hθ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one_of_mem_nhds
    (E := CoordinateSpace n) (M := M)
    (U := fun x ↦ (trivializationAt V E x).baseSet ∩ (trivializationAt W F x).baseSet)
    fun x _ ↦ inter_mem ((trivializationAt V E x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt V E x))
      ((trivializationAt W F x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt W F x))
  have hθT (i : Fin N) : (chartAt (CoordinateSpace n) (x₀ i)).symm '' tsupport (θ i) ⊆
      (trivializationAt V E (x₀ i)).baseSet ∩ (trivializationAt W F (x₀ i)).baseSet :=
    (hθU i).2
  obtain ⟨L, a, ha₀, haL, ha⟩ := exists_bijective_smul_add_smul_chain
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (x₀ i)) _ _ (fun x ↦ hθ x (mem_univ x)) hθT
    (fun i ↦ (continuousOn_chartFrameReading (IsManifold.chart_mem_maximalAtlas (x₀ i)) _ _
      (hθT i) hH).mono (prod_mono subset_rfl (prod_mono subset_rfl fun u hu ↦
        ne_zero_of_mem_unit_sphere ⟨u, hu⟩))) hHh hHb hs₀ hs₁
  rw [← ha₀, ← haL]
  exact exists_contDiffOn_homotopy_of_bijective_smul_add_smul a ha

end Smoothing

/-! ### Homotopy invariance of the index -/

section Index

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {κ ι ν μ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W}

/-- **Homotopy invariance of the index along continuous homotopies of principal symbols**
(Atiyah–Singer, (6.2)). On a compact manifold, let `p ↦ H p`, `p ∈ [0, 1]`, be a family of linear
maps `H p (x, ξ) : E_x → F_x` indexed by covectors, positively homogeneous of degree `m` and
bijective at every nonzero covector, whose readings
`χ(x) ψ(x) ℓ(t'ₓ (H p (x, ξ) (t⁻¹ₓ v)))` in all trivializations, read in every chart of the maximal
atlas, depend continuously on the parameter, the position and the nonzero frequency. No smoothness
is assumed. If classical pseudodifferential operators `P, R : Γ(E) → Γ(F)` of order `m` have
principal symbols `H 0` and `H 1` at nonzero covectors, then their extensions to
`H^s(M; E) → H^{s - m}(M; F)` have the same index. -/
theorem index_sectionChartSobolevExtension_eq_of_continuous_homotopy
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hH : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
      ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
        chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
          (H q.1 x ξ (t₀.symm x v)))) e₀ q.2)
        (Icc 0 1 ×ˢ (e₀.target ×ˢ {η | η ≠ 0})))
    (hHh : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ (r : ℝ), 0 < r →
      H p x (r • ξ) = ((r ^ m : ℝ) : ℂ) • H p x ξ)
    (hHb : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (H p x ξ))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hPH : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol m P x ξ = H 0 x ξ)
    (hRH : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol m R x ξ = H 1 x ξ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s (s - m)).index := by
  -- A jointly smooth elliptic homotopy between the principal symbols of `P` and `R`.
  obtain ⟨a, ha₀, ha₁, ha, hab⟩ := exists_contDiffOn_homotopy_of_continuous_homotopy hH hHh hHb
    (s₀ := ⟨_, sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (P := P)⟩)
    (s₁ := ⟨_, sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (P := R)⟩)
    hPH hRH
  exact index_sectionChartSobolevExtension_eq_of_contDiffOn_homotopy ha isPreconnected_univ
    (fun p _ ↦ hab p) hP hR (mem_univ 0) (mem_univ 1) (by rw [ha₀ 0 le_rfl])
    (by rw [ha₁ 1 le_rfl]) hψ hρψ hφ hχφ s

end Index

end TauCeti
