/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Family
import TauCeti.Algebra.Order.Floor.UniformMesh
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Approximation
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath

/-!
# Jointly smooth homotopies of elliptic symbols on bundles

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres. Consider a homotopy `p ↦ H p`, `p ∈ [0, 1]`, of families of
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
together. In charts `cᵢ` with cutoffs `θᵢ` whose pullbacks add up to `1`, each over the base sets of
trivializations of `E` and `F`, its readings at unit frequencies over the supports of the `θᵢ` stay
within any prescribed `εᵢ > 0` of those of `H p` for `p ∈ [0, 1]`. In particular `p ↦ a p` is
continuous in every seminorm of homogeneous symbols
(`Bundle.Trivialization.continuous_chartHomogeneousSymbol_of_contDiffOn`). This is the bundle
counterpart of `TauCeti.HomogeneousSymbol.exists_contDiffOn_isElliptic_homotopy` on `ℝⁿ`. Jointly
smooth homotopies are what the homotopy invariance theorems for the index and the equivariant
index take (`TauCeti.index_sectionChartSobolevExtension_eq_of_contDiffOn_homotopy`,
`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_contDiffOn_homotopy`); in the equivariant case
every intermediate symbol must be the principal symbol of an equivariant operator, so it must be
smooth.

## The argument

Read in the charts `cᵢ` and the frames, `H p` is a continuous matrix-valued function of the
parameter, the position and the frequency. By compactness of the parameters `p ∈ [0, 1]`, the
positions in the support of `θᵢ` and the unit frequencies, there is a margin `δᵢ > 0` such that
every matrix within `δᵢ` of a reading of some `H p` there is invertible. Put `εᵢ' = min δᵢ εᵢ`,
and take a step `1 / (L + 1)` over which the readings move by less than `εᵢ' / 2`.

At each node `qₖ = k / (L + 1)` with `0 < k ≤ L`, the readings of `H qₖ` at unit frequencies are
approximated within `εᵢ' / 2` by those of the principal symbol `aₖ` of a classical operator
(`TauCeti.exists_mem_forall_dist_chartFrameReading_lt`); put `a₀ = s₀` and `a_{L+1} = s₁`.
Consecutive symbols `aₖ` and `aₖ₊₁` then have readings within `εᵢ'` of those of `H p` for every
`p ∈ [qₖ, qₖ₊₁]`, so the straight line between them is elliptic
(`TauCeti.bijective_smul_add_smul_of_dist_lt`) and stays within `εᵢ` of `H p`. With the smooth
transition `λ` from `0` on `(-∞, 0]` to `1` on `[1, ∞)` (`Real.smoothTransition`),

`a p = a₀ + ∑_{k ≤ L} λ((L + 1) p - k) (aₖ₊₁ - aₖ)`

runs along these straight lines, from `aₖ` at `qₖ` to `aₖ₊₁` at `qₖ₊₁`, and is `a₀` for `p ≤ 0`
and `a_{L+1}` for `1 ≤ p` (`TauCeti.add_sum_smoothTransition_smul_sub_of_mem_Icc`). As a finite
combination of fixed smooth symbols with coefficients smooth in `p`, it has jointly smooth
readings.

## Main results

* `TauCeti.exists_contDiffOn_homotopy_of_continuous_homotopy`: smooth ends of a continuous
  homotopy of elliptic symbols are joined by a jointly smooth homotopy of elliptic symbols, as
  close to the continuous one as required.
* `TauCeti.exists_forall_dist_chartFrameReading_lt_isInvertible`: the readings of a continuous
  homotopy of elliptic families at unit frequencies have a uniform margin of invertibility.
* `TauCeti.exists_contDiffOn_sectionClassicalPrincipalSymbol_path`: classical operators
  `B 0, …, B (L + 1)` of order `m` are joined by a path of operators running along the segments
  between consecutive ones, a finite combination of fixed classical operators with smooth
  coefficients, whose principal symbols have jointly smooth readings.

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
theorem continuousOn_chartFrameReading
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
    ((t.open_baseSet.inter t'.open_baseSet).mem_nhdsSet.2 hθT)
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
theorem exists_forall_dist_chartFrameReading_lt_isInvertible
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
theorem exists_forall_dist_chartFrameReading_lt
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
smooth homogeneous symbols `s₀` and `s₁` at nonzero covectors. For all `εᵢ > 0` there are smooth
homogeneous symbols `a 0 = s₀, a 1, …, a (L + 1) = s₁` such that the straight line between any two
consecutive ones is bijective at every nonzero covector. Moreover the readings of `a j` and
`a (j + 1)` at unit frequencies over the supports of the `θᵢ` are within `εᵢ` of those of `H p`
whenever `(L + 1) p ∈ [j, j + 1]`. -/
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
    (hs₀ : ∀ x ξ, ξ ≠ 0 → s₀.val x ξ = H 0 x ξ) (hs₁ : ∀ x ξ, ξ ≠ 0 → s₁.val x ξ = H 1 x ξ)
    {ε : Fin N → ℝ} (hε : ∀ i, 0 < ε i) :
    ∃ (L : ℕ) (a : ℕ → sectionHomogeneousCotangentSymbols n V E W F m), a 0 = s₀ ∧
      a (L + 1) = s₁ ∧ (∀ j ≤ L, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 →
        Function.Bijective (((1 - τ : ℝ) : ℂ) • (a j).val x ξ + (τ : ℂ) • (a (j + 1)).val x ξ)) ∧
      ∀ j ≤ L, ∀ p ∈ Icc (0 : ℝ) 1, (L + 1 : ℝ) * p ∈ Icc (j : ℝ) (j + 1) → ∀ i,
        ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
          dist (chartFrameReading (T i) (T' i) (c i) (a j) (y, u))
              (chartFrameReading (T i) (T' i) (c i) (H p) (y, u)) < ε i ∧
            dist (chartFrameReading (T i) (T' i) (c i) (a (j + 1)) (y, u))
              (chartFrameReading (T i) (T' i) (c i) (H p) (y, u)) < ε i := by
  -- A margin of invertibility `δᵢ`, a step `1 / (L + 1)` over which the readings of `H` move by
  -- less than `εᵢ' / 2` for `εᵢ' = min δᵢ εᵢ`, and symbols `a k` within `εᵢ' / 2` of
  -- `H (k / (L + 1))`.
  choose δ hδ hδinv using fun i ↦ exists_forall_dist_chartFrameReading_lt_isInvertible (hc i)
    (T i) (T' i) (hθT i) (hHc i) hHb
  have hε' (i : Fin N) : 0 < min (δ i) (ε i) := lt_min (hδ i) (hε i)
  choose η hη hηH using fun i ↦ exists_forall_dist_chartFrameReading_lt (T i) (T' i) (hHc i)
    (half_pos (hε' i))
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ i, 1 / (L + 1 : ℝ) < η i :=
    (Filter.eventually_all.2 fun i ↦
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (hη i))).exists
  obtain ⟨a, ha₀, haL, ha⟩ := exists_forall_dist_chartFrameReading_lt_nodes hc T T' hθ hθT hHc
    hHh hs₀ hs₁ L fun i ↦ half_pos (hε' i)
  -- The readings of `a k` are within `εᵢ'` of those of `H p` when `p` is within one step of the
  -- node `k / (L + 1)`.
  have hclose {k : ℕ} (hk : k ≤ L + 1) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
      (hkp : |(k / (L + 1) : ℝ) - p| ≤ 1 / (L + 1)) (i : Fin N) {y : CoordinateSpace n}
      (hy : y ∈ tsupport (θ i)) {u : CoordinateSpace n} (hu : ‖u‖ = 1) :
      dist (chartFrameReading (T i) (T' i) (c i) (a k) (y, u))
        (chartFrameReading (T i) (T' i) (c i) (H p) (y, u)) < min (δ i) (ε i) := by
    have hq : (k / (L + 1) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hk)⟩
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (ha k hk i y hy u hu)
      (hηH i _ hq p hp (hkp.trans_lt (hL i)) y hy u hu)).trans_eq (add_halves _))
  -- On the segment `(L + 1) p ∈ [j, j + 1]`, `p` is within one step of the nodes `j / (L + 1)` and
  -- `(j + 1) / (L + 1)`.
  have hnode {j : ℕ} {p : ℝ} (hjp : (L + 1 : ℝ) * p ∈ Icc (j : ℝ) (j + 1)) :
      |(j / (L + 1) : ℝ) - p| ≤ 1 / (L + 1) ∧
        |((j + 1 : ℕ) / (L + 1) : ℝ) - p| ≤ 1 / (L + 1) := by
    push_cast
    exact abs_div_sub_le_one_div_of_mul_mem_Icc (by positivity) hjp
  refine ⟨L, a, ha₀, haL, fun j hj τ hτ x ξ hξ ↦ ?_, fun j hj p hp hjp i y hy u hu ↦
    ⟨(hclose (hj.trans (Nat.le_succ L)) hp (hnode hjp).1 i hy hu).trans_le (min_le_right _ _),
      (hclose (Nat.succ_le_succ hj) hp (hnode hjp).2 i hy hu).trans_le (min_le_right _ _)⟩⟩
  -- Consecutive symbols are within `δᵢ` of the common `H ((j + 1) / (L + 1))`.
  have hq : ((j + 1 : ℕ) / (L + 1) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_le_succ hj)⟩
  have hjq : (L + 1 : ℝ) * ((j + 1 : ℕ) / (L + 1)) ∈ Icc (j : ℝ) (j + 1) := by
    rw [mul_div_cancel₀ _ (by positivity)]
    push_cast
    exact ⟨by linarith, le_rfl⟩
  exact bijective_smul_add_smul_of_dist_lt hc T T' hθ hθT (hδinv · _ hq)
    (fun x ξ r hr ↦
      apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols (a j).property x ξ hr)
    (fun x ξ r hr ↦
      apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols (a (j + 1)).property x ξ hr)
    (fun i y hy u hu ↦ (hclose (hj.trans (Nat.le_succ L)) hq (hnode hjq).1 i hy hu).trans_le
      (min_le_left _ _))
    (fun i y hy u hu ↦ (hclose (Nat.succ_le_succ hj) hq (hnode hjq).2 i hy hu).trans_le
      (min_le_left _ _)) hτ x hξ

omit [NormedSpace ℂ V] [VectorBundle ℂ V E] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [∀ x, Module ℝ (F x)]
  [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **Smooth interpolation along a chain of elliptic segments.** Let `a 0, …, a (L + 1)` be smooth
homogeneous symbols such that the straight line between any two consecutive ones is bijective at
every nonzero covector. With the smooth transition `λ` from `0` on `(-∞, 0]` to `1` on `[1, ∞)`,
the family `p ↦ a 0 + ∑_{i ≤ L} λ((L + 1) p - i) (a (i + 1) - a i)` runs along these straight
lines: for `p ∈ [0, 1]` it is a point `(1 - τ) a j + τ a (j + 1)` of the line with
`(L + 1) p ∈ [j, j + 1]`. It joins `a 0` to `a (L + 1)`, its readings are jointly smooth, and it is
bijective at nonzero covectors. -/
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
      (∀ p x ξ, ξ ≠ 0 → Function.Bijective ((b p).val x ξ)) ∧
      ∀ p ∈ Icc (0 : ℝ) 1, ∃ j ≤ L, (L + 1 : ℝ) * p ∈ Icc (j : ℝ) (j + 1) ∧
        ∃ τ ∈ Icc (0 : ℝ) 1, b p = ((1 - τ : ℝ) : ℂ) • a j + (τ : ℂ) • a (j + 1) := by
  set b : ℝ → sectionHomogeneousCotangentSymbols n V E W F m := fun p ↦ a 0 +
    ∑ i ∈ Finset.range (L + 1),
      ((stageTime (L + 1) i p : ℝ) : ℂ) • (a (i + 1) - a i) with hb
  -- The family is `a 0` below `p = 0`, `a (L + 1)` above `p = 1`, and every value is a point of
  -- the straight line from some `a j` to `a (j + 1)`.
  obtain ⟨h₀, h₁, hseg⟩ := add_sum_stageTime_smul_sub_spec (R := ℂ) a (L := L) (b := b)
    fun p ↦ by simp only [hb, Complex.coe_algebraMap]
  simp only [Complex.coe_algebraMap] at hseg
  refine ⟨b, h₀, h₁, fun t₀ _ ψ₀ hψ₀ v t₀' _ χ₀ hχ₀ ℓ e₀ he₀ ↦
    contDiffOn_chartCotangentSymbol_add_sum_smul _ _ _
      (fun i ↦ contDiff_stageTime _ _) t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ e₀ he₀,
    fun p x ξ hξ ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨j, hj, -, τ, hτ, hbp⟩ := hseg p
    simpa only [hbp, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply] using
      ha j hj τ hτ x ξ hξ
  · obtain ⟨j, hj, hjp, h⟩ := hseg p
    exact ⟨j, hj, hjp hp, h⟩

/-- **Jointly smooth homotopies from continuous ones.** Let `p ↦ H p`, `p ∈ [0, 1]`, be a family of
linear maps `H p (x, ξ) : E_x → F_x` indexed by covectors, positively homogeneous of degree `m` and
bijective at every nonzero covector, whose readings `χ(x) ψ(x) ℓ(t'ₓ (H p (x, ξ) (t⁻¹ₓ v)))` in all
trivializations, read in every chart of the maximal atlas, depend continuously on the parameter,
the position and the nonzero frequency. Let `s₀` and `s₁` be smooth positively homogeneous
`Hom(E, F)`-valued symbols of degree `m` agreeing with `H 0` and `H 1` at nonzero covectors. Fix
charts `cᵢ` with cutoffs `θᵢ` whose pullbacks add up to `1`, each over the base sets of
trivializations `Tᵢ` of `E` and `T'ᵢ` of `F` (on a compact manifold they exist by
`IsCompact.exists_sum_cutoffPullback_eq_one_of_mem_nhds`), and precisions `εᵢ > 0`. Then there is a
family `p ↦ a p` of smooth positively homogeneous symbols of degree `m`, indexed by all real `p`,
equal to `s₀` for `p ≤ 0` and to `s₁` for `1 ≤ p`, bijective at every nonzero covector, whose
readings are jointly smooth in the parameter, the position and the nonzero frequency. For
`p ∈ [0, 1]` its readings in `cᵢ`, `Tᵢ`, `T'ᵢ` at unit frequencies over the support of `θᵢ` are
within `εᵢ` of those of `H p`. -/
theorem exists_contDiffOn_homotopy_of_continuous_homotopy {N : ℕ}
    {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    (T : Fin N → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
    (T' : Fin N → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet)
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
        H 1 x ξ)
    {ε : Fin N → ℝ} (hε : ∀ i, 0 < ε i) :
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
      (∀ p x ξ, ξ ≠ 0 → Function.Bijective
        ((a p : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
          x ξ)) ∧
      ∀ p ∈ Icc (0 : ℝ) 1, ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
        dist (chartFrameReading (T i) (T' i) (c i) (a p) (y, u))
          (chartFrameReading (T i) (T' i) (c i) (H p) (y, u)) < ε i := by
  obtain ⟨L, a, ha₀, haL, ha, haH⟩ := exists_bijective_smul_add_smul_chain hc T T' hθ hθT
    (fun i ↦ (continuousOn_chartFrameReading (hc i) _ _ (hθT i) hH).mono (prod_mono subset_rfl
      (prod_mono subset_rfl fun u hu ↦ ne_zero_of_mem_unit_sphere ⟨u, hu⟩))) hHh hHb hs₀ hs₁ hε
  obtain ⟨b, hb₀, hb₁, hbc, hbb, hbH⟩ := exists_contDiffOn_homotopy_of_bijective_smul_add_smul a ha
  refine ⟨b, fun p hp ↦ (hb₀ p hp).trans ha₀, fun p hp ↦ (hb₁ p hp).trans haL, hbc, hbb,
    fun p hp i y hy u hu ↦ ?_⟩
  -- `b p` lies on the straight line between two symbols within `εᵢ` of `H p`, hence so does it.
  obtain ⟨j, hj, hjp, τ, hτ, hbp⟩ := hbH p hp
  obtain ⟨h₁, h₂⟩ := haH j hj p hp hjp i y hy u hu
  have hconv : ((1 - τ : ℝ) : ℂ) • chartFrameReading (T i) (T' i) (c i) (a j) (y, u) +
      (τ : ℂ) • chartFrameReading (T i) (T' i) (c i) (a (j + 1)) (y, u) ∈
        ball (chartFrameReading (T i) (T' i) (c i) (H p) (y, u)) (ε i) := by
    rw [Complex.coe_smul, Complex.coe_smul]
    exact convex_ball _ _ (mem_ball.2 h₁) (mem_ball.2 h₂) (sub_nonneg.2 hτ.2) hτ.1
      (sub_add_cancel 1 τ)
  rw [← mem_ball, hbp]
  simpa only [chartFrameReading_apply, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, map_add, map_smul] using hconv

/-- **A smooth path through finitely many operators.** For classical pseudodifferential operators
`B 0, …, B (L + 1)` of order `m` there is a path `p ↦ Q p`, equal to `B 0` for `p ≤ 0` and to
`B (L + 1)` for `1 ≤ p`, whose values are points `(1 - τ) B j + τ B (j + 1)` of the segments between
consecutive operators, with `(L + 1) p ∈ [j, j + 1]` when `p ∈ [0, 1]`. The readings of the
principal symbols of `Q p` are jointly smooth, and `Q p` is a finite combination of fixed classical
operators of order `m` with smooth coefficients. -/
theorem exists_contDiffOn_sectionClassicalPrincipalSymbol_path (L : ℕ) {B : ℕ →
      (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)}
    (hB : ∀ k, B k ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : ℝ → (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      (∀ p ≤ 0, Q p = B 0) ∧ (∀ p, 1 ≤ p → Q p = B (L + 1)) ∧
      (∀ p, ∃ j ≤ L, (p ∈ Icc (0 : ℝ) 1 → (L + 1 : ℝ) * p ∈ Icc (j : ℝ) (j + 1)) ∧
        ∃ τ ∈ Icc (0 : ℝ) 1, Q p = ((1 - τ : ℝ) : ℂ) • B j + (τ : ℂ) • B (j + 1)) ∧
      (∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
        (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
        (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
        (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
        (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
        (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
        ContDiffOn ℝ ∞ (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
          chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) *
            ℓ (t₀'.continuousLinearMapAt ℂ x
              (sectionClassicalPrincipalSymbol m (Q q.1) x ξ (t₀.symm x v)))) e₀ q.2)
          (univ ×ˢ (e₀.target ×ˢ {η | η ≠ 0}))) ∧
      ∃ (N : ℕ) (w : Fin N → ℝ → ℝ) (A : Fin N →
          (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)),
        (∀ k, ContDiff ℝ ∞ (w k)) ∧ (∀ k, A k ∈ sectionClassicalPseudodifferentialOperators m) ∧
          ∀ p, Q p = ∑ k, ((w k p : ℝ) : ℂ) • A k := by
  set f : ℕ → ℝ → ℝ := stageTime (L + 1)
  have hf (i : ℕ) : ContDiff ℝ ∞ (f i) := contDiff_stageTime _ _
  have hBs (i : ℕ) : B (i + 1) - B i ∈ sectionClassicalPseudodifferentialOperators m :=
    sub_mem (hB _) (hB _)
  set Q := fun p ↦ B 0 + ∑ i ∈ Finset.range (L + 1), ((f i p : ℝ) : ℂ) • (B (i + 1) - B i) with hQ
  obtain ⟨h₀, h₁, hseg⟩ := add_sum_stageTime_smul_sub_spec (R := ℂ) B (L := L)
    (b := Q) fun p ↦ by simp only [hQ, f, Complex.coe_algebraMap]
  simp only [Complex.coe_algebraMap] at hseg
  refine ⟨Q, h₀, h₁, hseg, fun t₀ _ ψ₀ hψ₀ v t₀' _ χ₀ hχ₀ ℓ e₀ he₀ ↦ ?_,
    L + 2, Fin.cons (fun _ ↦ 1) fun i ↦ f i, Fin.cons (B 0) fun i ↦ B (i + 1) - B i,
    Fin.cases contDiff_const fun i ↦ hf i, Fin.cases (hB 0) fun i ↦ hBs i, fun p ↦ ?_⟩
  · -- The principal symbol of `Q p` is the same combination of the principal symbols.
    refine (contDiffOn_chartCotangentSymbol_add_sum_smul (Finset.range (L + 1))
      ⟨sectionClassicalPrincipalSymbol m (B 0),
        sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols⟩
      (fun i ↦ ⟨sectionClassicalPrincipalSymbol m (B (i + 1) - B i),
        sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols⟩)
      hf t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ e₀ he₀).congr fun q _ ↦ ?_
    have hsmul (i : ℕ) := Submodule.smul_mem (sectionClassicalPseudodifferentialOperators m)
      ((f i q.1 : ℝ) : ℂ) (hBs i)
    simp only [Q, chartCotangentSymbol_apply, Submodule.coe_add, Submodule.coe_sum,
      Submodule.coe_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      sectionClassicalPrincipalSymbol_add (hB 0) (Submodule.sum_mem _ fun i _ ↦ hsmul i),
      sectionClassicalPrincipalSymbol_sum _ fun i _ ↦ hsmul i,
      sectionClassicalPrincipalSymbol_smul]
  · simp only [Q, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Complex.ofReal_one, one_smul,
      Finset.sum_range]

end Smoothing

end TauCeti
