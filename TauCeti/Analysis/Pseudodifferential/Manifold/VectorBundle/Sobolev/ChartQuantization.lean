/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Evaluation
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.Map

/-!
# Chart quantizations of matrix-valued symbols on the Sobolev scale of a vector bundle

Let `M` be a manifold modelled on `ℝⁿ`, and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres `V`, `W`, whose Sobolev spaces `H^r(M; E)` and `H^r(M; F)` are read
through finitely many charts, cutoffs, trivializations and bases `(b_k)` of `V` and `(b'_l)` of
`W` (`TauCeti.sectionChartSobolevSpace`). Let `c` be a chart of the maximal atlas with cutoffs
`φ₀`, `ψ₀` in its target, `t₀`, `t₀'` trivializations of `E` and `F` with smooth functions `ρ₀`,
`χ₀` supported in their base sets, and `a` a symbol of order `m` with values in `V →L[ℂ] W` and
compact spatial support.

Write `a_{lk} = b'_l* ∘ a ∘ b_k` for the scalar entries of `a` (`TauCeti.Symbol.entryMap`). The
operator

`u ↦ ∑ₖ ∑ₗ ((φ₀ · Op(a_{lk}) (ψ₀ · (ρ₀ b_k*(t₀ u) ∘ c⁻¹))) ∘ c) · χ₀ t₀'⁻¹ b'_l`

extends to a continuous linear map `H^r(M; E) → H^{r - m}(M; F)` for every real `r`
(`TauCeti.sectionChartSobolevQuantization`): it is assembled from the readings of `H^r(M; E)` in
the chart and the frame (`TauCeti.sectionChartSobolevReading`), the scalar operators
`Op(a_{lk}) : H^r(ℝⁿ) → H^{r - m}(ℝⁿ)` (`TauCeti.Symbol.quantizeSobolev`) and the pullbacks
along the cut-off frame sections of `F` (`TauCeti.sectionChartSobolevPullback`). For a classical
symbol, and `ρ₀ = 1`, `χ₀ = 1` near the preimages of the supports of `ψ₀` and `φ₀`, it extends the
chart quantization `s ↦ t₀'⁻¹ (φ₀ · Op(a) (ψ₀ · t₀(s ∘ c⁻¹))) ∘ c` of smooth sections
(`OpenPartialHomeomorph.sectionChartQuantization`), so it does not depend on the bases nor on `ρ₀`
and `χ₀` (`TauCeti.sectionChartSobolevQuantization_toSymbol_toSectionChartSobolevSpace`).

Unlike the extension of a classical pseudodifferential operator
(`TauCeti.sectionChartSobolevExtension`), this applies to every symbol with compact spatial
support, and its norm is controlled by finitely many seminorms of the symbol. So it is bounded
uniformly for symbols with uniformly bounded seminorms
(`TauCeti.exists_forall_norm_sectionChartSobolevQuantization_le`), depends continuously on the
symbol (`TauCeti.continuousOn_sectionChartSobolevQuantization`), and in particular on a
parameter-dependent symbol, viewed as a symbol of any larger order
(`TauCeti.continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization_toSymbol`).
These are the bounds through which a resolvent parametrix built from parameter-dependent symbols in
charts acts on the Sobolev scale of a bundle, uniformly in the spectral parameter. This is the
bundle version of the chart quantization `TauCeti.chartSobolevQuantization` for functions.

## Main definitions

* `TauCeti.sectionChartSobolevQuantization`: the chart quantization
  `H^r(M; E) → H^{r - m}(M; F)` of a symbol with values in `V →L[ℂ] W`.

## Main results

* `TauCeti.sectionChartSobolevQuantization_toSectionChartSobolevSpace`: its values on smooth
  sections.
* `TauCeti.sectionChartSobolevQuantization_toSymbol_toSectionChartSobolevSpace`: for a classical
  symbol it extends the chart quantization of smooth sections.
* `TauCeti.sectionChartSobolevQuantization_sub`: it is additive in the symbol.
* `TauCeti.sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization`: raising the order
  of the symbol is following the quantization by an inclusion of Sobolev spaces.
* `TauCeti.exists_forall_norm_sectionChartSobolevQuantization_le`,
  `TauCeti.continuousOn_sectionChartSobolevQuantization`,
  `TauCeti.continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization_toSymbol`:
  uniform bounds and continuity in the symbol.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §4 (pseudodifferential operators on manifolds and vector bundles, through charts and
  local frames) and §7 (Sobolev spaces).
* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
-/

public section

noncomputable section

open Bundle Finset Set TopologicalSpace OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (t : ι → Trivialization V (π V E))
  [∀ i, MemTrivializationAtlas (t i)] (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet) (b : Module.Basis κ ℂ V)
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)) (t' : ν → Trivialization W (π W F))
  [∀ j, MemTrivializationAtlas (t' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) (b' : Module.Basis μ ℂ W)
  {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ₀ ψ₀ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (t₀ : Trivialization V (π V E))
  [MemTrivializationAtlas t₀] (ρ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ₀ : tsupport ρ₀ ⊆ t₀.baseSet) (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
  (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet) {m : ℝ}

/-- The **chart quantization on the Sobolev scale of bundles** of a symbol `a` of order `m` with
values in `V →L[ℂ] W` and compact spatial support, in the chart `c` and the frames `t₀` of `E` and
`t₀'` of `F`: the continuous linear map `H^r(M; E) → H^{r - m}(M; F)` that reads the frame
coefficients `ρ₀ b_k*(t₀ u)` in the chart through the cutoff `ψ₀`
(`TauCeti.sectionChartSobolevReading`), applies the scalar operators
`Op(b'_l* ∘ a ∘ b_k) : H^r(ℝⁿ) → H^{r - m}(ℝⁿ)` (`TauCeti.Symbol.quantizeSobolev`), pulls back
through the cutoff `φ₀` along the cut-off frame sections `χ₀ t₀'⁻¹ b'_l`
(`TauCeti.sectionChartSobolevPullback`) and adds up. On smooth sections it is given by
`TauCeti.sectionChartSobolevQuantization_toSectionChartSobolevSpace`. -/
def sectionChartSobolevQuantization (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport)
    (r : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' (r - m) :=
  ∑ k, ∑ l, sectionChartSobolevPullback he' φ t' χ hχ b' hc φ₀
      (t₀'.cutoffFrameSection χ₀ hχ₀ (b' l)) (r - m) ∘L
    (a.map (Symbol.entryMap (b'.coord l).toContinuousLinearMap (b k))).quantizeSobolev
      (ha.map _) r ∘L
    sectionChartSobolevReading he ψ t ρ hρ b hc ψ₀ t₀ ρ₀ hρ₀ (b.coord k).toContinuousLinearMap r

/-- The chart quantization on the Sobolev scale of bundles is the sum over the entries of the
symbol of the reading of a frame coefficient, the scalar operator of the entry and the pullback
along a cut-off frame section. -/
theorem sectionChartSobolevQuantization_def (a : Symbol n V W m)
    (ha : a.HasCompactSpatialSupport) (r : ℝ) :
    sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc φ₀ ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀ hχ₀
        a ha r =
      ∑ k, ∑ l, sectionChartSobolevPullback he' φ t' χ hχ b' hc φ₀
          (t₀'.cutoffFrameSection χ₀ hχ₀ (b' l)) (r - m) ∘L
        (a.map (Symbol.entryMap (b'.coord l).toContinuousLinearMap (b k))).quantizeSobolev
          (ha.map _) r ∘L
        sectionChartSobolevReading he ψ t ρ hρ b hc ψ₀ t₀ ρ₀ hρ₀
          (b.coord k).toContinuousLinearMap r :=
  (rfl)

/-- The chart quantization on the Sobolev scale of bundles is additive in the symbol, so it takes
differences of symbols to differences of operators. -/
theorem sectionChartSobolevQuantization_sub (a a' : Symbol n V W m)
    (ha : a.HasCompactSpatialSupport) (ha' : a'.HasCompactSpatialSupport)
    (haa' : (a - a').HasCompactSpatialSupport) (r : ℝ) :
    sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc φ₀ ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀ hχ₀
        (a - a') haa' r =
      sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc φ₀ ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀ hχ₀
          a ha r -
        sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc φ₀ ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀
          hχ₀ a' ha' r := by
  have h (Φ : (V →L[ℂ] W) →L[ℝ] (ℂ →L[ℂ] ℂ)) :
      ((a - a').map Φ).quantizeSobolev (haa'.map Φ) r =
        (a.map Φ).quantizeSobolev (ha.map Φ) r - (a'.map Φ).quantizeSobolev (ha'.map Φ) r := by
    simp only [Symbol.map_sub]
    exact Symbol.quantizeSobolev_sub (ha.map Φ) (ha'.map Φ) _ r
  simp only [sectionChartSobolevQuantization_def, h, ← Finset.sum_sub_distrib,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]

/-- The operator norm of the chart quantization on the Sobolev scale of bundles is at most the sum
over the entries of the symbol of the norms of the readings, of the scalar operators and of the
pullbacks. -/
theorem norm_sectionChartSobolevQuantization_le (a : Symbol n V W m)
    (ha : a.HasCompactSpatialSupport) (r : ℝ) :
    ‖sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc φ₀ ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀ hχ₀
        a ha r‖ ≤
      ∑ k, ∑ l, ‖sectionChartSobolevPullback he' φ t' χ hχ b' hc φ₀
          (t₀'.cutoffFrameSection χ₀ hχ₀ (b' l)) (r - m)‖ *
        ‖(a.map (Symbol.entryMap (b'.coord l).toContinuousLinearMap (b k))).quantizeSobolev
          (ha.map _) r‖ *
        ‖sectionChartSobolevReading he ψ t ρ hρ b hc ψ₀ t₀ ρ₀ hρ₀
          (b.coord k).toContinuousLinearMap r‖ := by
  rw [sectionChartSobolevQuantization_def]
  refine (norm_sum_le (E := sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' (r - m)) univ _).trans
    (Finset.sum_le_sum fun k _ ↦ (norm_sum_le (E := sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' (r - m)) univ _).trans
        (Finset.sum_le_sum fun l _ ↦ ?_))
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)).trans_eq (mul_assoc _ _ _).symm

/-- **Uniform bounds.** If symbols `a(z)` with values in `V →L[ℂ] W` all vanish at the positions
outside a compact set `K` and each of their seminorms on `K` is bounded uniformly in `z ∈ s`, then
their chart quantizations on the Sobolev scale of bundles are bounded uniformly in `z ∈ s`. -/
theorem exists_forall_norm_sectionChartSobolevQuantization_le {α : Type*}
    {a : α → Symbol n V W m} (ha : ∀ z, (a z).HasCompactSpatialSupport) {s : Set α}
    (K : Compacts (CoordinateSpace n))
    (haK : ∀ z ∈ s, ∀ x ∉ K, ∀ ξ, (a z).coefficient (x, ξ) = 0)
    (hab : ∀ β, BddAbove ((fun z ↦ Symbol.seminorm K β [] (a z)) '' s)) (r : ℝ) :
    ∃ C, ∀ z ∈ s, ‖sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc φ₀ ψ₀ t₀ ρ₀
      hρ₀ t₀' χ₀ hχ₀ (a z) (ha z) r‖ ≤ C := by
  obtain ⟨T, C, hC, hop⟩ :=
    Symbol.exists_norm_quantizeSobolev_le_sum_seminorm (V := ℂ) (W := ℂ) (m := m) K r
  choose B hB using hab
  -- The scalar operator of the entry `b'_l* ∘ a(z) ∘ b_k` is bounded by
  -- `C ∑ᵦ ‖b'_l*‖ ‖b_k‖ Bᵦ`, uniformly in `z`.
  have hentry (k : κ) (l : μ) (z : α) (hz : z ∈ s) :
      ‖((a z).map (Symbol.entryMap (b'.coord l).toContinuousLinearMap (b k))).quantizeSobolev
          ((ha z).map _) r‖ ≤
        C * ∑ β ∈ T, ‖(b'.coord l).toContinuousLinearMap‖ * ‖b k‖ * B β := by
    refine (hop _ _ fun x hx ξ ↦ by rw [Symbol.coefficient_map, haK z hz x hx ξ, map_zero]).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦ ?_) hC)
    exact (Symbol.seminorm_map_le (by positivity) (Symbol.norm_entryMap_apply_le _ _) K β []
      _).trans (mul_le_mul_of_nonneg_left (hB β ⟨z, hz, rfl⟩) (by positivity))
  refine ⟨∑ k, ∑ l, ‖sectionChartSobolevPullback he' φ t' χ hχ b' hc φ₀
      (t₀'.cutoffFrameSection χ₀ hχ₀ (b' l)) (r - m)‖ *
    (C * ∑ β ∈ T, ‖(b'.coord l).toContinuousLinearMap‖ * ‖b k‖ * B β) *
    ‖sectionChartSobolevReading he ψ t ρ hρ b hc ψ₀ t₀ ρ₀ hρ₀
      (b.coord k).toContinuousLinearMap r‖, fun z hz ↦
    (norm_sectionChartSobolevQuantization_le he ψ t ρ hρ b he' φ t' χ hχ b' hc φ₀ ψ₀ t₀ ρ₀ hρ₀ t₀'
      χ₀ hχ₀ _ _ r).trans (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_)⟩
  gcongr
  exact hentry k l z hz

/-- **Continuity in the symbol.** If symbols `a(z)` with values in `V →L[ℂ] W`, vanishing at the
positions outside a fixed compact set `K`, depend continuously on `z ∈ s`, then so do their chart
quantizations `H^r(M; E) → H^{r - m}(M; F)` on the Sobolev scale of bundles, in operator norm. -/
theorem continuousOn_sectionChartSobolevQuantization {X : Type*} [TopologicalSpace X]
    {a : X → Symbol n V W m} (ha : ∀ z, (a z).HasCompactSpatialSupport) {s : Set X}
    (hcont : ContinuousOn a s) (K : Compacts (CoordinateSpace n))
    (haK : ∀ z ∈ s, ∀ x ∉ K, ∀ ξ, (a z).coefficient (x, ξ) = 0) (r : ℝ) :
    ContinuousOn (fun z ↦ sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc φ₀ ψ₀
      t₀ ρ₀ hρ₀ t₀' χ₀ hχ₀ (a z) (ha z) r) s := by
  -- The scalar operator of each entry `Φ (a z)` is continuous in `z ∈ s`.
  have hentry (Φ : (V →L[ℂ] W) →L[ℝ] (ℂ →L[ℂ] ℂ)) :
      ContinuousOn (fun z ↦ ((a z).map Φ).quantizeSobolev ((ha z).map Φ) r) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Symbol.continuous_quantizeSobolev (a := fun z : s ↦ (a z).map Φ)
      ((Symbol.continuous_map Φ).comp (continuousOn_iff_continuous_domRestrict.1 hcont))
      (fun z x hx ξ ↦ by rw [Symbol.coefficient_map, haK z z.property x hx ξ, map_zero]) r
  simp only [sectionChartSobolevQuantization_def]
  exact continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun l _ ↦
    continuousOn_const.clm_comp ((hentry _).clm_comp continuousOn_const)

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

variable {ψ} in
/-- On smooth sections, the chart quantization on the Sobolev scale of bundles is
`u ↦ ∑ₖ ∑ₗ ((φ₀ · Op(b'_l* ∘ a ∘ b_k) (ψ₀ · (ρ₀ b_k*(t₀ u) ∘ c⁻¹))) ∘ c) · χ₀ t₀'⁻¹ b'_l`, when the
data defining `H^r(M; E)` form a chart partition. -/
@[simp]
theorem sectionChartSobolevQuantization_toSectionChartSobolevSpace
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (a : Symbol n V W m)
    (ha : a.HasCompactSpatialSupport) (r : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc φ₀ ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀ hχ₀
        a ha r (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' (r - m) (∑ k, ∑ l,
        c.complexCutoffPullback hc φ₀ (ContMDiffMap.ofContDiff
          (quantizeSchwartzValue
            (a.map (Symbol.entryMap (b'.coord l).toContinuousLinearMap (b k))).coefficient
            (c.cutoffPushforwardSchwartz hc ψ₀
              (t₀.cutoffFrameCoeff ρ₀ hρ₀ (b.coord k).toContinuousLinearMap u)))
          (Symbol.contDiff_quantizeSchwartzValue _ _)) •
          t₀'.cutoffFrameSection χ₀ hχ₀ (b' l)) := by
  simp only [sectionChartSobolevQuantization_def, sum_apply,
    ContinuousLinearMap.comp_apply,
    sectionChartSobolevReading_toSectionChartSobolevSpace he ψ t ρ hρ b hc ψ₀ t₀ ρ₀ hρ₀ _ hψ hρψ,
    Symbol.HasCompactSpatialSupport.quantizeSobolev_toBesselPotentialSpaceCLM,
    sectionChartSobolevPullback_toBesselPotentialSpaceCLM, map_sum]
  -- Each summand: `Op(a_{lk})` of a Schwartz function, as a Schwartz function, is the smooth
  -- function `Op(a_{lk}) (ψ₀ · (ρ₀ b_k*(t₀ u) ∘ c⁻¹))`.
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    congrArg _ (congrArg (· • _) (congrArg _ (ContMDiffMap.ext fun x ↦ ?_)))
  simp only [ContMDiffMap.coe_ofContDiff, HasCompactSupport.toSchwartzMap_toFun]

variable {ψ} in
/-- **Extension of the chart quantization of smooth sections.** For a classical symbol `a` with
values in `V →L[ℂ] W`, cutoffs `φ₀`, `ψ₀` such that `c⁻¹(supp φ₀)` and `c⁻¹(supp ψ₀)` lie in the
base sets of `t₀'` and `t₀`, and `χ₀ = 1` on `c⁻¹(supp φ₀)`, `ρ₀ = 1` on `c⁻¹(supp ψ₀)`, the chart
quantization on the Sobolev scale extends the chart quantization
`s ↦ t₀'⁻¹ (φ₀ · Op(a) (ψ₀ · t₀(s ∘ c⁻¹))) ∘ c` of smooth sections
(`OpenPartialHomeomorph.sectionChartQuantization`), when the data defining `H^r(M; E)` form a chart
partition. In particular it does not depend on the bases `(b_k)`, `(b'_l)` nor on `ρ₀`, `χ₀`. -/
theorem sectionChartSobolevQuantization_toSymbol_toSectionChartSobolevSpace
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ₀ : c.symm '' tsupport φ₀ ⊆ t₀'.baseSet) (hψ₀ : c.symm '' tsupport ψ₀ ⊆ t₀.baseSet)
    (hρ₀ψ₀ : ∀ y ∈ tsupport ψ₀, ρ₀ (c.symm y) = 1) (hχ₀φ₀ : ∀ y ∈ tsupport φ₀, χ₀ (c.symm y) = 1)
    (a : ClassicalSymbol n V W m) (ha : a.toSymbol.HasCompactSpatialSupport) (r : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc φ₀ ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀ hχ₀
        a.toSymbol ha r (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' (r - m)
        (c.sectionChartQuantization hc t₀ t₀' φ₀ ψ₀ hφ₀ hψ₀ a u) := by
  rw [sectionChartSobolevQuantization_toSectionChartSobolevSpace he t ρ hρ b he' φ t' χ hχ b' hc
    φ₀ ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀ hχ₀ hψ hρψ,
    c.sectionChartQuantization_eq_sum hc t₀ t₀' φ₀ ψ₀ hφ₀ hψ₀ a b b' hρ₀ hρ₀ψ₀ hχ₀ hχ₀φ₀]
  congr 1
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply]
  -- The summands agree: both are the scalar chart quantization of the entry `b'_l* ∘ a ∘ b_k`
  -- applied to the frame coefficient `ρ₀ b_k*(t₀ u)`.
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    congrArg (· • _) (ContMDiffMap.ext fun x ↦ ?_)
  by_cases hx : x ∈ c.source
  · rw [c.chartQuantization_apply_of_mem hc _ _ _ _
      (fun y ↦ cutoffPushforwardSchwartz_apply hc _ _ y) hx,
      complexCutoffPullback_apply_of_mem hc _ _ hx, ContMDiffMap.coe_ofContDiff,
      ClassicalSymbol.toSymbol_map]
  · rw [c.chartQuantization_apply_of_notMem hc _ _ _ _ hx,
      complexCutoffPullback_apply_of_notMem hc _ _ hx]

variable {ψ} in
/-- **Raising the order of the symbol.** Viewing a symbol `a` of order `m` as a symbol of a larger
order `m'` gives the chart quantization `H^r(M; E) → H^{r - m'}(M; F)`, which is the one of order
`m` followed by the inclusion `H^{r - m}(M; F) ⊆ H^{r - m'}(M; F)`, when the data defining
`H^r(M; E)` form a chart partition. -/
theorem sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {m' : ℝ} (h : m ≤ m')
    (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport)
    (ha' : (Symbol.inclusion h a).HasCompactSpatialSupport) (r : ℝ) :
    sectionChartSobolevInclusion he' φ t' χ hχ b' (sub_le_sub_left h r) ∘L
        sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc φ₀ ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀
          hχ₀ a ha r =
      sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc φ₀ ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀ hχ₀
        (Symbol.inclusion h a) ha' r := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply,
    sectionChartSobolevQuantization_toSectionChartSobolevSpace he t ρ hρ b he' φ t' χ hχ b' hc φ₀
      ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀ hχ₀ hψ hρψ,
    sectionChartSobolevQuantization_toSectionChartSobolevSpace he t ρ hρ b he' φ t' χ hχ b' hc φ₀
      ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀ hχ₀ hψ hρψ]
  simp [← Symbol.inclusion_map, Symbol.coefficient_inclusion]

variable {ψ} in
/-- **Continuity in the spectral parameter.** Let `B` be a parameter-dependent symbol of order `m`
with values in `V →L[ℂ] W` on the spectral parameters `Λ`, whose symbols `B(z)` vanish at the
positions outside a compact set `K`. For `m < m'`, the chart quantizations
`H^r(M; E) → H^{r - m}(M; F)` on the Sobolev scale of bundles of the symbols `B(z)`, followed by the
inclusion `H^{r - m}(M; F) ⊆ H^{r - m'}(M; F)`, depend continuously on `z ∈ Λ` in operator norm,
when the data defining `H^r(M; E)` form a chart partition. -/
theorem continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization_toSymbol
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {Λ : Opens ℂ}
    (B : ParameterSymbol n Λ V W m) {m' : ℝ} (h : m < m')
    (hB : ∀ z, (B.toSymbol z).HasCompactSpatialSupport) (K : Compacts (CoordinateSpace n))
    (hBK : ∀ z, ∀ x ∉ K, ∀ ξ, (B.toSymbol z).coefficient (x, ξ) = 0) (r : ℝ) :
    ContinuousOn (fun z ↦ sectionChartSobolevInclusion he' φ t' χ hχ b' (sub_le_sub_left h.le r) ∘L
      sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc φ₀ ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀ hχ₀
        (B.toSymbol z) (hB z) r) Λ := by
  have hBK' (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ K) (ξ : CoordinateSpace n) :
      (Symbol.inclusion h.le (B.toSymbol z)).coefficient (x, ξ) = 0 := by
    rw [Symbol.coefficient_inclusion]
    exact hBK z x hx ξ
  have hB' (z : ℂ) : (Symbol.inclusion h.le (B.toSymbol z)).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, hBK' z⟩
  -- Viewed as symbols of order `m'`, the `B(z)` depend continuously on `z ∈ Λ`.
  refine ContinuousOn.congr (continuousOn_sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ
      hχ b' hc φ₀ ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀ hχ₀ hB' (B.continuousOn_inclusion_toSymbol h) K
      (fun z _ ↦ hBK' z) r) fun z _ ↦
    sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he t ρ hρ b he' φ t' χ hχ b'
      hc φ₀ ψ₀ t₀ ρ₀ hρ₀ t₀' χ₀ hχ₀ hψ hρψ h.le _ (hB z) (hB' z) r

end TauCeti
