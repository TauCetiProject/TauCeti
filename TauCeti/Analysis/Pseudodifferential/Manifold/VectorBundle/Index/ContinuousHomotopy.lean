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
# The index along continuous homotopies of principal symbols

Let `M` be a compact manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M`
with finite-dimensional model fibres. An elliptic classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` extends to a Fredholm operator `H^s(M; E) → H^{s - m}(M; F)` whose
index depends only on the principal symbol of `P` and is invariant along homotopies of elliptic
principal symbols that depend continuously on the parameter as smooth symbols
(`TauCeti.index_sectionChartSobolevExtension_eq_of_homotopy`). This file shows that the index is
invariant along homotopies `p ↦ H p` that are merely continuous
(`TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`). Each `H p` is a family of
linear maps `H p (x, ξ) : E_x → F_x` indexed by covectors `ξ ∈ T*ₓM`, positively homogeneous of
degree `m` and bijective at nonzero covectors, whose readings in trivializations and charts depend
continuously on the parameter, the position and the nonzero frequency. Only the endpoints `H 0` and
`H 1` need to be principal symbols, and the intermediate `H p` need not be smooth at all. Straight
lines through symbols that are only continuous, such as the external product of two symbols, which
is not smooth along the zero sections of its factors, are homotopies of this kind.

## The argument

Fix charts `cᵢ` with cutoffs `θᵢ` whose pullbacks add up to `1`, each over the base sets of
trivializations of `E` and `F`. Read in them, `H p` is a continuous matrix-valued function of the
parameter, the position and the frequency. By compactness of the parameters `p ∈ [0, 1]`, the
positions in the support of `θᵢ` and the unit frequencies, there is a margin `δᵢ > 0` such that
every matrix within `δᵢ` of a reading of some `H p` there is invertible, and a step `1 / (L + 1)`
over which the readings move by less than `δᵢ / 2`.

At each parameter `pₖ = k / (L + 1)`, the readings of `H pₖ` at unit frequencies are approximated by
homogeneous symbols (`TauCeti.HomogeneousSymbol.exists_forall_dist_coefficient_lt`), and the sum of
their chart quantizations is a classical operator `Bₖ` whose principal symbol has readings within
`δᵢ / 2` of those of `H pₖ`. The changes of frames and of frequencies between two charts are bounded
on the compact overlaps, so small errors in every chart give small errors in every reading.
Consecutive members of `P, B₀, …, B_{L+1}, R` then have readings within `δᵢ` of a common `H pₖ`.
The straight line between their principal symbols is positively homogeneous, with readings at unit
frequencies within the margin over every point, so it is elliptic, and they have the same index
(`TauCeti.index_sectionChartSobolevExtension_eq_of_segment`).

## Main results

* `TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`: the index is invariant
  along continuous homotopies of elliptic principal symbols.

The readings in charts and frames are `Bundle.Trivialization.chartFrameReading`, the approximation
of a family by principal symbols is `TauCeti.exists_mem_forall_dist_chartFrameReading_lt`, and the
bijectivity of convex combinations near an elliptic family is
`TauCeti.bijective_smul_add_smul_of_dist_lt`.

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

/-- Two classical operators whose principal symbols are, in the readings at unit frequencies over
the supports of the chart cutoffs `θᵢ`, within the margin of invertibility `δᵢ` of one elliptic
family `G` have the same index: the straight line between their principal symbols is elliptic. -/
private theorem index_sectionChartSobolevExtension_eq_of_forall_dist_lt {N : ℕ}
    {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    (T : Fin N → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
    (T' : Fin N → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet)
    {G : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    {δ : Fin N → ℝ}
    (hG : ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 → ∀ B : V →L[ℂ] W,
      dist B (chartFrameReading (T i) (T' i) (c i) G (y, u)) < δ i → B.IsInvertible)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hPG : ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      dist (chartFrameReading (T i) (T' i) (c i) (sectionClassicalPrincipalSymbol m P) (y, u))
        (chartFrameReading (T i) (T' i) (c i) G (y, u)) < δ i)
    (hRG : ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      dist (chartFrameReading (T i) (T' i) (c i) (sectionClassicalPrincipalSymbol m R) (y, u))
        (chartFrameReading (T i) (T' i) (c i) G (y, u)) < δ i)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s (s - m)).index := by
  refine index_sectionChartSobolevExtension_eq_of_segment hP hR (fun τ hτ x ξ hξ ↦ ?_) hψ hρψ hφ
    hχφ s
  have h := bijective_smul_add_smul_of_dist_lt hc T T' hθ hθT hG
    (fun x ξ r hr ↦ sectionClassicalPrincipalSymbol_smul_covector x ξ hr)
    (fun x ξ r hr ↦ sectionClassicalPrincipalSymbol_smul_covector x ξ hr) hPG hRG hτ x hξ
  push_cast at h
  exact h

/-- The chain argument behind `index_sectionChartSobolevExtension_eq_of_continuous_homotopy`.
Let the readings of a homotopy `H` have a margin of invertibility `δᵢ` at every parameter, and move
by less than `δᵢ / 2` over parameter steps of `1 / (L + 1)`. Then the operators `P`, `B 0`, …,
`B (L + 1)`, `R`, where `B k` has a principal symbol within `δᵢ / 2` of `H (k / (L + 1))`, are
pairwise within the margin of a common `H (k / (L + 1))`, hence have the same index. -/
private theorem index_sectionChartSobolevExtension_eq_of_chartFrameReading_homotopy {N : ℕ}
    {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    (T : Fin N → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
    (T' : Fin N → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet)
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hHh : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ (r : ℝ), 0 < r →
      H p x (r • ξ) = ((r ^ m : ℝ) : ℂ) • H p x ξ)
    (hHc : ∀ p ∈ Icc (0 : ℝ) 1, ∀ i, ContinuousOn (chartFrameReading (T i) (T' i) (c i) (H p))
      (tsupport (θ i) ×ˢ sphere (0 : CoordinateSpace n) 1))
    {δ : Fin N → ℝ} (hδ : ∀ i, 0 < δ i)
    (hδinv : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      ∀ B : V →L[ℂ] W, dist B (chartFrameReading (T i) (T' i) (c i) (H p) (y, u)) < δ i →
        B.IsInvertible)
    {L : ℕ} (hL : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1, |p - p'| ≤ 1 / (L + 1) →
      ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
        dist (chartFrameReading (T i) (T' i) (c i) (H p) (y, u))
          (chartFrameReading (T i) (T' i) (c i) (H p') (y, u)) < δ i / 2)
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
  -- The parameters `q k = k / (L + 1)`, and operators `B k` approximating `H (q k)`.
  set q : ℕ → ℝ := fun k ↦ min (k / (L + 1 : ℝ)) 1
  have hq (k : ℕ) : q k ∈ Icc (0 : ℝ) 1 := ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hqk (k : ℕ) (hk : k ≤ L + 1) : q k = k / (L + 1 : ℝ) :=
    min_eq_left ((div_le_one (by positivity)).2 (by exact_mod_cast hk))
  choose B hB hBH using fun k ↦ exists_mem_forall_dist_chartFrameReading_lt hc T T' hθ hθT
    (hHh _ (hq k)) (hHc _ (hq k)) (fun i ↦ half_pos (hδ i))
  have hBδ (k : ℕ) (i : Fin N) (y) (hy : y ∈ tsupport (θ i)) (u : CoordinateSpace n)
      (hu : ‖u‖ = 1) := (hBH k i y hy u hu).trans (half_lt_self (hδ i))
  -- `P` and `R` have the readings of `H 0` and `H 1`.
  have hread {X : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
      {p : ℝ} (hX : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol m X x ξ = H p x ξ) (i : Fin N)
      (y : CoordinateSpace n) (hy : y ∈ tsupport (θ i)) (u : CoordinateSpace n) (hu : ‖u‖ = 1) :
      dist (chartFrameReading (T i) (T' i) (c i) (sectionClassicalPrincipalSymbol m X) (y, u))
        (chartFrameReading (T i) (T' i) (c i) (H p) (y, u)) < δ i := by
    rw [chartFrameReading_eq_of_forall_ne_zero (T i) (T' i)
      (IsManifold.maximalAtlas_subset_of_le (by simp) (hc i)) hX ((θ i).tsupport_subset hy)
      (ne_zero_of_norm_ne_zero (by rw [hu]; exact one_ne_zero)), dist_self]
    exact hδ i
  -- Consecutive operators are within the margin of the same `H (q (k + 1))`.
  have hstep (k : ℕ) (hk : k < L + 1) :
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (B k) s (s - m)).index =
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (B (k + 1)) s
          (s - m)).index := by
    have hqq : |q k - q (k + 1)| ≤ 1 / (L + 1) := by
      rw [hqk k hk.le, hqk (k + 1) hk, abs_sub_comm, ← sub_div, Nat.cast_succ,
        add_sub_cancel_left, abs_of_pos (by positivity)]
    refine index_sectionChartSobolevExtension_eq_of_forall_dist_lt hc T T' hθ hθT
      (hδinv · (q (k + 1)) (hq (k + 1))) (hB k) (hB (k + 1)) (fun i y hy u hu ↦ ?_)
      (hBδ (k + 1)) hψ hρψ hφ hχφ s
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hBH k i y hy u hu)
      (hL i _ (hq k) _ (hq (k + 1)) hqq y hy u hu)).trans_eq (add_halves _))
  have hq0 : q 0 = 0 := by simp [q]
  have hqL : q (L + 1) = 1 := by rw [hqk _ le_rfl]; push_cast; exact div_self (by positivity)
  -- The chain `P, B 0, B 1, …, B (L + 1), R`.
  have hchain : ∀ k ≤ L + 1, (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s
      (s - m)).index = (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (B k) s
        (s - m)).index := by
    intro k hk
    induction k with
    | zero =>
      exact index_sectionChartSobolevExtension_eq_of_forall_dist_lt hc T T' hθ hθT
        (hδinv · (q 0) (hq 0)) hP (hB 0) (hread fun x ξ hξ ↦ by rw [hq0]; exact hPH x ξ hξ)
        (hBδ 0) hψ hρψ hφ hχφ s
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (hstep k hk)
  exact (hchain (L + 1) le_rfl).trans (index_sectionChartSobolevExtension_eq_of_forall_dist_lt hc
    T T' hθ hθT (hδinv · (q (L + 1)) (hq (L + 1))) (hB (L + 1)) hR (hBδ (L + 1))
    (hread fun x ξ hξ ↦ by rw [hqL]; exact hRH x ξ hξ) hψ hρψ hφ hχφ s)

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
  -- Charts with cutoffs summing to `1`, each over the base sets of trivializations of `E`, `F`.
  obtain ⟨N, x₀, θ, hθU, hθ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one_of_mem_nhds
    (E := CoordinateSpace n) (M := M)
    (U := fun x ↦ (trivializationAt V E x).baseSet ∩ (trivializationAt W F x).baseSet)
    fun x _ ↦ inter_mem ((trivializationAt V E x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt V E x))
      ((trivializationAt W F x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt W F x))
  set c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n) :=
    fun i ↦ chartAt (CoordinateSpace n) (x₀ i)
  have hc (i : Fin N) : c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (x₀ i)
  set T : Fin N → Trivialization V (π V E) := fun i ↦ trivializationAt V E (x₀ i)
  set T' : Fin N → Trivialization W (π W F) := fun i ↦ trivializationAt W F (x₀ i)
  have hθT (i : Fin N) : (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet :=
    (hθU i).2
  -- Continuity, a margin of invertibility and uniform continuity of the readings of `H`.
  have hHc (i : Fin N) := (continuousOn_chartFrameReading (hc i) (T i) (T' i) (hθT i) hH).mono
    (t := Icc 0 1 ×ˢ (tsupport (θ i) ×ˢ sphere 0 1))
    (prod_mono subset_rfl (prod_mono subset_rfl fun u hu ↦ ne_zero_of_mem_unit_sphere ⟨u, hu⟩))
  choose δ hδ hδinv using fun i ↦ exists_forall_dist_chartFrameReading_lt_isInvertible (hc i)
    (T i) (T' i) (hθT i) (hHc i) hHb
  choose η hη hηH using fun i ↦ exists_forall_dist_chartFrameReading_lt (T i) (T' i) (hHc i)
    (half_pos (hδ i))
  -- A step `1 / (L + 1)` below every `ηᵢ`.
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ i, 1 / (L + 1 : ℝ) < η i :=
    (Filter.eventually_all.2 fun i ↦
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (hη i))).exists
  refine index_sectionChartSobolevExtension_eq_of_chartFrameReading_homotopy hc T T'
    (fun x ↦ hθ x (mem_univ x)) hθT hHh (fun p hp i ↦ ?_) hδ hδinv
    (fun i p hp p' hp' hpp' ↦ hηH i p hp p' hp' (hpp'.trans_lt (hL i))) hP hR hPH hRH hψ hρψ hφ
    hχφ s
  exact ContinuousOn.comp (g := fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
    chartFrameReading (T i) (T' i) (c i) (H q.1) q.2)
    (f := fun z : CoordinateSpace n × CoordinateSpace n ↦ (p, z)) (hHc i)
    (continuousOn_const.prodMk continuousOn_id) fun _ hz ↦ ⟨hp, hz⟩

end Index

end TauCeti
