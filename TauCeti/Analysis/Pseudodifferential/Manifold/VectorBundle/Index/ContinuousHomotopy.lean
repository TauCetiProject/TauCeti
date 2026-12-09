/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Approximation
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ChartQuantization
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Topology.VectorBundle.Trivialization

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

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  {m : ℝ}

/-! ### Readings in charts and frames -/

section Reading

variable (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']

/-- The reading `t'ₓ ∘ L ∘ t⁻¹ₓ : V → W` of a linear map `L : E_x → F_x` in trivializations `t` of
`E` and `t'` of `F`. -/
private def frameReading (x : M) (L : E x →ₗ[ℂ] F x) : V →L[ℂ] W :=
  LinearMap.toContinuousLinearMap
    ((t'.continuousLinearMapAt ℂ x).toLinearMap ∘ₗ L ∘ₗ (t.symmL ℂ x).toLinearMap)

omit [FiniteDimensional ℂ W] in
private theorem frameReading_apply (x : M) (L : E x →ₗ[ℂ] F x) (v : V) :
    frameReading t t' x L v = t'.continuousLinearMapAt ℂ x (L (t.symmL ℂ x v)) :=
  (rfl)

omit [FiniteDimensional ℂ W] in
private theorem frameReading_smul_add_smul (x : M) (a b : ℂ) (L L' : E x →ₗ[ℂ] F x) :
    frameReading t t' x (a • L + b • L') =
      a • frameReading t t' x L + b • frameReading t t' x L' := by
  ext v
  simp [frameReading_apply]

/-- The reading of a family `s(x, ξ) : E_x → F_x` of linear maps indexed by covectors in a chart `c`
and trivializations `t`, `t'`, as a function of a position `y` and a frequency `u` in `ℝⁿ`: the
reading of `s` at the point `c⁻¹ y` and the covector `⟪u, ·⟫ ∘ dc`. -/
private def chartFrameReading (c : OpenPartialHomeomorph M (CoordinateSpace n))
    (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
    (z : CoordinateSpace n × CoordinateSpace n) : V →L[ℂ] W :=
  frameReading t t' (c.symm z.1)
    (s (c.symm z.1) ((innerSL ℝ z.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm z.1))))

variable {c : OpenPartialHomeomorph M (CoordinateSpace n)}

omit [FiniteDimensional ℂ W] in
/-- At a point of the chart source, the chart reading is the reading of `s` at that point. -/
private theorem chartFrameReading_of_mem
    (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) {x : M}
    (hx : x ∈ c.source) (η : CoordinateSpace n) :
    chartFrameReading t t' c s (c x, η) = frameReading t t' x
      (s x ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x))) :=
  congrArg (fun x' ↦ frameReading t t' x'
    (s x' ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x')))) (c.left_inv hx)

omit [FiniteDimensional ℂ W] in
/-- The chart reading of a positively homogeneous family of degree `m` is positively homogeneous of
degree `m` in the frequency. -/
private theorem chartFrameReading_smul
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : ∀ x ξ (r : ℝ), 0 < r → s x (r • ξ) = ((r ^ m : ℝ) : ℂ) • s x ξ)
    (y u : CoordinateSpace n) {r : ℝ} (hr : 0 < r) :
    chartFrameReading t t' c s (y, r • u) =
      ((r ^ m : ℝ) : ℂ) • chartFrameReading t t' c s (y, u) := by
  unfold chartFrameReading
  rw [map_smul, ContinuousLinearMap.smul_comp, hs _ _ _ hr]
  ext v
  simp only [frameReading_apply, FunLike.coe_smul, Pi.smul_apply, LinearMap.smul_apply,
    map_smul]

omit [FiniteDimensional ℂ W] in
/-- Families that agree at nonzero covectors have the same readings at nonzero frequencies over the
chart target. -/
private theorem chartFrameReading_eq_of_forall_ne_zero
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M)
    {s s' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hss' : ∀ x ξ, ξ ≠ 0 → s x ξ = s' x ξ) {y : CoordinateSpace n} (hy : y ∈ c.target)
    {u : CoordinateSpace n} (hu : u ≠ 0) :
    chartFrameReading t t' c s (y, u) = chartFrameReading t t' c s' (y, u) := by
  rw [chartFrameReading, chartFrameReading, hss']
  rwa [Ne, innerSL_comp_mvfderiv_eq_zero_iff hc (c.map_target hy)]

end Reading

/-! ### Bijectivity near an elliptic symbol -/

section Bijective

variable [T2Space M] {N : ℕ} {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
  (T : Fin N → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
  (T' : Fin N → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]

include hc in
/-- Every point lies over the support of one of the chart cutoffs of a partition of unity. -/
private theorem exists_mem_tsupport_of_sum_cutoffPullback_eq_one
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1) (x : M) :
    ∃ i, x ∈ (c i).source ∧ c i x ∈ tsupport (θ i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hθ x]; exact one_ne_zero)
  have hx : x ∈ (c i).source := by
    by_contra hx
    exact hi ((c i).cutoffPullback_apply_of_notMem (hc i) _ _ hx)
  rw [(c i).cutoffPullback_one_apply_of_mem (hc i) _ hx] at hi
  exact ⟨i, hx, subset_tsupport _ hi⟩

include hc in
/-- **Convex combinations near an elliptic family are bijective.** Let `G` be a family of linear
maps `G(x, ξ) : E_x → F_x` whose readings at unit frequencies over the supports of the chart cutoffs
`θᵢ` have a margin of invertibility `δᵢ`. If two positively homogeneous families `s`, `s'` of
degree `m` are within `δᵢ` of `G` there, then every convex combination `(1 - τ) s + τ s'` is
bijective at every nonzero covector. -/
private theorem bijective_smul_add_smul_of_dist_lt
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet)
    {G s s' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    {δ : Fin N → ℝ}
    (hG : ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 → ∀ B : V →L[ℂ] W,
      dist B (chartFrameReading (T i) (T' i) (c i) G (y, u)) < δ i → B.IsInvertible)
    (hs : ∀ x ξ (r : ℝ), 0 < r → s x (r • ξ) = ((r ^ m : ℝ) : ℂ) • s x ξ)
    (hs' : ∀ x ξ (r : ℝ), 0 < r → s' x (r • ξ) = ((r ^ m : ℝ) : ℂ) • s' x ξ)
    (hsG : ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      dist (chartFrameReading (T i) (T' i) (c i) s (y, u))
        (chartFrameReading (T i) (T' i) (c i) G (y, u)) < δ i)
    (hs'G : ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      dist (chartFrameReading (T i) (T' i) (c i) s' (y, u))
        (chartFrameReading (T i) (T' i) (c i) G (y, u)) < δ i)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hξ : ξ ≠ 0) :
    Function.Bijective (((1 - τ : ℝ) : ℂ) • s x ξ + (τ : ℂ) • s' x ξ) := by
  obtain ⟨i, hx, hxθ⟩ := exists_mem_tsupport_of_sum_cutoffPullback_eq_one hc hθ x
  -- Write the point as `cᵢ⁻¹ y` for `y` in the support of `θᵢ`.
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ tsupport (θ i), (c i).symm y = x :=
    ⟨c i x, hxθ, (c i).left_inv hx⟩
  clear hxθ
  have hc₁ : c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) (hc i)
  have hxT := hθT i (mem_image_of_mem _ hy)
  -- Normalize the frequency of `ξ` in the chart to the unit sphere.
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) ((c i).symm y)).inverse)
  have hη : η ≠ 0 := toDual_symm_comp_inverse_mvfderiv_ne_zero hc₁ hx hξ
  have hr : 0 < ‖η‖ := norm_pos_iff.2 hη
  set u := ‖η‖⁻¹ • η
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hr.ne']
  set ξ₁ := (innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) ((c i).symm y))
  have hηu : η = ‖η‖ • u := by simp [u, smul_smul, hr.ne']
  have hξξ₁ : ξ = ‖η‖ • ξ₁ := by
    have h0 : (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) ((c i).symm y)) = ξ :=
      innerSL_toDual_symm_comp_inverse_mvfderiv hc₁ hx ξ
    rw [← h0]
    conv_lhs => rw [hηu]
    rw [map_smul, ContinuousLinearMap.smul_comp]
  -- The reading at the unit frequency is within `δᵢ` of that of `G`, hence invertible.
  have h₁ : dist (frameReading (T i) (T' i) _ (s _ ξ₁))
      (chartFrameReading (T i) (T' i) (c i) G (y, u)) < δ i := hsG i y hy u hu
  have h₂ : dist (frameReading (T i) (T' i) _ (s' _ ξ₁))
      (chartFrameReading (T i) (T' i) (c i) G (y, u)) < δ i := hs'G i y hy u hu
  have hconv : ((1 - τ : ℝ) : ℂ) • frameReading (T i) (T' i) _ (s _ ξ₁) +
      (τ : ℂ) • frameReading (T i) (T' i) _ (s' _ ξ₁) ∈
        ball (chartFrameReading (T i) (T' i) (c i) G (y, u)) (δ i) := by
    rw [Complex.coe_smul, Complex.coe_smul]
    exact convex_ball _ _ (mem_ball.2 h₁) (mem_ball.2 h₂) (sub_nonneg.2 hτ.2) hτ.1
      (sub_add_cancel 1 τ)
  rw [← frameReading_smul_add_smul, mem_ball] at hconv
  have hbij := (T i).bijective_of_isInvertible_conj hxT.1 hxT.2 (hG i y hy u hu _ hconv)
    fun v ↦ by rw [frameReading_apply, (T i).symmL_apply hxT.1]
  -- Back to the covector `ξ` by homogeneity.
  have hscale : ((1 - τ : ℝ) : ℂ) • s _ ξ + (τ : ℂ) • s' _ ξ =
      ((‖η‖ ^ m : ℝ) : ℂ) • ((((1 - τ : ℝ) : ℂ)) • s _ ξ₁ + (τ : ℂ) • s' _ ξ₁) := by
    rw [hξξ₁, hs _ ξ₁ _ hr, hs' _ ξ₁ _ hr, smul_add, smul_comm _ (((‖η‖ ^ m : ℝ) : ℂ)),
      smul_comm (τ : ℂ) (((‖η‖ ^ m : ℝ) : ℂ))]
  rw [hscale, LinearMap.coe_smul]
  exact (MulAction.bijective₀ (by exact_mod_cast (Real.rpow_pos_of_pos hr m).ne')).comp hbij

end Bijective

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
      chartFrameReading, frameReading_apply, t.symmL_apply hb.1,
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
      chartFrameReading t t' c (H q.1) q.2) (Icc 0 1 ×ˢ (tsupport θ ×ˢ {u | u ≠ 0})))
    (hHb : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (H p x ξ)) :
    ∃ δ > 0, ∀ p ∈ Icc (0 : ℝ) 1, ∀ y ∈ tsupport θ, ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      ∀ B : V →L[ℂ] W, dist B (chartFrameReading t t' c (H p) (y, u)) < δ → B.IsInvertible := by
  have hc₁ : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hc
  have hsub : Icc (0 : ℝ) 1 ×ˢ (tsupport θ ×ˢ sphere (0 : CoordinateSpace n) 1) ⊆
      Icc 0 1 ×ˢ (tsupport θ ×ˢ {u | u ≠ 0}) :=
    prod_mono subset_rfl (prod_mono subset_rfl fun u hu ↦ ne_zero_of_mem_unit_sphere ⟨u, hu⟩)
  -- The readings over the compact set form a compact set of invertible maps.
  have hK := (isCompact_Icc.prod (θ.hasCompactSupport.isCompact.prod
    (isCompact_sphere 0 1))).image_of_continuousOn (hHc.mono hsub)
  have hKinv : (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading t t' c (H q.1) q.2) '' (Icc (0 : ℝ) 1 ×ˢ (tsupport θ ×ˢ
        sphere (0 : CoordinateSpace n) 1)) ⊆ {B : V →L[ℂ] W | B.IsInvertible} := by
    rintro _ ⟨⟨p, y, u⟩, ⟨hp, hy, hu⟩, rfl⟩
    have hb := hθT (mem_image_of_mem _ hy)
    have hx : c.symm y ∈ c.source := c.map_target (θ.tsupport_subset hy)
    refine t.isInvertible_of_bijective_conj hb.1 hb.2
      (hHb p hp _ ((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm y))) ?_)
      fun v ↦ by simp only [chartFrameReading, frameReading_apply, t.symmL_apply hb.1]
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
      chartFrameReading t t' c (H q.1) q.2) (Icc 0 1 ×ˢ (tsupport θ ×ˢ {u | u ≠ 0})))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1, |p - p'| < δ → ∀ y ∈ tsupport θ,
      ∀ u : CoordinateSpace n, ‖u‖ = 1 →
        dist (chartFrameReading t t' c (H p) (y, u)) (chartFrameReading t t' c (H p') (y, u)) <
          ε := by
  have hsub : Icc (0 : ℝ) 1 ×ˢ (tsupport θ ×ˢ sphere (0 : CoordinateSpace n) 1) ⊆
      Icc 0 1 ×ˢ (tsupport θ ×ˢ {u | u ≠ 0}) :=
    prod_mono subset_rfl (prod_mono subset_rfl fun u hu ↦ ne_zero_of_mem_unit_sphere ⟨u, hu⟩)
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod (θ.hasCompactSupport.isCompact.prod
      (isCompact_sphere 0 1))).uniformContinuousOn_of_continuous
      (hHc.mono hsub)) ε hε
  refine ⟨δ, hδ, fun p hp p' hp' hpp' y hy u hu ↦ hδf (p, y, u) ⟨hp, hy, by simpa using hu⟩
    (p', y, u) ⟨hp', hy, by simpa using hu⟩ ?_⟩
  rwa [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]

end Continuity

/-! ### Approximation by quantized symbols -/

section Bounds

/-- **Frequencies in two charts.** On a compact set `K` in the sources of two charts `c₀` and `c`,
the frequency in `c` of the covector `⟪u, ·⟫ ∘ dc₀` for a unit vector `u` has its `m`-th power
bounded. -/
private theorem exists_forall_norm_toDual_symm_rpow_le
    {c₀ c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc₀ : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) {K : Set M}
    (hK : IsCompact K) (hK₀ : K ⊆ c₀.source) (hKc : K ⊆ c.source) (m : ℝ) :
    ∃ C, ∀ x ∈ K, ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c₀ x)).comp
          (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x).inverse)‖ ^ m ≤ C := by
  have hc₀₁ : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hc₀
  have hc₁ : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hc
  set T := c₀.symm.trans c
  -- The frequency is the inverse adjoint derivative of the transition `T` applied to `u`.
  have heq (x : M) (hx : x ∈ K) (u : CoordinateSpace n) :
      ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ T (c₀ x))) u =
        (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c₀ x)).comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x).inverse) :=
    (toDual_symm_comp_inverse_mvfderiv hc₀₁ hc₁ (hK₀ hx) (hKc hx) u).symm
  have hKT : c₀ '' K ⊆ T.source := by
    rintro _ ⟨x, hx, rfl⟩
    simp [T, c₀.map_source (hK₀ hx), c₀.left_inv (hK₀ hx), hKc hx]
  -- The inverse of the derivative of `T` is continuous on the source of `T`.
  have hinv : ContinuousOn (fun y ↦ Ring.inverse (fderiv ℝ T y)) T.source := by
    intro y hy
    obtain ⟨A, hA⟩ := exists_hasFDerivAt_symm_trans one_ne_zero hc₀₁ hc₁ hy
    have hAt : ContinuousAt Ring.inverse (fderiv ℝ T y) := by
      rw [hA.fderiv]
      exact NormedRing.inverse_continuousAt
        ⟨(A : CoordinateSpace n →L[ℝ] CoordinateSpace n), A.symm, by ext; simp, by ext; simp⟩
    exact hAt.comp_continuousWithinAt
      ((contDiffOn_symm_trans_of_mem_maximalAtlas hc₀ hc).continuousOn_fderiv_of_isOpen
        T.open_source (by simp) y hy)
  set Z := (c₀ '' K) ×ˢ sphere (0 : CoordinateSpace n) 1
  have hZ : IsCompact Z :=
    (hK.image_of_continuousOn (c₀.continuousOn.mono hK₀)).prod (isCompact_sphere 0 1)
  have hne (z : CoordinateSpace n × CoordinateSpace n) (hz : z ∈ Z) :
      ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ T z.1)) z.2 ≠ 0 := by
    obtain ⟨⟨x, hx, hxz⟩, hu⟩ := hz
    rw [← hxz, heq x hx]
    refine toDual_symm_comp_inverse_mvfderiv_ne_zero hc₁ (hKc hx) ?_
    rw [Ne, innerSL_comp_mvfderiv_eq_zero_iff hc₀₁ (hK₀ hx)]
    exact ne_zero_of_mem_unit_sphere ⟨_, hu⟩
  have hg : ContinuousOn (fun z : CoordinateSpace n × CoordinateSpace n ↦
      ‖ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ T z.1)) z.2‖ ^ m) Z := by
    refine ContinuousOn.rpow_const ?_ fun z hz ↦ Or.inl (norm_ne_zero_iff.2 (hne z hz))
    refine ContinuousOn.norm (ContinuousOn.clm_apply ?_ continuousOn_snd)
    exact ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (hinv.comp continuousOn_fst fun z hz ↦ hKT hz.1)
  obtain ⟨C, hC⟩ := hZ.exists_bound_of_continuousOn hg
  refine ⟨C, fun x hx u hu ↦ ?_⟩
  rw [← heq x hx u]
  exact (Real.le_norm_self _).trans (hC (c₀ x, u) ⟨mem_image_of_mem _ hx, by simpa using hu⟩)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- **Changes of frames on a compact set.** On a compact set in the base sets, a continuous
function times the norms of the coordinate changes between two trivializations of `E` and of `F`
is bounded. -/
private theorem exists_forall_abs_mul_norm_coordChangeL_le {K : Set M} (hK : IsCompact K)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (t₀ t : Trivialization V (π V E)) [MemTrivializationAtlas t₀] [MemTrivializationAtlas t]
    (t₀' t' : Trivialization W (π W F)) [MemTrivializationAtlas t₀'] [MemTrivializationAtlas t']
    (hKt : K ⊆ t₀.baseSet ∩ t.baseSet) (hKt' : K ⊆ t'.baseSet ∩ t₀'.baseSet) :
    ∃ C, ∀ x ∈ K, |f x| * ‖(t'.coordChangeL ℂ t₀' x : W →L[ℂ] W)‖ *
      ‖(t₀.coordChangeL ℂ t x : V →L[ℂ] V)‖ ≤ C := by
  have hcont : ContinuousOn (fun x ↦ |f x| * ‖(t'.coordChangeL ℂ t₀' x : W →L[ℂ] W)‖ *
      ‖(t₀.coordChangeL ℂ t x : V →L[ℂ] V)‖) K :=
    ((continuous_abs.comp f.contMDiff.continuous).continuousOn.mul
      ((continuousOn_coordChange ℂ t' t₀').norm.mono hKt')).mul
      ((continuousOn_coordChange ℂ t₀ t).norm.mono hKt)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨C, fun x hx ↦ (Real.le_norm_self _).trans (hC x hx)⟩

omit [FiniteDimensional ℂ W] in
/-- At a unit frequency within `ε` of the reading of a positively homogeneous family `G`, a
homogeneous symbol `h` of the same degree is within `‖η‖ ^ m ε` of that reading at the frequency
`η ≠ 0`. -/
private theorem norm_coefficient_sub_chartFrameReading_le
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (h : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m)
    {G : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hG : ∀ x ξ (r : ℝ), 0 < r → G x (r • ξ) = ((r ^ m : ℝ) : ℂ) • G x ξ) {ε : ℝ}
    {y : CoordinateSpace n}
    (hhG : ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      dist (h.coefficient (y, u)) (chartFrameReading t t' c G (y, u)) < ε)
    {η : CoordinateSpace n} (hη : η ≠ 0) :
    ‖h.coefficient (y, η) - chartFrameReading t t' c G (y, η)‖ ≤ ‖η‖ ^ m * ε := by
  have hr : 0 < ‖η‖ := norm_pos_iff.2 hη
  set u := ‖η‖⁻¹ • η
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hr.ne']
  have hηu : ‖η‖ • u = η := by simp [u, smul_smul, hr.ne']
  calc ‖h.coefficient (y, η) - chartFrameReading t t' c G (y, η)‖
      = ‖h.coefficient (y, ‖η‖ • u) - chartFrameReading t t' c G (y, ‖η‖ • u)‖ := by rw [hηu]
    _ = ‖η‖ ^ m * ‖h.coefficient (y, u) - chartFrameReading t t' c G (y, u)‖ := by
      rw [h.homogeneous _ _ _ hr, chartFrameReading_smul t t' hG _ _ hr, Complex.coe_smul,
        ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le m)]
    _ ≤ ‖η‖ ^ m * ε := by
      gcongr
      rw [← dist_eq_norm]
      exact (hhG u hu).le

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- Bounds over the compact overlaps `cᵢ₀⁻¹(supp θᵢ₀) ∩ cᵢ⁻¹(supp θᵢ)` for the cutoff `θᵢ ∘ cᵢ`
times the norms of the changes of frames from `i₀` to `i`, and for the `m`-th power of the
frequency in `cᵢ` of the covectors with unit frequency in `cᵢ₀`. -/
private theorem exists_overlap_bounds [T2Space M] {N : ℕ}
    {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    (T : Fin N → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
    (T' : Fin N → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet) :
    ∃ C₁ C₂ : Fin N → Fin N → ℝ,
      (∀ i₀ i, ∀ x ∈ (c i₀).symm '' tsupport (θ i₀) ∩ (c i).symm '' tsupport (θ i),
        |(c i).cutoffPullback (hc i) (θ i) 1 x| *
          ‖((T' i).coordChangeL ℂ (T' i₀) x : W →L[ℂ] W)‖ *
            ‖((T i₀).coordChangeL ℂ (T i) x : V →L[ℂ] V)‖ ≤ C₁ i₀ i) ∧
      ∀ i₀ i, ∀ x ∈ (c i₀).symm '' tsupport (θ i₀) ∩ (c i).symm '' tsupport (θ i),
        ∀ u : CoordinateSpace n, ‖u‖ = 1 →
          ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
            (((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i₀) x)).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) x).inverse)‖ ^ m ≤ C₂ i₀ i := by
  have hKc (i : Fin N) : IsCompact ((c i).symm '' tsupport (θ i)) :=
    (θ i).hasCompactSupport.isCompact.image_of_continuousOn
      ((c i).continuousOn_symm.mono (θ i).tsupport_subset)
  have hKs (i : Fin N) : (c i).symm '' tsupport (θ i) ⊆ (c i).source :=
    image_subset_iff.2 fun y hy ↦ (c i).map_target ((θ i).tsupport_subset hy)
  choose C₁ hC₁ using fun i₀ i ↦ exists_forall_abs_mul_norm_coordChangeL_le
    ((hKc i₀).inter_right (hKc i).isClosed) ((c i).cutoffPullback (hc i) (θ i) 1) (T i₀) (T i)
    (T' i₀) (T' i) (fun x hx ↦ ⟨(hθT i₀ hx.1).1, (hθT i hx.2).1⟩)
    (fun x hx ↦ ⟨(hθT i hx.2).2, (hθT i₀ hx.1).2⟩)
  choose C₂ hC₂ using fun i₀ i ↦ exists_forall_norm_toDual_symm_rpow_le (hc i₀) (hc i)
    ((hKc i₀).inter_right (hKc i).isClosed) (fun x hx ↦ hKs i₀ hx.1) (fun x hx ↦ hKs i hx.2) m
  exact ⟨C₁, C₂, hC₁, hC₂⟩

end Bounds

section Approximation

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  {θ ψ : 𝓓(⟨c.target, c.open_target⟩, ℝ)} (hθ : c.symm '' tsupport θ ⊆ t'.baseSet)
  (hψ : c.symm '' tsupport ψ ⊆ t.baseSet)

/-- The principal symbol of the chart quantization of a homogeneous symbol `h`, localized by `θ` on
the left and by `ψ = 1` on the support of `θ` on the right, is `θ(c x) t'⁻¹ₓ ∘ h(c x, η) ∘ tₓ`. -/
private theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_ofHomogeneous
    (hψθ : ∀ y ∈ tsupport θ, ψ y = 1)
    (h : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) {x : M}
    (hx : x ∈ c.source) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E x) :
    sectionClassicalPrincipalSymbol m (c.sectionChartQuantization hc t t' θ ψ hθ hψ
        (ClassicalSymbol.ofHomogeneous default h)) x ξ w =
      ((θ (c x) : ℝ) : ℂ) • t'.symm x (h.coefficient (c x,
        (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x).inverse))
        (t.continuousLinearMapAt ℂ x w)) := by
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization hc t t' θ ψ hθ hψ _ hx,
    ClassicalSymbol.principal_ofHomogeneous]
  by_cases h0 : θ (c x) = 0
  · simp [h0]
  · rw [hψθ _ (subset_tsupport _ h0), mul_one]

include hc in
/-- Where the cutoff `θ ∘ c` vanishes, so does the principal symbol of the chart quantization of a
homogeneous symbol localized by `θ` on the left. -/
private theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_ofHomogeneous_of_eq_zero
    (hψθ : ∀ y ∈ tsupport θ, ψ y = 1)
    (h : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) {x : M}
    (hx : c.cutoffPullback hc θ 1 x = 0) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (c.sectionChartQuantization hc t t' θ ψ hθ hψ
      (ClassicalSymbol.ofHomogeneous default h)) x ξ = 0 := by
  by_cases hxs : x ∈ c.source
  · ext w
    rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_ofHomogeneous hc t t' hθ hψ hψθ h
      hxs, ← c.cutoffPullback_one_apply_of_mem hc _ hxs, hx]
    simp
  · exact c.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem hc t t' θ ψ hθ hψ _
      hxs ξ

include hc in
/-- **The error of one chart term.** Let `Q` be the chart quantization of a homogeneous symbol `h`
within `ε` of the reading of a positively homogeneous family `G` at unit frequencies over the
support of `θ`. Read in other frames `t₀`, `t₀'` at `x`, the principal symbol of `Q` differs from
`θ(c x) G` by at most `θ(c x)` times the norms of the changes of frames and `‖η‖ ^ m ε`, for the
frequency `η` of `ξ` in the chart. -/
private theorem norm_continuousLinearMapAt_sectionClassicalPrincipalSymbol_sub_smul_le
    (hψθ : ∀ y ∈ tsupport θ, ψ y = 1) (hθT : c.symm '' tsupport θ ⊆ t.baseSet ∩ t'.baseSet)
    (h : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m)
    {G : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hG : ∀ x ξ (r : ℝ), 0 < r → G x (r • ξ) = ((r ^ m : ℝ) : ℂ) • G x ξ) {ε : ℝ}
    (hhG : ∀ y ∈ tsupport θ, ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      dist (h.coefficient (y, u)) (chartFrameReading t t' c G (y, u)) < ε)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀'] {x : M}
    (hx₀ : x ∈ t₀.baseSet) (hx₀' : x ∈ t₀'.baseSet)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) (v : V) :
    ‖t₀'.continuousLinearMapAt ℂ x
        (sectionClassicalPrincipalSymbol m (c.sectionChartQuantization hc t t' θ ψ hθ hψ
          (ClassicalSymbol.ofHomogeneous default h)) x ξ (t₀.symmL ℂ x v) -
          ((c.cutoffPullback hc θ 1 x : ℝ) : ℂ) • G x ξ (t₀.symmL ℂ x v))‖ ≤
      |c.cutoffPullback hc θ 1 x| * ‖(t'.coordChangeL ℂ t₀' x : W →L[ℂ] W)‖ *
        ‖(t₀.coordChangeL ℂ t x : V →L[ℂ] V)‖ *
        (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x).inverse)‖ ^ m * ε) * ‖v‖ := by
  by_cases h0 : c.cutoffPullback hc θ 1 x = 0
  · -- Off the support of the cutoff both terms vanish.
    simp [h0, sectionClassicalPrincipalSymbol_sectionChartQuantization_ofHomogeneous_of_eq_zero hc
      t t' hθ hψ hψθ h h0]
  have hxs : x ∈ c.source := by
    by_contra hxs
    exact h0 (c.cutoffPullback_apply_of_notMem hc _ _ hxs)
  have hθx : θ (c x) ≠ 0 := by rwa [← c.cutoffPullback_one_apply_of_mem hc _ hxs]
  set Q := c.sectionChartQuantization hc t t' θ ψ hθ hψ (ClassicalSymbol.ofHomogeneous default h)
  have hc₁ : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hc
  have hb := hθT ⟨c x, subset_tsupport _ hθx, c.left_inv hxs⟩
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x).inverse)
  have hξη : (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x) = ξ :=
    innerSL_toDual_symm_comp_inverse_mvfderiv hc₁ hxs ξ
  set D := h.coefficient (c x, η) - chartFrameReading t t' c G (c x, η)
  -- `G` is read through the frames `t`, `t'` at `x`.
  have hGw (w : E x) : G x ξ w =
      t'.symmL ℂ x (chartFrameReading t t' c G (c x, η) (t.continuousLinearMapAt ℂ x w)) := by
    rw [chartFrameReading_of_mem t t' G hxs, hξη, frameReading_apply,
      t.symmL_continuousLinearMapAt hb.1, t'.symmL_continuousLinearMapAt hb.2]
  -- The difference is the error `D` between the changes of frames.
  have hdiff : t₀'.continuousLinearMapAt ℂ x (sectionClassicalPrincipalSymbol m Q x ξ
      (t₀.symmL ℂ x v) - ((c.cutoffPullback hc θ 1 x : ℝ) : ℂ) • G x ξ (t₀.symmL ℂ x v)) =
      ((θ (c x) : ℝ) : ℂ) • t'.coordChangeL ℂ t₀' x (D (t₀.coordChangeL ℂ t x v)) := by
    rw [c.cutoffPullback_one_apply_of_mem hc _ hxs,
      sectionClassicalPrincipalSymbol_sectionChartQuantization_ofHomogeneous hc t t' hθ hψ hψθ h
        hxs, hGw, ← t'.symmL_apply (R := ℂ) hb.2, ← smul_sub, ← map_sub, map_smul,
      ← t₀'.symmL_coordChangeL ℂ t' ⟨hb.2, hx₀'⟩, t₀'.continuousLinearMapAt_symmL hx₀',
      ← t.symmL_coordChangeL ℂ t₀ ⟨hx₀, hb.1⟩, t.continuousLinearMapAt_symmL hb.1,
      ← sub_apply]
  have hD := norm_coefficient_sub_chartFrameReading_le t t' h hG
    (fun u hu ↦ hhG _ (subset_tsupport _ hθx) u hu)
    (toDual_symm_comp_inverse_mvfderiv_ne_zero hc₁ hxs hξ)
  rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    c.cutoffPullback_one_apply_of_mem hc _ hxs]
  calc |θ (c x)| * ‖t'.coordChangeL ℂ t₀' x (D (t₀.coordChangeL ℂ t x v))‖
      ≤ |θ (c x)| * (‖(t'.coordChangeL ℂ t₀' x : W →L[ℂ] W)‖ *
        (‖D‖ * (‖(t₀.coordChangeL ℂ t x : V →L[ℂ] V)‖ * ‖v‖))) := by
        gcongr
        refine ((t'.coordChangeL ℂ t₀' x : W →L[ℂ] W).le_opNorm _).trans ?_
        gcongr
        exact (D.le_opNorm _).trans
          (by gcongr; exact (t₀.coordChangeL ℂ t x : V →L[ℂ] V).le_opNorm v)
    _ ≤ |θ (c x)| * (‖(t'.coordChangeL ℂ t₀' x : W →L[ℂ] W)‖ *
        ((‖η‖ ^ m * ε) * (‖(t₀.coordChangeL ℂ t x : V →L[ℂ] V)‖ * ‖v‖))) := by gcongr
    _ = _ := by ring

end Approximation

/-! ### Approximation of a continuous family by principal symbols -/

section Quantization

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {N : ℕ} {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
  (T : Fin N → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
  (T' : Fin N → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]


include hc in
/-- The estimate behind `exists_mem_forall_dist_chartFrameReading_lt`: read in the chart `c i₀` and
its frames at a unit frequency over the support of `θ i₀`, the principal symbol of the sum of the
chart quantizations of the homogeneous symbols `h i` differs from `G` by at most
`∑ᵢ |C₁ i| |C₂ i| ε`, where `ε` bounds the errors of the `h i` at unit frequencies and `C₁ i`,
`C₂ i` bound the cutoffs and changes of frames and the changes of frequencies over the overlaps. -/
private theorem dist_chartFrameReading_sum_le
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet)
    (hθT' : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T' i).baseSet)
    {G : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hG : ∀ x ξ (r : ℝ), 0 < r → G x (r • ξ) = ((r ^ m : ℝ) : ℂ) • G x ξ)
    {ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    (hψT : ∀ i, (c i).symm '' tsupport (ψ i) ⊆ (T i).baseSet)
    (hψθ : ∀ i, ∀ y ∈ tsupport (θ i), ψ i y = 1)
    {h : Fin N → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m} {ε : ℝ}
    (hε : 0 ≤ ε) (hh : ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      dist ((h i).coefficient (y, u)) (chartFrameReading (T i) (T' i) (c i) G (y, u)) < ε)
    {i₀ : Fin N} {C₁ C₂ : Fin N → ℝ}
    (hC₁ : ∀ i, ∀ x ∈ (c i₀).symm '' tsupport (θ i₀) ∩ (c i).symm '' tsupport (θ i),
      |(c i).cutoffPullback (hc i) (θ i) 1 x| * ‖((T' i).coordChangeL ℂ (T' i₀) x : W →L[ℂ] W)‖ *
        ‖((T i₀).coordChangeL ℂ (T i) x : V →L[ℂ] V)‖ ≤ C₁ i)
    (hC₂ : ∀ i, ∀ x ∈ (c i₀).symm '' tsupport (θ i₀) ∩ (c i).symm '' tsupport (θ i),
      ∀ u : CoordinateSpace n, ‖u‖ = 1 →
        ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i₀) x)).comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) x).inverse)‖ ^ m ≤ C₂ i)
    {y : CoordinateSpace n} (hy : y ∈ tsupport (θ i₀)) {u : CoordinateSpace n} (hu : ‖u‖ = 1) :
    dist (chartFrameReading (T i₀) (T' i₀) (c i₀) (sectionClassicalPrincipalSymbol m
        (∑ i, (c i).sectionChartQuantization (hc i) (T i) (T' i) (θ i) (ψ i) (hθT' i) (hψT i)
          (ClassicalSymbol.ofHomogeneous default (h i)))) (y, u))
      (chartFrameReading (T i₀) (T' i₀) (c i₀) G (y, u)) ≤ (∑ i, |C₁ i| * |C₂ i|) * ε := by
  set Q := fun i ↦ (c i).sectionChartQuantization (hc i) (T i) (T' i) (θ i) (ψ i) (hθT' i) (hψT i)
    (ClassicalSymbol.ofHomogeneous default (h i))
  have hc₁ : c i₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) (hc i₀)
  set x := (c i₀).symm y
  have hxs : x ∈ (c i₀).source := (c i₀).map_target ((θ i₀).tsupport_subset hy)
  have hx₀ := hθT i₀ (mem_image_of_mem _ hy)
  set ξ := (innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i₀) x)
  have hξ : ξ ≠ 0 := by
    rw [Ne, innerSL_comp_mvfderiv_eq_zero_iff hc₁ hxs]
    exact ne_zero_of_norm_ne_zero (by rw [hu]; exact one_ne_zero)
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  -- Split the difference into one term for each chart, using `∑ᵢ θᵢ ∘ cᵢ = 1`.
  have hsum : (∑ i, (((c i).cutoffPullback (hc i) (θ i) 1 x : ℝ) : ℂ)) = 1 := by
    exact_mod_cast hθ x
  have hsplit : (chartFrameReading (T i₀) (T' i₀) (c i₀) (sectionClassicalPrincipalSymbol m
      (∑ i, Q i)) (y, u) - chartFrameReading (T i₀) (T' i₀) (c i₀) G (y, u)) v =
      ∑ i, (T' i₀).continuousLinearMapAt ℂ x (sectionClassicalPrincipalSymbol m (Q i) x ξ
        ((T i₀).symmL ℂ x v) - (((c i).cutoffPullback (hc i) (θ i) 1 x : ℝ) : ℂ) •
          G x ξ ((T i₀).symmL ℂ x v)) := by
    rw [sub_apply, chartFrameReading, chartFrameReading, frameReading_apply,
      frameReading_apply, ← map_sub, ← map_sum, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum,
      one_smul, sectionClassicalPrincipalSymbol_sum Finset.univ fun i _ ↦
        (c i).sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators (hc i) _ _ _
          _ _ _ _, LinearMap.sum_apply]
  rw [hsplit, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_continuousLinearMapAt_sectionClassicalPrincipalSymbol_sub_smul_le (hc i) (T i) (T' i)
    (hθT' i) (hψT i) (hψθ i) (hθT i) (h i) hG (hh i) (T i₀) (T' i₀) hx₀.1 hx₀.2 hξ v).trans ?_
  -- Off the support of `θᵢ ∘ cᵢ` the term vanishes; on it, the bounds apply.
  by_cases h0 : (c i).cutoffPullback (hc i) (θ i) 1 x = 0
  · rw [h0, abs_zero]
    simp only [zero_mul]
    positivity
  have hxK : x ∈ (c i₀).symm '' tsupport (θ i₀) ∩ (c i).symm '' tsupport (θ i) :=
    ⟨mem_image_of_mem _ hy, by
      rw [← (c i).tsupport_cutoffPullback_one (hc i)]
      exact subset_tsupport _ h0⟩
  have h₁ := (hC₁ i x hxK).trans (le_abs_self _)
  have h₂ := (hC₂ i x hxK u hu).trans (le_abs_self _)
  calc _ ≤ |C₁ i| * (|C₂ i| * ε) * ‖v‖ := by gcongr
    _ = |C₁ i| * |C₂ i| * ε * ‖v‖ := by ring

include hc in
/-- **Approximation by principal symbols.** Let `G` be a positively homogeneous family of degree `m`
of linear maps `E_x → F_x` whose readings at unit frequencies over the supports of the chart
cutoffs `θᵢ` of a partition of unity are continuous. Then for all `δᵢ > 0` there is a classical
pseudodifferential operator of order `m` whose principal symbol has these readings within `δᵢ` of
those of `G`. It is a sum of chart quantizations of homogeneous symbols approximating the readings
of `G`. -/
private theorem exists_mem_forall_dist_chartFrameReading_lt
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet)
    {G : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hG : ∀ x ξ (r : ℝ), 0 < r → G x (r • ξ) = ((r ^ m : ℝ) : ℂ) • G x ξ)
    (hGc : ∀ i, ContinuousOn (chartFrameReading (T i) (T' i) (c i) G)
      (tsupport (θ i) ×ˢ sphere (0 : CoordinateSpace n) 1))
    {δ : Fin N → ℝ} (hδ : ∀ i, 0 < δ i) :
    ∃ B ∈ sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m, ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      dist (chartFrameReading (T i) (T' i) (c i) (sectionClassicalPrincipalSymbol m B) (y, u))
        (chartFrameReading (T i) (T' i) (c i) G (y, u)) < δ i := by
  -- Bounds over the overlaps, and a precision `ε` with `∑ᵢ |C₁| |C₂| ε < δ i₀` for every `i₀`.
  obtain ⟨C₁, C₂, hC₁, hC₂⟩ := exists_overlap_bounds hc T T' hθT (m := m)
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ∀ i₀, (∑ i, |C₁ i₀ i| * |C₂ i₀ i|) * ε < δ i₀ := by
    set S := fun i₀ ↦ ∑ i, |C₁ i₀ i| * |C₂ i₀ i|
    have hS (i₀ : Fin N) : 0 ≤ S i₀ := Finset.sum_nonneg fun i _ ↦ by positivity
    rcases isEmpty_or_nonempty (Fin N) with hN | hN
    · exact ⟨1, one_pos, fun i₀ ↦ hN.elim i₀⟩
    obtain ⟨j, hj⟩ := Finite.exists_min fun i₀ ↦ δ i₀ / (S i₀ + 1)
    refine ⟨δ j / (S j + 1), div_pos (hδ j) (by linarith [hS j]), fun i₀ ↦ ?_⟩
    calc S i₀ * (δ j / (S j + 1)) ≤ S i₀ * (δ i₀ / (S i₀ + 1)) :=
          mul_le_mul_of_nonneg_left (hj i₀) (hS i₀)
      _ < δ i₀ := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith [hS i₀])]
          nlinarith [hδ i₀]
  -- Homogeneous symbols within `ε` of the readings of `G`, and their chart quantizations.
  choose h hh using fun i ↦ HomogeneousSymbol.exists_forall_dist_coefficient_lt m
    (isClosed_tsupport (θ i)) (hGc i) hε
  choose ψ _ hψ1 hψO using fun i ↦ TestFunction.exists_cutoff_tsupport_subset
    (Ω := ⟨(c i).target, (c i).open_target⟩) (n := ⊤) (θ i).hasCompactSupport.isCompact
    ((c i).isOpen_inter_preimage_symm ((T i).open_baseSet.inter (T' i).open_baseSet))
    (fun y hy ↦ ⟨(θ i).tsupport_subset hy, hθT i (mem_image_of_mem _ hy)⟩) inter_subset_left
  have hψT (i : Fin N) : (c i).symm '' tsupport (ψ i) ⊆ (T i).baseSet :=
    image_subset_iff.2 fun y hy ↦ (hψO i hy).2.1
  have hθT' (i : Fin N) : (c i).symm '' tsupport (θ i) ⊆ (T' i).baseSet :=
    (hθT i).trans inter_subset_right
  set Q := fun i ↦ (c i).sectionChartQuantization (hc i) (T i) (T' i) (θ i) (ψ i) (hθT' i) (hψT i)
    (ClassicalSymbol.ofHomogeneous default (h i))
  have hQ (i : Fin N) : Q i ∈ sectionClassicalPseudodifferentialOperators m :=
    (c i).sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators (hc i) _ _ _ _
      _ _ _
  refine ⟨∑ i, Q i, Submodule.sum_mem _ fun i _ ↦ hQ i, fun i₀ y hy u hu ↦ ?_⟩
  exact (dist_chartFrameReading_sum_le hc T T' hθ hθT hθT' hG hψT
    (fun i y hy ↦ (hψ1 i).self_of_nhdsSet y hy) hε.le hh (hC₁ i₀) (hC₂ i₀) hy hu).trans_lt
    (hεδ i₀)

end Quantization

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
  have hHc (i : Fin N) := continuousOn_chartFrameReading (hc i) (T i) (T' i) (hθT i) hH
  choose δ hδ hδinv using fun i ↦ exists_forall_dist_chartFrameReading_lt_isInvertible (hc i)
    (T i) (T' i) (hθT i) (hHc i) hHb
  choose η hη hηH using fun i ↦ exists_forall_dist_chartFrameReading_lt (T i) (T' i) (hHc i)
    (half_pos (hδ i))
  -- A step `1 / (L + 1)` below every `ηᵢ`.
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ i, 1 / (L + 1 : ℝ) < η i := by
    rcases isEmpty_or_nonempty (Fin N) with hN | hN
    · exact ⟨0, fun i ↦ hN.elim i⟩
    obtain ⟨j, hj⟩ := Finite.exists_min η
    obtain ⟨L, hL⟩ := exists_nat_one_div_lt (hη j)
    exact ⟨L, fun i ↦ hL.trans_le (hj i)⟩
  refine index_sectionChartSobolevExtension_eq_of_chartFrameReading_homotopy hc T T'
    (fun x ↦ hθ x (mem_univ x)) hθT hHh (fun p hp i ↦ ?_) hδ hδinv
    (fun i p hp p' hp' hpp' ↦ hηH i p hp p' hp' (hpp'.trans_lt (hL i))) hP hR hPH hRH hψ hρψ hφ
    hχφ s
  exact ContinuousOn.comp (g := fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
    chartFrameReading (T i) (T' i) (c i) (H q.1) q.2)
    (f := fun z : CoordinateSpace n × CoordinateSpace n ↦ (p, z)) (hHc i)
    (continuousOn_const.prodMk continuousOn_id) fun z hz ↦
      ⟨hp, hz.1, ne_zero_of_mem_unit_sphere ⟨z.2, hz.2⟩⟩

end Index

end TauCeti
