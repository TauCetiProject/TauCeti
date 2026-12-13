/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Reading
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Approximation

/-!
# Approximation of continuous families by principal symbols

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres. Let `G` be a family of linear maps `G(x, ξ) : E_x → F_x` indexed by
covectors `ξ ∈ T*ₓM`, positively homogeneous of degree `m`, and fix charts `cᵢ` with cutoffs `θᵢ`
whose pullbacks add up to `1`, each over the base sets of trivializations of `E` and `F`. If the
readings of `G` in these charts and frames (`Bundle.Trivialization.chartFrameReading`) are
continuous at unit frequencies over the supports of the `θᵢ`, then `G` is approximated in all these
readings by the principal symbol of a classical pseudodifferential operator of order `m`
(`TauCeti.exists_mem_forall_dist_chartFrameReading_lt`). The family `G` itself need not be smooth.

## The argument

In each chart, the readings of `G` at unit frequencies are approximated by homogeneous symbols
(`TauCeti.HomogeneousSymbol.exists_forall_dist_coefficient_lt`), and the sum of their chart
quantizations is a classical operator. Read in one chart, its principal symbol is the sum over all
charts of the approximating symbols, transported by the changes of frames and of frequencies between
the charts and cut off by the `θᵢ`. These changes are bounded on the compact overlaps, so small
errors in every chart give small errors in every reading.

## Main results

* `TauCeti.exists_mem_forall_dist_chartFrameReading_lt`: a positively homogeneous family whose
  readings at unit frequencies are continuous is approximated, in every chart of a partition of
  unity, by the principal symbol of a classical pseudodifferential operator.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (principal symbols of operators on manifolds).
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

open Bundle.Trivialization (frameReading frameReading_apply frameReading_apply_eq_coordChangeL
  chartFrameReading chartFrameReading_apply chartFrameReading_of_mem chartFrameReading_smul)

/-! ### Approximation by quantized symbols -/

section Bounds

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
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hη
  have hηu : ‖η‖ • u = η := smul_inv_smul₀ hr.ne' η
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
  choose C₂ hC₂ using fun i₀ i ↦ exists_forall_norm_toDual_symm_comp_inverse_mvfderiv_rpow_le
    (IsManifold.maximalAtlas_subset_of_le (by simp) (hc i₀))
    (IsManifold.maximalAtlas_subset_of_le (by simp) (hc i))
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
private theorem norm_frameReading_sectionClassicalPrincipalSymbol_sub_smul_le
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
    ‖frameReading ℂ t₀ t₀' x
        (sectionClassicalPrincipalSymbol m (c.sectionChartQuantization hc t t' θ ψ hθ hψ
          (ClassicalSymbol.ofHomogeneous default h)) x ξ -
          ((c.cutoffPullback hc θ 1 x : ℝ) : ℂ) • G x ξ) v‖ ≤
      |c.cutoffPullback hc θ 1 x| * ‖(t'.coordChangeL ℂ t₀' x : W →L[ℂ] W)‖ *
        ‖(t₀.coordChangeL ℂ t x : V →L[ℂ] V)‖ *
        (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x).inverse)‖ ^ m * ε) * ‖v‖ := by
  by_cases h0 : c.cutoffPullback hc θ 1 x = 0
  · -- Off the support of the cutoff both terms vanish.
    simp [h0, sectionClassicalPrincipalSymbol_sectionChartQuantization_ofHomogeneous_of_eq_zero hc
      t t' hθ hψ hψθ h h0]
  have hxs : x ∈ c.source := by_contra fun hxs ↦ h0 (c.cutoffPullback_apply_of_notMem hc _ _ hxs)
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
  -- In the frames `t`, `t'`, `Q` reads as `θ(c x) h(c x, η)` and `G` as its chart reading.
  have hQ : frameReading ℂ t t' x (sectionClassicalPrincipalSymbol m Q x ξ) =
      ((θ (c x) : ℝ) : ℂ) • h.coefficient (c x, η) := by
    ext w
    rw [frameReading_apply, sectionClassicalPrincipalSymbol_sectionChartQuantization_ofHomogeneous
      hc t t' hθ hψ hψθ h hxs, t.continuousLinearMapAt_symmL hb.1, map_smul,
      ← t'.symmL_apply (R := ℂ) hb.2, t'.continuousLinearMapAt_symmL hb.2]
    rfl
  have hGr : frameReading ℂ t t' x (G x ξ) = chartFrameReading t t' c G (c x, η) := by
    rw [chartFrameReading_of_mem t t' G hxs, hξη]
  -- The difference is the error `D` between the changes of frames.
  have hdiff : frameReading ℂ t₀ t₀' x (sectionClassicalPrincipalSymbol m Q x ξ -
      ((c.cutoffPullback hc θ 1 x : ℝ) : ℂ) • G x ξ) v =
      ((θ (c x) : ℝ) : ℂ) • t'.coordChangeL ℂ t₀' x (D (t₀.coordChangeL ℂ t x v)) := by
    rw [frameReading_apply_eq_coordChangeL ℂ t t' t₀ t₀' ⟨hx₀, hb.1⟩ ⟨hb.2, hx₀'⟩, map_sub,
      map_smul, hQ, hGr, c.cutoffPullback_one_apply_of_mem hc _ hxs, ← smul_sub, _root_.smul_apply,
      map_smul]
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
        (∑ i, (c i).sectionChartQuantization (hc i) (T i) (T' i) (θ i) (ψ i)
          ((hθT i).trans inter_subset_right) (hψT i)
          (ClassicalSymbol.ofHomogeneous default (h i)))) (y, u))
      (chartFrameReading (T i₀) (T' i₀) (c i₀) G (y, u)) ≤ (∑ i, |C₁ i| * |C₂ i|) * ε := by
  set Q := fun i ↦ (c i).sectionChartQuantization (hc i) (T i) (T' i) (θ i) (ψ i)
    ((hθT i).trans inter_subset_right) (hψT i) (ClassicalSymbol.ofHomogeneous default (h i))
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
  have hsplit : chartFrameReading (T i₀) (T' i₀) (c i₀) (sectionClassicalPrincipalSymbol m
      (∑ i, Q i)) (y, u) - chartFrameReading (T i₀) (T' i₀) (c i₀) G (y, u) =
      ∑ i, frameReading ℂ (T i₀) (T' i₀) x (sectionClassicalPrincipalSymbol m (Q i) x ξ -
        (((c i).cutoffPullback (hc i) (θ i) 1 x : ℝ) : ℂ) • G x ξ) := by
    rw [chartFrameReading_apply, chartFrameReading_apply, ← map_sub, ← map_sum,
      Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul,
      sectionClassicalPrincipalSymbol_sum Finset.univ fun i _ ↦
        (c i).sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators (hc i) _ _ _
          _ _ _ _]
  rw [hsplit, sum_apply, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_frameReading_sectionClassicalPrincipalSymbol_sub_smul_le (hc i) (T i) (T' i)
    ((hθT i).trans inter_subset_right) (hψT i) (hψθ i) (hθT i) (h i) hG (hh i) (T i₀) (T' i₀) hx₀.1
    hx₀.2 hξ v).trans ?_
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
theorem exists_mem_forall_dist_chartFrameReading_lt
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
  obtain ⟨ε, hεδ, hε⟩ : ∃ ε, (∀ i₀, (∑ i, |C₁ i₀ i| * |C₂ i₀ i|) * ε < δ i₀) ∧ 0 < ε :=
    (Filter.eventually_all.2 (fun i₀ ↦ nhdsWithin_le_nhds
      (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).eventually
        (gt_mem_nhds (hδ i₀)))) |>.and (self_mem_nhdsWithin (a := 0) (s := Ioi 0))).exists
  -- Homogeneous symbols within `ε` of the readings of `G`, and their chart quantizations.
  choose h hh using fun i ↦ HomogeneousSymbol.exists_forall_dist_coefficient_lt m
    (isClosed_tsupport (θ i)) (hGc i) hε
  choose ψ _ hψ1 hψO using fun i ↦ TestFunction.exists_cutoff_tsupport_subset
    (Ω := ⟨(c i).target, (c i).open_target⟩) (n := ⊤) (θ i).hasCompactSupport.isCompact
    (((c i).isOpen_inter_preimage_symm ((T i).open_baseSet.inter (T' i).open_baseSet)).mem_nhdsSet.2
      fun y hy ↦ ⟨(θ i).tsupport_subset hy, hθT i (mem_image_of_mem _ hy)⟩) (θ i).tsupport_subset
  have hψT (i : Fin N) : (c i).symm '' tsupport (ψ i) ⊆ (T i).baseSet :=
    image_subset_iff.2 fun y hy ↦ (hψO i hy).2.1
  set Q := fun i ↦ (c i).sectionChartQuantization (hc i) (T i) (T' i) (θ i) (ψ i)
    ((hθT i).trans inter_subset_right) (hψT i) (ClassicalSymbol.ofHomogeneous default (h i))
  have hQ (i : Fin N) : Q i ∈ sectionClassicalPseudodifferentialOperators m :=
    (c i).sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators (hc i) _ _ _ _
      _ _ _
  refine ⟨∑ i, Q i, Submodule.sum_mem _ fun i _ ↦ hQ i, fun i₀ y hy u hu ↦ ?_⟩
  exact (dist_chartFrameReading_sum_le hc T T' hθ hθT hG hψT
    (fun i y hy ↦ (hψ1 i).self_of_nhdsSet y hy) hε.le hh (hC₁ i₀) (hC₂ i₀) hy hu).trans_lt
    (hεδ i₀)

end Quantization

end TauCeti
