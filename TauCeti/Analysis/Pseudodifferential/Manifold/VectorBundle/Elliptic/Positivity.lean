/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Homotopy
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Analysis.InnerProductSpace.Positive.Relative
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.UnitFrequency

/-!
# Positivity relative to an elliptic family

Let `H` be a family of linear maps `E_x → F_x` over the cotangent bundle of `M`, with values in a
Hermitian bundle `F`, bijective at nonzero covectors. A family `S` is *positive relative to* `H` if

`0 < re ⟪H (x, ξ) v, S (x, ξ) v⟫` for every nonzero covector `ξ` and every `v ≠ 0`.

Unlike closeness in the chart readings, this condition does not refer to charts or frames, so it
is preserved by changes of coordinates such as the action of a group. This file collects the facts
that let it replace closeness in homotopy arguments.

* **Positivity is open in the readings.** For a continuous homotopy `p ↦ H p`, `p ∈ [0, 1]`, of
  families bijective at nonzero covectors, there are margins `δᵢ > 0` over the cutoffs `θᵢ` of
  finitely many charts and a step `η > 0` such that a family whose readings at unit frequencies over
  the support of `θᵢ` are within `δᵢ` of those of `H p` is positive relative to `H p₀` there,
  whenever `|p - p₀| < η`
  (`TauCeti.exists_forall_dist_chartFrameReading_lt_re_inner_pos_of_abs_sub_lt`).
* **Unit frequencies suffice.** For positively homogeneous families of the same degree, positivity
  at the unit frequencies of charts whose cutoffs add up to `1` gives positivity at every nonzero
  covector (`TauCeti.re_inner_pos_of_forall_norm_eq_one`).
* **Positivity is convex.** If `S₀` and `S₁` are positive relative to `G`, every point
  `(1 - τ) S₀ + τ S₁` of the segment between them is bijective at nonzero covectors
  (`TauCeti.bijective_smul_add_smul_of_forall_re_inner_pos`).
* **Positivity gives ellipticity.** A classical pseudodifferential operator whose principal symbol
  is positive relative to a family bijective at nonzero covectors is elliptic
  (`TauCeti.isSectionClassicalElliptic_of_re_inner_pos`); in particular so is one whose principal
  symbol is positive definite (`TauCeti.isSectionClassicalElliptic_of_re_inner_apply_self_pos`).
-/

public section

open Bundle Set Metric OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

open Bundle.Trivialization (chartFrameReading chartFrameReading_apply frameReading_apply)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {m : ℝ}

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F]

variable [T2Space M]

variable {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  {θ : 𝓓(⟨c.target, c.open_target⟩, ℝ)}

omit [FiniteDimensional ℂ W] [T2Space M] in
include hc in
/-- If `H p` is bijective at nonzero covectors and has continuous readings, then over the support
of `θ` the Hermitian norm of `t'⁻¹ (R w)`, for the reading `R` of `H p` at a unit frequency, is at
least a fixed `κ > 0` times `‖w‖`. -/
private theorem exists_pos_forall_mul_norm_le_norm_symmL [ContinuousFiberNorm W F]
    (hθT : c.symm '' tsupport θ ⊆ t.baseSet ∩ t'.baseSet)
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hHc : ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading t t' c (H q.1) q.2) (Icc 0 1 ×ˢ (tsupport θ ×ˢ sphere 0 1)))
    (hHb : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (H p x ξ)) :
    ∃ κ > 0, ∀ p ∈ Icc (0 : ℝ) 1, ∀ y ∈ tsupport θ, ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      ∀ w : V, κ * ‖w‖ ≤ ‖t'.symmL ℂ (c.symm y) (chartFrameReading t t' c (H p) (y, u) w)‖ := by
  have hc₁ : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hc
  -- A positive minimum over the compact set of parameters, points, unit frequencies and unit `w`.
  set S := Icc (0 : ℝ) 1 ×ˢ (tsupport θ ×ˢ (sphere (0 : CoordinateSpace n) 1 ×ˢ sphere (0 : V) 1))
  have hfS : ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n × V ↦
      ‖t'.symmL ℂ (c.symm q.2.1) (chartFrameReading t t' c (H q.1) (q.2.1, q.2.2.1) q.2.2.2)‖)
      S := by
    have hR : ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n × V ↦
        chartFrameReading t t' c (H q.1) (q.2.1, q.2.2.1) q.2.2.2) S :=
      (hHc.comp (by fun_prop : Continuous fun q : ℝ × CoordinateSpace n × CoordinateSpace n × V ↦
        (q.1, q.2.1, q.2.2.1)).continuousOn
          fun q (hq : q ∈ S) ↦ ⟨hq.1, hq.2.1, hq.2.2.1⟩).clm_apply (by fun_prop)
    -- The fibre norm is continuous through the trivialization `t'`.
    have hx (q) (hq : q ∈ S) : c.symm q.2.1 ∈ t'.baseSet := (hθT (mem_image_of_mem _ hq.2.1)).2
    refine (t'.continuousOn_symm.norm_bundle_of_continuousFiberNorm.comp
      (((c.continuousOn_symm.mono θ.tsupport_subset).comp
        (continuous_fst.comp continuous_snd).continuousOn fun q (hq : q ∈ S) ↦ hq.2.1).prodMk hR)
      fun q hq ↦ ⟨hx q hq, mem_univ _⟩).congr fun q hq ↦ ?_
    simp only [Function.comp_apply, t'.symmL_apply (hx q hq)]
  have hpos : ∀ q ∈ S, (0 : ℝ) <
      ‖t'.symmL ℂ (c.symm q.2.1) (chartFrameReading t t' c (H q.1) (q.2.1, q.2.2.1) q.2.2.2)‖ := by
    rintro ⟨p, y, u, w⟩ ⟨hp, hy, hu, hw⟩
    have hx := hθT (mem_image_of_mem _ hy)
    have hξ : (innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm y)) ≠ 0 := by
      rw [Ne, innerSL_comp_mvfderiv_eq_zero_iff hc₁ (c.map_target (θ.tsupport_subset hy))]
      exact ne_zero_of_mem_unit_sphere ⟨u, hu⟩
    have hw0 : w ≠ 0 := ne_zero_of_mem_unit_sphere ⟨w, hw⟩
    have hv : t.symmL ℂ (c.symm y) w ≠ 0 := fun h ↦ hw0 (by
      rw [← t.continuousLinearMapAt_symmL (R := ℂ) hx.1 w, h, map_zero])
    simp only [chartFrameReading_apply, frameReading_apply, t'.symmL_continuousLinearMapAt hx.2]
    exact norm_pos_iff.2 fun h ↦ hv ((hHb p hp _ _ hξ).1 (h.trans (map_zero _).symm))
  obtain ⟨κ, hκ, hκS⟩ := (isCompact_Icc.prod (θ.hasCompactSupport.isCompact.prod
    ((isCompact_sphere _ _).prod (isCompact_sphere _ _)))).exists_forall_le' hfS hpos
  refine ⟨κ, hκ, fun p hp y hy u hu w ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  · -- Writing `w = ‖w‖ • w₁` with `‖w₁‖ = 1`, linearity reduces the bound to `w₁`.
    have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
    set w₁ : V := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have hnorm : ‖t'.symmL ℂ (c.symm y) (chartFrameReading t t' c (H p) (y, u) w)‖ =
        ‖w‖ * ‖t'.symmL ℂ (c.symm y) (chartFrameReading t t' c (H p) (y, u) w₁)‖ := by
      simp [w₁, norm_smul, hw]
    rw [hnorm, mul_comm κ]
    exact mul_le_mul_of_nonneg_left
      (hκS (p, y, u, w₁) ⟨hp, hy, by simpa using hu, by simp [w₁, norm_smul, hw]⟩) (norm_nonneg w)

omit [T2Space M] in
include hc in
/-- **A uniform margin of positivity.** Let `H p`, `p ∈ [0, 1]`, be a family of linear maps whose
readings in the chart `c` and the frames of `t`, `t'` are continuous over the support of `θ` at
unit frequencies, and which is bijective at nonzero covectors. Then there is `δ > 0` such that every
family `s` whose reading at a unit frequency `u` over the support of `θ` is within `δ` of that of
`H p` satisfies `0 < re ⟪H p (x, ξ) v, s (x, ξ) v⟫` at the point `x` and the covector `ξ` of `u`,
for every `v ≠ 0`, for the Hermitian inner products of the fibres of `F`. -/
private theorem exists_forall_dist_chartFrameReading_lt_re_inner_pos [ContinuousFiberNorm W F]
    (hθT : c.symm '' tsupport θ ⊆ t.baseSet ∩ t'.baseSet)
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hHc : ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading t t' c (H q.1) q.2) (Icc 0 1 ×ˢ (tsupport θ ×ˢ sphere 0 1)))
    (hHb : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (H p x ξ)) :
    ∃ δ > 0, ∀ p ∈ Icc (0 : ℝ) 1, ∀ y ∈ tsupport θ, ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      ∀ s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x,
        dist (chartFrameReading t t' c s (y, u)) (chartFrameReading t t' c (H p) (y, u)) < δ →
        ∀ v : E (c.symm y), v ≠ 0 → 0 < RCLike.re ⟪H p (c.symm y)
          ((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm y))) v,
          s (c.symm y)
            ((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm y))) v⟫_ℂ := by
  -- Over the compact set `c⁻¹ (tsupport θ)`, the fibre norm is at most `C` times that of `W`.
  obtain ⟨C, _, hC'⟩ := t'.exists_norm_symm_le_and_norm_le_of_isCompact ℂ
    (θ.hasCompactSupport.isCompact.image_of_continuousOn
      (c.continuousOn_symm.mono θ.tsupport_subset)) (hθT.trans inter_subset_right)
  have hC (y) (hy : y ∈ tsupport θ) (z : W) : ‖t'.symmL ℂ (c.symm y) z‖ ≤ C * ‖z‖ := by
    rw [t'.symmL_apply (hθT (mem_image_of_mem _ hy)).2]
    exact (hC' _ (mem_image_of_mem _ hy) z).1
  obtain ⟨κ, hκ, hκH⟩ := exists_pos_forall_mul_norm_le_norm_symmL hc t t' hθT hHc hHb
  refine ⟨κ / (C + 1), div_pos hκ (by positivity), fun p hp y hy u hu s hs v hv ↦ ?_⟩
  have hx := hθT (mem_image_of_mem _ hy)
  set ξ := (innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm y))
  set w := t.continuousLinearMapAt ℂ (c.symm y) v
  have hvw : t.symmL ℂ (c.symm y) w = v := t.symmL_continuousLinearMapAt hx.1 v
  have hw : 0 < ‖w‖ := norm_pos_iff.2 fun h ↦ hv (by rw [← hvw, h, map_zero])
  -- In the frames, `H p (x, ξ) v = t'⁻¹ (R w)` and `s (x, ξ) v = t'⁻¹ (R' w)`.
  have hA : H p (c.symm y) ξ v =
      t'.symmL ℂ (c.symm y) (chartFrameReading t t' c (H p) (y, u) w) := by
    rw [chartFrameReading_apply, frameReading_apply, hvw, t'.symmL_continuousLinearMapAt hx.2]
  have hB : s (c.symm y) ξ v = t'.symmL ℂ (c.symm y) (chartFrameReading t t' c s (y, u) w) := by
    rw [chartFrameReading_apply, frameReading_apply, hvw, t'.symmL_continuousLinearMapAt hx.2]
  set R := chartFrameReading t t' c (H p) (y, u)
  set R' := chartFrameReading t t' c s (y, u)
  -- So `‖s (x, ξ) v - H p (x, ξ) v‖ ≤ C ‖R' - R‖ ‖w‖ < κ ‖w‖ ≤ ‖H p (x, ξ) v‖`.
  have hd : C * dist R' R < κ := by
    calc _ ≤ C * (κ / (C + 1)) := mul_le_mul_of_nonneg_left hs.le C.coe_nonneg
      _ < κ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [C.coe_nonneg]
  refine re_inner_pos_of_norm_sub_lt (lt_of_lt_of_le ?_ (hA ▸ hκH p hp y hy u hu w))
  rw [hA, hB, ← map_sub, ← sub_apply]
  calc _ ≤ C * ‖(R' - R) w‖ := hC y hy _
    _ ≤ C * (dist R' R * ‖w‖) := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) C.coe_nonneg
    _ < κ * ‖w‖ := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hd hw

omit [T2Space M] in
/-- **Margins of positivity along the homotopy.** Over charts `cᵢ` with cutoffs `θᵢ` and frames
`Tᵢ`, `T'ᵢ`, there are margins `δᵢ > 0` and `η > 0` such that a family whose readings at unit
frequencies over the support of `θᵢ` are within `δᵢ` of those of `H p` is positive relative to
`H p₀` there, whenever `|p - p₀| < η`. -/
theorem exists_forall_dist_chartFrameReading_lt_re_inner_pos_of_abs_sub_lt
    [ContinuousFiberNorm W F] {N : ℕ} {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    (T : Fin N → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
    (T' : Fin N → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet)
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hHc : ∀ i, ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading (T i) (T' i) (c i) (H q.1) q.2)
      (Icc 0 1 ×ˢ (tsupport (θ i) ×ˢ sphere 0 1)))
    (hHb : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (H p x ξ)) :
    ∃ δ : Fin N → ℝ, (∀ i, 0 < δ i) ∧ ∃ η > 0, ∀ p₀ ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1,
      |p - p₀| < η → ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      ∀ s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x,
        dist (chartFrameReading (T i) (T' i) (c i) s (y, u))
          (chartFrameReading (T i) (T' i) (c i) (H p) (y, u)) < δ i →
        ∀ v : E ((c i).symm y), v ≠ 0 → 0 < RCLike.re ⟪H p₀ ((c i).symm y)
          ((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) ((c i).symm y))) v,
          s ((c i).symm y)
            ((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) ((c i).symm y))) v⟫_ℂ := by
  -- Margins `δᵢ` at each `p₀`, and a step `η` over which the readings of `H` move by `< δᵢ / 2`.
  choose δ hδ hδH using fun i ↦
    exists_forall_dist_chartFrameReading_lt_re_inner_pos (hc i) (T i) (T' i) (hθT i) (hHc i) hHb
  choose η' hη' hη'H using fun i ↦
    exists_forall_dist_chartFrameReading_lt (T i) (T' i) (hHc i) (half_pos (hδ i))
  obtain ⟨η, hηη', hη⟩ : ∃ η, (∀ i, η < η' i) ∧ 0 < η :=
    (Filter.eventually_all.2 (fun i ↦ nhdsWithin_le_nhds (gt_mem_nhds (hη' i)))
      |>.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨fun i ↦ δ i / 2, fun i ↦ half_pos (hδ i), η, hη,
    fun p₀ hp₀ p hp hpp i y hy u hu s hs ↦ hδH i p₀ hp₀ y hy u hu s ?_⟩
  calc _ ≤ dist (chartFrameReading (T i) (T' i) (c i) s (y, u))
          (chartFrameReading (T i) (T' i) (c i) (H p) (y, u)) +
        dist (chartFrameReading (T i) (T' i) (c i) (H p) (y, u))
          (chartFrameReading (T i) (T' i) (c i) (H p₀) (y, u)) := dist_triangle _ _ _
    _ < δ i / 2 + δ i / 2 := add_lt_add hs (hη'H i p hp p₀ hp₀ (hpp.trans (hηη' i)) y hy u hu)
    _ = δ i := add_halves _

omit [∀ x, TopologicalSpace (E x)] in
/-- **Positivity at unit frequencies gives positivity at every covector.** Let `cᵢ` be charts with
cutoffs `θᵢ`, and let `G`, `s` be positively homogeneous families of the same degree `m`. If
`0 < re ⟪G (x, ξ) v, s (x, ξ) v⟫` for every `v ≠ 0` at the points over the support of each `θᵢ` and
the covectors of the unit frequencies in `cᵢ`, then this holds at every nonzero covector at each
point where the pullbacks of the cutoffs add up to `1`. -/
theorem re_inner_pos_of_forall_norm_eq_one
    {N : ℕ} {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    {G s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hG : ∀ x ξ (r : ℝ), 0 < r → G x (r • ξ) = ((r ^ m : ℝ) : ℂ) • G x ξ)
    (hs : ∀ x ξ (r : ℝ), 0 < r → s x (r • ξ) = ((r ^ m : ℝ) : ℂ) • s x ξ)
    (h : ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      ∀ v : E ((c i).symm y), v ≠ 0 → 0 < RCLike.re ⟪G ((c i).symm y)
        ((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) ((c i).symm y))) v,
        s ((c i).symm y)
          ((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) ((c i).symm y))) v⟫_ℂ)
    {x : M} (hθ : ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {v : E x} (hv : v ≠ 0) :
    0 < RCLike.re ⟪G x ξ v, s x ξ v⟫_ℂ := by
  obtain ⟨i, y, hy, rfl, u, hu, r, hr, hξr⟩ :=
    exists_mem_tsupport_eq_smul_innerSL_comp_mvfderiv hc hθ hξ
  -- Back to the covector `ξ` by homogeneity: the inner product scales by `(r ^ m) ^ 2`.
  have hpos := h i y hy u hu v hv
  have hrm : 0 < r ^ m := Real.rpow_pos_of_pos hr m
  rw [hξr, hG _ _ _ hr, hs _ _ _ hr]
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    RCLike.re_to_complex, Complex.re_ofReal_mul] at hpos ⊢
  exact mul_pos hrm (mul_pos hrm hpos)

omit [∀ x, TopologicalSpace (E x)] [T2Space M] in
/-- **Straight lines of maps positive relative to a bijective family.** If `G` is bijective at
nonzero covectors and the families `S₀`, `S₁` are positive relative to `G`,
`0 < re ⟪G (x, ξ) v, Sᵢ (x, ξ) v⟫` for every nonzero covector `ξ` and every `v ≠ 0`, then
`(1 - τ) S₀ + τ S₁` is bijective at every nonzero covector for `τ ∈ [0, 1]`. -/
theorem bijective_smul_add_smul_of_forall_re_inner_pos [∀ x, FiniteDimensional ℂ (F x)]
    {G S₀ S₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hG : ∀ x ξ, ξ ≠ 0 → Function.Bijective (G x ξ))
    (h₀ : ∀ x ξ, ξ ≠ 0 → ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪G x ξ v, S₀ x ξ v⟫_ℂ)
    (h₁ : ∀ x ξ, ξ ≠ 0 → ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪G x ξ v, S₁ x ξ v⟫_ℂ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Bijective ((1 - τ : ℂ) • S₀ x ξ + (τ : ℂ) • S₁ x ξ) := by
  refine bijective_of_re_inner_pos (hG x ξ hξ) fun v hv ↦ ?_
  -- Positivity relative to `G` is convex.
  have h₀v := h₀ x ξ hξ v hv
  have h₁v := h₁ x ξ hξ v hv
  simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right,
    map_add, ← Complex.ofReal_one, ← Complex.ofReal_sub, RCLike.re_to_complex,
    Complex.re_ofReal_mul] at h₀v h₁v ⊢
  rcases hτ.2.lt_or_eq with hlt | rfl
  · nlinarith [mul_pos (sub_pos.2 hlt) h₀v, mul_nonneg hτ.1 h₁v.le]
  · simpa using h₁v

/-- **Positivity relative to a bijective family gives ellipticity.** If `S` is bijective at
nonzero covectors and the principal symbol of `P : Γ(E) → Γ(F)` of order `m` is positive relative
to `S`, `0 < re ⟪S (x, ξ) v, σ_m(P)(x, ξ) v⟫` for every nonzero covector `ξ` and every `v ≠ 0`, then
`P` is elliptic of order `m`. -/
theorem isSectionClassicalElliptic_of_re_inner_pos [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
    [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {S : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hS : ∀ x ξ, ξ ≠ 0 → Function.Bijective (S x ξ))
    (hP : ∀ x ξ, ξ ≠ 0 → ∀ v : E x, v ≠ 0 →
      0 < RCLike.re ⟪S x ξ v, sectionClassicalPrincipalSymbol m P x ξ v⟫_ℂ) :
    IsSectionClassicalElliptic m P :=
  isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦
    have : FiniteDimensional ℂ (F x) := VectorBundle.finiteDimensional ℂ W F x
    bijective_of_re_inner_pos (hS x ξ hξ) (hP x ξ hξ)

/-- **A positive definite principal symbol is elliptic.** If the principal symbol of
`P : Γ(F) → Γ(F)` of order `m` satisfies `0 < re ⟪σ_m(P)(x, ξ) v, v⟫` for every nonzero covector
`ξ` and every `v ≠ 0`, then `P` is elliptic of order `m`. This is positivity relative to the
identity. -/
theorem isSectionClassicalElliptic_of_re_inner_apply_self_pos
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [VectorBundle ℝ W F]
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : ∀ x ξ, ξ ≠ 0 → ∀ v : F x, v ≠ 0 →
      0 < RCLike.re ⟪sectionClassicalPrincipalSymbol m P x ξ v, v⟫_ℂ) :
    IsSectionClassicalElliptic m P :=
  isSectionClassicalElliptic_of_re_inner_pos (S := fun _ _ ↦ LinearMap.id)
    (fun _ _ _ ↦ Function.bijective_id) fun x ξ hξ v hv ↦ by
      simpa only [LinearMap.id_apply, inner_re_symm] using hP x ξ hξ v hv

end TauCeti
