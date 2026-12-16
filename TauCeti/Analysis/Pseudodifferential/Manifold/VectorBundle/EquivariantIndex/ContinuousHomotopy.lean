/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Equivariant
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.PrincipalSymbol
import TauCeti.Analysis.InnerProductSpace.Positive.Relative
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Homotopy
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Approximation
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The equivariant index along continuous homotopies of invariant symbols

Let a compact Lie group `G` act on a compact manifold `M`, preserving a measure `μ` with a smooth
positive density, and on Hermitian bundles `E`, `F` over `M` by fibrewise linear isometries. The
equivariant index `[ker P] - [coker P]` of an equivariant elliptic classical pseudodifferential
operator `P : Γ(E) → Γ(F)` (`TauCeti.sectionChartSobolevEquivariantIndex`) is invariant along
jointly smooth homotopies of principal symbols
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_contDiffOn_homotopy`). This file shows that it
is invariant along homotopies `p ↦ H p` of invariant elliptic symbols that are merely continuous
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy`). Only the ends `H 0` and
`H 1` need to be principal symbols. Straight lines through symbols that are only continuous, such
as the homotopy from the uncut external product of two symbols to its cut-off version, are
homotopies of this kind. This is the equivariant form of
`TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`.

## The argument

Without a group, the intermediate symbols are replaced by nearby smooth ones
(`TauCeti.exists_mem_forall_dist_chartFrameReading_lt`). These need not be invariant, and they
must be: every symbol compared along the way has to be the principal symbol of an equivariant
operator. Averaging over `G` makes them invariant, but an average of symbols close to `H p` need not
be close to `H p` in the chart readings, which the action of `G` moves around. Closeness is
replaced by a condition the action preserves. Call a family `S` *positive relative to* `H p` if

`0 < re ⟪H p (x, ξ) v, S (x, ξ) v⟫` for every nonzero covector `ξ` and every `v ≠ 0`,

for the Hermitian inner products of the fibres of `F`.

* **Positivity is open in the readings.** There are margins `δᵢ > 0`, one for each chart of a
  finite atlas with cutoffs `θᵢ`, such that a family whose readings at unit frequencies over the
  support of `θᵢ` are within `δᵢ` of those of `H p` is positive relative to `H p`, for every
  `p ∈ [0, 1]`. This compares the Hermitian norms of the fibres with the norms of the frames over
  the compact supports of the cutoffs, and uses homogeneity to pass from unit frequencies to all
  covectors.
* **Averaging keeps positivity.** If `H p` is invariant and `σ_m(B)` is positive relative to `H p`,
  then so is the principal symbol of the Haar average of `B`
  (`TauCeti.re_inner_sectionClassicalPrincipalSymbol_pos_of_forall_apply_eq_integral`): it is the
  average of the moved principal symbols of `B`, each of which is positive relative to the moved
  `H p`, that is to `H p` itself, since the action is isometric.
* **Positivity is convex.** If `S₀` and `S₁` are positive relative to `H p`, every point
  `(1 - τ) S₀ + τ S₁` of the segment between them is injective, hence bijective, at nonzero
  covectors.

For each `p ∈ [0, 1]` take a classical operator `B p` with principal symbol within `δᵢ / 2` of
`H p` and its Haar average `Q p`, an equivariant classical operator. For `p` close to `p₀` the
readings of `H p` and `H p₀` are within `δᵢ / 2`, so the principal symbols of `Q p` and `Q p₀` are
both positive relative to `H p₀`. The segment between them consists of elliptic symbols, so `Q p`
and `Q p₀` have the same equivariant index
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_segment`). The equivariant index of `Q p` is
therefore locally constant on `[0, 1]`, hence constant, and the same comparison joins `P` to `Q 0`
and `R` to `Q 1`.

## Main results

* `TauCeti.re_inner_sectionClassicalPrincipalSymbol_pos_of_forall_apply_eq_integral`: Haar
  averaging keeps positivity relative to an invariant family.
* `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy`: the equivariant index
  is invariant along continuous homotopies of invariant elliptic principal symbols.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5, (5.5)–(5.6) (averaging over a compact group) and §6, (6.2) (homotopy invariance of
  the index in the symbol).
-/

public section

noncomputable section

open Bundle Set Metric Filter MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions Topology InnerProductSpace

namespace TauCeti

open Bundle.Trivialization (chartFrameReading chartFrameReading_apply frameReading_apply)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {m : ℝ}

/-! ### Positivity relative to an elliptic family -/

section Positivity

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

omit [ChartedSpace (CoordinateSpace n) M] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℂ V E] [T2Space M] in
/-- The Hermitian norm of `t'⁻¹ z` over the point `c⁻¹ y` is continuous in `(y, z)` over the support
of `θ`. -/
private theorem continuousOn_norm_symmL [ContinuousFiberNorm W F]
    (hθT : c.symm '' tsupport θ ⊆ t'.baseSet) :
    ContinuousOn (fun q : CoordinateSpace n × W ↦ ‖t'.symmL ℂ (c.symm q.1) q.2‖)
      (tsupport θ ×ˢ univ) := by
  have h₁ : ContinuousOn (fun z : M × W ↦ ‖t'.symm z.1 z.2‖) (t'.baseSet ×ˢ univ) :=
    (ContinuousFiberNorm.continuous_norm (F := W) (E := F)).comp_continuousOn t'.continuousOn_symm
  have h₂ : ContinuousOn (fun q : CoordinateSpace n × W ↦ (c.symm q.1, q.2))
      (tsupport θ ×ˢ univ) :=
    ((c.continuousOn_symm.mono θ.tsupport_subset).comp continuousOn_fst
      fun q (hq : q ∈ tsupport θ ×ˢ univ) ↦ hq.1).prodMk continuousOn_snd
  refine (h₁.comp h₂ fun q hq ↦ ⟨hθT (mem_image_of_mem _ hq.1), mem_univ _⟩).congr fun q hq ↦ ?_
  simp only [Function.comp_apply, t'.symmL_apply (hθT (mem_image_of_mem _ hq.1))]

omit [ChartedSpace (CoordinateSpace n) M] [FiniteDimensional ℂ V] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  [T2Space M] in
/-- Over the support of `θ`, the Hermitian norm of `t'⁻¹ z` is at most a constant times `‖z‖`. -/
private theorem exists_forall_norm_symmL_le [ContinuousFiberNorm W F]
    (hθT : c.symm '' tsupport θ ⊆ t'.baseSet) :
    ∃ C, ∀ y ∈ tsupport θ, ∀ z : W, ‖t'.symmL ℂ (c.symm y) z‖ ≤ C * ‖z‖ := by
  obtain ⟨C, hC⟩ := (θ.hasCompactSupport.isCompact.prod
    (isCompact_sphere (0 : W) 1)).exists_bound_of_continuousOn
    ((continuousOn_norm_symmL t' hθT).mono (prod_mono subset_rfl (subset_univ _)))
  refine ⟨C, fun y hy z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · -- Apply the bound on the unit sphere to `z / ‖z‖`.
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h := hC (y, ((‖z‖⁻¹ : ℝ) : ℂ) • z) ⟨hy, by simp [norm_smul, hz]⟩
    rwa [Real.norm_of_nonneg (norm_nonneg _), map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hz'.le), inv_mul_le_iff₀ hz', mul_comm] at h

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
    exact (continuousOn_norm_symmL t' (hθT.trans inter_subset_right)).comp
      ((continuous_fst.comp continuous_snd).continuousOn.prodMk hR)
      fun q (hq : q ∈ S) ↦ ⟨hq.2.1, mem_univ _⟩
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
  · -- Apply the bound to `w / ‖w‖`.
    have hw : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have h := hκS (p, y, u, ((‖w‖⁻¹ : ℝ) : ℂ) • w) ⟨hp, hy, by simpa using hu,
      by simp [norm_smul, hw0]⟩
    rwa [map_smul, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hw.le), le_inv_mul_iff₀ hw, mul_comm] at h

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
  obtain ⟨C, hC⟩ := exists_forall_norm_symmL_le t' (hθT.trans inter_subset_right)
  obtain ⟨κ, hκ, hκH⟩ := exists_pos_forall_mul_norm_le_norm_symmL hc t t' hθT hHc hHb
  refine ⟨κ / (|C| + 1), div_pos hκ (by positivity), fun p hp y hy u hu s hs v hv ↦ ?_⟩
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
  -- So `‖s (x, ξ) v - H p (x, ξ) v‖ ≤ |C| ‖R' - R‖ ‖w‖ < κ ‖w‖ ≤ ‖H p (x, ξ) v‖`.
  have hd : |C| * dist R' R < κ := by
    calc _ ≤ |C| * (κ / (|C| + 1)) := mul_le_mul_of_nonneg_left hs.le (abs_nonneg C)
      _ < κ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg C]
  refine re_inner_pos_of_norm_sub_lt (lt_of_lt_of_le ?_ (hA ▸ hκH p hp y hy u hu w))
  rw [hA, hB, ← map_sub, show R' w - R w = (R' - R) w from rfl]
  calc _ ≤ C * ‖(R' - R) w‖ := hC y hy _
    _ ≤ |C| * (dist R' R * ‖w‖) := by
        rw [dist_eq_norm]
        exact mul_le_mul (le_abs_self C) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          (abs_nonneg C)
    _ < κ * ‖w‖ := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hd hw

omit [T2Space M] in
/-- **Margins of positivity along the homotopy.** Over charts `cᵢ` with cutoffs `θᵢ` and frames
`Tᵢ`, `T'ᵢ`, there are margins `δᵢ > 0` and `η > 0` such that a family whose readings at unit
frequencies over the support of `θᵢ` are within `δᵢ` of those of `H p` is positive relative to
`H p₀` there, whenever `|p - p₀| < η`. -/
private theorem exists_forall_dist_chartFrameReading_lt_re_inner_pos_of_abs_sub_lt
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
cutoffs `θᵢ` whose pullbacks add up to `1`, and let `G`, `s` be positively homogeneous families of
the same degree `m`. If `0 < re ⟪G (x, ξ) v, s (x, ξ) v⟫` for every `v ≠ 0` at the points over the
support of each `θᵢ` and the covectors of the unit frequencies in `cᵢ`, then this holds at every
point and every nonzero covector. -/
private theorem re_inner_pos_of_forall_norm_eq_one
    {N : ℕ} {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    {G s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hG : ∀ x ξ (r : ℝ), 0 < r → G x (r • ξ) = ((r ^ m : ℝ) : ℂ) • G x ξ)
    (hs : ∀ x ξ (r : ℝ), 0 < r → s x (r • ξ) = ((r ^ m : ℝ) : ℂ) • s x ξ)
    (h : ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      ∀ v : E ((c i).symm y), v ≠ 0 → 0 < RCLike.re ⟪G ((c i).symm y)
        ((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) ((c i).symm y))) v,
        s ((c i).symm y)
          ((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) ((c i).symm y))) v⟫_ℂ)
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {v : E x}
    (hv : v ≠ 0) : 0 < RCLike.re ⟪G x ξ v, s x ξ v⟫_ℂ := by
  obtain ⟨i, hx, hxθ⟩ := exists_mem_tsupport_of_sum_cutoffPullback_eq_one hc (hθ x)
  -- Write the point as `cᵢ⁻¹ y` for `y` in the support of `θᵢ`.
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ tsupport (θ i), (c i).symm y = x :=
    ⟨c i x, hxθ, (c i).left_inv hx⟩
  clear hxθ
  have hc₁ : c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) (hc i)
  -- Normalize the frequency of `ξ` in the chart to the unit sphere.
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) ((c i).symm y)).inverse)
  have hη : η ≠ 0 := toDual_symm_comp_inverse_mvfderiv_ne_zero hc₁ hx hξ
  have hr : 0 < ‖η‖ := norm_pos_iff.2 hη
  set u := ‖η‖⁻¹ • η
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hη
  have hηu : η = ‖η‖ • u := (smul_inv_smul₀ hr.ne' η).symm
  have hξξ₁ : ξ = ‖η‖ •
      (innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) ((c i).symm y)) := by
    have h0 : (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) ((c i).symm y)) = ξ :=
      innerSL_toDual_symm_comp_inverse_mvfderiv hc₁ hx ξ
    rw [← h0]
    conv_lhs => rw [hηu]
    rw [map_smul, ContinuousLinearMap.smul_comp]
  -- Back to the covector `ξ` by homogeneity: the inner product scales by `(‖η‖ ^ m) ^ 2`.
  rw [hξξ₁, hG _ _ _ hr, hs _ _ _ hr, LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left,
    inner_smul_right, ← mul_assoc, Complex.conj_ofReal, ← Complex.ofReal_mul, RCLike.re_to_complex,
    Complex.re_ofReal_mul]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hr m) (Real.rpow_pos_of_pos hr m))
    (h i y hy u hu v hv)

omit [∀ x, TopologicalSpace (E x)] [T2Space M] in
/-- **Straight lines of maps positive relative to a bijective family.** If `G` is bijective at
nonzero covectors and the families `S₀`, `S₁` are positive relative to `G`,
`0 < re ⟪G (x, ξ) v, Sᵢ (x, ξ) v⟫` for every nonzero covector `ξ` and every `v ≠ 0`, then
`(1 - τ) S₀ + τ S₁` is bijective at every nonzero covector for `τ ∈ [0, 1]`. -/
private theorem bijective_smul_add_smul_of_forall_re_inner_pos [∀ x, FiniteDimensional ℂ (F x)]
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

end Positivity

/-! ### Averaging over a compact group -/

section Average

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] [NeZero n]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G] [T2Space G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (ν : Measure G)
  [IsProbabilityMeasure ν]
  {α : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {κF : ∀ (g : G) (x : M), F ((α g).symm x) →L[ℂ] F x}
  {κE : ∀ (g : G) (y : M), E y →L[ℂ] E ((α g).symm y)}
  {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

/-- **Averaging keeps positivity relative to an invariant family.** Let `Q` be the average of a
classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` over a compact group `G`
acting through diffeomorphisms `α g` of `M` and fibre maps `κF g x : F_{(α g)⁻¹ x} → F_x` and
`κE g x : E_x → E_{(α g)⁻¹ x}`, for a probability measure `ν`, as in
`integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral` in
the namespace `TauCeti`, where the maps `κF g x` preserve the Hermitian norms. Let `S` be a
family of linear maps `S(x, ξ) : E_x → F_x`, injective at nonzero covectors and invariant:
`κF g x ∘ S((α g)⁻¹ x, ξ ∘ dα_g) ∘ κE g x = S(x, ξ)`. If `0 < re ⟪S(x, ξ) v, σ_m(P)(x, ξ) v⟫` for
every nonzero covector `ξ` and every `v ≠ 0`, then the same holds for `σ_m(Q)`. This is the
positivity that makes the average of an operator with principal symbol close to an invariant
elliptic symbol elliptic: the principal symbol of `Q` is the average of the moved principal symbols
of `P`, each of which is positive relative to `S` by invariance. -/
theorem re_inner_sectionClassicalPrincipalSymbol_pos_of_forall_apply_eq_integral
    (hα : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (α p.1).symm p.2)
    (hκF : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (κF p.1 p.2 (t.symmL ℂ ((α p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (α p.1).symm p.2 ∈ t.baseSet})
    (hκE : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((α p.1).symm p.2)
            (κE p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (α p.1).symm p.2 ∈ t'.baseSet})
    (hσ : ∀ g s y, σ g s ((α g).symm y) = κE g y (s y))
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ∀ s x (φ : F x →L[ℂ] ℂ), φ (Q s x) = ∫ g, φ (κF g x (P (σ g s) ((α g).symm x))) ∂ν)
    (hκFn : ∀ g x (f : F ((α g).symm x)), ‖κF g x f‖ = ‖f‖)
    {S : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hS : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E x),
      κF g x (S ((α g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (α g) ((α g).symm x)))
        (κE g x w)) = S x ξ w)
    (hSi : ∀ x ξ, ξ ≠ 0 → Function.Injective (S x ξ))
    (hpos : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → ∀ v : E x, v ≠ 0 →
      0 < RCLike.re ⟪S x ξ v, sectionClassicalPrincipalSymbol m P x ξ v⟫_ℂ)
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {w : E x}
    (hw : w ≠ 0) : 0 < RCLike.re ⟪S x ξ w, sectionClassicalPrincipalSymbol m Q x ξ w⟫_ℂ := by
  obtain ⟨hint, heq⟩ :=
    integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral
      ν hα hκF hκE hσ hP hQ x ξ w (innerSL ℂ (S x ξ w))
  simp only [innerSL_apply_apply] at hint heq
  -- Each integrand is the inner product of `S` and `σ_m(P)` at the moved point and covector.
  have hg (g : G) : 0 < RCLike.re ⟪S x ξ w, κF g x (sectionClassicalPrincipalSymbol m P
      ((α g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (α g) ((α g).symm x)))
        (κE g x w))⟫_ℂ := by
    have hi (a b : F ((α g).symm x)) : ⟪κF g x a, κF g x b⟫_ℂ = ⟪a, b⟫_ℂ :=
      (⟨(κF g x).toLinearMap, hκFn g x⟩ : F ((α g).symm x) →ₗᵢ[ℂ] F x).inner_map_map a b
    conv_rhs => rw [← hS g x ξ w]
    rw [hi]
    refine hpos _ _ (fun h0 ↦ ?_) _ fun h0 ↦ hw (hSi x ξ hξ ?_)
    · -- The differential of `α g` is onto, so the moved covector vanishes only if `ξ` does.
      obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero hξ
      obtain ⟨u', rfl⟩ :=
        ((α g).mfderivToContinuousLinearEquiv (by simp) ((α g).symm x)).surjective u
      rw [← ContinuousLinearEquiv.coe_coe, Diffeomorph.mfderivToContinuousLinearEquiv_coe] at hu
      exact hu ((ContinuousLinearMap.comp_apply _ _ u').symm.trans
        (by simpa using DFunLike.congr_fun h0 u'))
    · rw [← hS g x ξ w, h0, map_zero, map_zero, map_zero]
  rw [heq, ← integral_re hint, integral_pos_iff_support_of_nonneg (fun g ↦ (hg g).le) hint.re,
    show Function.support _ = univ from eq_univ_of_forall fun g ↦ (hg g).ne', measure_univ]
  exact one_pos

/-- **Equivariant operators positive relative to an invariant homotopy.** Let a compact group `G`
act as in `TauCeti.re_inner_sectionClassicalPrincipalSymbol_pos_of_forall_apply_eq_integral`, the
diffeomorphisms `α g` acting as `g` and the fibre maps `κF g x` as the isometries `Ψ g x`, and let
`p ↦ H p`, `p ∈ [0, 1]`, be a continuous homotopy of invariant elliptic families of linear maps.
Then there are `η > 0` and equivariant classical pseudodifferential operators `Q p`,
`p ∈ [0, 1]`, of order `m` such that the principal symbol of `Q p` is positive relative to `H p₀`
whenever `|p - p₀| < η`: `0 < re ⟪H p₀ (x, ξ) v, σ_m(Q p)(x, ξ) v⟫` for every nonzero covector `ξ`
and every `v ≠ 0`. Each `Q p` is the Haar average of an operator whose principal symbol is close
to `H p` in the readings of a finite atlas. -/
private theorem exists_forall_re_inner_sectionClassicalPrincipalSymbol_pos
    [ContinuousFiberNorm W F] [MulAction G M] [MeasurableMul G] [ν.IsMulLeftInvariant]
    (hα : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (α p.1).symm p.2)
    (hαG : ∀ g x, (α g).symm x = g⁻¹ • x)
    (hκF : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (κF p.1 p.2 (t.symmL ℂ ((α p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (α p.1).symm p.2 ∈ t.baseSet})
    (hκE : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((α p.1).symm p.2)
            (κE p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (α p.1).symm p.2 ∈ t'.baseSet})
    (hσ : ∀ g s y, σ g s ((α g).symm y) = κE g y (s y))
    (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G)
    (hκFΨ : ∀ g (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      κF g x (s ((α g).symm x)) = Ψ g x (s (g⁻¹ • x)))
    (hσΦ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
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
    (hHG : ∀ p ∈ Icc (0 : ℝ) 1, ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
      (w : E x), κF g x (H p ((α g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (α g) ((α g).symm x)))
        (κE g x w)) = H p x ξ w) :
    ∃ η > 0, ∃ Q : Icc (0 : ℝ) 1 →
        (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      (∀ p, Q p ∈ sectionClassicalPseudodifferentialOperators m) ∧
      (∀ p (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, Q p v y = Ψ g y (Q p u (g⁻¹ • y))) ∧
      ∀ p₀ p : Icc (0 : ℝ) 1, |(p : ℝ) - p₀| < η →
        ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → ∀ v : E x, v ≠ 0 →
          0 < RCLike.re ⟪H p₀ x ξ v, sectionClassicalPrincipalSymbol m (Q p) x ξ v⟫_ℂ := by
  -- The fibre maps `κF g x` are the isometries `Ψ g x`.
  have hκFn (g : G) (x : M) (f : F ((α g).symm x)) : ‖κF g x f‖ = ‖f‖ := by
    obtain ⟨s, hs, hsf⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, CoordinateSpace n) W ∞ f
    rw [← hsf, show s ((α g).symm x) = (⟨s, hs⟩ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      ((α g).symm x) from rfl, hκFΨ, LinearIsometry.norm_map]
    exact congrArg (fun z ↦ ‖s z‖) (hαG g x).symm
  -- Charts with cutoffs summing to `1`, each over the base sets of trivializations of `E`, `F`.
  obtain ⟨N, x₀, θ, hθU, hθ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one_of_mem_nhds
    (E := CoordinateSpace n) (M := M)
    (U := fun x ↦ (trivializationAt V E x).baseSet ∩ (trivializationAt W F x).baseSet)
    fun x _ ↦ inter_mem ((trivializationAt V E x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt V E x))
      ((trivializationAt W F x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt W F x))
  have hc (i : Fin N) : chartAt (CoordinateSpace n) (x₀ i) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (x₀ i)
  have hθ' (x : M) := hθ x (mem_univ x)
  have hθT (i : Fin N) := (hθU i).2
  set T := fun i ↦ trivializationAt V E (x₀ i)
  set T' := fun i ↦ trivializationAt W F (x₀ i)
  -- The readings of `H` are continuous, with margins of positivity `δᵢ` along steps `η`.
  have hHc (i : Fin N) : ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading (T i) (T' i) (chartAt (CoordinateSpace n) (x₀ i)) (H q.1) q.2)
      (Icc 0 1 ×ˢ (tsupport (θ i) ×ˢ sphere 0 1)) :=
    (continuousOn_chartFrameReading (hc i) (T i) (T' i) (hθT i) hH).mono
      (prod_mono subset_rfl (prod_mono subset_rfl fun u hu ↦ ne_zero_of_mem_unit_sphere ⟨u, hu⟩))
  obtain ⟨δ, hδ, η, hη, hδη⟩ :=
    exists_forall_dist_chartFrameReading_lt_re_inner_pos_of_abs_sub_lt hc T T' hθT hHc hHb
  -- At each parameter, a classical operator `B p` with principal symbol within `δᵢ` of `H p`.
  choose B hB hBH using fun p : Icc (0 : ℝ) 1 ↦ exists_mem_forall_dist_chartFrameReading_lt hc T T'
    hθ' hθT (hHh p p.property)
    (fun i ↦ (hHc i).comp (continuous_const.prodMk continuous_id).continuousOn
      fun q hq ↦ ⟨p.property, hq⟩) hδ
  -- Its Haar average `Q p`, an equivariant classical operator.
  choose Q hQ hQint hQG using fun p : Icc (0 : ℝ) 1 ↦
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq
      ν hα hκF hκE σ hσ Φ Ψ hκFΨ hσΦ (hB p)
  have hQavg (p : Icc (0 : ℝ) 1) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
      (f : F x →L[ℂ] ℂ) :
      f (Q p s x) = ∫ g, f (κF g x (B p (σ g s) ((α g).symm x))) ∂ν := by
    simp only [hκFΨ]
    exact (hQint p s x f).2
  -- Near `p₀`, the principal symbol of `Q p` is positive relative to `H p₀`.
  have hpos (p₀ p : Icc (0 : ℝ) 1) (hp : |(p : ℝ) - p₀| < η) (x : M)
      (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) (v : E x) (hv : v ≠ 0) :
      0 < RCLike.re ⟪H p₀ x ξ v, sectionClassicalPrincipalSymbol m (Q p) x ξ v⟫_ℂ := by
    refine re_inner_sectionClassicalPrincipalSymbol_pos_of_forall_apply_eq_integral ν hα hκF hκE
      hσ (hB p) (hQavg p) hκFn (hHG p₀ p₀.property) (fun x ξ hξ ↦ (hHb p₀ p₀.property x ξ hξ).1)
      (fun x ξ hξ v hv ↦ ?_) x hξ hv
    exact re_inner_pos_of_forall_norm_eq_one hc hθ' (hHh p₀ p₀.property)
      (fun x ξ r hr ↦ sectionClassicalPrincipalSymbol_smul_covector x ξ hr)
      (fun i y hy u hu ↦ hδη p₀ p₀.property p p.property hp i y hy u hu _ (hBH p i y hy u hu))
      x hξ hv
  exact ⟨η, hη, Q, hQ, hQG, hpos⟩

end Average

/-! ### Homotopy invariance of the equivariant index -/

section Invariance

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [NeZero n]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  (hm : 0 ≤ m)
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [MulAction G M] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G] [T2Space G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [MeasurableMul G]
  (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G)
  (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ) (ν : Measure G) [IsProbabilityMeasure ν]
  [ν.IsMulLeftInvariant]

include ν in
/-- **Homotopy invariance of the equivariant index along continuous homotopies of invariant
principal symbols** (Atiyah–Singer, (6.2), for a compact group). Let a compact Lie group `G` act on
a compact manifold `M` of positive dimension, preserving `μ`, through diffeomorphisms `α g` with
`(α g)⁻¹ x = g⁻¹ • x`, and on the Hermitian bundles `E`, `F` by fibrewise linear isometries `Φ`,
`Ψ`, with strongly continuous representations on `L²(E, μ)` and `L²(F, μ)`. Read the actions
through fibre maps `κF g x : F_{(α g)⁻¹ x} → F_x` and `κE g x : E_x → E_{(α g)⁻¹ x}` smooth in
trivializations jointly in `g` and the point, as for the Haar averages of operators
(`exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq` in
`TauCeti`), and let `ν` be the normalized Haar measure of `G`.

Let `p ↦ H p`, `p ∈ [0, 1]`, be a family of linear maps `H p (x, ξ) : E_x → F_x` indexed by
covectors, positively homogeneous of degree `m` and bijective at every nonzero covector, whose
readings in all trivializations, read in every chart of the maximal atlas, depend continuously on
the parameter, the position and the nonzero frequency, and which are invariant:
`κF g x ∘ H p ((α g)⁻¹ x, ξ ∘ dα_g) ∘ κE g x = H p (x, ξ)`. No smoothness is assumed. If
equivariant elliptic classical pseudodifferential operators `P, R : Γ(E) → Γ(F)` of order `m ≥ 0`
have principal symbols `H 0` and `H 1` at nonzero covectors, then they have the same equivariant
index. This is the equivariant form of
`TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`. -/
theorem sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy
    {α : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
    (hα : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (α p.1).symm p.2)
    (hαG : ∀ g x, (α g).symm x = g⁻¹ • x)
    {κF : ∀ (g : G) (x : M), F ((α g).symm x) →L[ℂ] F x}
    (hκF : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (κF p.1 p.2 (t.symmL ℂ ((α p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (α p.1).symm p.2 ∈ t.baseSet})
    {κE : ∀ (g : G) (y : M), E y →L[ℂ] E ((α g).symm y)}
    (hκE : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((α p.1).symm p.2)
            (κE p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (α p.1).symm p.2 ∈ t'.baseSet})
    (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hσ : ∀ g s y, σ g s ((α g).symm y) = κE g y (s y))
    (hκFΨ : ∀ g (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      κF g x (s ((α g).symm x)) = Ψ g x (s (g⁻¹ • x)))
    (hσΦ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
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
    (hHG : ∀ p ∈ Icc (0 : ℝ) 1, ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
      (w : E x), κF g x (H p ((α g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (α g) ((α g).symm x)))
        (κE g x w)) = H p x ξ w)
    {P R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hRe : IsSectionClassicalElliptic m R)
    (hRG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, R v y = Ψ g y (R u (g⁻¹ • y)))
    (hPH : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol m P x ξ = H 0 x ξ)
    (hRH : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol m R x ξ = H 1 x ξ) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
      hμG hP hPe hΦ hPG hcE hcF =
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
        hμG hR hRe hΦ hRG hcE hcF := by
  obtain ⟨η, hη, Q, hQ, hQG, hpos⟩ := exists_forall_re_inner_sectionClassicalPrincipalSymbol_pos ν
    hα hαG hκF hκE hσ Φ Ψ hκFΨ hσΦ hH hHh hHb hHG
  -- Maps positive relative to `H p₀` are joined by straight lines of bijections.
  have (x : M) : FiniteDimensional ℂ (F x) := LinearEquiv.finiteDimensional
    ((trivializationAt W F x).continuousLinearEquivAt ℂ x
      (FiberBundle.mem_baseSet_trivializationAt W F x)).symm.toLinearEquiv
  have hseg (p₀ : Icc (0 : ℝ) 1)
      {S₀ S₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
      (h₀ : ∀ x ξ, ξ ≠ 0 → ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪H p₀ x ξ v, S₀ x ξ v⟫_ℂ)
      (h₁ : ∀ x ξ, ξ ≠ 0 → ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪H p₀ x ξ v, S₁ x ξ v⟫_ℂ)
      (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
      (hξ : ξ ≠ 0) :=
    bijective_smul_add_smul_of_forall_re_inner_pos (hHb p₀ p₀.property) h₀ h₁ hτ x hξ
  have hself (p : Icc (0 : ℝ) 1) : |(p : ℝ) - p| < η := by simpa using hη
  have hQe (p : Icc (0 : ℝ) 1) : IsSectionClassicalElliptic m (Q p) :=
    isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ by
      simpa using hseg p (hpos p p (hself p)) (hpos p p (hself p)) 0 ⟨le_rfl, zero_le_one⟩ x ξ hξ
  -- The equivariant index of `Q p` is locally constant, hence constant, on `[0, 1]`.
  set f : Icc (0 : ℝ) 1 → contRepRing ℂ G := fun p ↦
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG
      (hQ p) (hQe p) hΦ (hQG p) hcE hcF
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun p₀ ↦ ?_
    filter_upwards [Metric.ball_mem_nhds p₀ hη] with p hp
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq] at hp
    exact (sectionChartSobolevEquivariantIndex_eq_of_segment hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ hm Φ Ψ hμG (hQ p₀) (hQe p₀) (hQ p) (hQe p) hΦ (hQG p₀) (hQG p) hcE hcF
      (hseg p₀ (hpos p₀ p₀ (hself p₀)) (hpos p₀ p hp))).symm
  -- The ends: `P` and `Q 0`, and `R` and `Q 1`, are joined by straight lines of bijections.
  set p₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  set p₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  have hHpos (p : Icc (0 : ℝ) 1) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
      (hξ : ξ ≠ 0) (v : E x) (hv : v ≠ 0) : 0 < RCLike.re ⟪H p x ξ v, H p x ξ v⟫_ℂ := by
    rw [inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 fun h ↦
      hv ((hHb p p.property x ξ hξ).1 (h.trans (map_zero _).symm))) 2
  have hP₀ := sectionChartSobolevEquivariantIndex_eq_of_segment hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hm Φ Ψ hμG hP hPe (hQ p₀) (hQe p₀) hΦ hPG (hQG p₀) hcE hcF
    (hseg p₀ (fun x ξ hξ v hv ↦ by rw [hPH x ξ hξ]; exact hHpos p₀ x ξ hξ v hv)
      (hpos p₀ p₀ (hself p₀)))
  have hR₁ := sectionChartSobolevEquivariantIndex_eq_of_segment hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hm Φ Ψ hμG hR hRe (hQ p₁) (hQe p₁) hΦ hRG (hQG p₁) hcE hcF
    (hseg p₁ (fun x ξ hξ v hv ↦ by rw [hRH x ξ hξ]; exact hHpos p₁ x ξ hξ v hv)
      (hpos p₁ p₁ (hself p₁)))
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  exact hP₀.trans ((hf.apply_eq_of_preconnectedSpace p₀ p₁).trans hR₁.symm)

end Invariance

end TauCeti
