/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Parallel.Estimate
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas
import TauCeti.Analysis.Holder.OpenSet.Zero
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.Geometry.Manifold.Riemannian.ShortCurve
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Hölder sections and parallel transport

Let `V → M` be a real vector bundle with a continuous fibre norm and a continuous connection `∇`
over a compact manifold without boundary with a continuous Riemannian metric. For `0 < α ≤ 1`, this
file characterizes the sections of `V` whose readings in the charts of a finite bundle atlas are
`α`-Hölder by parallel transport: they are the sections `u` for which the parallel transport of
`u (γ 0)` along a `C¹` curve `γ` of small length `ℓ` differs from `u (γ 1)` by `O(ℓ ^ α)`, uniformly
in `γ`. The condition on parallel transport does not refer to the atlas, and the condition on the
readings refers neither to the metrics nor to the connection, so the class of sections depends on
none of these choices.

## Main definitions

* `CovariantDerivative.HasParallelIncrementLE cov α κ δ u`: the difference between `u (γ 1)` and the
  parallel transport of `u (γ 0)` is at most `κ ℓ ^ α` along all `C¹` curves of length `ℓ ≤ δ`.

## Main results

* `TauCeti.FiniteBundleAtlas.exists_forall_isParallelAlong_norm_sub_le_of_norm_coord_sub_le` and
  `TauCeti.FiniteBundleAtlas.exists_forall_norm_coord_sub_le_of_hasParallelIncrementLE`: the
  increments of the chart readings and the parallel increments bound each other at small scales, up
  to a term linear in the distance.
* `TauCeti.FiniteBundleAtlas.memHolderSection_zero_iff_exists_hasParallelIncrementLE`: the
  characterization of `C^{0,α}` sections.
* `TauCeti.HolderSection.exists_forall_hasParallelIncrementLE` and
  `TauCeti.HolderSection.exists_norm_le_mul_add_of_hasParallelIncrementLE`: the norm of `C^{0,α}(V)`
  is equivalent to the supremum of the fibre norms plus the constant in the bound on parallel
  increments.

## The argument

In a chart, the coordinates of a parallel section along a curve of length `ℓ` vary by at most a
multiple of `ℓ`
(`CovariantDerivative.exists_forall_isParallelAlong_norm_sectionCoord_sub_le`), and the endpoints of
the curve are read at distance at most a multiple of `ℓ`. So a bound on the chart increments bounds
the parallel increments. Conversely two nearby points of a chart are joined by a curve of comparable
length (`IsCompact.exists_forall_exists_contMDiff_pathELength_le`), along which the value of `u` at
one point is transported to the other.

## References

* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, for Hölder spaces on compact
  manifolds.
* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer GTM 176 (2018),
  Chapter 4, for connections and parallel transport.
-/

public section

open Bundle FiberBundle Filter Manifold Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

universe u

namespace CovariantDerivative

section Defs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]

/-- **Hölder bounds on parallel increments.** The section `u` of `V` has `α`-Hölder parallel
increments with constant `κ` at scale `δ` if `‖W 1 - u (γ 1)‖ ≤ κ ℓ ^ α` for every `∇`-parallel
section `W` along a curve `γ` on `[0, 1]` of length `ℓ ≤ δ` with `W 0 = u (γ 0)`: the value of `u`
at the end of a short curve is compared with the parallel transport of its value at the start. The
curve is `C¹`, as part of `CovariantDerivative.IsParallelAlong`. -/
def HasParallelIncrementLE (cov : CovariantDerivative I F V) (α : ℝ≥0) (κ δ : ℝ)
    (u : ∀ x, V x) : Prop :=
  ∀ (γ : ℝ → M) (W : ∀ t, V (γ t)), cov.IsParallelAlong γ W 0 1 → W 0 = u (γ 0) →
    pathELength I γ 0 1 ≤ ENNReal.ofReal δ →
      ‖W 1 - u (γ 1)‖ ≤ κ * (pathELength I γ 0 1).toReal ^ (α : ℝ)

variable {cov : CovariantDerivative I F V} {α : ℝ≥0} {κ δ : ℝ} {u : ∀ x, V x}

/-- The defining property of `CovariantDerivative.HasParallelIncrementLE`. -/
theorem hasParallelIncrementLE_iff :
    cov.HasParallelIncrementLE α κ δ u ↔
      ∀ (γ : ℝ → M) (W : ∀ t, V (γ t)), cov.IsParallelAlong γ W 0 1 → W 0 = u (γ 0) →
        pathELength I γ 0 1 ≤ ENNReal.ofReal δ →
          ‖W 1 - u (γ 1)‖ ≤ κ * (pathELength I γ 0 1).toReal ^ (α : ℝ) :=
  Iff.rfl

/-- The bound on parallel increments weakens with a larger constant and a smaller scale. -/
theorem HasParallelIncrementLE.mono (h : cov.HasParallelIncrementLE α κ δ u) {κ' δ' : ℝ}
    (hκ : κ ≤ κ') (hδ : δ' ≤ δ) : cov.HasParallelIncrementLE α κ' δ' u :=
  fun γ W hW h0 hL ↦ (h γ W hW h0 (hL.trans (ENNReal.ofReal_le_ofReal hδ))).trans (by gcongr)

end Defs

end CovariantDerivative

namespace TauCeti.FiniteBundleAtlas

open TauCeti.Manifold CovariantDerivative

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

omit [NormedSpace ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [FiniteDimensional ℝ F] in
/-- One chart in `exists_forall_isParallelAlong_norm_sub_le_of_norm_coord_sub_le`: a bound on the
chart increment of `u` between the endpoints of a curve and on the variation of the coordinates of
`W` gives a bound on `W 1 - u (γ 1)`. -/
private theorem norm_sub_le_of_norm_coord_sub_le (A : FiniteBundleAtlas E M F V) {i : Fin A.n}
    {u : ∀ x, V x} {γ : ℝ → M} {W : ∀ t, V (γ t)} {C₁ C₂ : ℝ≥0} {ℓ B P : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ0 : γ 0 ∈ A.dom i) (hγ1 : γ 1 ∈ A.dom i)
    (hvar : ‖(A.triv i).continuousLinearMapAt ℝ (γ 1) (W 1) - A.coord i u (A.chart i (γ 0))‖ ≤
      C₁ * ℓ * ‖A.coord i u (A.chart i (γ 0))‖)
    (hB : ∀ y ∈ A.image i, ‖A.coord i u y‖ ≤ B)
    (hinc : ‖A.coord i u (A.chart i (γ 1)) - A.coord i u (A.chart i (γ 0))‖ ≤ (C₁ + 1) * P)
    (hC₂ : ∀ v, ‖(A.triv i).symm (γ 1) v‖ ≤ C₂ * ‖v‖) :
    ‖W 1 - u (γ 1)‖ ≤ C₂ * (C₁ + 1) * (P + B * ℓ) := by
  have hb := A.dom_subset_baseSet i hγ1
  have hfib := hC₂ ((A.triv i).continuousLinearMapAt ℝ (γ 1) (W 1 - u (γ 1)))
  rw [← (A.triv i).symmL_apply (R := ℝ) hb, (A.triv i).symmL_continuousLinearMapAt hb, map_sub,
    ← A.coord_chart_eq_continuousLinearMapAt u hγ1] at hfib
  have hB0 := hB _ (A.mem_image.2 ⟨_, hγ0, rfl⟩)
  refine hfib.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C₂.coe_nonneg
  calc _ ≤ C₁ * ℓ * B + (C₁ + 1) * P :=
        (norm_sub_le_norm_sub_add_norm_sub _ (A.coord i u (A.chart i (γ 0))) _).trans
          (add_le_add (hvar.trans (by gcongr)) (by rwa [norm_sub_rev]))
    _ ≤ _ := by nlinarith [mul_nonneg ((norm_nonneg _).trans hB0) hℓ]

omit [NormedSpace ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [FiniteDimensional ℝ F] in
/-- One chart in `exists_forall_norm_coord_sub_le_of_hasParallelIncrementLE`: a bound on
`W 1 - u (γ 1)` and on the variation of the coordinates of `W` gives a bound on the chart increment
of `u` between the endpoints of the curve. -/
private theorem norm_coord_sub_le_of_norm_sub_le (A : FiniteBundleAtlas E M F V) {i : Fin A.n}
    {u : ∀ x, V x} {γ : ℝ → M} {W : ∀ t, V (γ t)} {C₁ C₂ C₃ : ℝ≥0} {d P : ℝ} (hd : 0 ≤ d)
    (hP : 0 ≤ P) (hγ1 : γ 1 ∈ A.dom i)
    (hvar : ‖(A.triv i).continuousLinearMapAt ℝ (γ 1) (W 1) - A.coord i u (A.chart i (γ 0))‖ ≤
      C₁ * ((C₂ + 1) * d) * ‖A.coord i u (A.chart i (γ 0))‖)
    (hinc : ‖W 1 - u (γ 1)‖ ≤ (C₂ + 1) * P)
    (hC₃ : ∀ v, ‖(A.triv i).continuousLinearMapAt ℝ (γ 1) v‖ ≤ C₃ * ‖v‖) :
    ‖A.coord i u (A.chart i (γ 0)) - A.coord i u (A.chart i (γ 1))‖ ≤
      (C₁ + C₃) * (C₂ + 1) * (P + d * ‖A.coord i u (A.chart i (γ 0))‖) := by
  have hfib := hC₃ (W 1 - u (γ 1))
  rw [map_sub, ← A.coord_chart_eq_continuousLinearMapAt u hγ1] at hfib
  set v := ‖A.coord i u (A.chart i (γ 0))‖
  calc _ ≤ C₁ * ((C₂ + 1) * d) * v + C₃ * ((C₂ + 1) * P) := by
        refine (norm_sub_le_norm_sub_add_norm_sub _
          ((A.triv i).continuousLinearMapAt ℝ (γ 1) (W 1)) _).trans (add_le_add ?_ ?_)
        · rwa [norm_sub_rev]
        · exact hfib.trans (by gcongr)
    _ ≤ _ := by
        have h1 : 0 ≤ (C₁ : ℝ) * ((C₂ + 1) * P) := by positivity
        have h2 : 0 ≤ (C₃ : ℝ) * ((C₂ + 1) * (d * v)) := by positivity
        nlinarith

omit [NormedSpace ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- **The fibre norms and the readings of a section bound each other.** -/
theorem exists_forall_norm_coord_le_and_norm_le [ContinuousFiberNorm F V]
    (A : FiniteBundleAtlas E M F V) :
    ∃ C : ℝ≥0, (∀ (u : ∀ x, V x) (B : ℝ), (∀ x, ‖u x‖ ≤ B) →
        ∀ i, ∀ y ∈ A.image i, ‖A.coord i u y‖ ≤ C * B) ∧
      ∀ (u : ∀ x, V x) (B : ℝ), (∀ i, ∀ y ∈ A.image i, ‖A.coord i u y‖ ≤ B) →
        ∀ x, ‖u x‖ ≤ C * B := by
  choose C₁ C₂ h using fun i ↦ (A.triv i).exists_norm_symm_le_and_norm_le_of_isCompact ℝ
    (A.isCompact_closure_dom i) (A.closure_dom_subset_baseSet i)
  obtain ⟨C₁', hC₁⟩ := Finite.exists_le C₁
  obtain ⟨C₂', hC₂⟩ := Finite.exists_le C₂
  -- The value of a section is read back from its reading by the inverse trivialization.
  have hu (u : ∀ x, V x) {i : Fin A.n} {x : M} (hx : x ∈ A.dom i) :
      (A.triv i).symm x (A.coord i u (A.chart i x)) = u x := by
    have hb := A.dom_subset_baseSet i hx
    rw [A.coord_chart_eq_continuousLinearMapAt u hx, ← (A.triv i).symmL_apply (R := ℝ) hb,
      (A.triv i).symmL_continuousLinearMapAt hb]
  refine ⟨max C₁' C₂', fun u B hB i y hy ↦ ?_, fun u B hB x ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
    have h2 := (h i x (subset_closure hx) (A.coord i u (A.chart i x))).2
    rw [hu u hx] at h2
    refine h2.trans (mul_le_mul ?_ (hB x) (norm_nonneg _) (by positivity))
    exact_mod_cast (hC₂ i).trans (le_max_right _ _)
  · obtain ⟨i, hx⟩ := A.exists_mem_dom x
    have h1 := (h i x (subset_closure hx) (A.coord i u (A.chart i x))).1
    rw [hu u hx] at h1
    refine h1.trans (mul_le_mul ?_ (hB i _ (A.mem_image.2 ⟨x, hx, rfl⟩)) (norm_nonneg _)
      (by positivity))
    exact_mod_cast (hC₁ i).trans (le_max_left _ _)

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [ContinuousFiberNorm F V] [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V)
  (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov 0]

omit [ContinuousFiberNorm F V] in
/-- `CovariantDerivative.exists_forall_isParallelAlong_norm_sectionCoord_sub_le` with constants
uniform over the charts of a finite atlas. -/
private theorem exists_forall_isParallelAlong_norm_coord_sub_le {K U : Fin A.n → Set M}
    (hK : ∀ i, IsCompact (K i)) (hU : ∀ i, IsOpen (U i)) (hKU : ∀ i, K i ⊆ U i)
    (hUA : ∀ i, U i ⊆ (A.chart i).source ∩ (A.triv i).baseSet) :
    ∃ C : ℝ≥0, ∃ δ > (0 : ℝ), ∀ i (γ : ℝ → M) (W : ∀ t, V (γ t)), cov.IsParallelAlong γ W 0 1 →
      γ 0 ∈ K i → pathELength 𝓘(ℝ, E) γ 0 1 ≤ ENNReal.ofReal δ →
        γ 1 ∈ U i ∧
        dist (A.chart i (γ 1)) (A.chart i (γ 0)) ≤ C * (pathELength 𝓘(ℝ, E) γ 0 1).toReal ∧
        ‖(A.triv i).continuousLinearMapAt ℝ (γ 1) (W 1) -
            (A.triv i).continuousLinearMapAt ℝ (γ 0) (W 0)‖ ≤
          C * (pathELength 𝓘(ℝ, E) γ 0 1).toReal *
            ‖(A.triv i).continuousLinearMapAt ℝ (γ 0) (W 0)‖ := by
  choose C δ hδ h using fun i ↦ cov.exists_forall_isParallelAlong_norm_sectionCoord_sub_le
    (hK i) (hU i) (hKU i) ((hUA i).trans inter_subset_left) ((hUA i).trans inter_subset_right)
  obtain ⟨C', hC'⟩ := Finite.exists_le C
  obtain ⟨⟨δ', hδ'⟩, hδδ'⟩ := Finite.exists_ge fun i ↦ (⟨δ i, hδ i⟩ : Ioi (0 : ℝ))
  refine ⟨C', δ', hδ', fun i γ W hW h0 hL ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h i γ W hW h0 (hL.trans (ENNReal.ofReal_le_ofReal (hδδ' i)))
  simp only [mfld_simps] at h2
  rw [sectionCoord_apply, sectionCoord_apply] at h3
  have := NNReal.coe_le_coe.2 (hC' i)
  exact ⟨h1, h2.trans (by gcongr), h3.trans (by gcongr)⟩

/-- **Parallel increments are bounded by chart increments.** There is a constant `C` depending on
the atlas, the metrics and the connection only, and for every scale `δ` a scale `δ'`, such that a
section whose chart readings are bounded by `B` and satisfy `‖uᵢ y - uᵢ z‖ ≤ κ |y - z| ^ α` for
`|y - z| ≤ δ` satisfies `‖W 1 - u (γ 1)‖ ≤ C (κ ℓ ^ α + B ℓ)` for all parallel sections `W` with
`W 0 = u (γ 0)` along curves `γ` of length `ℓ ≤ δ'`. -/
theorem exists_forall_isParallelAlong_norm_sub_le_of_norm_coord_sub_le :
    ∃ C : ℝ≥0, ∀ δ > (0 : ℝ), ∃ δ' > (0 : ℝ), ∀ (α : ℝ≥0), α ≤ 1 →
      ∀ (u : ∀ x, V x) (B κ : ℝ), 0 ≤ κ →
      (∀ i, ∀ y ∈ A.image i, ‖A.coord i u y‖ ≤ B) →
      (∀ i, ∀ y ∈ A.image i, ∀ z ∈ A.image i, dist y z ≤ δ →
        ‖A.coord i u y - A.coord i u z‖ ≤ κ * dist y z ^ (α : ℝ)) →
      ∀ (γ : ℝ → M) (W : ∀ t, V (γ t)), cov.IsParallelAlong γ W 0 1 →
        W 0 = u (γ 0) → pathELength 𝓘(ℝ, E) γ 0 1 ≤ ENNReal.ofReal δ' →
          ‖W 1 - u (γ 1)‖ ≤ C * (κ * (pathELength 𝓘(ℝ, E) γ 0 1).toReal ^ (α : ℝ) +
            B * (pathELength 𝓘(ℝ, E) γ 0 1).toReal) := by
  -- Every curve starts in a compact subset of the domain of some chart.
  obtain ⟨D, -, hD, hDx⟩ := A.exists_isOpen_closure_subset_dom id (by simpa using A.iUnion_dom)
  have := A.compactSpace
  obtain ⟨C₁, δ₁, hδ₁, h₁⟩ := A.exists_forall_isParallelAlong_norm_coord_sub_le cov
    (fun i ↦ (isClosed_closure (s := D i)).isCompact) A.isOpen_dom hD
    fun i ↦ subset_inter (A.dom_subset_chart_source i) (A.dom_subset_baseSet i)
  choose C₂ _ h₂ using fun i ↦ (A.triv i).exists_norm_symm_le_and_norm_le_of_isCompact ℝ
    (A.isCompact_closure_dom i) (A.closure_dom_subset_baseSet i)
  obtain ⟨C₂', hC₂⟩ := Finite.exists_le C₂
  refine ⟨C₂' * (C₁ + 1), fun δ hδ ↦ ⟨min δ₁ (δ / (C₁ + 1)), by positivity,
    fun α hα u B κ hκ hB hu γ W hW h0 hL ↦ ?_⟩⟩
  obtain ⟨i, hi⟩ := hDx (γ 0)
  obtain ⟨hγ1, hdist, hvar⟩ := h₁ i γ W hW (subset_closure hi)
    (hL.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  set ℓ := (pathELength 𝓘(ℝ, E) γ 0 1).toReal
  have hℓ0 : 0 ≤ ℓ := ENNReal.toReal_nonneg
  have hℓ : ℓ ≤ δ / (C₁ + 1) := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hL.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  have hγ0 : γ 0 ∈ A.dom i := hD i (subset_closure hi)
  rw [h0, ← A.coord_chart_eq_continuousLinearMapAt u hγ0] at hvar
  have hdist' : dist (A.chart i (γ 1)) (A.chart i (γ 0)) ≤ (C₁ + 1) * ℓ :=
    hdist.trans (by gcongr; exact le_add_of_nonneg_right zero_le_one)
  -- The chart increment of `u` between the endpoints.
  have hinc := hu i _ (A.mem_image.2 ⟨_, hγ1, rfl⟩) _ (A.mem_image.2 ⟨_, hγ0, rfl⟩)
    (hdist'.trans (by rwa [mul_comm, ← le_div_iff₀ (by positivity)]))
  have hpow : dist (A.chart i (γ 1)) (A.chart i (γ 0)) ^ (α : ℝ) ≤ (C₁ + 1) * ℓ ^ (α : ℝ) :=
    (Real.rpow_le_rpow dist_nonneg hdist' α.coe_nonneg).trans (Real.mul_rpow_le_mul_rpow_of_one_le
      (le_add_of_nonneg_left C₁.coe_nonneg) hℓ0 (NNReal.coe_le_one.2 hα))
  have h := A.norm_sub_le_of_norm_coord_sub_le hℓ0 (P := κ * ℓ ^ (α : ℝ)) hγ0 hγ1
    hvar (hB i) (hinc.trans ((mul_le_mul_of_nonneg_left hpow hκ).trans_eq (mul_left_comm _ _ _)))
    fun v ↦ ((h₂ i _ (subset_closure hγ1) v).1).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hC₂ i)) (norm_nonneg v))
  exact_mod_cast h

/-- **Chart increments are bounded by parallel increments.** There is a constant `C` depending on
the atlas, the metrics and the connection only, and for every scale `δ` a scale `δ'`, such that a
section with `α`-Hölder parallel increments with constant `κ` at scale `δ` satisfies
`‖uᵢ y - uᵢ z‖ ≤ C (κ |y - z| ^ α + |y - z| ‖uᵢ y‖)` for all points `y`, `z` of the image of every
chart `i` with `|y - z| ≤ δ'`. -/
theorem exists_forall_norm_coord_sub_le_of_hasParallelIncrementLE :
    ∃ C : ℝ≥0, ∀ δ > (0 : ℝ), ∃ δ' > (0 : ℝ), ∀ (α : ℝ≥0), α ≤ 1 → ∀ (u : ∀ x, V x) (κ : ℝ),
      0 ≤ κ → cov.HasParallelIncrementLE α κ δ u →
      ∀ i, ∀ y ∈ A.image i, ∀ z ∈ A.image i, dist y z ≤ δ' →
        ‖A.coord i u y - A.coord i u z‖ ≤
          C * (κ * dist y z ^ (α : ℝ) + dist y z * ‖A.coord i u y‖) := by
  have hO (i : Fin A.n) : IsOpen ((A.chart i).source ∩ (A.triv i).baseSet) :=
    (A.chart i).open_source.inter (A.triv i).open_baseSet
  have hKO (i : Fin A.n) : closure (A.dom i) ⊆ (A.chart i).source ∩ (A.triv i).baseSet :=
    subset_inter (A.closure_dom_subset_source i) (A.closure_dom_subset_baseSet i)
  obtain ⟨C₁, δ₁, hδ₁, h₁⟩ := A.exists_forall_isParallelAlong_norm_coord_sub_le cov
    A.isCompact_closure_dom hO hKO fun _ ↦ le_rfl
  choose C₂ δ₂ hδ₂ h₂ using fun i ↦
    (A.isCompact_closure_dom i).exists_forall_exists_contMDiff_pathELength_le (hO i) (hKO i)
      inter_subset_left
  choose C₃ h₃ using fun i ↦ (A.triv i).exists_norm_continuousLinearMapAt_le_of_isCompact
    (𝕜 := ℝ) (A.isCompact_closure_dom i) (A.closure_dom_subset_baseSet i)
  obtain ⟨C₂', hC₂⟩ := Finite.exists_le C₂
  obtain ⟨C₃', hC₃⟩ := Finite.exists_le C₃
  obtain ⟨⟨δ₂', hδ₂'⟩, hδ₂δ⟩ := Finite.exists_ge fun i ↦ (⟨δ₂ i, hδ₂ i⟩ : Ioi (0 : ℝ))
  have hδ₂0 : 0 < δ₂' := hδ₂'
  refine ⟨(C₁ + C₃') * (C₂' + 1), fun δ hδ ↦ ⟨min δ₂' (min δ₁ δ / (C₂' + 1)), by positivity,
    fun α hα u κ hκ hu i y hy z hz hyz ↦ ?_⟩⟩
  obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
  obtain ⟨x', hx', rfl⟩ := A.mem_image.1 hz
  -- Join the points by a short curve and transport the value of `u` along it.
  obtain ⟨γ, hγ, rfl, rfl, hγO, hL⟩ := h₂ i x (subset_closure hx) x'
    (A.dom_subset_chart_source i hx') (hyz.trans ((min_le_left _ _).trans (hδ₂δ i)))
  obtain ⟨W, hW0, hWp⟩ := exists_isParallelAlong (cov := cov) hγ
    (fun t ↦ (hγO t).2) (fun t ↦ by simpa using (hγO t).1) 0 (u (γ 0))
  have hW : cov.IsParallelAlong γ W 0 1 := hWp 0 1
  set d := dist (A.chart i (γ 0)) (A.chart i (γ 1))
  have hd0 : 0 ≤ d := dist_nonneg
  have hℓd : pathELength 𝓘(ℝ, E) γ 0 1 ≤ ENNReal.ofReal ((C₂' + 1) * d) := by
    refine hL.trans ?_
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (C₂ i).coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((NNReal.coe_le_coe.2 (hC₂ i)).trans (le_add_of_nonneg_right zero_le_one)) hd0)
  have hℓ := ENNReal.toReal_le_of_le_ofReal (by positivity) hℓd
  have hscale : (C₂' + 1) * d ≤ min δ₁ δ := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact hyz.trans (min_le_right _ _)
  have hvar := (h₁ i γ W hW (subset_closure hx)
    (hℓd.trans (ENNReal.ofReal_le_ofReal (hscale.trans (min_le_left _ _))))).2.2
  have hinc := hasParallelIncrementLE_iff.1 hu γ W hW hW0
    (hℓd.trans (ENNReal.ofReal_le_ofReal (hscale.trans (min_le_right _ _))))
  rw [hW0, ← A.coord_chart_eq_continuousLinearMapAt u hx] at hvar
  have hpow := (Real.rpow_le_rpow ENNReal.toReal_nonneg hℓ α.coe_nonneg).trans
    (Real.mul_rpow_le_mul_rpow_of_one_le (le_add_of_nonneg_left C₂'.coe_nonneg) hd0
      (NNReal.coe_le_one.2 hα))
  have h := A.norm_coord_sub_le_of_norm_sub_le hd0 (P := κ * d ^ (α : ℝ)) (by positivity) hx'
    (hvar.trans (by gcongr))
    (hinc.trans ((mul_le_mul_of_nonneg_left hpow hκ).trans_eq (mul_left_comm _ _ _)))
    fun v ↦ (h₃ i _ (subset_closure hx') v).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hC₃ i)) (norm_nonneg v))
  exact_mod_cast h

/-- The readings of a section with `α`-Hölder parallel increments are bounded. -/
theorem exists_norm_coord_le_of_hasParallelIncrementLE {α : ℝ≥0} (hα : α ≤ 1) {u : ∀ x, V x}
    {κ δ : ℝ} (hδ : 0 < δ) (hu : cov.HasParallelIncrementLE α κ δ u) (i : Fin A.n) :
    ∃ B, 0 ≤ B ∧ ∀ y ∈ A.image i, ‖A.coord i u y‖ ≤ B := by
  obtain ⟨C, hC⟩ := A.exists_forall_norm_coord_sub_le_of_hasParallelIncrementLE cov
  -- Enlarge `κ` to a nonnegative constant.
  set κ' := max κ 0
  have hκ : 0 ≤ κ' := le_max_right κ 0
  obtain ⟨δ', hδ', h'⟩ := hC δ hδ
  have h := h' α hα u κ' hκ (hu.mono (le_max_left κ 0) le_rfl)
  -- Finitely many balls of radius `δ'` centred in the chart image cover it.
  have htb : TotallyBounded (A.image i : Set E) :=
    (A.isCompact_closure_image i).totallyBounded.subset subset_closure
  obtain ⟨t, htA, htf, ht⟩ := totallyBounded_iff_subset.1 htb _ (dist_mem_uniformity hδ')
  obtain ⟨B, hB⟩ := (htf.image fun y ↦ ‖A.coord i u y‖).bddAbove
  refine ⟨max B 0 + C * (κ' * δ' ^ (α : ℝ) + δ' * max B 0), by positivity, fun y hy ↦ ?_⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
  have hzy : dist z y ≤ δ' := (dist_comm z y).trans_le (mem_ofPred.1 hyz).le
  have hzB : ‖A.coord i u z‖ ≤ max B 0 := (hB (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  have hinc := h i z (htA hz) y hy hzy
  calc ‖A.coord i u y‖ ≤ ‖A.coord i u z‖ + ‖A.coord i u z - A.coord i u y‖ := by
        rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub' _ _
    _ ≤ _ := add_le_add hzB (hinc.trans (by gcongr))

/-- **Hölder bounds of the readings from parallel increments.** For every scale `δ` there is a
constant `C` such that a section with `α`-Hölder parallel increments with constant `κ` at scale `δ`,
whose readings are bounded by `B`, has `α`-Hölder readings with constant `C (κ + B)` on the chart
images. -/
theorem exists_forall_holderOnWith_coord_of_hasParallelIncrementLE {α : ℝ≥0} (hα : α ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ (u : ∀ x, V x) (κ B : ℝ≥0), cov.HasParallelIncrementLE α κ δ u →
      ∀ i, (∀ y ∈ A.image i, ‖A.coord i u y‖ ≤ B) →
        HolderOnWith (C * (κ + B)) α (A.coord i u) (A.image i) := by
  obtain ⟨C, hC⟩ := A.exists_forall_norm_coord_sub_le_of_hasParallelIncrementLE cov
  obtain ⟨δ₁, hδ₁, h⟩ := hC δ hδ
  -- At small scales the parallel increments control the chart increments, and at large scales the
  -- bound `B` suffices.
  lift δ₁ to ℝ≥0 using hδ₁.le
  set r := min δ₁ 1
  have hr : 0 < r := lt_min (mod_cast hδ₁) one_pos
  refine ⟨C + 2 * r ^ (-(α : ℝ)), fun u κ B hu i hB ↦ (HolderOnWith.of_dist_lt_of_dist_le
    (K := C * (κ + B)) (D := 2 * B) hr (fun y hy z hz hyz ↦ ?_) fun y hy z hz ↦ ?_).mono_const ?_⟩
  · have hpow := Real.self_le_rpow_of_le_one dist_nonneg
      (hyz.le.trans (NNReal.coe_le_coe.2 (min_le_right _ _))) (NNReal.coe_le_one.2 hα)
    rw [dist_eq_norm]
    refine (h α hα u κ κ.coe_nonneg hu i y hy z hz
      (hyz.le.trans (NNReal.coe_le_coe.2 (min_le_left _ _)))).trans ?_
    push_cast
    rw [mul_assoc, add_mul, mul_comm (B : ℝ)]
    have := hB y hy
    gcongr
  · rw [dist_eq_norm]
    push_cast
    exact (norm_sub_le _ _).trans (by linarith [hB y hy, hB z hz])
  · rw [add_mul, mul_right_comm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left le_add_self zero_le)

/-- The readings of a section with `α`-Hölder parallel increments are `α`-Hölder on the chart
images. -/
theorem exists_holderOnWith_coord_of_hasParallelIncrementLE {α : ℝ≥0} (hα : α ≤ 1)
    {u : ∀ x, V x} {κ δ : ℝ} (hδ : 0 < δ) (hu : cov.HasParallelIncrementLE α κ δ u)
    (i : Fin A.n) : ∃ K : ℝ≥0, HolderOnWith K α (A.coord i u) (A.image i) := by
  obtain ⟨C, hC⟩ := A.exists_forall_holderOnWith_coord_of_hasParallelIncrementLE cov hα hδ
  obtain ⟨B, hB0, hB⟩ := A.exists_norm_coord_le_of_hasParallelIncrementLE cov hα hδ hu i
  lift B to ℝ≥0 using hB0
  exact ⟨_, hC u κ.toNNReal B (hu.mono (Real.le_coe_toNNReal κ) le_rfl) i hB⟩

/-- **`C^{0,α}` sections have Hölder parallel increments.** There are `C` and a scale `δ > 0` such
that every `C^{0,α}` section `w` has `α`-Hölder parallel increments with constant `C ‖w‖` at scale
`δ`. -/
theorem _root_.TauCeti.HolderSection.exists_forall_hasParallelIncrementLE {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ≥0, ∃ δ > (0 : ℝ), ∀ w : HolderSection A 0 α,
      cov.HasParallelIncrementLE α (C * ‖w‖) δ (HolderSection.toSection w) := by
  obtain ⟨C, hC⟩ := A.exists_forall_isParallelAlong_norm_sub_le_of_norm_coord_sub_le cov
  obtain ⟨δ, hδ, h⟩ := hC 1 one_pos
  refine ⟨2 * C, min δ 1, by positivity, fun w ↦ hasParallelIncrementLE_iff.2
    fun γ W hW h0 hL ↦ ?_⟩
  refine (h α hα (HolderSection.toSection w) ‖w‖ ‖w‖ (norm_nonneg w)
    (fun i y hy ↦ HolderSection.norm_coord_toSection_le w i ⟨y, hy⟩) (fun i y hy z hz _ ↦ ?_) γ W hW
    h0 (hL.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))).trans ?_
  · rw [HolderSection.coord_toSection w i ⟨y, hy⟩, HolderSection.coord_toSection w i ⟨z, hz⟩,
      ← dist_eq_norm]
    have := (CkHolderSpaceOn.zeroEquivHolderSpace
      ((w : ∀ i : Fin A.n, CkHolderSpaceOn 0 α (A.image i) F) i)).holderWith_nnnorm.dist_le
        (⟨y, hy⟩ : A.image i) ⟨z, hz⟩
    simp only [CkHolderSpaceOn.zeroEquivHolderSpace_apply, coe_nnNorm,
      LinearIsometryEquiv.norm_map] at this
    exact this.trans (mul_le_mul_of_nonneg_right (HolderSection.norm_component_le w i)
      (by positivity))
  · have hℓ1 : (pathELength 𝓘(ℝ, E) γ 0 1).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal
      zero_le_one (hL.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    have hpow := Real.self_le_rpow_of_le_one ENNReal.toReal_nonneg hℓ1 (NNReal.coe_le_one.2 hα)
    push_cast
    rw [mul_comm (2 : ℝ), mul_assoc, mul_assoc, two_mul]
    gcongr

/-- **The `C^{0,α}` norm is bounded through parallel transport.** For every scale `δ > 0` there is
`C` with `‖w‖ ≤ C (B + κ)` for every `C^{0,α}` section `w` whose fibre norms are bounded by `B` and
which has `α`-Hölder parallel increments with constant `κ` at scale `δ`. -/
theorem _root_.TauCeti.HolderSection.exists_norm_le_mul_add_of_hasParallelIncrementLE {α : ℝ≥0}
    (hα : α ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A 0 α) (B κ : ℝ), 0 ≤ B → 0 ≤ κ →
      (∀ x, ‖HolderSection.toSection w x‖ ≤ B) →
      cov.HasParallelIncrementLE α κ δ (HolderSection.toSection w) → ‖w‖ ≤ C * (B + κ) := by
  obtain ⟨C₀, hC₀, -⟩ := A.exists_forall_norm_coord_le_and_norm_le
  obtain ⟨C, hC⟩ := A.exists_forall_holderOnWith_coord_of_hasParallelIncrementLE cov hα hδ
  refine ⟨C₀ + C * (1 + C₀), fun w B κ hB hκ hwB hw ↦
    HolderSection.norm_le_of_forall_norm_component_le w (by positivity) fun i ↦ ?_⟩
  lift B to ℝ≥0 using hB
  lift κ to ℝ≥0 using hκ
  have hb := hC₀ _ _ hwB i
  have hh := (hC _ κ (C₀ * B) hw i (mod_cast hb)).holderWith
  rw [← CkHolderSpaceOn.zeroEquivHolderSpace.norm_map]
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := C₀ * B) (K := C * (κ + C₀ * B))
    (by positivity) (fun y ↦ ?_) ?_).trans ?_
  · rw [CkHolderSpaceOn.zeroEquivHolderSpace_apply, ← HolderSection.coord_toSection]
    exact hb y y.property
  · convert hh using 1
    funext y
    rw [CkHolderSpaceOn.zeroEquivHolderSpace_apply, ← HolderSection.coord_toSection]
    rfl
  · push_cast
    have : 0 ≤ (C₀ : ℝ) * κ + C * B + C * C₀ * κ := by positivity
    linarith

variable {A cov}

/-- **Hölder sections are characterized by parallel transport.** Let `M` be a manifold with a
continuous Riemannian metric, `V` a bundle over `M` with a continuous fibre norm and `∇` a
continuous connection on `V`. For `0 < α ≤ 1`, a section `u` has `α`-Hölder readings in the charts
of a finite bundle atlas exactly when there are `κ` and `δ > 0` such that the parallel transport of
`u (γ 0)` along any `C¹` curve `γ` of length `ℓ ≤ δ` differs from `u (γ 1)` by at most `κ ℓ ^ α`.
The second condition does not mention the atlas, and the first does not mention the metrics and the
connection. -/
theorem memHolderSection_zero_iff_exists_hasParallelIncrementLE {α : ℝ≥0} (hα₀ : 0 < α)
    (hα : α ≤ 1) {u : ∀ x, V x} :
    A.MemHolderSection 0 α u ↔ ∃ κ, ∃ δ > (0 : ℝ), cov.HasParallelIncrementLE α κ δ u := by
  constructor
  · intro hu
    obtain ⟨w, rfl⟩ := memHolderSection_iff_exists_toSection_eq.1 hu
    obtain ⟨C, δ, hδ, h⟩ := HolderSection.exists_forall_hasParallelIncrementLE A cov hα
    exact ⟨_, δ, hδ, h w⟩
  · rintro ⟨κ, δ, hδ, hu⟩
    have := FiniteDimensional.proper_real E
    exact memHolderSection_zero_of_forall_isCompact (A := A) A hα₀ hα le_rfl fun i K _ hK ↦
      (A.exists_holderOnWith_coord_of_hasParallelIncrementLE cov hα hδ hu i).imp fun _ h ↦
        h.mono hK

end TauCeti.FiniteBundleAtlas
