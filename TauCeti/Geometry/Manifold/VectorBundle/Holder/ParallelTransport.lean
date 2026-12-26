/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Parallel.Estimate
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Basic
import TauCeti.Analysis.Holder.OpenSet.Zero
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

* `TauCeti.FiniteBundleAtlas.exists_forall_norm_sub_le_of_coord` and
  `TauCeti.FiniteBundleAtlas.exists_forall_norm_coord_sub_le_of_hasParallelIncrementLE`: the
  increments of the chart readings and the parallel increments bound each other at small scales, up
  to a term linear in the distance.
* `TauCeti.FiniteBundleAtlas.memHolderSection_zero_iff_exists_hasParallelIncrementLE`: the
  characterization of `C^{0,α}` sections.

## The argument

In a chart, the coordinates of a parallel section along a curve of length `ℓ` vary by at most a
multiple of `ℓ`
(`CovariantDerivative.exists_forall_isParallelAlong_norm_sectionCoord_sub_le`), and the endpoints of
the curve are read at distance at most a multiple of `ℓ`. So a bound on the chart increments bounds
the parallel increments. Conversely two nearby points of a chart are joined by a curve of comparable
length (`TauCeti.Manifold.exists_forall_exists_contMDiff_pathELength_le`), along which the value of
`u` at one point is transported to the other.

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

/-- The reading of a section in chart `i` at the chart point of `x ∈ A.dom i` is its coordinate in
the trivialization of chart `i`. -/
private theorem TauCeti.FiniteBundleAtlas.coord_chart_eq_continuousLinearMapAt {E : Type u}
    [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] (A : FiniteBundleAtlas E M F V) {i : Fin A.n}
    (u : ∀ x, V x) {x : M} (hx : x ∈ A.dom i) :
    A.coord i u (A.chart i x) = (A.triv i).continuousLinearMapAt ℝ x (u x) := by
  rw [A.coord_chart u hx, (A.triv i).continuousLinearMapAt_apply_of_mem
    (R := ℝ) (A.dom_subset_baseSet i hx)]

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

namespace CovariantDerivative

section Defs

variable [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]

/-- **Hölder bounds on parallel increments.** The section `u` of `V` has `α`-Hölder parallel
increments with constant `κ` at scale `δ` if `‖W 1 - u (γ 1)‖ ≤ κ ℓ ^ α` for every `∇`-parallel
section `W` along a curve `γ` on `[0, 1]` of length `ℓ ≤ δ` with `W 0 = u (γ 0)`: the value of `u`
at the end of a short curve is compared with the parallel transport of its value at the start. The
curve is `C¹`, as part of `CovariantDerivative.IsParallelAlong`. -/
def HasParallelIncrementLE (cov : CovariantDerivative 𝓘(ℝ, E) F V) (α : ℝ≥0) (κ δ : ℝ)
    (u : ∀ x, V x) : Prop :=
  ∀ (γ : ℝ → M) (W : ∀ t, V (γ t)), cov.IsParallelAlong γ W 0 1 → W 0 = u (γ 0) →
    pathELength 𝓘(ℝ, E) γ 0 1 ≤ ENNReal.ofReal δ →
      ‖W 1 - u (γ 1)‖ ≤ κ * (pathELength 𝓘(ℝ, E) γ 0 1).toReal ^ (α : ℝ)

variable {cov : CovariantDerivative 𝓘(ℝ, E) F V} {α : ℝ≥0} {κ δ : ℝ} {u : ∀ x, V x}

/-- The defining property of `CovariantDerivative.HasParallelIncrementLE`. -/
theorem hasParallelIncrementLE_iff :
    cov.HasParallelIncrementLE α κ δ u ↔
      ∀ (γ : ℝ → M) (W : ∀ t, V (γ t)), cov.IsParallelAlong γ W 0 1 → W 0 = u (γ 0) →
        pathELength 𝓘(ℝ, E) γ 0 1 ≤ ENNReal.ofReal δ →
          ‖W 1 - u (γ 1)‖ ≤ κ * (pathELength 𝓘(ℝ, E) γ 0 1).toReal ^ (α : ℝ) :=
  Iff.rfl

/-- The bound on parallel increments weakens with a larger constant and a smaller scale. -/
theorem HasParallelIncrementLE.mono (h : cov.HasParallelIncrementLE α κ δ u) {κ' δ' : ℝ}
    (hκ : κ ≤ κ') (hδ : δ' ≤ δ) : cov.HasParallelIncrementLE α κ' δ' u :=
  fun γ W hW h0 hL ↦ (h γ W hW h0 (hL.trans (ENNReal.ofReal_le_ofReal hδ))).trans (by gcongr)

end Defs

end CovariantDerivative

namespace TauCeti.FiniteBundleAtlas

open TauCeti.Manifold CovariantDerivative

/-- For `α ≤ 1`, a factor `C + 1` leaves the power `α` at the cost of at most itself. -/
private theorem add_one_mul_rpow_le (C : ℝ≥0) {d : ℝ} (hd : 0 ≤ d) {α : ℝ≥0} (hα : α ≤ 1) :
    ((C + 1) * d) ^ (α : ℝ) ≤ (C + 1) * d ^ (α : ℝ) := by
  rw [Real.mul_rpow (by positivity) hd]
  gcongr
  exact Real.rpow_le_self_of_one_le (le_add_of_nonneg_left C.coe_nonneg) (by exact_mod_cast hα)

omit [NormedSpace ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [FiniteDimensional ℝ F] in
/-- One chart in `exists_forall_norm_sub_le_of_coord`: a bound on the chart increment of `u` between
the endpoints of a curve and on the variation of the coordinates of `W` gives a bound on
`W 1 - u (γ 1)`. -/
private theorem norm_sub_le_of_norm_coord_sub_le (A : FiniteBundleAtlas E M F V) {i : Fin A.n}
    {u : ∀ x, V x} {γ : ℝ → M} {W : ∀ t, V (γ t)} {C₁ C₂ : ℝ≥0} {ℓ B P : ℝ} (hℓ : 0 ≤ ℓ)
    (_ : 0 ≤ P) (hγ0 : γ 0 ∈ A.dom i) (hγ1 : γ 1 ∈ A.dom i)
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
    (_ : 0 ≤ P) (hγ1 : γ 1 ∈ A.dom i)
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
  rw [sectionCoord_apply, sectionCoord_apply] at h3
  have := NNReal.coe_le_coe.2 (hC' i)
  exact ⟨h1, h2.trans (by gcongr), h3.trans (by gcongr)⟩

/-- **Parallel increments are bounded by chart increments.** There is a constant `C` depending on
the atlas, the metrics and the connection only, such that a section whose chart readings are bounded
by `B` and satisfy `‖uᵢ y - uᵢ z‖ ≤ κ |y - z| ^ α` at a small scale satisfies
`‖W 1 - u (γ 1)‖ ≤ C (κ ℓ ^ α + B ℓ)` for all parallel sections `W` with `W 0 = u (γ 0)` along
curves `γ` of small length `ℓ`. -/
theorem exists_forall_norm_sub_le_of_coord :
    ∃ C : ℝ≥0, ∀ (α : ℝ≥0), α ≤ 1 → ∀ (u : ∀ x, V x) (B κ δ : ℝ), 0 ≤ κ → 0 < δ →
      (∀ i, ∀ y ∈ A.image i, ‖A.coord i u y‖ ≤ B) →
      (∀ i, ∀ y ∈ A.image i, ∀ z ∈ A.image i, dist y z ≤ δ →
        ‖A.coord i u y - A.coord i u z‖ ≤ κ * dist y z ^ (α : ℝ)) →
      ∃ δ' > (0 : ℝ), ∀ (γ : ℝ → M) (W : ∀ t, V (γ t)), cov.IsParallelAlong γ W 0 1 →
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
  refine ⟨C₂' * (C₁ + 1), fun α hα u B κ δ hκ hδ hB hu ↦
    ⟨min δ₁ (δ / (C₁ + 1)), by positivity, fun γ W hW h0 hL ↦ ?_⟩⟩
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
    (Real.rpow_le_rpow dist_nonneg hdist' α.coe_nonneg).trans (add_one_mul_rpow_le C₁ hℓ0 hα)
  have h := A.norm_sub_le_of_norm_coord_sub_le hℓ0 (P := κ * ℓ ^ (α : ℝ)) (by positivity) hγ0 hγ1
    hvar (hB i) (hinc.trans ((mul_le_mul_of_nonneg_left hpow hκ).trans_eq (mul_left_comm _ _ _)))
    fun v ↦ ((h₂ i _ (subset_closure hγ1) v).1).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hC₂ i)) (norm_nonneg v))
  exact_mod_cast h

/-- **Chart increments are bounded by parallel increments.** There is a constant `C` depending on
the atlas, the metrics and the connection only, such that a section with `α`-Hölder parallel
increments with constant `κ` at a small scale satisfies
`‖uᵢ y - uᵢ z‖ ≤ C (κ |y - z| ^ α + |y - z| ‖uᵢ y‖)` for all close points `y`, `z` of the image of
every chart `i`. -/
theorem exists_forall_norm_coord_sub_le_of_hasParallelIncrementLE :
    ∃ C : ℝ≥0, ∀ (α : ℝ≥0), α ≤ 1 → ∀ (u : ∀ x, V x) (κ δ : ℝ), 0 ≤ κ → 0 < δ →
      cov.HasParallelIncrementLE α κ δ u →
      ∃ δ' > (0 : ℝ), ∀ i, ∀ y ∈ A.image i, ∀ z ∈ A.image i, dist y z ≤ δ' →
        ‖A.coord i u y - A.coord i u z‖ ≤
          C * (κ * dist y z ^ (α : ℝ) + dist y z * ‖A.coord i u y‖) := by
  have hO (i : Fin A.n) : IsOpen ((A.chart i).source ∩ (A.triv i).baseSet) :=
    (A.chart i).open_source.inter (A.triv i).open_baseSet
  have hKO (i : Fin A.n) : closure (A.dom i) ⊆ (A.chart i).source ∩ (A.triv i).baseSet :=
    subset_inter (A.closure_dom_subset_source i) (A.closure_dom_subset_baseSet i)
  obtain ⟨C₁, δ₁, hδ₁, h₁⟩ := A.exists_forall_isParallelAlong_norm_coord_sub_le cov
    A.isCompact_closure_dom hO hKO fun _ ↦ le_rfl
  choose C₂ δ₂ hδ₂ h₂ using fun i ↦ exists_forall_exists_contMDiff_pathELength_le
    (A.isCompact_closure_dom i) (hO i) (hKO i) inter_subset_left
  choose C₃ h₃ using fun i ↦ (A.triv i).exists_norm_continuousLinearMapAt_le_of_isCompact
    (𝕜 := ℝ) (A.isCompact_closure_dom i) (A.closure_dom_subset_baseSet i)
  obtain ⟨C₂', hC₂⟩ := Finite.exists_le C₂
  obtain ⟨C₃', hC₃⟩ := Finite.exists_le C₃
  obtain ⟨⟨δ₂', hδ₂'⟩, hδ₂δ⟩ := Finite.exists_ge fun i ↦ (⟨δ₂ i, hδ₂ i⟩ : Ioi (0 : ℝ))
  have hδ₂0 : 0 < δ₂' := hδ₂'
  refine ⟨(C₁ + C₃') * (C₂' + 1), fun α hα u κ δ hκ hδ hu ↦
    ⟨min δ₂' (min δ₁ δ / (C₂' + 1)), by positivity, fun i y hy z hz hyz ↦ ?_⟩⟩
  obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
  obtain ⟨x', hx', rfl⟩ := A.mem_image.1 hz
  -- Join the points by a short curve and transport the value of `u` along it.
  obtain ⟨γ, hγ, rfl, rfl, hγO, hL⟩ := h₂ i x (subset_closure hx) x'
    (A.dom_subset_chart_source i hx') (hyz.trans ((min_le_left _ _).trans (hδ₂δ i)))
  obtain ⟨W, hW0, hWC, hWp⟩ := exists_contMDiff_alongMap_eq_zero (cov := cov) hγ
    (fun t ↦ (hγO t).2) (fun t ↦ by simpa using (hγO t).1) 0 (u (γ 0))
  have hW : cov.IsParallelAlong γ W 0 1 := ⟨hWC.contMDiffOn, fun t _ ↦ hWp t⟩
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
    (add_one_mul_rpow_le C₂' hd0 hα)
  have h := A.norm_coord_sub_le_of_norm_sub_le hd0 (P := κ * d ^ (α : ℝ)) (by positivity) hx'
    (hvar.trans (by gcongr))
    (hinc.trans ((mul_le_mul_of_nonneg_left hpow hκ).trans_eq (mul_left_comm _ _ _)))
    fun v ↦ (h₃ i _ (subset_closure hx') v).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hC₃ i)) (norm_nonneg v))
  exact_mod_cast h

/-- The readings of a section with `α`-Hölder parallel increments are bounded. -/
theorem exists_norm_coord_le_of_hasParallelIncrementLE {α : ℝ≥0} (hα : α ≤ 1) {u : ∀ x, V x}
    {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hu : cov.HasParallelIncrementLE α κ δ u) (i : Fin A.n) :
    ∃ B, 0 ≤ B ∧ ∀ y ∈ A.image i, ‖A.coord i u y‖ ≤ B := by
  obtain ⟨C, hC⟩ := A.exists_forall_norm_coord_sub_le_of_hasParallelIncrementLE cov
  obtain ⟨δ', hδ', h⟩ := hC α hα u κ δ hκ hδ hu
  -- Finitely many balls of radius `δ'` centred in the chart image cover it.
  have htb : TotallyBounded (A.image i : Set E) :=
    (A.isCompact_closure_image i).totallyBounded.subset subset_closure
  obtain ⟨t, htA, htf, ht⟩ := totallyBounded_iff_subset.1 htb _ (dist_mem_uniformity hδ')
  obtain ⟨B, hB⟩ := (htf.image fun y ↦ ‖A.coord i u y‖).bddAbove
  refine ⟨max B 0 + C * (κ * δ' ^ (α : ℝ) + δ' * max B 0), by positivity, fun y hy ↦ ?_⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
  have hzy : dist z y ≤ δ' := (dist_comm z y).trans_le (mem_ofPred.1 hyz).le
  have hzB : ‖A.coord i u z‖ ≤ max B 0 := (hB (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  have hinc := h i z (htA hz) y hy hzy
  calc ‖A.coord i u y‖ ≤ ‖A.coord i u z‖ + ‖A.coord i u z - A.coord i u y‖ := by
        rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub' _ _
    _ ≤ _ := add_le_add hzB (hinc.trans (by gcongr))

/-- The readings of a section with `α`-Hölder parallel increments are `α`-Hölder on the chart
images. -/
theorem exists_holderOnWith_coord_of_hasParallelIncrementLE {α : ℝ≥0} (hα : α ≤ 1)
    {u : ∀ x, V x} {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) (hu : cov.HasParallelIncrementLE α κ δ u)
    (i : Fin A.n) : ∃ K : ℝ≥0, HolderOnWith K α (A.coord i u) (A.image i) := by
  obtain ⟨C, hC⟩ := A.exists_forall_norm_coord_sub_le_of_hasParallelIncrementLE cov
  obtain ⟨δ₁, hδ₁, h⟩ := hC α hα u κ δ hκ hδ hu
  obtain ⟨B, hB0, hB⟩ := A.exists_norm_coord_le_of_hasParallelIncrementLE cov hα hκ hδ hu i
  set r := min δ₁ 1
  have hr : 0 < r := lt_min hδ₁ one_pos
  have hK : 0 ≤ C * (κ + B) + 2 * B / r ^ (α : ℝ) := by positivity
  refine ⟨(C * (κ + B) + 2 * B / r ^ (α : ℝ)).toNNReal, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  rw [Real.coe_toNNReal _ hK, dist_eq_norm, add_mul]
  rcases le_or_gt (dist y z) r with hyz | hyz
  · -- At small scales the parallel increments control the chart increments.
    have hpow := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg (hyz.trans (min_le_right _ _))
      α.coe_nonneg (NNReal.coe_le_one.2 hα)
    rw [Real.rpow_one] at hpow
    refine (h i y hy z hz (hyz.trans (min_le_left _ _))).trans
      (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [mul_assoc, add_mul, mul_comm B]
    have := hB y hy
    gcongr
  · -- At large scales the bound `B` suffices.
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc ‖A.coord i u y - A.coord i u z‖ ≤ 2 * B :=
          (norm_sub_le _ _).trans (by linarith [hB y hy, hB z hz])
      _ = 2 * B / r ^ (α : ℝ) * r ^ (α : ℝ) := by field_simp
      _ ≤ _ := by gcongr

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
    choose f hf using memHolderSection_iff.1 hu
    have hfi (i : Fin A.n) : ‖f i‖ ≤ ∑ i, ‖f i‖ :=
      Finset.single_le_sum (fun i _ ↦ norm_nonneg (f i)) (Finset.mem_univ i)
    set B := ∑ i, ‖f i‖
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ norm_nonneg (f i)
    obtain ⟨C, hC⟩ := A.exists_forall_norm_sub_le_of_coord cov
    obtain ⟨δ, hδ, h⟩ := hC α hα u B B 1 hB one_pos
      (fun i y hy ↦ by
        rw [← hf i ⟨y, hy⟩]
        exact ((f i).norm_apply_le _).trans (hfi i))
      (fun i y hy z hz _ ↦ by
        rw [← hf i ⟨y, hy⟩, ← hf i ⟨z, hz⟩, ← dist_eq_norm]
        have := (CkHolderSpaceOn.zeroEquivHolderSpace (f i)).holderWith_nnnorm.dist_le
          (⟨y, hy⟩ : A.image i) ⟨z, hz⟩
        simp only [CkHolderSpaceOn.zeroEquivHolderSpace_apply, coe_nnNorm,
          LinearIsometryEquiv.norm_map] at this
        exact this.trans (mul_le_mul_of_nonneg_right (hfi i) (by positivity)))
    refine ⟨C * (B + B), min δ 1, by positivity, fun γ W hW h0 hL ↦ ?_⟩
    refine (h γ W hW h0 (hL.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))).trans ?_
    have hℓ1 : (pathELength 𝓘(ℝ, E) γ 0 1).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal
      zero_le_one (hL.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    have hpow := Real.rpow_le_rpow_of_exponent_ge' ENNReal.toReal_nonneg hℓ1 α.coe_nonneg
      (NNReal.coe_le_one.2 hα)
    rw [Real.rpow_one] at hpow
    rw [mul_assoc, add_mul]
    gcongr
  · rintro ⟨κ, δ, hδ, hu⟩
    refine memHolderSection_iff.2 fun i ↦ ?_
    obtain ⟨K, hK⟩ := A.exists_holderOnWith_coord_of_hasParallelIncrementLE cov hα
      (le_max_right κ 0) hδ (hu.mono (le_max_left κ 0) le_rfl) i
    have hbdd : Bornology.IsBounded (A.image i : Set E) :=
      (A.isCompact_closure_image i).isBounded.subset subset_closure
    exact ⟨CkHolderSpaceOn.zeroEquivHolderSpace.symm (HolderSpace.ofHolderOnWith hα₀ hbdd hK),
      fun y ↦ by
        rw [CkHolderSpaceOn.zeroEquivHolderSpace_symm_apply, HolderSpace.ofHolderOnWith_apply]⟩

end TauCeti.FiniteBundleAtlas
