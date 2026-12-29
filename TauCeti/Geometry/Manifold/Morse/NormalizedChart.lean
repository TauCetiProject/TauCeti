/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Morse.Lemma
public import TauCeti.Geometry.Manifold.Morse.ModelTransport
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Normalized Morse charts

A `TauCeti.MorseChart` writes a function near a nondegenerate critical point as
`f y = f x + (1/2) Σᵢ wᵢ (L (ψ y))ᵢ²` with unordered weights `wᵢ = ±1`. This file reorders
the coordinates so that the negative weights come first, divides by `√2`, and takes Euclidean
coordinates. The result is a partial diffeomorphism `ψ` onto an open subset of
`EuclideanSpace ℝ (Fin m)`, `m = dim M`, centred at the critical point, in which

`f y = f x - Σ_{i < λ} (ψ y)ᵢ² + Σ_{i ≥ λ} (ψ y)ᵢ²`

on the whole source, where `λ` is the manifold Morse index. Through the boundaryless model
transport this holds for every boundaryless model, not only for self-modelled manifolds. This is
the coordinate form in which handles are attached to sublevel sets.

As a first application, a nondegenerate critical point of index `0` is a strict local minimum,
and one of index `dim M` is a strict local maximum. For every other index, there are curves
through the critical point, smooth near the parameter `0`, along which `f` takes values below and
above the critical value; in dimension two this is the index-one saddle model
`f = f x - u² + v²`.

## Main declarations

* `TauCeti.MorseChart.normalizedCoord`: the reordered, rescaled Euclidean coordinates of a Morse
  chart, with `TauCeti.MorseChart.inner_normalizedCoord`: their Euclidean inner product is half
  the dot product of the chart coordinates.
* `TauCeti.MorseChart.normalizedChart`: a Morse chart as a partial diffeomorphism into Euclidean
  space, with `TauCeti.MorseChart.eq_quadratic_normalizedChart` its sum-of-squares equation and
  `TauCeti.MorseChart.abs_sub_le_norm_normalizedChart_sq` the resulting bound
  `|f y - f x| ≤ ‖ψ y‖²`, an equality `f y = f x - ‖ψ y‖²` on the negative plane
  (`TauCeti.MorseChart.apply_eq_sub_norm_normalizedChart_sq`).
* `TauCeti.MorseChart.forall_coord_eq_zero_iff_normalizedChart` and
  `TauCeti.MorseChart.norm_coord_le_sqrt_two_mul_norm_normalizedChart`: the unstable slice and the
  size of the coordinates of a Morse chart, read in its normalized chart.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.exists_normalized_morseChart`: the normalized
  Morse lemma on a manifold with an arbitrary boundaryless model.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.exists_normalized_morseChart_subset`: a
  normalized Morse chart with source inside a prescribed neighbourhood of the critical point.
* `TauCeti.exists_pairwise_disjoint_normalized_morseCharts`: normalized Morse charts with pairwise
  disjoint sources at finitely many nondegenerate critical points of a Hausdorff manifold.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.exists_saddle_chart_of_finrank_eq_two`: the
  index-one normal form in dimension two.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.exists_saddle_curves`: curves through a critical
  point of index strictly between `0` and `dim M`, smooth near it, along which the function is
  below and above its critical value.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.eventually_lt_of_manifoldMorseIndex_eq_zero` and
  `TauCeti.IsManifoldNondegenerateCriticalPoint.eventually_lt_of_manifoldMorseIndex_eq_finrank`:
  strict local extrema at critical points of extreme index.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Lemma 2.2.
-/

public section

open Function Set Topology Filter
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace MorseChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {x : M}
  (φ : MorseChart E f x)

/-- Sorting the coordinates of a Morse chart by weight puts the `λ` negative weights first,
where `λ` is the Morse index. -/
theorem weight_sort_apply (i : Fin (Module.finrank ℝ E)) :
    φ.weight (Tuple.sort φ.weight i) =
      if i.val < manifoldMorseIndex 𝓘(ℝ, E) f x then -1 else 1 := by
  classical
  have hcard : (Finset.univ.filter fun j ↦ (φ.weight ∘ Tuple.sort φ.weight) j < 0).card =
      manifoldMorseIndex 𝓘(ℝ, E) f x := by
    rw [← φ.ncard_weight_neg, ← Set.ncard_coe_finset]
    simpa using Set.ncard_preimage_of_injective_subset_range (s := {j | φ.weight j < 0})
      (Tuple.sort φ.weight).injective (by simp)
  have hlt := Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := i) (a := (0 : ℝ))
    (Tuple.monotone_sort φ.weight)
  rw [hcard, comp_apply] at hlt
  rcases φ.weight_eq_neg_one_or_eq_one (Tuple.sort φ.weight i) with h | h <;>
    · rw [h] at hlt ⊢
      split_ifs <;> norm_num at hlt ⊢
      omega

variable [FiniteDimensional ℝ E]

/-- The normalized linear coordinates of a Morse chart: the coordinates `L` of the chart, sorted
so that the negative weights come first, divided by `√2`, and read in Euclidean space. -/
noncomputable def normalizedCoord : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (φ.coord.trans ((LinearEquiv.funCongrLeft ℝ ℝ (Tuple.sort φ.weight)).trans
    ((LinearEquiv.smulOfNeZero ℝ _ (√2)⁻¹ (by positivity)).trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv)))
    |>.toContinuousLinearEquiv

/-- The `i`-th normalized coordinate is the `σ i`-th chart coordinate divided by `√2`, where `σ`
sorts the weights increasingly. -/
@[simp]
theorem normalizedCoord_apply (v : E) (i : Fin (Module.finrank ℝ E)) :
    φ.normalizedCoord v i = (√2)⁻¹ * φ.coord v (Tuple.sort φ.weight i) := by
  simp [normalizedCoord, LinearEquiv.funCongrLeft_apply]

/-- In normalized coordinates the quadratic form `(1/2) Σᵢ wᵢ (L v)ᵢ²` of a Morse chart is the
signed sum of squares of its Morse index. -/
theorem sum_ite_mul_normalizedCoord_sq (v : E) :
    ∑ i, (if i.val < manifoldMorseIndex 𝓘(ℝ, E) f x then -1 else 1) *
        φ.normalizedCoord v i ^ 2 =
      (2 : ℝ)⁻¹ * ∑ i, φ.weight i * φ.coord v i ^ 2 := by
  rw [Finset.mul_sum, ← Equiv.sum_comp (Tuple.sort φ.weight)
    fun j ↦ (2 : ℝ)⁻¹ * (φ.weight j * φ.coord v j ^ 2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [normalizedCoord_apply, ← φ.weight_sort_apply, mul_pow, inv_pow,
    Real.sq_sqrt zero_le_two]
  ring

/-- The Euclidean inner product of normalized coordinates is half the dot product of the
coordinates of the Morse chart. -/
theorem inner_normalizedCoord (a b : E) :
    inner ℝ (φ.normalizedCoord a) (φ.normalizedCoord b) = 2⁻¹ * (φ.coord a ⬝ᵥ φ.coord b) := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  rw [PiLp.inner_apply, dotProduct, Finset.mul_sum,
    ← Equiv.sum_comp (Tuple.sort φ.weight) fun j ↦ 2⁻¹ * (φ.coord a j * φ.coord b j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [normalizedCoord_apply, RCLike.inner_apply, conj_trivial, ← h2]
  ring

/-- A Morse chart in normalized coordinates, as a partial diffeomorphism onto an open subset of
Euclidean space. In these coordinates `f` is `f x` plus the signed sum of squares of its Morse
index (`TauCeti.MorseChart.eq_quadratic_normalizedChart`). -/
noncomputable def normalizedChart :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ where
  toPartialEquiv := (φ.toChart.transHomeomorph φ.normalizedCoord.toHomeomorph).toPartialEquiv
  open_source := (φ.toChart.transHomeomorph φ.normalizedCoord.toHomeomorph).open_source
  open_target := (φ.toChart.transHomeomorph φ.normalizedCoord.toHomeomorph).open_target
  contMDiffOn_toFun :=
    φ.normalizedCoord.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas φ.mem_maximalAtlas)
  contMDiffOn_invFun :=
    (contMDiffOn_symm_of_mem_maximalAtlas φ.mem_maximalAtlas).comp
      φ.normalizedCoord.symm.contDiff.contMDiff.contMDiffOn fun _ hv ↦ hv

/-- The normalized chart has the same source as the Morse chart. -/
@[simp]
theorem normalizedChart_source : φ.normalizedChart.source = φ.toChart.source :=
  (rfl)

/-- The target of the normalized chart is the target of the Morse chart in normalized
coordinates. -/
@[simp]
theorem normalizedChart_target :
    φ.normalizedChart.target = φ.normalizedCoord.symm ⁻¹' φ.toChart.target :=
  (rfl)

/-- The normalized chart is the Morse chart followed by the normalized linear coordinates. -/
@[simp]
theorem normalizedChart_apply (y : M) : φ.normalizedChart y = φ.normalizedCoord (φ.toChart y) :=
  (rfl)

/-- The inverse of the normalized chart undoes the normalized coordinates, then the chart. -/
@[simp]
theorem normalizedChart_symm_apply (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    φ.normalizedChart.toPartialEquiv.symm v = φ.toChart.symm (φ.normalizedCoord.symm v) :=
  (rfl)

/-- The normalized chart is centred at the critical point. -/
theorem normalizedChart_apply_self : φ.normalizedChart x = 0 := by
  simp

/-- The critical point is the only point of the source with normalized coordinates `0`. -/
theorem normalizedChart_eq_zero_iff {y : M} (hy : y ∈ φ.toChart.source) :
    φ.normalizedChart y = 0 ↔ y = x := by
  rw [normalizedChart_apply, map_eq_zero_iff _ φ.normalizedCoord.injective,
    φ.toChart_eq_zero_iff hy]

/-- **The normalized Morse lemma.** On the whole source of a Morse chart,
`f y = f x - Σ_{i < λ} (ψ y)ᵢ² + Σ_{i ≥ λ} (ψ y)ᵢ²` in the normalized chart `ψ`, where `λ` is the
Morse index. -/
theorem eq_quadratic_normalizedChart {y : M} (hy : y ∈ φ.toChart.source) :
    f y = f x + ∑ i, (if i.val < manifoldMorseIndex 𝓘(ℝ, E) f x then -1 else 1) *
      φ.normalizedChart y i ^ 2 := by
  rw [normalizedChart_apply, sum_ite_mul_normalizedCoord_sq, φ.eq_quadratic y hy]

/-- **The normalized Morse lemma at a prescribed level and index**, in the form of the normal-form
hypothesis on a chart into Euclidean space: if `f x = c` and the Morse index at `x` is `m`, then
`f y = c - Σ_{i < m} (ψ y)ᵢ² + Σ_{i ≥ m} (ψ y)ᵢ²` on the source of the normalized chart `ψ`. -/
theorem eq_quadratic_normalizedChart_of_eq {c : ℝ} (hx : f x = c) {m : ℕ}
    (hm : manifoldMorseIndex 𝓘(ℝ, E) f x = m) :
    ∀ y ∈ φ.normalizedChart.toOpenPartialHomeomorph.source, f y = c + ∑ i,
      (if i.val < m then -1 else 1) * φ.normalizedChart.toOpenPartialHomeomorph y i ^ 2 := by
  intro y hy
  rw [← hx, ← hm]
  exact φ.eq_quadratic_normalizedChart (φ.normalizedChart_source ▸ hy)

/-- On the source of a Morse chart, `f` differs from its critical value by at most the squared
norm of the normalized coordinates: `|f y - f x| ≤ ‖ψ y‖²`, with equality on the coordinate axes
of `ψ`. -/
theorem abs_sub_le_norm_normalizedChart_sq {y : M} (hy : y ∈ φ.toChart.source) :
    |f y - f x| ≤ ‖φ.normalizedChart y‖ ^ 2 := by
  rw [φ.eq_quadratic_normalizedChart hy, add_sub_cancel_left, EuclideanSpace.real_norm_sq_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs <;> rw [abs_mul, abs_pow, sq_abs] <;> simp

/-- The normalized coordinates from the Morse index on vanish exactly when the coordinates of
positive weight do. -/
theorem forall_normalizedCoord_eq_zero_iff {v : E} :
    (∀ j, manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → φ.normalizedCoord v j = 0) ↔
      ∀ i, ¬φ.weight i < 0 → φ.coord v i = 0 := by
  have hw (j) : ¬φ.weight (Tuple.sort φ.weight j) < 0 ↔
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val := by
    rw [φ.weight_sort_apply]
    split_ifs with h
    · exact iff_of_false (by norm_num) (by omega)
    · exact iff_of_true (by norm_num) (by omega)
  rw [← (Tuple.sort φ.weight).forall_congr_right (q := fun i ↦ ¬φ.weight i < 0 → φ.coord v i = 0)]
  simp only [hw, normalizedCoord_apply, mul_eq_zero, inv_eq_zero,
    Real.sqrt_ne_zero'.2 (zero_lt_two' ℝ), false_or]

/-- Where the normalized coordinates from the Morse index on vanish, `f = f x - ‖ψ y‖²`. -/
theorem apply_eq_sub_norm_normalizedChart_sq {y : M} (hy : y ∈ φ.toChart.source)
    (h : ∀ j, manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → φ.normalizedChart y j = 0) :
    f y = f x - ‖φ.normalizedChart y‖ ^ 2 := by
  rw [φ.eq_quadratic_normalizedChart hy, EuclideanSpace.real_norm_sq_eq, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  split_ifs with hj
  · ring
  · rw [h j (not_lt.1 hj)]
    ring

/-- Points with proportional coordinates in the chart have proportional normalized coordinates. -/
theorem normalizedChart_eq_smul {y z : M} {r : ℝ} (h : φ.toChart y = r • φ.toChart z) :
    φ.normalizedChart y = r • φ.normalizedChart z := by
  rw [φ.normalizedChart_apply, h, map_smul, φ.normalizedChart_apply]

/-- The coordinates of positive weight of a Morse chart are the normalized coordinates from the
Morse index onwards. -/
theorem forall_coord_eq_zero_iff_normalizedChart (y : M) :
    (∀ i, 0 < φ.weight i → φ.coord (φ.toChart y) i = 0) ↔
      ∀ j : Fin (Module.finrank ℝ E), manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val →
        φ.normalizedChart y j = 0 := by
  simp only [φ.normalizedChart_apply, φ.forall_normalizedCoord_eq_zero_iff, not_lt,
    (φ.weight_ne_zero _).symm.le_iff_lt]

/-- The norm of the coordinates of a Morse chart is at most `√2` times that of the normalized
coordinates. -/
theorem norm_coord_le_sqrt_two_mul_norm_normalizedChart (y : M) :
    ‖φ.coord (φ.toChart y)‖ ≤ √2 * ‖φ.normalizedChart y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have h := φ.normalizedCoord_apply (φ.toChart y) ((Tuple.sort φ.weight).symm i)
  rw [Equiv.apply_symm_apply, eq_inv_mul_iff_mul_eq₀ (by positivity)] at h
  rw [← h, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), φ.normalizedChart_apply]
  gcongr
  exact PiLp.norm_apply_le _ _

end MorseChart

variable [FiniteDimensional ℝ E] {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {f : M → ℝ} {x : M}

/-- **The normalized Morse lemma on a manifold.** At a nondegenerate critical point `x` of a
function `f` which is smooth near `x`, on a manifold with a boundaryless model, there is a partial
diffeomorphism `ψ` onto an open subset of `EuclideanSpace ℝ (Fin m)`, `m = dim M`, with
`ψ x = 0` and

`f y = f x - Σ_{i < λ} (ψ y)ᵢ² + Σ_{i ≥ λ} (ψ y)ᵢ²`

on its whole source, where `λ` is the manifold Morse index of `f` at `x`. -/
theorem IsManifoldNondegenerateCriticalPoint.exists_normalized_morseChart
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ f y)
    (h : IsManifoldNondegenerateCriticalPoint I f x) :
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
      x ∈ ψ.source ∧ ψ x = 0 ∧ ∀ y ∈ ψ.source,
        f y = f x + ∑ i, (if i.val < manifoldMorseIndex I f x then -1 else 1) * ψ y i ^ 2 := by
  -- Work on the self-modelled copy of `M`, which has the same extended charts.
  set e := BoundarylessModel.diffeomorph I (M := M) ∞
  set x' := BoundarylessModel.homeomorph I M x
  have hx' : (BoundarylessModel.homeomorph I M).symm x' = x := Homeomorph.symm_apply_apply _ _
  have hg : ∀ᶠ y in 𝓝 x',
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f ∘ (BoundarylessModel.homeomorph I M).symm) y := by
    rwa [BoundarylessModel.eventually_contMDiffAt_source_iff, hx']
  have hcrit : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E)
      (f ∘ (BoundarylessModel.homeomorph I M).symm) x' := by
    rwa [BoundarylessModel.isManifoldNondegenerateCriticalPoint_iff, hx']
  obtain ⟨φ⟩ := hcrit.nonempty_morseChart hg
  have hsource : (e.toPartialDiffeomorph.trans φ.normalizedChart).source =
      BoundarylessModel.homeomorph I M ⁻¹' φ.toChart.source := by
    simp [e]
  have hcoe (y : M) : (e.toPartialDiffeomorph.trans φ.normalizedChart) y =
      φ.normalizedChart (BoundarylessModel.homeomorph I M y) := by
    simp [e]
  refine ⟨e.toPartialDiffeomorph.trans φ.normalizedChart, ?_, ?_, fun y hy ↦ ?_⟩
  · rw [hsource]
    exact φ.mem_source
  · rw [hcoe]
    exact φ.normalizedChart_apply_self
  · rw [hsource] at hy
    have hq := φ.eq_quadratic_normalizedChart (y := BoundarylessModel.homeomorph I M y) hy
    rw [BoundarylessModel.manifoldMorseIndex_eq, hx', ← hcoe] at hq
    simpa only [comp_apply, Homeomorph.symm_apply_apply, hx'] using hq

/-- **The normalized Morse lemma in a prescribed neighbourhood.** At a nondegenerate critical
point `x` of a function `f` which is smooth near `x`, every neighbourhood `U` of `x` contains the
source of a normalized Morse chart: a partial diffeomorphism `ψ` onto an open subset of
`EuclideanSpace ℝ (Fin m)`, `m = dim M`, with `ψ x = 0` and

`f y = f x - Σ_{i < λ} (ψ y)ᵢ² + Σ_{i ≥ λ} (ψ y)ᵢ²`

on its whole source, where `λ` is the manifold Morse index of `f` at `x`. -/
theorem IsManifoldNondegenerateCriticalPoint.exists_normalized_morseChart_subset
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ f y)
    (h : IsManifoldNondegenerateCriticalPoint I f x) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
      x ∈ ψ.source ∧ ψ.source ⊆ U ∧ ψ x = 0 ∧ ∀ y ∈ ψ.source,
        f y = f x + ∑ i, (if i.val < manifoldMorseIndex I f x then -1 else 1) * ψ y i ^ 2 := by
  obtain ⟨ψ, hxψ, hψx, hψ⟩ := h.exists_normalized_morseChart hf
  refine ⟨ψ.restrOpen (interior U) isOpen_interior, ?_, ?_, ?_, fun y hy ↦ ?_⟩
  · simpa using ⟨hxψ, mem_interior_iff_mem_nhds.2 hU⟩
  · simpa using inter_subset_right.trans interior_subset
  · simpa using hψx
  · simp only [PartialDiffeomorph.restrOpen_source] at hy
    simpa using hψ y hy.1

/-- **Disjoint normalized Morse charts.** At finitely many nondegenerate critical points of a
function on a Hausdorff manifold, smooth near each of them, there are normalized Morse charts with
pairwise disjoint sources, each inside a prescribed neighbourhood of its centre. The charts are
indexed by the points of the finite set `S`. -/
theorem exists_pairwise_disjoint_normalized_morseCharts [T2Space M] {S : Set M} (hS : S.Finite)
    (hf : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ f y)
    (h : ∀ x ∈ S, IsManifoldNondegenerateCriticalPoint I f x) {U : M → Set M}
    (hU : ∀ x ∈ S, U x ∈ 𝓝 x) :
    ∃ ψ : S → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
      Pairwise (Disjoint on fun p ↦ (ψ p).source) ∧ ∀ p : S,
        ↑p ∈ (ψ p).source ∧ (ψ p).source ⊆ U p ∧ ψ p p = 0 ∧ ∀ y ∈ (ψ p).source,
          f y = f p + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ p y i ^ 2 := by
  -- Separate the points of `S` by open sets and choose each chart inside its separating set.
  obtain ⟨V, hV, hdisj⟩ := hS.t2_separation
  choose ψ hψ using fun p : S ↦ (h p p.property).exists_normalized_morseChart_subset
      (hf p p.property)
    (inter_mem (hU p p.property) ((hV p).2.mem_nhds (hV p).1))
  refine ⟨ψ, fun p q hpq ↦ ?_, fun p ↦ ⟨(hψ p).1, (hψ p).2.1.trans inter_subset_left,
    (hψ p).2.2⟩⟩
  exact (hdisj p.property q.property (Subtype.coe_injective.ne hpq)).mono
    ((hψ p).2.1.trans inter_subset_right) ((hψ q).2.1.trans inter_subset_right)

omit [FiniteDimensional ℝ E] in
/-- **The two-dimensional saddle normal form.** At a nondegenerate critical point of index one
on a two-dimensional manifold, there are smooth Euclidean coordinates `(u, v)` centred at the
point in which `f = f x - u² + v²` on the whole chart source. -/
theorem IsManifoldNondegenerateCriticalPoint.exists_saddle_chart_of_finrank_eq_two
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ f y)
    (h : IsManifoldNondegenerateCriticalPoint I f x) (hdim : Module.finrank ℝ E = 2)
    (hindex : manifoldMorseIndex I f x = 1) :
    ∃ ψ : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
      x ∈ ψ.source ∧ ψ x = 0 ∧ ∀ y ∈ ψ.source,
        f y = f x - (ψ y (finCongr hdim.symm 0)) ^ 2 +
          (ψ y (finCongr hdim.symm 1)) ^ 2 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  obtain ⟨ψ, hxψ, hψx, hψ⟩ := h.exists_normalized_morseChart hf
  refine ⟨ψ, hxψ, hψx, fun y hy ↦ ?_⟩
  rw [hψ y hy, hindex, ← Equiv.sum_comp (finCongr hdim.symm)
    (fun i ↦ (if i.val < 1 then -1 else 1) * ψ y i ^ 2), Fin.sum_univ_two]
  norm_num [Fin.val_cast]
  ring

omit [FiniteDimensional ℝ E] in
/-- At a nondegenerate critical point whose Morse index is neither `0` nor `dim M`, there are two
curves through the critical point, smooth near the parameter `0`, along which the function is
strictly below, respectively strictly above, its critical value at every sufficiently small nonzero
parameter. The curves are defined on all of `ℝ`. -/
theorem IsManifoldNondegenerateCriticalPoint.exists_saddle_curves
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ f y)
    (h : IsManifoldNondegenerateCriticalPoint I f x) (hpos : 0 < manifoldMorseIndex I f x)
    (hlt : manifoldMorseIndex I f x < Module.finrank ℝ E) :
    ∃ γneg γpos : ℝ → M,
      (∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ) I ∞ γneg t) ∧ γneg 0 = x ∧
      (∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ) I ∞ γpos t) ∧ γpos 0 = x ∧
      ∀ᶠ t in 𝓝[≠] 0, f (γneg t) < f x ∧ f x < f (γpos t) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (hpos.trans hlt)
  obtain ⟨ψ, hxψ, hψx, hψ⟩ := h.exists_normalized_morseChart hf
  -- Pull back the first (negative) and last (positive) coordinate axes through the inverse chart.
  let i0 : Fin (Module.finrank ℝ E) := ⟨0, hpos.trans hlt⟩
  let i1 : Fin (Module.finrank ℝ E) := ⟨Module.finrank ℝ E - 1, by omega⟩
  obtain ⟨γneg, hsmoothNeg, hneg0, hneg⟩ := ψ.exists_curve_single_axis hxψ hψx i0
  obtain ⟨γpos, hsmoothPos, hpos0, hpos'⟩ := ψ.exists_curve_single_axis hxψ hψx i1
  refine ⟨γneg, γpos, hsmoothNeg, hneg0, hsmoothPos, hpos0, ?_⟩
  filter_upwards [hneg.filter_mono nhdsWithin_le_nhds, hpos'.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ⟨hsourceNeg, hrightNeg⟩
    ⟨hsourcePos, hrightPos⟩ ht
  have ht0 : t ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using ht
  -- On the two axes the normalized Morse equation reduces respectively to `-t²` and `t²`.
  constructor
  · rw [hψ (γneg t) hsourceNeg, hrightNeg]
    simp [i0, EuclideanSpace.single, PiLp.single_apply, hpos]
    nlinarith [sq_pos_of_ne_zero ht0]
  · rw [hψ (γpos t) hsourcePos, hrightPos]
    have hle : ¬Module.finrank ℝ E - 1 < manifoldMorseIndex I f x := by omega
    simp [i1, EuclideanSpace.single, PiLp.single_apply, hle]
    nlinarith [sq_pos_of_ne_zero ht0]

/-- At a nondegenerate critical point of Morse index `0` of a function smooth near it, on a
manifold with a boundaryless model, the function has a strict local minimum. -/
theorem IsManifoldNondegenerateCriticalPoint.eventually_lt_of_manifoldMorseIndex_eq_zero
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ f y)
    (h : IsManifoldNondegenerateCriticalPoint I f x) (hidx : manifoldMorseIndex I f x = 0) :
    ∀ᶠ y in 𝓝[≠] x, f x < f y := by
  obtain ⟨ψ, hxψ, hψx, hψ⟩ := h.exists_normalized_morseChart hf
  filter_upwards [nhdsWithin_le_nhds (ψ.open_source.mem_nhds hxψ), self_mem_nhdsWithin]
    with y hy hyx
  -- With index `0` every sign is `+1`, so `f y - f x = ‖ψ y‖²`, and `ψ y ≠ 0` off the centre.
  rw [hψ y hy, hidx, lt_add_iff_pos_right]
  have hne : ψ y ≠ 0 := fun h0 ↦
    hyx (ψ.toOpenPartialHomeomorph.injOn hy hxψ (by simpa [hψx] using h0))
  obtain ⟨i, hi⟩ : ∃ i, ψ y i ≠ 0 := by
    by_contra! hall
    exact hne (PiLp.ext hall)
  simp only [Nat.not_lt_zero, ite_false, one_mul]
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩

/-- At a nondegenerate critical point of Morse index `dim M` of a function smooth near it, on a
manifold with a boundaryless model, the function has a strict local maximum. -/
theorem IsManifoldNondegenerateCriticalPoint.eventually_lt_of_manifoldMorseIndex_eq_finrank
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ f y)
    (h : IsManifoldNondegenerateCriticalPoint I f x)
    (hidx : manifoldMorseIndex I f x = Module.finrank ℝ E) :
    ∀ᶠ y in 𝓝[≠] x, f y < f x := by
  -- `-f` has the complementary index `0` at `x`.
  have hneg : manifoldMorseIndex I (-f) x = 0 := by
    have := h.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    omega
  filter_upwards [h.neg.eventually_lt_of_manifoldMorseIndex_eq_zero
    (hf.mono fun y hy ↦ contDiff_neg.contMDiff.contMDiffAt.comp y hy) hneg] with y hy
  simpa using hy

end TauCeti
