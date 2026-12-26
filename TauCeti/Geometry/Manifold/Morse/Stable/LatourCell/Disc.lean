/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.NormalizedChart
public import TauCeti.Geometry.Manifold.Morse.RelCWComplex
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Basic
import TauCeti.Geometry.Manifold.Morse.Stable.Embedding
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face

/-!
# The Latour cell is its lower part with one disc attached

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted pseudo-gradient
`X`, and record broken half-trajectories on the levels of a family `c`. The Latour cell `Ū(x)` of a
critical point `x` of index `k` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`) is the space of
broken half-trajectories leaving `x`, and the end point is a map `Ū(x) → M` whose restriction to
the unbroken half-trajectories is a copy of the unstable manifold `W^u(x)`. This file describes
`Ū(x)` near its centre, the constant half-trajectory at `x`, in a Morse chart of `M`.

* Near the level of `x`, the unstable manifold is the unstable slice of a Morse chart. A trajectory
  leaving `x` may return to the chart, but only below some level `f x - δ`. So there are normalized
  charts `ψ` at `x`, with `f = f x - ∑_{i < k} yᵢ² + ∑_{i ≥ k} yᵢ²`, in which the part of `W^u(x)`
  above the level `f x - δ` is exactly the disc `‖y‖² < δ` of the first `k` coordinates
  (`TauCeti.IsAdaptedPseudoGradient.exists_normalizedChart_mem_unstableSet_iff`).
* If moreover all the broken half-trajectories in `∂Ū(x)` end at or below the level `f x - δ`, the
  first `k` coordinates of the end point are a chart of `Ū(x)`, defined on all the half-trajectories
  ending above this level (`exists_openPartialHomeomorph_morseLatourCell` in
  `TauCeti.IsAdaptedPseudoGradient`).
* So for `0 < ε < δ` the Latour cell is a relative CW complex over its part ending in
  `{f ≤ f x - ε}`, with a single cell, of dimension `k`, attached along this part. The end point map
  carries its characteristic map to that of the cell which `x` contributes to the sublevels of `f`
  in Milnor's theorem (`TauCeti.IsAdaptedPseudoGradient.exists_relCWComplex_morseLatourCell`).

The last statement compares the Latour cells with the cells attached to the sublevels of `f`, and
`TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Homology` deduces from it that the Latour cells
carry the homology of a fibration over `M` across a critical level.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.coord_eq_zero_of_mem_stableSet_of_lt`,
  `TauCeti.IsAdaptedPseudoGradient.coord_eq_zero_of_mem_unstableSet_of_lt`: near the level of its
  critical point, the stable or unstable manifold lies in the corresponding slice of a Morse chart.
* `TauCeti.IsAdaptedPseudoGradient.exists_normalizedChart_mem_unstableSet_iff`: normalized charts
  in which the unstable manifold near the level of `x` is a disc.
* `TauCeti.IsAdaptedPseudoGradient.exists_openPartialHomeomorph_morseLatourCell`: the chart of the
  Latour cell at its centre.
* `TauCeti.IsAdaptedPseudoGradient.exists_relCWComplex_morseLatourCell`: the Latour cell as a
  relative CW complex with one cell.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 3.
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS 80 (1994).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2.
-/

public section

open Function Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {x : M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- On the vectors whose coordinates from `k` onwards vanish, the normal form of the Morse lemma is
minus the square of the norm. -/
private theorem sum_ite_mul_sq_eq_neg_norm_sq {n k : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ j : Fin n, k ≤ j.val → v j = 0) :
    ∑ i, (if i.val < k then -1 else 1) * v i ^ 2 = -‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · ring
  · simp [hv i (not_lt.1 h)]

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-! ### The stable manifold just above its critical point -/

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- On the stable slice of a Morse chart, `f` rises above the critical point by at least half the
square of the norm of the coordinates. -/
private theorem norm_coord_sq_div_two_le (φ : MorseChart E f x) {y : M}
    (hy : y ∈ φ.toChart.source) (hy0 : ∀ i, φ.weight i < 0 → φ.coord (φ.toChart y) i = 0) :
    ‖φ.coord (φ.toChart y)‖ ^ 2 / 2 ≤ f y - f x := by
  have hterm (i) : φ.weight i * φ.coord (φ.toChart y) i ^ 2 = φ.coord (φ.toChart y) i ^ 2 := by
    rcases φ.weight_eq_neg_one_or_eq_one i with hi | hi
    · simp [hy0 i (by rw [hi]; norm_num)]
    · rw [hi, one_mul]
  have hq := φ.eq_quadratic y hy
  simp_rw [hterm] at hq
  have hle : ‖φ.coord (φ.toChart y)‖ ≤ √(∑ i, φ.coord (φ.toChart y) i ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ Real.le_sqrt_of_sq_le <| by
      rw [Real.norm_eq_abs, sq_abs]
      exact Finset.single_le_sum (f := fun i ↦ φ.coord (φ.toChart y) i ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have := (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).1 hle
  linarith

/-- On the stable slice of a Morse chart in which `X` is linear, the flow at time `-s` multiplies
the coordinates by `e^s`, for as long as they stay in a cube contained in the chart. -/
private theorem coord_flow_neg_eq_exp_smul (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ρ : ℝ} (hρT : ∀ z, ‖z‖ < ρ → φ.coord.symm z ∈ φ.toChart.target)
    {y : M} (hy : y ∈ φ.toChart.source) (hyρ : ‖φ.coord (φ.toChart y)‖ < ρ)
    (hy0 : ∀ i, φ.weight i < 0 → φ.coord (φ.toChart y) i = 0) {s : ℝ}
    (hs : Real.exp s * ‖φ.coord (φ.toChart y)‖ < ρ) :
    hX.flow (-s) y ∈ φ.toChart.source ∧
      φ.coord (φ.toChart (hX.flow (-s) y)) = Real.exp s • φ.coord (φ.toChart y) := by
  have hn : ‖Real.exp s • φ.coord (φ.toChart y)‖ < ρ := by
    rwa [norm_smul_of_nonneg (Real.exp_pos _).le]
  have ht := hρT _ hn
  have hc : φ.coord (φ.toChart (φ.toChart.symm
      (φ.coord.symm (Real.exp s • φ.coord (φ.toChart y))))) =
        Real.exp s • φ.coord (φ.toChart y) := by
    rw [φ.toChart.right_inv ht, LinearEquiv.apply_symm_apply]
  rw [hX.flow_eq_of_linearFlow_eq φ hφ hρT hy hyρ (φ.toChart.map_target ht) (by rwa [hc])]
  · exact ⟨φ.toChart.map_target ht, hc⟩
  rw [hc]
  funext i
  rcases φ.weight_eq_neg_one_or_eq_one i with hi | hi
  · simp [hy0 i (by rw [hi]; norm_num)]
  · rw [φ.linearFlow_of_weight_eq_one hi, neg_neg, Pi.smul_apply, smul_eq_mul]

/-- **The stable manifold just above its critical point is the stable slice of a Morse chart.** Let
`X` be the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in the Morse chart `φ` at `x`, and let the coordinate cube
of radius `ρ` lie in the chart. A point of the stable manifold `W^s(x)` below the level
`f x + ρ² / 8` lies in this cube, and its coordinates of negative weight vanish. The stable manifold
may well return to the chart, but only above this level. -/
theorem coord_eq_zero_of_mem_stableSet_of_lt (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ρ : ℝ} (hρ : 0 < ρ) (hρT : ∀ z, ‖z‖ < ρ → φ.coord.symm z ∈ φ.toChart.target)
    {y : M} (hy : y ∈ hX.flow.stableSet x) (hfy : f y < f x + ρ ^ 2 / 8) :
    y ∈ φ.toChart.source ∧ ‖φ.coord (φ.toChart y)‖ < ρ ∧
      ∀ i, φ.weight i < 0 → φ.coord (φ.toChart y) i = 0 := by
  obtain ⟨ε, hε, hloc⟩ := hX.exists_forall_mem_stableSet_iff φ hφ
  -- At some time `T ≥ 0` the orbit of `y` is close to `x`, on the stable slice.
  obtain ⟨T, ⟨hTs, hTε, -⟩, _⟩ := (((Flow.mem_stableSet.1 hy).eventually
    ((φ.isOpen_smallCube (min ε (ρ / 2)) 1).mem_nhds
      (φ.mem_smallCube (lt_min hε (half_pos hρ)) one_pos))).and
        (Filter.eventually_ge_atTop 0)).exists
  have hz0 := (hloc _ hTs (hTε.trans_le (min_le_left _ _))).1
    ((Flow.apply_mem_stableSet_iff _ _).2 hy)
  have hzρ := hTε.trans_le (min_le_right _ _)
  -- For as long as it is small, `e^s z` is the coordinates of the orbit at time `T - s`.
  have key (s : ℝ) (hs : Real.exp s * ‖φ.coord (φ.toChart (hX.flow T y))‖ < ρ) :
      hX.flow (T - s) y ∈ φ.toChart.source ∧ φ.coord (φ.toChart (hX.flow (T - s) y)) =
        Real.exp s • φ.coord (φ.toChart (hX.flow T y)) := by
    have := hX.coord_flow_neg_eq_exp_smul φ hφ hρT hTs (by linarith) hz0 hs
    rwa [← Flow.map_add, neg_add_eq_sub] at this
  set z := φ.coord (φ.toChart (hX.flow T y))
  by_cases hlt : Real.exp T * ‖z‖ < ρ
  · obtain ⟨h₁, h₂⟩ := key T hlt
    rw [sub_self, Flow.map_zero_apply] at h₁ h₂
    refine ⟨h₁, by rwa [h₂, norm_smul_of_nonneg (Real.exp_pos _).le], fun i hi ↦ ?_⟩
    rw [h₂, Pi.smul_apply, hz0 i hi, smul_zero]
  -- Otherwise the orbit leaves the cube of radius `ρ / 2` at some time, too high above `x`.
  push Not at hlt
  have hzpos : 0 < ‖z‖ := by
    by_contra! h
    nlinarith [Real.exp_pos T, norm_nonneg z]
  have hexp : Real.exp (Real.log (ρ / 2 / ‖z‖)) * ‖z‖ = ρ / 2 := by
    rw [Real.exp_log (by positivity), div_mul_cancel₀ _ hzpos.ne']
  obtain ⟨h₁, h₂⟩ := key _ (by linarith)
  have hsT : Real.log (ρ / 2 / ‖z‖) ≤ T :=
    Real.exp_le_exp.1 (le_of_mul_le_mul_right (by linarith) hzpos)
  have hle : f (hX.flow (T - Real.log (ρ / 2 / ‖z‖)) y) ≤ f y := by
    simpa using hX.antitone_flow y (sub_nonneg.2 hsT)
  have hq := norm_coord_sq_div_two_le φ h₁ fun i hi ↦ by rw [h₂, Pi.smul_apply, hz0 i hi, smul_zero]
  rw [h₂, norm_smul_of_nonneg (Real.exp_pos _).le, hexp] at hq
  nlinarith

/-- **The unstable manifold just below its critical point is the unstable slice of a Morse chart.**
Let `X` be the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in the Morse chart `φ` at `x`, and let the coordinate
cube of radius `ρ` lie in the chart. A point of the unstable manifold `W^u(x)` above the level
`f x - ρ² / 8` lies in this cube, and its coordinates of positive weight vanish. -/
theorem coord_eq_zero_of_mem_unstableSet_of_lt (hf : IsMorse 𝓘(ℝ, E) f) (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ρ : ℝ} (hρ : 0 < ρ) (hρT : ∀ z, ‖z‖ < ρ → φ.coord.symm z ∈ φ.toChart.target)
    {y : M} (hy : y ∈ hX.flow.unstableSet x) (hfy : f x - ρ ^ 2 / 8 < f y) :
    y ∈ φ.toChart.source ∧ ‖φ.coord (φ.toChart y)‖ < ρ ∧
      ∀ i, 0 < φ.weight i → φ.coord (φ.toChart y) i = 0 := by
  have h := hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero φ.mfderiv_self
  rw [hX.unstableSet_eq_stableSet_neg hf] at hy
  simpa using (hX.neg hf).coord_eq_zero_of_mem_stableSet_of_lt (φ.neg h)
    (φ.coord_mfderiv_neg hφ h) hρ (by simpa using hρT) hy
    (by simp only [Pi.neg_apply]; linarith)

/-! ### Normalized charts adapted to the unstable manifold -/

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The coordinates of positive weight of a Morse chart are the normalized coordinates from the
Morse index onwards. -/
private theorem forall_coord_eq_zero_iff (φ : MorseChart E f x) (y : M) :
    (∀ i, 0 < φ.weight i → φ.coord (φ.toChart y) i = 0) ↔
      ∀ j : Fin (Module.finrank ℝ E), manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val →
        φ.normalizedChart y j = 0 := by
  rw [← (Tuple.sort φ.weight).forall_congr_right]
  refine forall_congr' fun j ↦ ?_
  rw [φ.weight_sort_apply, φ.normalizedChart_apply, φ.normalizedCoord_apply]
  split_ifs with h
  · simp [h]
  · simp [not_lt.1 h]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The norm of the coordinates of a Morse chart is at most `√2` times that of the normalized
coordinates. -/
private theorem norm_coord_le (φ : MorseChart E f x) (y : M) :
    ‖φ.coord (φ.toChart y)‖ ≤ √2 * ‖φ.normalizedChart y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have h := φ.normalizedCoord_apply (φ.toChart y) ((Tuple.sort φ.weight).symm i)
  rw [Equiv.apply_symm_apply, eq_inv_mul_iff_mul_eq₀ (by positivity)] at h
  rw [← h, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), φ.normalizedChart_apply]
  gcongr
  exact PiLp.norm_apply_le _ _

/-- **Normalized charts adapted to the unstable manifold.** At a critical point `x` of a Morse
function and in every neighbourhood `U` of `x` there is a normalized Morse chart `ψ`, in which
`f = f x - ∑_{i < k} yᵢ² + ∑_{i ≥ k} yᵢ²` for the Morse index `k`, and a width `δ₀ > 0`, such that
for every `δ ≤ δ₀` the whole part of the unstable manifold `W^u(x)` above the level `f x - δ` is the
disc `‖y‖² < δ` of the first `k` coordinates. -/
theorem exists_normalizedChart_mem_unstableSet_iff (hf : IsMorse 𝓘(ℝ, E) f)
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
      x ∈ ψ.source ∧ ψ.source ⊆ U ∧ ψ x = 0 ∧
      (∀ y ∈ ψ.source, f y = f x +
        ∑ i, (if i.val < manifoldMorseIndex 𝓘(ℝ, E) f x then -1 else 1) * ψ y i ^ 2) ∧
      ∃ δ₀ > 0, ∀ δ ≤ δ₀, closedBall 0 √(2 * δ) ⊆ ψ.target ∧ ∀ y,
        (y ∈ hX.flow.unstableSet x ∧ f x - δ < f y) ↔
          y ∈ ψ.source ∧ ‖ψ y‖ ^ 2 < δ ∧
            ∀ j : Fin (Module.finrank ℝ E), manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → ψ y j = 0 := by
  obtain ⟨φ₀, hφ₀⟩ := hX.exists_morseChart x hx
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  set φ := φ₀.restr hV hxV
  have hφ := φ₀.coord_mfderiv_restr hφ₀ hV hxV fun _ _ ↦ rfl
  have hφU : φ.toChart.source ⊆ U := by
    rw [MorseChart.restr_source]
    exact inter_subset_right.trans hVU
  have hsrc : φ.normalizedChart.source = φ.toChart.source := φ.normalizedChart_source
  have hxs : x ∈ φ.normalizedChart.source := hsrc ▸ φ.mem_source
  obtain ⟨ρ, hρ, hρT⟩ := φ.exists_pos_forall_norm_lt_mem_target
  have hnd := hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hx
  -- Near `x`, the unstable manifold contains the unstable slice.
  obtain ⟨ε, hε, hloc⟩ := (hX.neg hf).exists_forall_mem_stableSet_iff (φ.neg hnd)
    (φ.coord_mfderiv_neg hφ hnd)
  simp only [← hX.unstableSet_eq_stableSet_neg hf, φ.neg_toChart, φ.neg_coord, φ.neg_weight,
    Pi.neg_apply, neg_lt_zero] at hloc
  have h0 : (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∈ φ.normalizedChart.target := by
    rw [← φ.normalizedChart_apply_self]
    exact φ.normalizedChart.map_source hxs
  obtain ⟨r, hr, hrT⟩ := nhds_basis_closedBall.mem_iff.1
    (φ.normalizedChart.open_target.mem_nhds h0)
  have hψ : ∀ y ∈ φ.normalizedChart.source, f y = f x +
      ∑ i, (if i.val < manifoldMorseIndex 𝓘(ℝ, E) f x then -1 else 1) *
        φ.normalizedChart y i ^ 2 := fun y hy ↦ φ.eq_quadratic_normalizedChart (hsrc ▸ hy)
  refine ⟨φ.normalizedChart, hxs, hsrc ▸ hφU, φ.normalizedChart_apply_self, hψ,
    min (r ^ 2 / 2) (min (ρ ^ 2 / 8) (ε ^ 2 / 2)), by positivity, fun δ hδ ↦ ?_⟩
  obtain ⟨hδr, hδρ, hδε⟩ := by simpa only [le_min_iff] using hδ
  refine ⟨(closedBall_subset_closedBall (Real.sqrt_le_iff.2 ⟨hr.le, by linarith⟩)).trans hrT,
    fun y ↦ ⟨fun ⟨hy, _⟩ ↦ ?_, fun ⟨hys, _, hy0⟩ ↦ ?_⟩⟩
  · obtain ⟨hys, -, hy0⟩ := hX.coord_eq_zero_of_mem_unstableSet_of_lt hf φ hφ hρ hρT hy
      (by linarith)
    rw [forall_coord_eq_zero_iff] at hy0
    have hys' := hsrc ▸ hys
    refine ⟨hys', ?_, hy0⟩
    linarith [hψ y hys', sum_ite_mul_sq_eq_neg_norm_sq hy0]
  · refine ⟨(hloc y (hsrc ▸ hys) ((norm_coord_le φ y).trans_lt ?_)).2
      ((forall_coord_eq_zero_iff φ y).2 hy0), ?_⟩
    · refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      linarith
    · linarith [hψ y hys, sum_ite_mul_sq_eq_neg_norm_sq hy0]

/-! ### The top of a Latour cell -/

section Chart

variable {ι : Type*} {c : ι → ℝ} {n k : ℕ} {δ : ℝ}
  (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n)

/-- Suppose that the unstable manifold `W^u(x)` above the level `f x - δ` is the disc `‖y‖² < δ` of
the first `k` coordinates of a chart `ψ`. Then `ψ⁻¹` carries the ball of radius `√δ` in these
coordinates into `W^u(x)`, above the level `f x - δ`. -/
private theorem symm_extend_mem_unstableSet (htarget : ball 0 √δ ⊆ ψ.target)
    (hψ : ∀ y, (y ∈ hX.flow.unstableSet x ∧ f x - δ < f y) ↔
      y ∈ ψ.source ∧ ‖ψ y‖ ^ 2 < δ ∧ ∀ j : Fin n, k ≤ j.val → ψ y j = 0)
    {v : EuclideanSpace ℝ (Fin k)} (hv : v ∈ ball 0 √δ) :
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) v ∈ ψ.target ∧
      ψ.symm (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) v) ∈
        hX.flow.unstableSet x ∧
      f x - δ < f (ψ.symm (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) v)) := by
  rw [mem_ball_zero_iff] at hv
  have ht : LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) v ∈ ψ.target :=
    htarget (by rwa [mem_ball_zero_iff, LinearIsometry.norm_map])
  refine ⟨ht, (hψ _).2 ⟨ψ.map_target ht, ?_⟩⟩
  rw [ψ.right_inv ht, LinearIsometry.norm_map]
  exact ⟨(Real.lt_sqrt (norm_nonneg v)).1 hv,
    fun j hj ↦ EuclideanSpace.piLpExtendByZero_castLEEmb_apply_of_le hk v hj⟩

/-- In the situation of `symm_extend_mem_unstableSet`, the points of the ball lift continuously to
unbroken half-trajectories ending at their images under `ψ⁻¹`. -/
private theorem exists_continuousOn_lift_morseLatourCell (hx : x ∈ criticalPoints 𝓘(ℝ, E) f)
    (htarget : ball 0 √δ ⊆ ψ.target)
    (hψ : ∀ y, (y ∈ hX.flow.unstableSet x ∧ f x - δ < f y) ↔
      y ∈ ψ.source ∧ ‖ψ y‖ ^ 2 < δ ∧ ∀ j : Fin n, k ≤ j.val → ψ y j = 0) :
    ∃ s : EuclideanSpace ℝ (Fin k) → hX.morseLatourCell c x, ContinuousOn s (ball 0 √δ) ∧
      ∀ v ∈ ball 0 √δ, (s v : M × (c ⁻¹' Iio (f x) → M)).1 =
        ψ.symm (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) v) := by
  classical
  obtain ⟨Θ, hΘ⟩ := hX.exists_homeomorph_compl_morseLatourCellBoundary (c := c) x
  have hdisc (v : ball (0 : EuclideanSpace ℝ (Fin k)) √δ) :=
    hX.symm_extend_mem_unstableSet ψ hk htarget hψ v.property
  let s (v : EuclideanSpace ℝ (Fin k)) : hX.morseLatourCell c x :=
    if h : v ∈ ball 0 √δ then Θ.symm ⟨_, (hdisc ⟨v, h⟩).2.1⟩
    else Θ.symm ⟨x, hX.mem_unstableSet_self hx⟩
  refine ⟨s, ?_, fun v hv ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (ball 0 √δ).domRestrict s = fun v : ball (0 : EuclideanSpace ℝ (Fin k)) √δ ↦
        ((Θ.symm ⟨_, (hdisc v).2.1⟩ : _) : hX.morseLatourCell c x) := by
      funext v
      simp only [domRestrict_apply, s, v.property, ↓reduceDIte]
    rw [this]
    refine continuous_subtypeVal.comp (Θ.symm.continuous.comp (Continuous.subtype_mk ?_ _))
    exact ψ.continuousOn_symm.comp_continuous
      ((LinearIsometry.continuous _).comp continuous_subtypeVal) fun v ↦ (hdisc v).1
  · simp only [s, hv, ↓reduceDIte]
    rw [← hΘ, Homeomorph.apply_symm_apply]

/-- Two unbroken half-trajectories leaving `x` with the same end point are equal. -/
private theorem eq_of_fst_eq_of_notMem_morseLatourCellBoundary {w w' : hX.morseLatourCell c x}
    (hw : w ∉ hX.morseLatourCellBoundary c x) (hw' : w' ∉ hX.morseLatourCellBoundary c x)
    (h : (w : M × (c ⁻¹' Iio (f x) → M)).1 = (w' : M × (c ⁻¹' Iio (f x) → M)).1) : w = w' := by
  obtain ⟨Θ, hΘ⟩ := hX.exists_homeomorph_compl_morseLatourCellBoundary (c := c) x
  exact congrArg Subtype.val (Θ.injective (a₁ := ⟨w, hw⟩) (a₂ := ⟨w', hw'⟩)
    (Subtype.ext (by rw [hΘ, hΘ, h])))

/-- **The chart of a Latour cell at its centre.** Suppose that the unstable manifold `W^u(x)` above
the level `f x - δ` is the disc `‖y‖² < δ` of the first `k` coordinates of a chart `ψ` of `M`, and
that the half-trajectories of the boundary of the Latour cell of `x` end at or below that level.
Then the first `k` coordinates of the end point are a chart of the Latour cell, defined on all the
half-trajectories ending above the level `f x - δ`, onto the ball of radius `√δ`. -/
theorem exists_openPartialHomeomorph_morseLatourCell (hx : x ∈ criticalPoints 𝓘(ℝ, E) f)
    (htarget : ball 0 √δ ⊆ ψ.target)
    (hψ : ∀ y, (y ∈ hX.flow.unstableSet x ∧ f x - δ < f y) ↔
      y ∈ ψ.source ∧ ‖ψ y‖ ^ 2 < δ ∧ ∀ j : Fin n, k ≤ j.val → ψ y j = 0)
    (hbd : ∀ w ∈ hX.morseLatourCellBoundary c x,
      f (w : M × (c ⁻¹' Iio (f x) → M)).1 ≤ f x - δ) :
    ∃ Φ : OpenPartialHomeomorph (hX.morseLatourCell c x) (EuclideanSpace ℝ (Fin k)),
      Φ.source = {w : hX.morseLatourCell c x |
        f x - δ < f (w : M × (c ⁻¹' Iio (f x) → M)).1} ∧
      Φ.target = ball 0 √δ ∧
      (∀ w, Φ w = EuclideanSpace.take hk (ψ (w : M × (c ⁻¹' Iio (f x) → M)).1)) ∧
      ∀ v ∈ ball 0 √δ, ((Φ.symm v : hX.morseLatourCell c x) : M × (c ⁻¹' Iio (f x) → M)).1 =
        ψ.symm (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) v) := by
  have hev : Continuous fun w : hX.morseLatourCell c x ↦ (w : M × (c ⁻¹' Iio (f x) → M)).1 :=
    continuous_fst.comp continuous_subtypeVal
  obtain ⟨s, hsc, hs⟩ := hX.exists_continuousOn_lift_morseLatourCell (c := c) ψ hk hx htarget hψ
  have hdisc {v : EuclideanSpace ℝ (Fin k)} (hv : v ∈ ball 0 √δ) :=
    hX.symm_extend_mem_unstableSet ψ hk htarget hψ hv
  have hin {w : hX.morseLatourCell c x} (hw : f x - δ < f (w : M × (c ⁻¹' Iio (f x) → M)).1) :
      w ∉ hX.morseLatourCellBoundary c x := fun h ↦ (hbd w h).not_gt hw
  have hread {w : hX.morseLatourCell c x} (hw : f x - δ < f (w : M × (c ⁻¹' Iio (f x) → M)).1) :=
    (hψ _).1 ⟨hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary (hin hw), hw⟩
  have hmaps {w : hX.morseLatourCell c x} (hw : f x - δ < f (w : M × (c ⁻¹' Iio (f x) → M)).1) :
      EuclideanSpace.take hk (ψ (w : M × (c ⁻¹' Iio (f x) → M)).1) ∈ ball 0 √δ := by
    obtain ⟨-, hn, h0⟩ := hread hw
    rwa [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _),
      ← (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).norm_map,
      EuclideanSpace.piLpExtendByZero_castLEEmb_take hk h0]
  have hlevel {v : EuclideanSpace ℝ (Fin k)} (hv : v ∈ ball 0 √δ) :
      f x - δ < f (s v : M × (c ⁻¹' Iio (f x) → M)).1 := by
    rw [hs v hv]
    exact (hdisc hv).2.2
  refine ⟨{
    toFun w := EuclideanSpace.take hk (ψ (w : M × (c ⁻¹' Iio (f x) → M)).1)
    invFun := s
    source := {w | f x - δ < f (w : M × (c ⁻¹' Iio (f x) → M)).1}
    target := ball 0 √δ
    map_source' w hw := hmaps hw
    map_target' v hv := hlevel hv
    left_inv' w hw := ?_
    right_inv' v hv := ?_
    open_source := isOpen_lt continuous_const (hX.mdifferentiable.continuous.comp hev)
    open_target := isOpen_ball
    continuousOn_toFun := (EuclideanSpace.continuous_take hk).comp_continuousOn
      (ψ.continuousOn.comp hev.continuousOn fun w hw ↦ (hread hw).1)
    continuousOn_invFun := hsc }, rfl, rfl, fun _ ↦ rfl, hs⟩
  · refine hX.eq_of_fst_eq_of_notMem_morseLatourCellBoundary (hin (hlevel (hmaps hw))) (hin hw) ?_
    rw [hs _ (hmaps hw), EuclideanSpace.piLpExtendByZero_castLEEmb_take hk (hread hw).2.2,
      ψ.left_inv (hread hw).1]
  · rw [hs v hv, ψ.right_inv (hdisc hv).1, EuclideanSpace.take_piLpExtendByZero_castLEEmb]

/-- In the coordinates of a chart in the normal form of the Morse lemma, `f` at the end point of an
unbroken half-trajectory ending close to the level of `x` is `f x` minus the square of the norm. -/
private theorem apply_fst_eq_sub_norm_take_sq
    (hψ : ∀ y, (y ∈ hX.flow.unstableSet x ∧ f x - δ < f y) ↔
      y ∈ ψ.source ∧ ‖ψ y‖ ^ 2 < δ ∧ ∀ j : Fin n, k ≤ j.val → ψ y j = 0)
    (hfψ : ∀ y ∈ ψ.source, f y = f x + ∑ i, (if i.val < k then -1 else 1) * ψ y i ^ 2)
    {w : hX.morseLatourCell c x} (hw : w ∉ hX.morseLatourCellBoundary c x)
    (hwδ : f x - δ < f (w : M × (c ⁻¹' Iio (f x) → M)).1) :
    f (w : M × (c ⁻¹' Iio (f x) → M)).1 =
      f x - ‖EuclideanSpace.take hk (ψ (w : M × (c ⁻¹' Iio (f x) → M)).1)‖ ^ 2 := by
  obtain ⟨hs, -, h0⟩ :=
    (hψ _).1 ⟨hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hw, hwδ⟩
  rw [hfψ _ hs, sum_ite_mul_sq_eq_neg_norm_sq h0, ← sub_eq_add_neg,
    ← (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).norm_map,
    EuclideanSpace.piLpExtendByZero_castLEEmb_take hk h0]

/-- **The Latour cell is its lower part with one disc attached.** In the situation of
`TauCeti.IsAdaptedPseudoGradient.exists_openPartialHomeomorph_morseLatourCell`, with `ψ` a chart in
the normal form of the Morse lemma, let `a = f x` and `0 < ε < δ`. The Latour cell of `x` is a
finite relative CW complex over the part `{f ≤ a - ε}` of the half-trajectories ending at or below
the level `a - ε`. It has exactly one cell, of dimension the number `k` of negative coordinates,
attached along this part, and the end point map carries its characteristic map to that of the cell
`{‖y‖² ≤ ε, yⱼ = 0 for j ≥ k}` of the chart `ψ`. -/
theorem exists_relCWComplex_morseLatourCell (hx : x ∈ criticalPoints 𝓘(ℝ, E) f)
    {a : ℝ} (ha : f x = a) (htarget : ball 0 √δ ⊆ ψ.target)
    (hψ : ∀ y, (y ∈ hX.flow.unstableSet x ∧ a - δ < f y) ↔
      y ∈ ψ.source ∧ ‖ψ y‖ ^ 2 < δ ∧ ∀ j : Fin n, k ≤ j.val → ψ y j = 0)
    (hbd : ∀ w ∈ hX.morseLatourCellBoundary c x,
      f (w : M × (c ⁻¹' Iio (f x) → M)).1 ≤ a - δ)
    (hfψ : ∀ y ∈ ψ.source, f y = a + ∑ i, (if i.val < k then -1 else 1) * ψ y i ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hεδ : ε < δ) :
    ∃ (_ : RelCWComplex (univ : Set (hX.morseLatourCell c x))
        {w | f (w : M × (c ⁻¹' Iio (f x) → M)).1 ≤ a - ε})
      (_ : RelCWComplex.Finite (univ : Set (hX.morseLatourCell c x))),
      (∀ m (j : RelCWComplex.cell (univ : Set (hX.morseLatourCell c x)) m),
        RelCWComplex.cellFrontier m j ⊆
          {w | f (w : M × (c ⁻¹' Iio (f x) → M)).1 ≤ a - ε}) ∧
      ∃ j : RelCWComplex.cell (univ : Set (hX.morseLatourCell c x)) k,
        (∀ s : Σ m, RelCWComplex.cell (univ : Set (hX.morseLatourCell c x)) m, s = ⟨k, j⟩) ∧
        ∀ z ∈ closedBall (0 : Fin k → ℝ) 1,
          (RelCWComplex.map k j z : M × (c ⁻¹' Iio (f x) → M)).1 =
            ψ.morseCellMap hk ε ((EuclideanSpace.equiv (Fin k) ℝ).unitBallHomeomorph.symm z) := by
  subst ha
  obtain ⟨Φ, hsrc, htgt, hΦ, hΦs⟩ :=
    hX.exists_openPartialHomeomorph_morseLatourCell ψ hk hx htarget hψ hbd
  have hfe : Continuous fun w : hX.morseLatourCell c x ↦ f (w : M × (c ⁻¹' Iio (f x) → M)).1 :=
    hX.mdifferentiable.continuous.comp (continuous_fst.comp continuous_subtypeVal)
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin k)) √ε ⊆ ball 0 √δ :=
    closedBall_subset_ball (Real.sqrt_lt_sqrt hε.le hεδ)
  have hdisc (_ : PUnit) : closedBall 0 √ε ∩ {y | ∀ j : Fin k, k ≤ j.val → y j = 0} ⊆ Φ.target :=
    inter_subset_left.trans (hsub.trans htgt.ge)
  have hnorm {w : hX.morseLatourCell c x} (hw : w ∈ Φ.source) :
      f (w : M × (c ⁻¹' Iio (f x) → M)).1 = f x - ‖Φ w‖ ^ 2 := by
    rw [hsrc] at hw
    rw [hΦ]
    exact hX.apply_fst_eq_sub_norm_take_sq ψ hk hψ hfψ (fun h ↦ (hbd w h).not_gt hw) hw
  have hfΦ (_ : PUnit) (w) (hw : w ∈ Φ.source) : f (w : M × (c ⁻¹' Iio (f x) → M)).1 =
      f x + ∑ j : Fin k, (if j.val < k then -1 else 1) * Φ w j ^ 2 := by
    simp [hnorm hw, EuclideanSpace.real_norm_sq_eq, sub_eq_add_neg]
  -- The lower part and the disc cover the Latour cell.
  have huniv : {w : hX.morseLatourCell c x | f (w : M × (c ⁻¹' Iio (f x) → M)).1 ≤ f x - ε} ∪
      ⋃ _ : PUnit, Φ.source ∩ Φ ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin k, k ≤ j.val → y j = 0} =
        univ := by
    refine eq_univ_of_forall fun w ↦ or_iff_not_imp_left.2 fun hw ↦ mem_iUnion.2 ⟨⟨⟩, ?_⟩
    rw [mem_ofPred_eq, not_le] at hw
    have hw' : w ∈ Φ.source := hsrc ▸ (by linarith : f x - δ < _)
    exact ⟨hw', by linarith [hnorm hw'], fun j hj ↦ absurd hj j.is_lt.not_ge⟩
  let e m := morseRelCWComplexCellEquiv (c := f x) hfe (fun _ : PUnit ↦ Φ) Subsingleton.pairwise
    (fun _ ↦ k) (fun _ ↦ le_rfl) hε hdisc hfΦ m
  rw [← huniv]
  refine ⟨morseRelCWComplex (c := f x) hfe (fun _ : PUnit ↦ Φ) Subsingleton.pairwise (fun _ ↦ k)
    (fun _ ↦ le_rfl) hε hdisc hfΦ, finite_morseRelCWComplex _ _ _ _ _ _ _ _,
    cellFrontier_morseRelCWComplex_subset _ _ _ _ _ _ _ _, (e k).symm ⟨⟨⟩, rfl⟩,
    fun ⟨m, s⟩ ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨⟨u, hu⟩, rfl⟩ := (e m).symm.surjective s
    subst hu
    rfl
  · have hn : ‖(EuclideanSpace.equiv (Fin k) ℝ).unitBallHomeomorph.symm z‖ ≤ 1 :=
      (EuclideanSpace.equiv (Fin k) ℝ).norm_unitBallHomeomorph_symm_le_one_iff.2
        (mem_closedBall_zero_iff.1 hz)
    have hid (v : EuclideanSpace ℝ (Fin k)) :
        LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb le_rfl) v = v := by
      ext i
      simp
    rw [coe_map_morseRelCWComplex, comp_apply, OpenPartialHomeomorph.morseCellMap_def, hid, hΦs,
      map_smul, OpenPartialHomeomorph.morseCellMap_def]
    refine hsub (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hn

end Chart

end IsAdaptedPseudoGradient

end TauCeti
