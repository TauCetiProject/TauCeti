/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Euclidean.CubicalGrid.SkeletonRetraction
public import TauCeti.Topology.MetricSpace.Lipschitz.Truncation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Lipschitz truncations of the retraction onto a grid skeleton

The retraction `TauCeti.gridRetraction ε j` onto the `j`-skeleton of the cubical grid of side `ε`
stretches each coordinate of `x` within its cell with radius the sup-norm distance
`ρ(x) = TauCeti.gridDualDist ε j x` to the dual skeleton. It is discontinuous along the dual
skeleton, where `ρ = 0`, and has no Lipschitz constant near it. Stretching with the radius
`max(m, ρ(x))` instead, for `m > 0`, gives a map `TauCeti.gridRetractionTrunc ε j m` which

* agrees with the retraction where `ρ ≥ m` (`TauCeti.gridRetractionTrunc_of_le`);
* fixes the `j`-skeleton (`TauCeti.gridRetractionTrunc_of_mem_gridSkeleton`);
* is Lipschitz on all of `ℝⁿ` (`TauCeti.lipschitzWith_gridRetractionTrunc`);
* near `x` has every Lipschitz constant above `√n ε / ρ(x)`
  (`TauCeti.gridLipschitzBound ε j x`), whatever `m` is
  (`TauCeti.exists_lipschitzOnWith_gridRetractionTrunc`);
* moves points by at most `√n ε / 2` (`TauCeti.norm_gridRetractionTrunc_sub_self_le`).

The bound `TauCeti.gridLipschitzBound ε j` is measurable (`TauCeti.measurable_gridLipschitzBound`),
and it is finite exactly off the dual skeleton (`TauCeti.gridLipschitzBound_lt_top_iff`).

So the truncations, translated by any vector, are Lipschitz truncations of the translated retraction
in the sense of `TauCeti.IsLipschitzTruncation`
(`TauCeti.isLipschitzTruncation_gridRetractionTrunc`). A current can be pushed forward along the
truncations, and the pushforwards converge as `m → 0` when the current does not charge the dual
skeleton and the `k`-th power of `ε / ρ` is integrable for its mass measure.

Radii above `ε / 2` are replaced by `ε / 2`, for which the stretch is the identity.

## References

* H. Federer, *Geometric Measure Theory*, 4.2.6–4.2.9 (the deformation theorem).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §5 (the deformation theorem).
-/

public section

open Filter Set
open scoped Topology NNReal ENNReal

namespace TauCeti

variable {ε m : ℝ} {n : ℕ} {j : Fin n} {x : EuclideanSpace ℝ (Fin n)}

/-- The radius `max (min m (ε / 2)) (gridDualDist ε j x)` with which the truncated retraction
stretches the coordinates of `x`. -/
private noncomputable def truncRadius (ε : ℝ) (j : Fin n) (m : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (min m (ε / 2)) (gridDualDist ε j x)

private theorem min_le_truncRadius : min m (ε / 2) ≤ truncRadius ε j m x :=
  le_max_left _ _

private theorem gridDualDist_le_truncRadius : gridDualDist ε j x ≤ truncRadius ε j m x :=
  le_max_right _ _

private theorem truncRadius_pos (hε : 0 < ε) (hm : 0 < m) : 0 < truncRadius ε j m x :=
  (lt_min hm (half_pos hε)).trans_le min_le_truncRadius

private theorem truncRadius_le (hε : 0 < ε) : truncRadius ε j m x ≤ ε / 2 :=
  max_le (min_le_right _ _) (gridDualDist_le hε j x)

private theorem lipschitzWith_truncRadius : LipschitzWith 1 (truncRadius ε j m) :=
  (lipschitzWith_gridDualDist ε j).const_max _

/-- The **truncated retraction** onto the `j`-skeleton of the cubical grid of side `ε`: every
coordinate of `x` is stretched within its cell with radius `max(m, ρ(x))`, where `ρ(x)` is the
sup-norm distance `TauCeti.gridDualDist ε j x` of `x` to the dual skeleton. Values of `m` above
`ε / 2` count as `ε / 2`. For `m > 0` it is Lipschitz, and it agrees with
`TauCeti.gridRetraction ε j` where `ρ ≥ m`. -/
noncomputable def gridRetractionTrunc (ε : ℝ) (j : Fin n) (m : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ gridStretch ε (max (min m (ε / 2)) (gridDualDist ε j x)) (x i)

@[simp]
theorem gridRetractionTrunc_apply (ε : ℝ) (j : Fin n) (m : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : gridRetractionTrunc ε j m x i =
      gridStretch ε (max (min m (ε / 2)) (gridDualDist ε j x)) (x i) := (rfl)

/-- The truncated retraction is the stretch with the radius `truncRadius ε j m x`. -/
private theorem gridRetractionTrunc_eq_toLp (ε : ℝ) (j : Fin n) (m : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : gridRetractionTrunc ε j m x =
      WithLp.toLp 2 fun i ↦ gridStretch ε (truncRadius ε j m x) (x i) := (rfl)

/-- The truncated retraction agrees with the retraction at sup-norm distance at least `m` from the
dual skeleton. -/
theorem gridRetractionTrunc_of_le (h : m ≤ gridDualDist ε j x) :
    gridRetractionTrunc ε j m x = gridRetraction ε j x := by
  ext i
  rw [gridRetractionTrunc_apply, gridRetraction_apply, max_eq_right (min_le_of_left_le h)]

/-- The truncated retraction fixes the points of the `j`-skeleton. -/
theorem gridRetractionTrunc_of_mem_gridSkeleton (hε : 0 < ε) (m : ℝ) (hx : x ∈ gridSkeleton ε j) :
    gridRetractionTrunc ε j m x = x := by
  ext i
  rw [gridRetractionTrunc_apply, (gridDualDist_eq_half_iff hε).2 hx,
    max_eq_right (min_le_right _ _), gridStretch_half hε]

/-- The truncated retraction moves points by at most `√n ε / 2`. -/
theorem norm_gridRetractionTrunc_sub_self_le (hε : 0 < ε) (m : ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖gridRetractionTrunc ε j m x - x‖ ≤ √n * (ε / 2) := by
  rw [gridRetractionTrunc_eq_toLp]
  exact norm_toLp_gridStretch_sub_self_le hε
    ((gridDualDist_nonneg ε j x).trans gridDualDist_le_truncRadius) x

/-- The Lipschitz estimate for the truncated retraction where the radius is at least `c`. -/
private theorem lipschitzOnWith_gridRetractionTrunc (hε : 0 < ε) {c : ℝ} (hc : 0 < c) :
    LipschitzOnWith (√n * (ε / c)).toNNReal (gridRetractionTrunc ε j m)
      {x | c ≤ truncRadius ε j m x} := by
  rw [funext (gridRetractionTrunc_eq_toLp ε j m)]
  exact lipschitzOnWith_toLp_gridStretch hc lipschitzWith_truncRadius.lipschitzOnWith
    fun _ hx ↦ ⟨hx, truncRadius_le hε⟩

/-- **The truncated retraction is Lipschitz**, with constant `√n ε / m` for `m ≤ ε / 2`. -/
theorem lipschitzWith_gridRetractionTrunc (hε : 0 < ε) (hm : 0 < m) (j : Fin n) :
    LipschitzWith (√n * (ε / min m (ε / 2))).toNNReal (gridRetractionTrunc ε j m) := by
  rw [← lipschitzOnWith_univ]
  exact (lipschitzOnWith_gridRetractionTrunc hε (lt_min hm (half_pos hε))).mono
    fun _ _ ↦ min_le_truncRadius

/-- The bound `√n ε / ρ(x)` for the local Lipschitz constants of the retraction onto the
`j`-skeleton of the cubical grid of side `ε` and of its truncations, where `ρ(x)` is the sup-norm
distance `TauCeti.gridDualDist ε j x` to the dual skeleton. For `ε > 0` it is infinite exactly on
the dual skeleton (`TauCeti.gridLipschitzBound_lt_top_iff`). -/
noncomputable def gridLipschitzBound (ε : ℝ) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal √n * (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε j x))

theorem gridLipschitzBound_def (ε : ℝ) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    gridLipschitzBound ε j x =
      ENNReal.ofReal √n * (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε j x)) := (rfl)

/-- The bound for the local Lipschitz constants is measurable. -/
@[fun_prop]
theorem measurable_gridLipschitzBound (ε : ℝ) (j : Fin n) :
    Measurable (gridLipschitzBound ε j) := by
  simp only [funext (gridLipschitzBound_def ε j)]
  fun_prop

/-- The bound for the local Lipschitz constants is finite exactly off the dual skeleton. -/
@[simp]
theorem gridLipschitzBound_lt_top_iff (hε : 0 < ε) :
    gridLipschitzBound ε j x < ⊤ ↔ 0 < gridDualDist ε j x := by
  have hn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (mod_cast j.pos)
  simp [gridLipschitzBound_def, lt_top_iff_ne_top, ENNReal.mul_eq_top,
    ENNReal.div_eq_top_iff, hn, hε]

/-- The bound for the local Lipschitz constants is at least one. -/
theorem one_le_gridLipschitzBound (hε : 0 < ε) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    1 ≤ gridLipschitzBound ε j x := by
  have hn : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (mod_cast j.pos)
  rw [gridLipschitzBound_def]
  refine one_le_mul (ENNReal.one_le_ofReal.2 hn) ?_
  rw [← ENNReal.div_self (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top]
  gcongr
  exact (gridDualDist_le hε j _).trans (half_le_self hε.le)

/-- **The local Lipschitz constants of the truncated retraction**: near `x` it has every Lipschitz
constant above some `r ≤ √n ε / ρ(x)` (`TauCeti.gridLipschitzBound ε j x`), where `ρ(x)` is the
sup-norm distance to the dual skeleton. The bound does not depend on the truncation; it is `∞` on
the dual skeleton. -/
theorem exists_lipschitzOnWith_gridRetractionTrunc (hε : 0 < ε) (hm : 0 < m) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ gridLipschitzBound ε j x ∧
      ∀ K : ℝ≥0, r < K → ∃ V ∈ 𝓝 x, LipschitzOnWith K (gridRetractionTrunc ε j m) V := by
  have hx : 0 < truncRadius ε j m x := truncRadius_pos hε hm
  refine ⟨(√n * (ε / truncRadius ε j m x)).toNNReal, ?_, fun K hK ↦ ?_⟩
  · rw [gridLipschitzBound_def, ENNReal.ofNNReal_toNNReal, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos hx]
    gcongr
    exact gridDualDist_le_truncRadius
  -- The bound with constant `√n ε / c` holds where the radius is at least `c`; let `c` increase to
  -- the radius at `x`.
  have hlim : Tendsto (fun c ↦ (√n * (ε / c)).toNNReal) (𝓝[<] truncRadius ε j m x)
      (𝓝 (√n * (ε / truncRadius ε j m x)).toNNReal) :=
    ((continuous_real_toNNReal.tendsto _).comp
      ((tendsto_const_nhds.div tendsto_id hx.ne').const_mul _)).mono_left nhdsWithin_le_nhds
  obtain ⟨c, hcK, hcx, hc⟩ := ((hlim.eventually_lt_const hK).and
    ((eventually_mem_nhdsWithin (s := Iio _)).and
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)))).exists
  exact ⟨_, lipschitzWith_truncRadius.continuous.continuousAt.eventually_const_le hcx,
    (lipschitzOnWith_gridRetractionTrunc hε hc).weaken hcK.le⟩

/-- The maps `x ↦ gridRetractionTrunc ε j m (x - a) + a` are Lipschitz truncations of the retraction
onto the skeleton of the grid translated by `a`, with the translate of the bound
`TauCeti.gridLipschitzBound` for the local Lipschitz constants. -/
theorem isLipschitzTruncation_gridRetractionTrunc (hε : 0 < ε) (j : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) :
    IsLipschitzTruncation (fun x ↦ gridDualDist ε j (x - a))
      (fun x ↦ gridLipschitzBound ε j (x - a))
      (fun x ↦ gridRetraction ε j (x - a) + a) fun m x ↦ gridRetractionTrunc ε j m (x - a) + a where
  continuous_u := (continuous_gridDualDist ε j).comp (continuous_id.sub continuous_const)
  eqOn m _ x hx := by
    dsimp only
    rw [gridRetractionTrunc_of_le hx]
  exists_lipschitzOnWith m hm x := by
    obtain ⟨r, hr, h⟩ := exists_lipschitzOnWith_gridRetractionTrunc hε hm j (x - a)
    refine ⟨r, hr, fun L hL ↦ ?_⟩
    obtain ⟨V, hV, hLV⟩ := h L hL
    refine ⟨(· - a) ⁻¹' V, (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds hV,
      fun x hx y hy ↦ ?_⟩
    simpa using hLV hx hy

end TauCeti
