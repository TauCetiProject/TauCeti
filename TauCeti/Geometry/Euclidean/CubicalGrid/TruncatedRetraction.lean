/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.CubicalGrid.SkeletonRetraction

/-!
# Lipschitz truncations of the retraction onto a grid skeleton

The retraction `TauCeti.gridRetraction ε j` onto the `j`-skeleton of the cubical grid of side `ε`
stretches each coordinate of `x` within its cell with radius the sup-norm distance
`ρ(x) = TauCeti.gridDualDist ε j x` to the dual skeleton. It is discontinuous along the dual
skeleton, where `ρ = 0`, and has no Lipschitz constant near it. Stretching with the radius
`max(m, ρ(x))` instead, for `m > 0`, gives a map `TauCeti.gridRetractionTrunc ε j m` which

* agrees with the retraction where `ρ ≥ m` (`TauCeti.gridRetractionTrunc_of_le`);
* is Lipschitz on all of `ℝⁿ` (`TauCeti.lipschitzWith_gridRetractionTrunc`);
* near `x` has every Lipschitz constant above `√n ε / ρ(x)`, whatever `m` is
  (`TauCeti.exists_lipschitzOnWith_gridRetractionTrunc`);
* moves points by at most `√n ε / 2` (`TauCeti.norm_gridRetractionTrunc_sub_self_le`).

So a current can be pushed forward along the truncations, and the pushforwards converge as `m → 0`
when the current does not charge the dual skeleton and the `k`-th power of `ε / ρ` is integrable for
its mass measure.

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

private theorem truncRadius_pos (hε : 0 < ε) (hm : 0 < m) : 0 < truncRadius ε j m x :=
  lt_max_of_lt_left (lt_min hm (half_pos hε))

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

/-- The truncated retraction agrees with the retraction at sup-norm distance at least `m` from the
dual skeleton. -/
theorem gridRetractionTrunc_of_le (h : m ≤ gridDualDist ε j x) :
    gridRetractionTrunc ε j m x = gridRetraction ε j x := by
  ext i
  rw [gridRetractionTrunc_apply, gridRetraction_apply, max_eq_right (min_le_of_left_le h)]

/-- The truncated retraction moves points by at most `√n ε / 2`. -/
theorem norm_gridRetractionTrunc_sub_self_le (hε : 0 < ε) (m : ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖gridRetractionTrunc ε j m x - x‖ ≤ √n * (ε / 2) :=
  norm_toLp_gridStretch_sub_self_le hε ((gridDualDist_nonneg ε j x).trans (le_max_right _ _)) x

/-- The Lipschitz estimate for the truncated retraction where the radius is at least `c`. -/
private theorem lipschitzOnWith_gridRetractionTrunc (hε : 0 < ε) {c : ℝ} (hc : 0 < c) :
    LipschitzOnWith (√n * (ε / c)).toNNReal (gridRetractionTrunc ε j m)
      {x | c ≤ truncRadius ε j m x} :=
  lipschitzOnWith_toLp_gridStretch hc lipschitzWith_truncRadius.lipschitzOnWith
    fun _ hx ↦ ⟨hx, truncRadius_le hε⟩

/-- **The truncated retraction is Lipschitz**, with constant `√n ε / m` for `m ≤ ε / 2`. -/
theorem lipschitzWith_gridRetractionTrunc (hε : 0 < ε) (hm : 0 < m) (j : Fin n) :
    LipschitzWith (√n * (ε / min m (ε / 2))).toNNReal (gridRetractionTrunc ε j m) := by
  rw [← lipschitzOnWith_univ]
  exact (lipschitzOnWith_gridRetractionTrunc hε (lt_min hm (half_pos hε))).mono
    fun x _ ↦ le_max_left (min m (ε / 2)) (gridDualDist ε j x)

/-- **The local Lipschitz constants of the truncated retraction**: near `x` it has every Lipschitz
constant above some `r ≤ √n ε / ρ(x)`, where `ρ(x)` is the sup-norm distance to the dual skeleton.
The bound does not depend on the truncation; it is `∞` on the dual skeleton. -/
theorem exists_lipschitzOnWith_gridRetractionTrunc (hε : 0 < ε) (hm : 0 < m) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ ENNReal.ofReal √n *
        (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε j x)) ∧
      ∀ K : ℝ≥0, r < K → ∃ V ∈ 𝓝 x, LipschitzOnWith K (gridRetractionTrunc ε j m) V := by
  have hx : 0 < truncRadius ε j m x := truncRadius_pos hε hm
  refine ⟨(√n * (ε / truncRadius ε j m x)).toNNReal, ?_, fun K hK ↦ ?_⟩
  · rw [ENNReal.ofNNReal_toNNReal, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hx]
    gcongr
    exact le_max_right _ _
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

end TauCeti
