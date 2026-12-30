/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.DiagonalQuadratic
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Coordinates
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Maps along which a quadratic model decreases quadratically

Let `q y = ∑ᵢ aᵢ yᵢ² / 2` be the quadratic model of a Morse function near a critical point, and `G`
a map from a normed space `W`, differentiable at `0`, along which the model decreases at least
quadratically: `q (G w - G 0) ≤ -c ‖w‖²` for small `w`, with `c > 0`. Passing to the limit along
rays, `q (G' w) ≤ -c ‖w‖²` for the derivative `G'` of `G` at `0`. So the coordinates of `G' w` in
the directions of negative weight do not all vanish unless `w = 0`: the derivative is injective and
its image meets the span of the directions of nonnegative weight only in `0`. When `W` has
dimension the Morse index `k = #{i | aᵢ < 0}`, this makes the image complementary (transverse) to
those directions, and the wedge of the coframe over the directions of negative weight therefore
pulls back to a nonzero form at `0`.

The parametrization of the unstable manifold of a critical point is such a map.

## Main results

* `TauCeti.diagonalQuadratic_fderiv_le`: the derivative inherits the quadratic decrease.
* `TauCeti.eq_zero_of_diagonalQuadratic_le`: only `w = 0` has a derivative with vanishing
  coordinates of negative weight.
* `OrthonormalBasis.apply_fderiv_ne_zero_of_diagonalQuadratic_le`: the wedge of the coframe in the
  directions of negative weight does not vanish on the derivative.
-/

public section

open Filter Module Topology
open scoped RealInnerProductSpace

variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W] {a : ι → ℝ} {c : ℝ}

namespace TauCeti

/-- If the quadratic model with weights `a` decreases at least quadratically along a map `G`
differentiable at `0`, then it does so along the derivative of `G` at `0`. -/
theorem diagonalQuadratic_fderiv_le {G : W → ι → ℝ} (hG : DifferentiableAt ℝ G 0)
    (h : ∀ᶠ w in 𝓝 0, diagonalQuadratic a (G w - G 0) ≤ -(c * ‖w‖ ^ 2)) (w : W) :
    diagonalQuadratic a (fderiv ℝ G 0 w) ≤ -(c * ‖w‖ ^ 2) := by
  have hd : HasDerivAt (fun s : ℝ ↦ G (s • w)) (fderiv ℝ G 0 w) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have h2 : HasFDerivAt G (fderiv ℝ G 0) ((0 : ℝ) • w) := by
      rw [zero_smul]; exact hG.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hlim := ((contDiff_diagonalQuadratic a (n := 0)).continuous.tendsto _).comp
    hd.tendsto_slope_zero
  refine le_of_tendsto hlim ?_
  have ht : Tendsto (fun s : ℝ ↦ s • w) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ ↦ s • w) (𝓝 0) (𝓝 ((0 : ℝ) • w)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually h, self_mem_nhdsWithin] with s hs hs0
  have hs0' : s ≠ 0 := hs0
  have hq : diagonalQuadratic a (s⁻¹ • (G (s • w) - G 0)) =
      s⁻¹ ^ 2 * diagonalQuadratic a (G (s • w) - G 0) := by
    simp only [diagonalQuadratic_apply, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [Function.comp_apply, zero_add, zero_smul, hq]
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

/-- If the quadratic model with weights `a` decreases at least quadratically along a map `G`
differentiable at `0`, the derivative of `G` at `0` has no value at a nonzero vector whose
coordinates of negative weight all vanish. -/
theorem eq_zero_of_diagonalQuadratic_le {G : W → ι → ℝ} (hG : DifferentiableAt ℝ G 0) (hc : 0 < c)
    (h : ∀ᶠ w in 𝓝 0, diagonalQuadratic a (G w - G 0) ≤ -(c * ‖w‖ ^ 2)) {w : W}
    (hw : ∀ i, a i < 0 → fderiv ℝ G 0 w i = 0) : w = 0 := by
  have hge : 0 ≤ diagonalQuadratic a (fderiv ℝ G 0 w) := by
    rw [diagonalQuadratic_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rcases lt_or_ge (a i) 0 with hi | hi
    · simp [hw i hi]
    · positivity
  by_contra hw0
  have : 0 < c * ‖w‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.2 hw0) 2)
  linarith [diagonalQuadratic_fderiv_le hG h w]

end TauCeti

namespace OrthonormalBasis

open TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [LinearOrder ι] (b : OrthonormalBasis ι ℝ V) {k : ℕ}

/-- The wedge of the coframe in the directions of negative weight does not vanish on the derivative
at `0` of a map along which the quadratic model decreases at least quadratically. -/
theorem apply_fderiv_ne_zero_of_diagonalQuadratic_le
    (hk : (Finset.univ.filter fun i ↦ a i < 0).card = k) {η : V [⋀^Fin k]→L[ℝ] ℝ}
    (hη : b.alternatingFormCoeffs k η = Pi.single (Finset.univ.filter fun i ↦ a i < 0) 1)
    {G : W → V} (hG : DifferentiableAt ℝ G 0) (hc : 0 < c)
    (h : ∀ᶠ w in 𝓝 0, diagonalQuadratic a (b.toBasis.equivFunL (G w - G 0)) ≤ -(c * ‖w‖ ^ 2))
    (w : Basis (Fin k) ℝ W) : η (fun j ↦ fderiv ℝ G 0 (w j)) ≠ 0 := by
  refine b.apply_ne_zero_of_alternatingFormCoeffs_eq_single hk hη fun d hd ↦ ?_
  let e := b.toBasis.equivFunL
  have hGe : fderiv ℝ (e ∘ G) 0 = (e : V →L[ℝ] ι → ℝ) ∘L fderiv ℝ G 0 := e.comp_fderiv
  -- A combination of the vectors is the derivative of `G` along the combination of `w`.
  have hsum : ∑ j, d j • w j = 0 := by
    refine eq_zero_of_diagonalQuadratic_le (a := a) (e.differentiableAt.comp 0 hG) hc
      (by simpa only [Function.comp_apply, map_sub] using h) fun i hi ↦ ?_
    have hi' := hd i (by simpa using hi)
    rw [hGe, ContinuousLinearMap.comp_apply, map_sum]
    simp only [map_smul]
    simpa [e, OrthonormalBasis.repr_apply_apply, inner_sum, inner_smul_right] using hi'
  exact funext (Fintype.linearIndependent_iff.1 w.linearIndependent d hsum)

end OrthonormalBasis
