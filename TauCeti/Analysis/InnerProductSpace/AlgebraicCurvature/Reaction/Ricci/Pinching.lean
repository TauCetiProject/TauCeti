/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.ThreeDimensional
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Dimension
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.RicciPinching
import TauCeti.Analysis.InnerProductSpace.BilinearForm.Spectrum
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Strict inward reaction for three-dimensional Ricci pinching

For `s ≠ 0` and `s < 1`, a three-dimensional bivector-symmetric tensor of nonzero scalar curvature
with `Ric ≥ (s / 3) Scal g` moves strictly into this cone under a sufficiently small positive
step along the curvature reaction. At an active eigenvalue the derivative of the defining
inequality is positive by the three-eigenvalue polynomial.

For the positive scalar curvature case, see Topping, *Lectures on the Ricci Flow*, Theorem 9.7.5.

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter LinearMap Set
open scoped BigOperators RealInnerProductSpace Topology

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem active_ricci_pinching_polynomial_pos {a b c s : ℝ}
    (hs : s ≠ 0) (hs' : s < 1) (hR : a + b + c ≠ 0)
    (heq : c = (s / 3) * (a + b + c)) :
    0 < (a - b) ^ 2 + c * (a + b) - (s / 3) * (2 * (a ^ 2 + b ^ 2 + c ^ 2)) := by
  have hc : c ≠ 0 := heq ▸ mul_ne_zero (div_ne_zero hs (by norm_num)) hR
  calc
    0 < (1 - s / 3) * (a - b) ^ 2 + c ^ 2 * (1 - s) :=
      add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (sq_nonneg _))
        (mul_pos (sq_pos_of_ne_zero hc) (sub_pos.mpr hs'))
    _ = _ := by linear_combination -(a + b - c) * heq

private theorem active_ricci_pinching_reaction_lt {r : FourTensor V} (hr : IsBivectorSymmetric r)
    (e : OrthonormalBasis (Fin 3) ℝ V) (hdiag : ∀ i j, i ≠ j → ricci r (e i) (e j) = 0)
    {s : ℝ} (hs : s ≠ 0) (hs' : s < 1) (hR : scalar r ≠ 0) (i : Fin 3)
    (heq : ricci r (e i) (e i) = (s / 3) * scalar r) :
    (s / 3) * scalar (reactionTensor r) < ricci (reactionTensor r) (e i) (e i) := by
  have hsum (f : Fin 3 → ℝ) : (∑ j, f j) = f (i + 1) + f (i + 2) + f i := by
    rw [TauCeti.sum_fin_three_rotate f i]
    ac_rfl
  rw [scalar_apply, BilinMap.metricTrace_eq_sum _ e, hsum] at hR heq
  have hdim : Module.finrank ℝ V < 4 :=
    (Module.finrank_eq_card_basis e.toBasis).trans_lt (by decide)
  have hac := hr.isAlgebraicCurvature_of_finrank_lt_four hdim
  rw [hac.scalar_reactionTensor_of_ricci_diagonal e hdiag, hsum,
    hr.ricci_reactionTensor_apply_self_finThree e i,
    hdiag (i + 1) (i + 2) (by fin_cases i <;> decide)]
  simpa using sub_pos.mp (active_ricci_pinching_polynomial_pos hs hs' hR heq)

/-- If `Module.finrank ℝ V = 3`, `s ≠ 0`, and `s < 1`, the curvature reaction points strictly inward
at every point of the cone `Ric ≥ (s / 3) Scal g` with nonzero scalar curvature.
Every sufficiently small positive step along the reaction satisfies the strict Ricci bound
in all nonzero directions. -/
theorem IsBivectorSymmetric.eventually_scalar_mul_norm_sq_lt_ricci_add_smul_reactionTensor
    {r : FourTensor V} (hr : IsBivectorSymmetric r) (hn : Module.finrank ℝ V = 3)
    {s : ℝ} (hs : s ≠ 0) (hs' : s < 1) (hR : scalar r ≠ 0)
    (hpin : ∀ v, (s / 3) * scalar r * ‖v‖ ^ 2 ≤ ricci r v v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v ≠ 0,
      (s / 3) * scalar (r + t • FourTensor.reactionTensor r) * ‖v‖ ^ 2 <
        ricci (r + t • FourTensor.reactionTensor r) v v := by
  have hT := isSymmetric_bilinFormToEnd_iff.mpr hr.isSymm_ricci
  let e := hT.eigenvectorBasis hn
  have hdiag (i j : Fin 3) (hij : i ≠ j) : ricci r (e i) (e j) = 0 := by
    calc
      ricci r (e i) (e j) = hT.eigenvalues hn i * ⟪e i, e j⟫ :=
        hT.bilinForm_apply_eigenvectorBasis hn i (e j)
      _ = 0 := by rw [e.inner_eq_ite, ite_eq_right hij, mul_zero]
  let B := ricciPinchingForm V s
  have hB (q : FourTensor V) (v : V) :
      B q v v = ricci q v v - (s / 3) * scalar q * ‖v‖ ^ 2 := by
    simp only [B, ricciPinchingForm_apply, hn, Nat.cast_ofNat, real_inner_self_eq_norm_sq]
  have hBunit (q : FourTensor V) (i : Fin 3) :
      B q (e i) (e i) = ricci q (e i) (e i) - (s / 3) * scalar q := by
    rw [hB, e.orthonormal.1 i, one_pow, mul_one]
  have hsmall (i : Fin 3) :
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 < B r (e i) (e i) + t * B (FourTensor.reactionTensor r) (e i) (e i) := by
    have hle : 0 ≤ B r (e i) (e i) := by
      rw [hB]
      exact sub_nonneg.mpr (hpin (e i))
    rcases hle.eq_or_lt with heq | hlt
    · have hactive : ricci r (e i) (e i) = (s / 3) * scalar r := by
        rw [hBunit] at heq
        exact sub_eq_zero.mp heq.symm
      have hQ : 0 < B (FourTensor.reactionTensor r) (e i) (e i) := by
        rw [hBunit]
        exact sub_pos.mpr (active_ricci_pinching_reaction_lt hr e hdiag hs hs' hR i hactive)
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      rw [← heq, zero_add]
      exact mul_pos ht hQ
    · have hc : Continuous
          (fun t : ℝ ↦ B r (e i) (e i) + t * B (FourTensor.reactionTensor r) (e i) (e i)) :=
        continuous_const.add (continuous_id.mul continuous_const)
      exact (hc.continuousAt.continuousWithinAt.eventually_const_lt (by simpa using hlt))
  filter_upwards [eventually_all.2 hsmall] with t ht v hv
  have hac := hr.isAlgebraicCurvature_of_finrank_lt_four (hn.trans_lt (by decide))
  have horth : (B (r + t • FourTensor.reactionTensor r)).iIsOrtho e.toBasis := by
    refine LinearMap.BilinForm.iIsOrtho_def.mpr ?_
    intro i j hij
    rw [map_add, map_smul]
    simp [B, ricciPinchingForm_apply, hdiag i j hij, e.inner_eq_ite, hij,
      hac.ricci_reactionTensor_apply_eq_zero_of_ricci_diagonal_finThree e hdiag i j hij]
  have hpos := horth.apply_self_pos (fun i ↦ by simpa [map_add, map_smul] using ht i) hv
  rw [hB] at hpos
  exact sub_pos.mp hpos

end TauCeti.FourTensor
