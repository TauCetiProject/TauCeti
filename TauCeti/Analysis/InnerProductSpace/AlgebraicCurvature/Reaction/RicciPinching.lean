/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.ThreeDimensional
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Eigenvalues
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Strict inward reaction for three-dimensional Ricci pinching

For `0 < s < 1`, a three-dimensional algebraic curvature tensor of positive scalar curvature
with `Ric ≥ (s / 3) Scal g` moves strictly into this cone under a sufficiently small positive
step along the curvature reaction. At an active eigenvalue the derivative of the defining
inequality is positive by the three-eigenvalue polynomial.

See Topping, *Lectures on the Ricci Flow*, Theorem 9.7.5.

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter LinearMap Set
open LinearMap (BilinForm)
open scoped BigOperators RealInnerProductSpace Topology

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem active_ricci_pinching_polynomial_pos {a b c s : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hR : 0 < a + b + c)
    (heq : c = (s / 3) * (a + b + c)) :
    0 < (a - b) ^ 2 + c * (a + b) - (s / 3) * (2 * (a ^ 2 + b ^ 2 + c ^ 2)) := by
  have hc : 0 < c := heq ▸ mul_pos (div_pos hs (by norm_num)) hR
  calc
    0 < (1 - s / 3) * (a - b) ^ 2 + c ^ 2 * (1 - s) :=
      add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (sq_nonneg _))
        (mul_pos (sq_pos_of_ne_zero hc.ne') (sub_pos.mpr hs'))
    _ = _ := by linear_combination -(a + b - c) * heq

private theorem active_ricci_pinching_reaction_lt {r : FourTensor V} (hr : IsAlgebraicCurvature r)
    (e : OrthonormalBasis (Fin 3) ℝ V) (hdiag : ∀ i j, i ≠ j → ricci r (e i) (e j) = 0)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) (hR : 0 < scalar r) (i : Fin 3)
    (heq : ricci r (e i) (e i) = (s / 3) * scalar r) :
    (s / 3) * scalar (reactionTensor r) < ricci (reactionTensor r) (e i) (e i) := by
  have hsum (f : Fin 3 → ℝ) : (∑ j, f j) = f (i + 1) + f (i + 2) + f i := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> norm_num <;> ring
  rw [scalar_apply, BilinMap.metricTrace_eq_sum _ e, hsum] at hR heq
  rw [hr.scalar_reactionTensor_of_ricci_diagonal e hdiag, hsum,
    hr.ricci_reactionTensor_apply_self_of_ricci_diagonal_finThree e hdiag]
  exact sub_pos.mp (active_ricci_pinching_polynomial_pos hs hs' hR heq)

/-- For `0 < s < 1`, the curvature reaction points strictly into the three-dimensional
Ricci pinching cone at every point of positive scalar curvature. More explicitly, every
sufficiently small positive step along the reaction satisfies the strict Ricci bound in all
nonzero directions. -/
theorem IsAlgebraicCurvature.eventually_scalar_mul_norm_sq_lt_ricci_add_smul_reactionTensor
    {r : FourTensor V} (hr : IsAlgebraicCurvature r) (hn : Module.finrank ℝ V = 3)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) (hR : 0 < scalar r)
    (hpin : ∀ v, (s / 3) * scalar r * ‖v‖ ^ 2 ≤ ricci r v v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v ≠ 0,
      (s / 3) * scalar (r + t • FourTensor.reactionTensor r) * ‖v‖ ^ 2 <
        ricci (r + t • FourTensor.reactionTensor r) v v := by
  let e := hr.isSymmetric_ricciEndomorphism.eigenvectorBasis hn
  have hdiag (i j : Fin 3) (hij : i ≠ j) : ricci r (e i) (e j) = 0 := by
    simpa [e, e.inner_eq_ite, hij] using hr.ricci_eigenvectorBasis_apply hn i (e j)
  let B (q : FourTensor V) : BilinForm ℝ V := ricci q - ((s / 3) * scalar q) • innerₗ V
  have hB (q : FourTensor V) (v : V) :
      B q v v = ricci q v v - (s / 3) * scalar q * ‖v‖ ^ 2 := by
    simp [B]
  have hstep (t : ℝ) :
      B (r + t • FourTensor.reactionTensor r) = B r + t • B (FourTensor.reactionTensor r) := by
    ext u v
    simp [B]
    ring
  have hsmall (i : Fin 3) :
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 < B r (e i) (e i) + t * B (FourTensor.reactionTensor r) (e i) (e i) := by
    have hnrm : ‖e i‖ = 1 := e.orthonormal.1 i
    have hle : 0 ≤ B r (e i) (e i) := sub_nonneg.mpr (hpin (e i)) |>.trans_eq (hB _ _).symm
    rcases hle.eq_or_lt with heq | hlt
    · have hactive : ricci r (e i) (e i) = (s / 3) * scalar r := by
        rw [hB, hnrm, one_pow, mul_one] at heq
        exact sub_eq_zero.mp heq.symm
      have hQ : 0 < B (FourTensor.reactionTensor r) (e i) (e i) := by
        rw [hB, hnrm, one_pow, mul_one]
        exact sub_pos.mpr (active_ricci_pinching_reaction_lt hr e hdiag hs hs' hR i hactive)
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      rw [← heq, zero_add]
      exact mul_pos ht hQ
    · have hc : Continuous
          (fun t : ℝ ↦ B r (e i) (e i) + t * B (FourTensor.reactionTensor r) (e i) (e i)) :=
        continuous_const.add (continuous_id.mul continuous_const)
      exact (hc.continuousAt.continuousWithinAt.eventually_const_lt (by simpa using hlt))
  filter_upwards [eventually_all.2 hsmall] with t ht v hv
  apply sub_pos.mp
  rw [← hB]
  have horth : (B (r + t • FourTensor.reactionTensor r)).iIsOrtho e.toBasis := by
    refine LinearMap.BilinForm.iIsOrtho_def.mpr ?_
    intro i j hij
    rw [hstep]
    simp [B, hdiag i j hij, e.inner_eq_ite, hij,
      hr.ricci_reactionTensor_apply_eq_zero_of_ricci_diagonal_finThree e hdiag i j hij]
  refine horth.apply_self_pos (fun i ↦ ?_) hv
  simpa [hstep] using ht i

end TauCeti.FourTensor
