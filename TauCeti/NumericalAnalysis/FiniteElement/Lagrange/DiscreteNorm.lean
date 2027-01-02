/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq

/-!
# The discrete nodal norm of Lagrange functions

For `0 < k`, the mesh-weighted sum of squared nodal values controls the squared `L²` norm
with a constant depending only on the dimension and degree. The proof integrates a pointwise
bound over balls around the nodes and needs no bound on their overlap.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 6.2.7, p. 157.
-/

public section

open Set MeasureTheory Metric

namespace TauCeti.SimplicialMesh

variable {d k : ℕ} (M : SimplicialMesh d)

/-- For `0 < k`, the squared continuous `L²` norm is bounded by the mesh-weighted nodal sum
times a constant depending only on the dimension and degree, without shape regularity or
quasi-uniformity. For linear elements the constant is the volume of the unit ball
(Brenner and Scott, Lemma 6.2.7). -/
theorem norm_value_lagrangeEquivW1p_sq_le (hk : 0 < k) (v : M.lagrangeSpace k) :
    ‖W1p.value (M.lagrangeEquivW1p k 2 v).val‖ ^ 2 ≤
      M.meshSize ^ d * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (if k = 1 then 1 else Fintype.card (LatticeIndex d k) * (k : ℝ) ^ k) ^ 2) *
          ∑ᶠ a : M.globalNodes k, v.val a ^ 2 := by
  let := Fintype.ofFinite (M.globalNodes k)
  rw [finsum_eq_sum_of_fintype]
  let C := if k = 1 then 1 else Fintype.card (LatticeIndex d k) * (k : ℝ) ^ k
  -- Every point is within one mesh diameter of a node controlling its value.
  let f (a : M.globalNodes k) := (closedBall a.val M.meshSize).indicator
    (fun _ ↦ (C * v.val a) ^ 2)
  have hf (a : M.globalNodes k) : Integrable (f a) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hle (x) (hx : x ∈ M.domain) : v.val x ^ 2 ≤ ∑ a, f a x := by
    obtain ⟨i, hi⟩ := M.mem_domain.mp hx
    obtain ⟨j, hj⟩ := M.exists_abs_le_mul_abs_node hk v hi
    let a : M.globalNodes k := ⟨_, M.range_node_subset_globalNodes k i (mem_range_self j)⟩
    have hd : x ∈ closedBall a.val M.meshSize :=
      ((M.cell i).dist_le_cellDiam hi ((M.cell i).node_mem_closedInterior hk j)).trans
        (by rw [Affine.Simplex.cellDiam_def]; exact M.diam_le_meshSize i)
    refine le_trans ?_ (Finset.single_le_sum (f := fun b ↦ f b x)
      (fun b _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) (Finset.mem_univ a))
    simp only [f, indicator_of_mem hd, sq_le_sq, abs_mul]
    exact hj.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))
  rw [L2.norm_sq_eq_integral_sq_of_ae_eq (M.value_lagrangeEquivW1p_ae v)]
  have hi := integrable_finsetSum Finset.univ (fun a _ ↦ hf a)
  calc
    _ ≤ ∫ x in M.domainOpens, ∑ a, f a x :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hi.integrableOn
        ((ae_restrict_iff' M.domainOpens.isOpen.measurableSet).2
          (ae_of_all _ fun x hx ↦ hle x (M.domainOpens_subset_domain hx)))
    _ ≤ ∫ x, ∑ a, f a x := setIntegral_le_integral hi (ae_of_all _ fun x ↦
      Finset.sum_nonneg fun a _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
    _ = _ := by
      rw [integral_finsetSum _ (fun a _ ↦ hf a), Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const,
          Measure.addHaar_real_closedBall volume _ M.meshSize_nonneg,
          finrank_euclideanSpace_fin, smul_eq_mul, mul_pow]
        simp only [C, mul_assoc]

end TauCeti.SimplicialMesh
