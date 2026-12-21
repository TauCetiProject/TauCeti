/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Basic
import TauCeti.Algebra.ArraySymmetry
import TauCeti.Data.Fin.VecNotation

/-!
# Traced slot actions of algebraic curvature

Antisymmetrizing the trace of its action on the four tensor inputs gives two Ricci
contractions minus the quadratic reaction tensor.

## References

* P. Topping, *Lectures on the Ricci Flow*, Cambridge University Press (2006), Section 2.4,
  equation (2.4.2) and the ensuing antisymmetrization.
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
-/

public noncomputable section

open scoped RealInnerProductSpace

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem sum_raisedCurvature_second_slot_sub
    (r : FourTensor V) (hr : IsAlgebraicCurvature r) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ V) (u v z w : V) :
    let K := r.raisedCurvature
    (∑ i, (r ![e i, K u (e i) v, z, w] - r ![e i, K v (e i) u, z, w])) =
      -(∑ i, ∑ j, r ![u, v, e i, e j] * r ![z, w, e i, e j]) := by
  let K := r.raisedCurvature
  dsimp only
  have hsum (a c : V) :
      (∑ i, r ![e i, K a (e i) c, z, w]) =
        -(∑ i, ∑ j, r ![z, w, e i, e j] * r ![a, e i, c, e j]) := by
    have h := sum_apply_raisedCurvature_eq_neg_sum_mul r hr.antisymm_last e
      (FourTensor.toLinearMap₄ r z w).flip a c
    simp only [LinearMap.flip_apply, FourTensor.toLinearMap₄_apply] at h
    calc
      _ = ∑ i, r ![z, w, e i, K a (e i) c] :=
        Finset.sum_congr rfl fun i _ ↦ hr.swap_pairs (e i) (K a (e i) c) z w
      _ = _ := h
  calc
    _ = -(∑ i, ∑ j, (r ![z, w, e i, e j] * r ![u, e i, v, e j] -
        r ![z, w, e i, e j] * r ![v, e i, u, e j])) := by
      rw [Finset.sum_sub_distrib, hsum, hsum]
      simp only [Finset.sum_sub_distrib]
      ring
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hcross := eq_sub_of_swap_pairs_of_cyclic_eq_zero (fun a b c d ↦ r ![a, b, c, d])
        hr.antisymm_first hr.swap_pairs hr.cyclic_eq_zero u v (e i) (e j)
      have h : r ![u, e i, v, e j] - r ![v, e i, u, e j] = r ![u, v, e i, e j] := by
        simpa only [hr.swap_pairs u (e j) v (e i)] using hcross.symm
      rw [← mul_sub, h]
      ring

private theorem sum_raisedCurvature_third_slot
    (r : FourTensor V) (hr : IsAlgebraicCurvature r) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ V) (u v z w : V) :
    let K := r.raisedCurvature
    (∑ i, r ![e i, v, K u (e i) z, w]) =
      -(∑ i, ∑ j, r ![u, e i, z, e j] * r ![v, e i, w, e j]) := by
  let K := r.raisedCurvature
  dsimp only
  have hcontraction : (∑ i, r ![e i, v, K u (e i) z, w]) =
      -(∑ i, ∑ j, r ![e i, v, e j, w] * r ![u, e i, z, e j]) := by
    simpa only [LinearMap.BilinForm.flip_apply, FourTensor.ricciSlice_apply] using
      sum_apply_raisedCurvature_eq_neg_sum_mul r hr.antisymm_last e
        (FourTensor.ricciSlice r v w).flip u z
  rw [hcontraction]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hr.swap_first_last (e i) v]
  ring

private theorem sum_raisedCurvature_first_slot
    (r : FourTensor V) (hr : IsAlgebraicCurvature r) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ V) (u v z w : V) :
    let K := r.raisedCurvature
    (∑ i, r ![K u (e i) (e i), v, z, w]) =
      ∑ j, ricci r u (e j) * r ![e j, v, z, w] := by
  let B := r.toContinuousLinearMap ![u, v, z, w] 0
  simpa only [B, ContinuousMultilinearMap.toContinuousLinearMap_apply,
    Matrix.update_vec4_zero] using
      sum_apply_raisedCurvature_last_two_diag_eq_sum_mul r hr.antisymm_first hr.antisymm_last e B u

/-- The antisymmetrized trace of the curvature action on the curvature four-tensor is
the sum of its first two Ricci slot terms minus the quadratic reaction. -/
theorem IsAlgebraicCurvature.sum_endomorphismSlotSum_raisedCurvature_sub
    {r : FourTensor V} (hr : IsAlgebraicCurvature r) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ V) (u v z w : V) :
    (∑ i, (r.endomorphismSlotSum (r.raisedCurvature u (e i)).toContinuousLinearMap ![e i, v, z, w] -
      r.endomorphismSlotSum (r.raisedCurvature v (e i)).toContinuousLinearMap ![e i, u, z, w])) =
      (∑ j, (ricci r u (e j) * r ![e j, v, z, w] +
        ricci r v (e j) * r ![u, e j, z, w])) -
      FourTensor.reactionTensor r ![u, v, z, w] := by
  let K := r.raisedCurvature
  have h1 := sum_raisedCurvature_first_slot r hr e u v z w
  have h1' := sum_raisedCurvature_first_slot r hr e v u z w
  have h2 := sum_raisedCurvature_second_slot_sub r hr e u v z w
  have h3 := sum_raisedCurvature_third_slot r hr e u v z w
  have h3' := sum_raisedCurvature_third_slot r hr e v u z w
  have h4 := sum_raisedCurvature_third_slot r hr e u v w z
  have h4' := sum_raisedCurvature_third_slot r hr e v u w z
  have hswap : (∑ i, ricci r v (e i) * r ![e i, u, z, w]) =
      -(∑ i, ricci r v (e i) * r ![u, e i, z, w]) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hr.antisymm_first (e i) u, mul_neg]
  have hlast (a b : V) : (∑ i, r ![e i, b, z, K a (e i) w]) =
      -(∑ i, r ![e i, b, K a (e i) w, z]) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hr.antisymm_last _ _ _ _
  have hQ := FourTensor.reactionTensor_apply_orthonormalBasis e r u v z w
  have hcomm (a b c d : V) :
      (∑ i, ∑ j, r ![a, e i, b, e j] * r ![c, e i, d, e j]) =
        ∑ i, ∑ j, r ![c, e i, d, e j] * r ![a, e i, b, e j] :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  dsimp only at h1 h1' h2 h3 h3' h4 h4' ⊢
  rw [hcomm v z u w] at h3'
  rw [hcomm v w u z] at h4'
  rw [Finset.sum_sub_distrib] at h2
  dsimp only [K] at h3' h4' hlast hswap hQ
  simp only [endomorphismSlotSum_apply_vec, LinearMap.coe_toContinuousLinearMap',
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hlast u v, hlast v u]
  rw [hswap] at h1'
  linarith only [h1, h1', h2, h3, h3', h4, h4', hQ]

end TauCeti.FourTensor
