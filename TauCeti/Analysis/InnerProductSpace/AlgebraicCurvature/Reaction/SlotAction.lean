/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Data.Fin.VecNotation

/-!
# Traced slot actions of algebraic curvature

Index raising converts the last pair of a curvature four-tensor into an endomorphism.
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

/-- Raising the output slot of `r` gives the curvature endomorphism acting on the last input. -/
def raisedCurvature (r : FourTensor V) (u v : V) : V →ₗ[ℝ] V :=
  bilinFormToEnd ((r.toLinearMap₄ u v).flip)

/-- Lowering the raised curvature endomorphism recovers the original tensor. -/
@[simp] theorem inner_raisedCurvature_left (r : FourTensor V) (u v z w : V) :
    ⟪r.raisedCurvature u v w, z⟫ = r ![u, v, z, w] := by
  simp only [raisedCurvature, LinearMap.BilinForm.inner_bilinFormToEnd_left,
    LinearMap.flip_apply, toLinearMap₄_apply]

/-- Transposing the coefficients of the raised curvature in a bilinear contraction
changes the sign. -/
theorem sum_apply_raisedCurvature_eq_neg_sum_mul (r : FourTensor V)
    (hr : IsAlgebraicCurvature r) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)
    (B : LinearMap.BilinForm ℝ V) (a c : V) :
    (∑ i, B (r.raisedCurvature a (e i) c) (e i)) =
      -(∑ i, ∑ j, B (e j) (e i) * r ![a, e i, c, e j]) := by
  have hK (i : ι) (u v : V) : ⟪r.raisedCurvature a (e i) u, v⟫ =
      -⟪u, r.raisedCurvature a (e i) v⟫ := by
    rw [← real_inner_comm u, inner_raisedCurvature_left, inner_raisedCurvature_left,
      hr.antisymm_last a (e i) v u]
  simpa only [inner_raisedCurvature_left] using
    e.sum_apply_eq_neg_sum_mul_inner_of_skew (fun i ↦ r.raisedCurvature a (e i)) hK B c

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
    have h := sum_apply_raisedCurvature_eq_neg_sum_mul r hr e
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
      have hcyc := hr.cyclic_eq_zero u (e i) v (e j)
      rw [hr.antisymm_first (e i) v, hr.antisymm_first v u] at hcyc
      have h : r ![u, e i, v, e j] - r ![v, e i, u, e j] = r ![u, v, e i, e j] := by
        linarith only [hcyc]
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
      sum_apply_raisedCurvature_eq_neg_sum_mul r hr e
        (FourTensor.ricciSlice r v w).flip u z
  rw [hcontraction]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hr.swap_first_last (e i) v]
  ring

/-- Applying a linear functional to the vector-valued curvature trace contracts its
coefficients with the Ricci tensor. -/
theorem sum_apply_raisedCurvature_last_two_diag_eq_sum_mul
    (r : FourTensor V) (hr : IsAlgebraicCurvature r) {ι F : Type*} [Fintype ι]
    [FunLike F V ℝ] [LinearMapClass F ℝ V ℝ]
    (e : OrthonormalBasis ι ℝ V) (B : F) (u : V) :
    (∑ i, B (r.raisedCurvature u (e i) (e i))) = ∑ j, ricci r u (e j) * B (e j) := by
  rw [e.sum_apply_eq_sum_mul_sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, ricci_apply_orthonormalBasis e]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← real_inner_comm (e j), inner_raisedCurvature_left, hr.swap_first_last]

private theorem sum_raisedCurvature_first_slot
    (r : FourTensor V) (hr : IsAlgebraicCurvature r) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ V) (u v z w : V) :
    let K := r.raisedCurvature
    (∑ i, r ![K u (e i) (e i), v, z, w]) =
      ∑ j, ricci r u (e j) * r ![e j, v, z, w] := by
  let B := r.toContinuousLinearMap ![u, v, z, w] 0
  simpa only [B, ContinuousMultilinearMap.toContinuousLinearMap_apply,
    Matrix.update_vec4_zero] using
      sum_apply_raisedCurvature_last_two_diag_eq_sum_mul r hr e B u

/-- The antisymmetrized trace of the curvature action on the curvature four-tensor is
the sum of its first two Ricci slot terms minus the quadratic reaction. -/
theorem IsAlgebraicCurvature.sum_endomorphismSlotSum_raisedCurvature_sub
    (r : FourTensor V) (hr : IsAlgebraicCurvature r) {ι : Type*} [Fintype ι]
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
