/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Basic
import Mathlib.Tactic.Ring
import TauCeti.Algebra.ArraySymmetry
import TauCeti.LinearAlgebra.Matrix.Gram.Contraction
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# Curvature reaction contractions

First Bianchi identifies the quadratic curvature reaction with its formula in
terms of crossed curvature contractions. The ordered-pair action on a skew array `U` has
entries `∑ a, ∑ b, R e f a b * U a b`. It counts both orientations of every pair, so for a
curvature tensor it is twice `FourTensor.curvatureAction` on the corresponding two-form.
Contracting the reaction separates the crossed term and the squared transpose action. Pair
symmetry identifies the transpose action with the ordered-pair action for curvature tensors.

## References

* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, Section 2.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open scoped BigOperators

namespace TauCeti.FourTensor

variable {I K : Type*} [Fintype I] [CommRing K]

/-- A crossed quadratic contraction of the curvature array. -/
def curvatureB (R : I → I → I → I → K) (a b c d : I) : K :=
  ∑ p, ∑ q, R a p b q * R c p d q

/-- The crossed curvature contraction is a sum over two frame indices. -/
theorem curvatureB_def (R : I → I → I → I → K) (a b c d : I) :
    curvatureB R a b c d = ∑ p, ∑ q, R a p b q * R c p d q :=
  (rfl)

/-- First Bianchi identifies the four crossed contractions with the curvature reaction. -/
theorem two_mul_curvatureB_sub_sub_add_eq_reactionComponentOfArray
    (R : I → I → I → I → K)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (a b c d : I) :
    2 * (curvatureB R a b c d - curvatureB R a b d c -
      curvatureB R a d b c + curvatureB R a c b d) = reactionComponentOfArray R a b c d := by
  have hlast := antisymm_last_of_antisymm_first_of_swap_pairs R hfirst hpair
  have hpoint := eq_sub_of_swap_pairs_of_cyclic_eq_zero R hfirst hpair hbianchi
  have hcross : (∑ p, ∑ q, R a p b q * R c d p q) =
      curvatureB R a b c d - curvatureB R a b d c := by
    simp only [curvatureB_def, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hpoint c d p q, hpair c q d p]
  have hprod : (∑ p, ∑ q, R a b p q * R c d p q) =
      2 * (curvatureB R a b c d - curvatureB R a b d c) := by
    rw [← hcross]
    exact (two_mul_sum_crossed_mul_eq_sum_mul_of_skew R id (R c d) hfirst hpair hbianchi
      (hlast c d) a b).symm
  rw [reactionComponentOfArray_def, hprod]
  simp only [curvatureB_def]
  ring

/-- The B contraction on two copies of a two-form is one quarter of the
squared ordered-pair action. -/
theorem four_mul_sum_curvatureB_mul_mul_eq_sum_sq
    (R : I → I → I → I → K) (U : I → I → K)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hU : ∀ a b, U a b = -U b a) :
    4 * (∑ a, ∑ b, ∑ c, ∑ d, curvatureB R a b c d * U a b * U c d) =
        ∑ e, ∑ f, (∑ a, ∑ b, R e f a b * U a b) ^ 2 := by
  classical
  have hlast := antisymm_last_of_antisymm_first_of_swap_pairs R hfirst hpair
  have hflip (a e b f : I) : R a e b f = R e a f b := by
    rw [hfirst a e b f, hlast e a b f, neg_neg]
  have hlocal (e f : I) :
      2 * (∑ a, ∑ b, R a e b f * U a b) = ∑ a, ∑ b, R e f a b * U a b := by
    simpa only [id_eq, hflip] using
      two_mul_sum_crossed_mul_eq_sum_mul_of_skew R id U hfirst hpair hbianchi hU e f
  have horder :
      (∑ a, ∑ b, ∑ c, ∑ d, curvatureB R a b c d * U a b * U c d) =
        ∑ e, ∑ f, (∑ a, ∑ b, R a e b f * U a b) ^ 2 := by
    simpa only [Fintype.sum_prod_type, curvatureB_def] using
      Matrix.sum_gram_mul_mul_eq_sum_sq (fun (ab ef : I × I) ↦ R ab.1 ef.1 ab.2 ef.2)
        (fun ab ↦ U ab.1 ab.2)
  rw [horder, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [← hlocal]
  ring

/-- Reindex the crossed term for the sharp contraction. -/
private lemma sum_curvatureB_cross_mul_mul_eq (R : I → I → I → I → K) (U : I → I → K) :
    (∑ a, ∑ b, ∑ c, ∑ d, curvatureB R a c b d * U a b * U c d) =
      ∑ a, ∑ e, ∑ b, ∑ c, ∑ f, ∑ d, R a e c f * R b e d f * U a b * U c d := by
  simp only [curvatureB_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_lhs =>
    enter [2, b, 2, c]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

/-- The curvature reaction on a skew test array is the crossed contraction plus the
square of the transpose of the ordered-pair action. -/
theorem sum_reactionComponentOfArray_mul_eq_add_sum_sq
    (R : I → I → I → I → K) (U : I → I → K)
    (hU : ∀ a b, U a b = -U b a) :
    (∑ a, ∑ b, ∑ c, ∑ d, reactionComponentOfArray R a b c d * U a b * U c d) =
      4 * (∑ a, ∑ e, ∑ b, ∑ c, ∑ f, ∑ d, R a e c f * R b e d f * U a b * U c d) +
      ∑ a, ∑ b, (∑ c, ∑ d, R c d a b * U c d) ^ 2 := by
  have hswap : (∑ a, ∑ b, ∑ c, ∑ d, curvatureB R a d b c * U a b * U c d) =
      -(∑ a, ∑ b, ∑ c, ∑ d, curvatureB R a c b d * U a b * U c d) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simpa only [Matrix.of_apply, Matrix.transpose_apply, mul_comm] using
      (Matrix.of U).sum_mul_transpose_eq_neg_of_skew
        (Matrix.of fun c d ↦ curvatureB R a c b d * U a b) (Matrix.ext fun c d ↦ hU d c)
  have hsplit (a b c d : I) : reactionComponentOfArray R a b c d * U a b * U c d =
      (∑ e, ∑ f, R a b e f * R c d e f) * U a b * U c d +
        2 * (curvatureB R a c b d * U a b * U c d) -
        2 * (curvatureB R a d b c * U a b * U c d) := by
    rw [reactionComponentOfArray_def, curvatureB_def, curvatureB_def]
    ring
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hgram :
      (∑ a, ∑ b, ∑ c, ∑ d, (∑ e, ∑ f, R a b e f * R c d e f) * U a b * U c d) =
        ∑ a, ∑ b, (∑ c, ∑ d, R c d a b * U c d) ^ 2 := by
    simpa only [Fintype.sum_prod_type] using
      Matrix.sum_gram_mul_mul_eq_sum_sq (fun (ab cd : I × I) ↦ R ab.1 ab.2 cd.1 cd.2)
        (fun ab ↦ U ab.1 ab.2)
  rw [hswap, sum_curvatureB_cross_mul_mul_eq, hgram]
  ring

end TauCeti.FourTensor
