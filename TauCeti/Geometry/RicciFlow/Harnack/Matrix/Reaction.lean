/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.Positivity
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Contraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.ArraySymmetry
import TauCeti.LinearAlgebra.Matrix.Gram.Contraction
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul
import TauCeti.Algebra.BigOperators.Finset.SumComm

/-!
# Reaction contractions for Hamilton's quadratic form

First Bianchi, the algebraic curvature symmetries, and skew mixed and test
arrays split the reaction into the sharp term and the completed square.
Positive semidefiniteness of Hamilton's block matrix supplies the curvature
pair symmetry and gives nonnegativity of the contraction.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open scoped BigOperators
open Matrix
open TauCeti.FourTensor

namespace TauCeti.RicciFlow.Harnack

variable {I : Type*} [Fintype I]

/-- The Bianchi contraction produces the cross term of the completed square. -/
private lemma hamiltonP_bianchi_cross_term
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (U : I → I → ℝ) (W : I → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hP : ∀ a b c, P a b c = -P b a c) :
    2 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, R a d b e * P d e c * U a b * W c) =
      ∑ a, ∑ b, (∑ c, P a b c * W c) * (∑ d, ∑ e, R a b d e * U d e) := by
  have hlocal (a b c : I) :
      2 * (∑ d, ∑ e, R a d b e * P d e c * U a b * W c) =
        ∑ d, ∑ e, R a b d e * P d e c * U a b * W c := by
    simpa only [id_eq, Finset.sum_mul, mul_assoc] using congrArg
      (fun q : ℝ ↦ q * U a b * W c)
      (two_mul_sum_crossed_mul_eq_sum_mul_of_skew R id (fun d e ↦ P d e c)
        hfirst hpair hbianchi (fun d e ↦ hP d e c) a b)
  have hsum := congrArg
    (fun f : I → I → I → ℝ ↦ ∑ a, ∑ b, ∑ c, f a b c)
    (funext fun a ↦ funext fun b ↦ funext (hlocal a b))
  simp only [← Finset.mul_sum] at hsum
  rw [hsum]
  calc
    _ = ∑ c, ∑ a, ∑ b, ∑ d, ∑ e, R a b d e * P d e c * U a b * W c := Finset.sum_comm_cycle
    _ = ∑ c, ∑ a, ∑ b, ∑ d, ∑ e, P a b c * W c * (R a b d e * U d e) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm_pairs (f := fun a b d e ↦ R a b d e * P d e c * U a b * W c)]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hpair d e a b]
      ring
    _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, P a b c * W c * (R a b d e * U d e) := Finset.sum_comm_cycle.symm
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- The three curvature-P terms in the P evolution split into the mixed
sharp reaction and the cross term of the completed square. -/
private lemma hamiltonP_reaction_quadratic_contraction
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (U : I → I → ℝ) (W : I → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hU : ∀ a b, U a b = -U b a) :
    4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
      (R a d b e * P d e c + R a d c e * P d b e + R b d c e * P a d e) *
        U a b * W c) =
      8 * (∑ a, ∑ d, ∑ b, ∑ c, ∑ e, R a d c e * P d b e * U a b * W c) +
      2 * (∑ a, ∑ b, (∑ c, P a b c * W c) * (∑ d, ∑ e, R a b d e * U d e)) := by
  have hswap :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, R b d c e * P a d e * U a b * W c) =
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, R a d c e * P d b e * U a b * W c := by
    let K : Matrix I I ℝ := Matrix.of fun a b ↦ ∑ c, ∑ d, ∑ e, R a d c e * P d b e * W c
    have h := (Matrix.of U).sum_mul_transpose_eq_neg_of_skew K (Matrix.ext fun a b ↦ hU b a)
    calc
      _ = -(∑ a, ∑ b, U a b * Kᵀ a b) := by
        simp only [K, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
          Finset.sum_congr rfl fun e _ ↦ ?_
        rw [hP a d e]
        ring
      _ = ∑ a, ∑ b, U a b * K a b := by
        simp only [Matrix.of_apply] at h
        rw [h, neg_neg]
      _ = _ := by
        simp only [K, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
          Finset.sum_congr rfl fun e _ ↦ ?_
        ring
  have hcross := hamiltonP_bianchi_cross_term R P U W hfirst hpair hbianchi hP
  have horder :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, R a d c e * P d b e * U a b * W c) =
        ∑ a, ∑ d, ∑ b, ∑ c, ∑ e, R a d c e * P d b e * U a b * W c := by
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm_cycle
  simp only [add_mul, Finset.sum_add_distrib, hswap]
  rw [← horder]
  linarith only [hcross]

/-- The quadratic reaction of Hamilton's matrix Harnack expression after cancellation
of the test-field derivatives at a first contact. -/
noncomputable def hamiltonReaction (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ) : ℝ :=
  2 * (∑ a, ∑ c, ∑ b, ∑ d, R a c b d * M c d * W a * W b) -
      2 * (∑ a, ∑ c, ∑ d, ∑ b, P a c d * P b d c * W a * W b) +
      (∑ a, ∑ b, ∑ c, ∑ d, P c d a * P c d b * W a * W b) +
      4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        (R a d b e * P d e c + R a d c e * P d b e + R b d c e * P a d e) *
          U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d, reactionComponentOfArray R a b c d * U a b * U c d)

/-- The reaction in terms of the curvature, mixed, and vector contractions. -/
lemma hamiltonReaction_def (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ) :
    hamiltonReaction R P M U W =
      2 * (∑ a, ∑ c, ∑ b, ∑ d, R a c b d * M c d * W a * W b) -
        2 * (∑ a, ∑ c, ∑ d, ∑ b, P a c d * P b d c * W a * W b) +
        (∑ a, ∑ b, ∑ c, ∑ d, P c d a * P c d b * W a * W b) +
        4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          (R a d b e * P d e c + R a d c e * P d b e + R b d c e * P a d e) *
            U a b * W c) +
        (∑ a, ∑ b, ∑ c, ∑ d, reactionComponentOfArray R a b c d * U a b * U c d) := (rfl)

/-- The Hamilton reaction is the sharp reaction plus the squared ordered-pair
block action when the curvature array is algebraic and the mixed and test arrays are skew. -/
theorem hamiltonReaction_eq_hamiltonSharpReaction_add_sum_sq
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hU : ∀ a b, U a b = -U b a) :
    hamiltonReaction R P M U W = hamiltonSharpReaction R P M U W +
      ∑ a, ∑ b, ((∑ c, P a b c * W c) + (∑ c, ∑ d, R a b c d * U c d)) ^ 2 := by
  have hp := hamiltonP_reaction_quadratic_contraction R P U W
    hfirst hpair hbianchi hP hU
  have hr := sum_reactionComponentOfArray_mul_eq_add_sum_sq R U hU
  simp_rw [show ∀ a b c d, R c d a b * U c d = R a b c d * U c d from
    fun a b c d ↦ congrArg (· * U c d) (hpair c d a b)] at hr
  have hPP : (∑ a, ∑ b, ∑ c, ∑ d, P c d a * P c d b * W a * W b) =
      ∑ c, ∑ d, (∑ a, P c d a * W a) ^ 2 := by
    simpa only [Fintype.sum_prod_type, Finset.sum_mul] using
      Matrix.sum_gram_mul_mul_eq_sum_sq (fun (a : I) (cd : I × I) ↦ P cd.1 cd.2 a) W
  have hsquare :
      (∑ a, ∑ b, ((∑ c, P a b c * W c) + (∑ c, ∑ d, R a b c d * U c d)) ^ 2) =
      (∑ a, ∑ b, (∑ c, P a b c * W c) ^ 2) +
      2 * (∑ a, ∑ b, (∑ c, P a b c * W c) * (∑ c, ∑ d, R a b c d * U c d)) +
      (∑ a, ∑ b, (∑ c, ∑ d, R a b c d * U c d) ^ 2) := by
    simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hamiltonReaction_def, hp, hr, hPP, hamiltonSharpReaction_def, hsquare]
  ring

/-- The Hamilton reaction only sees the antisymmetric part of the two-tensor test. -/
theorem hamiltonReaction_antisymmetrize_eq
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M U : I → I → ℝ) (W : I → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b) (hP : ∀ a b c, P a b c = -P b a c) :
    hamiltonReaction R P M (fun a b ↦ (U a b - U b a) / 2) W =
      hamiltonReaction R P M U W := by
  let Q := reactionComponentOfArray R
  have hleft (a b c d : I) : Q a b c d = -Q b a c d := by
    simp only [Q, reactionComponentOfArray_def, hfirst b a, neg_mul, Finset.sum_neg_distrib,
      mul_comm (R b _ _ _) (R a _ _ _)]
    ring
  have hright (a b c d : I) : Q a b c d = -Q a b d c := by
    simp only [Q, reactionComponentOfArray_def, hfirst d c, mul_neg, Finset.sum_neg_distrib]
    ring
  let C (a b c : I) :=
    ∑ d, ∑ e, (R a d b e * P d e c + R a d c e * P d b e + R b d c e * P a d e)
  have hC (a b c : I) : 2 * C a b c = -(2 * C b a c) := by
    have hswap : (∑ d, ∑ e, R a d b e * P d e c) = -(∑ d, ∑ e, R b d a e * P d e c) := by
      let A : Matrix I I ℝ := Matrix.of fun d e ↦ P d e c
      let K : Matrix I I ℝ := Matrix.of fun d e ↦ R b d a e
      calc
        _ = ∑ d, ∑ e, A d e * Kᵀ d e := by
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
          simp only [A, K, Matrix.transpose_apply, Matrix.of_apply, hpair b e a d]
          exact mul_comm _ _
        _ = -(∑ d, ∑ e, A d e * K d e) :=
          A.sum_mul_transpose_eq_neg_of_skew K (Matrix.ext fun d e ↦ hP e d c)
        _ = _ := by simp only [A, K, Matrix.of_apply, mul_comm (P _ _ c)]
    simp only [C, Finset.sum_add_distrib, hP a, hP b, mul_neg, Finset.sum_neg_distrib]
    linarith only [hswap]
  have hmix (V : I → I → ℝ) :
      2 * (∑ a, ∑ b, ∑ c, (2 * C a b c) * V a b * W c) =
        4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          (R a d b e * P d e c + R a d c e * P d b e + R b d c e * P a d e) * V a b * W c) := by
    have hinner (a b c : I) : (2 * C a b c) * V a b * W c =
        2 * (∑ d, ∑ e,
          (R a d b e * P d e c + R a d c e * P d b e + R b d c e * P a d e) * V a b * W c) := by
      simp only [C, Finset.sum_mul, mul_assoc]
    simp only [hinner, ← Finset.mul_sum]
    ring
  have h := hamiltonBlock_quadratic_antisymmetrize_eq Q (fun a b c ↦ 2 * C a b c)
    (fun _ _ ↦ 0) U W hleft hright hC
  simp only [hamiltonBlockQuadratic_def, zero_mul, Finset.sum_const_zero, zero_add, hmix, Q] at h
  simp only [hamiltonReaction_def]
  linarith only [h]

/-- First Bianchi gives a nonnegative reaction on every test for a positive semidefinite
Hamilton block. -/
theorem hamiltonReaction_nonneg_of_posSemidef
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hQ : (hamiltonBlock R P M).PosSemidef) : 0 ≤ hamiltonReaction R P M U W := by
  have hfirst := hamiltonBlock_antisymm_first_of_posSemidef R P M hQ hbianchi
  have hpair := hamiltonBlock_swap_pairs_of_isHermitian R P M hQ.isHermitian
  have hP := hamiltonBlock_mixed_antisymm_of_posSemidef R P M hfirst hQ
  let S (a b : I) := (U a b - U b a) / 2
  have hS (a b : I) : S a b = -S b a := by dsimp [S]; ring
  have h : hamiltonReaction R P M S W = hamiltonReaction R P M U W :=
    hamiltonReaction_antisymmetrize_eq R P M U W hfirst hpair hP
  rw [← h,
    hamiltonReaction_eq_hamiltonSharpReaction_add_sum_sq R P M S W hfirst hpair hbianchi hP hS]
  exact add_nonneg (hamiltonSharpReaction_nonneg R P M S W hP hS hQ)
    (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)

end TauCeti.RicciFlow.Harnack
