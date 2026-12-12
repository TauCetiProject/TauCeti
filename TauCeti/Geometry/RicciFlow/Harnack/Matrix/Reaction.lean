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
    simpa only [Finset.sum_mul, mul_assoc] using congrArg
      (fun q : ℝ ↦ q * U a b * W c)
      (two_mul_sum_crossed_mul_eq_sum_mul_of_skew R (fun d e ↦ P d e c)
        hfirst hpair hbianchi (fun d e ↦ hP d e c) a b)
  have hsum := congrArg
    (fun f : I → I → I → ℝ ↦ ∑ a, ∑ b, ∑ c, f a b c)
    (funext fun a ↦ funext fun b ↦ funext (hlocal a b))
  simp only [← Finset.mul_sum] at hsum
  rw [hsum]
  let σ : (I × I × I × I × I) ≃ (I × I × I × I × I) :=
    { toFun := fun (a, b, c, d, e) ↦ (d, e, c, a, b)
      invFun := fun (a, b, c, d, e) ↦ (d, e, c, a, b)
      left_inv := by rintro ⟨a, b, c, d, e⟩; rfl
      right_inv := by rintro ⟨a, b, c, d, e⟩; rfl }
  have he := Fintype.sum_equiv σ
    (fun (a, b, c, d, e) ↦ R a b d e * P d e c * U a b * W c)
    (fun (a, b, c, d, e) ↦ P a b c * W c * (R a b d e * U d e))
    (by rintro ⟨a, b, c, d, e⟩; dsimp [σ]; rw [hpair a b d e]; ring)
  simp only [Fintype.sum_prod_type] at he
  rw [he]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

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
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro e _
    rw [hP b d e, hU b a]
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
  have hr := sum_reactionComponentOfArray_mul_eq_add_sum_sq R U
    hfirst hpair hbianchi hU
  have hPP : (∑ a, ∑ b, ∑ c, ∑ d, P c d a * P c d b * W a * W b) =
      ∑ c, ∑ d, (∑ a, P c d a * W a) ^ 2 := by
    rw [Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro d _
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hsquare :
      (∑ a, ∑ b, ((∑ c, P a b c * W c) + (∑ c, ∑ d, R a b c d * U c d)) ^ 2) =
      (∑ a, ∑ b, (∑ c, P a b c * W c) ^ 2) +
      2 * (∑ a, ∑ b, (∑ c, P a b c * W c) * (∑ c, ∑ d, R a b c d * U c d)) +
      (∑ a, ∑ b, (∑ c, ∑ d, R a b c d * U c d) ^ 2) := by
    simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hamiltonReaction_def, hp, hr, hPP, hamiltonSharpReaction_def, hsquare]
  ring

/-- First Bianchi and skewness of the first curvature pair, mixed block and test array give
a nonnegative reaction for a positive semidefinite Hamilton block. -/
theorem hamiltonReaction_nonneg_of_posSemidef
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hU : ∀ a b, U a b = -U b a)
    (hQ : (hamiltonBlock R P M).PosSemidef) : 0 ≤ hamiltonReaction R P M U W := by
  have hpair := hamiltonBlock_pair_symm_of_posSemidef R P M hQ
  rw [hamiltonReaction_eq_hamiltonSharpReaction_add_sum_sq R P M U W hfirst hpair hbianchi hP hU]
  exact add_nonneg (hamiltonSharpReaction_nonneg R P M U W hP hU hQ)
    (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)

end TauCeti.RicciFlow.Harnack
