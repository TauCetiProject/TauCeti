/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# Curvature reaction contractions

First Bianchi identifies the quadratic curvature reaction with its formula in
terms of crossed curvature contractions. Contracting against a skew array
separates the crossed term and the squared curvature action.

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open scoped BigOperators

namespace TauCeti.FourTensor

variable {I : Type*}

/-- Pair symmetry transfers skewness of the first pair to the last pair. -/
theorem antisymm_last_of_antisymm_first_of_pair_symm
    (R : I → I → I → I → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b) (a b c d : I) :
    R a b c d = -R a b d c := by
  rw [hpair a b c d, hfirst c d a b, hpair d c a b]

private theorem curvature_bianchi_component
    (R : I → I → I → I → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (a b p q : I) : R a b p q = R a p b q - R a q b p := by
  have hlast := antisymm_last_of_antisymm_first_of_pair_symm R hfirst hpair
  have h := hbianchi a p b q
  rw [hpair p b a q, hlast a q p b, hfirst b a p q] at h
  linarith only [h]

variable [Fintype I]

/-- A crossed quadratic contraction of the curvature array. -/
noncomputable def curvatureB (R : I → I → I → I → ℝ) (a b c d : I) : ℝ :=
  ∑ p, ∑ q, R a p b q * R c p d q

/-- The crossed curvature contraction is a sum over two frame indices. -/
theorem curvatureB_def (R : I → I → I → I → ℝ) (a b c d : I) :
    curvatureB R a b c d = ∑ p, ∑ q, R a p b q * R c p d q :=
  (rfl)

/-- First Bianchi identifies the four crossed contractions with the curvature reaction. -/
theorem two_mul_curvatureB_sub_sub_add_eq_reactionComponentOfArray
    (R : I → I → I → I → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (a b c d : I) :
    2 * (curvatureB R a b c d - curvatureB R a b d c -
      curvatureB R a d b c + curvatureB R a c b d) = reactionComponentOfArray R a b c d := by
  have hlast := antisymm_last_of_antisymm_first_of_pair_symm R hfirst hpair
  have hpoint := curvature_bianchi_component R hfirst hpair hbianchi
  have hswap : (∑ p, ∑ q, R a q b p * R c d p q) =
      -(∑ p, ∑ q, R a p b q * R c d p q) := by
    simpa only [mul_comm] using
      Matrix.sum_mul_transpose_eq_neg_of_skew (R c d) (fun p q ↦ R a p b q) (hlast c d)
  have hcross : (∑ p, ∑ q, R a p b q * R c d p q) =
      curvatureB R a b c d - curvatureB R a b d c := by
    simp only [curvatureB_def, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hpoint c d p q, hpair c q d p]
  have hprod : (∑ p, ∑ q, R a b p q * R c d p q) =
      2 * (curvatureB R a b c d - curvatureB R a b d c) := by
    calc
      _ = ∑ p, ∑ q, (R a p b q - R a q b p) * R c d p q :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
          congrArg (· * R c d p q) (hpoint a b p q)
      _ = _ := by
        simp only [sub_mul, Finset.sum_sub_distrib, hswap, hcross]
        ring
  rw [reactionComponentOfArray_def, hprod]
  simp only [curvatureB_def]
  ring

/-- First Bianchi contracts the crossed curvature indices against a skew array to
half of the ordinary curvature action. -/
theorem two_mul_sum_crossed_mul_eq_sum_mul_of_skew
    (R : I → I → I → I → ℝ) (P : I → I → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hP : ∀ a b, P a b = -P b a) (a b : I) :
    2 * (∑ d, ∑ e, R a d b e * P d e) =
      ∑ d, ∑ e, R a b d e * P d e := by
  have hpoint := curvature_bianchi_component R hfirst hpair hbianchi a b
  have hswap : (∑ d, ∑ e, R a e b d * P d e) =
      -(∑ d, ∑ e, R a d b e * P d e) := by
    simpa only [mul_comm] using
      Matrix.sum_mul_transpose_eq_neg_of_skew P (fun d e ↦ R a d b e) hP
  simp only [hpoint, sub_mul, Finset.sum_sub_distrib, hswap]
  ring

/-- The B contraction on two copies of a two-form is one quarter of the
squared curvature action. -/
theorem four_mul_sum_curvatureB_mul_mul_eq_sum_sq
    (R : I → I → I → I → ℝ) (U : I → I → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hU : ∀ a b, U a b = -U b a) :
    4 * (∑ a, ∑ b, ∑ c, ∑ d, curvatureB R a b c d * U a b * U c d) =
        ∑ e, ∑ f, (∑ a, ∑ b, R e f a b * U a b) ^ 2 := by
  classical
  have hlast := antisymm_last_of_antisymm_first_of_pair_symm R hfirst hpair
  have hflip (a e b f : I) : R a e b f = R e a f b := by
    rw [hfirst a e b f, hlast e a b f, neg_neg]
  have hlocal (e f : I) :
      2 * (∑ a, ∑ b, R a e b f * U a b) = ∑ a, ∑ b, R e f a b * U a b := by
    simpa only [hflip] using
      two_mul_sum_crossed_mul_eq_sum_mul_of_skew R U hfirst hpair hbianchi hU e f
  have horder :
      (∑ a, ∑ b, ∑ c, ∑ d, curvatureB R a b c d * U a b * U c d) =
        ∑ e, ∑ f, (∑ a, ∑ b, R a e b f * U a b) ^ 2 := by
    let σ : (I × I × I × I × I × I) ≃ (I × I × I × I × I × I) :=
      { toFun := fun (a, b, c, d, e, f) ↦ (e, f, a, b, c, d)
        invFun := fun (e, f, a, b, c, d) ↦ (a, b, c, d, e, f)
        left_inv := by rintro ⟨a, b, c, d, e, f⟩; rfl
        right_inv := by rintro ⟨e, f, a, b, c, d⟩; rfl }
    have he := Fintype.sum_equiv σ
      (fun (a, b, c, d, e, f) ↦ (R a e b f * R c e d f) * U a b * U c d)
      (fun (e, f, a, b, c, d) ↦ (R a e b f * U a b) * (R c e d f * U c d))
      (by rintro ⟨a, b, c, d, e, f⟩; dsimp [σ]; ring)
    simp only [Fintype.sum_prod_type] at he
    simp only [curvatureB_def, Finset.sum_mul]
    rw [he]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  rw [horder, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [← hlocal]
  ring

/-- Contracting the curvature evolution reaction against a two-form gives
the curvature sharp term plus the squared curvature action. -/
private lemma curvatureB_reaction_quadratic_contraction
    (R : I → I → I → I → ℝ) (U : I → I → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hU : ∀ a b, U a b = -U b a) :
    2 * (∑ a, ∑ b, ∑ c, ∑ d,
      (curvatureB R a b c d - curvatureB R a b d c - curvatureB R a d b c +
        curvatureB R a c b d) * U a b * U c d) =
      4 * (∑ a, ∑ e, ∑ b, ∑ c, ∑ f, ∑ d, R a e c f * R b e d f * U a b * U c d) +
      ∑ a, ∑ b, (∑ c, ∑ d, R a b c d * U c d) ^ 2 := by
  have hswap (A : I → I → I → I → ℝ) :
      (∑ a, ∑ b, ∑ c, ∑ d, A a b d c * U a b * U c d) =
        -(∑ a, ∑ b, ∑ c, ∑ d, A a b c d * U a b * U c d) := by
    calc
      _ = ∑ a, ∑ b, -(∑ c, ∑ d, A a b c d * U a b * U c d) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          simpa only [mul_comm] using
            Matrix.sum_mul_transpose_eq_neg_of_skew U (fun c d ↦ A a b c d * U a b) hU
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hs₁ := hswap (curvatureB R)
  have hs₂ := hswap (fun a b c d ↦ curvatureB R a c b d)
  have hsquare := four_mul_sum_curvatureB_mul_mul_eq_sum_sq R U hfirst hpair hbianchi hU
  have horder : (∑ a, ∑ b, ∑ c, ∑ d, curvatureB R a c b d * U a b * U c d) =
      ∑ a, ∑ e, ∑ b, ∑ c, ∑ f, ∑ d, R a e c f * R b e d f * U a b * U c d := by
    classical
    let σ : (I × I × I × I × I × I) ≃ (I × I × I × I × I × I) :=
      { toFun := fun (a, b, c, d, e, f) ↦ (a, e, b, c, f, d)
        invFun := fun (a, e, b, c, f, d) ↦ (a, b, c, d, e, f)
        left_inv := by rintro ⟨a, b, c, d, e, f⟩; rfl
        right_inv := by rintro ⟨a, e, b, c, f, d⟩; rfl }
    have he := Fintype.sum_equiv σ
      (fun (a, b, c, d, e, f) ↦ (R a e c f * R b e d f) * U a b * U c d)
      (fun (a, e, b, c, f, d) ↦ R a e c f * R b e d f * U a b * U c d)
      (by rintro ⟨a, b, c, d, e, f⟩; rfl)
    simpa only [curvatureB_def, Finset.sum_mul, Fintype.sum_prod_type] using he
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hs₁, hs₂, horder]
  linarith only [hsquare]

/-- The curvature reaction on a skew test array is the crossed contraction plus the
square of the curvature action. -/
theorem sum_reactionComponentOfArray_mul_eq_add_sum_sq
    (R : I → I → I → I → ℝ) (U : I → I → ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hU : ∀ a b, U a b = -U b a) :
    (∑ a, ∑ b, ∑ c, ∑ d, reactionComponentOfArray R a b c d * U a b * U c d) =
      4 * (∑ a, ∑ e, ∑ b, ∑ c, ∑ f, ∑ d, R a e c f * R b e d f * U a b * U c d) +
      ∑ a, ∑ b, (∑ c, ∑ d, R a b c d * U c d) ^ 2 := by
  have h := curvatureB_reaction_quadratic_contraction R U hfirst hpair hbianchi hU
  simpa only [Finset.mul_sum, ← mul_assoc,
    two_mul_curvatureB_sub_sub_add_eq_reactionComponentOfArray R hfirst hpair hbianchi] using h

end TauCeti.FourTensor
