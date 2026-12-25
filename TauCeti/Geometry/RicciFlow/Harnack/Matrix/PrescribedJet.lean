/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.NeZero
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Prescribed first jets in Hamilton's Harnack quadratic

For a Ricci coefficient matrix and a test vector, the prescribed first jets of
an antisymmetric two-form are half-wedges with the Ricci rows shifted by a
scalar multiple of the identity. The following identities compute their
curvature contraction and the mixed derivative contraction. The divergence
and curvature symmetries cancel the resulting first-derivative terms of the
quadratic evolution.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.4.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open scoped BigOperators

namespace TauCeti.RicciFlow.Harnack

variable {I K : Type*} [Fintype I]

section Field

variable [Field K] [NeZero (2 : K)]

variable [DecidableEq I]

/-- Hamilton's prescribed first jet of the two-form in coordinates. -/
def prescribedJet (Ric : I → I → K) (W : I → K) (k : K) (e a b : I) : K :=
  ((Ric e a + k * (if e = a then 1 else 0)) * W b -
    W a * (Ric e b + k * (if e = b then 1 else 0))) / 2

omit [Fintype I] [NeZero (2 : K)] in
/-- The prescribed jet is the half-wedge with the shifted Ricci row. -/
lemma prescribedJet_def (Ric : I → I → K) (W : I → K) (k : K) (e a b : I) :
    prescribedJet Ric W k e a b =
      ((Ric e a + k * (if e = a then 1 else 0)) * W b -
        W a * (Ric e b + k * (if e = b then 1 else 0))) / 2 := (rfl)

omit [Fintype I] [NeZero (2 : K)] in
/-- The prescribed first jet is antisymmetric in its two-form indices. -/
lemma prescribedJet_antisymm (Ric : I → I → K) (W : I → K) (k : K) (e a b : I) :
    prescribedJet Ric W k e a b = -prescribedJet Ric W k e b a := by
  simp only [prescribedJet_def]
  ring

omit [Fintype I] [NeZero (2 : K)] in
private lemma antisymmetrize_shiftedRicciRow_apply [Invertible (2 : K)]
    (Ric : I → I → K) (W : I → K) (k : K) (e a b : I) :
    let U : Matrix I I K := Matrix.of fun i j ↦ (Ric e i + k * (if e = i then 1 else 0)) * W j
    (U - U.transpose) a b * ⅟(2 : K) = prescribedJet Ric W k e a b := by
  simp only [prescribedJet_def, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply,
    invOf_eq_inv, div_eq_mul_inv, mul_comm (W a) (Ric e b + k * (if e = b then 1 else 0))]

/-- Contracting a skew derivative array with the prescribed first jet separates the
Ricci term from the reciprocal-time divergence, with an arbitrary finite weight family. -/
lemma sum_mul_prescribedJet_mul_eq {J : Type*} [Fintype J]
    (dP : I → I → I → J → K) (Ric : I → I → K) (B : I → J → K)
    (W : I → K) (T : J → K) (k : K)
    (hskew : ∀ e a b c, dP e a b c = -dP e b a c)
    (hdiv : ∀ b c, (∑ e, dP e e b c) = B b c) :
    (∑ e, ∑ a, ∑ b, ∑ c, dP e a b c *
      prescribedJet Ric W k e a b * T c) =
      (∑ e, ∑ a, ∑ b, ∑ c, dP e a b c * Ric e a * W b * T c) +
        k * (∑ b, ∑ c, B b c * W b * T c) := by
  have hjet (e : I) :
      (∑ a, ∑ b, ∑ c, dP e a b c *
        prescribedJet Ric W k e a b * T c) =
        ∑ a, ∑ b, ∑ c, dP e a b c *
          (Ric e a + k * (if e = a then 1 else 0)) * W b * T c := by
    rw [Finset.sum_comm_cycle]
    conv_rhs => rw [Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro c _
    let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
    have hp := (Matrix.of fun a b ↦ dP e a b c).sum_mul_antisymmetrize_eq_of_skew
      (Matrix.of fun a b ↦ (Ric e a + k * (if e = a then 1 else 0)) * W b)
      (Matrix.ext fun a b ↦ hskew e b a c)
    simp only [antisymmetrize_shiftedRicciRow_apply] at hp
    simpa only [Finset.sum_mul, Matrix.of_apply, mul_assoc] using
      congrArg (fun q : K ↦ q * T c) hp
  simp_rw [hjet]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  have hdelta (e a b : I) (c : J) :
      dP e a b c * (k * (if e = a then 1 else 0)) * W b * T c =
        if a = e then k * (dP e e b c * W b * T c) else 0 := by
    by_cases h : a = e
    · subst a
      simp only [ite_true, mul_one]
      ring
    · simp [h, Ne.symm h]
  simp_rw [hdelta]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_mul, ← Finset.sum_mul, hdiv]

/-- Contracting the curvature derivative with the prescribed first jet leaves
the Ricci-weighted derivative and the contracted Bianchi term. -/
lemma sum_mul_prescribedJet_mul_pairWeight_eq
    (dR : I → I → I → I → I → K) (Ric : I → I → K)
    (P : I → I → I → K) (U : I → I → K) (W : I → K) (k : K)
    (hskew : ∀ e a b c d, dR e a b c d = -dR e b a c d)
    (hdiv : ∀ b c d, (∑ e, dR e e b c d) = P c d b) :
    (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, dR e a b c d *
      prescribedJet Ric W k e a b * U c d) =
      (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, dR e a b c d * Ric e a * W b * U c d) +
        k * (∑ b, ∑ c, ∑ d, P c d b * W b * U c d) := by
  simpa only [Fintype.sum_prod_type] using
    (sum_mul_prescribedJet_mul_eq (J := I × I) (fun e a b cd ↦ dR e a b cd.1 cd.2)
      Ric (fun b cd ↦ P cd.1 cd.2 b) W (fun cd ↦ U cd.1 cd.2) k
      (fun e a b cd ↦ hskew e a b cd.1 cd.2) (fun b cd ↦ hdiv b cd.1 cd.2))

end Field

section Ring

variable [CommRing K]

/-- The Ricci-weighted curvature derivatives in the P evolution and in the
spatial product rule cancel by the curvature pair and skew symmetries. -/
lemma sum_curvature_derivative_mul_ricci_add_eq_zero
    (dR : I → I → I → I → I → K) (Ric U : I → I → K) (W : I → K)
    (hpair : ∀ e a b c d, dR e a b c d = dR e c d a b)
    (hlast : ∀ e a b c d, dR e a b c d = -dR e a b d c) :
    (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, dR e a b c d * Ric e a * W b * U c d) +
      (∑ a, ∑ b, ∑ c, ∑ e, ∑ d, Ric e d * dR e a b c d * U a b * W c) = 0 := by
  let σ : (I × I × I × I × I) ≃ (I × I × I × I × I) :=
    { toFun := fun (e, a, b, c, d) => (c, d, b, e, a)
      invFun := fun (a, b, c, e, d) => (e, d, c, a, b)
      left_inv := by rintro ⟨e, a, b, c, d⟩; rfl
      right_inv := by rintro ⟨a, b, c, e, d⟩; rfl }
  have he := Fintype.sum_equiv σ
    (fun (e, a, b, c, d) => dR e a b c d * Ric e a * W b * U c d)
    (fun (a, b, c, e, d) => -(Ric e d * dR e a b c d * U a b * W c))
    (by
      rintro ⟨e, a, b, c, d⟩
      dsimp [σ]
      rw [hpair e a b c d, hlast e c d a b]
      ring)
  simp only [Fintype.sum_prod_type, Finset.sum_neg_distrib] at he
  rw [he, neg_add_cancel]

end Ring

section Field

variable [Field K] [NeZero (2 : K)] [DecidableEq I]

/-- Evaluate the curvature quadratic of a single prescribed Ricci row. -/
private lemma sum_mul_prescribedJet_mul_prescribedJet_eq
    (R : I → I → I → I → K) (Ric : I → I → K) (W : I → K) (k : K) (e : I)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c) :
    (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * prescribedJet Ric W k e a b *
      prescribedJet Ric W k e c d) =
    ∑ a, ∑ b, ∑ c, ∑ d, R a b c d *
      (Ric e a + k * (if e = a then 1 else 0)) * W b *
      (Ric e c + k * (if e = c then 1 else 0)) * W d := by
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  let U := Matrix.of fun a b ↦ (Ric e a + k * (if e = a then 1 else 0)) * W b
  have h := Matrix.sum_mul_antisymmetrize_mul_antisymmetrize_eq_of_skew R U U hfirst hlast
  simpa only [U, antisymmetrize_shiftedRicciRow_apply, Matrix.of_apply, mul_assoc] using h

/-- The curvature quadratic of the prescribed first jets expands into the
Ricci-square term, the curvature-Ricci term, and the Ricci trace term. -/
lemma sum_mul_prescribedJet_mul_prescribedJet_eq_add
    (R : I → I → I → I → K) (Ric : I → I → K) (W : I → K) (k : K)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hRic : ∀ b d, (∑ e, R e b e d) = Ric b d)
    (hsymm : ∀ a b, Ric a b = Ric b a) :
    (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, R a b c d *
      prescribedJet Ric W k e a b *
      prescribedJet Ric W k e c d) =
      (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, R a b c d * Ric e a * W b * Ric e c * W d) +
      2 * k * (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * Ric a c * W b * W d) +
      k ^ 2 * (∑ b, ∑ d, Ric b d * W b * W d) := by
  simp_rw [sum_mul_prescribedJet_mul_prescribedJet_eq R Ric W k _ hfirst hlast]
  have hterm (e a b c d : I) :
      R a b c d * (Ric e a + k * (if e = a then 1 else 0)) * W b *
        (Ric e c + k * (if e = c then 1 else 0)) * W d =
      R a b c d * Ric e a * W b * Ric e c * W d +
        k * (if c = e then R a b e d * Ric e a * W b * W d else 0) +
        k * (if a = e then R e b c d * Ric e c * W b * W d else 0) +
        k ^ 2 * (if a = e then if c = e then R e b e d * W b * W d else 0 else 0) := by
    by_cases ha : a = e <;> by_cases hc : c = e <;>
      simp only [ha, hc, eq_comm (a := e) (b := a), eq_comm (a := e) (b := c),
        ite_true, ite_false] <;> ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcross : (∑ e, ∑ a, ∑ b, ∑ d, R a b e d * Ric e a * W b * W d) =
      ∑ a, ∑ b, ∑ c, ∑ d, R a b c d * Ric a c * W b * W d := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    simp_rw [hsymm _ a]
  have htrace : (∑ e, ∑ b, ∑ d, R e b e d * W b * W d) =
      ∑ b, ∑ d, Ric b d * W b * W d := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_mul, ← Finset.sum_mul, hRic]
  rw [hcross, htrace]
  ring

/-- The divergence identity cancels the derivative and reciprocal-time terms
in the two-tensor contribution to the Hamilton quadratic evolution. -/
lemma sum_derivative_add_curvature_prescribedJet_eq_zero
    (R : I → I → I → I → K) (dP : I → I → I → I → K)
    (Ric M : I → I → K) (W : I → K) (k : K)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hRic : ∀ b d, (∑ e, R e b e d) = Ric b d)
    (hsymm : ∀ a b, Ric a b = Ric b a)
    (hskew : ∀ e a b c, dP e a b c = -dP e b a c)
    (hdiv : ∀ b d, (∑ e, dP e e b d) =
      M b d - (∑ a, ∑ c, R a b c d * Ric a c) - k * Ric b d) :
    2 * (∑ e, ∑ a, ∑ b, ∑ c, Ric e a * (dP e a b c + dP e a c b) * W b * W c) -
      4 * (∑ e, ∑ a, ∑ b, ∑ c, dP e a b c * prescribedJet Ric W k e a b * W c) +
      4 * k * (∑ b, ∑ d, M b d * W b * W d) -
      2 * k ^ 2 * (∑ b, ∑ d, Ric b d * W b * W d) +
      2 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, R a b c d * Ric e a * W b * Ric e c * W d) -
      2 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
        R a b c d * prescribedJet Ric W k e a b * prescribedJet Ric W k e c d) = 0 := by
  have hd := sum_mul_prescribedJet_mul_eq dP Ric
    (fun b d => M b d - (∑ a, ∑ c, R a b c d * Ric a c) - k * Ric b d)
    W W k hskew hdiv
  have hq := sum_mul_prescribedJet_mul_prescribedJet_eq_add R Ric W k hfirst hlast hRic hsymm
  have hgrad :
      (∑ e, ∑ a, ∑ b, ∑ c, Ric e a * (dP e a b c + dP e a c b) * W b * W c) =
        2 * (∑ e, ∑ a, ∑ b, ∑ c, dP e a b c * Ric e a * W b * W c) := by
    have hswap (e a : I) :
        (∑ b, ∑ c, Ric e a * dP e a c b * W b * W c) =
          ∑ b, ∑ c, Ric e a * dP e a b c * W b * W c := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      ring
    simp only [mul_add, add_mul, Finset.sum_add_distrib, hswap]
    simp only [mul_comm (Ric _ _) (dP _ _ _ _)]
    ring
  have hcurv :
      (∑ b, ∑ d, (∑ a, ∑ c, R a b c d * Ric a c) * W b * W d) =
        ∑ a, ∑ b, ∑ c, ∑ d, R a b c d * Ric a c * W b * W d := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc k, ← Finset.mul_sum] at hd
  rw [hcurv] at hd
  rw [hgrad, hd, hq]
  ring

/-- The curvature derivative in the P evolution cancels with the spatial
product-rule term; contracted Bianchi cancels the reciprocal-time P term. -/
lemma sum_curvature_derivative_prescribedJet_eq_zero
    (dR : I → I → I → I → I → K) (Ric : I → I → K)
    (P : I → I → I → K) (U : I → I → K) (W : I → K) (k : K)
    (hpair : ∀ e a b c d, dR e a b c d = dR e c d a b)
    (hlast : ∀ e a b c d, dR e a b c d = -dR e a b d c)
    (hdiv : ∀ b c d, (∑ e, dR e e b c d) = P c d b) :
    -(4 * (∑ a, ∑ b, ∑ c, ∑ e, ∑ d, Ric e d * dR e a b c d * U a b * W c)) +
      4 * k * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) -
      4 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, dR e a b c d * prescribedJet Ric W k e a b * U c d) = 0 := by
  have hfirst (e a b c d : I) : dR e a b c d = -dR e b a c d := by
    rw [hpair e a b c d, hlast e c d a b, hpair e b a c d]
  rw [sum_mul_prescribedJet_mul_pairWeight_eq dR Ric P U W k hfirst hdiv]
  have hc := sum_curvature_derivative_mul_ricci_add_eq_zero dR Ric U W hpair hlast
  have horder : (∑ b, ∑ c, ∑ d, P c d b * W b * U c d) =
      ∑ a, ∑ b, ∑ c, P a b c * U a b * W c := by
    rw [Finset.sum_comm_cycle, Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [horder]
  linear_combination -4 * hc

end Field

end TauCeti.RicciFlow.Harnack
