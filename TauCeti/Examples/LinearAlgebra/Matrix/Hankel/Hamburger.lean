/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.OrthogonalPolynomials.Gaussian
import TauCeti.Analysis.OrthogonalPolynomials.Hankel
import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.LogNormal.MomentIndeterminacy

/-!
# Examples for the Hamburger moment problem

The moments of two distinct atoms determine the measure uniquely, and the atoms and their weights
can be read off the kernel of a singular Hankel section: for `2 δ₋₁ + 3 δ₂` that kernel is spanned
by the coefficients of `(X + 1) (X - 2)`. Gaussian and log-normal moments both have positive
definite Hankel sections, yet the log-normal family gives infinitely many solutions of one moment
problem.
-/

open MeasureTheory ProbabilityTheory

namespace TauCeti

/-- The moments of `δ₀ + δ₁` have a singular section of size three and a unique solution. -/
example :
    let m := (fun k : ℕ => (0 : ℝ) ^ k) + fun k => (1 : ℝ) ^ k
    (hankelMatrix m 3).det = 0 ∧ ∃! μ : Measure ℝ, Represents μ m := by
  intro m
  have hd : (hankelMatrix m 3).det = 0 := by
    apply Matrix.det_zero_of_row_eq (by decide : (1 : Fin 3) ≠ 2)
    ext j
    simp [m, hankelMatrix_apply, pow_add]
  have h := (represents_dirac 0).add (represents_dirac 1)
  refine ⟨hd, _, h, fun ν hν => ?_⟩
  exact eq_of_representsUpTo_of_not_posDef (k := 2) (fun hp => hp.det_pos.ne' hd)
    (hν.representsUpTo _) (h.representsUpTo _)

open OrthogonalPolynomials in
/-- Every Hankel section of the standard Gaussian moments is positive definite. -/
example (n : ℕ) : (hankelMatrix (moment id · (gaussianReal 0 1)) n).PosDef := by
  exact posDef_hankelMatrix_iff_forall_hankelDet_pos.mpr fun k _ =>
    hankelDet_pos (isOrthogonalityMeasure_gaussianReal 0 one_ne_zero) k

open Probability in
/-- The log-normal moments have positive definite sections of every size and infinitely
many representing measures. -/
example :
    let m := fun k : ℕ => Real.exp ((k : ℝ) ^ 2 / 2)
    (∀ n, (hankelMatrix m n).PosDef) ∧ {μ : Measure ℝ | Represents μ m}.Infinite := by
  intro m
  have hinf : {μ : Measure ℝ | Represents μ m}.Infinite := by
    refine Set.infinite_of_injOn_mapsTo injOn_logNormalMomentPerturbation ?_
      (Set.Icc_infinite (by norm_num))
    intro ε hε
    exact represents_iff.mpr fun k =>
      ⟨integrable_pow_logNormalMomentPerturbation (abs_le.mpr hε) k,
        integral_pow_logNormalMomentPerturbation (abs_le.mpr hε) k⟩
  refine ⟨fun n => ?_, hinf⟩
  obtain ⟨μ, hμ, ν, hν, hne⟩ := hinf.nontrivial
  cases n with
  | zero => simp [posDef_hankelMatrix_iff_forall_hankelDet_pos]
  | succ k =>
    by_contra h
    exact hne (eq_of_representsUpTo_of_not_posDef h
      (Represents.representsUpTo hμ _) (Represents.representsUpTo hν _))

/-- The moments `m k = 2 (-1) ^ k + 3 * 2 ^ k` of `2 δ₋₁ + 3 δ₂`: the Hankel sections of sizes
`0, 1, 2` have determinants `1, 5, 54`, every larger section is singular, and `2 δ₋₁ + 3 δ₂` is the
only measure with these moments. -/
example :
    let m := fun k : ℕ => 2 * (-1 : ℝ) ^ k + 3 * 2 ^ k
    hankelDet m 0 = 1 ∧ hankelDet m 1 = 5 ∧ hankelDet m 2 = 54 ∧
      (∀ n, 3 ≤ n → hankelDet m n = 0) ∧
      ∀ μ : Measure ℝ, Represents μ m ↔
        μ = (2 : ENNReal) • Measure.dirac (-1) + (3 : ENNReal) • Measure.dirac 2 := by
  intro m
  set μ₀ : Measure ℝ := (2 : ENNReal) • Measure.dirac (-1) + (3 : ENNReal) • Measure.dirac 2
  have h : Represents μ₀ m := by
    convert ((represents_dirac (-1)).smul (c := 2) (by simp)).add
      ((represents_dirac 2).smul (c := 3) (by simp)) using 1
    ext k
    simp [m]
  have hsupp : μ₀.support = {-1, 2} := by
    simp only [μ₀, Measure.support_add, Measure.support_smul_measure _ _ two_ne_zero,
      Measure.support_smul_measure _ _ three_ne_zero, Measure.support_dirac, closure_singleton,
      Set.singleton_union]
  -- every section of size `n + 1 ≥ 3` has rank `2`, so it is singular
  have hdet (n : ℕ) (hn : 3 ≤ n) : hankelDet m n = 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have hr := (h.representsUpTo (2 * n)).rank_hankelMatrix_eq_min
    rw [hsupp, Set.encard_pair (by norm_num)] at hr
    rw [← det_hankelMatrix]
    by_contra hd
    rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at hr
    have : ((n + 1 : ℕ) : ℕ∞) ≤ 2 := hr.symm ▸ min_le_right _ _
    norm_cast at this
    omega
  refine ⟨hankelDet_zero m, by norm_num [m, hankelDet_one], by norm_num [m, hankelDet_two],
    hdet, fun μ => ⟨fun hμ => ?_, fun hμ => hμ ▸ h⟩⟩
  have hd : ¬ (hankelMatrix m (2 + 1)).PosDef := fun hp =>
    hp.det_pos.ne' ((det_hankelMatrix m 3).trans (hdet 3 le_rfl))
  exact eq_of_representsUpTo_of_not_posDef hd (hμ.representsUpTo _) (h.representsUpTo _)

open Matrix in
/-- `2 δ₋₁ + 3 δ₂` recovered from the kernel of a Hankel section. The kernel of the section of size
`3` of `m k = 2 (-1) ^ k + 3 * 2 ^ k` is spanned by `(-2, -1, 1)`, the coefficients of
`X ^ 2 - X - 2 = (X + 1) (X - 2)`. So every representation of `m` by positive weights on a finite
set, such as the one `TauCeti.exists_atomic_of_not_posDef` provides, has the roots `-1` and `2` as
its atoms, with weights `2` and `3`. -/
example :
    let m := fun k : ℕ => 2 * (-1 : ℝ) ^ k + 3 * 2 ^ k
    (∀ ξ : Fin 3 → ℝ, hankelMatrix m 3 *ᵥ ξ = 0 ↔ ∃ c : ℝ, ξ = c • ![-2, -1, 1]) ∧
      ∀ (s : Finset ℝ) (w : ℝ → ℝ), (∀ x ∈ s, 0 < w x) → (∀ k, m k = ∑ x ∈ s, w x * x ^ k) →
        s = {-1, 2} ∧ w (-1) = 2 ∧ w 2 = 3 := by
  intro m
  have hker (ξ : Fin 3 → ℝ) : hankelMatrix m 3 *ᵥ ξ = 0 ↔ ∃ c : ℝ, ξ = c • ![-2, -1, 1] := by
    simp only [funext_iff, Fin.forall_fin_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      hankelMatrix_apply, m]
    norm_num
    constructor
    · rintro ⟨h₀, h₁, -⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₀, h₁⟩
      exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨hker, fun s w hw hmk => ?_⟩
  have hm : m = fun k => ∑ x ∈ s, w x * x ^ k := funext hmk
  -- the atoms are roots of `X ^ 2 - X - 2`, whose coefficients span the kernel
  have hρ := (represents_sum_smul_dirac s fun x hx => (hw x hx).le).representsUpTo (2 * 2)
  rw [← hm] at hρ
  have hroots := (hρ.hankelMatrix_mulVec_eq_zero_iff (ξ := ![-2, -1, 1])).mp
    ((hker _).mpr ⟨1, (one_smul ℝ _).symm⟩)
  rw [Measure.support_finset_sum_smul_dirac s fun x hx => (ENNReal.ofReal_pos.mpr (hw x hx)).ne']
    at hroots
  have hsub : s ⊆ {-1, 2} := fun x hx => by
    have h := hroots x hx
    norm_num [Fin.sum_univ_succ] at h
    have : (x + 1) * (x - 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · simp [show x = -1 by linarith]
    · simp [show x = 2 by linarith]
  -- the section of size `2` has determinant `54`, so rank `2`, hence `s` has two points
  have hrank := rank_hankelMatrix_sum_mul_pow hw 2
  rw [← hm, Matrix.rank_of_det_ne_zero (by norm_num [det_hankelMatrix, hankelDet_two, m]),
    Fintype.card_fin] at hrank
  have hs : s = {-1, 2} := Finset.eq_of_subset_of_card_le hsub
    ((Finset.card_le_two).trans (by omega))
  subst hs
  have h₀ := hmk 0
  have h₁ := hmk 1
  rw [Finset.sum_pair (by norm_num)] at h₀ h₁
  norm_num [m] at h₀ h₁
  exact ⟨rfl, by linarith, by linarith⟩

end TauCeti
