/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.AllOrderFrobenius.Convergence
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.ODE.Complex.System

import TauCeti.Analysis.Complex.SlitPlane
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Full local bases for all-order Frobenius equations

For a complete pairwise nonintegral indicial root family, this file propagates the nonzero
Frobenius jet determinant from the cusp across an open
preconnected slit domain using uniqueness for the native first-order companion system.  It then
identifies the Frobenius family with the full analytic local solution space without assuming a
determinant hypothesis at the chosen ordinary point.
-/

public noncomputable section

open Complex Filter Finset FormalMultilinearSeries Topology
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-- The Euler-jet matrix of the slit-plane coefficient-series expressions. -/
def frobeniusEulerJetMatrix (s : ℕ) (u : Fin s → ℕ → ℂ)
    (a : Fin s → ℂ) (q : ℂ) : Matrix (Fin s) (Fin s) ℂ :=
  fun i ↦ eulerJet s (frobeniusSlitSolution s u (a i)) q

@[simp]
theorem frobeniusEulerJetMatrix_apply (s : ℕ) (u : Fin s → ℕ → ℂ)
    (a : Fin s → ℂ) (q : ℂ) (i d : Fin s) :
    frobeniusEulerJetMatrix s u a q i d =
      (TauCeti.eulerDeriv^[d.val]) (frobeniusSlitSolution s u (a i)) q := by
  simp only [frobeniusEulerJetMatrix, eulerJet_apply]

@[simp]
theorem frobeniusEulerJetMatrix_row (s : ℕ) (u : Fin s → ℕ → ℂ)
    (a : Fin s → ℂ) (q : ℂ) (i : Fin s) :
    (frobeniusEulerJetMatrix s u a q).row i =
      eulerJet s (frobeniusSlitSolution s u (a i)) q := by
  ext d
  simp

/-- On the slit disc, the coefficient-series Euler-jet matrix is obtained from its normalized
holomorphic
counterpart by multiplying row `i` by `q^(a i)`. -/
theorem frobeniusEulerJetMatrix_eq_diagonal_mul {s : ℕ}
    {u : Fin s → ℕ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hu : ∀ j, r ≤ (ofScalars ℂ (u j)).radius)
    {q : ℂ} (hqS : q ∈ slitPlane) (hqr : ‖q‖ₑ < r) :
    frobeniusEulerJetMatrix s u a q =
      Matrix.diagonal (fun i ↦ q ^ (a i)) * normalizedEulerJetMatrix s u a q := by
  ext i d
  have hf := hasFPowerSeriesOnBall_frobeniusHolomorphicFactor (lt_of_le_of_lt bot_le hqr)
    hu (a i)
  rw [frobeniusEulerJetMatrix_apply]
  rw [funext fun z ↦ frobeniusSlitSolution_apply s u (a i) z]
  rw [hf.eulerDeriv_iterate_cpow_mul_eq_cpow_mul_shifted (a := a i) hqS hqr]
  simp only [Matrix.diagonal_mul, normalizedEulerJetMatrix_apply]

/-- Wherever the normalized determinant is nonzero on the slit disc, the coefficient-series jet
determinant is nonzero as well. -/
theorem det_frobeniusEulerJetMatrix_ne_zero {s : ℕ}
    {u : Fin s → ℕ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hu : ∀ j, r ≤ (ofScalars ℂ (u j)).radius)
    {q : ℂ} (hqS : q ∈ slitPlane) (hqr : ‖q‖ₑ < r)
    (hdet : (normalizedEulerJetMatrix s u a q).det ≠ 0) :
    (frobeniusEulerJetMatrix s u a q).det ≠ 0 := by
  rw [frobeniusEulerJetMatrix_eq_diagonal_mul hu hqS hqr,
    Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hqS))) hdet

/-- For injectively indexed exponents, the coefficient-series jet determinant is nonzero near
the cusp, independently of whether the expressions solve an equation. -/
theorem exists_norm_lt_det_frobeniusEulerJetMatrix_ne_zero {s : ℕ}
    {u : Fin s → ℕ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (ha : Function.Injective a)
    (hr : 0 < r) (hu : ∀ j, r ≤ (ofScalars ℂ (u j)).radius) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < ε → ‖q‖ₑ < r →
      (frobeniusEulerJetMatrix s u a q).det ≠ 0 := by
  obtain ⟨ε, hε, hdet⟩ := exists_norm_lt_det_normalizedEulerJetMatrix_ne_zero ha hr hu
  exact ⟨ε, hε, fun q hqS hqε hqr ↦
    det_frobeniusEulerJetMatrix_ne_zero hu hqS hqr (hdet q hqε)⟩

/-- The Frobenius coefficient-series Euler jets form a basis of all order-`s` initial Euler data
at every
point where their determinant is nonzero. -/
noncomputable def frobeniusEulerJetBasis {s : ℕ} {u : Fin s → ℕ → ℂ}
    {a : Fin s → ℂ} {q : ℂ} (hdet : (frobeniusEulerJetMatrix s u a q).det ≠ 0) :
    Module.Basis (Fin s) ℂ (Fin s → ℂ) := by
  classical
  exact basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_of_det_ne_zero hdet)

/-- Applying the Frobenius Euler-jet basis returns the corresponding coefficient-series row. -/
@[simp] theorem frobeniusEulerJetBasis_apply {s : ℕ} {u : Fin s → ℕ → ℂ}
    {a : Fin s → ℂ} {q : ℂ} (hdet : (frobeniusEulerJetMatrix s u a q).det ≠ 0)
    (i : Fin s) :
    frobeniusEulerJetBasis hdet i = eulerJet s (frobeniusSlitSolution s u (a i)) q := by
  simp only [frobeniusEulerJetBasis, coe_basisOfPiSpaceOfLinearIndependent]
  exact frobeniusEulerJetMatrix_row s u a q i

/-- Restrict one branch of a complete pairwise nonintegral root family to the native solution
space of its companion system on an ordinary slit domain. -/
private def frobeniusEulerJetSolution {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩS : Ω ⊆ slitPlane)
    (hΩr : ∀ q ∈ Ω, ‖q‖ₑ < r) (i : Fin s) :
    linearODESolutionSpace (eulerCompanionSystem s U) Ω :=
  linearODESolutionSpace.of _ Ω (eulerJet s (frobeniusSlitSolution s u (a i))) fun q hq ↦
    hasDerivAt_eulerJet_of_scalarEulerOperator_eq_zero (slitPlane_ne_zero (hΩS hq))
      (fun d ↦ (differentiableOn_eulerDeriv_iterate_frobeniusSlitSolution
        (fun j ↦ (hU j).r_le) hΩS hΩr d q hq).differentiableAt (hΩ.mem_nhds hq))
      (scalarEulerOperator_frobeniusSlitSolution_eq_zero hroots hnr hU i
        (hΩS hq) (hΩr q hq))

/-- For a complete pairwise nonintegral root family, invertibility propagates from one point
through an open preconnected ordinary slit domain via injective evaluation of solutions. -/
private theorem det_frobeniusEulerJetMatrix_ne_zero_on_of_ne_zero_at {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩS : Ω ⊆ slitPlane) (hΩr : ∀ q ∈ Ω, ‖q‖ₑ < r)
    {q₀ : ℂ} (hq₀ : q₀ ∈ Ω) (hdet₀ : (frobeniusEulerJetMatrix s u a q₀).det ≠ 0) :
    ∀ q ∈ Ω, (frobeniusEulerJetMatrix s u a q).det ≠ 0 := by
  classical
  let v := frobeniusEulerJetSolution hroots hnr hU hΩ hΩS hΩr
  have hA : ContinuousOn (eulerCompanionSystem s U) Ω := fun q hq ↦
    (analyticAt_eulerCompanionSystem (slitPlane_ne_zero (hΩS hq))
      (fun j ↦ (hU j).analyticAt_of_mem (mem_eball_zero_iff.mpr (hΩr q hq)))).continuousAt
        |>.continuousWithinAt
  have hli₀ : LinearIndependent ℂ (fun i ↦ linearODESolutionSpace.eval _ hq₀ (v i)) := by
    have hrows₀ := Matrix.linearIndependent_rows_of_det_ne_zero hdet₀
    rw [show (frobeniusEulerJetMatrix s u a q₀).row =
      fun i ↦ eulerJet s (frobeniusSlitSolution s u (a i)) q₀ from
        funext (frobeniusEulerJetMatrix_row s u a q₀)] at hrows₀
    simpa only [v, frobeniusEulerJetSolution, linearODESolutionSpace.eval_apply,
      linearODESolutionSpace.of_apply] using hrows₀
  have hli : LinearIndependent ℂ v := by
    apply ((linearODESolutionSpace.eval (eulerCompanionSystem s U) hq₀).linearIndependent_iff
      (LinearMap.ker_eq_bot.mpr
        (linearODESolutionSpace.eval_injective_of_isPreconnected hΩ hΩc hA hq₀))).mp
    simpa only [Function.comp_def] using hli₀
  intro q hq
  have hliq := ((linearODESolutionSpace.eval (eulerCompanionSystem s U) hq).linearIndependent_iff
    (LinearMap.ker_eq_bot.mpr
      (linearODESolutionSpace.eval_injective_of_isPreconnected hΩ hΩc hA hq))).mpr hli
  have hrows : LinearIndependent ℂ (frobeniusEulerJetMatrix s u a q).row := by
    rw [show (frobeniusEulerJetMatrix s u a q).row =
      fun i ↦ eulerJet s (frobeniusSlitSolution s u (a i)) q from
        funext (frobeniusEulerJetMatrix_row s u a q)]
    simpa only [Function.comp_def, v, frobeniusEulerJetSolution,
      linearODESolutionSpace.eval_apply, linearODESolutionSpace.of_apply] using hliq
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hrows)).ne_zero

/-- For a complete pairwise nonintegral indicial root family, the Frobenius jet determinant is
nonzero on the whole coefficient slit disc.  A small
positive-real cusp point seeds ODE uniqueness on a star-convex slit subdisc containing the
given point. -/
theorem det_frobeniusEulerJetMatrix_ne_zero_on_slitDisc {s : ℕ}
    {u : Fin s → ℕ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hu : ∀ j, r ≤ (ofScalars ℂ (u j)).radius)
    {q : ℂ} (hqS : q ∈ slitPlane) (hqr : ‖q‖ₑ < r) :
    (frobeniusEulerJetMatrix s u a q).det ≠ 0 := by
  have hr : 0 < r := lt_of_le_of_lt bot_le hqr
  let U : Fin s → ℂ → ℂ := fun j z ↦ ∑' n : ℕ, u j n * z ^ n
  have hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r :=
    fun j ↦ hasFPowerSeriesOnBall_tsum_mul_pow (u j) hr (hu j)
  have ha : Function.Injective a := by
    intro i j hij
    by_contra hne
    exact (pairwiseNonintegral_iff_sub_ne_int.mp hnr) i j hne 0 (by simp [hij])
  obtain ⟨ε, hε, hnear⟩ :=
    exists_norm_lt_det_frobeniusEulerJetMatrix_ne_zero ha hr hu
  obtain ⟨R, hqR, hRr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hqr
  have hRₑ : (0 : ℝ≥0∞) < (R : ℝ≥0∞) := lt_of_le_of_lt bot_le hqR
  have hRₙₙ : 0 < R := by exact_mod_cast hRₑ
  have hR : 0 < (R : ℝ) := by
    exact_mod_cast hRₙₙ
  let δ : ℝ := min ε R / 2
  have hδ : 0 < δ := div_pos (lt_min hε hR) (by norm_num)
  have hδε : δ < ε := by dsimp [δ]; nlinarith [min_le_left ε (R : ℝ)]
  have hδR : δ < R := by dsimp [δ]; nlinarith [min_le_right ε (R : ℝ)]
  let q₀ : ℂ := δ
  let Ω : Set ℂ := slitPlane ∩ Metric.ball 0 R
  have hq₀S : q₀ ∈ slitPlane := Complex.ofReal_mem_slitPlane.mpr hδ
  have hq₀R : q₀ ∈ Metric.ball (0 : ℂ) R := by
    simpa [q₀, Metric.mem_ball, Complex.norm_real, abs_of_pos hδ] using hδR
  have hΩ : IsOpen Ω := isOpen_slitPlane.inter Metric.isOpen_ball
  have hΩc : IsPreconnected Ω := Complex.isPreconnected_slitPlane_inter_ball R
  have hqΩ : q ∈ Ω := ⟨hqS, by
    rw [Metric.mem_ball, dist_zero_right]
    exact_mod_cast hqR⟩
  have hq₀r : ‖q₀‖ₑ < r := lt_trans (by
    have : ‖q₀‖ < (R : ℝ) := by
      simpa [q₀, Complex.norm_real, abs_of_pos hδ] using hδR
    exact_mod_cast this) hRr
  have hdet₀ : (frobeniusEulerJetMatrix s u a q₀).det ≠ 0 :=
    hnear q₀ hq₀S (by simpa [q₀, Complex.norm_real, abs_of_pos hδ] using hδε) hq₀r
  exact det_frobeniusEulerJetMatrix_ne_zero_on_of_ne_zero_at hroots hnr hU hΩ hΩc
    (fun z hz ↦ hz.1) (fun z hz ↦ lt_trans (by
      have : ‖z‖ < (R : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
      exact_mod_cast this) hRr) ⟨hq₀S, hq₀R⟩ hdet₀ q hqΩ

/-- For a complete pairwise nonintegral indicial root family, every scalar Euler solution on
an open preconnected subdomain of the coefficient slit disc has a unique Frobenius expansion.
The determinant is derived on the entire slit disc, so the
subdomain need not approach the cusp and requires no determinant seed from the caller. -/
theorem existsUnique_frobeniusEulerJet_expansion_on_slitDomain {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    {Ω : Set ℂ} {q₀ : ℂ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hq₀ : q₀ ∈ Ω)
    (hΩS : Ω ⊆ slitPlane) (hΩr : ∀ q ∈ Ω, ‖q‖ₑ < r)
    {y : ℂ → ℂ} (hy : ∀ d : Fin s, DifferentiableOn ℂ ((TauCeti.eulerDeriv^[d]) y) Ω)
    (hyeq : ∀ q ∈ Ω, scalarEulerOperator s U y q = 0) :
    ∃! c : Fin s → ℂ, Set.EqOn (eulerJet s y)
      (fun q ↦ ∑ i : Fin s, c i • eulerJet s (frobeniusSlitSolution s u (a i)) q) Ω := by
  classical
  have hdet := det_frobeniusEulerJetMatrix_ne_zero_on_slitDisc hroots hnr (fun j ↦ (hU j).r_le)
    (hΩS hq₀) (hΩr q₀ hq₀)
  let b := frobeniusEulerJetBasis hdet
  let c : Fin s → ℂ := b.repr (eulerJet s y q₀)
  let v : ℂ → Fin s → ℂ := fun q ↦
    ∑ i : Fin s, c i • eulerJet s (frobeniusSlitSolution s u (a i)) q
  have hb (i : Fin s) : b i = eulerJet s (frobeniusSlitSolution s u (a i)) q₀ :=
    frobeniusEulerJetBasis_apply hdet i
  let F := frobeniusEulerJetSolution hroots hnr hU hΩ hΩS hΩr
  let V : linearODESolutionSpace (eulerCompanionSystem s U) Ω := ∑ i : Fin s, c i • F i
  let Y : linearODESolutionSpace (eulerCompanionSystem s U) Ω :=
    linearODESolutionSpace.of _ Ω (eulerJet s y) fun q hq ↦
      hasDerivAt_eulerJet_of_scalarEulerOperator_eq_zero (slitPlane_ne_zero (hΩS hq))
        (fun d ↦ (hy d q hq).differentiableAt (hΩ.mem_nhds hq)) (hyeq q hq)
  have hA : ContinuousOn (eulerCompanionSystem s U) Ω := fun q hq ↦
    (analyticAt_eulerCompanionSystem (slitPlane_ne_zero (hΩS hq))
      (fun j ↦ (hU j).analyticAt_of_mem (mem_eball_zero_iff.mpr (hΩr q hq)))).continuousAt
        |>.continuousWithinAt
  have hv₀ : v q₀ = eulerJet s y q₀ := by
    calc
      v q₀ = ∑ i : Fin s, c i • b i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hb]
      _ = eulerJet s y q₀ := b.sum_repr _
  have hVY : V = Y :=
    linearODESolutionSpace.eval_injective_of_isPreconnected hΩ hΩc hA hq₀ (by
      simpa [V, Y, F, v, frobeniusEulerJetSolution, linearODESolutionSpace.eval_apply,
        linearODESolutionSpace.of_apply] using hv₀)
  have hexp : Set.EqOn (eulerJet s y) v Ω := by
    intro q hq
    have heq := congrArg (fun w : linearODESolutionSpace (eulerCompanionSystem s U) Ω ↦
      w.val ⟨q, hq⟩) hVY
    simpa [V, Y, F, v, frobeniusEulerJetSolution, linearODESolutionSpace.of_apply] using heq.symm
  refine ⟨c, hexp, fun c' hc' ↦ ?_⟩
  have hc'b : ∑ i : Fin s, c' i • b i = eulerJet s y q₀ := by
    calc
      ∑ i : Fin s, c' i • b i =
          ∑ i : Fin s, c' i • eulerJet s (frobeniusSlitSolution s u (a i)) q₀ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hb]
      _ = eulerJet s y q₀ := (hc' hq₀).symm
  dsimp only [c]
  rw [← hc'b, b.repr_sum_self]

end TauCeti
