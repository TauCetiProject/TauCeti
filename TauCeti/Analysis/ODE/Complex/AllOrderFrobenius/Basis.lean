/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Complex.AllOrderFrobenius.Convergence
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Full local bases for all-order Frobenius equations

This file propagates the nonzero Frobenius jet determinant from the cusp across an open
preconnected slit domain using uniqueness for the native first-order companion system.  It then
identifies the Frobenius family with the full analytic local solution space without assuming a
determinant hypothesis at the chosen ordinary point.
-/

public noncomputable section

open Complex Filter Finset FormalMultilinearSeries Topology
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-- The Euler-jet matrix of the actual slit-plane Frobenius solutions. -/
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

/-- On the slit disc, the actual Euler-jet matrix is obtained from its normalized holomorphic
counterpart by multiplying row `i` by `q^(a i)`. -/
theorem frobeniusEulerJetMatrix_eq_diagonal_mul {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    {q : ℂ} (hqS : q ∈ slitPlane) (hqr : ‖q‖ₑ < r) :
    frobeniusEulerJetMatrix s u a q =
      Matrix.diagonal (fun i ↦ q.cpow (a i)) * normalizedEulerJetMatrix s u a q := by
  ext i d
  have hf := hasFPowerSeriesOnBall_frobeniusHolomorphicFactor (hU i).r_pos
    (fun j ↦ (hU j).r_le) (a i)
  rw [frobeniusEulerJetMatrix_apply]
  rw [funext fun z ↦ frobeniusSlitSolution_apply s u (a i) z]
  rw [hf.eulerDeriv_iterate_cpow_mul_eq_cpow_mul_shifted (a := a i) hqS hqr]
  simp only [Matrix.diagonal_mul, normalizedEulerJetMatrix_apply]

/-- Wherever the normalized determinant is nonzero on the slit disc, the actual solution-jet
determinant is nonzero as well. -/
theorem det_frobeniusEulerJetMatrix_ne_zero {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    {q : ℂ} (hqS : q ∈ slitPlane) (hqr : ‖q‖ₑ < r)
    (hdet : (normalizedEulerJetMatrix s u a q).det ≠ 0) :
    (frobeniusEulerJetMatrix s u a q).det ≠ 0 := by
  rw [frobeniusEulerJetMatrix_eq_diagonal_mul hU hqS hqr,
    Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hqS))) hdet

/-- Near the cusp, the actual Frobenius solution-jet determinant is nonzero. -/
theorem exists_norm_lt_det_frobeniusEulerJetMatrix_ne_zero {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (ha : Function.Injective a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ∈ slitPlane → ‖q‖ < ε → ‖q‖ₑ < r →
      (frobeniusEulerJetMatrix s u a q).det ≠ 0 := by
  obtain ⟨ε, hε, hdet⟩ := exists_norm_lt_det_normalizedEulerJetMatrix_ne_zero ha hU
  exact ⟨ε, hε, fun q hqS hqε hqr ↦
    det_frobeniusEulerJetMatrix_ne_zero hU hqS hqr (hdet q hqε)⟩

/-- The actual Frobenius Euler jets form a basis of all order-`s` initial Euler data at every
point where their determinant is nonzero. -/
noncomputable def frobeniusEulerJetBasis {s : ℕ} {u : Fin s → ℕ → ℂ}
    {a : Fin s → ℂ} {q : ℂ} (hdet : (frobeniusEulerJetMatrix s u a q).det ≠ 0) :
    Module.Basis (Fin s) ℂ (Fin s → ℂ) := by
  classical
  exact basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_of_det_ne_zero hdet)

/-- Applying the Frobenius Euler-jet basis returns the corresponding solution row. -/
@[simp] theorem frobeniusEulerJetBasis_apply {s : ℕ} {u : Fin s → ℕ → ℂ}
    {a : Fin s → ℂ} {q : ℂ} (hdet : (frobeniusEulerJetMatrix s u a q).det ≠ 0)
    (i : Fin s) :
    frobeniusEulerJetBasis hdet i = eulerJet s (frobeniusSlitSolution s u (a i)) q := by
  simp only [frobeniusEulerJetBasis, coe_basisOfPiSpaceOfLinearIndependent]
  rfl

/-- Constant linear combinations of Frobenius Euler jets are differentiable on the ordinary
coefficient domain. -/
private theorem differentiableOn_frobeniusEulerJet_combination {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    {Ω : Set ℂ} (hΩS : Ω ⊆ slitPlane) (hΩr : ∀ q ∈ Ω, ‖q‖ₑ < r)
    (c : Fin s → ℂ) :
    DifferentiableOn ℂ (fun q ↦
      ∑ i : Fin s, c i • eulerJet s (frobeniusSlitSolution s u (a i)) q) Ω := by
  apply DifferentiableOn.fun_sum
  intro i _
  exact (differentiableOn_eulerJet fun d ↦
    differentiableOn_eulerDeriv_iterate_frobeniusSlitSolution hU hΩS hΩr i d).const_smul (c i)

/-- Constant linear combinations of Frobenius Euler jets solve the same companion system. -/
private theorem hasDerivAt_frobeniusEulerJet_combination {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩS : Ω ⊆ slitPlane)
    (hΩr : ∀ q ∈ Ω, ‖q‖ₑ < r) (c : Fin s → ℂ) (q : ℂ) (hq : q ∈ Ω) :
    HasDerivAt (fun z ↦ ∑ i : Fin s, c i • eulerJet s (frobeniusSlitSolution s u (a i)) z)
      (eulerCompanionSystem s U q
        (∑ i : Fin s, c i • eulerJet s (frobeniusSlitSolution s u (a i)) q)) q := by
  have hiode (i : Fin s) :
      HasDerivAt (eulerJet s (frobeniusSlitSolution s u (a i)))
        (eulerCompanionSystem s U q
          (eulerJet s (frobeniusSlitSolution s u (a i)) q)) q :=
    hasDerivAt_eulerJet_of_scalarEulerOperator_eq_zero (slitPlane_ne_zero (hΩS hq))
      (fun d ↦ (differentiableOn_eulerDeriv_iterate_frobeniusSlitSolution
        hU hΩS hΩr i d q hq).differentiableAt (hΩ.mem_nhds hq))
      (scalarEulerOperator_frobeniusSlitSolution_eq_zero hroots hnr hU i
        (hΩS hq) (hΩr q hq))
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (hiode i).const_smul (c i)
  convert hsum using 1
  simp [map_sum, map_smul]

/-- A linear combination of Frobenius Euler jets which vanishes once on an open preconnected
ordinary slit domain vanishes throughout that domain.  This is the ODE-uniqueness step used to
propagate invertibility of the fundamental matrix. -/
private theorem eqOn_zero_frobeniusEulerJet_combination {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩS : Ω ⊆ slitPlane) (hΩr : ∀ q ∈ Ω, ‖q‖ₑ < r)
    (c : Fin s → ℂ) {q₀ : ℂ} (hq₀ : q₀ ∈ Ω)
    (hzero : ∑ i : Fin s, c i • eulerJet s (frobeniusSlitSolution s u (a i)) q₀ = 0) :
    Set.EqOn (fun q ↦ ∑ i : Fin s,
      c i • eulerJet s (frobeniusSlitSolution s u (a i)) q) (fun _ ↦ 0) Ω := by
  let v : ℂ → Fin s → ℂ := fun q ↦
    ∑ i : Fin s, c i • eulerJet s (frobeniusSlitSolution s u (a i)) q
  have hvdiff : DifferentiableOn ℂ v Ω :=
    differentiableOn_frobeniusEulerJet_combination hU hΩS hΩr c
  have hordinary (q : ℂ) (hq : q ∈ Ω) : q ≠ 0 := slitPlane_ne_zero (hΩS hq)
  have hvode (q : ℂ) (hq : q ∈ Ω) :
      HasDerivAt v (eulerCompanionSystem s U q (v q)) q :=
    hasDerivAt_frobeniusEulerJet_combination hroots hnr hU hΩ hΩS hΩr c q hq
  have hvode' : ∀ᶠ q in 𝓝 q₀, HasDerivAt v
      (eulerCompanionSystem s U q (v q) + (fun _ : ℂ ↦ (0 : Fin s → ℂ)) q) q :=
    Filter.eventually_of_mem (hΩ.mem_nhds hq₀) fun q hq ↦ by simpa using hvode q hq
  have hzeroode : ∀ᶠ q in 𝓝 q₀, HasDerivAt (fun _ : ℂ ↦ (0 : Fin s → ℂ))
      (eulerCompanionSystem s U q 0 + (fun _ : ℂ ↦ (0 : Fin s → ℂ)) q) q := by
    filter_upwards with q
    simpa using hasDerivAt_const q (0 : Fin s → ℂ)
  apply eqOn_of_hasDerivAt_clm_apply_add hΩ hΩc hq₀
    (analyticAt_eulerCompanionSystem (hordinary q₀ hq₀)
      (fun j ↦ (hU j).analyticAt_of_mem (mem_eball_zero_iff.mpr (hΩr q₀ hq₀))))
    hvdiff (differentiableOn_const (c := (0 : Fin s → ℂ))) hvode' hzeroode
  simpa [v] using hzero

/-- Invertibility of the Frobenius jet matrix propagates from one point to every point of the
same open preconnected ordinary slit domain. -/
theorem det_frobeniusEulerJetMatrix_ne_zero_on_of_ne_zero_at {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩS : Ω ⊆ slitPlane) (hΩr : ∀ q ∈ Ω, ‖q‖ₑ < r)
    {q₀ : ℂ} (hq₀ : q₀ ∈ Ω) (hdet₀ : (frobeniusEulerJetMatrix s u a q₀).det ≠ 0) :
    ∀ q ∈ Ω, (frobeniusEulerJetMatrix s u a q).det ≠ 0 := by
  classical
  intro q hq hdet
  have hnli : ¬LinearIndependent ℂ (frobeniusEulerJetMatrix s u a q).row := by
    intro hli
    have hunit := Matrix.linearIndependent_row_iff_isUnit.mp hli
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero hdet
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnli
  have hzero : ∑ j : Fin s,
      c j • eulerJet s (frobeniusSlitSolution s u (a j)) q = 0 := by
    simpa only [frobeniusEulerJetMatrix_row] using hc
  have hall := eqOn_zero_frobeniusEulerJet_combination hroots hnr hU hΩ hΩc hΩS hΩr
    c hq hzero hq₀
  have hseed : ∑ j : Fin s, c j • (frobeniusEulerJetMatrix s u a q₀).row j = 0 := by
    simpa only [frobeniusEulerJetMatrix_row] using hall
  exact hi (Fintype.linearIndependent_iff.mp
    (Matrix.linearIndependent_rows_of_det_ne_zero hdet₀) c hseed i)

/-- The Frobenius jet determinant is nonzero on the whole coefficient slit disc.  A small
positive-real cusp point seeds ODE uniqueness on a star-convex slit subdisc containing the
given point. -/
theorem det_frobeniusEulerJetMatrix_ne_zero_on_slitDisc {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    {q : ℂ} (hqS : q ∈ slitPlane) (hqr : ‖q‖ₑ < r) :
    (frobeniusEulerJetMatrix s u a q).det ≠ 0 := by
  have ha : Function.Injective a := by
    intro i j hij
    by_contra hne
    exact (pairwiseNonintegral_iff_sub_ne_int.mp hnr) i j hne 0 (by simp [hij])
  obtain ⟨ε, hε, hnear⟩ :=
    exists_norm_lt_det_frobeniusEulerJetMatrix_ne_zero ha hU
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
  have hΩc : IsPreconnected Ω :=
    ((Complex.starConvex_ofReal_slitPlane hδ).inter
      ((convex_ball (0 : ℂ) R).starConvex hq₀R)).isPathConnected
        ⟨hq₀S, hq₀R⟩ |>.isConnected.isPreconnected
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

/-- At a point where the Frobenius determinant is nonzero, every analytic scalar Euler solution
has a unique expansion in the Frobenius family on the whole preconnected domain. -/
theorem existsUnique_frobeniusEulerJet_expansion {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    {Ω : Set ℂ} {q₀ : ℂ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hq₀ : q₀ ∈ Ω)
    (hΩS : Ω ⊆ slitPlane) (hΩr : ∀ q ∈ Ω, ‖q‖ₑ < r)
    {y : ℂ → ℂ} (hy : ∀ d : Fin s, DifferentiableOn ℂ ((TauCeti.eulerDeriv^[d]) y) Ω)
    (hyeq : ∀ q ∈ Ω, scalarEulerOperator s U y q = 0)
    (hdet : (frobeniusEulerJetMatrix s u a q₀).det ≠ 0) :
    ∃! c : Fin s → ℂ, Set.EqOn (eulerJet s y)
      (fun q ↦ ∑ i : Fin s, c i • eulerJet s (frobeniusSlitSolution s u (a i)) q) Ω := by
  classical
  let b := frobeniusEulerJetBasis hdet
  let c : Fin s → ℂ := b.repr (eulerJet s y q₀)
  let v : ℂ → Fin s → ℂ := fun q ↦
    ∑ i : Fin s, c i • eulerJet s (frobeniusSlitSolution s u (a i)) q
  have hb (i : Fin s) : b i = eulerJet s (frobeniusSlitSolution s u (a i)) q₀ := by
    simp only [b, frobeniusEulerJetBasis, coe_basisOfPiSpaceOfLinearIndependent]
    exact frobeniusEulerJetMatrix_row s u a q₀ i
  have hvdiff : DifferentiableOn ℂ v Ω :=
    differentiableOn_frobeniusEulerJet_combination hU hΩS hΩr c
  have hordinary (q : ℂ) (hq : q ∈ Ω) : q ≠ 0 := slitPlane_ne_zero (hΩS hq)
  have hvode (q : ℂ) (hq : q ∈ Ω) :
      HasDerivAt v (eulerCompanionSystem s U q (v q)) q :=
    hasDerivAt_frobeniusEulerJet_combination hroots hnr hU hΩ hΩS hΩr c q hq
  have hyode (q : ℂ) (hq : q ∈ Ω) :
      HasDerivAt (eulerJet s y) (eulerCompanionSystem s U q (eulerJet s y q)) q :=
    hasDerivAt_eulerJet_of_scalarEulerOperator_eq_zero (hordinary q hq)
      (fun d ↦ (hy d q hq).differentiableAt (hΩ.mem_nhds hq)) (hyeq q hq)
  have hv₀ : v q₀ = eulerJet s y q₀ := by
    calc
      v q₀ = ∑ i : Fin s, c i • b i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hb]
      _ = eulerJet s y q₀ := b.sum_repr _
  have hyode' : ∀ᶠ q in 𝓝 q₀, HasDerivAt (eulerJet s y)
      (eulerCompanionSystem s U q (eulerJet s y q) + (fun _ : ℂ ↦ (0 : Fin s → ℂ)) q) q :=
    Filter.eventually_of_mem (hΩ.mem_nhds hq₀) fun q hq ↦ by simpa using hyode q hq
  have hvode' : ∀ᶠ q in 𝓝 q₀, HasDerivAt v
      (eulerCompanionSystem s U q (v q) + (fun _ : ℂ ↦ (0 : Fin s → ℂ)) q) q :=
    Filter.eventually_of_mem (hΩ.mem_nhds hq₀) fun q hq ↦ by simpa using hvode q hq
  have hexp : Set.EqOn (eulerJet s y) v Ω :=
    eqOn_of_hasDerivAt_clm_apply_add hΩ hΩc hq₀
      (analyticAt_eulerCompanionSystem (hordinary q₀ hq₀)
        (fun j ↦ (hU j).analyticAt_of_mem (mem_eball_zero_iff.mpr (hΩr q₀ hq₀))))
      (differentiableOn_eulerJet hy) hvdiff hyode' hvode' hv₀.symm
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

/-- On any open preconnected ordinary subdomain of the coefficient slit disc, every analytic
solution has a unique Frobenius expansion.  The determinant hypothesis is discharged globally on
the canonical slit disc before restriction, so the subdomain need not approach the cusp. -/
theorem existsUnique_frobeniusEulerJet_expansion_on_slitDomain {s : ℕ}
    {u : Fin s → ℕ → ℂ} {U : Fin s → ℂ → ℂ} {r : ℝ≥0∞} {a : Fin s → ℂ}
    (hroots : IsIndicialRootFamily s u a) (hnr : PairwiseNonintegral a)
    (hU : ∀ j, HasFPowerSeriesOnBall (U j) (ofScalars ℂ (u j)) 0 r)
    {Ω : Set ℂ} {q₀ : ℂ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hq₀ : q₀ ∈ Ω)
    (hΩS : Ω ⊆ slitPlane) (hΩr : ∀ q ∈ Ω, ‖q‖ₑ < r)
    {y : ℂ → ℂ} (hy : ∀ d : Fin s, DifferentiableOn ℂ ((TauCeti.eulerDeriv^[d]) y) Ω)
    (hyeq : ∀ q ∈ Ω, scalarEulerOperator s U y q = 0) :
    ∃! c : Fin s → ℂ, Set.EqOn (eulerJet s y)
      (fun q ↦ ∑ i : Fin s, c i • eulerJet s (frobeniusSlitSolution s u (a i)) q) Ω :=
  existsUnique_frobeniusEulerJet_expansion hroots hnr hU hΩ hΩc hq₀ hΩS hΩr hy hyeq
    (det_frobeniusEulerJetMatrix_ne_zero_on_slitDisc hroots hnr hU (hΩS hq₀) (hΩr q₀ hq₀))

end TauCeti
