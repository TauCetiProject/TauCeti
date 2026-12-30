/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.SpectralFlow.Filter
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.OperatorMonotone.DaleckiiKrein
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Topology.Order.ProjIcc

/-!
# Exact finite-volume spectral flow and band transport

For a `C¹` path `s ↦ H s` of finite-dimensional Hermitian matrices on `[0, 1]` with a uniform
spectral gap `γ > 0` separating the eigenvalues in a continuously moving window `[a s, b s]` from
the rest of the spectrum (`IsIsolatedBand`), this file constructs:

* the spectral-band projector `bandProjector H a b = cfc (Icc a b).indicator 1 H`, proves it is
  locally constant in the window endpoints, and proves its differentiability via the entrywise
  Daleckii–Krein formula (`hasDerivWithinAt_bandProjector`);
* the anti-Hermitian Bochner-integral generator
  `generator γ H H' = ∫ t, filter γ t • (exp (i t H) * H' * exp (-i t H))`
  (and its Hermitian counterpart `hermitianGenerator γ H H' = -i • generator γ H H'`, so
  `generator = i • hermitianGenerator`), proves the exact eigenbasis matrix-element formula and
  the commutator identity `P' = [A, P]` (`hasDerivWithinAt_bandProjector_eq_commutator`);
* the ordered-unitary spectral flow `unitaryFlow γ H H'` solving `U' = A U`, `U 0 = 1` via
  `TauCeti.dysonSeriesLeft`, proving uniqueness, unitarity, exact band transport
  `U s * P 0 * U sᴴ = P s`, path composition through the two-parameter `propagator`, rank and
  eigenvalue-count preservation, and window-endpoint independence.

No differentiable choice of individual eigenvectors is used, and no inverse of a zero-energy
Hamiltonian is taken. The sign convention is verified explicitly on the two-level model
`H s = !![0, s; s, 1]` at `s = 0` (`generator_twoLevel_zero`,
`commutator_generator_bandProjector_twoLevel_zero`, and
`commutator_I_smul_D_bandProjector_twoLevel_zero`).

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, arXiv:1001.0344v1, Lemma 7.1 and (7.2)–(7.8), pp. 34–35. The generator sign
  convention follows the corrected anti-Hermitian form
  `A_s = ∫ F(t) exp(i H_s t) H'_s exp(-i H_s t) dt`
  with `U' = A_s U` and `P' = [A_s, P]` (equivalently `G_s = -i A_s` Hermitian and `U' = i G_s U`).
-/

public section

noncomputable section

open Complex Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Topology

namespace TauCeti.QuantumSpin.SpectralFlow

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Entrywise calculus bridge for the `ℓ²` operator norm -/

omit [Fintype n] [DecidableEq n] in
private theorem hasDerivWithinAt_of_entries [Finite n]
    {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ} {s : Set ℝ} {t₀ : ℝ}
    (h : ∀ a b, HasDerivWithinAt (fun t ↦ M t a b) (M' a b) s t₀) :
    HasDerivWithinAt M M' s t₀ := by
  cases nonempty_fintype n
  classical
  simp_rw [hasDerivWithinAt_iff_isLittleO] at h ⊢
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) + 1 := by positivity
  set ε : ℝ := c / ((Fintype.card n : ℝ) + 1)
  have hε : 0 < ε := div_pos hc hcard
  have hall : ∀ᶠ t in 𝓝[s] t₀, ∀ a b : n,
      ‖M t a b - M t₀ a b - (t - t₀) • M' a b‖ ≤ ε * ‖t - t₀‖ :=
    eventually_all.2 fun a ↦ eventually_all.2 fun b ↦
      (Asymptotics.isLittleO_iff.1 (h a b)) hε
  filter_upwards [hall] with t ht
  have hfrob := Matrix.l2_opNorm_sq_le_sum_sum_norm_sq (M t - M t₀ - (t - t₀) • M')
  have hsq : ‖M t - M t₀ - (t - t₀) • M'‖ ^ 2 ≤
      ((Fintype.card n : ℝ) * (Fintype.card n : ℝ)) * (ε * ‖t - t₀‖) ^ 2 := by
    refine hfrob.trans ?_
    calc ∑ i : n, ∑ j : n, ‖(M t - M t₀ - (t - t₀) • M') i j‖ ^ 2
        ≤ ∑ _i : n, ∑ _j : n, (ε * ‖t - t₀‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _)
              (by simpa [Matrix.sub_apply, Matrix.smul_apply] using ht i j) 2
      _ = ((Fintype.card n : ℝ) * (Fintype.card n : ℝ)) * (ε * ‖t - t₀‖) ^ 2 := by
          simp [mul_assoc]
  have hsq' : ‖M t - M t₀ - (t - t₀) • M'‖ ≤ (Fintype.card n : ℝ) * (ε * ‖t - t₀‖) := by
    nlinarith [norm_nonneg (M t - M t₀ - (t - t₀) • M'),
      mul_nonneg (Nat.cast_nonneg (Fintype.card n)) (mul_nonneg hε.le (norm_nonneg (t - t₀)))]
  have hce : (Fintype.card n : ℝ) * ε ≤ c := by
    rw [show (Fintype.card n : ℝ) * ε = (Fintype.card n : ℝ) * c / ((Fintype.card n : ℝ) + 1)
      from by simp [ε]; ring, div_le_iff₀ hcard]
    nlinarith
  exact hsq'.trans (by nlinarith [norm_nonneg (t - t₀)])

omit [Fintype n] [DecidableEq n] in
private theorem hasDerivWithinAt_iff_entries [Finite n]
    {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ} {s : Set ℝ} {t₀ : ℝ} :
    HasDerivWithinAt M M' s t₀ ↔
      ∀ a b, HasDerivWithinAt (fun t ↦ M t a b) (M' a b) s t₀ := by
  refine ⟨fun h a b ↦ ?_, hasDerivWithinAt_of_entries⟩
  cases nonempty_fintype n
  classical
  rw [hasDerivWithinAt_iff_isLittleO] at h ⊢
  have hbig : (fun t ↦ ‖M t a b - M t₀ a b - (t - t₀) • M' a b‖) =O[𝓝[s] t₀]
      fun t ↦ ‖M t - M t₀ - (t - t₀) • M'‖ := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t ↦ ?_)
    have hsum := Matrix.sum_norm_sq_le_l2_opNorm_sq (M t - M t₀ - (t - t₀) • M') a
    have hle : ‖(M t - M t₀ - (t - t₀) • M') a b‖ ^ 2 ≤ ‖M t - M t₀ - (t - t₀) • M'‖ ^ 2 :=
      (Finset.single_le_sum (f := fun j ↦ ‖(M t - M t₀ - (t - t₀) • M') a j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)).trans hsum
    have hle' : ‖(M t - M t₀ - (t - t₀) • M') a b‖ ≤ ‖M t - M t₀ - (t - t₀) • M'‖ := by
      nlinarith [norm_nonneg ((M t - M t₀ - (t - t₀) • M') a b),
        norm_nonneg (M t - M t₀ - (t - t₀) • M')]
    simpa [one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Real.norm_of_nonneg (norm_nonneg _)] using hle'
  exact Asymptotics.IsLittleO.of_norm_left (hbig.trans_isLittleO h.norm_left)

/-! ### Isolated spectral bands and band projectors -/

/-- The real spectrum of `H` is separated from the interval `[a, b]` by at least `γ`: every
eigenvalue lies in `[a, b]`, or is `≤ a - γ`, or is `≥ b + γ`. -/
def IsIsolatedBand (H : Matrix n n ℂ) (a b γ : ℝ) : Prop :=
  ∀ lam ∈ spectrum ℝ H, lam ∈ Set.Icc a b ∨ lam ≤ a - γ ∨ b + γ ≤ lam

theorem isIsolatedBand_def (H : Matrix n n ℂ) (a b γ : ℝ) :
    IsIsolatedBand H a b γ ↔
      ∀ lam ∈ spectrum ℝ H, lam ∈ Set.Icc a b ∨ lam ≤ a - γ ∨ b + γ ≤ lam :=
  Iff.rfl

/-- For `a ≤ b`, `IsIsolatedBand H a b γ` says every eigenvalue either lies in `[a, b]` or has
distance at least `γ` from `[a, b]`. -/
theorem isIsolatedBand_iff_infDist {H : Matrix n n ℂ} {a b γ : ℝ} (hab : a ≤ b) :
    IsIsolatedBand H a b γ ↔
      ∀ lam ∈ spectrum ℝ H, lam ∈ Set.Icc a b ∨ γ ≤ Metric.infDist lam (Set.Icc a b) := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.2 hab
  constructor
  · intro h lam hlam
    by_cases hγ0 : γ ≤ 0
    · exact Or.inr (hγ0.trans Metric.infDist_nonneg)
    push Not at hγ0
    rcases h lam hlam with hmem | hle | hge
    · exact Or.inl hmem
    · refine Or.inr (Metric.le_infDist hne |>.2 fun y hy ↦ ?_)
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.1])]
      linarith [hy.1]
    · refine Or.inr (Metric.le_infDist hne |>.2 fun y hy ↦ ?_)
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.2])]
      linarith [hy.2]
  · intro h lam _
    rcases h lam (by assumption) with hmem | hd
    · exact Or.inl hmem
    · by_cases hmem : lam ∈ Set.Icc a b
      · exact Or.inl hmem
      · by_cases ha : lam < a
        · refine Or.inr (Or.inl ?_)
          have := hd.trans (Metric.infDist_le_dist_of_mem (Set.left_mem_Icc.2 hab))
          rw [Real.dist_eq, abs_of_neg (by linarith)] at this
          linarith
        · have hb : b < lam := by
            by_contra hnb
            exact hmem ⟨le_of_not_gt ha, le_of_not_gt hnb⟩
          refine Or.inr (Or.inr ?_)
          have := hd.trans (Metric.infDist_le_dist_of_mem (Set.right_mem_Icc.2 hab))
          rw [Real.dist_eq, abs_of_pos (by linarith)] at this
          linarith

/-- Any in-band eigenvalue and out-of-band eigenvalue are separated by at least `γ`. -/
theorem abs_sub_ge_of_isIsolatedBand {H : Matrix n n ℂ} {a b γ : ℝ}
    (h : IsIsolatedBand H a b γ) {lam μ : ℝ}
    (hμ : μ ∈ spectrum ℝ H) (h1 : lam ∈ Set.Icc a b) (h2 : μ ∉ Set.Icc a b) :
    γ ≤ |lam - μ| := by
  by_cases hγ0 : γ ≤ 0
  · exact hγ0.trans (abs_nonneg _)
  push Not at hγ0
  rcases h μ hμ with hmem | hle | hge
  · exact (h2 hmem).elim
  · rw [abs_of_nonneg (by linarith [h1.1])]
    linarith [h1.1]
  · rw [abs_of_nonpos (by linarith [h1.2])]
    linarith [h1.2]

/-- The spectral projector onto the eigenvalues of `H` in `[a, b]`, via the continuous functional
calculus. -/
def bandProjector (H : Matrix n n ℂ) (a b : ℝ) : Matrix n n ℂ :=
  cfc ((Set.Icc a b).indicator (1 : ℝ → ℝ)) H

theorem bandProjector_def (H : Matrix n n ℂ) (a b : ℝ) :
    bandProjector H a b = cfc ((Set.Icc a b).indicator (1 : ℝ → ℝ)) H :=
  (rfl)

/-- For Hermitian `H`, `bandProjector H a b` is a star projection (Hermitian and idempotent). -/
theorem isStarProjection_bandProjector (H : Matrix n n ℂ) (a b : ℝ) :
    IsStarProjection (bandProjector H a b) :=
  TauCeti.isStarProjection_cfc_indicator H (Set.Icc a b)

theorem isHermitian_bandProjector (H : Matrix n n ℂ) (a b : ℝ) :
    (bandProjector H a b).IsHermitian :=
  (isStarProjection_bandProjector H a b).isSelfAdjoint.isHermitian

theorem bandProjector_mul_self (H : Matrix n n ℂ) (a b : ℝ) :
    bandProjector H a b * bandProjector H a b = bandProjector H a b :=
  (isStarProjection_bandProjector H a b).isIdempotentElem

/-- Replacing the window `[a, b]` by any window `[a', b']` that captures the same spectral points
of `H` leaves `bandProjector` unchanged. -/
theorem bandProjector_congr_window {H : Matrix n n ℂ} {a b a' b' : ℝ}
    (h : ∀ lam ∈ spectrum ℝ H, lam ∈ Set.Icc a b ↔ lam ∈ Set.Icc a' b') :
    bandProjector H a' b' = bandProjector H a b := by
  refine cfc_congr fun lam hlam ↦ ?_
  by_cases hm : lam ∈ Set.Icc a b
  · simp [hm, (h lam hlam).1 hm]
  · simp [hm, (h lam hlam).not.1 hm]

/-- In the eigenbasis of `H`, `bandProjector H a b` is the diagonal indicator of eigenvalues in
`[a, b]`. -/
theorem star_eigenvectorUnitary_mul_bandProjector_mul_eigenvectorUnitary
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (a b : ℝ) :
    star (hH.eigenvectorUnitary : Matrix n n ℂ) * bandProjector H a b *
        (hH.eigenvectorUnitary : Matrix n n ℂ) =
      diagonal fun i ↦ (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [bandProjector_def, hH.cfc_eq, Matrix.IsHermitian.cfc]
  have h1 : star (hH.eigenvectorUnitary : Matrix n n ℂ) *
      (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property
  rw [Unitary.conjStarAlgAut_apply,
    show star (hH.eigenvectorUnitary : Matrix n n ℂ) *
        ((hH.eigenvectorUnitary : Matrix n n ℂ) *
          diagonal (RCLike.ofReal ∘ (Set.Icc a b).indicator (1 : ℝ → ℝ) ∘ hH.eigenvalues) *
          star (hH.eigenvectorUnitary : Matrix n n ℂ)) *
        (hH.eigenvectorUnitary : Matrix n n ℂ) =
      (star (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ)) *
        diagonal (RCLike.ofReal ∘ (Set.Icc a b).indicator (1 : ℝ → ℝ) ∘ hH.eigenvalues) *
        (star (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ)) by
      simp only [mul_assoc],
    h1, one_mul, mul_one]
  rfl

/-- Locally near any `s₀ ∈ [0, 1]`, the moving-window band projector agrees with the projector of
the fixed slightly widened window `[a s₀ - γ / 2, b s₀ + γ / 2]`. -/
private theorem bandProjector_eventuallyEq_fixed {H : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hacont : ContinuousOn a (Set.Icc 0 1))
    (hbcont : ContinuousOn b (Set.Icc 0 1))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsIsolatedBand (H s) (a s) (b s) γ)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ s in 𝓝[Set.Icc 0 1] s₀,
      bandProjector (H s) (a s) (b s) =
        cfc ((Set.Icc (a s₀ - γ / 2) (b s₀ + γ / 2)).indicator (1 : ℝ → ℝ)) (H s) := by
  have ha_ev : ∀ᶠ s in 𝓝[Set.Icc 0 1] s₀, |a s - a s₀| < γ / 4 := by
    have h := (hacont s₀ hs₀).tendsto
    simpa [Metric.mem_ball, Real.dist_eq] using
      h.eventually (Metric.ball_mem_nhds (a s₀) (by linarith : 0 < γ / 4))
  have hb_ev : ∀ᶠ s in 𝓝[Set.Icc 0 1] s₀, |b s - b s₀| < γ / 4 := by
    have h := (hbcont s₀ hs₀).tendsto
    simpa [Metric.mem_ball, Real.dist_eq] using
      h.eventually (Metric.ball_mem_nhds (b s₀) (by linarith : 0 < γ / 4))
  have hH_ev : ∀ᶠ s in 𝓝[Set.Icc 0 1] s₀, ‖H s - H s₀‖ < γ / 4 := by
    have h := (hHcont s₀ hs₀).tendsto
    simpa [Metric.mem_ball, dist_eq_norm] using
      h.eventually (Metric.ball_mem_nhds (H s₀) (by linarith : 0 < γ / 4))
  filter_upwards [self_mem_nhdsWithin, ha_ev, hb_ev, hH_ev] with s hs ha hb hHs
  refine (bandProjector_congr_window fun lam hlam ↦ ?_).symm
  rw [(hH s hs).spectrum_real_eq_range_eigenvalues] at hlam
  obtain ⟨k, rfl⟩ := hlam
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hdiff : |(hH s hs).eigenvalues k - (hH s₀ hs₀).eigenvalues k| < γ / 4 := by
    have h1 := (hH s hs).abs_eigenvalues₀_sub_le_norm (hH s₀ hs₀) (e.symm k)
    rw [(hH s hs).eigenvalues₀_equivOfCardEq_symm k,
      (hH s₀ hs₀).eigenvalues₀_equivOfCardEq_symm k] at h1
    exact h1.trans_lt hHs
  have h0gap := hgap s₀ hs₀ _ ((hH s₀ hs₀).eigenvalues_mem_spectrum_real k)
  rw [abs_lt] at ha hb hdiff
  constructor
  · intro hmem
    rcases h0gap with h0 | hle | hge
    · exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
    · linarith [hmem.1]
    · linarith [hmem.2]
  · intro hmem
    rcases h0gap with h0 | hle | hge
    · rcases hgap s hs _ ((hH s hs).eigenvalues_mem_spectrum_real k) with hm | hls | hgs
      · exact hm
      · linarith [h0.1]
      · linarith [h0.2]
    · linarith [hmem.1]
    · linarith [hmem.2]

/-- The indicator of `[a - γ / 2, b + γ / 2]` is locally constant near every point of an
isolated band's spectrum, hence has derivative `0` there. -/
private theorem hasDerivAt_indicator_of_isIsolatedBand {H : Matrix n n ℂ} {a b γ : ℝ}
    (hγ : 0 < γ) (hgap : IsIsolatedBand H a b γ) {x : ℝ} (hx : x ∈ spectrum ℝ H) :
    HasDerivAt ((Set.Icc (a - γ / 2) (b + γ / 2)).indicator (1 : ℝ → ℝ)) 0 x := by
  rcases hgap x hx with hmem | hle | hge
  · have hopen : Set.Ioo (a - γ / 2) (b + γ / 2) ∈ 𝓝 x :=
      isOpen_Ioo.mem_nhds ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with y hy
    simp [Set.Ioo_subset_Icc_self hy]
  · have hopen : Set.Iio (a - γ / 2) ∈ 𝓝 x :=
      isOpen_Iio.mem_nhds (show x < a - γ / 2 by linarith)
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with y hy
    have hnot : y ∉ Set.Icc (a - γ / 2) (b + γ / 2) := fun hm ↦ by
      have : y < a - γ / 2 := hy
      linarith [hm.1]
    simp [hnot]
  · have hopen : Set.Ioi (b + γ / 2) ∈ 𝓝 x :=
      isOpen_Ioi.mem_nhds (show b + γ / 2 < x by linarith)
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with y hy
    have hnot : y ∉ Set.Icc (a - γ / 2) (b + γ / 2) := fun hm ↦ by
      have : b + γ / 2 < y := hy
      linarith [hm.2]
    simp [hnot]

/-- Differentiability of the spectral-band projector via the entrywise Daleckii–Krein formula. -/
theorem hasDerivWithinAt_bandProjector {H : ℝ → Matrix n n ℂ} {H' : Matrix n n ℂ}
    {a b : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hacont : ContinuousOn a (Set.Icc 0 1))
    (hbcont : ContinuousOn b (Set.Icc 0 1))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsIsolatedBand (H s) (a s) (b s) γ)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1)
    (hH' : HasDerivWithinAt H H' (Set.Icc 0 1) s₀) :
    HasDerivWithinAt (fun s ↦ bandProjector (H s) (a s) (b s))
      (((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ) *
        (TauCeti.loewnerMatrix
          ((Set.Icc (a s₀ - γ / 2) (b s₀ + γ / 2)).indicator (1 : ℝ → ℝ))
          (hH s₀ hs₀).eigenvalues ⊙
          (star ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ) * H' *
            ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ))) *
        star ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ))
      (Set.Icc 0 1) s₀ := by
  have hev := bandProjector_eventuallyEq_fixed hγ hH hHcont hacont hbcont hgap hs₀
  have hfixed : HasDerivWithinAt
      (fun s ↦ cfc ((Set.Icc (a s₀ - γ / 2) (b s₀ + γ / 2)).indicator (1 : ℝ → ℝ)) (H s))
      (((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ) *
        (TauCeti.loewnerMatrix
          ((Set.Icc (a s₀ - γ / 2) (b s₀ + γ / 2)).indicator (1 : ℝ → ℝ))
          (hH s₀ hs₀).eigenvalues ⊙
          (star ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ) * H' *
            ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ))) *
        star ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ))
      (Set.Icc 0 1) s₀ :=
    hasDerivWithinAt_iff_entries.2 fun p q ↦
      Matrix.hasDerivWithinAt_cfc_of_entries hs₀ hH (hasDerivWithinAt_iff_entries.1 hH')
        (fun _ hx ↦ (hasDerivAt_indicator_of_isIsolatedBand hγ (hgap s₀ hs₀) hx).differentiableAt)
        p q
  exact hfixed.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hs₀)

/-! ### The anti-Hermitian generator and its Hermitian counterpart -/

/-- The Bochner-integral anti-Hermitian spectral-flow generator
`A = ∫ t, filter γ t • (exp (i t H) * H' * exp (-i t H))`. -/
def generator (γ : ℝ) (H H' : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t : ℝ, filter γ t •
    (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • H))

/-- The Hermitian counterpart `G = -i • A` of `generator γ H H'`, satisfying `A = i • G` and
`U' = i • G * U`. -/
def hermitianGenerator (γ : ℝ) (H H' : Matrix n n ℂ) : Matrix n n ℂ :=
  -Complex.I • generator γ H H'

theorem generator_def (γ : ℝ) (H H' : Matrix n n ℂ) :
    generator γ H H' =
      ∫ t : ℝ, filter γ t •
        (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) :=
  (rfl)

theorem I_smul_hermitianGenerator (γ : ℝ) (H H' : Matrix n n ℂ) :
    Complex.I • hermitianGenerator γ H H' = generator γ H H' := by
  simp [hermitianGenerator, smul_smul]

/-- For Hermitian `H` and real `t`, `exp (i t H)` is unitary. -/
private theorem exp_I_mul_mem_unitary {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) ∈ unitary (Matrix n n ℂ) := by
  refine Matrix.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, star_mul, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, hH.isSelfAdjoint.star_eq]
  rw [← neg_smul]
  congr 1
  ring

private theorem norm_exp_conj_eq {H : Matrix n n ℂ} (hH : H.IsHermitian) (H' : Matrix n n ℂ)
    (t : ℝ) :
    ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)‖ = ‖H'‖ := by
  have hu := exp_I_mul_mem_unitary hH t
  have hstar : NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) =
      star (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) := by
    rw [NormedSpace.star_exp, star_smul, star_mul, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, hH.isSelfAdjoint.star_eq]
    congr 1
    congr 1
    ring
  rw [hstar, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
    CStarRing.norm_mem_unitary_mul _ hu]

private theorem continuous_generator_kernel (H H' : Matrix n n ℂ) :
    Continuous fun t : ℝ ↦
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hexp : Continuous fun t : ℝ ↦ NormedSpace.exp ((Complex.I * (t : ℂ)) • H) :=
    NormedSpace.exp_continuous.comp
      ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)
  have hexp' : Continuous fun t : ℝ ↦ NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) :=
    NormedSpace.exp_continuous.comp
      (((continuous_const.mul Complex.continuous_ofReal).neg).smul continuous_const)
  exact (hexp.mul continuous_const).mul hexp'

/-- Integrability of the Bochner integrand defining `generator γ H H'` for `0 < γ` and Hermitian
`H`. -/
theorem integrable_generator_integrand {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (H' : Matrix n n ℂ) :
    Integrable fun t : ℝ ↦ filter γ t •
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) := by
  refine ((integrable_filter hγ).norm.mul_const ‖H'‖).mono'
    ((aestronglyMeasurable_filter γ).smul (continuous_generator_kernel H H').aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [norm_smul, norm_exp_conj_eq hH H' t]

/-- Operator-norm bound on `generator γ H H'` in terms of the `L¹` norm of `filter γ` and `‖H'‖`. -/
theorem norm_generator_le {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (H' : Matrix n n ℂ) :
    ‖generator γ H H'‖ ≤ (∫ t : ℝ, ‖filter γ t‖) * ‖H'‖ := by
  rw [generator_def, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_generator_integrand hγ hH H').norm
    ((integrable_filter hγ).norm.mul_const ‖H'‖) fun t ↦ ?_)
  rw [norm_smul, norm_exp_conj_eq hH H' t]

/-- For Hermitian `H` and `H'`, `generator γ H H'` is anti-Hermitian (`Aᴴ = -A`). -/
theorem star_generator {γ : ℝ} (hγ : 0 < γ) {H H' : Matrix n n ℂ}
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) :
    star (generator γ H H') = -generator γ H H' := by
  have hint := integrable_generator_integrand hγ hH H'
  let starCLM : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r A ↦ by simp
      cont := continuous_star }
  have hcomm := starCLM.integral_comp_comm hint
  change starCLM (generator γ H H') = -generator γ H H'
  rw [generator_def, ← hcomm, ← integral_neg]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  change star (filter γ t •
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • H))) =
    -(filter γ t • (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)))
  have hstarexp (s : ℂ) :
      star (NormedSpace.exp (s • H)) = NormedSpace.exp (star s • H) := by
    rw [NormedSpace.star_exp, star_smul, hH.isSelfAdjoint.star_eq]
  rw [star_smul, star_filter, star_mul, star_mul, hstarexp, hstarexp, hH'.isSelfAdjoint.star_eq]
  simp only [star_neg, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
    mul_neg, neg_neg, neg_smul, mul_assoc]
  rw [mul_comm (t : ℂ) Complex.I]

/-- For Hermitian `H` and `H'`, `hermitianGenerator γ H H' = -i • generator γ H H'` is
Hermitian. -/
theorem isHermitian_hermitianGenerator {γ : ℝ} (hγ : 0 < γ) {H H' : Matrix n n ℂ}
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) :
    (hermitianGenerator γ H H').IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint, IsSelfAdjoint, hermitianGenerator, star_smul,
    star_generator hγ hH hH', star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    smul_neg, neg_smul]

/-- Continuity of `s ↦ generator γ (H s) (H' s)` on a compact set `K` where `H` and `H'` are
continuous and `H` is Hermitian. -/
theorem continuousOn_generator {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    {K : Set ℝ} (hK : IsCompact K) (hH : ∀ s ∈ K, (H s).IsHermitian)
    (hHcont : ContinuousOn H K) (hH'cont : ContinuousOn H' K) :
    ContinuousOn (fun s ↦ generator γ (H s) (H' s)) K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hH'cont
  refine MeasureTheory.continuousOn_of_dominated (bound := fun t : ℝ ↦ ‖filter γ t‖ * max M 0)
    (fun s hs ↦ (integrable_generator_integrand hγ (hH s hs) (H' s)).aestronglyMeasurable)
    (fun s hs ↦ .of_forall fun t ↦ ?_)
    ((integrable_filter hγ).norm.mul_const (max M 0))
    (.of_forall fun t ↦ ?_)
  · rw [norm_smul, norm_exp_conj_eq (hH s hs) (H' s) t]
    exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)
  · let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
    have hexp : ContinuousOn (fun s ↦ NormedSpace.exp ((Complex.I * (t : ℂ)) • H s)) K :=
      NormedSpace.exp_continuous.comp_continuousOn (hHcont.const_smul (Complex.I * (t : ℂ)))
    have hexp' : ContinuousOn (fun s ↦ NormedSpace.exp (-(Complex.I * (t : ℂ)) • H s)) K :=
      NormedSpace.exp_continuous.comp_continuousOn (hHcont.const_smul (-(Complex.I * (t : ℂ))))
    exact ((hexp.mul hH'cont).mul hexp').const_smul (filter γ t)

/-- In the eigenbasis of a Hermitian matrix `H`, `exp (c • H)` is the diagonal matrix with
entries `exp (c * λ_i)`. -/
private theorem star_eigenvectorUnitary_mul_exp_mul_eigenvectorUnitary
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (c : ℂ) :
    star (hH.eigenvectorUnitary : Matrix n n ℂ) * NormedSpace.exp (c • H) *
        (hH.eigenvectorUnitary : Matrix n n ℂ) =
      diagonal fun i ↦ Complex.exp (c * (hH.eigenvalues i : ℂ)) := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hU1 : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.property
  have hU2 : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property
  let u : (Matrix n n ℂ)ˣ := ⟨U, star U, hU1, hU2⟩
  have hspec : c • H = (u : Matrix n n ℂ) *
      diagonal (fun i ↦ c * (hH.eigenvalues i : ℂ)) * (↑u⁻¹ : Matrix n n ℂ) := by
    conv_lhs => rw [hH.spectral_theorem]
    have hd : c • diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
        diagonal (fun i ↦ c * (hH.eigenvalues i : ℂ)) := by
      ext p q; by_cases h : p = q <;> simp [h]
    rw [Unitary.conjStarAlgAut_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, hd]
    rfl
  change star U * NormedSpace.exp (c • H) * U = _
  rw [hspec, Matrix.exp_units_conj, show (u : Matrix n n ℂ) = U from rfl,
    show (↑u⁻¹ : Matrix n n ℂ) = star U from rfl,
    show star U * (U * NormedSpace.exp (diagonal fun i ↦ c * (hH.eigenvalues i : ℂ)) * star U) * U =
      (star U * U) * NormedSpace.exp (diagonal fun i ↦ c * (hH.eigenvalues i : ℂ)) * (star U * U) by
      simp only [mul_assoc],
    hU2, one_mul, mul_one, Matrix.exp_diagonal]
  ext p q
  by_cases h : p = q <;> simp [h, Complex.exp_eq_exp_ℂ]

/-- Conjugating `exp (i t H) * H' * exp (-i t H)` into the eigenbasis of `H` multiplies entry
`(j, k)` by `exp (i (λ_j - λ_k) t)`. -/
private theorem star_eigenvectorUnitary_mul_exp_conj_mul_eigenvectorUnitary_apply
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (H' : Matrix n n ℂ) (t : ℝ) (j k : n) :
    (star (hH.eigenvectorUnitary : Matrix n n ℂ) *
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) *
      (hH.eigenvectorUnitary : Matrix n n ℂ)) j k =
      Complex.exp (Complex.I * (((hH.eigenvalues j - hH.eigenvalues k) * t : ℝ) : ℂ)) *
        (star (hH.eigenvectorUnitary : Matrix n n ℂ) * H' *
          (hH.eigenvectorUnitary : Matrix n n ℂ)) j k := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hU1 : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.property
  have hmid :
      star U * (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) * U =
      (star U * NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * U) *
        (star U * H' * U) *
        (star U * NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) * U) := by
    calc star U * (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
            NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) * U
        = star U * NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * (U * star U) * H' *
            (U * star U) * NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) * U := by
          rw [hU1]; simp only [mul_assoc, mul_one]
      _ = (star U * NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * U) *
            (star U * H' * U) *
            (star U * NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) * U) := by
          simp only [mul_assoc]
  rw [hmid, star_eigenvectorUnitary_mul_exp_mul_eigenvectorUnitary hH,
    star_eigenvectorUnitary_mul_exp_mul_eigenvectorUnitary hH,
    mul_assoc, diagonal_mul, mul_diagonal]
  have he : Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) *
      Complex.exp (-(Complex.I * (t : ℂ)) * (hH.eigenvalues k : ℂ)) =
      Complex.exp (Complex.I * (((hH.eigenvalues j - hH.eigenvalues k) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) *
        ((star U * H' * U) j k *
          Complex.exp (-(Complex.I * (t : ℂ)) * (hH.eigenvalues k : ℂ)))
      = (Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ)) * (hH.eigenvalues k : ℂ))) *
          (star U * H' * U) j k := by ring
    _ = _ := by rw [he]

/-- **Exact eigenbasis matrix-element formula for the generator.** In the eigenbasis `U` of a
Hermitian matrix `H` with eigenvalues `λ`, entry `(j, k)` of `Uᴴ * generator γ H H' * U` is
`physFourier (filter γ) (λ j - λ k) * (Uᴴ * H' * U) j k`. -/
theorem star_eigenvectorUnitary_mul_generator_mul_eigenvectorUnitary_apply
    {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ} (hH : H.IsHermitian) (H' : Matrix n n ℂ)
    (j k : n) :
    (star (hH.eigenvectorUnitary : Matrix n n ℂ) * generator γ H H' *
      (hH.eigenvectorUnitary : Matrix n n ℂ)) j k =
      physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) *
        (star (hH.eigenvectorUnitary : Matrix n n ℂ) * H' *
          (hH.eigenvectorUnitary : Matrix n n ℂ)) j k := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let conjU : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    { toFun := fun X ↦ star U * X * U
      map_add' := fun X Y ↦ by simp [mul_add, add_mul]
      map_smul' := fun c X ↦ by simp
      cont := (continuous_const.mul continuous_id).mul continuous_const }
  let entryJK : Matrix n n ℂ →L[ℂ] ℂ :=
    (Matrix.entryLinearMap ℂ ℂ j k).toContinuousLinearMap.comp conjU
  have hcomm := entryJK.integral_comp_comm (integrable_generator_integrand hγ hH H')
  change entryJK (generator γ H H') = _
  rw [generator_def, ← hcomm, physFourier_def, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have h := star_eigenvectorUnitary_mul_exp_conj_mul_eigenvectorUnitary_apply hH H' t j k
  dsimp only
  rw [map_smul, smul_eq_mul]
  change filter γ t * (star U * (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) * U) j k = _
  rw [h]
  ring

/-- Off-diagonal and diagonal entries of the Loewner matrix of the widened band indicator match
the commutator of `physFourier (filter γ)` with the band indicator. -/
private theorem loewnerMatrix_indicator_apply_eq_of_isIsolatedBand
    {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ} (hH : H.IsHermitian) {a b : ℝ}
    (hgap : IsIsolatedBand H a b γ) (j k : n) :
    physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) *
        (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) : ℝ) : ℂ) -
      (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues j) : ℝ) : ℂ) *
        physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) =
      TauCeti.loewnerMatrix
        ((Set.Icc (a - γ / 2) (b + γ / 2)).indicator (1 : ℝ → ℝ))
        hH.eigenvalues j k := by
  set f : ℝ → ℝ := (Set.Icc (a - γ / 2) (b + γ / 2)).indicator (1 : ℝ → ℝ)
  have hf_eq (i : n) : f (hH.eigenvalues i) =
      (Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues i) := by
    have hiff : hH.eigenvalues i ∈ Set.Icc a b ↔
        hH.eigenvalues i ∈ Set.Icc (a - γ / 2) (b + γ / 2) := by
      rcases hgap _ (hH.eigenvalues_mem_spectrum_real i) with hm | hle | hge
      · exact iff_of_true hm ⟨by linarith [hm.1, hγ], by linarith [hm.2, hγ]⟩
      · exact iff_of_false (fun h ↦ by linarith [h.1, hγ]) (fun h ↦ by linarith [h.1, hγ])
      · exact iff_of_false (fun h ↦ by linarith [h.2, hγ]) (fun h ↦ by linarith [h.2, hγ])
    by_cases hm : hH.eigenvalues i ∈ Set.Icc a b
    · simp [f, hm, hiff.1 hm]
    · simp [f, hm, hiff.not.1 hm]
  have hder (i : n) : deriv f (hH.eigenvalues i) = 0 :=
    (hasDerivAt_indicator_of_isIsolatedBand hγ hgap (hH.eigenvalues_mem_spectrum_real i)).deriv
  have hsame (hj : hH.eigenvalues j ∈ Set.Icc a b ↔ hH.eigenvalues k ∈ Set.Icc a b) :
      dslope f (hH.eigenvalues j) (hH.eigenvalues k) = 0 := by
    rcases eq_or_ne (hH.eigenvalues k) (hH.eigenvalues j) with h | h
    · rw [h, dslope_same, hder j]
    · rw [dslope_of_ne _ h, slope_def_field, hf_eq j, hf_eq k]
      by_cases hm : hH.eigenvalues j ∈ Set.Icc a b
      · simp [hm, hj.1 hm]
      · simp [hm, hj.not.1 hm]
  have hdiff (hsep : γ ≤ |hH.eigenvalues j - hH.eigenvalues k|)
      (hne : hH.eigenvalues k ≠ hH.eigenvalues j) :
      physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) *
          (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) : ℝ) : ℂ) -
        (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues j) : ℝ) : ℂ) *
          physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) =
        ((dslope f (hH.eigenvalues j) (hH.eigenvalues k) : ℝ) : ℂ) := by
    have h1 : (hH.eigenvalues j - hH.eigenvalues k : ℂ) ≠ 0 :=
      sub_ne_zero.2 (Complex.ofReal_injective.ne hne.symm)
    have h2 : (hH.eigenvalues k - hH.eigenvalues j : ℂ) ≠ 0 :=
      sub_ne_zero.2 (Complex.ofReal_injective.ne hne)
    rw [physFourier_filter hγ hsep, dslope_of_ne _ hne, slope_def_field, hf_eq j, hf_eq k]
    push_cast; field_simp [h1, h2]; ring
  rw [TauCeti.loewnerMatrix_apply]
  by_cases hj : hH.eigenvalues j ∈ Set.Icc a b <;> by_cases hk : hH.eigenvalues k ∈ Set.Icc a b
  · simp [hj, hk, hsame (iff_of_true hj hk)]
  · exact hdiff (abs_sub_ge_of_isIsolatedBand hgap (hH.eigenvalues_mem_spectrum_real k) hj hk)
      (fun h ↦ hk (h ▸ hj))
  · have hsep : γ ≤ |hH.eigenvalues j - hH.eigenvalues k| := by
      rw [abs_sub_comm]
      exact abs_sub_ge_of_isIsolatedBand hgap (hH.eigenvalues_mem_spectrum_real j) hk hj
    exact hdiff hsep (fun h ↦ hj (h ▸ hk))
  · simp [hj, hk, hsame (iff_of_false hj hk)]

/-- **Commutator identity.** For an isolated band with gap `γ > 0`, `[generator γ H H', P]` equals
the Daleckii–Krein derivative matrix `U (L ⊙ (Uᴴ H' U)) Uᴴ` of `P`. -/
theorem generator_mul_bandProjector_sub_bandProjector_mul_generator
    {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ} (hH : H.IsHermitian) (H' : Matrix n n ℂ)
    {a b : ℝ} (hgap : IsIsolatedBand H a b γ) :
    generator γ H H' * bandProjector H a b - bandProjector H a b * generator γ H H' =
      (hH.eigenvectorUnitary : Matrix n n ℂ) *
        (TauCeti.loewnerMatrix
          ((Set.Icc (a - γ / 2) (b + γ / 2)).indicator (1 : ℝ → ℝ))
          hH.eigenvalues ⊙
          (star (hH.eigenvectorUnitary : Matrix n n ℂ) * H' *
            (hH.eigenvectorUnitary : Matrix n n ℂ))) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  set d := hH.eigenvalues
  set f : ℝ → ℝ := (Set.Icc (a - γ / 2) (b + γ / 2)).indicator (1 : ℝ → ℝ)
  have hU1 : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.property
  have hU2 : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property
  have hcong : ∀ X Y : Matrix n n ℂ, star U * X * U = star U * Y * U → X = Y := by
    intro X Y h
    calc X = U * (star U * X * U) * star U := by
          simp only [mul_assoc, hU1, mul_one, ← mul_assoc U (star U), one_mul]
      _ = U * (star U * Y * U) * star U := by rw [h]
      _ = Y := by
          simp only [mul_assoc, hU1, mul_one, ← mul_assoc U (star U), one_mul]
  refine hcong _ _ ?_
  have hrhs : star U * (U * (TauCeti.loewnerMatrix f d ⊙ (star U * H' * U)) * star U) * U =
      TauCeti.loewnerMatrix f d ⊙ (star U * H' * U) := by
    simp only [mul_assoc, hU2, mul_one, ← mul_assoc (star U) U, one_mul]
  have hP := star_eigenvectorUnitary_mul_bandProjector_mul_eigenvectorUnitary hH a b
  have hlhs : star U * (generator γ H H' * bandProjector H a b -
        bandProjector H a b * generator γ H H') * U =
      (star U * generator γ H H' * U) * (star U * bandProjector H a b * U) -
        (star U * bandProjector H a b * U) * (star U * generator γ H H' * U) := by
    simp only [mul_sub, sub_mul, mul_assoc, ← mul_assoc U (star U), hU1, one_mul]
  rw [hrhs, hlhs, hP]
  ext j k
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, hadamard_apply,
    star_eigenvectorUnitary_mul_generator_mul_eigenvectorUnitary_apply hγ hH H' j k,
    ← loewnerMatrix_indicator_apply_eq_of_isIsolatedBand hγ hH hgap j k]
  ring

/-- **Exact projector derivative identity (`P' = [A, P]`).** Along a `C¹` Hermitian path on `[0, 1]`
with an isolated band of gap `γ > 0`, the derivative of the band projector equals the commutator
`[generator γ (H s) (H' s), bandProjector (H s) (a s) (b s)]`. -/
theorem hasDerivWithinAt_bandProjector_eq_commutator
    {H : ℝ → Matrix n n ℂ} {H' : Matrix n n ℂ} {a b : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hacont : ContinuousOn a (Set.Icc 0 1))
    (hbcont : ContinuousOn b (Set.Icc 0 1))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsIsolatedBand (H s) (a s) (b s) γ)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1)
    (hH' : HasDerivWithinAt H H' (Set.Icc 0 1) s₀) :
    HasDerivWithinAt (fun s ↦ bandProjector (H s) (a s) (b s))
      (generator γ (H s₀) H' * bandProjector (H s₀) (a s₀) (b s₀) -
        bandProjector (H s₀) (a s₀) (b s₀) * generator γ (H s₀) H')
      (Set.Icc 0 1) s₀ := by
  rw [generator_mul_bandProjector_sub_bandProjector_mul_generator hγ (hH s₀ hs₀) H' (hgap s₀ hs₀)]
  exact hasDerivWithinAt_bandProjector hγ hH hHcont hacont hbcont hgap hs₀ hH'

/-! ### The ordered-unitary spectral flow and exact band transport -/

/-- The spectral-flow generator clamped continuously to `[0, 1]`, allowing direct application of
`TauCeti.dysonSeriesLeft`. -/
def clampedGenerator (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  generator γ (H (Set.projIcc 0 1 zero_le_one s)) (H' (Set.projIcc 0 1 zero_le_one s))

/-- The exact finite-volume spectral-flow unitary `U_s` solving `U' = A_s U`, `U_0 = 1` on `[0, 1]`,
constructed via `TauCeti.dysonSeriesLeft`. -/
def unitaryFlow (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  TauCeti.dysonSeriesLeft (clampedGenerator γ H H') s

/-- The two-parameter spectral-flow propagator `U(s, t) = U_s * U_tᴴ` transporting the band from
parameter `t` to parameter `s`. -/
def propagator (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s t : ℝ) : Matrix n n ℂ :=
  unitaryFlow γ H H' s * star (unitaryFlow γ H H' t)

theorem clampedGenerator_of_mem {γ : ℝ} {H H' : ℝ → Matrix n n ℂ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    clampedGenerator γ H H' s = generator γ (H s) (H' s) := by
  simp [clampedGenerator, Set.projIcc_of_mem zero_le_one hs]

theorem continuous_clampedGenerator {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1)) :
    Continuous (clampedGenerator γ H H') := by
  have hc := continuousOn_generator hγ isCompact_Icc hH hHcont hH'cont
  exact (continuousOn_iff_continuous_domRestrict.1 hc).comp continuous_projIcc

theorem star_clampedGenerator {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian) (s : ℝ) :
    star (clampedGenerator γ H H' s) = -clampedGenerator γ H H' s :=
  star_generator hγ (hH _ (Set.projIcc 0 1 zero_le_one s).property)
    (hH' _ (Set.projIcc 0 1 zero_le_one s).property)

@[simp]
theorem unitaryFlow_zero (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) :
    unitaryFlow γ H H' 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero _

/-- The spectral-flow operator is unitary at every parameter `s`. -/
theorem unitaryFlow_mem_unitary {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1)) (s : ℝ) :
    unitaryFlow γ H H' s ∈ unitary (Matrix n n ℂ) :=
  TauCeti.dysonSeriesLeft_mem_unitary (continuous_clampedGenerator hγ hH hHcont hH'cont)
    (star_clampedGenerator hγ hH hH') s

/-- The spectral-flow unitary satisfies `U' s = generator γ (H s) (H' s) * U s` for `s ∈ [0, 1]`. -/
theorem hasDerivAt_unitaryFlow {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (unitaryFlow γ H H') (generator γ (H s) (H' s) * unitaryFlow γ H H' s) s := by
  have h := TauCeti.hasDerivAt_dysonSeriesLeft
    (continuous_clampedGenerator hγ hH hHcont hH'cont) s
  rwa [clampedGenerator_of_mem hs] at h

/-- Equivalent Hermitian-generator ODE: `U' s = i • hermitianGenerator γ (H s) (H' s) * U s`. -/
theorem hasDerivAt_unitaryFlow_hermitian {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (unitaryFlow γ H H')
      (Complex.I • hermitianGenerator γ (H s) (H' s) * unitaryFlow γ H H' s) s := by
  rw [I_smul_hermitianGenerator]
  exact hasDerivAt_unitaryFlow hγ hH hHcont hH'cont hs

/-- Uniqueness of the solution to `V' = A V`, `V 0 = 1` on `[0, 1]`. -/
theorem eq_unitaryFlow_of_hasDerivWithinAt {γ : ℝ} (hγ : 0 < γ) {H H' V : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (hV0 : V 0 = 1)
    (hVd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt V (generator γ (H s) (H' s) * V s) (Set.Icc 0 1) s)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    V s = unitaryFlow γ H H' s := by
  have hcA := continuous_clampedGenerator hγ hH hHcont hH'cont
  -- Work with `W t = dysonSeries (-clampedGenerator) t * V t`, whose derivative on `[0, 1]` is `0`.
  set W : ℝ → Matrix n n ℂ := fun t ↦ TauCeti.dysonSeries (-clampedGenerator γ H H') t * V t
  have hWd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt W 0 (Set.Icc 0 1) t := by
    have h1 := (TauCeti.hasDerivAt_dysonSeries hcA.neg t).hasDerivWithinAt (s := Set.Icc 0 1)
    have h2 := hVd t ht
    refine (h1.mul h2).congr_deriv ?_
    simp only [Pi.neg_apply, clampedGenerator_of_mem ht, mul_neg, neg_mul, mul_assoc,
      neg_add_cancel]
  have hconst : W s = W 0 :=
    Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 1)
      (fun t ht ↦ (hWd t ht).differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hWd t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        simp)
      hs (Set.left_mem_Icc.2 zero_le_one)
  simp only [W, TauCeti.dysonSeries_zero, one_mul, hV0] at hconst
  calc V s = 1 * V s := (one_mul _).symm
    _ = (unitaryFlow γ H H' s * TauCeti.dysonSeries (-clampedGenerator γ H H') s) * V s := by
        rw [unitaryFlow, TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hcA s]
    _ = unitaryFlow γ H H' s * (TauCeti.dysonSeries (-clampedGenerator γ H H') s * V s) :=
        mul_assoc _ _ _
    _ = unitaryFlow γ H H' s := by rw [hconst, mul_one]

/-- **Exact finite-volume band transport.** Along a `C¹` Hermitian path on `[0, 1]` with uniform
spectral gap `γ > 0`, the unitary `unitaryFlow γ H H' s` conjugates the initial band projector
`P 0` exactly onto `P s`. -/
theorem unitaryFlow_mul_bandProjector_zero_mul_star {γ : ℝ} (hγ : 0 < γ)
    {H H' : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (hHd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hacont : ContinuousOn a (Set.Icc 0 1)) (hbcont : ContinuousOn b (Set.Icc 0 1))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsIsolatedBand (H s) (a s) (b s) γ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    unitaryFlow γ H H' s * bandProjector (H 0) (a 0) (b 0) * star (unitaryFlow γ H H' s) =
      bandProjector (H s) (a s) (b s) := by
  let U := unitaryFlow γ H H'
  let P := fun t ↦ bandProjector (H t) (a t) (b t)
  have hUmem := unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont
  -- Differentiate `F t = star (U t) * P t * U t` on `[0, 1]`.
  let F := fun t ↦ star (U t) * P t * U t
  have hFd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt F 0 (Set.Icc 0 1) t := by
    have hUd := (hasDerivAt_unitaryFlow hγ hH hHcont hH'cont ht).hasDerivWithinAt
      (s := Set.Icc 0 1)
    have hUstard : HasDerivWithinAt (fun u ↦ star (U u))
        (-(star (U t) * generator γ (H t) (H' t))) (Set.Icc 0 1) t := by
      refine hUd.star.congr_deriv ?_
      rw [star_mul, star_generator hγ (hH t ht) (hH' t ht), mul_neg]
    have hPd := hasDerivWithinAt_bandProjector_eq_commutator hγ hH hHcont hacont hbcont hgap ht
      (hHd t ht)
    exact ((hUstard.mul hPd).mul hUd).congr_deriv (by
      simp only [Pi.mul_apply, U, mul_assoc]
      noncomm_ring)
  have hconst : F s = F 0 :=
    Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 1)
      (fun t ht ↦ (hFd t ht).differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hFd t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        simp)
      hs (Set.left_mem_Icc.2 zero_le_one)
  simp only [F, U, unitaryFlow_zero, star_one, one_mul, mul_one] at hconst
  have hUU : U s * star (U s) = 1 := Unitary.mul_star_self_of_mem (hUmem s)
  calc U s * P 0 * star (U s)
      = U s * (star (U s) * P s * U s) * star (U s) := by rw [hconst]
    _ = (U s * star (U s)) * P s * (U s * star (U s)) := by simp only [mul_assoc]
    _ = P s := by rw [hUU, one_mul, mul_one]

/-! ### Two-parameter propagator, path composition, rank, and window independence -/

@[simp]
theorem propagator_self {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1)) (s : ℝ) :
    propagator γ H H' s s = 1 :=
  Unitary.mul_star_self_of_mem (unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont s)

@[simp]
theorem propagator_zero (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s : ℝ) :
    propagator γ H H' s 0 = unitaryFlow γ H H' s := by
  simp [propagator]

theorem propagator_mem_unitary {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1)) (s t : ℝ) :
    propagator γ H H' s t ∈ unitary (Matrix n n ℂ) :=
  mul_mem (unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont s)
    (Unitary.star_mem (unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont t))

/-- Path composition for the two-parameter spectral-flow propagator:
`U(s₂, s₁) * U(s₁, s₀) = U(s₂, s₀)`. -/
theorem propagator_mul_propagator {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (s₂ s₁ s₀ : ℝ) :
    propagator γ H H' s₂ s₁ * propagator γ H H' s₁ s₀ = propagator γ H H' s₂ s₀ := by
  have hU1 := Unitary.star_mul_self_of_mem (unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont s₁)
  simp only [propagator]
  calc unitaryFlow γ H H' s₂ * star (unitaryFlow γ H H' s₁) *
        (unitaryFlow γ H H' s₁ * star (unitaryFlow γ H H' s₀))
      = unitaryFlow γ H H' s₂ * (star (unitaryFlow γ H H' s₁) * unitaryFlow γ H H' s₁) *
          star (unitaryFlow γ H H' s₀) := by simp only [mul_assoc]
    _ = unitaryFlow γ H H' s₂ * star (unitaryFlow γ H H' s₀) := by rw [hU1, mul_one]

/-- The two-parameter propagator transports the band projector from `s₀` to `s₁`. -/
theorem propagator_mul_bandProjector_mul_star {γ : ℝ} (hγ : 0 < γ)
    {H H' : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (hHd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hacont : ContinuousOn a (Set.Icc 0 1)) (hbcont : ContinuousOn b (Set.Icc 0 1))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsIsolatedBand (H s) (a s) (b s) γ)
    {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) :
    propagator γ H H' s₁ s₀ * bandProjector (H s₀) (a s₀) (b s₀) *
      star (propagator γ H H' s₁ s₀) = bandProjector (H s₁) (a s₁) (b s₁) := by
  have h0 := unitaryFlow_mul_bandProjector_zero_mul_star hγ hH hH' hHcont hH'cont hHd hacont hbcont
    hgap hs₀
  have h1 := unitaryFlow_mul_bandProjector_zero_mul_star hγ hH hH' hHcont hH'cont hHd hacont hbcont
    hgap hs₁
  have hstar : star (unitaryFlow γ H H' s₀) * unitaryFlow γ H H' s₀ = 1 :=
    Unitary.star_mul_self_of_mem (unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont s₀)
  rw [← h0, ← h1, propagator, star_mul, star_star]
  simp only [mul_assoc, ← mul_assoc (star (unitaryFlow γ H H' s₀)) (unitaryFlow γ H H' s₀),
    hstar, one_mul]

/-- The propagator from `s₀` to `s₀ + t` equals the left Dyson series of the shifted clamped
generator. -/
theorem propagator_add_eq_dysonSeriesLeft {γ : ℝ} (hγ : 0 < γ)
    {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (s₀ t : ℝ) :
    propagator γ H H' (s₀ + t) s₀ =
      TauCeti.dysonSeriesLeft (fun u ↦ clampedGenerator γ H H' (s₀ + u)) t := by
  have hcA := continuous_clampedGenerator hγ hH hHcont hH'cont
  rw [propagator, unitaryFlow, unitaryFlow, TauCeti.star_dysonSeriesLeft hcA,
    show (fun s ↦ star (clampedGenerator γ H H' s)) = -clampedGenerator γ H H' from
      funext (star_clampedGenerator hγ hH hH'),
    TauCeti.dysonSeriesLeft_comp_const_add hcA s₀ t]

/-- **Rank preservation.** Every band projector along the gapped path has the same matrix rank as
at `s = 0`. -/
theorem rank_bandProjector_eq {γ : ℝ} (hγ : 0 < γ)
    {H H' : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (hHd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hacont : ContinuousOn a (Set.Icc 0 1)) (hbcont : ContinuousOn b (Set.Icc 0 1))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsIsolatedBand (H s) (a s) (b s) γ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (bandProjector (H s) (a s) (b s)).rank = (bandProjector (H 0) (a 0) (b 0)).rank := by
  have htr := unitaryFlow_mul_bandProjector_zero_mul_star hγ hH hH' hHcont hH'cont hHd hacont hbcont
    hgap hs
  have hu := unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont s
  have hU1 := Unitary.star_mul_self_of_mem hu
  rw [← htr]
  refine le_antisymm ?_ ?_
  · calc (unitaryFlow γ H H' s * bandProjector (H 0) (a 0) (b 0) *
          star (unitaryFlow γ H H' s)).rank
        ≤ (unitaryFlow γ H H' s * bandProjector (H 0) (a 0) (b 0)).rank :=
          Matrix.rank_mul_le_left _ _
      _ ≤ (bandProjector (H 0) (a 0) (b 0)).rank := Matrix.rank_mul_le_right _ _
  · have hback : bandProjector (H 0) (a 0) (b 0) =
        star (unitaryFlow γ H H' s) *
          (unitaryFlow γ H H' s * bandProjector (H 0) (a 0) (b 0) *
            star (unitaryFlow γ H H' s)) *
          unitaryFlow γ H H' s := by
      rw [← mul_assoc (star (unitaryFlow γ H H' s)), ← mul_assoc (star (unitaryFlow γ H H' s)),
        hU1, one_mul, mul_assoc, hU1, mul_one]
    calc (bandProjector (H 0) (a 0) (b 0)).rank
        = (star (unitaryFlow γ H H' s) *
            (unitaryFlow γ H H' s * bandProjector (H 0) (a 0) (b 0) *
              star (unitaryFlow γ H H' s)) *
            unitaryFlow γ H H' s).rank := congrArg Matrix.rank hback
      _ ≤ (star (unitaryFlow γ H H' s) *
            (unitaryFlow γ H H' s * bandProjector (H 0) (a 0) (b 0) *
              star (unitaryFlow γ H H' s))).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (unitaryFlow γ H H' s * bandProjector (H 0) (a 0) (b 0) *
            star (unitaryFlow γ H H' s)).rank := Matrix.rank_mul_le_right _ _

/-- **Trace preservation.** Every band projector along the gapped path has the same trace as at
`s = 0`. -/
theorem trace_bandProjector_eq {γ : ℝ} (hγ : 0 < γ)
    {H H' : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (hHd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hacont : ContinuousOn a (Set.Icc 0 1)) (hbcont : ContinuousOn b (Set.Icc 0 1))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsIsolatedBand (H s) (a s) (b s) γ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (bandProjector (H s) (a s) (b s)).trace = (bandProjector (H 0) (a 0) (b 0)).trace := by
  have htr := unitaryFlow_mul_bandProjector_zero_mul_star hγ hH hH' hHcont hH'cont hHd hacont hbcont
    hgap hs
  have hu := Unitary.star_mul_self_of_mem (unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont s)
  rw [← htr, Matrix.trace_mul_comm, ← mul_assoc, hu, one_mul]

/-- **Eigenvalue multiplicity preservation.** The number of eigenvalues of `H s` in `[a s, b s]`,
counted with multiplicity, is constant along `[0, 1]`. -/
theorem card_eigenvalues_mem_Icc_eq {γ : ℝ} (hγ : 0 < γ)
    {H H' : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (hHd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hacont : ContinuousOn a (Set.Icc 0 1)) (hbcont : ContinuousOn b (Set.Icc 0 1))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsIsolatedBand (H s) (a s) (b s) γ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (Finset.univ.filter fun i : n ↦ (hH s hs).eigenvalues i ∈ Set.Icc (a s) (b s)).card =
      (Finset.univ.filter fun i : n ↦
        (hH 0 (Set.left_mem_Icc.2 zero_le_one)).eigenvalues i ∈ Set.Icc (a 0) (b 0)).card := by
  have htrace_band (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (bandProjector (H t) (a t) (b t)).trace =
        ((Finset.univ.filter fun i : n ↦
          (hH t ht).eigenvalues i ∈ Set.Icc (a t) (b t)).card : ℂ) := by
    have hU := Unitary.mul_star_self_of_mem (hH t ht).eigenvectorUnitary.property
    have h := congrArg Matrix.trace
      (star_eigenvectorUnitary_mul_bandProjector_mul_eigenvectorUnitary (hH t ht) (a t) (b t))
    rw [Matrix.trace_mul_comm, ← mul_assoc, hU, one_mul, Matrix.trace_diagonal] at h
    rw [h, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (hH t ht).eigenvalues i ∈ Set.Icc (a t) (b t) <;> simp [hi]
  have h := trace_bandProjector_eq hγ hH hH' hHcont hH'cont hHd hacont hbcont hgap hs
  rw [htrace_band s hs, htrace_band 0 (Set.left_mem_Icc.2 zero_le_one)] at h
  exact_mod_cast h

/-- **Window-endpoint independence.** Two pairs of continuous isolated-band endpoints that pick out
the same band projector at `s = 0` pick out the same band projector at every `s ∈ [0, 1]`. -/
theorem bandProjector_eq_of_eq_zero {γ : ℝ} (hγ : 0 < γ)
    {H H' : ℝ → Matrix n n ℂ} {a b a' b' : ℝ → ℝ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (hHd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hacont : ContinuousOn a (Set.Icc 0 1)) (hbcont : ContinuousOn b (Set.Icc 0 1))
    (ha'cont : ContinuousOn a' (Set.Icc 0 1)) (hb'cont : ContinuousOn b' (Set.Icc 0 1))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsIsolatedBand (H s) (a s) (b s) γ)
    (hgap' : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsIsolatedBand (H s) (a' s) (b' s) γ)
    (h0 : bandProjector (H 0) (a' 0) (b' 0) = bandProjector (H 0) (a 0) (b 0))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    bandProjector (H s) (a' s) (b' s) = bandProjector (H s) (a s) (b s) := by
  rw [← unitaryFlow_mul_bandProjector_zero_mul_star hγ hH hH' hHcont hH'cont hHd ha'cont hb'cont
      hgap' hs,
    ← unitaryFlow_mul_bandProjector_zero_mul_star hγ hH hH' hHcont hH'cont hHd hacont hbcont
      hgap hs,
    h0]

/-! ### Explicit two-level sign check -/

section TwoLevelCheck

/-- The two-level test Hamiltonian `H₂ s = [[0, s], [s, 1]]`. -/
def twoLevelH (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (s : ℂ); (s : ℂ), 1]

/-- The derivative `H₂' = [[0, 1], [1, 0]]` of `twoLevelH`. -/
def twoLevelH' : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

theorem isHermitian_twoLevelH (s : ℝ) : (twoLevelH s).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoLevelH, Matrix.conjTranspose_apply]

theorem isHermitian_twoLevelH' : twoLevelH'.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoLevelH', Matrix.conjTranspose_apply]

/-- At `s = 0` with gap parameter `γ = 1 / 2`, the anti-Hermitian generator for `twoLevelH` is
`!![0, 1; -1, 0]`. -/
theorem generator_twoLevel_zero :
    generator (1 / 2) (twoLevelH 0) twoLevelH' = !![0, 1; -1, 0] := by
  have hkern (t : ℝ) :
      NormedSpace.exp ((Complex.I * (t : ℂ)) • twoLevelH 0) * twoLevelH' *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • twoLevelH 0) =
      !![0, Complex.exp (Complex.I * (((-1 : ℝ) * t : ℝ) : ℂ));
         Complex.exp (Complex.I * ((1 * t : ℝ) : ℂ)), 0] := by
    have h1 : (Complex.I * (t : ℂ)) • twoLevelH 0 = diagonal ![0, Complex.I * (t : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [twoLevelH]
    have h2 : (-(Complex.I * (t : ℂ))) • twoLevelH 0 = diagonal ![0, -(Complex.I * (t : ℂ))] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [twoLevelH]
    rw [h1, h2, Matrix.exp_diagonal, Matrix.exp_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twoLevelH', Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_eq_exp_ℂ, mul_comm]
  have hint := integrable_generator_integrand (by norm_num : (0 : ℝ) < 1 / 2)
    (isHermitian_twoLevelH 0) twoLevelH'
  ext i j
  let ev : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ :=
    (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have hcomm := ev.integral_comp_comm hint
  change ev (generator (1 / 2) (twoLevelH 0) twoLevelH') = !![0, 1; -1, 0] i j
  have hcongr : ∫ t : ℝ, ev (filter (1 / 2) t •
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • twoLevelH 0) * twoLevelH' *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • twoLevelH 0))) =
      ∫ t : ℝ, filter (1 / 2) t *
        !![0, Complex.exp (Complex.I * (((-1 : ℝ) * t : ℝ) : ℂ));
           Complex.exp (Complex.I * ((1 * t : ℝ) : ℂ)), 0] i j :=
    integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [map_smul, smul_eq_mul, hkern t]; rfl)
  rw [generator_def, ← hcomm, hcongr]
  fin_cases i <;> fin_cases j
  · simp
  · simpa [physFourier_def, mul_comm] using
      physFourier_filter (γ := 1 / 2) (ω := -1) (by norm_num) (by norm_num)
  · simpa [physFourier_def, mul_comm] using
      physFourier_filter (γ := 1 / 2) (ω := 1) (by norm_num) (by norm_num)
  · simp

/-- At `s = 0`, the commutator `[A, P₀]` for `P₀ = !![1, 0; 0, 0]` equals `!![0, -1; -1, 0]`,
matching `P'(0)` (while the opposite-sign Hermitian convention `D = i A`, `U' = i D U` yields
`!![0, 1; 1, 0]`, its negative). -/
theorem commutator_generator_bandProjector_twoLevel_zero :
    let P₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let A := generator (1 / 2) (twoLevelH 0) twoLevelH'
    A * P₀ - P₀ * A = !![0, -1; -1, 0] := by
  dsimp only
  rw [generator_twoLevel_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For the two-level test model at `s = 0`, `D = i • A` is Hermitian, and `[i • D, P₀]` has the
opposite sign `!![0, 1; 1, 0]`. -/
theorem commutator_I_smul_D_bandProjector_twoLevel_zero :
    let P₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let D := Complex.I • generator (1 / 2) (twoLevelH 0) twoLevelH'
    D.IsHermitian ∧ (Complex.I • D) * P₀ - P₀ * (Complex.I • D) = !![0, 1; 1, 0] := by
  dsimp only
  rw [generator_twoLevel_zero]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp

end TwoLevelCheck

end TauCeti.QuantumSpin.SpectralFlow
