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
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.CStarAlgebra.Action.Inner
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Exponential.Spectrum
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.ODE.Gronwall.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.MeasureTheory.Integral.Bochner.Matrix
import TauCeti.MeasureTheory.Integral.Bochner.Star

/-!
# Exact finite-volume spectral flow and band transport

For a path `s ↦ H s` of finite-dimensional Hermitian matrices on a set `S ⊆ ℝ` with a uniform
spectral gap `γ > 0` separating the eigenvalues in a continuously moving window `[a s, b s]` from
the rest of the spectrum (`Matrix.IsIsolatedBand`), this file constructs:

* the spectral-band projector `H.bandProjector a b = cfc (Icc a b).indicator 1 H`, proves it
  locally agrees with the projector of a fixed widened window `[a s₀ - γ / 2, b s₀ + γ / 2]` and
  is invariant under replacing the window by any other capturing the same spectral points, and
  proves its differentiability via the entrywise Daleckii–Krein formula
  (`hasDerivWithinAt_bandProjector`);
* the Bochner-integral generator
  `generator γ H H' = ∫ t, filter γ t • (exp (i t H) * H' * exp (-i t H))`
  (which is anti-Hermitian when `0 < γ` and both `H` and `H'` are Hermitian) and its counterpart
  `hermitianGenerator γ H H' = -i • generator γ H H'` (Hermitian under the same hypotheses, with
  `generator = i • hermitianGenerator`), proves linearity in `H'`, the exact eigenbasis
  matrix-element formula, and the commutator identity `P' = [A, P]`
  (`hasDerivWithinAt_bandProjector_eq_commutator`);
* the ordered flow `unitaryFlow γ H H'` solving `U' = A U`, `U 0 = 1` on `[0, 1]` via
  `TauCeti.dysonSeriesLeft` (unitary when `0 < γ` and `H`, `H'` are Hermitian on `[0, 1]`),
  proving uniqueness, unitarity, exact band transport `U s * P 0 * U sᴴ = P s`, path composition
  through the two-parameter `propagator`, and continuity-only preservation of eigenvalue count,
  trace, rank, and window-endpoint agreement on any preconnected gapped domain.

No differentiable choice of individual eigenvectors is used, and no inverse of a zero-energy
Hamiltonian is taken. For the two-level model `twoLevelH s = !![0, s; s, 1]` at `s = 0` with
window `[-(1 / 4), 1 / 4]` and gap `γ = 1 / 2`, we compute the generator
(`generator_twoLevel_zero`),
the band projector `P₀ = (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4)`
(`bandProjector_twoLevelH_zero`), and verify its derivative directly
(`hasDerivAt_bandProjector_twoLevelH_zero`), confirming that `[A, P₀] = !![0, -1; -1, 0]` matches
`P'(0)` while the opposite-sign Hermitian convention `D = i • A`, `U' = i • D * U` yields its
negative `!![0, 1; 1, 0]` (`commutator_generator_bandProjector_twoLevel_zero`,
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

/-! ### Isolated spectral bands and band projectors -/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real spectrum of `H` is separated from the interval `[a, b]` by at least `γ`: every
eigenvalue lies in `[a, b]`, or is `≤ a - γ`, or is `≥ b + γ`. -/
def IsIsolatedBand (H : Matrix n n ℂ) (a b γ : ℝ) : Prop :=
  ∀ lam ∈ spectrum ℝ H, lam ∈ Set.Icc a b ∨ lam ≤ a - γ ∨ b + γ ≤ lam

theorem isIsolatedBand_def (H : Matrix n n ℂ) (a b γ : ℝ) :
    H.IsIsolatedBand a b γ ↔
      ∀ lam ∈ spectrum ℝ H, lam ∈ Set.Icc a b ∨ lam ≤ a - γ ∨ b + γ ≤ lam :=
  Iff.rfl

/-- For `a ≤ b`, `H.IsIsolatedBand a b γ` says every eigenvalue either lies in `[a, b]` or has
distance at least `γ` from `[a, b]`. -/
theorem isIsolatedBand_iff_infDist {H : Matrix n n ℂ} {a b γ : ℝ} (hab : a ≤ b) :
    H.IsIsolatedBand a b γ ↔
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
  · intro h lam hlam
    rcases h lam hlam with hmem | hd
    · exact Or.inl hmem
    · by_cases hmem : lam ∈ Set.Icc a b
      · exact Or.inl hmem
      · by_cases ha : lam < a
        · refine Or.inr (Or.inl ?_)
          have h1 := hd.trans (Metric.infDist_le_dist_of_mem (Set.left_mem_Icc.2 hab))
          rw [Real.dist_eq, abs_of_neg (by linarith)] at h1
          linarith
        · have hb : b < lam := by
            by_contra hnb
            exact hmem ⟨le_of_not_gt ha, le_of_not_gt hnb⟩
          refine Or.inr (Or.inr ?_)
          have h1 := hd.trans (Metric.infDist_le_dist_of_mem (Set.right_mem_Icc.2 hab))
          rw [Real.dist_eq, abs_of_pos (by linarith)] at h1
          linarith

/-- Any in-band eigenvalue and out-of-band eigenvalue are separated by at least `γ`. -/
theorem abs_sub_ge_of_isIsolatedBand {H : Matrix n n ℂ} {a b γ : ℝ}
    (h : H.IsIsolatedBand a b γ) {lam μ : ℝ}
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
    H.bandProjector a b = cfc ((Set.Icc a b).indicator (1 : ℝ → ℝ)) H :=
  (rfl)

/-- For Hermitian `H`, `H.bandProjector a b` is a star projection (Hermitian and idempotent). -/
theorem isStarProjection_bandProjector (H : Matrix n n ℂ) (a b : ℝ) :
    IsStarProjection (H.bandProjector a b) :=
  TauCeti.isStarProjection_cfc_indicator H (Set.Icc a b)

theorem isHermitian_bandProjector (H : Matrix n n ℂ) (a b : ℝ) :
    (H.bandProjector a b).IsHermitian :=
  (isStarProjection_bandProjector H a b).isSelfAdjoint.isHermitian

@[simp]
theorem bandProjector_mul_self (H : Matrix n n ℂ) (a b : ℝ) :
    H.bandProjector a b * H.bandProjector a b = H.bandProjector a b :=
  (isStarProjection_bandProjector H a b).isIdempotentElem

/-- Replacing the window `[a, b]` by any window `[a', b']` that captures the same spectral points
of `H` leaves `bandProjector` unchanged. -/
theorem bandProjector_congr_window {H : Matrix n n ℂ} {a b a' b' : ℝ}
    (h : ∀ lam ∈ spectrum ℝ H, lam ∈ Set.Icc a b ↔ lam ∈ Set.Icc a' b') :
    H.bandProjector a' b' = H.bandProjector a b := by
  refine cfc_congr fun lam hlam ↦ ?_
  by_cases hm : lam ∈ Set.Icc a b
  · simp [hm, (h lam hlam).1 hm]
  · simp [hm, (h lam hlam).not.1 hm]

namespace IsHermitian

/-- In the eigenbasis of a Hermitian matrix `H`, `H.bandProjector a b` is the diagonal indicator
of eigenvalues in `[a, b]`. -/
theorem star_eigenvectorUnitary_mul_bandProjector_mul_eigenvectorUnitary
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (a b : ℝ) :
    star (hH.eigenvectorUnitary : Matrix n n ℂ) * H.bandProjector a b *
        (hH.eigenvectorUnitary : Matrix n n ℂ) =
      diagonal fun i ↦ (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues i) : ℝ) : ℂ) := by
  let e := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hH.eigenvectorUnitary
  have h1 : star (hH.eigenvectorUnitary : Matrix n n ℂ) * H.bandProjector a b *
      (hH.eigenvectorUnitary : Matrix n n ℂ) = e.symm (H.bandProjector a b) := by
    rw [Unitary.conjStarAlgAut_symm_apply]
  rw [h1, bandProjector_def, hH.cfc_eq, Matrix.IsHermitian.cfc]
  have h2 : e.symm (e (diagonal (RCLike.ofReal ∘
      (Set.Icc a b).indicator (1 : ℝ → ℝ) ∘ hH.eigenvalues))) =
      diagonal (RCLike.ofReal ∘ (Set.Icc a b).indicator (1 : ℝ → ℝ) ∘ hH.eigenvalues) :=
    e.symm_apply_apply _
  simpa only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h2

/-- The trace of `H.bandProjector a b` equals the number of eigenvalues of `H` in `[a, b]`, counted
with multiplicity. -/
theorem trace_bandProjector_eq_card {H : Matrix n n ℂ} (hH : H.IsHermitian) (a b : ℝ) :
    (H.bandProjector a b).trace =
      ((Finset.univ.filter fun i : n ↦ hH.eigenvalues i ∈ Set.Icc a b).card : ℂ) := by
  rw [bandProjector_def, hH.trace_cfc, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : hH.eigenvalues i ∈ Set.Icc a b <;> simp [hi]

/-- The rank of `H.bandProjector a b` equals the number of eigenvalues of `H` in `[a, b]`, counted
with multiplicity. -/
theorem rank_bandProjector_eq_card {H : Matrix n n ℂ} (hH : H.IsHermitian) (a b : ℝ) :
    (H.bandProjector a b).rank =
      (Finset.univ.filter fun i : n ↦ hH.eigenvalues i ∈ Set.Icc a b).card := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let D : Matrix n n ℂ :=
    diagonal fun i ↦ (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues i) : ℝ) : ℂ)
  have hU1 : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.property
  have hU2 : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property
  have hfact : H.bandProjector a b = U * D * star U := by
    rw [bandProjector_def, hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [D, U, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
  rw [hfact, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hU1),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hU2),
    Matrix.rank_diagonal]
  rw [Fintype.card_subtype]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  by_cases hi : hH.eigenvalues i ∈ Set.Icc a b <;> simp [hi]

end IsHermitian

end Matrix

namespace TauCeti.QuantumSpin.SpectralFlow

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Local window stability and differentiability of band projectors -/

/-- Locally near any `s₀ ∈ S`, the moving-window band projector agrees with the projector of the
fixed slightly widened window `[a s₀ - γ / 2, b s₀ + γ / 2]`. -/
private theorem bandProjector_eventuallyEq_fixed {H : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ}
    {S : Set ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ : ℝ} (hacont : ContinuousWithinAt a S s₀) (hbcont : ContinuousWithinAt b S s₀) :
    ∀ᶠ s in 𝓝[S] s₀,
      (H s).bandProjector (a s) (b s) =
        cfc ((Set.Icc (a s₀ - γ / 2) (b s₀ + γ / 2)).indicator (1 : ℝ → ℝ)) (H s) := by
  have ha_ev : ∀ᶠ s in 𝓝[S] s₀, |a s - a s₀| < γ / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using
      hacont.tendsto.eventually (Metric.ball_mem_nhds (a s₀) (by linarith : 0 < γ / 2))
  have hb_ev : ∀ᶠ s in 𝓝[S] s₀, |b s - b s₀| < γ / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq] using
      hbcont.tendsto.eventually (Metric.ball_mem_nhds (b s₀) (by linarith : 0 < γ / 2))
  filter_upwards [self_mem_nhdsWithin, ha_ev, hb_ev] with s hs ha hb
  rw [← Matrix.bandProjector_def]
  refine (Matrix.bandProjector_congr_window fun lam hlam ↦ ?_).symm
  rw [abs_lt] at ha hb
  rcases hgap s hs lam hlam with hmem | hle | hge
  · exact iff_of_true hmem ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · exact iff_of_false (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.1])
  · exact iff_of_false (fun h ↦ by linarith [h.2]) (fun h ↦ by linarith [h.2])

/-- The indicator of `[a - γ / 2, b + γ / 2]` is locally constant near every point of an
isolated band's spectrum, hence has derivative `0` there. -/
private theorem hasDerivAt_indicator_of_isIsolatedBand {H : Matrix n n ℂ} {a b γ : ℝ}
    (hγ : 0 < γ) (hgap : H.IsIsolatedBand a b γ) {x : ℝ} (hx : x ∈ spectrum ℝ H) :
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
    {a b : ℝ → ℝ} {S : Set ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ : ℝ} (hs₀ : s₀ ∈ S)
    (hacont : ContinuousWithinAt a S s₀) (hbcont : ContinuousWithinAt b S s₀)
    (hH' : HasDerivWithinAt H H' S s₀) :
    HasDerivWithinAt (fun s ↦ (H s).bandProjector (a s) (b s))
      (((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ) *
        (TauCeti.loewnerMatrix
          ((Set.Icc (a s₀ - γ / 2) (b s₀ + γ / 2)).indicator (1 : ℝ → ℝ))
          (hH s₀ hs₀).eigenvalues ⊙
          (star ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ) * H' *
            ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ))) *
        star ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ))
      S s₀ := by
  have hev := bandProjector_eventuallyEq_fixed hγ hgap hacont hbcont
  have hfixed : HasDerivWithinAt
      (fun s ↦ cfc ((Set.Icc (a s₀ - γ / 2) (b s₀ + γ / 2)).indicator (1 : ℝ → ℝ)) (H s))
      (((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ) *
        (TauCeti.loewnerMatrix
          ((Set.Icc (a s₀ - γ / 2) (b s₀ + γ / 2)).indicator (1 : ℝ → ℝ))
          (hH s₀ hs₀).eigenvalues ⊙
          (star ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ) * H' *
            ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ))) *
        star ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ))
      S s₀ :=
    Matrix.hasDerivWithinAt_iff_entries.2 fun p q ↦
      Matrix.hasDerivWithinAt_cfc_of_entries hs₀ hH (Matrix.hasDerivWithinAt_iff_entries.1 hH')
        (fun _ hx ↦ (hasDerivAt_indicator_of_isIsolatedBand hγ (hgap s₀ hs₀) hx).differentiableAt)
        p q
  exact hfixed.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hs₀)

/-! ### The anti-Hermitian generator and its Hermitian counterpart -/

/-- The Bochner-integral spectral-flow generator
`A = ∫ t, filter γ t • (exp (i t H) * H' * exp (-i t H))`. When `0 < γ` and both `H` and `H'` are
Hermitian, `A` is anti-Hermitian (`star_generator`). -/
def generator (γ : ℝ) (H H' : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t : ℝ, filter γ t •
    (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • H))

/-- The counterpart `G = -i • A` of `generator γ H H'`, satisfying `A = i • G` and
`U' = i • G * U`. When `0 < γ` and both `H` and `H'` are Hermitian, `G` is Hermitian
(`isHermitian_hermitianGenerator`). -/
def hermitianGenerator (γ : ℝ) (H H' : Matrix n n ℂ) : Matrix n n ℂ :=
  -Complex.I • generator γ H H'

theorem generator_def (γ : ℝ) (H H' : Matrix n n ℂ) :
    generator γ H H' =
      ∫ t : ℝ, filter γ t •
        (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) :=
  (rfl)

theorem hermitianGenerator_def (γ : ℝ) (H H' : Matrix n n ℂ) :
    hermitianGenerator γ H H' = -Complex.I • generator γ H H' :=
  (rfl)

@[simp]
theorem I_smul_hermitianGenerator (γ : ℝ) (H H' : Matrix n n ℂ) :
    Complex.I • hermitianGenerator γ H H' = generator γ H H' := by
  simp [hermitianGenerator, smul_smul]

private theorem norm_exp_conj_eq {H : Matrix n n ℂ} (hH : H.IsHermitian) (H' : Matrix n n ℂ)
    (t : ℝ) :
    ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)‖ = ‖H'‖ := by
  let h : selfAdjoint (Matrix n n ℂ) := ⟨H, hH.isSelfAdjoint⟩
  have hact := selfAdjoint.cstarAction_apply h (Multiplicative.ofAdd t) H'
  simp only [toAdd_ofAdd, h] at hact
  rw [← hact, selfAdjoint.cstarAction_eq_conjStarAlgAut]
  rw [Unitary.conjStarAlgAut_apply, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem _),
    CStarRing.norm_mem_unitary_mul _ (Subtype.mem _)]
  exact Subtype.mem _

/-- Integrability of the Bochner integrand defining `generator γ H H'` for `0 < γ` and Hermitian
`H`. -/
theorem integrable_generator_integrand {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (H' : Matrix n n ℂ) :
    Integrable fun t : ℝ ↦ filter γ t •
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) := by
  have hcont : Continuous fun t : ℝ ↦
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) :=
    (TauCeti.differentiable_exp_smul_mul_mul_exp_neg_smul H H').continuous.comp
      Complex.continuous_ofReal
  refine ((integrable_filter hγ).norm.mul_const ‖H'‖).mono'
    ((aestronglyMeasurable_filter γ).smul hcont.aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [norm_smul, norm_exp_conj_eq hH H' t]

@[simp]
theorem generator_zero (γ : ℝ) (H : Matrix n n ℂ) : generator γ H 0 = 0 := by
  simp [generator_def]

theorem generator_smul (γ : ℝ) (H : Matrix n n ℂ) (c : ℂ) (H' : Matrix n n ℂ) :
    generator γ H (c • H') = c • generator γ H H' := by
  rw [generator_def, generator_def, ← integral_smul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [smul_comm c (filter γ t)]

theorem generator_add {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (H₁' H₂' : Matrix n n ℂ) :
    generator γ H (H₁' + H₂') = generator γ H H₁' + generator γ H H₂' := by
  rw [generator_def, generator_def, generator_def,
    ← integral_add (integrable_generator_integrand hγ hH H₁')
      (integrable_generator_integrand hγ hH H₂')]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [mul_add, add_mul, smul_add]

theorem generator_sum {ι : Type*} {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (s : Finset ι) (f : ι → Matrix n n ℂ) :
    generator γ H (∑ i ∈ s, f i) = ∑ i ∈ s, generator γ H (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, generator_add hγ hH, ih]

/-- Operator-norm bound on `generator γ H H'` in terms of the `L¹` norm of `filter γ` and `‖H'‖`. -/
theorem norm_generator_le (γ : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian) (H' : Matrix n n ℂ) :
    ‖generator γ H H'‖ ≤ (∫ t : ℝ, ‖filter γ t‖) * ‖H'‖ := by
  rw [generator_def, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [norm_smul, norm_exp_conj_eq hH H' t]

/-- General adjoint identity for `generator`: `star (generator γ H K) = -generator γ (star H)
(star K)`. In particular, for Hermitian `H` and `K`, `generator γ H K` is anti-Hermitian. -/
theorem star_generator (γ : ℝ) (H K : Matrix n n ℂ) :
    star (generator γ H K) = -generator γ (star H) (star K) := by
  have hst (c : ℂ) : star (NormedSpace.exp (c • H)) = NormedSpace.exp (star c • star H) := by
    rw [NormedSpace.star_exp, star_smul]
  rw [generator_def, generator_def, ← MeasureTheory.integral_star, ← integral_neg]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [star_smul, star_filter, star_mul, star_mul, hst, hst]
  have hneg : star (-(Complex.I * (t : ℂ))) = Complex.I * (t : ℂ) := by
    simp [mul_comm]
  have hpos : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by
    simp [mul_comm]
  rw [hneg, hpos, neg_smul, mul_assoc]

/-- For Hermitian `H` and `H'`, `hermitianGenerator γ H H' = -i • generator γ H H'` is
Hermitian. -/
theorem isHermitian_hermitianGenerator (γ : ℝ) {H H' : Matrix n n ℂ}
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) :
    (hermitianGenerator γ H H').IsHermitian := by
  rw [isHermitian_iff_isSelfAdjoint, IsSelfAdjoint, hermitianGenerator_def, star_smul,
    star_generator, hH.isSelfAdjoint.star_eq, hH'.isSelfAdjoint.star_eq, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg, smul_neg, neg_smul]

/-- Continuity of `s ↦ generator γ (H s) (H' s)` on any set `K` where `H` and `H'` are continuous
and `H` is Hermitian. -/
theorem continuousOn_generator {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    {K : Set ℝ} (hH : ∀ s ∈ K, (H s).IsHermitian)
    (hHcont : ContinuousOn H K) (hH'cont : ContinuousOn H' K) :
    ContinuousOn (fun s ↦ generator γ (H s) (H' s)) K := by
  intro s₀ hs₀
  have hH'_ev : ∀ᶠ s in 𝓝[K] s₀, ‖H' s‖ ≤ ‖H' s₀‖ + 1 := by
    have h := (hH'cont s₀ hs₀).norm.tendsto.eventually
      (Iic_mem_nhds (lt_add_one ‖H' s₀‖))
    exact h
  refine MeasureTheory.continuousWithinAt_of_dominated
    (bound := fun t : ℝ ↦ ‖filter γ t‖ * (‖H' s₀‖ + 1)) ?_ ?_
    ((integrable_filter hγ).norm.mul_const (‖H' s₀‖ + 1)) (.of_forall fun t ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (integrable_generator_integrand hγ (hH s hs) (H' s)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, hH'_ev] with s hs hbd
    exact .of_forall fun t ↦ by
      rw [norm_smul, norm_exp_conj_eq (hH s hs) (H' s) t]
      exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
  · let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
    have hexp : ContinuousWithinAt (fun s ↦ NormedSpace.exp ((Complex.I * (t : ℂ)) • H s)) K s₀ :=
      NormedSpace.exp_continuous.continuousAt.comp_continuousWithinAt
        ((hHcont s₀ hs₀).const_smul (Complex.I * (t : ℂ)))
    have hexp' : ContinuousWithinAt
        (fun s ↦ NormedSpace.exp (-(Complex.I * (t : ℂ)) • H s)) K s₀ :=
      NormedSpace.exp_continuous.continuousAt.comp_continuousWithinAt
        ((hHcont s₀ hs₀).const_smul (-(Complex.I * (t : ℂ))))
    exact ((hexp.mul (hH'cont s₀ hs₀)).mul hexp').const_smul (filter γ t)

/-- Unitary equivariance of `generator`. -/
theorem star_mul_generator_mul_of_mem_unitary {γ : ℝ} (hγ : 0 < γ)
    {U H : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (hH : H.IsHermitian)
    (H' : Matrix n n ℂ) :
    star U * generator γ H H' * U = generator γ (star U * H * U) (star U * H' * U) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hint := integrable_generator_integrand hγ hH H'
  let e := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) ⟨U, hU⟩
  have hcont_e : Continuous e.symm :=
    (continuous_const.mul continuous_id).mul continuous_const
  rw [generator_def, generator_def, ← integral_const_mul_of_integrable hint,
    ← integral_mul_const_of_integrable (hint.const_mul (star U))]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have hstep :
      star U * (filter γ t •
        (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • H))) * U =
      filter γ t • e.symm
        (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H' *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Unitary.conjStarAlgAut_symm_apply]
  rw [hstep]
  congr 1
  rw [map_mul, map_mul, NormedSpace.map_exp e.symm hcont_e, NormedSpace.map_exp e.symm hcont_e,
    map_smul, map_smul]
  simp only [e, Unitary.conjStarAlgAut_symm_apply]

/-- For a real diagonal matrix `diagonal (ofReal ∘ d)`, entry `(j, k)` of
`generator γ (diagonal (ofReal ∘ d)) H'` is `physFourier (filter γ) (d j - d k) * H' j k`. -/
theorem generator_diagonal_apply {γ : ℝ} (hγ : 0 < γ) (d : n → ℝ) (H' : Matrix n n ℂ)
    (j k : n) :
    generator γ (diagonal (Complex.ofReal ∘ d)) H' j k =
      TauCeti.physFourier (filter γ) (d j - d k) * H' j k := by
  let D : Matrix n n ℂ := diagonal (Complex.ofReal ∘ d)
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp)
  have hint := integrable_generator_integrand hγ hD H'
  rw [generator_def, MeasureTheory.integral_matrix_apply hint j k,
    TauCeti.physFourier_def, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have h1 : (Complex.I * (t : ℂ)) • D =
      diagonal fun i ↦ Complex.I * (t : ℂ) * (d i : ℂ) := by
    ext p q; by_cases h : p = q <;> simp [D, h]
  have h2 : (-(Complex.I * (t : ℂ))) • D =
      diagonal fun i ↦ -(Complex.I * (t : ℂ)) * (d i : ℂ) := by
    ext p q; by_cases h : p = q <;> simp [D, h]
  simp only [Matrix.smul_apply, smul_eq_mul, neg_smul]
  rw [show -((Complex.I * (t : ℂ)) • D) = (-(Complex.I * (t : ℂ))) • D by rw [neg_smul],
    h1, h2, Matrix.exp_diagonal, Matrix.exp_diagonal, mul_assoc, diagonal_mul, mul_diagonal]
  simp only [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  have he : Complex.exp (Complex.I * (t : ℂ) * (d j : ℂ)) *
      Complex.exp (-(Complex.I * (t : ℂ)) * (d k : ℂ)) =
      Complex.exp (Complex.I * (((d j - d k) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← he]
  ring

/-- **Exact eigenbasis matrix-element formula for the generator.** In the eigenbasis `U` of a
Hermitian matrix `H` with eigenvalues `λ`, entry `(j, k)` of `Uᴴ * generator γ H H' * U` is
`physFourier (filter γ) (λ j - λ k) * (Uᴴ * H' * U) j k`. -/
theorem star_eigenvectorUnitary_mul_generator_mul_eigenvectorUnitary_apply
    {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ} (hH : H.IsHermitian) (H' : Matrix n n ℂ)
    (j k : n) :
    (star (hH.eigenvectorUnitary : Matrix n n ℂ) * generator γ H H' *
      (hH.eigenvectorUnitary : Matrix n n ℂ)) j k =
      TauCeti.physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) *
        (star (hH.eigenvectorUnitary : Matrix n n ℂ) * H' *
          (hH.eigenvectorUnitary : Matrix n n ℂ)) j k := by
  have hint := integrable_generator_integrand hγ hH H'
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  rw [generator_def, ← integral_const_mul_of_integrable hint,
    ← integral_mul_const_of_integrable (hint.const_mul (star U)),
    MeasureTheory.integral_matrix_apply ((hint.const_mul (star U)).mul_const U) j k,
    TauCeti.physFourier_def, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    show -(Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) from rfl,
    hH.star_eigenvectorUnitary_mul_exp_conj_mul_eigenvectorUnitary_apply H'
      (Complex.I * (t : ℂ)) j k]
  have he : Complex.I * (t : ℂ) * ((hH.eigenvalues j - hH.eigenvalues k : ℝ) : ℂ) =
      Complex.I * (((hH.eigenvalues j - hH.eigenvalues k) * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [he]
  ring

/-- Off-diagonal and diagonal entries of the Loewner matrix of the widened band indicator match
the commutator of `physFourier (filter γ)` with the band indicator. -/
private theorem loewnerMatrix_indicator_apply_eq_of_isIsolatedBand
    {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ} (hH : H.IsHermitian) {a b : ℝ}
    (hgap : H.IsIsolatedBand a b γ) (j k : n) :
    TauCeti.physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) *
        (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) : ℝ) : ℂ) -
      (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues j) : ℝ) : ℂ) *
        TauCeti.physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) =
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
      TauCeti.physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) *
          (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) : ℝ) : ℂ) -
        (((Set.Icc a b).indicator (1 : ℝ → ℝ) (hH.eigenvalues j) : ℝ) : ℂ) *
          TauCeti.physFourier (filter γ) (hH.eigenvalues j - hH.eigenvalues k) =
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
  · exact hdiff
      (Matrix.abs_sub_ge_of_isIsolatedBand hgap (hH.eigenvalues_mem_spectrum_real k) hj hk)
      (fun h ↦ hk (h ▸ hj))
  · have hsep : γ ≤ |hH.eigenvalues j - hH.eigenvalues k| := by
      rw [abs_sub_comm]
      exact Matrix.abs_sub_ge_of_isIsolatedBand hgap (hH.eigenvalues_mem_spectrum_real j) hk hj
    exact hdiff hsep (fun h ↦ hj (h ▸ hk))
  · simp [hj, hk, hsame (iff_of_false hj hk)]

/-- **Commutator identity.** For an isolated band with gap `γ > 0`, `[generator γ H H', P]` equals
the Daleckii–Krein derivative matrix `U (L ⊙ (Uᴴ H' U)) Uᴴ` of `P`. -/
theorem generator_mul_bandProjector_sub_bandProjector_mul_generator
    {γ : ℝ} (hγ : 0 < γ) {H : Matrix n n ℂ} (hH : H.IsHermitian) (H' : Matrix n n ℂ)
    {a b : ℝ} (hgap : H.IsIsolatedBand a b γ) :
    generator γ H H' * H.bandProjector a b - H.bandProjector a b * generator γ H H' =
      (hH.eigenvectorUnitary : Matrix n n ℂ) *
        (TauCeti.loewnerMatrix
          ((Set.Icc (a - γ / 2) (b + γ / 2)).indicator (1 : ℝ → ℝ))
          hH.eigenvalues ⊙
          (star (hH.eigenvectorUnitary : Matrix n n ℂ) * H' *
            (hH.eigenvectorUnitary : Matrix n n ℂ))) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  let e := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hH.eigenvectorUnitary
  apply e.symm.injective
  have hrhs : e.symm ((hH.eigenvectorUnitary : Matrix n n ℂ) *
        (TauCeti.loewnerMatrix
          ((Set.Icc (a - γ / 2) (b + γ / 2)).indicator (1 : ℝ → ℝ))
          hH.eigenvalues ⊙
          (star (hH.eigenvectorUnitary : Matrix n n ℂ) * H' *
            (hH.eigenvectorUnitary : Matrix n n ℂ))) *
        star (hH.eigenvectorUnitary : Matrix n n ℂ)) =
      TauCeti.loewnerMatrix
        ((Set.Icc (a - γ / 2) (b + γ / 2)).indicator (1 : ℝ → ℝ))
        hH.eigenvalues ⊙
        (star (hH.eigenvectorUnitary : Matrix n n ℂ) * H' *
          (hH.eigenvectorUnitary : Matrix n n ℂ)) :=
    e.symm_apply_apply _
  simp only [StarAlgEquiv.coe_toAlgEquiv] at *
  rw [hrhs, map_sub, map_mul, map_mul]
  simp only [e, Unitary.conjStarAlgAut_symm_apply,
    hH.star_eigenvectorUnitary_mul_bandProjector_mul_eigenvectorUnitary a b]
  ext j k
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, hadamard_apply,
    star_eigenvectorUnitary_mul_generator_mul_eigenvectorUnitary_apply hγ hH H' j k,
    ← loewnerMatrix_indicator_apply_eq_of_isIsolatedBand hγ hH hgap j k]
  ring

/-- **Exact projector derivative identity (`P' = [A, P]`).** Along a Hermitian path on `S` with an
isolated band of gap `γ > 0`, the derivative of the band projector equals the commutator
`[generator γ (H s₀) H', (H s₀).bandProjector (a s₀) (b s₀)]`. -/
theorem hasDerivWithinAt_bandProjector_eq_commutator
    {H : ℝ → Matrix n n ℂ} {H' : Matrix n n ℂ} {a b : ℝ → ℝ} {S : Set ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ : ℝ} (hs₀ : s₀ ∈ S)
    (hacont : ContinuousWithinAt a S s₀) (hbcont : ContinuousWithinAt b S s₀)
    (hH' : HasDerivWithinAt H H' S s₀) :
    HasDerivWithinAt (fun s ↦ (H s).bandProjector (a s) (b s))
      (generator γ (H s₀) H' * (H s₀).bandProjector (a s₀) (b s₀) -
        (H s₀).bandProjector (a s₀) (b s₀) * generator γ (H s₀) H')
      S s₀ := by
  rw [generator_mul_bandProjector_sub_bandProjector_mul_generator hγ (hH s₀ hs₀) H' (hgap s₀ hs₀)]
  exact hasDerivWithinAt_bandProjector hγ hH hgap hs₀ hacont hbcont hH'

/-! ### The ordered-unitary spectral flow and exact band transport -/

/-- The spectral-flow generator clamped continuously to `[0, 1]`, allowing direct application of
`TauCeti.dysonSeriesLeft`. -/
def clampedGenerator (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  generator γ (H (Set.projIcc 0 1 zero_le_one s)) (H' (Set.projIcc 0 1 zero_le_one s))

theorem clampedGenerator_def (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s : ℝ) :
    clampedGenerator γ H H' s =
      generator γ (H (Set.projIcc 0 1 zero_le_one s)) (H' (Set.projIcc 0 1 zero_le_one s)) :=
  (rfl)

/-- The exact finite-volume spectral-flow operator `U_s` solving `U' = A_s U`, `U_0 = 1` on
`[0, 1]`, constructed via `TauCeti.dysonSeriesLeft`. When `0 < γ` and both `H` and `H'` are
Hermitian on `[0, 1]`, `U_s` is unitary (`unitaryFlow_mem_unitary`). -/
def unitaryFlow (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  TauCeti.dysonSeriesLeft (clampedGenerator γ H H') s

theorem unitaryFlow_def (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s : ℝ) :
    unitaryFlow γ H H' s = TauCeti.dysonSeriesLeft (clampedGenerator γ H H') s :=
  (rfl)

/-- The two-parameter spectral-flow propagator `U(s, t) = U_s * U_tᴴ` transporting the band from
parameter `t` to parameter `s`. -/
def propagator (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s t : ℝ) : Matrix n n ℂ :=
  unitaryFlow γ H H' s * star (unitaryFlow γ H H' t)

theorem propagator_def (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s t : ℝ) :
    propagator γ H H' s t = unitaryFlow γ H H' s * star (unitaryFlow γ H H' t) :=
  (rfl)

theorem clampedGenerator_of_mem {γ : ℝ} {H H' : ℝ → Matrix n n ℂ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    clampedGenerator γ H H' s = generator γ (H s) (H' s) := by
  simp [clampedGenerator_def, Set.projIcc_of_mem zero_le_one hs]

theorem continuous_clampedGenerator {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1)) :
    Continuous (clampedGenerator γ H H') := by
  have hc := continuousOn_generator hγ hH hHcont hH'cont
  exact (continuousOn_iff_continuous_domRestrict.1 hc).comp continuous_projIcc

theorem star_clampedGenerator (γ : ℝ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian) (s : ℝ) :
    star (clampedGenerator γ H H' s) = -clampedGenerator γ H H' s := by
  rw [clampedGenerator_def, star_generator,
    (hH _ (Set.projIcc 0 1 zero_le_one s).property).isSelfAdjoint.star_eq,
    (hH' _ (Set.projIcc 0 1 zero_le_one s).property).isSelfAdjoint.star_eq]

@[simp]
theorem unitaryFlow_zero (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) :
    unitaryFlow γ H H' 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero _

/-- The spectral-flow operator is unitary at every parameter `s` when `0 < γ` and both `H` and
`H'` are Hermitian on `[0, 1]`. -/
theorem unitaryFlow_mem_unitary {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H' s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1)) (s : ℝ) :
    unitaryFlow γ H H' s ∈ unitary (Matrix n n ℂ) :=
  TauCeti.dysonSeriesLeft_mem_unitary (continuous_clampedGenerator hγ hH hHcont hH'cont)
    (star_clampedGenerator γ hH hH') s

/-- The spectral-flow operator satisfies the ODE `U' s = generator γ (H s) (H' s) * U s` for
`s ∈ [0, 1]`. (No Hermiticity of `H'` is required here.) -/
theorem hasDerivAt_unitaryFlow {γ : ℝ} (hγ : 0 < γ) {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHcont : ContinuousOn H (Set.Icc 0 1)) (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (unitaryFlow γ H H') (generator γ (H s) (H' s) * unitaryFlow γ H H' s) s := by
  have h := TauCeti.hasDerivAt_dysonSeriesLeft
    (continuous_clampedGenerator hγ hH hHcont hH'cont) s
  rwa [clampedGenerator_of_mem hs] at h

/-- Equivalent ODE form: `U' s = i • hermitianGenerator γ (H s) (H' s) * U s` for `s ∈ [0, 1]`.
(No Hermiticity of `H'` is required here.) -/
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
  let A : ℝ → Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    fun t ↦ ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (generator γ (H t) (H' t))
  have hAcont : ContinuousOn A (Set.Icc 0 1) :=
    (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).continuous.comp_continuousOn
      (continuousOn_generator hγ hH hHcont hH'cont)
  exact (convex_Icc (0 : ℝ) 1).eqOn_of_hasDerivWithinAt_clm_apply hAcont hVd
    (fun t ht ↦ (hasDerivAt_unitaryFlow hγ hH hHcont hH'cont ht).hasDerivWithinAt)
    (Set.left_mem_Icc.2 zero_le_one) (by simp [hV0]) hs

omit [Fintype n] [DecidableEq n] in
/-- The derivative within `[0, 1]` of a curve of Hermitian matrices is Hermitian on `[0, 1]`. -/
private theorem isHermitian_of_hasDerivWithinAt [Finite n] {H H' : ℝ → Matrix n n ℂ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hHd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (H' s).IsHermitian := by
  have hHd' := Matrix.hasDerivWithinAt_iff_entries.1 (hHd s hs)
  ext i j
  have hconj : HasDerivWithinAt (fun t ↦ star (H t j i)) (star (H' s j i)) (Set.Icc 0 1) s :=
    (hHd' j i).star
  have hsame : HasDerivWithinAt (fun t ↦ H t i j) (star (H' s j i)) (Set.Icc 0 1) s :=
    hconj.congr (fun t ht ↦ by simpa [Matrix.conjTranspose_apply] using
        (congrFun (congrFun (hH t ht).eq i) j).symm)
      (by simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (hH s hs).eq i) j).symm)
  exact (hsame.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)).symm.trans
    ((hHd' i j).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs))

/-- **Exact finite-volume band transport.** Along a `C¹` Hermitian path on `[0, 1]` with uniform
spectral gap `γ > 0`, the unitary `unitaryFlow γ H H' s` conjugates the initial band projector
`P 0` exactly onto `P s`. -/
theorem unitaryFlow_mul_bandProjector_zero_mul_star {γ : ℝ} (hγ : 0 < γ)
    {H H' : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (hHd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hacont : ContinuousOn a (Set.Icc 0 1)) (hbcont : ContinuousOn b (Set.Icc 0 1))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsIsolatedBand (a s) (b s) γ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    unitaryFlow γ H H' s * (H 0).bandProjector (a 0) (b 0) * star (unitaryFlow γ H H' s) =
      (H s).bandProjector (a s) (b s) := by
  have hHcont : ContinuousOn H (Set.Icc 0 1) := fun t ht ↦ (hHd t ht).continuousWithinAt
  have hH' : ∀ t ∈ Set.Icc (0 : ℝ) 1, (H' t).IsHermitian :=
    fun t ht ↦ isHermitian_of_hasDerivWithinAt hH hHd ht
  let U := unitaryFlow γ H H'
  let P := fun t ↦ (H t).bandProjector (a t) (b t)
  have hUmem := unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont
  let F := fun t ↦ star (U t) * P t * U t
  have hFd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt F 0 (Set.Icc 0 1) t := by
    have hUd := (hasDerivAt_unitaryFlow hγ hH hHcont hH'cont ht).hasDerivWithinAt
      (s := Set.Icc 0 1)
    have hUstard : HasDerivWithinAt (fun u ↦ star (U u))
        (-(star (U t) * generator γ (H t) (H' t))) (Set.Icc 0 1) t := by
      refine hUd.star.congr_deriv ?_
      rw [star_mul, star_generator, (hH t ht).isSelfAdjoint.star_eq,
        (hH' t ht).isSelfAdjoint.star_eq, mul_neg]
    have hPd := hasDerivWithinAt_bandProjector_eq_commutator hγ hH hgap ht
      (hacont t ht) (hbcont t ht) (hHd t ht)
    exact ((hUstard.mul hPd).mul hUd).congr_deriv (by
      simp only [Pi.mul_apply, U, mul_assoc]
      noncomm_ring)
  have hconst : F s = F 0 :=
    isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hFd hs (Set.left_mem_Icc.2 zero_le_one)
  simp only [F, U, unitaryFlow_zero, star_one, one_mul, mul_one] at hconst
  have hUU : U s * star (U s) = 1 := Unitary.mul_star_self_of_mem (hUmem s)
  calc U s * P 0 * star (U s)
      = U s * (star (U s) * P s * U s) * star (U s) := by rw [hconst]
    _ = (U s * star (U s)) * P s * (U s * star (U s)) := by simp only [mul_assoc]
    _ = P s := by rw [hUU, one_mul, mul_one]

/-! ### Two-parameter propagator, path composition, and continuity-only invariants -/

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
  simp [propagator_def]

@[simp]
theorem propagator_zero_left (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (t : ℝ) :
    propagator γ H H' 0 t = star (unitaryFlow γ H H' t) := by
  simp [propagator_def]

@[simp]
theorem star_propagator (γ : ℝ) (H H' : ℝ → Matrix n n ℂ) (s t : ℝ) :
    star (propagator γ H H' s t) = propagator γ H H' t s := by
  simp [propagator_def, star_mul]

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
  simp only [propagator_def]
  calc unitaryFlow γ H H' s₂ * star (unitaryFlow γ H H' s₁) *
        (unitaryFlow γ H H' s₁ * star (unitaryFlow γ H H' s₀))
      = unitaryFlow γ H H' s₂ * (star (unitaryFlow γ H H' s₁) * unitaryFlow γ H H' s₁) *
          star (unitaryFlow γ H H' s₀) := by simp only [mul_assoc]
    _ = unitaryFlow γ H H' s₂ * star (unitaryFlow γ H H' s₀) := by rw [hU1, mul_one]

/-- The two-parameter propagator transports the band projector from `s₀` to `s₁`. -/
theorem propagator_mul_bandProjector_mul_star {γ : ℝ} (hγ : 0 < γ)
    {H H' : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ}
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hH'cont : ContinuousOn H' (Set.Icc 0 1))
    (hHd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt H (H' s) (Set.Icc 0 1) s)
    (hacont : ContinuousOn a (Set.Icc 0 1)) (hbcont : ContinuousOn b (Set.Icc 0 1))
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) :
    propagator γ H H' s₁ s₀ * (H s₀).bandProjector (a s₀) (b s₀) *
      star (propagator γ H H' s₁ s₀) = (H s₁).bandProjector (a s₁) (b s₁) := by
  have hHcont : ContinuousOn H (Set.Icc 0 1) := fun t ht ↦ (hHd t ht).continuousWithinAt
  have hH' : ∀ t ∈ Set.Icc (0 : ℝ) 1, (H' t).IsHermitian :=
    fun t ht ↦ isHermitian_of_hasDerivWithinAt hH hHd ht
  have h0 := unitaryFlow_mul_bandProjector_zero_mul_star hγ hH hH'cont hHd hacont hbcont hgap hs₀
  have h1 := unitaryFlow_mul_bandProjector_zero_mul_star hγ hH hH'cont hHd hacont hbcont hgap hs₁
  have hstar : star (unitaryFlow γ H H' s₀) * unitaryFlow γ H H' s₀ = 1 :=
    Unitary.star_mul_self_of_mem (unitaryFlow_mem_unitary hγ hH hH' hHcont hH'cont s₀)
  rw [← h0, ← h1, propagator_def, star_mul, star_star]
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
  rw [propagator_def, unitaryFlow_def, unitaryFlow_def, TauCeti.star_dysonSeriesLeft hcA,
    show (fun s ↦ star (clampedGenerator γ H H' s)) = -clampedGenerator γ H H' from
      funext (star_clampedGenerator γ hH hH'),
    TauCeti.dysonSeriesLeft_comp_const_add hcA s₀ t]

/-- Along any preconnected set `S` carrying a continuous gapped family of Hermitian matrices,
each ordered eigenvalue stays either inside `[a s, b s]` or outside it throughout `S`. -/
private theorem eigenvalues_mem_Icc_iff_of_isPreconnected {γ : ℝ} (hγ : 0 < γ)
    {H : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ} {S : Set ℝ} (hS : IsPreconnected S)
    (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hHcont : ContinuousOn H S) (hacont : ContinuousOn a S) (hbcont : ContinuousOn b S)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ S) (hs : s ∈ S) (i : n) :
    (hH s hs).eigenvalues i ∈ Set.Icc (a s) (b s) ↔
      (hH s₀ hs₀).eigenvalues i ∈ Set.Icc (a s₀) (b s₀) := by
  classical
  let p : S → Bool := fun x ↦
    decide ((hH x.val x.property).eigenvalues i ∈ Set.Icc (a x.val) (b x.val))
  have hloc : IsLocallyConstant p := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have ha_ev : ∀ᶠ y : S in 𝓝 x, |a y.val - a x.val| < γ / 3 := by
      have h := (continuousOn_iff_continuous_domRestrict.1 hacont).continuousAt.tendsto.eventually
        (Metric.ball_mem_nhds (a x.val) (by linarith : 0 < γ / 3))
      simpa [Metric.mem_ball, Real.dist_eq] using h
    have hb_ev : ∀ᶠ y : S in 𝓝 x, |b y.val - b x.val| < γ / 3 := by
      have h := (continuousOn_iff_continuous_domRestrict.1 hbcont).continuousAt.tendsto.eventually
        (Metric.ball_mem_nhds (b x.val) (by linarith : 0 < γ / 3))
      simpa [Metric.mem_ball, Real.dist_eq] using h
    have hH_ev : ∀ᶠ y : S in 𝓝 x, ‖H y.val - H x.val‖ < γ / 3 := by
      have h := (continuousOn_iff_continuous_domRestrict.1 hHcont).continuousAt.tendsto.eventually
        (Metric.ball_mem_nhds (H x.val) (by linarith : 0 < γ / 3))
      simpa [Metric.mem_ball, dist_eq_norm] using h
    filter_upwards [ha_ev, hb_ev, hH_ev] with y ha hb hHy
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have hdiff :
        |(hH y.val y.property).eigenvalues i - (hH x.val x.property).eigenvalues i| < γ / 3 := by
      have h1 := (hH y.val y.property).abs_eigenvalues₀_sub_le_norm (hH x.val x.property) (e.symm i)
      rw [(hH y.val y.property).eigenvalues₀_equivOfCardEq_symm i,
        (hH x.val x.property).eigenvalues₀_equivOfCardEq_symm i] at h1
      exact h1.trans_lt hHy
    rw [abs_lt] at ha hb hdiff
    have hiff : (hH y.val y.property).eigenvalues i ∈ Set.Icc (a y.val) (b y.val) ↔
        (hH x.val x.property).eigenvalues i ∈ Set.Icc (a x.val) (b x.val) := by
      rcases hgap x.val x.property _ ((hH x.val x.property).eigenvalues_mem_spectrum_real i) with
        hx0 | hle | hge
      · rcases hgap y.val y.property _ ((hH y.val y.property).eigenvalues_mem_spectrum_real i) with
          hy0 | hl | hg
        · exact iff_of_true hy0 hx0
        · exfalso; linarith [hx0.1]
        · exfalso; linarith [hx0.2]
      · exact iff_of_false (fun hy ↦ by linarith [hy.1]) (fun hx ↦ by linarith [hx.1])
      · exact iff_of_false (fun hy ↦ by linarith [hy.2]) (fun hx ↦ by linarith [hx.2])
    simp only [p, decide_eq_decide]
    exact hiff
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have heq : p ⟨s, hs⟩ = p ⟨s₀, hs₀⟩ := hloc.apply_eq_of_isPreconnected isPreconnected_univ
    (Set.mem_univ _) (Set.mem_univ _)
  simpa only [p, decide_eq_decide] using heq

/-- **Eigenvalue multiplicity preservation.** Along any continuous gapped Hermitian path on a
preconnected set `S`, the number of eigenvalues of `H s` in `[a s, b s]`, counted with
multiplicity, is constant. -/
theorem card_eigenvalues_mem_Icc_eq {γ : ℝ} (hγ : 0 < γ)
    {H : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ} {S : Set ℝ} (hS : IsPreconnected S)
    (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hHcont : ContinuousOn H S) (hacont : ContinuousOn a S) (hbcont : ContinuousOn b S)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ S) (hs : s ∈ S) :
    (Finset.univ.filter fun i : n ↦ (hH s hs).eigenvalues i ∈ Set.Icc (a s) (b s)).card =
      (Finset.univ.filter fun i : n ↦ (hH s₀ hs₀).eigenvalues i ∈ Set.Icc (a s₀) (b s₀)).card :=
  congrArg Finset.card <| Finset.filter_congr fun i _ ↦
    eigenvalues_mem_Icc_iff_of_isPreconnected hγ hS hH hHcont hacont hbcont hgap hs₀ hs i

/-- **Trace preservation.** Along any continuous gapped Hermitian path on a preconnected set `S`,
the trace of the band projector is constant. -/
theorem trace_bandProjector_eq {γ : ℝ} (hγ : 0 < γ)
    {H : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ} {S : Set ℝ} (hS : IsPreconnected S)
    (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hHcont : ContinuousOn H S) (hacont : ContinuousOn a S) (hbcont : ContinuousOn b S)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ S) (hs : s ∈ S) :
    ((H s).bandProjector (a s) (b s)).trace = ((H s₀).bandProjector (a s₀) (b s₀)).trace := by
  rw [(hH s hs).trace_bandProjector_eq_card, (hH s₀ hs₀).trace_bandProjector_eq_card,
    card_eigenvalues_mem_Icc_eq hγ hS hH hHcont hacont hbcont hgap hs₀ hs]

/-- **Rank preservation.** Along any continuous gapped Hermitian path on a preconnected set `S`,
the matrix rank of the band projector is constant. -/
theorem rank_bandProjector_eq {γ : ℝ} (hγ : 0 < γ)
    {H : ℝ → Matrix n n ℂ} {a b : ℝ → ℝ} {S : Set ℝ} (hS : IsPreconnected S)
    (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hHcont : ContinuousOn H S) (hacont : ContinuousOn a S) (hbcont : ContinuousOn b S)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ S) (hs : s ∈ S) :
    ((H s).bandProjector (a s) (b s)).rank = ((H s₀).bandProjector (a s₀) (b s₀)).rank := by
  rw [(hH s hs).rank_bandProjector_eq_card, (hH s₀ hs₀).rank_bandProjector_eq_card,
    card_eigenvalues_mem_Icc_eq hγ hS hH hHcont hacont hbcont hgap hs₀ hs]

/-- **Window-endpoint independence.** Two pairs of continuous isolated-band endpoints along a
preconnected set `S` that pick out the same band projector at `s₀ ∈ S` pick out the same band
projector at every `s ∈ S`. -/
theorem bandProjector_eq_of_eq_initial {γ : ℝ} (hγ : 0 < γ)
    {H : ℝ → Matrix n n ℂ} {a b a' b' : ℝ → ℝ} {S : Set ℝ} (hS : IsPreconnected S)
    (hH : ∀ s ∈ S, (H s).IsHermitian)
    (hHcont : ContinuousOn H S)
    (hacont : ContinuousOn a S) (hbcont : ContinuousOn b S)
    (ha'cont : ContinuousOn a' S) (hb'cont : ContinuousOn b' S)
    (hgap : ∀ s ∈ S, (H s).IsIsolatedBand (a s) (b s) γ)
    (hgap' : ∀ s ∈ S, (H s).IsIsolatedBand (a' s) (b' s) γ)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ S) (hs : s ∈ S)
    (h0 : (H s₀).bandProjector (a' s₀) (b' s₀) = (H s₀).bandProjector (a s₀) (b s₀)) :
    (H s).bandProjector (a' s) (b' s) = (H s).bandProjector (a s) (b s) := by
  have hdiag := congrArg
    (fun X ↦ star ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ) * X *
      ((hH s₀ hs₀).eigenvectorUnitary : Matrix n n ℂ)) h0
  rw [(hH s₀ hs₀).star_eigenvectorUnitary_mul_bandProjector_mul_eigenvectorUnitary,
    (hH s₀ hs₀).star_eigenvectorUnitary_mul_bandProjector_mul_eigenvectorUnitary] at hdiag
  have hinit (i : n) : (hH s₀ hs₀).eigenvalues i ∈ Set.Icc (a s₀) (b s₀) ↔
      (hH s₀ hs₀).eigenvalues i ∈ Set.Icc (a' s₀) (b' s₀) := by
    have hi := congrArg (fun M : Matrix n n ℂ ↦ M i i) hdiag
    simp only [diagonal_apply_eq] at hi
    by_cases h1 : (hH s₀ hs₀).eigenvalues i ∈ Set.Icc (a s₀) (b s₀) <;>
      by_cases h2 : (hH s₀ hs₀).eigenvalues i ∈ Set.Icc (a' s₀) (b' s₀) <;>
      simp [h1, h2] at hi ⊢
  refine Matrix.bandProjector_congr_window fun lam hlam ↦ ?_
  rw [(hH s hs).spectrum_real_eq_range_eigenvalues] at hlam
  obtain ⟨i, rfl⟩ := hlam
  rw [eigenvalues_mem_Icc_iff_of_isPreconnected hγ hS hH hHcont hacont hbcont hgap hs₀ hs i,
    eigenvalues_mem_Icc_iff_of_isPreconnected hγ hS hH hHcont ha'cont hb'cont hgap' hs₀ hs i,
    hinit i]

/-! ### Explicit two-level sign check -/

section TwoLevelCheck

/-- The two-level test Hamiltonian `H₂ s = [[0, s], [s, 1]]`. -/
def twoLevelH (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (s : ℂ); (s : ℂ), 1]

/-- The derivative `H₂' = [[0, 1], [1, 0]]` of `twoLevelH`. -/
def twoLevelH' : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

theorem twoLevelH_def (s : ℝ) : twoLevelH s = !![0, (s : ℂ); (s : ℂ), 1] := (rfl)

theorem twoLevelH'_def : twoLevelH' = !![0, 1; 1, 0] := (rfl)

theorem isHermitian_twoLevelH (s : ℝ) : (twoLevelH s).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoLevelH, Matrix.conjTranspose_apply]

theorem isHermitian_twoLevelH' : twoLevelH'.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoLevelH', Matrix.conjTranspose_apply]

theorem hasDerivAt_twoLevelH (s : ℝ) : HasDerivAt twoLevelH twoLevelH' s := by
  refine Matrix.hasDerivAt_iff_entries.2 fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [twoLevelH, twoLevelH', Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
  · exact hasDerivAt_const s 0
  · exact Complex.ofRealCLM.hasDerivAt.congr_deriv (by simp)
  · exact Complex.ofRealCLM.hasDerivAt.congr_deriv (by simp)
  · exact hasDerivAt_const s 1

/-- General two-level diagonal generator formula for `diag(0, g)` and `0 < γ ≤ g`. -/
theorem generator_diagonal_twoLevel {γ g : ℝ} (hγ : 0 < γ) (hg : γ ≤ g) :
    generator γ (diagonal (Complex.ofReal ∘ ![0, g])) twoLevelH' =
      !![0, (g : ℂ)⁻¹; -(g : ℂ)⁻¹, 0] := by
  ext i j
  rw [generator_diagonal_apply hγ ![0, g] twoLevelH' i j]
  fin_cases i <;> fin_cases j
  · simp [twoLevelH']
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub,
      twoLevelH', Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      mul_one]
    rw [physFourier_filter hγ (by rw [abs_neg, abs_of_pos (lt_of_lt_of_le hγ hg)]; exact hg)]
    simp
  · simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero,
      twoLevelH', Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      mul_one]
    rw [physFourier_filter hγ (by rw [abs_of_pos (lt_of_lt_of_le hγ hg)]; exact hg)]
  · simp [twoLevelH']

/-- At `s = 0` with gap parameter `γ = 1 / 2`, the anti-Hermitian generator for `twoLevelH` is
`!![0, 1; -1, 0]`. -/
theorem generator_twoLevel_zero :
    generator (1 / 2) (twoLevelH 0) twoLevelH' = !![0, 1; -1, 0] := by
  have hdiag : twoLevelH 0 = diagonal (Complex.ofReal ∘ ![0, (1 : ℝ)]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoLevelH]
  rw [hdiag]
  simpa using generator_diagonal_twoLevel (γ := 1 / 2) (g := 1) (by norm_num) (by norm_num)

/-- At `s = 0`, the low-band projector of `twoLevelH 0` for the window `[-(1 / 4), 1 / 4]` is
`!![1, 0; 0, 0]`. -/
theorem bandProjector_twoLevelH_zero :
    (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4) = !![1, 0; 0, 0] := by
  have hdiag : twoLevelH 0 = diagonal fun i : Fin 2 ↦ ((![0, (1 : ℝ)] i : ℝ) : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoLevelH]
  have hcfc := Matrix.cfc_diagonal_ofReal (𝕜 := ℂ)
    ((Set.Icc (-(1 / 4) : ℝ) (1 / 4)).indicator (1 : ℝ → ℝ)) ![0, (1 : ℝ)]
  rw [Matrix.bandProjector_def, hdiag]
  refine hcfc.trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Set.indicator_apply]

/-- For `|s| ≤ 1 / 4`, the low band of `twoLevelH s` is isolated inside `[-(1 / 4), 1 / 4]` with
spectral gap `1 / 2`. -/
theorem isIsolatedBand_twoLevelH {s : ℝ} (hs : s ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4)) :
    (twoLevelH s).IsIsolatedBand (-(1 / 4)) (1 / 4) (1 / 2) := by
  intro lam hlam
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not] at hlam
  have hdet : (lam : ℂ) * ((lam : ℂ) - 1) - (s : ℂ) ^ 2 = 0 := by
    rw [Matrix.det_fin_two] at hlam
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, twoLevelH,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue, ite_true, ite_false,
      zero_ne_one, one_ne_zero, Complex.real_smul, mul_one, mul_zero,
      sub_zero, zero_sub, mul_neg, neg_mul, neg_neg] at hlam
    linear_combination hlam
  have hquad : lam * (lam - 1) = s ^ 2 := by
    have h1 := congrArg Complex.re hdet
    norm_cast at h1
    linarith
  have hs2 : s ^ 2 ≤ 1 / 16 := by nlinarith [hs.1, hs.2]
  by_cases h1 : lam < -(1 / 4)
  · exfalso; nlinarith
  · by_cases h2 : lam ≤ 1 / 4
    · exact Or.inl ⟨le_of_not_gt h1, h2⟩
    · refine Or.inr (Or.inr ?_)
      by_contra h3
      push Not at h3
      nlinarith

/-- At `s = 0`, the commutator `[A, P₀]` for `P₀ = (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4)`
equals `!![0, -1; -1, 0]`. -/
theorem commutator_generator_bandProjector_twoLevel_zero :
    let P₀ := (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4)
    let A := generator (1 / 2) (twoLevelH 0) twoLevelH'
    A * P₀ - P₀ * A = !![0, -1; -1, 0] := by
  dsimp only
  rw [bandProjector_twoLevelH_zero, generator_twoLevel_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- At `s = 0`, the low-band projector `s ↦ (twoLevelH s).bandProjector (-(1 / 4)) (1 / 4)` has
derivative `!![0, -1; -1, 0]`, agreeing with `[A, P₀]`. -/
theorem hasDerivAt_bandProjector_twoLevelH_zero :
    HasDerivAt (fun s ↦ (twoLevelH s).bandProjector (-(1 / 4)) (1 / 4)) !![0, -1; -1, 0] 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4) := by norm_num
  have hwithin := hasDerivWithinAt_bandProjector_eq_commutator (γ := 1 / 2)
    (H := twoLevelH) (H' := twoLevelH')
    (a := fun _ ↦ -(1 / 4)) (b := fun _ ↦ 1 / 4) (S := Set.Icc (-(1 / 4)) (1 / 4))
    (by norm_num) (fun s _ ↦ isHermitian_twoLevelH s) (fun _ hs ↦ isIsolatedBand_twoLevelH hs)
    hmem continuousWithinAt_const continuousWithinAt_const (hasDerivAt_twoLevelH 0).hasDerivWithinAt
  rw [show generator (1 / 2) (twoLevelH 0) twoLevelH' *
        (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4) -
        (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4) *
          generator (1 / 2) (twoLevelH 0) twoLevelH' = !![0, -1; -1, 0] from
      commutator_generator_bandProjector_twoLevel_zero] at hwithin
  exact hwithin.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))

/-- For the two-level test model at `s = 0`, `D = i • A` is Hermitian, and `[i • D, P₀]` for
`P₀ = (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4)` has the opposite sign `!![0, 1; 1, 0]`. -/
theorem commutator_I_smul_D_bandProjector_twoLevel_zero :
    let P₀ := (twoLevelH 0).bandProjector (-(1 / 4)) (1 / 4)
    let D := Complex.I • generator (1 / 2) (twoLevelH 0) twoLevelH'
    D.IsHermitian ∧ (Complex.I • D) * P₀ - P₀ * (Complex.I • D) = !![0, 1; 1, 0] := by
  dsimp only
  rw [bandProjector_twoLevelH_zero, generator_twoLevel_zero]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp

end TwoLevelCheck

end TauCeti.QuantumSpin.SpectralFlow
