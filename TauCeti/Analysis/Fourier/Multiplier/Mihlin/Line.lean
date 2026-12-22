/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.OpenLocalization
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Module.SteinhausSum.Continuity

/-!
# Randomized dyadic localization of line Mihlin symbols

An isotropic Mihlin bound on the one-dimensional frequency space controls finite randomized
families of dyadic copies of the symbol localized to the reference band `(1, 2)`. The constant
is the Mihlin bound times either the input or output Hilbert multiplier bound. Independent
affine changes of frequency are allowed, and the dyadic scales may repeat.

The derivative cuts in the Mihlin class are retained. The value bounds extend across these
cuts by continuity, while the derivative bounds are needed only almost everywhere. No values
at the band endpoints are prescribed. Coordinate reflection gives the negative reference band
by applying the estimate to the reflected symbol.

The argument uses the open-band operator localization estimates in
`TauCeti.Analysis.Fourier.RieszTransform.Hilbert.OpenLocalization`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.3.18.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Dyadic dilates of the positive reference band lie in the interior of the corresponding
one-dimensional Whitney cube. -/
theorem line_mem_open_whitney {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) (k : ℤ) :
    WithLp.ofLp ((2 : ℝ) ^ k • EuclideanSpace.single (0 : Fin 1) t) ∈
      interior (dyadicCube k (dyadicWhitneyPosition (fun _ : Fin 1 ↦ 3))) := by
  rw [interior_dyadicCube]
  intro i _
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  norm_num [dyadicWhitneyPosition_apply]
  constructor <;> nlinarith [zpow_pos (two_pos : (0 : ℝ) < 2) k, ht.1, ht.2]

private theorem hasDerivAt_line_dilate {p : ℝ}
    {cuts : ℤ → (Fin 1 → Fin 4) → Fin 1 → Finset ℝ}
    {D : Finset (Fin 1) → EuclideanSpace ℝ (Fin 1) → X →L[ℂ] Y}
    {K : Finset (Fin 1) → ℝ≥0} (h : IsMihlinFamily p cuts D K)
    {t : ℝ} {k : ℤ}
    (ht : (2 : ℝ) ^ k • EuclideanSpace.single (0 : Fin 1) t ∈ mihlinRegularSet cuts) :
    HasDerivAt (fun u : ℝ ↦ D ∅ ((2 : ℝ) ^ k • EuclideanSpace.single (0 : Fin 1) u))
      ((2 : ℝ) ^ k • D {0} ((2 : ℝ) ^ k • EuclideanSpace.single (0 : Fin 1) t)) t := by
  have hd := h.hasDerivAt ∅ 0 (by simp) _ ht
  have hd' : HasDerivAt
      (fun u : ℝ ↦ D ∅ ((2 : ℝ) ^ k • EuclideanSpace.single (0 : Fin 1) t +
        u • EuclideanSpace.single (0 : Fin 1) 1))
      (D {0} ((2 : ℝ) ^ k • EuclideanSpace.single (0 : Fin 1) t))
      ((2 : ℝ) ^ k * (t - t)) := by simpa using hd
  have hc := hd'.scomp t (((hasDerivAt_id t).sub_const t).const_mul ((2 : ℝ) ^ k))
  have heq (u : ℝ) :
      (2 : ℝ) ^ k • EuclideanSpace.single (0 : Fin 1) u =
        (2 : ℝ) ^ k • EuclideanSpace.single (0 : Fin 1) t +
          ((2 : ℝ) ^ k * (u - t)) • EuclideanSpace.single (0 : Fin 1) 1 := by
    ext i
    fin_cases i
    simp
    ring
  simpa only [Function.comp_def, id_eq, ← heq, mul_one] using hc

private theorem exists_countable_line_cuts {ι : Type*} [Countable ι]
    (cuts : ℤ → (Fin 1 → Fin 4) → Fin 1 → Finset ℝ) (k : ι → ℤ) :
    ∃ s : Set ℝ, s.Countable ∧ ∀ t ∈ Ioo (1 : ℝ) 2 \ s, ∀ i,
      (2 : ℝ) ^ k i • EuclideanSpace.single (0 : Fin 1) t ∈ mihlinRegularSet cuts := by
  classical
  let s : Set ℝ := ⋃ i, (fun u : ℝ ↦ u / (2 : ℝ) ^ k i) ''
    (cuts (k i) (fun _ ↦ 3) 0 : Set ℝ)
  have hs : s.Countable :=
    countable_iUnion fun i ↦ (cuts (k i) (fun _ ↦ 3) 0).countable_toSet.image _
  refine ⟨s, hs, fun t ht i ↦ ?_⟩
  refine mem_mihlinRegularSet.mpr ⟨k i, fun _ ↦ 3, by simp, line_mem_open_whitney ht.1 _, ?_⟩
  intro j hj
  have hj0 : j = 0 := Subsingleton.elim _ _
  subst j
  apply ht.2
  exact mem_iUnion.mpr ⟨i, ⟨(2 : ℝ) ^ k i * t, by simpa using hj,
    mul_div_cancel_left₀ t (zpow_ne_zero _ two_ne_zero)⟩⟩

private theorem radBound_line_dilate {ι : Type*} {p : ℝ} (hp : 1 ≤ p)
    {cuts : ℤ → (Fin 1 → Fin 4) → Fin 1 → Finset ℝ}
    {D : Finset (Fin 1) → EuclideanSpace ℝ (Fin 1) → X →L[ℂ] Y}
    {K : Finset (Fin 1) → ℝ≥0} (hf : IsMihlinFamily p cuts D K)
    {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) {k : ι → ℤ}
    (hreg : ∀ i, (2 : ℝ) ^ k i • EuclideanSpace.single (0 : Fin 1) t ∈ mihlinRegularSet cuts) :
    RadBound p (range (fun i ↦ (2 : ℝ) ^ k i •
      D {0} ((2 : ℝ) ^ k i • EuclideanSpace.single (0 : Fin 1) t))) (K {0}) := by
  refine ((hf.radBound {0} (EuclideanSpace.single (0 : Fin 1) t)).closedBall_smul hp).mono
    ?_ le_rfl
  rintro _ ⟨i, rfl⟩
  refine mem_smul.mpr ⟨((t⁻¹ : ℝ) : ℂ), ?_, _, ⟨k i, hreg i, rfl⟩, ?_⟩
  · simp only [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans ht.1))]
    exact inv_le_one_of_one_le₀ ht.1.le
  · dsimp only
    have hn : ‖WithLp.ofLp ((2 : ℝ) ^ k i • EuclideanSpace.single (0 : Fin 1) t)‖ =
        (2 : ℝ) ^ k i * t := by
      simp [norm_smul, Pi.norm_single, Real.norm_of_nonneg (zpow_pos two_pos (k i)).le,
        Real.norm_of_nonneg (zero_lt_one.trans ht.1).le]
    simp only [Finset.card_singleton, pow_one, hn, Complex.coe_smul, smul_smul]
    rw [mul_comm ((2 : ℝ) ^ k i) t,
      inv_mul_cancel_left₀ (ne_of_gt (zero_lt_one.trans ht.1))]

variable [CompleteSpace X] [CompleteSpace Y]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : ℝ≥0∞} {C B : ℝ≥0} {ι : Type*} [Fintype ι]

/-- A line Mihlin bound controls finite randomized dyadic copies on the open reference band,
with constant `B C`. Either fibre's Hilbert multiplier bound suffices. The derivative cuts
and arbitrary boundary values allowed by `MihlinBound` are retained. The frequency changes
may be independently affine, with either sign, and the dyadic scales may repeat. -/
theorem MihlinBound.randomized_line_cutoff_le
    {m : EuclideanSpace ℝ (Fin 1) → X →L[ℂ] Y} (hm : MihlinBound p.toReal m B)
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (k : ι → ℤ) (c d : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((Ioo (1 : ℝ) 2).indicator
        (fun t ↦ m ((2 : ℝ) ^ k i • EuclideanSpace.single (0 : Fin 1) t))
          (c i * ξ + d i)) (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      (B * C : ℝ≥0) * eLpNorm (fun z : ℝ × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  classical
  obtain ⟨cuts, D, K, hD, hK, hf⟩ := hm.exists_isMihlinFamily
  let q (i : ι) (t : ℝ) := m ((2 : ℝ) ^ k i • EuclideanSpace.single (0 : Fin 1) t)
  obtain ⟨s, hs, hreg⟩ := exists_countable_line_cuts cuts k
  have hcont (i : ι) : ContinuousOn (q i) (Ioo (1 : ℝ) 2) :=
    (hm.continuousOn (k i) (fun _ ↦ 3) (by simp)).comp
      (by
        have hl : Continuous (fun t : ℝ ↦ (2 : ℝ) ^ k i •
            (PiLp.singleLI (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) t) := by
          simpa only [Pi.smul_def] using
            ((PiLp.singleLI (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).continuous.const_smul
              ((2 : ℝ) ^ k i))
        simpa only [PiLp.singleLI_apply] using hl.continuousOn)
      (fun t ht ↦ line_mem_open_whitney ht _)
  have hd (i : ι) (t : ℝ) (ht : t ∈ Ioo (1 : ℝ) 2 \ s) :
      HasDerivAt (q i)
        ((2 : ℝ) ^ k i • D {0} ((2 : ℝ) ^ k i • EuclideanSpace.single (0 : Fin 1) t)) t := by
    simpa only [hD, q] using hasDerivAt_line_dilate hf (hreg t ht i)
  have hpR : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hae : ∀ᵐ t ∂volume.restrict (Ioo (1 : ℝ) 2), t ∈ Ioo (1 : ℝ) 2 \ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (hs.ae_notMem volume)] with t ht hts using ⟨ht, hts⟩
  have hvalues : ∀ᵐ t ∂volume.restrict (Ioo (1 : ℝ) 2),
      RadBound p.toReal (range (fun i ↦ q i t)) (K ∅) := by
    filter_upwards [hae] with t ht
    refine (hf.radBound ∅ (EuclideanSpace.single (0 : Fin 1) t)).mono ?_ le_rfl
    rintro _ ⟨i, rfl⟩
    exact ⟨k i, hreg t ht i, by simp [q, hD]⟩
  have hderiv : ∀ᵐ t ∂volume.restrict (Ioo (1 : ℝ) 2),
      RadBound p.toReal (range (fun i ↦ deriv (q i) t)) (K {0}) := by
    filter_upwards [hae] with t ht
    have he : (fun i ↦ deriv (q i) t) = (fun i ↦ (2 : ℝ) ^ k i •
        D {0} ((2 : ℝ) ^ k i • EuclideanSpace.single (0 : Fin 1) t)) :=
      funext fun i ↦ (hd i t ht).deriv
    rw [he]
    exact radBound_line_dilate hpR hf ht.1 (hreg t ht)
  have hb := eLpNorm_sum_fourierInv_open_affine_operator_cutoff_le_of_radBound_deriv
    (ν := ν) hH hp hp_top hs q hcont (fun i t ht ↦ (hd i t ht).differentiableAt)
    (radBound_range_of_ae isOpen_Ioo hpR
      (fun i x ↦ (hcont i).clm_apply continuousOn_const) hvalues) hderiv c d hc g hg hgp
  have hsum : K ∅ + K {0} ≤ B := by
    have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    simpa [hu] using hK
  have hn : Real.toNNReal ((2 : ℝ) - 1) = 1 := by norm_num
  simp only [hn, one_mul] at hb
  have hBC : (((K ∅ + K {0}) * C : ℝ≥0) : ℝ≥0∞) ≤ (B * C : ℝ≥0) := by
    exact_mod_cast mul_le_mul_of_nonneg_right hsum C.val_nonneg
  exact hb.trans (mul_le_mul' hBC le_rfl)

end TauCeti
