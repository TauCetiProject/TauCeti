/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.Line
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Steinhaus
public import TauCeti.Probability.Distributions.Steinhaus.InfinitePi
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.Analysis.Fourier.Multiplier.OperatorNorm
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.ProjectionFamily
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.Analysis.Normed.Module.UMD.ScalarField
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Sharp Littlewood–Paley series on the line

For a UMD space and `1 < p < ∞`, the signed dyadic projections reconstruct every
Bochner Lᵖ input unconditionally. Their randomization by independent uniform phases
converges over arbitrary finite subsets in the product Lᵖ norm and gives an equivalent
norm. The constants in both directions are `18 h β` for the homogeneous decomposition
and `19 h β` when all negative scales are combined into one central interval.
Here `h` is the line Hilbert transform norm and `β` is the complex UMD constant.

The finite estimates on inverse Fourier data come from
`TauCeti.Analysis.Fourier.LittlewoodPaley.Line`. The pointwise moment identity turns
them into continuous norm inequalities on the entire space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 5.3.24.
-/

public noncomputable section

open MeasureTheory Function Filter
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {B C : ℝ≥0}

open fourierInvLpDomain in
/-- The two-sided finite estimates for any bounded realizations of distinct signed
dyadic projections, acting on arbitrary Bochner Lᵖ inputs. -/
theorem FourierMultiplierBound.steinhausMoment_bounds_dyadicLineBand
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 < p)
    {n : ℕ} {b : Fin n → Bool × ℤ} (hb : Injective b)
    (T : Fin n → Lp X (.ofReal p) (volume : Measure ℝ) →L[ℂ] Lp X (.ofReal p) volume)
    (hT : ∀ i (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) (.ofReal p) volume),
      (T i (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume] 𝓕⁻ ((dyadicLineBand (b i)).indicator a))
    (f : Lp X (.ofReal p) (volume : Measure ℝ)) :
    steinhausMoment p (fun i ↦ T i f) ≤ 18 * C * B * ‖f‖ ∧
      ‖∑ i, T i f‖ ≤ 18 * C * B * steinhausMoment p (fun i ↦ T i f) := by
  have hc : Continuous (fun x ↦ steinhausMoment p (fun i ↦ T i x)) :=
    (continuous_steinhausMoment hp.le n).comp (continuous_pi fun i ↦ (T i).continuous)
  have hs : Continuous (fun x ↦ ‖∑ i, T i x‖) := by fun_prop
  let k := 18 * (C : ℝ) * B
  refine (denseRange_toLp (V := ℝ) (X := X) ENNReal.ofReal_ne_top).induction_on f
    ((isClosed_le hc (continuous_const (y := k) |>.mul continuous_norm)).inter
      (isClosed_le hs (continuous_const (y := k) |>.mul hc))) ?_
  intro a
  let g (i) := (dyadicLineBand (b i)).indicator (a : ℝ → X)
  have he (i) : ⇑(T i (toLp a)) =ᵐ[volume] 𝓕⁻ (g i) := by
    rw [toLp_def]
    exact hT i a (integrable a) (memLp a)
  have hm := ofReal_steinhausMoment_Lp (fun i ↦ T i (toLp a)) he
  have hi (i) : Integrable (g i) :=
    (integrable a).indicator (isOpen_dyadicLineBand _).measurableSet
  have hsupp (i) : ∀ᵐ ξ, ξ ∉ dyadicLineBand (b i) → g i ξ = 0 :=
    .of_forall fun _ hξ ↦ Set.indicator_of_notMem hξ _
  have hsum : ⇑(∑ i, T i (toLp a)) =ᵐ[volume] fun x ↦ ∑ i, 𝓕⁻ (g i) x := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr he] with x hx
    simp only [hx]
  have hu := h.eLpNorm_steinhausMoment_dyadicLineBand_le hB hp.le hb (integrable a) (memLp a)
  have hl := h.eLpNorm_sum_fourierInv_le_steinhausMoment_of_dyadicLineBand hB hp hb hi hsupp
    (fun i ↦ (Lp.memLp _).ae_eq (he i))
  rw [← hm] at hl hu
  rw [← eLpNorm_congr_ae (toLp_ae a), ← Lp.eNorm_def] at hu
  rw [← eLpNorm_congr_ae hsum, ← Lp.eNorm_def] at hl
  simpa only [ENNReal.toReal_ofReal (steinhausMoment_nonneg _), ENNReal.toReal_mul,
    ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_ofNat, toReal_eNorm] using
    And.intro (ENNReal.toReal_mono (by finiteness) hu) (ENNReal.toReal_mono (by finiteness) hl)

/-- The two-sided finite estimates with negative scales grouped into the central
interval. In each direction this adds at most `C * B`, the product of the Hilbert
transform bound and the complex UMD bound. -/
theorem FourierMultiplierBound.steinhausMoment_bounds_inhomogeneousLineBand
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 < p)
    (D : ProjectionFamily (Option (Bool × ℕ)) ℂ (Lp X (.ofReal p) (volume : Measure ℝ)))
    (hD : ∀ i (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) (.ofReal p) volume),
      (D.component i (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume]
        𝓕⁻ ((inhomogeneousLineBand i).indicator a))
    {n : ℕ} (b : Fin n → Option (Bool × ℕ)) (hb : Injective b) (f : Lp X (.ofReal p) volume) :
    steinhausMoment p (fun i ↦ D.component (b i) f) ≤ 19 * C * B * ‖f‖ ∧
      ‖∑ i, D.component (b i) f‖ ≤
        19 * C * B * steinhausMoment p (fun i ↦ D.component (b i) f) := by
  have hlow : ‖D.component none‖ ≤ (C : ℝ) * B := by
    cases subsingleton_or_nontrivial X
    · have : Subsingleton (Lp X (.ofReal p) (volume : Measure ℝ)) :=
        (subsingleton_Lp_iff ENNReal.ofReal_ne_top).mpr (.inl ‹_›)
      rw [Subsingleton.elim (D.component none) 0, norm_zero]
      positivity
    have h1 := hB.one_le (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
    refine le_trans ?_ (le_mul_of_one_le_right C.coe_nonneg (by exact_mod_cast h1))
    have hI := h.intervalProjection_of_hilbert Fact.out (-1) 1
    have he := (D.component none).opENorm_eq_fourierMultiplierNorm ENNReal.ofReal_ne_top
      hI.isFourierSymbol (by
        intro a ha hap
        rw [intervalProjectionSymbol_apply_eq_indicator]
        simpa only [inhomogeneousLineBand_none] using hD none a ha hap)
    simpa only [toReal_eNorm, ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top (he.trans_le hI.norm_le)
  rw [show 19 * (C : ℝ) * B = C * B + ↑(18 * C * B : ℝ≥0) by push_cast; ring]
  refine D.steinhausMoment_bounds_of_ne hp.le none hlow ?_ b hb f
  intro m c hc hne y
  choose t ht using fun i ↦ Option.ne_none_iff_exists'.mp (hne i)
  have ht' : Injective (fun i ↦ ((t i).1, ((t i).2 : ℤ))) := by
    intro i j hij
    apply hc
    rw [ht, ht]
    simpa [Prod.ext_iff] using hij
  simp only [NNReal.coe_mul, NNReal.coe_ofNat]
  refine h.steinhausMoment_bounds_dyadicLineBand hB hp ht' (fun i ↦ D.component (c i)) ?_ y
  intro i a ha hap
  simpa only [ht, inhomogeneousLineBand_some] using hD (c i) a ha hap

/-- **Sharp Littlewood–Paley series on the line.** The homogeneous signed bands and
the inhomogeneous bands with a single low interval both give unconditional projection
decompositions on the whole Bochner space. With one independent phase for each band,
the randomized series converges over all finite subsets in the product Lᵖ norm and
satisfies both estimates with constants `18 h β` and `19 h β`, respectively. -/
theorem exists_unconditional_dyadicLineBand_and_inhomogeneousLineBand
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) :
    let K := (fourierMultiplierNorm (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)).toNNReal *
        (UMD.beta ℂ X (.ofReal p)).toNNReal
    let estimate := fun (ι : Type) (S : ι → Set ℝ) (A : ℝ≥0) ↦
      let ν := Measure.infinitePi fun _ : ι ↦ (volume : Measure (AddCircle (1 : ℝ)))
      ∃ D : ProjectionFamily ι ℂ (Lp X (.ofReal p) (volume : Measure ℝ)),
        (∀ i (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) (.ofReal p) volume),
          (D.component i (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume] 𝓕⁻ ((S i).indicator a)) ∧
        D.Unconditional ∧ D.HasPhaseSeriesBounds ν (fun i ω ↦ (ω i).toCircle) A A
    estimate _ dyadicLineBand (18 * K) ∧ estimate _ inhomogeneousLineBand (19 * K) := by
  have hp1 := ENNReal.one_le_ofReal.mpr hp.le
  have hB := UMD.cubeBound_beta_toNNReal ((UMD.beta_complex_ne_top_iff_real hp1).mpr hX)
  have hr := hB.randomBound hp1 ENNReal.ofReal_ne_top
  have hH := (fourierMultiplierBound_hilbert_two_mul_of_randomBound
    (hr false) (hr true) ENNReal.ofReal_ne_top).norm_le.trans_lt ENNReal.coe_lt_top
  have h := fourierMultiplierBound_norm_toNNReal hH.ne
  have ht := ENNReal.one_lt_ofReal.mpr hp
  intro K estimate
  constructor
  · obtain ⟨D, _, hd, hD⟩ := h.exists_intervalProjectionFamily ht ENNReal.ofReal_ne_top
      exists_dyadicLineBand_eq_Ioo pairwise_disjoint_dyadicLineBand
      (fun _ hK ↦ hK.exists_finset_dyadicLineBand_cover_ae)
    refine ⟨D, hD, ?_⟩
    refine D.unconditional_and_hasPhaseSeriesBounds_of_steinhausMoment_bounds
      (p := p) (A := 18 * K) (B := 18 * K) hd ?_
      (independentPhases_infinitePi_addCircle (ι := Bool × ℤ))
    intro n b hb f
    simpa only [K, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc] using
      h.steinhausMoment_bounds_dyadicLineBand hB hp hb (fun i ↦ D.component (b i))
        (fun i ↦ hD (b i)) f
  · have hi (i) : ∃ a b, inhomogeneousLineBand i = Set.Ioo a b := by
      cases i with
      | none => exact ⟨_, _, inhomogeneousLineBand_none⟩
      | some b => rw [inhomogeneousLineBand_some]; exact exists_dyadicLineBand_eq_Ioo _
    obtain ⟨D, _, hd, hD⟩ := h.exists_intervalProjectionFamily ht ENNReal.ofReal_ne_top
      hi pairwise_disjoint_inhomogeneousLineBand
      (fun _ hK _ ↦ hK.exists_finset_inhomogeneousLineBand_cover_ae)
    refine ⟨D, hD, ?_⟩
    refine D.unconditional_and_hasPhaseSeriesBounds_of_steinhausMoment_bounds
      (p := p) (A := 19 * K) (B := 19 * K) hd ?_
      (independentPhases_infinitePi_addCircle (ι := Option (Bool × ℕ)))
    intro n b hb f
    simpa only [K, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc] using
      h.steinhausMoment_bounds_inhomogeneousLineBand hB hp D hD b hb f

end TauCeti
