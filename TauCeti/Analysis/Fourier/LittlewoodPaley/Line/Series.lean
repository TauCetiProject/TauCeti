/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.Line
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Steinhaus
import TauCeti.Analysis.Fourier.Multiplier.OperatorNorm
import TauCeti.Analysis.Fourier.Multiplier.SymbolLowerBound
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.ProjectionFamily
import TauCeti.Analysis.Normed.Module.SteinhausSum.Fubini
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

private theorem FourierMultiplierBound.centralLineBand_bounds [Nontrivial X]
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B)
    (T : Lp X (.ofReal p) (volume : Measure ℝ) →L[ℂ] Lp X (.ofReal p) volume)
    (hT : ∀ (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) (.ofReal p) volume),
      (T (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume] 𝓕⁻ ((inhomogeneousLineBand none).indicator a)) :
    1 ≤ (C : ℝ) * B ∧ ‖T‖ ≤ (C : ℝ) * B := by
  have hp0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ ENNReal.ofReal p)).ne'
  have hB1 : 1 ≤ (B : ℝ) := by exact_mod_cast hB.one_le hp0
  have hI := h.intervalProjection_of_hilbert Fact.out (-1) 1
  have hCB : 1 ≤ (C : ℝ) * B := by
    obtain ⟨M, hM⟩ := (isFourierSymbol_iff.mp hI.isFourierSymbol).1
    have hm := (stronglyMeasurable_intervalProjectionSymbol (X := X) (-1) 1).aestronglyMeasurable
      (μ := volume)
    have ha := ae_norm_symbol_le_of_fourierInv_bound (C := C) hp0
      ((memLp_top_of_bound hm M hM).locallyIntegrable le_top)
      (fun a ha hap _ ↦ (hI.memLp_and_eLpNorm_le ha hap).2)
    obtain ⟨ξ, hξ, hle⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_Ioo.measure_ne_zero volume (Set.nonempty_Ioo.mpr (by norm_num : (-1 : ℝ) < 1)))
      (ae_restrict_of_ae ha)
    rw [intervalProjectionSymbol_apply, ite_eq_left (Set.mem_Ioo.mp hξ),
      ContinuousLinearMap.norm_id] at hle
    exact one_le_mul_of_one_le_of_one_le hle hB1
  have hlow : ‖T‖ ≤ (C : ℝ) * B := by
    refine le_trans ?_ (le_mul_of_one_le_right C.coe_nonneg hB1)
    have he := T.opENorm_eq_fourierMultiplierNorm ENNReal.ofReal_ne_top
      hI.isFourierSymbol (by
        intro a ha hap
        rw [intervalProjectionSymbol_apply_eq_indicator]
        simpa only [inhomogeneousLineBand_none] using hT a ha hap)
    simpa only [toReal_eNorm, ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top (he.trans_le hI.norm_le)
  exact ⟨hCB, hlow⟩

/-- Two-sided finite estimates for any bounded realizations of distinct inhomogeneous
bands. Adjoining the central interval adds at most `C * B` in each direction, the
product of the Hilbert transform bound and the complex UMD bound. -/
theorem FourierMultiplierBound.steinhausMoment_bounds_inhomogeneousLineBand
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 < p)
    {n : ℕ} {b : Fin n → Option (Bool × ℕ)} (hb : Injective b)
    (T : Fin n → Lp X (.ofReal p) (volume : Measure ℝ) →L[ℂ] Lp X (.ofReal p) volume)
    (hT : ∀ i (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) (.ofReal p) volume),
      (T i (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume]
        𝓕⁻ ((inhomogeneousLineBand (b i)).indicator a))
    (f : Lp X (.ofReal p) (volume : Measure ℝ)) :
    steinhausMoment p (fun i ↦ T i f) ≤ 19 * C * B * ‖f‖ ∧
      ‖∑ i, T i f‖ ≤ 19 * C * B * steinhausMoment p (fun i ↦ T i f) := by
  have high {m : ℕ} (c : Fin m → Fin n) (hc : Injective c)
      (hne : ∀ i, b (c i) ≠ none) (y : Lp X (.ofReal p) (volume : Measure ℝ)) :
      steinhausMoment p (fun i ↦ T (c i) y) ≤ 18 * C * B * ‖y‖ ∧
        ‖∑ i, T (c i) y‖ ≤ 18 * C * B * steinhausMoment p (fun i ↦ T (c i) y) := by
    choose t ht using fun i ↦ Option.ne_none_iff_exists'.mp (hne i)
    have ht' : Injective (fun i ↦ ((t i).1, ((t i).2 : ℤ))) := by
      intro i j hij
      apply hc
      apply hb
      rw [ht, ht]
      simpa [Prod.ext_iff] using hij
    refine h.steinhausMoment_bounds_dyadicLineBand hB hp ht' (fun i ↦ T (c i)) ?_ y
    intro i a ha hap
    simpa only [ht, inhomogeneousLineBand_some] using hT (c i) a ha hap
  by_cases hj : ∃ j, b j = none
  swap
  · obtain ⟨hu, hl⟩ := high id injective_id (not_exists.mp hj) f
    have hle : 18 * (C : ℝ) * B ≤ 19 * C * B := by gcongr; norm_num
    exact ⟨hu.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
      hl.trans (mul_le_mul_of_nonneg_right hle (steinhausMoment_nonneg _))⟩
  obtain ⟨j, hj⟩ := hj
  cases subsingleton_or_nontrivial X
  · have : Subsingleton (Lp X (.ofReal p) (volume : Measure ℝ)) :=
      (subsingleton_Lp_iff ENNReal.ofReal_ne_top).mpr (.inl ‹_›)
    rw [Subsingleton.elim f 0]
    simp [← Pi.zero_def]
  obtain ⟨hCB, hlow⟩ := h.centralLineBand_bounds hB (T j) (by rw [← hj]; exact hT j)
  rw [show 19 * (C : ℝ) * B = C * B + ↑(18 * C * B : ℝ≥0) by push_cast; ring]
  refine And.imp_right (fun hs ↦ hs.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left hCB _) (steinhausMoment_nonneg _)))
    (steinhausMoment_bounds_of_forall_ne T hp.le j hlow ?_ id injective_id f)
  intro m c hc hne y
  simp only [NNReal.coe_mul, NNReal.coe_ofNat]
  exact high c hc (fun i he ↦ hne i (hb (he.trans hj.symm))) y

/-- **Sharp Littlewood–Paley series on the line.** The homogeneous signed bands and
the inhomogeneous bands with a single low interval both give unconditional projection
decompositions on the whole Bochner space. With one independent phase for each band,
the randomized series converges over all finite subsets in the product Lᵖ norm and
satisfies both estimates with constants `18 h β` and `19 h β`, respectively. -/
theorem exists_unconditional_and_hasPhaseSeriesBounds_lineBand
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) :
    let K := (fourierMultiplierNorm (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)).toNNReal *
        (UMD.beta ℂ X (.ofReal p)).toNNReal
    let estimate := fun (ι : Type) (S : ι → Set ℝ) (A : ℝ≥0) ↦
      let ν := Measure.infinitePi fun _ : ι ↦ (volume : Measure (AddCircle (1 : ℝ)))
      ∃ D : ProjectionFamily ι ℂ (Lp X (.ofReal p) (volume : Measure ℝ)),
        (∀ i (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) (.ofReal p) volume),
          (D.component i (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume] 𝓕⁻ ((S i).indicator a)) ∧
        D.Unconditional ∧ HasPhaseSeriesBounds D.component ν (fun i ω ↦ ((ω i).toCircle : ℂ)) A A
    estimate _ dyadicLineBand (18 * K) ∧ estimate _ inhomogeneousLineBand (19 * K) := by
  obtain ⟨h, hB⟩ := fourierMultiplierBound_hilbert_and_cubeBound_of_beta_ne_top
    (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top hX
  have ht := ENNReal.one_lt_ofReal.mpr hp
  have aeIoo {s : Set ℝ} (hs : ∃ a b, s = Set.Ioo a b) : ∃ a b, s =ᵐ[volume] Set.Ioo a b := by
    obtain ⟨a, b, rfl⟩ := hs
    exact ⟨a, b, .rfl⟩
  intro K estimate
  constructor
  · obtain ⟨D, _, hd, hD⟩ := h.exists_intervalProjectionFamily ht ENNReal.ofReal_ne_top
      (fun i ↦ aeIoo (exists_dyadicLineBand_eq_Ioo i)) pairwise_disjoint_dyadicLineBand.aedisjoint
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
      (fun i ↦ aeIoo (hi i)) pairwise_disjoint_inhomogeneousLineBand.aedisjoint
      (fun _ hK _ ↦ hK.exists_finset_inhomogeneousLineBand_cover_ae)
    refine ⟨D, hD, ?_⟩
    refine D.unconditional_and_hasPhaseSeriesBounds_of_steinhausMoment_bounds
      (p := p) (A := 19 * K) (B := 19 * K) hd ?_
      (independentPhases_infinitePi_addCircle (ι := Option (Bool × ℕ)))
    intro n b hb f
    simpa only [K, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc] using
      h.steinhausMoment_bounds_inhomogeneousLineBand hB hp hb (fun i ↦ D.component (b i))
        (fun i ↦ hD (b i)) f

end TauCeti
