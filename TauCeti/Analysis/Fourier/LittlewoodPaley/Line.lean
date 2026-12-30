/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Multiplier
public import TauCeti.Analysis.Fourier.Haar.Randomized
public import TauCeti.Analysis.Fourier.LittlewoodPaley.Series
public import TauCeti.Probability.Distributions.Steinhaus.InfinitePi
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.Analysis.Fourier.LittlewoodPaley.Duality
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Measure.Haar.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Sharp Littlewood–Paley estimates on the line

The positive and negative dyadic intervals give two-sided estimates for finite sums of
Banach-valued functions with integrable frequency data. Randomizing the bands by independent
uniform phases costs at most `18 h β` in either direction, where `h` is the line Hilbert
transform norm and `β` is the complex UMD constant at the same exponent.

Each half-line uses distinct dilates of the even Haar correlation. The deterministic
generation multiplier estimate controls their sum for every choice of phases. Removing
the Haar factors by
`FourierMultiplierBound.randomized_intervalProjection_le_shiftCorrelation_haarStep`
costs `9 h`. The two half-lines can use the same scales, so they are estimated separately.
For the reverse inequality, `eLpNorm_sum_fourierInv_le_of_dual_randomized_bound` uses the
upper estimate on the dual space for the reflected bands.

The full series theorem `sharpLittlewoodPaleyEstimate_line` gives convergence and two-sided
bounds on the entire Bochner space. Combining the low frequencies into one interval
costs at most one more Hilbert bound, giving the inhomogeneous constant `19 h β`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemmas 5.3.21–5.3.23 and Theorem 5.3.24.
-/

public noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal FourierTransform Pointwise

namespace TauCeti

/-- The open dyadic frequency band of scale `k` on the positive (`true`) or negative
(`false`) half-line. The omitted endpoints are null for Lebesgue measure. -/
def dyadicLineBand (b : Bool × ℤ) : Set ℝ :=
  {ξ | (if b.1 then ξ else -ξ) ∈ Ioo ((2 : ℝ) ^ b.2) (2 ^ (b.2 + 1))}

/-- Membership in a signed dyadic band, measured outwards from the origin. -/
@[simp]
theorem mem_dyadicLineBand {b : Bool × ℤ} {ξ : ℝ} :
    ξ ∈ dyadicLineBand b ↔ (if b.1 then ξ else -ξ) ∈
      Ioo ((2 : ℝ) ^ b.2) (2 ^ (b.2 + 1)) := Iff.rfl

/-- Each signed dyadic band is open. -/
theorem isOpen_dyadicLineBand (b : Bool × ℤ) : IsOpen (dyadicLineBand b) := by
  exact isOpen_Ioo.preimage (f := fun ξ : ℝ ↦ if b.1 then ξ else -ξ) (by split <;> fun_prop)

/-- Reflection interchanges the two bands of each scale. -/
@[simp]
theorem neg_dyadicLineBand (b : Bool × ℤ) :
    -dyadicLineBand b = dyadicLineBand (!b.1, b.2) := by
  ext ξ
  cases b with | mk s k => cases s <;> simp

/-- Distinct signed dyadic bands are disjoint, including adjacent scales. -/
theorem pairwise_disjoint_dyadicLineBand : Pairwise (Disjoint on dyadicLineBand) := by
  rintro ⟨s, k⟩ ⟨t, l⟩ h
  refine disjoint_left.mpr fun x hx hy ↦ h ?_
  simp only [mem_dyadicLineBand, mem_Ioo] at hx hy
  have he : s = t := by
    have hk : 0 < (2 : ℝ) ^ k := by positivity
    have hl : 0 < (2 : ℝ) ^ l := by positivity
    split_ifs at hx hy <;> grind
  subst t
  have hkl : k = l := by
    have hmono : Monotone (fun n : ℤ ↦ (2 : ℝ) ^ n) :=
      (zpow_right_strictMono₀ one_lt_two).monotone
    exact hmono.pairwise_disjoint_on_Ioo_succ.eq fun hd ↦ disjoint_left.mp hd hx hy
  rw [hkl]

/-- Almost every real frequency belongs to exactly one signed dyadic band. -/
theorem ae_existsUnique_mem_dyadicLineBand : ∀ᵐ ξ : ℝ, ∃! b, ξ ∈ dyadicLineBand b := by
  have he : ∀ᵐ ξ : ℝ, ∀ k : ℤ, |ξ| ≠ (2 : ℝ) ^ k := by
    refine ae_all_iff.mpr fun k ↦ ?_
    filter_upwards [volume.ae_ne ((2 : ℝ) ^ k), volume.ae_ne (-(2 : ℝ) ^ k)] with ξ hp hn
    exact fun h ↦ (eq_or_eq_neg_of_abs_eq h).elim hp hn
  filter_upwards [volume.ae_ne (0 : ℝ), he] with ξ hξ h
  obtain ⟨k, hk⟩ := exists_mem_Ico_zpow (abs_pos.mpr hξ) (one_lt_two : (1 : ℝ) < 2)
  have ht : |ξ| ∈ Ioo ((2 : ℝ) ^ k) (2 ^ (k + 1)) := ⟨hk.1.lt_of_ne (h k).symm, hk.2⟩
  have hm : ξ ∈ dyadicLineBand (decide (0 ≤ ξ), k) := by
    by_cases hξ' : 0 ≤ ξ
    · simpa [hξ', abs_of_nonneg hξ'] using ht
    · simpa [hξ', abs_of_neg (not_le.mp hξ')] using ht
  exact ⟨_, hm, fun _ hb ↦ pairwise_disjoint_dyadicLineBand.eq fun hd ↦
    disjoint_left.mp hd hb hm⟩

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} {B C : ℝ≥0} {g : ℝ → X}

private theorem UMD.CubeBound.eLpNorm_sum_smul_signed_haar_le [Fintype ι]
    (hB : UMD.CubeBound ℂ X p B) (hp : 1 ≤ p) (ht : p ≠ ∞)
    (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) p volume)
    (b : ι → Bool × ℤ) (hb : Function.Injective b) (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    eLpNorm (fun x ↦ ∑ i, c i • 𝓕⁻ (fun ξ ↦
      𝓕 (fun t ↦ (shiftCorrelation (E := ℝ) haarStep t : ℂ))
        ((2 : ℝ) ^ (-((b i).2 + 1)) * ξ) • g ξ) x) p volume ≤
      (2 * B : ℝ≥0) * eLpNorm (𝓕⁻ g) p volume := by
  let j (i : ι) := -((b i).2 + 1)
  let F (i : ι) (x : ℝ) := c i • 𝓕⁻ (fun ξ ↦
    𝓕 (fun t ↦ (shiftCorrelation (E := ℝ) haarStep t : ℂ)) ((2 : ℝ) ^ j i * ξ) • g ξ) x
  have h (u : Bool) : eLpNorm (fun x ↦ ∑ i with (b i).1 = u, F i x) p volume ≤
      B * eLpNorm (𝓕⁻ g) p volume := by
    have hj : InjOn j ↑(Finset.univ.filter fun i ↦ (b i).1 = u) := by
      intro i hi k hk hik
      apply hb
      exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm)
        (by simpa only [j, neg_inj, add_left_inj] using hik)
    simpa only [F, fourierInv_smul_fourier_shiftCorrelation_haarStep hg (zpow_pos two_pos _),
      mul_one] using hB.eLpNorm_sum_smul_dyadic_convolution_haarStep_le hp ht hgp
        zero_lt_one _ j hj c (fun i _ ↦ hc i)
  have he (x : ℝ) : ∑ i, F i x = (∑ i with (b i).1 = true, F i x) +
      ∑ i with (b i).1 = false, F i x := by
    simpa using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ (b i).1 = true) (fun i ↦ F i x)).symm
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat, two_mul, add_mul]
  refine le_of_eq_of_le ?_ ((eLpNorm_add_le hp).trans (add_le_add (h true) (h false)))
  exact congrArg (fun u ↦ eLpNorm u p volume) (funext he)

omit [CompleteSpace X] in
private theorem intervalProjectionSymbol_signed_dyadic (b : Bool × ℤ) (g : ℝ → X) :
    (fun ξ ↦ intervalProjectionSymbol X (1 / 2) 1
      ((if b.1 then (2 : ℝ) ^ (-(b.2 + 1)) else -(2 : ℝ) ^ (-(b.2 + 1))) * ξ + 0)
      (g ξ)) = (dyadicLineBand b).indicator g := by
  funext ξ
  have he (x : ℝ) : 1 / 2 < (2 : ℝ) ^ (-(b.2 + 1)) * x ∧
      (2 : ℝ) ^ (-(b.2 + 1)) * x < 1 ↔ x ∈ Ioo ((2 : ℝ) ^ b.2) (2 ^ (b.2 + 1)) := by
    rw [zpow_neg, ← div_eq_inv_mul, lt_div_iff₀ (by positivity),
      div_lt_iff₀ (by positivity), one_mul, zpow_add₀ (by norm_num), zpow_one, mem_Ioo]
    ring_nf
  simp only [add_zero, intervalProjectionSymbol_apply, Set.indicator, mem_dyadicLineBand]
  split <;> simp only [neg_mul, ← mul_neg, he] <;> split <;> simp

private theorem fourier_shiftCorrelation_signed (s : Bool) (r ξ : ℝ) :
    𝓕 (fun t ↦ (shiftCorrelation (E := ℝ) haarStep t : ℂ))
        ((if s then r else -r) * ξ + 0) =
      𝓕 (fun t ↦ (shiftCorrelation (E := ℝ) haarStep t : ℂ)) (r * ξ) := by
  rw [← fourier_shiftCorrelation_haarStep_abs, add_zero, abs_mul]
  split <;> simp [← abs_mul]

/-- **Sharp upper estimate on the line.** Any finite selection of distinct signed dyadic
bands has randomized projection bound `18 C B` on the full inverse Fourier core, for a
Hilbert bound `C` and complex UMD cube bound `B`. -/
theorem FourierMultiplierBound.randomized_dyadicLineBand_le [Fintype ι]
    {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X p B) (hp : 1 ≤ p) (ht : p ≠ ∞)
    (b : ι → Bool × ℤ) (hb : Injective b) (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ ((dyadicLineBand (b i)).indicator g) z.1) p (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (18 * C * B : ℝ≥0) * eLpNorm (𝓕⁻ g) p volume := by
  let r (i : ι) := (2 : ℝ) ^ (-((b i).2 + 1))
  let c (i : ι) := if (b i).1 then r i else -r i
  have hr (i : ι) : 0 < r i := zpow_pos two_pos _
  have hc (i : ι) : c i ≠ 0 := by unfold c; split <;> simp [(hr i).ne']
  let F (i : ι) := 𝓕⁻ (fun ξ ↦
    𝓕 (fun t ↦ (shiftCorrelation (E := ℝ) haarStep t : ℂ)) (r i * ξ) • g ξ)
  have hF (i : ι) : MemLp (F i) p volume := by
    unfold F
    rw [fourierInv_smul_fourier_shiftCorrelation_haarStep hg (hr i)]
    apply Integrable.memLp_convolution _ _ hgp hp
    simpa only [Module.finrank_self, pow_one, smul_eq_mul, div_eq_inv_mul] using
      (integrable_shiftCorrelation integrable_haarStep).inv_pow_finrank_smul_comp_inv_smul (r i)
  have hcut := h.randomized_intervalProjection_le_shiftCorrelation_haarStep (ν := ν)
    hp c (fun _ ↦ 0) hc (fun _ ↦ g) (fun _ ↦ hg) (by
      intro i
      simp only [c, fourier_shiftCorrelation_signed]
      exact hF i)
  simp only [c, r, intervalProjectionSymbol_signed_dyadic, fourier_shiftCorrelation_signed] at hcut
  refine hcut.trans ?_
  have hprod : AEStronglyMeasurable (fun z : ℝ × (ι → Circle) ↦ ∑ i,
      (z.2 i : ℂ) • F i z.1) (volume.prod (Measure.pi fun _ ↦ ν)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (by fun_prop : Continuous (fun z : ι → Circle ↦ (z i : ℂ))).aestronglyMeasurable.comp_snd.smul
        (hF i).aestronglyMeasurable.comp_fst
  have he : 18 * C * B = 9 * C * (2 * B) := by ring
  rw [he, ENNReal.coe_mul (9 * C), mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm_left hprod]
  refine (eLpNorm_mono_eNorm hprod.eLpNorm_prod_left
    (g := fun _ ↦ (2 * B : ℝ≥0) * eLpNorm (𝓕⁻ g) p volume) fun ω ↦ ?_).trans_eq ?_
  · simp only [eNorm_eq_self]
    exact hB.eLpNorm_sum_smul_signed_haar_le hp ht hg hgp b hb (fun i ↦ ω i) (by simp)
  · simp [eLpNorm_const' _ (zero_lt_one.trans_le hp).ne' ht]

variable {n : ℕ} {a : Fin n → ℝ → X} {b : Fin n → Bool × ℤ}

/-- The sharp upper estimate in terms of pointwise Steinhaus moments. It applies to
integrable frequency data without any support assumption. -/
theorem FourierMultiplierBound.eLpNorm_steinhausMoment_dyadicLineBand_le {p : ℝ}
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 ≤ p)
    (hb : Injective b) (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) (.ofReal p) volume) :
    eLpNorm (fun x ↦ steinhausMoment p
      (fun i ↦ 𝓕⁻ ((dyadicLineBand (b i)).indicator g) x)) (.ofReal p) volume ≤
      (18 * C * B : ℝ≥0) * eLpNorm (𝓕⁻ g) (.ofReal p) volume := by
  let ν := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
  have ht := h.randomized_dyadicLineBand_le (ν := ν) hB (ENNReal.one_le_ofReal.mpr hp)
    ENNReal.ofReal_ne_top b hb hg hgp
  have hc (i) := (hg.indicator (isOpen_dyadicLineBand (b i)).measurableSet).continuous_fourierInv
  have hm : Continuous (fun z : ℝ × (Fin n → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ ((dyadicLineBand (b i)).indicator g) z.1) := by fun_prop
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hm.aestronglyMeasurable] at ht
  refine le_of_eq_of_le (eLpNorm_congr_eNorm_ae
    ((continuous_steinhausMoment hp n).comp (continuous_pi hc)).aestronglyMeasurable
    hm.aestronglyMeasurable.eLpNorm_prod_right ?_) ht
  filter_upwards with x
  rw [Real.eNorm_of_nonneg (steinhausMoment_nonneg _), eNorm_eq_self,
    (independentPhases_pi ν).eLpNorm_sum_smul_eq_ofReal_steinhausMoment (Equiv.refl _)]
  simp

/-- Synthesis of functions with spectra in distinct signed dyadic bands costs
at most `18 C B` times the randomized norm. The bound uses the constants of the original
space at the original exponent. -/
theorem FourierMultiplierBound.eLpNorm_sum_fourierInv_le_steinhausMoment_of_dyadicLineBand {p : ℝ}
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 < p)
    (hb : Injective b) (ha : ∀ i, Integrable (a i))
    (hs : ∀ i, ∀ᵐ ξ, ξ ∉ dyadicLineBand (b i) → a i ξ = 0)
    (hap : ∀ i, MemLp (𝓕⁻ (a i)) (.ofReal p) volume) :
    eLpNorm (fun x ↦ ∑ i, 𝓕⁻ (a i) x) (.ofReal p) volume ≤
      (18 * C * B : ℝ≥0) * eLpNorm (fun x ↦ steinhausMoment p
        (fun i ↦ 𝓕⁻ (a i) x)) (.ofReal p) volume := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  obtain ⟨hdual, hBdual⟩ := h.hilbert_and_cubeBound_dual hB hpq
  refine eLpNorm_sum_fourierInv_le_of_dual_randomized_bound hpq
    (fun i ↦ (isOpen_dyadicLineBand (b i)).measurableSet) ?_ ha hs hap
  intro v hv _ hvq
  simp_rw [neg_dyadicLineBand]
  refine hdual.eLpNorm_steinhausMoment_dyadicLineBand_le
    hBdual hpq.symm.lt.le ?_ hv hvq
  intro i j hij
  apply hb
  simpa [Prod.ext_iff] using hij

/-- **Sharp Littlewood–Paley inequality on the line.** For a UMD space and `1 < p < ∞`,
a finite sum of inverse transforms of data supported in distinct signed dyadic bands and
its Steinhaus randomization control each other with constant `18 h β`. The hypothesis
is real-sign UMD, while the constant uses complex unimodular martingale transforms. -/
theorem eLpNorm_sum_fourierInv_le_and_eLpNorm_steinhausMoment_le_of_dyadicLineBand
    {p : ℝ} (hp : 1 < p)
    (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞)
    (hb : Injective b) (ha : ∀ i, Integrable (a i))
    (hs : ∀ i, ∀ᵐ ξ, ξ ∉ dyadicLineBand (b i) → a i ξ = 0)
    (hap : ∀ i, MemLp (𝓕⁻ (a i)) (.ofReal p) volume) :
    let K := 18 * fourierMultiplierNorm (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) * UMD.beta ℂ X (.ofReal p)
    let S := eLpNorm (fun x ↦ ∑ i, 𝓕⁻ (a i) x) (.ofReal p) volume
    let R := eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (a i) x)) (.ofReal p) volume
    S ≤ K * R ∧ R ≤ K * S := by
  obtain ⟨hβ, hB, hH, h⟩ := cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top
    (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top hX
  have hi : Integrable (∑ i, a i) := integrable_finsetSum' _ fun i _ ↦ ha i
  have he := Real.fourierInv_finsetSum Finset.univ (g := a) (fun i _ ↦ ha i)
  have hm : MemLp (𝓕⁻ (∑ i, a i)) (.ofReal p) volume := by
    rw [he]
    exact memLp_finsetSum' _ fun i _ ↦ hap i
  have hu := h.eLpNorm_steinhausMoment_dyadicLineBand_le hB hp.le hb hi hm
  have hl := h.eLpNorm_sum_fourierInv_le_steinhausMoment_of_dyadicLineBand hB hp hb ha hs hap
  simp only [Real.fourierInv_indicator_sum_of_pairwise_disjoint
    (B := fun i ↦ dyadicLineBand (b i))
    (pairwise_disjoint_dyadicLineBand.comp_of_injective hb) hs, he] at hu
  simp only [Finset.sum_fn, ENNReal.coe_mul, ENNReal.coe_ofNat,
    ENNReal.coe_toNNReal hH, ENNReal.coe_toNNReal hβ] at hu hl
  exact ⟨hl, hu⟩

section Series

private theorem abs_mem_Ioo_of_mem_dyadicLineBand {ξ : ℝ} {b : Bool × ℤ}
    (h : ξ ∈ dyadicLineBand b) : |ξ| ∈ Ioo ((2 : ℝ) ^ b.2) (2 ^ (b.2 + 1)) := by
  have hk : 0 < (2 : ℝ) ^ b.2 := by positivity
  rw [mem_dyadicLineBand] at h
  split at h
  · rwa [abs_of_pos (hk.trans h.1)]
  · rwa [abs_of_neg (neg_pos.mp (hk.trans h.1))]

/-- Only finitely many signed dyadic bands meet a compact set avoiding zero. -/
theorem finite_setOf_inter_dyadicLineBand_nonempty
    (K : Set ℝ) (hK : IsCompact K) (h0 : 0 ∉ K) :
    {b | (K ∩ dyadicLineBand b).Nonempty}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne continuous_abs.continuousOn
  obtain ⟨y, _, hmax⟩ := hK.exists_isMaxOn hne continuous_abs.continuousOn
  have hx0 : 0 < |x| := abs_pos.mpr (ne_of_mem_of_not_mem hx h0)
  refine (finite_univ.prod (finite_zpow_mul_mem_Icc (b := |y| * 2)
    one_lt_two two_pos hx0)).subset ?_
  rintro ⟨s, k⟩ ⟨t, ht, h⟩
  have htk := abs_mem_Ioo_of_mem_dyadicLineBand h
  rw [mem_Ioo, zpow_add_one₀ two_ne_zero] at htk
  exact ⟨mem_univ _, (hmin ht).trans htk.2.le,
    mul_le_mul_of_nonneg_right (htk.1.le.trans (hmax ht)) two_pos.le⟩

/-- Signed dyadic bands of nonnegative scale together with the single low band `(-1,1)`.
As for `dyadicLineBand`, all finite endpoints are omitted. -/
def inhomogeneousDyadicLineBand : Option (Bool × ℕ) → Set ℝ
  | none => Ioo (-1) 1
  | some (s, k) => dyadicLineBand (s, k)

@[simp]
theorem inhomogeneousDyadicLineBand_none :
    inhomogeneousDyadicLineBand none = Ioo (-1) 1 := (rfl)

@[simp]
theorem inhomogeneousDyadicLineBand_some (b : Bool × ℕ) :
    inhomogeneousDyadicLineBand (some b) = dyadicLineBand (b.1, b.2) := (rfl)

/-- All bands of the inhomogeneous partition are open. -/
theorem isOpen_inhomogeneousDyadicLineBand (b : Option (Bool × ℕ)) :
    IsOpen (inhomogeneousDyadicLineBand b) := by
  cases b
  · exact isOpen_Ioo
  · exact isOpen_dyadicLineBand _

/-- Reflection fixes the low band and exchanges the two signs at each positive frequency. -/
@[simp]
theorem neg_inhomogeneousDyadicLineBand (b : Option (Bool × ℕ)) :
    -inhomogeneousDyadicLineBand b =
      inhomogeneousDyadicLineBand (b.map fun i ↦ (!i.1, i.2)) := by
  cases b <;> simp [neg_Ioo]

private theorem dyadicLineBand_abs_lt_one_iff {ξ : ℝ} {b : Bool × ℤ}
    (h : ξ ∈ dyadicLineBand b) : |ξ| < 1 ↔ b.2 < 0 := by
  have hξ := abs_mem_Ioo_of_mem_dyadicLineBand h
  have hm := zpow_right_strictMono₀ (one_lt_two : (1 : ℝ) < 2)
  constructor
  · intro hlt
    exact hm.lt_iff_lt.mp (by simpa using hξ.1.trans hlt)
  · intro hlt
    exact hξ.2.trans_le (by simpa using hm.monotone (show b.2 + 1 ≤ 0 by omega))

-- Assign the low band an unused negative scale. Its coefficient is erased by phase
-- contraction before the low projection is added back.
private def highBandIndex : Option (Bool × ℕ) ↪ Bool × ℤ :=
  ((Embedding.refl Bool).prodMap Nat.castEmbedding).optionElim (true, -1) (by
    rintro ⟨⟨s, k⟩, h⟩
    have hk : (k : ℤ) = -1 := congrArg Prod.snd h
    omega)

private theorem highBandIndex_some (b : Bool × ℕ) :
    highBandIndex (some b) = (b.1, (b.2 : ℤ)) := by
  rcases b with ⟨s, k⟩
  simp [highBandIndex]

private theorem inhomogeneousDyadicLineBand_eq_highBand (b : Bool × ℕ) :
    inhomogeneousDyadicLineBand (some b) = dyadicLineBand (highBandIndex (some b)) := by
  rw [inhomogeneousDyadicLineBand_some, highBandIndex_some]

/-- The low interval and the signed bands of nonnegative scale are pairwise disjoint. -/
theorem pairwise_disjoint_inhomogeneousDyadicLineBand :
    Pairwise (Disjoint on inhomogeneousDyadicLineBand) := by
  have low (b : Bool × ℕ) : Disjoint (inhomogeneousDyadicLineBand none)
      (inhomogeneousDyadicLineBand (some b)) := by
    refine disjoint_left.mpr fun ξ hξ hb ↦ ?_
    rw [inhomogeneousDyadicLineBand_some] at hb
    rw [inhomogeneousDyadicLineBand_none, mem_Ioo, ← abs_lt,
      dyadicLineBand_abs_lt_one_iff hb] at hξ
    exact (Int.natCast_nonneg b.2).not_gt hξ
  rintro (_ | b) (_ | c) h
  · exact (h rfl).elim
  · exact low c
  · exact (low b).symm
  · simp only [onFun, inhomogeneousDyadicLineBand_eq_highBand]
    exact pairwise_disjoint_dyadicLineBand (highBandIndex.injective.ne h)

/-- Almost every real frequency lies in exactly one inhomogeneous band. -/
theorem ae_existsUnique_mem_inhomogeneousDyadicLineBand :
    ∀ᵐ ξ : ℝ, ∃! b, ξ ∈ inhomogeneousDyadicLineBand b := by
  filter_upwards [ae_existsUnique_mem_dyadicLineBand] with ξ h
  refine existsUnique_of_exists_of_unique ?_ fun _ _ hi hj ↦
    pairwise_disjoint_inhomogeneousDyadicLineBand.eq (not_disjoint_iff.mpr ⟨ξ, hi, hj⟩)
  obtain ⟨⟨s, k⟩, hk, _⟩ := h
  by_cases hn : k < 0
  · refine ⟨none, ?_⟩
    rw [inhomogeneousDyadicLineBand_none, mem_Ioo, ← abs_lt]
    exact (dyadicLineBand_abs_lt_one_iff hk).mpr hn
  · refine ⟨some (s, k.toNat), ?_⟩
    simpa only [inhomogeneousDyadicLineBand_some, Int.toNat_of_nonneg (not_lt.mp hn)] using hk

/-- A compact frequency set meets only finitely many inhomogeneous bands, even if it
contains zero. -/
theorem finite_setOf_inter_inhomogeneousDyadicLineBand_nonempty
    (K : Set ℝ) (hK : IsCompact K) :
    {b | (K ∩ inhomogeneousDyadicLineBand b).Nonempty}.Finite := by
  have h := finite_setOf_inter_dyadicLineBand_nonempty
    (K \ Ioo (-1) 1) (hK.diff isOpen_Ioo) (by simp)
  refine ((h.preimage highBandIndex.injective.injOn).insert none).subset ?_
  rintro (_ | ⟨s, j⟩) ⟨ξ, hξ, hb⟩
  · exact mem_insert _ _
  · have hh : ξ ∈ dyadicLineBand (s, (j : ℤ)) := by
      simpa only [inhomogeneousDyadicLineBand_some] using hb
    rw [inhomogeneousDyadicLineBand_eq_highBand] at hb
    refine mem_insert_of_mem _ ⟨ξ, ⟨hξ, ?_⟩, hb⟩
    rw [mem_Ioo, ← abs_lt, dyadicLineBand_abs_lt_one_iff hh]
    simp

variable {p : ℝ} {m : ℕ} {d : Fin m → Option (Bool × ℕ)}

omit [CompleteSpace X] in
private theorem steinhausMoment_inhomogeneousDyadicLineBand_le (hp : 1 ≤ p)
    (hd : Injective d) (g : ℝ → X) (x : ℝ) :
    steinhausMoment p (fun j ↦ 𝓕⁻ ((inhomogeneousDyadicLineBand (d j)).indicator g) x) ≤
      steinhausMoment p (fun j ↦ 𝓕⁻ ((dyadicLineBand (highBandIndex (d j))).indicator g) x) +
        ‖𝓕⁻ ((Ioo (-1 : ℝ) 1).indicator g) x‖ := by
  let v (j) := 𝓕⁻ ((dyadicLineBand (highBandIndex (d j))).indicator g) x
  let y := 𝓕⁻ ((Ioo (-1 : ℝ) 1).indicator g) x
  by_cases h : ∃ i, d i = none
  · obtain ⟨i, hi⟩ := h
    have he : (fun j ↦ 𝓕⁻ ((inhomogeneousDyadicLineBand (d j)).indicator g) x) =
        update v i ((0 : ℂ) • v i) + Pi.single i y := by
      funext j
      by_cases hj : j = i
      · simp [hj, hi, y]
      · obtain ⟨⟨s, k⟩, hsk⟩ := Option.ne_none_iff_exists'.mp (fun hz ↦ hj (hd (hz.trans hi.symm)))
        simp [hj, hsk, v, highBandIndex_some]
    rw [he]
    refine (steinhausMoment_add_le hp _ _).trans (add_le_add ?_ ?_)
    · exact steinhausMoment_update_smul_le hp v i (c := 0) (by simp)
    · exact (steinhausMoment_single (zero_lt_one.trans_le hp) i y).le
  · have he (j) : inhomogeneousDyadicLineBand (d j) = dyadicLineBand (highBandIndex (d j)) := by
      cases hj : d j with
      | none => exact (h ⟨j, hj⟩).elim
      | some b => exact inhomogeneousDyadicLineBand_eq_highBand b
    simp_rw [he]
    exact le_add_of_nonneg_right (norm_nonneg _)

/-- Randomizing a finite selection of inhomogeneous line bands costs at most `19 C B`.
The low interval contributes at most one additional Hilbert bound. -/
theorem FourierMultiplierBound.eLpNorm_steinhausMoment_inhomogeneousDyadicLineBand_le
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 ≤ p)
    (hd : Injective d) (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) (.ofReal p) volume) :
    eLpNorm (fun x ↦ steinhausMoment p
      (fun i ↦ 𝓕⁻ ((inhomogeneousDyadicLineBand (d i)).indicator g) x)) (.ofReal p) volume ≤
      (19 * C * B : ℝ≥0) * eLpNorm (𝓕⁻ g) (.ofReal p) volume := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · have hz (v : Fin m → X) : steinhausMoment p v = 0 := by
      rw [Subsingleton.elim v 0, steinhausMoment_zero]
    simp [hz]
  have hp1 := ENNReal.one_le_ofReal.mpr hp
  have hlo := (h.intervalProjection_of_hilbert hp1 (-1) 1).memLp_and_eLpNorm_le hg hgp
  rw [intervalProjectionSymbol_apply_eq_indicator] at hlo
  have hhi := h.eLpNorm_steinhausMoment_dyadicLineBand_le hB hp
    (highBandIndex.injective.comp hd) hg hgp
  have hc (i) := (hg.indicator
    (isOpen_inhomogeneousDyadicLineBand (d i)).measurableSet).continuous_fourierInv
  have hconst : 18 * C * B + C ≤ 19 * C * B := by
    calc
      _ ≤ 18 * C * B + C * B := by
        gcongr
        exact le_mul_of_one_le_right zero_le (hB.one_le (zero_lt_one.trans_le hp1).ne')
      _ = _ := by ring
  let L (x : ℝ) := ‖𝓕⁻ ((Ioo (-1 : ℝ) 1).indicator g) x‖
  let H (x : ℝ) := steinhausMoment p
    (fun j ↦ 𝓕⁻ ((dyadicLineBand (highBandIndex (d j))).indicator g) x)
  refine (eLpNorm_mono_real (g := H + L)
    ((continuous_steinhausMoment hp m).comp (continuous_pi hc)).aestronglyMeasurable
    (fun x ↦ ?_)).trans ((eLpNorm_add_le hp1).trans ?_)
  · rw [Function.comp_apply, Real.norm_of_nonneg (steinhausMoment_nonneg _)]
    exact steinhausMoment_inhomogeneousDyadicLineBand_le hp hd g x
  · unfold L
    rw [eLpNorm_norm _ hlo.1.aestronglyMeasurable]
    refine (add_le_add hhi hlo.2).trans ?_
    rw [← add_mul, ← ENNReal.coe_add]
    exact mul_le_mul_left (ENNReal.coe_le_coe.mpr hconst) _

/-- **Sharp Littlewood–Paley series on the line.** For every Bochner `Lᵖ` input on a UMD
space, the homogeneous and inhomogeneous phase series converge over finite subsets in
product `Lᵖ`. Their norms control and are controlled by the input norm, with constants
`18 h β` and `19 h β` respectively. The inhomogeneous system has one low interval. -/
theorem sharpLittlewoodPaleyEstimate_line [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) :
    let H := fourierMultiplierNorm (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)
    let K := UMD.beta ℂ X (.ofReal p)
    LittlewoodPaleyEstimate X (.ofReal p)
      (fun i ↦ (dyadicLineBand i).indicator (fun _ ↦ 1))
      (Measure.infinitePi fun _ ↦ (volume : Measure (AddCircle (1 : ℝ))))
      (fun i ω ↦ (ω i).toCircle) (18 * H * K) (18 * H * K) ∧
    LittlewoodPaleyEstimate X (.ofReal p)
      (fun i ↦ (inhomogeneousDyadicLineBand i).indicator (fun _ ↦ 1))
      (Measure.infinitePi fun _ ↦ (volume : Measure (AddCircle (1 : ℝ))))
      (fun i ω ↦ (ω i).toCircle) (19 * H * K) (19 * H * K) := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  obtain ⟨hβ, hB, hH, h⟩ := cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top
    (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top hX
  obtain ⟨hdual, hBd⟩ := h.hilbert_and_cubeBound_dual hB hpq
  have flip_inj {α : Type} : Injective (fun i : Bool × α ↦ (!i.1, i.2)) :=
    Bool.not_injective.prodMap injective_id
  dsimp only
  rw [← ENNReal.coe_toNNReal hH, ← ENNReal.coe_toNNReal hβ]
  simp only [ENNReal.ofNat_eq_coe_ofNat, ← ENNReal.coe_mul]
  constructor
  · refine LittlewoodPaleyEstimate.of_indicator
      (fun i ↦ (isOpen_dyadicLineBand i).measurableSet.nullMeasurableSet)
      (fun b hb _ ha hap ↦ h.eLpNorm_steinhausMoment_dyadicLineBand_le hB hp.le hb ha hap)
      ?_ ae_existsUnique_mem_dyadicLineBand finite_setOf_inter_dyadicLineBand_nonempty hpq
      independentPhases_infinitePi_addCircle
    intro n b hb a ha _ hap
    simp_rw [neg_dyadicLineBand]
    exact hdual.eLpNorm_steinhausMoment_dyadicLineBand_le hBd hpq.symm.lt.le
      (flip_inj.comp hb) ha hap
  · refine LittlewoodPaleyEstimate.of_indicator
      (fun i ↦ (isOpen_inhomogeneousDyadicLineBand i).measurableSet.nullMeasurableSet)
      (fun b hb _ ha hap ↦
        h.eLpNorm_steinhausMoment_inhomogeneousDyadicLineBand_le hB hp.le hb ha hap)
      ?_ ae_existsUnique_mem_inhomogeneousDyadicLineBand
      (fun K hK _ ↦ finite_setOf_inter_inhomogeneousDyadicLineBand_nonempty K hK) hpq
      independentPhases_infinitePi_addCircle
    intro n b hb a ha _ hap
    simp_rw [neg_inhomogeneousDyadicLineBand]
    exact hdual.eLpNorm_steinhausMoment_inhomogeneousDyadicLineBand_le hBd hpq.symm.lt.le
      ((Option.map_injective flip_inj).comp hb) ha hap

end Series

end TauCeti
