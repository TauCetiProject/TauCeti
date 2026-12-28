/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Multiplier
public import TauCeti.Analysis.Fourier.Haar.Randomized
public import TauCeti.Analysis.Fourier.LittlewoodPaley.Duality
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.Analysis.Fourier.Multiplier.Bidual
import TauCeti.Analysis.Normed.Module.UMD.Duality
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.Analysis.Normed.Module.UMD.ScalarField
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Measure.Haar.Basic
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Sharp Littlewood–Paley estimates on the line

The positive and negative dyadic intervals give two-sided estimates for finite sums of
Banach-valued functions with integrable frequency data. Randomizing the bands by independent
uniform phases costs at most `18 h β` in either direction, where `h` is the line Hilbert
transform norm and `β` is the complex UMD constant at the same exponent.

The inhomogeneous family `inhomogeneousLineBand` consists of the central interval `(-1, 1)`
and the signed bands at nonnegative scales. Finitely many bands cover almost all of any
compact set in the inhomogeneous case, and of any compact set avoiding zero in the
homogeneous case. These covers yield density of finite sums of projection ranges.

Each half-line uses distinct dilates of the even Haar correlation. The deterministic
generation multiplier estimate controls their sum for every choice of phases. Removing
the Haar factors by
`FourierMultiplierBound.randomized_intervalProjection_le_shiftCorrelation_haarStep`
costs `9 h`. The two half-lines can use the same scales, so they are estimated separately.
For the reverse inequality, `eLpNorm_sum_fourierInv_le_of_dual_randomized_bound` uses the
upper estimate on the dual space for the reflected bands.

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

/-- Each signed dyadic band is a bounded open interval. -/
theorem exists_dyadicLineBand_eq_Ioo (b : Bool × ℤ) :
    ∃ a c : ℝ, dyadicLineBand b = Ioo a c := by
  rcases b with ⟨_ | _, k⟩
  · refine ⟨-(2 ^ (k + 1)), -(2 ^ k), ?_⟩
    ext x
    simp only [mem_dyadicLineBand, Bool.false_eq_true, ite_false, Set.neg_mem_Ioo_iff]
  · exact ⟨2 ^ k, 2 ^ (k + 1), by ext; simp⟩

/-- The absolute frequency in a signed dyadic band lies between the dyadic endpoints. -/
theorem abs_mem_Ioo_of_mem_dyadicLineBand {b : Bool × ℤ} {ξ : ℝ} (h : ξ ∈ dyadicLineBand b) :
    |ξ| ∈ Ioo ((2 : ℝ) ^ b.2) (2 ^ (b.2 + 1)) := by
  rw [mem_dyadicLineBand] at h
  have he := abs_of_pos ((zpow_pos two_pos _).trans h.1)
  have heq : |ξ| = (if b.1 then ξ else -ξ) := by simpa [apply_ite abs] using he
  rwa [heq]

/-- Finitely many signed bands cover almost all of a compact set avoiding zero. -/
theorem _root_.IsCompact.exists_finset_dyadicLineBand_cover_ae {K : Set ℝ}
    (hK : IsCompact K) (h0 : 0 ∉ K) :
    ∃ s : Finset (Bool × ℤ), ∀ᵐ ξ, ξ ∈ K → ξ ∈ ⋃ i ∈ s, dyadicLineBand i := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne continuous_abs.continuousOn
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne continuous_abs.continuousOn
  have hpos {t : ℝ} (ht : t ∈ K) : 0 < |t| :=
    abs_pos.mpr (ne_of_mem_of_not_mem ht h0)
  obtain ⟨l, hl⟩ := exists_mem_Ico_zpow (hpos hx) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨u, hu⟩ := exists_mem_Ico_zpow (hpos hy) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨Finset.univ ×ˢ Finset.Icc l u, ?_⟩
  filter_upwards [ae_existsUnique_mem_dyadicLineBand] with ξ hξ hξK
  obtain ⟨b, hb, _⟩ := hξ
  have h := abs_mem_Ioo_of_mem_dyadicLineBand hb
  have hmono := zpow_right_strictMono₀ (one_lt_two : (1 : ℝ) < 2)
  have hlo := hmono.lt_iff_lt.mp ((hl.1.trans (hmin hξK)).trans_lt h.2)
  have hhi := hmono.lt_iff_lt.mp (h.1.trans_le (hmax hξK) |>.trans hu.2)
  exact mem_iUnion₂.mpr ⟨b, Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_Icc.mpr (by omega)⟩, hb⟩

/-- The central interval indexed by `none` and signed bands at nonnegative scales. -/
def inhomogeneousLineBand : Option (Bool × ℕ) → Set ℝ
  | none => Ioo (-1) 1
  | some (s, k) => dyadicLineBand (s, k)

@[simp]
theorem inhomogeneousLineBand_none : inhomogeneousLineBand none = Ioo (-1) 1 := (rfl)

@[simp]
theorem inhomogeneousLineBand_some (b : Bool × ℕ) :
    inhomogeneousLineBand (some b) = dyadicLineBand (b.1, b.2) := by cases b; rfl

/-- The central interval and the signed bands at nonnegative scales are pairwise disjoint. -/
theorem pairwise_disjoint_inhomogeneousLineBand :
    Pairwise (Disjoint on inhomogeneousLineBand) := by
  have h (b : Bool × ℕ) : Disjoint (Ioo (-1 : ℝ) 1) (dyadicLineBand (b.1, b.2)) := by
    refine disjoint_left.mpr fun x hx hb ↦ ?_
    have hl : 1 ≤ (2 : ℝ) ^ (b.2 : ℤ) := by simp [one_le_pow₀]
    exact (abs_lt.mpr hx).not_ge (hl.trans (abs_mem_Ioo_of_mem_dyadicLineBand hb).1.le)
  rintro (_ | b) (_ | c) hne <;> simp only [Function.onFun, inhomogeneousLineBand_none,
    inhomogeneousLineBand_some]
  · exact (hne rfl).elim
  · exact h c
  · exact (h b).symm
  · apply pairwise_disjoint_dyadicLineBand
    simpa [Prod.ext_iff] using hne

/-- The central interval lets a finite inhomogeneous subfamily cover almost all
of any compact set, including one meeting zero. -/
theorem _root_.IsCompact.exists_finset_inhomogeneousLineBand_cover_ae {K : Set ℝ}
    (hK : IsCompact K) :
    ∃ s : Finset (Option (Bool × ℕ)), ∀ᵐ ξ, ξ ∈ K → ξ ∈ ⋃ i ∈ s, inhomogeneousLineBand i := by
  let c (b : Bool × ℤ) := some (b.1, b.2.toNat)
  have hK' := hK.inter_right (isOpen_Ioo (a := -1) (b := 1)).isClosed_compl
  obtain ⟨s, hs⟩ := hK'.exists_finset_dyadicLineBand_cover_ae (by simp)
  refine ⟨insert none (s.image c), ?_⟩
  filter_upwards [hs] with ξ hξ hξK
  by_cases hx : ξ ∈ Ioo (-1 : ℝ) 1
  · exact mem_iUnion₂.mpr ⟨none, Finset.mem_insert_self _ _, by simpa using hx⟩
  obtain ⟨b, hb, h⟩ := mem_iUnion₂.mp (hξ ⟨hξK, hx⟩)
  have hk : 0 ≤ b.2 := by
    by_contra! hneg
    exact hx (abs_lt.mp ((abs_mem_Ioo_of_mem_dyadicLineBand h).2.trans_le
      (zpow_le_one_of_nonpos₀ one_le_two (by omega))))
  refine mem_iUnion₂.mpr ⟨c b, Finset.mem_insert_of_mem (Finset.mem_image_of_mem c hb), ?_⟩
  simpa only [c, inhomogeneousLineBand_some, Int.toNat_of_nonneg hk, Prod.mk.eta] using h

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
  have : (ENNReal.ofReal q).HolderConjugate (.ofReal p) := hpq.symm.ennrealOfReal
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  have hdual : FourierMultiplierBound (.ofReal q)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ (StrongDual ℂ X)) C := by
    rw [fourierMultiplierBound_iff_norm_le,
      fourierMultiplierNorm_scalar_dual (p := .ofReal p)
        (measurable_rieszSymbol _).aestronglyMeasurable ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    exact h.norm_le
  refine eLpNorm_sum_fourierInv_le_of_dual_randomized_bound hpq
    (fun i ↦ (isOpen_dyadicLineBand (b i)).measurableSet) ?_ ha hs hap
  intro v hv _ hvq
  simp_rw [neg_dyadicLineBand]
  refine hdual.eLpNorm_steinhausMoment_dyadicLineBand_le
    (UMD.cubeBound_dual_iff.mpr hB) hpq.symm.lt.le ?_ hv hvq
  intro i j hij
  apply hb
  simpa [Prod.ext_iff] using hij

/-- Real-sign UMD gives the two optimal bounds used in the line estimates, for the
Hilbert multiplier and for complex martingale transforms at the same exponent. -/
theorem fourierMultiplierBound_hilbert_and_cubeBound_of_beta_ne_top
    (hp : 1 ≤ p) (ht : p ≠ ∞) (hX : UMD.beta ℝ X p ≠ ∞) :
    FourierMultiplierBound p (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)
      (fourierMultiplierNorm p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)).toNNReal ∧
    UMD.CubeBound ℂ X p (UMD.beta ℂ X p).toNNReal := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hB := UMD.cubeBound_beta_toNNReal ((UMD.beta_complex_ne_top_iff_real hp).mpr hX)
  have hr := hB.randomBound hp ht
  have h := fourierMultiplierBound_hilbert_two_mul_of_randomBound (hr false) (hr true) ht
  exact ⟨fourierMultiplierBound_norm_toNNReal (h.norm_le.trans_lt ENNReal.coe_lt_top).ne, hB⟩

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
  obtain ⟨h, hB⟩ := fourierMultiplierBound_hilbert_and_cubeBound_of_beta_ne_top
    (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top hX
  have hH := h.norm_le.trans_lt ENNReal.coe_lt_top
  have hβ := hB.beta_le.trans_lt ENNReal.coe_lt_top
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
    ENNReal.coe_toNNReal hH.ne, ENNReal.coe_toNNReal hβ.ne] at hu hl
  exact ⟨hl, hu⟩

end TauCeti
