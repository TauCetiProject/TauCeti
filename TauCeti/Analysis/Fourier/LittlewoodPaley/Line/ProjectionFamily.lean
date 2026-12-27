/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.Line
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic
import TauCeti.Analysis.Fourier.Multiplier.ProjectionFamily

/-!
# Sharp interval decompositions on the line

A Hilbert transform bound gives a projection family for disjoint open intervals
that cover each compact set away from zero almost everywhere with finitely many
members. The finite sums of ranges are dense for finite exponents above one.
Both the signed dyadic bands and their inhomogeneous version with a single
central interval satisfy this covering condition.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.3.
-/

public noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

/-- Each signed dyadic band is a bounded open interval. -/
theorem exists_dyadicLineBand_eq_Ioo (b : Bool × ℤ) :
    ∃ a c : ℝ, dyadicLineBand b = Ioo a c := by
  rcases b with ⟨_ | _, k⟩
  · refine ⟨-(2 ^ (k + 1)), -(2 ^ k), ?_⟩
    ext x
    simp only [mem_dyadicLineBand, Bool.false_eq_true, ite_false, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · exact ⟨2 ^ k, 2 ^ (k + 1), by ext; simp⟩

/-- The absolute frequency in a signed dyadic band lies between the dyadic endpoints. -/
theorem abs_mem_Ioo_of_mem_dyadicLineBand {b : Bool × ℤ} {ξ : ℝ} (h : ξ ∈ dyadicLineBand b) :
    |ξ| ∈ Ioo ((2 : ℝ) ^ b.2) (2 ^ (b.2 + 1)) := by
  rw [mem_dyadicLineBand] at h
  have he := abs_of_pos ((zpow_pos two_pos _).trans h.1)
  have heq : |ξ| = (if b.1 then ξ else -ξ) := by simpa [apply_ite abs] using he
  rwa [heq]

/-- Finitely many signed bands cover almost all of a compact set avoiding zero. -/
theorem exists_finset_dyadicLineBand_cover_ae {K : Set ℝ} (hK : IsCompact K) (h0 : 0 ∉ K) :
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

/-- The central interval is disjoint from all retained signed bands. -/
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
theorem exists_finset_inhomogeneousLineBand_cover_ae {K : Set ℝ} (hK : IsCompact K) :
    ∃ s : Finset (Option (Bool × ℕ)), ∀ᵐ ξ, ξ ∈ K → ξ ∈ ⋃ i ∈ s, inhomogeneousLineBand i := by
  let c (b : Bool × ℤ) := some (b.1, b.2.toNat)
  obtain ⟨s, hs⟩ := exists_finset_dyadicLineBand_cover_ae
    (hK.inter_right (isOpen_Ioo (a := -1) (b := 1)).isClosed_compl) (by simp)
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
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

/-- A disjoint family of bounded open intervals with finite covers off zero yields
a dense projection decomposition whenever the line Hilbert transform is bounded. -/
theorem FourierMultiplierBound.exists_intervalProjectionFamily
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 < p) (ht : p ≠ ∞) {S : ι → Set ℝ} (hi : ∀ i, ∃ a b, S i = Ioo a b)
    (hd : Pairwise (Disjoint on S))
    (hc : ∀ K : Set ℝ, IsCompact K → 0 ∉ K →
      ∃ s : Finset ι, ∀ᵐ ξ, ξ ∈ K → ξ ∈ ⋃ i ∈ s, S i) :
    ∃ D : ProjectionFamily ι ℂ (Lp X p (volume : Measure ℝ)),
      (∀ i, ‖D.component i‖ ≤ C) ∧ Dense D.finiteSumsOfRanges ∧
      ∀ i (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
        (D.component i (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume] 𝓕⁻ ((S i).indicator a) := by
  classical
  choose l u hu using hi
  have hb (i) := h.intervalProjection_of_hilbert hp.le (l i) (u i)
  have he (i) := exists_fourierMultiplier_extension ht
    (fun _ ha _ ↦ (hb i).isFourierSymbol.integrable_apply ha)
    (fun _ ha hap ↦ ((hb i).memLp_and_eLpNorm_le ha hap).2)
  choose P hPnorm hP _ using he
  have ho : OrthogonalIdempotents P := by
    refine orthogonalIdempotents_of_fourier ht (fun i ↦ (hb i).isFourierSymbol) ?_ P hP
    intro i j
    filter_upwards with ξ
    by_cases hij : i = j
    · subst j
      simp only [intervalProjectionSymbol_apply, ite_true]
      split <;> simp
    have hdis := hd hij
    rw [Function.onFun, hu, hu] at hdis
    by_cases hx : ξ ∈ Ioo (l i) (u i)
    · have hy := disjoint_left.mp hdis hx
      simp only [mem_Ioo] at hy
      simp [hij, hy]
    · simp [intervalProjectionSymbol_apply, hij, ← mem_Ioo, hx]
  let D : ProjectionFamily ι ℂ (Lp X p (volume : Measure ℝ)) := ⟨P, ho⟩
  have hD (i) (a : ℝ → X) (ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume) :
      (D.component i (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume] 𝓕⁻ ((S i).indicator a) := by
    rw [hu, ← intervalProjectionSymbol_apply_eq_indicator]
    exact hP i a ha hap
  exact ⟨D, hPnorm, D.dense_finiteSumsOfRanges_of_fourier_indicator hp ht
    (fun i ↦ by rw [hu]; exact measurableSet_Ioo) hd hc hD, hD⟩

end TauCeti
