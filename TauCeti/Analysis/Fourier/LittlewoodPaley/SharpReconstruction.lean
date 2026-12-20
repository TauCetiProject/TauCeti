/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Rectangle.Basic
public import TauCeti.Analysis.Fourier.Multiplier.StrongConvergence
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Whitney
import TauCeti.Analysis.SpecificLimits.ZPow

/-!
# Reconstruction by sharp cubic frequency shells

The half-open central frequency cubes and their successive differences give the
inhomogeneous sharp dyadic decomposition. A line Hilbert multiplier bound `C` supplies
bounded cube projections on Banach-valued `Lᵖ` with bound `C^d`. At finite exponents these
projections converge strongly to the identity as the cubes expand. Thus the low cube
together with the successive sharp shells reconstructs every input in norm, starting at
any integer scale.

The symbols use the half-open cubes and shells from `TauCeti.dyadicFrequencyCube` and
`TauCeti.dyadicFrequencyShell`, so their differences agree exactly on every boundary.
Their multiplier bounds follow from the open rectangular projections, since boundary
hyperplanes have measure zero. Convergence concerns the ordered shell sums; no randomized
or unconditional estimate is asserted.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.3 and 5.5.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

variable {d X : Type*} [Fintype d]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The sharp projection symbol of the half-open central frequency cube of radius `2^k`. -/
def dyadicFrequencyCubeProjectionSymbol (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] (k : ℤ) : EuclideanSpace ℝ d → X →L[ℂ] X :=
  (WithLp.ofLp ⁻¹' dyadicFrequencyCube k).indicator (fun _ ↦ ContinuousLinearMap.id ℂ X)

omit [Fintype d] in
open Classical in
/-- The cube projection symbol is the identity inside the half-open cube and zero outside. -/
@[simp]
theorem dyadicFrequencyCubeProjectionSymbol_apply (k : ℤ) (ξ : EuclideanSpace ℝ d) :
    dyadicFrequencyCubeProjectionSymbol X k ξ =
      if WithLp.ofLp ξ ∈ dyadicFrequencyCube k then ContinuousLinearMap.id ℂ X else 0 := by
  classical
  simp only [dyadicFrequencyCubeProjectionSymbol, indicator_apply, mem_preimage]

/-- Half-open cube symbols agree almost everywhere with the corresponding open rectangle
symbols, including in dimension zero. -/
theorem dyadicFrequencyCubeProjectionSymbol_ae_eq_rectangle (k : ℤ) :
    dyadicFrequencyCubeProjectionSymbol X k =ᵐ[volume]
      rectangleProjectionSymbol X (fun _ : d ↦ -(2 : ℝ) ^ k) (fun _ ↦ (2 : ℝ) ^ k) := by
  have hface (i : d) : ∀ᵐ ξ : EuclideanSpace ℝ d ∂volume, ξ i ≠ -(2 : ℝ) ^ k := by
    have hq := (Measure.quasiMeasurePreserving_eval
      (fun _ : d ↦ (volume : Measure ℝ)) i).comp
        (PiLp.volume_preserving_ofLp d).quasiMeasurePreserving
    exact hq.ae (volume.ae_ne _)
  filter_upwards [ae_all_iff.mpr hface] with ξ hξ
  simp only [dyadicFrequencyCubeProjectionSymbol_apply, rectangleProjectionSymbol_apply,
    mem_dyadicFrequencyCube]
  congr 1
  exact propext (forall_congr' fun i ↦ and_congr_left fun _ ↦ (hξ i).symm.le_iff_lt)

/-- The sharp projection symbol of the half-open cubic shell between scales `k` and `k+1`. -/
def dyadicFrequencyShellProjectionSymbol (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] (k : ℤ) : EuclideanSpace ℝ d → X →L[ℂ] X :=
  (WithLp.ofLp ⁻¹' dyadicFrequencyShell k).indicator (fun _ ↦ ContinuousLinearMap.id ℂ X)

omit [Fintype d] in
open Classical in
/-- The shell projection symbol is the identity on the half-open shell and zero elsewhere. -/
@[simp]
theorem dyadicFrequencyShellProjectionSymbol_apply (k : ℤ) (ξ : EuclideanSpace ℝ d) :
    dyadicFrequencyShellProjectionSymbol X k ξ =
      if WithLp.ofLp ξ ∈ dyadicFrequencyShell k then ContinuousLinearMap.id ℂ X else 0 := by
  classical
  simp only [dyadicFrequencyShellProjectionSymbol, indicator_apply, mem_preimage]

omit [Fintype d] in
/-- A sharp shell is exactly the difference of the outer and inner cube symbols. -/
theorem dyadicFrequencyShellProjectionSymbol_eq_sub (k : ℤ) :
    dyadicFrequencyShellProjectionSymbol (d := d) X k =
      dyadicFrequencyCubeProjectionSymbol X (k + 1) - dyadicFrequencyCubeProjectionSymbol X k := by
  classical
  funext ξ
  have hsub := dyadicFrequencyCube_mono (ι := d) (show k ≤ k + 1 by omega)
  have hmem : WithLp.ofLp ξ ∈ dyadicFrequencyShell k ↔
      WithLp.ofLp ξ ∈ dyadicFrequencyCube (k + 1) ∧
        WithLp.ofLp ξ ∉ dyadicFrequencyCube k := by
    simp only [mem_dyadicFrequencyShell, mem_dyadicFrequencyCube,
      not_forall, not_and_or, not_le, not_lt]
  simp only [dyadicFrequencyShellProjectionSymbol_apply, hmem,
    Pi.sub_apply, dyadicFrequencyCubeProjectionSymbol_apply]
  by_cases hin : WithLp.ofLp ξ ∈ dyadicFrequencyCube k
  · simp [hin, hsub hin]
  · simp [hin]

variable [CompleteSpace X] {p : ℝ≥0∞} {C : ℝ≥0}

/-- A line Hilbert bound controls every central dyadic cube projection with its
dimension-th power. -/
theorem FourierMultiplierBound.dyadicFrequencyCubeProjection
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (k : ℤ) :
    FourierMultiplierBound p (dyadicFrequencyCubeProjectionSymbol (d := d) X k)
      (C ^ Fintype.card d) :=
  (h.rectangleProjection_of_hilbert hp _ _).congr
    (dyadicFrequencyCubeProjectionSymbol_ae_eq_rectangle k).symm

/-- A line Hilbert bound controls every sharp cubic shell projection by `2 C^d`. -/
theorem FourierMultiplierBound.dyadicFrequencyShellProjection
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (k : ℤ) :
    FourierMultiplierBound p (dyadicFrequencyShellProjectionSymbol (d := d) X k)
      (2 * C ^ Fintype.card d) := by
  rw [dyadicFrequencyShellProjectionSymbol_eq_sub, two_mul]
  exact (h.dyadicFrequencyCubeProjection hp (k + 1)).sub
    (h.dyadicFrequencyCubeProjection hp k) hp

variable [Fact (1 ≤ p)]

/-- Uniformly bounded realizations of the central dyadic cube projections converge strongly
to the identity as the scale tends to infinity. -/
theorem tendsto_dyadicFrequencyCubeProjections
    (hp : p ≠ ∞)
    {P : ℤ → Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
      Lp X p (volume : Measure (EuclideanSpace ℝ d))}
    {B : ℝ} (hbound : ∀ k, ‖P k‖ ≤ B)
    (hP : ∀ k (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
      (hap : MemLp (𝓕⁻ a) p volume),
      (P k (hap.toLp (𝓕⁻ a)) : EuclideanSpace ℝ d → X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ dyadicFrequencyCubeProjectionSymbol X k ξ (a ξ)))
    (f : Lp X p (volume : Measure (EuclideanSpace ℝ d))) :
    Tendsto (fun k ↦ P k f) atTop (𝓝 f) := by
  apply ContinuousLinearMap.tendsto_apply_of_fourier_eventuallyEq_on_isCompact
    (T₀ := ContinuousLinearMap.id ℂ _) (m₀ := fun _ ↦ ContinuousLinearMap.id ℂ X)
    hp (.of_forall hbound) hP
  · intro a _ hap
    simpa using hap.coeFn_toLp
  · intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    filter_upwards [(tendsto_zpow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_gt_atTop R)] with k hk
    intro ξ hξ
    rw [dyadicFrequencyCubeProjectionSymbol_apply, ite_eq_left]
    apply mem_dyadicFrequencyCube.mpr
    intro i
    have hnorm : |ξ i| ≤ ‖ξ‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
    have hi : |ξ i| < (2 : ℝ) ^ k := hnorm.trans_lt ((hR ξ hξ).trans_lt hk)
    exact ⟨(abs_lt.mp hi).1.le, (abs_lt.mp hi).2⟩

/-- Starting at any integer scale, the low cube and the successive sharp cubic shells
reconstruct every finite-exponent Bochner `Lᵖ` input in norm. -/
private theorem tendsto_dyadicFrequencyShell_sum_add_low
    (hp : p ≠ ∞)
    {P : ℤ → Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
      Lp X p (volume : Measure (EuclideanSpace ℝ d))}
    {B : ℝ} (hbound : ∀ k, ‖P k‖ ≤ B)
    (hP : ∀ k (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
      (hap : MemLp (𝓕⁻ a) p volume),
      (P k (hap.toLp (𝓕⁻ a)) : EuclideanSpace ℝ d → X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ dyadicFrequencyCubeProjectionSymbol X k ξ (a ξ)))
    (f : Lp X p (volume : Measure (EuclideanSpace ℝ d))) (k : ℤ) :
    Tendsto (fun N : ℕ ↦ P k f +
      ∑ n ∈ Finset.range N, (P (k + n + 1) - P (k + n)) f) atTop (𝓝 f) := by
  have ht := (tendsto_dyadicFrequencyCubeProjections hp hbound hP f).comp
    (tendsto_atTop_add_const_left atTop k tendsto_natCast_atTop_atTop)
  convert ht using 1
  funext N
  have hsum := Finset.sum_range_sub (fun n : ℕ ↦ P (k + n) f) N
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at hsum
  simpa only [sub_apply, add_sub_cancel, add_assoc, Function.comp_apply] using
    congrArg (fun z ↦ P k f + z) hsum

/-- A line Hilbert bound yields bounded sharp cube and shell projections that reconstruct
every Bochner `Lᵖ` input in norm from any chosen low-frequency scale. The full-core formulas
identify both families, including all half-open boundary conventions. -/
theorem exists_sharp_dyadic_reconstruction
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C) (hp : p ≠ ∞) :
    ∃ P D : ℤ → Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
        Lp X p (volume : Measure (EuclideanSpace ℝ d)),
      (∀ k, ‖P k‖ ≤ C ^ Fintype.card d ∧ ‖D k‖ ≤ 2 * C ^ Fintype.card d) ∧
      (∀ k (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
        (hap : MemLp (𝓕⁻ a) p volume),
        ((P k (hap.toLp (𝓕⁻ a)) : EuclideanSpace ℝ d → X) =ᵐ[volume]
          𝓕⁻ (fun ξ ↦ dyadicFrequencyCubeProjectionSymbol X k ξ (a ξ))) ∧
        ((D k (hap.toLp (𝓕⁻ a)) : EuclideanSpace ℝ d → X) =ᵐ[volume]
          𝓕⁻ (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X k ξ (a ξ)))) ∧
      ∀ (f : Lp X p (volume : Measure (EuclideanSpace ℝ d))) (k : ℤ),
        Tendsto (fun N : ℕ ↦ P k f + ∑ n ∈ Finset.range N, D (k + n) f)
          atTop (𝓝 f) := by
  have hb (k : ℤ) := h.dyadicFrequencyCubeProjection (d := d) Fact.out k
  have he (k : ℤ) := exists_fourierMultiplier_extension hp
    (fun _ ha _ ↦ (hb k).isFourierSymbol.integrable_apply ha)
    (fun _ ha hap ↦ ((hb k).memLp_and_eLpNorm_le ha hap).2)
  choose P hPnorm hP _ using he
  refine ⟨P, fun k ↦ P (k + 1) - P k, ?_, ?_, ?_⟩
  · intro k
    refine ⟨hPnorm k, (norm_sub_le _ _).trans ?_⟩
    simpa only [two_mul, NNReal.coe_pow] using add_le_add (hPnorm (k + 1)) (hPnorm k)
  · intro k a ha hap
    refine ⟨hP k a ha hap, ?_⟩
    have hF : 𝓕⁻ (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X k ξ (a ξ)) =
        𝓕⁻ (fun ξ ↦ dyadicFrequencyCubeProjectionSymbol X (k + 1) ξ (a ξ)) -
          𝓕⁻ (fun ξ ↦ dyadicFrequencyCubeProjectionSymbol X k ξ (a ξ)) := by
      simp only [dyadicFrequencyShellProjectionSymbol_eq_sub, Pi.sub_apply, sub_apply]
      exact ((hb (k + 1)).isFourierSymbol.integrable_apply ha).fourierInv_sub
        ((hb k).isFourierSymbol.integrable_apply ha)
    rw [sub_apply]
    filter_upwards [Lp.coeFn_sub (P (k + 1) (hap.toLp (𝓕⁻ a))) (P k (hap.toLp (𝓕⁻ a))),
      hP (k + 1) a ha hap, hP k a ha hap] with x hx ho hi
    rw [hx, Pi.sub_apply, ho, hi]
    exact (congrFun hF x).symm
  · exact fun f k ↦ tendsto_dyadicFrequencyShell_sum_add_low hp hPnorm hP f k

end TauCeti
