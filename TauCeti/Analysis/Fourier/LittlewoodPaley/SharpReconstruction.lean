/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Rectangle.Basic
public import TauCeti.Analysis.Fourier.Multiplier.StrongConvergence
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Whitney
import TauCeti.Algebra.GroupWithZero.Indicator
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Rectangle.LowFrequency
import TauCeti.Analysis.SpecificLimits.ZPow
import TauCeti.Topology.Algebra.Group.Telescoping
import TauCeti.Analysis.Fourier.Multiplier.OperatorNorm
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Indicator

/-!
# Reconstruction by sharp cubic frequency shells

The half-open central frequency cubes and their successive differences give the
inhomogeneous sharp dyadic decomposition. A line Hilbert multiplier bound `C` supplies
bounded cube projections on Banach-valued `Lᵖ` with bound `C^d`. At finite exponents these
projections converge strongly to the identity as the cubes expand. Thus the low cube
together with the successive sharp shells reconstructs every input in norm, starting at
any integer scale.

In positive dimension and for `1 < p < ∞`, the low cube vanishes strongly as its scale
tends to minus infinity. Consequently the homogeneous shell sums reconstruct every input
in norm with independent lower and upper integer cutoffs. The shell operators have the
same full inverse Fourier core formulas as in the inhomogeneous decomposition.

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

omit [Fintype d] in
/-- Applying the central cube symbol restricts the frequency datum to that half-open cube. -/
theorem dyadicFrequencyCubeProjectionSymbol_apply_eq_indicator (k : ℤ)
    (a : EuclideanSpace ℝ d → X) :
    (fun ξ ↦ dyadicFrequencyCubeProjectionSymbol X k ξ (a ξ)) =
      (WithLp.ofLp ⁻¹' dyadicFrequencyCube k).indicator a := by
  rw [dyadicFrequencyCubeProjectionSymbol, Set.indicator_continuousLinearMap_id_apply]

/-- Half-open cube symbols agree almost everywhere with the corresponding open rectangle
symbols, including in dimension zero. -/
theorem dyadicFrequencyCubeProjectionSymbol_ae_eq_rectangleProjectionSymbol (k : ℤ) :
    dyadicFrequencyCubeProjectionSymbol X k =ᵐ[volume]
      rectangleProjectionSymbol X (fun _ : d ↦ -(2 : ℝ) ^ k) (fun _ ↦ (2 : ℝ) ^ k) := by
  rw [dyadicFrequencyCubeProjectionSymbol, dyadicFrequencyCube_eq_pi]
  exact (rectangleProjectionSymbol_ae_eq_indicator_pi_Ico _ _).symm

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
/-- Applying the shell symbol restricts the frequency datum to the half-open shell. -/
theorem dyadicFrequencyShellProjectionSymbol_apply_eq_indicator (k : ℤ)
    (a : EuclideanSpace ℝ d → X) :
    (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X k ξ (a ξ)) =
      (WithLp.ofLp ⁻¹' dyadicFrequencyShell k).indicator a := by
  rw [dyadicFrequencyShellProjectionSymbol, Set.indicator_continuousLinearMap_id_apply]

omit [Fintype d] in
/-- A sharp shell is exactly the difference of the outer and inner cube symbols. -/
theorem dyadicFrequencyShellProjectionSymbol_eq_sub (k : ℤ) :
    dyadicFrequencyShellProjectionSymbol (d := d) X k =
      dyadicFrequencyCubeProjectionSymbol X (k + 1) - dyadicFrequencyCubeProjectionSymbol X k := by
  simp only [dyadicFrequencyShellProjectionSymbol, dyadicFrequencyShell_eq_sdiff,
    Set.preimage_sdiff, dyadicFrequencyCubeProjectionSymbol]
  exact Set.indicator_sdiff
    (Set.preimage_mono (dyadicFrequencyCube_mono (by omega : k ≤ k + 1))) _

omit [Fintype d] in
/-- Sharp shell symbols are idempotent, and symbols at distinct scales annihilate each
other. The identity includes the half-open faces exactly. -/
theorem dyadicFrequencyShellProjectionSymbol_comp (j k : ℤ) (ξ : EuclideanSpace ℝ d) :
    (dyadicFrequencyShellProjectionSymbol X j ξ).comp
        (dyadicFrequencyShellProjectionSymbol X k ξ) =
      if j = k then dyadicFrequencyShellProjectionSymbol X j ξ else 0 := by
  have hd : Pairwise (Function.onFun Disjoint (fun l ↦
      (WithLp.ofLp ⁻¹' dyadicFrequencyShell l : Set (EuclideanSpace ℝ d)))) :=
    fun _ _ h ↦ Disjoint.preimage _ (pairwise_disjoint_dyadicFrequencyShell h)
  simpa only [dyadicFrequencyShellProjectionSymbol, Pi.one_def, ContinuousLinearMap.one_def,
    ContinuousLinearMap.mul_def] using hd.indicator_one_mul_indicator_one (M₀ := X →L[ℂ] X) j k ξ

/-- A sharp half-open cube symbol is a Fourier symbol, independently of any multiplier
bound or completeness assumption on the target. -/
theorem isFourierSymbol_dyadicFrequencyCubeProjectionSymbol (k : ℤ) :
    IsFourierSymbol (volume : Measure (EuclideanSpace ℝ d))
      (dyadicFrequencyCubeProjectionSymbol X k) :=
  (isFourierSymbol_rectangleProjectionSymbol _ _).congr
    (dyadicFrequencyCubeProjectionSymbol_ae_eq_rectangleProjectionSymbol k).symm

/-- A sharp half-open shell symbol is a Fourier symbol, independently of any multiplier
bound or completeness assumption on the target. -/
theorem isFourierSymbol_dyadicFrequencyShellProjectionSymbol (k : ℤ) :
    IsFourierSymbol (volume : Measure (EuclideanSpace ℝ d))
      (dyadicFrequencyShellProjectionSymbol X k) := by
  rw [dyadicFrequencyShellProjectionSymbol_eq_sub]
  exact (isFourierSymbol_dyadicFrequencyCubeProjectionSymbol (k + 1)).sub
    (isFourierSymbol_dyadicFrequencyCubeProjectionSymbol k)

variable [CompleteSpace X] {p : ℝ≥0∞} {C : ℝ≥0}

/-- A line Hilbert bound controls the projection onto any half-open dyadic cube,
uniformly in its integer position and scale. -/
theorem FourierMultiplierBound.dyadicCube_of_hilbert
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (k : ℤ) (m : d → ℤ) :
    FourierMultiplierBound p
      (((WithLp.ofLp ⁻¹' dyadicCube k m) : Set (EuclideanSpace ℝ d)).indicator
        (fun _ ↦ ContinuousLinearMap.id ℂ X))
      (C ^ Fintype.card d) := by
  rw [dyadicCube_eq_pi]
  exact h.indicator_pi_Ico_of_hilbert hp _ _

/-- A line Hilbert bound controls every central dyadic cube projection with its
dimension-th power. -/
theorem FourierMultiplierBound.dyadicFrequencyCubeProjection_of_hilbert
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (k : ℤ) :
    FourierMultiplierBound p (dyadicFrequencyCubeProjectionSymbol (d := d) X k)
      (C ^ Fintype.card d) := by
  rw [dyadicFrequencyCubeProjectionSymbol, dyadicFrequencyCube_eq_pi]
  exact h.indicator_pi_Ico_of_hilbert hp _ _

/-- A line Hilbert bound controls every sharp cubic shell projection by `2 C^d`. -/
theorem FourierMultiplierBound.dyadicFrequencyShellProjection_of_hilbert
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (k : ℤ) :
    FourierMultiplierBound p (dyadicFrequencyShellProjectionSymbol (d := d) X k)
      (2 * C ^ Fintype.card d) := by
  rw [dyadicFrequencyShellProjectionSymbol_eq_sub, two_mul]
  exact (h.dyadicFrequencyCubeProjection_of_hilbert hp (k + 1)).sub
    (h.dyadicFrequencyCubeProjection_of_hilbert hp k) hp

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
  apply ContinuousLinearMap.tendsto_apply_of_fourier_eventually_eqOn_isCompact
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

/-- Uniformly bounded realizations of the central dyadic cube projections vanish strongly
as their scale tends to minus infinity, in positive dimension and for `1 < p < ∞`. -/
theorem tendsto_dyadicFrequencyCubeProjections_zero [Nonempty d]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    {P : ℤ → Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
      Lp X p (volume : Measure (EuclideanSpace ℝ d))}
    {B : ℝ} (hbound : ∀ k, ‖P k‖ ≤ B)
    (hP : ∀ k (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
      (hap : MemLp (𝓕⁻ a) p volume),
      (P k (hap.toLp (𝓕⁻ a)) : EuclideanSpace ℝ d → X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ dyadicFrequencyCubeProjectionSymbol X k ξ (a ξ)))
    (f : Lp X p (volume : Measure (EuclideanSpace ℝ d))) :
    Tendsto (fun k ↦ P k f) atBot (𝓝 0) := by
  apply tendsto_rectangleProjection_zero (fun k : ℤ ↦ (2 : ℝ) ^ k)
    (tendsto_zpow_atBot_nhds_zero_of_one_lt (by norm_num : (1 : ℝ) < 2))
    hp hp_top (.of_forall hbound) _ f
  intro k a ha hap
  have heq : (fun ξ ↦ dyadicFrequencyCubeProjectionSymbol X k ξ (a ξ)) =ᵐ[volume]
      (fun ξ ↦ rectangleProjectionSymbol X (fun _ ↦ -(2 : ℝ) ^ k)
        (fun _ ↦ (2 : ℝ) ^ k) ξ (a ξ)) := by
    filter_upwards [dyadicFrequencyCubeProjectionSymbol_ae_eq_rectangleProjectionSymbol
      (d := d) (X := X) k] with ξ hξ
    rw [hξ]
  exact (hP k a ha hap).trans (ae_of_all _ (Real.fourierInv_congr_ae heq))

/-- For any uniformly bounded realization family of the cube symbols, the low cube and
successive cube differences reconstruct every finite-exponent Bochner `Lᵖ` input in norm,
starting at any integer scale. -/
theorem tendsto_low_add_sum_dyadicFrequencyShell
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
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, sub_apply, add_assoc,
    Function.comp_apply] using (Finset.eq_sum_range_sub (fun n : ℕ ↦ P (k + n) f) N).symm

/-- A line Hilbert bound yields bounded sharp cube and shell projections that reconstruct
every Bochner `Lᵖ` input in norm from any chosen low-frequency scale. The full-core formulas
identify both families, including all half-open boundary conventions. Each shell operator
is the difference of the successive cube operators. -/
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
      (∀ k, D k = P (k + 1) - P k) ∧
      ∀ (f : Lp X p (volume : Measure (EuclideanSpace ℝ d))) (k : ℤ),
        Tendsto (fun N : ℕ ↦ P k f + ∑ n ∈ Finset.range N, D (k + n) f)
          atTop (𝓝 f) := by
  have hb (k : ℤ) := h.dyadicFrequencyCubeProjection_of_hilbert (d := d) Fact.out k
  have he (k : ℤ) := (hb k).exists_continuousLinearMap hp
  choose P hPnorm hP _ using he
  refine ⟨P, fun k ↦ P (k + 1) - P k, ?_, ?_, fun _ ↦ rfl, ?_⟩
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
    rw [sub_apply, hF]
    exact Lp.coeFn_sub_ae_eq_of_ae_eq (hP (k + 1) a ha hap) (hP k a ha hap)
  · exact fun f k ↦ tendsto_low_add_sum_dyadicFrequencyShell hp hPnorm hP f k

/-- Homogeneous sharp shell sums converge in norm with independent lower and upper cutoffs.
The cube realization is only required to be uniformly bounded and to have its prescribed
action on the full inverse Fourier core. -/
theorem tendsto_sum_dyadicFrequencyShell [Nonempty d]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    {P : ℤ → Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
      Lp X p (volume : Measure (EuclideanSpace ℝ d))}
    {B : ℝ} (hbound : ∀ k, ‖P k‖ ≤ B)
    (hP : ∀ k (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
      (hap : MemLp (𝓕⁻ a) p volume),
      (P k (hap.toLp (𝓕⁻ a)) : EuclideanSpace ℝ d → X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ dyadicFrequencyCubeProjectionSymbol X k ξ (a ξ)))
    (f : Lp X p (volume : Measure (EuclideanSpace ℝ d))) :
    Tendsto (fun mn : ℤ × ℤ ↦ ∑ k ∈ Finset.Ico mn.1 mn.2, (P (k + 1) - P k) f)
      (atBot ×ˢ atTop) (𝓝 f) := by
  have hlim := tendsto_sum_Ioc_sub_sub_one (fun k ↦ P k f)
    (tendsto_dyadicFrequencyCubeProjections_zero hp hp_top hbound hP f)
    (tendsto_dyadicFrequencyCubeProjections hp_top hbound hP f)
  simpa only [← Finset.Ico_add_one_add_one_eq_Ioc, ← Finset.sum_Ico_add',
    add_sub_cancel_right, sub_apply, sub_zero] using hlim

/-- A line Hilbert bound yields bounded homogeneous sharp shell operators that reconstruct
every Bochner `Lᵖ` input in positive dimension, for `1 < p < ∞`. Both scale cutoffs tend
independently to their limits; the symbol formulas use half-open shells. -/
theorem exists_homogeneous_sharp_dyadic_reconstruction [Nonempty d]
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ D : ℤ → Lp X p (volume : Measure (EuclideanSpace ℝ d)) →L[ℂ]
        Lp X p (volume : Measure (EuclideanSpace ℝ d)),
      (∀ k, ‖D k‖ ≤ 2 * C ^ Fintype.card d) ∧
      (∀ k (a : EuclideanSpace ℝ d → X) (_ha : Integrable a)
        (hap : MemLp (𝓕⁻ a) p volume),
        (D k (hap.toLp (𝓕⁻ a)) : EuclideanSpace ℝ d → X) =ᵐ[volume]
          𝓕⁻ (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X k ξ (a ξ))) ∧
      ∀ f : Lp X p (volume : Measure (EuclideanSpace ℝ d)),
        Tendsto (fun mn : ℤ × ℤ ↦ ∑ k ∈ Finset.Ico mn.1 mn.2, D k f)
          (atBot ×ˢ atTop) (𝓝 f) := by
  obtain ⟨P, D, hnorm, hcore, hD, -⟩ := exists_sharp_dyadic_reconstruction (d := d) h hp_top
  refine ⟨D, fun k ↦ (hnorm k).2, fun k a ha hap ↦ (hcore k a ha hap).2, fun f ↦ ?_⟩
  simp_rw [hD]
  exact tendsto_sum_dyadicFrequencyShell hp hp_top
    (fun k ↦ (hnorm k).1) (fun k a ha hap ↦ (hcore k a ha hap).1) f

end TauCeti
