/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.VanishesAtInfinity
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Products of a multiplication operator and a Fourier multiplier on `L²`

Let `E` be a finite-dimensional real inner product space, `F` a finite-dimensional complex inner
product space and `V, m ∈ L^∞(E)`. Write `M_V` for multiplication by `V` on `L²(E, F)` and `T_m`
for the Fourier multiplier `f ↦ 𝓕⁻ (m • 𝓕 f)`. This file studies the products `M_V T_m` and
`T_m M_V`, which localize both in position and in frequency.

If `V` and `m` are square integrable, then `M_V T_m` is a Hilbert–Schmidt operator, of energy
`dim F · ‖V‖₂² ‖m‖₂²`. For `F = ℂ` it is the integral operator with kernel
`V(x) (𝓕⁻ m)(x - y)`, whose squared `L²` norm is `‖V‖₂² ‖m‖₂²`. The proof here does not use the
kernel: for almost every `x` the coordinates of `T_m f (x)` are inner products of `𝓕 f` with
functions of norm `‖m‖₂`, so Parseval's identity gives `∑ᵢ ‖T_m bᵢ (x)‖² = dim F · ‖m‖₂²` for every
Hilbert basis `(bᵢ)`, and it remains to integrate against `‖V x‖²`.

If `V` and `m` only vanish at infinity, then truncating both to balls gives square-integrable
functions converging to them in `L^∞`, so `M_V T_m` and `T_m M_V` are limits of Hilbert–Schmidt
operators in operator norm, hence compact.

## Main results

* `MeasureTheory.Lp.ae_tsum_eNorm_sq_fourierMultiplierCLM_apply`: Parseval's identity at almost
  every point, `∑ᵢ ‖T_m bᵢ (x)‖² = dim F · ‖m‖₂²`.
* `MeasureTheory.Lp.hilbertSchmidtEnergy_multiplicationOperator_comp_fourierMultiplierCLM`: the
  Hilbert–Schmidt energy of `M_V T_m`.
* `MeasureTheory.Lp.isCompactOperator_multiplicationOperator_comp_fourierMultiplierCLM`,
  `MeasureTheory.Lp.isCompactOperator_fourierMultiplierCLM_comp_multiplicationOperator`: for `V`
  and `m` vanishing at infinity, `M_V T_m` and `T_m M_V` are compact.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Lemma 7.11.
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform Metric Module Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace MeasureTheory.Lp

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V m : Lp ℂ ∞ (volume : Measure E)}

/-! ### Square-integrable symbols: the Hilbert–Schmidt energy -/

section HilbertSchmidt

/-- For a square-integrable symbol `m`, the function `ξ ↦ conj (𝐞 ⟪ξ, x⟫ m ξ) • v` whose inner
product with `𝓕 f` is the coordinate of `T_m f (x)` along `v` is square integrable. -/
private theorem memLp_conj_fourierChar_mul_smul (hm : MemLp m 2 volume) (x : E) (v : F) :
    MemLp (fun ξ ↦ conj ((Real.fourierChar ⟪ξ, x⟫_ℝ : ℂ) * m ξ) • v) 2 volume := by
  refine hm.of_le_mul (c := ‖v‖) ?_ (.of_forall fun ξ ↦ ?_)
  · refine AEStronglyMeasurable.smul_const ?_ v
    exact Complex.continuous_conj.comp_aestronglyMeasurable
      (AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
        hm.aestronglyMeasurable)
  · simp [norm_smul, mul_comm]

variable [CompleteSpace F]

/-- For a square-integrable symbol `m`, the coordinate of `T_m f (x)` along `v` is the inner
product of `𝓕 f` with `ξ ↦ conj (𝐞 ⟪ξ, x⟫ m ξ) • v`, for almost every `x`. -/
private theorem ae_inner_fourierMultiplierCLM_apply (hm : MemLp m 2 volume)
    (f : Lp F 2 (volume : Measure E)) : ∀ᵐ x ∂(volume : Measure E), ∀ v : F,
      ⟪v, fourierMultiplierCLM F m f x⟫_ℂ =
        ⟪(memLp_conj_fourierChar_mul_smul hm x v).toLp _, 𝓕 f⟫_ℂ := by
  have hint : Integrable (fun ξ ↦ m ξ • 𝓕 f ξ) volume :=
    memLp_one_iff_integrable.1 (hm.smul (r := 1) (Lp.memLp (𝓕 f)))
  filter_upwards [coeFn_fourierMultiplierCLM_of_integrable (.of_forall fun _ ↦ rfl) hint]
    with x hx v
  have hint' : Integrable (fun ξ ↦ Real.fourierChar ⟪ξ, x⟫_ℝ • m ξ • 𝓕 f ξ) volume :=
    hint.mono ((Continuous.aestronglyMeasurable (by fun_prop)).smul hint.aestronglyMeasurable)
      (.of_forall fun ξ ↦ by simp)
  rw [hx, Real.fourierInv_eq, ← innerSL_apply_apply ℂ v,
    ← (innerSL ℂ v).integral_comp_comm hint', L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_conj_fourierChar_mul_smul hm x v).coeFn_toLp] with ξ hξ
  rw [hξ, innerSL_apply_apply, inner_smul_left, Complex.conj_conj, Circle.smul_def, smul_smul,
    inner_smul_right]

variable [FiniteDimensional ℂ F]

/-- **Parseval's identity for a Fourier multiplier at a point.** If the symbol `m` is square
integrable, then `∑ᵢ ‖T_m bᵢ (x)‖² = dim F · ‖m‖₂²` for almost every `x`, for every Hilbert basis
`(bᵢ)` of `L²(E, F)`. -/
theorem ae_tsum_eNorm_sq_fourierMultiplierCLM_apply (hm : MemLp m 2 volume)
    (b : HilbertBasis ι ℂ (Lp F 2 (volume : Measure E))) :
    ∀ᵐ x ∂(volume : Measure E), ∑' i, ‖fourierMultiplierCLM F m (b i) x‖ₑ ^ 2 =
      finrank ℂ F * eLpNorm m 2 volume ^ 2 := by
  have := FiniteDimensional.proper ℂ F
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : Countable ι := b.orthonormal.countable_of_separableSpace
  let e := stdOrthonormalBasis ℂ F
  filter_upwards [ae_all_iff.2 fun i ↦ ae_inner_fourierMultiplierCLM_apply hm (b i)] with x hx
  set h : F → Lp F 2 (volume : Measure E) :=
    fun v ↦ (memLp_conj_fourierChar_mul_smul hm x v).toLp _
  have hnorm (j : Fin (finrank ℂ F)) : ‖h (e j)‖ₑ = eLpNorm m 2 volume := by
    rw [Lp.eNorm_toLp]
    refine eLpNorm_congr_norm_ae
      (memLp_conj_fourierChar_mul_smul hm x (e j)).aestronglyMeasurable hm.aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
    simp [norm_smul]
  calc ∑' i, ‖fourierMultiplierCLM F m (b i) x‖ₑ ^ 2
      = ∑' i, ∑' j, ‖⟪h (e j), 𝓕 (b i)⟫_ℂ‖ₑ ^ 2 := by
        refine tsum_congr fun i ↦ ?_
        rw [← e.toHilbertBasis.tsum_eNorm_inner_sq]
        exact tsum_congr fun j ↦ by rw [OrthonormalBasis.coe_toHilbertBasis, hx i (e j)]
    _ = ∑' j, ∑' i, ‖⟪b.mapₗᵢ (fourierTransformₗᵢ E F) i, h (e j)⟫_ℂ‖ₑ ^ 2 := by
        rw [tsum_comm]
        refine tsum_congr fun j ↦ tsum_congr fun i ↦ ?_
        rw [HilbertBasis.mapₗᵢ_apply, Lp.fourierTransformₗᵢ_apply, ← ofReal_norm, ← ofReal_norm,
          norm_inner_symm]
    _ = finrank ℂ F * eLpNorm m 2 volume ^ 2 := by
        simp only [HilbertBasis.tsum_eNorm_inner_sq, hnorm, tsum_fintype, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The Hilbert–Schmidt energy of `M_V T_m`** is `dim F · ‖V‖₂² ‖m‖₂²` when the symbol `m` is
square integrable. It is finite when `V` is square integrable as well. -/
theorem hilbertSchmidtEnergy_multiplicationOperator_comp_fourierMultiplierCLM
    (hm : MemLp m 2 volume) (b : HilbertBasis ι ℂ (Lp F 2 (volume : Measure E))) :
    (multiplicationOperator (E := F) (p := 2) V ∘L fourierMultiplierCLM F m).hilbertSchmidtEnergy
      b = finrank ℂ F * (eLpNorm V 2 volume ^ 2 * eLpNorm m 2 volume ^ 2) := by
  have := FiniteDimensional.proper ℂ F
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : Countable ι := b.orthonormal.countable_of_separableSpace
  have hsq (f : Lp F 2 (volume : Measure E)) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    simpa [Lp.eNorm_def] using
      eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (Lp.aestronglyMeasurable f)
  have hsqV : eLpNorm V 2 volume ^ 2 = ∫⁻ x, ‖V x‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (Lp.aestronglyMeasurable V)
  calc (multiplicationOperator (E := F) (p := 2) V ∘L
        fourierMultiplierCLM F m).hilbertSchmidtEnergy b
      = ∑' i, ∫⁻ x, ‖V x‖ₑ ^ 2 * ‖fourierMultiplierCLM F m (b i) x‖ₑ ^ 2 := by
        rw [hilbertSchmidtEnergy_def]
        refine tsum_congr fun i ↦ ?_
        rw [hsq, ContinuousLinearMap.comp_apply]
        refine lintegral_congr_ae ?_
        filter_upwards [multiplicationOperator_ae V (fourierMultiplierCLM F m (b i))] with x hx
        rw [hx, eNorm_smul, mul_pow]
    _ = ∫⁻ x, ‖V x‖ₑ ^ 2 * (finrank ℂ F * eLpNorm m 2 volume ^ 2) := by
        have hmeas (i : ι) : AEMeasurable
            (fun x ↦ ‖V x‖ₑ ^ 2 * ‖fourierMultiplierCLM F m (b i) x‖ₑ ^ 2) volume :=
          ((Lp.aestronglyMeasurable V).eNorm.pow_const 2).mul
            ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)
        rw [← lintegral_tsum hmeas]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_tsum_eNorm_sq_fourierMultiplierCLM_apply hm b] with x hx
        rw [ENNReal.tsum_mul_left, hx]
    _ = finrank ℂ F * (eLpNorm V 2 volume ^ 2 * eLpNorm m 2 volume ^ 2) := by
        rw [lintegral_mul_const'' _ ((Lp.aestronglyMeasurable V).eNorm.pow_const 2),
          ← hsqV]
        ring

/-- For square-integrable `V` and `m` the operator `M_V T_m` is Hilbert–Schmidt, hence compact. -/
theorem isCompactOperator_multiplicationOperator_comp_fourierMultiplierCLM_of_memLp_two
    (hV : MemLp V 2 volume) (hm : MemLp m 2 volume) :
    IsCompactOperator (multiplicationOperator (E := F) (p := 2) V ∘L fourierMultiplierCLM F m) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp F 2 (volume : Measure E))
  refine isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := b) ?_
  rw [hilbertSchmidtEnergy_multiplicationOperator_comp_fourierMultiplierCLM hm]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top hV.eLpNorm_ne_top)
      (ENNReal.pow_ne_top hm.eLpNorm_ne_top))

end HilbertSchmidt

/-! ### Symbols vanishing at infinity: compactness -/

variable [FiniteDimensional ℂ F] [CompleteSpace F]

/-- The truncation of an `L^∞` class to a ball is square integrable. -/
private theorem memLp_two_toLp_indicator_closedBall (a : Lp ℂ ∞ (volume : Measure E)) (R : ℝ) :
    MemLp (((Lp.memLp a).indicator
      (measurableSet_closedBall (x := (0 : E)) (ε := R)).nullMeasurableSet).toLp _) 2 volume :=
  (memLp_indicator_of_memLp_top (Lp.memLp a) measurableSet_closedBall.nullMeasurableSet
    measure_closedBall_lt_top.ne 2).ae_eq
      ((Lp.memLp a).indicator measurableSet_closedBall.nullMeasurableSet).coeFn_toLp.symm

/-- **Localizing in position and frequency gives a compact operator.** If `V` and `m` vanish at
infinity, then the product `M_V T_m` of multiplication by `V` and the Fourier multiplier with
symbol `m` is compact on `L²(E, F)`, for finite-dimensional `F`. -/
theorem isCompactOperator_multiplicationOperator_comp_fourierMultiplierCLM
    (hV : VanishesAtInfinity V volume) (hm : VanishesAtInfinity m volume) :
    IsCompactOperator (multiplicationOperator (E := F) (p := 2) V ∘L fourierMultiplierCLM F m) := by
  let M : Lp ℂ ∞ (volume : Measure E) →+
      (Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E)) :=
    AddMonoidHom.mk' multiplicationOperator multiplicationOperator_add
  let T : Lp ℂ ∞ (volume : Measure E) →+
      (Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E)) :=
    AddMonoidHom.mk' (fourierMultiplierCLM F) fourierMultiplierCLM_add
  have hM : Continuous M := AddMonoidHomClass.continuous_of_bound M 1 fun a ↦ by
    simpa [M] using norm_multiplicationOperator_le (E := F) (p := 2) a
  have hT : Continuous T := AddMonoidHomClass.continuous_of_bound T 1 fun a ↦ by
    simpa [T] using norm_fourierMultiplierCLM_le (F := F) a
  have hMT : Continuous fun a : Lp ℂ ∞ (volume : Measure E) × Lp ℂ ∞ (volume : Measure E) ↦
      M a.1 ∘L T a.2 := (hM.comp continuous_fst).clm_comp (hT.comp continuous_snd)
  refine isCompactOperator_of_tendsto ((hMT.tendsto (V, m)).comp
    (hV.tendsto_toLp_indicator_closedBall.prodMk_nhds hm.tendsto_toLp_indicator_closedBall))
    (.of_forall fun R ↦ ?_)
  exact isCompactOperator_multiplicationOperator_comp_fourierMultiplierCLM_of_memLp_two
    (memLp_two_toLp_indicator_closedBall V R) (memLp_two_toLp_indicator_closedBall m R)

/-- If `V` and `m` vanish at infinity, then the product `T_m M_V` of the Fourier multiplier with
symbol `m` and multiplication by `V` is compact on `L²(E, F)`, for finite-dimensional `F`. -/
theorem isCompactOperator_fourierMultiplierCLM_comp_multiplicationOperator
    (hV : VanishesAtInfinity V volume) (hm : VanishesAtInfinity m volume) :
    IsCompactOperator (fourierMultiplierCLM F m ∘L multiplicationOperator (E := F) (p := 2) V) := by
  -- It is the adjoint of `M_{conj V} T_{conj m}`.
  have hstar {a : Lp ℂ ∞ (volume : Measure E)} (ha : VanishesAtInfinity a volume) :
      VanishesAtInfinity (star a : Lp ℂ ∞ (volume : Measure E)) volume :=
    ha.mono ((Lp.coeFn_star a).mono fun x hx ↦ by rw [hx, Pi.star_apply, norm_star])
  rw [← isCompactOperator_adjoint_iff, adjoint_comp, adjoint_fourierMultiplierCLM,
    adjoint_multiplicationOperator]
  exact isCompactOperator_multiplicationOperator_comp_fourierMultiplierCLM (hstar hV) (hstar hm)

end MeasureTheory.Lp
