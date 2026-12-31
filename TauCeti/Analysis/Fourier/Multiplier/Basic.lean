/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bounded Fourier multiplier tests on Banach-valued functions

A symbol is uniformly essentially bounded in operator norm, and each fixed-vector orbit is
almost-everywhere strongly measurable with respect to the specified measure (volume for
multipliers). Operator-norm measurability is not required. Such a symbol sends every Bochner
integrable frequency datum to another integrable datum.

`FourierMultiplierBound p m C` tests the estimate with constant `C` on inverse Fourier
transforms of integrable frequency data, when those inverse transforms belong to `Lᵖ`.
Its sum and composition rules retain this entire core; in particular composition does not
require the intermediate physical-space function to be integrable. Constant symbols give the
usual fibrewise continuous linear maps, and a symbol strongly continuous and bounded off one point
is a symbol for every measure vanishing on singletons. Symbols and bounds depend only on
almost-everywhere equality.

Multiplier bounds require complex Banach fibres. The symbol predicate is defined for complex
normed fibres on arbitrary measured frequency domains.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

section Symbols

variable {V X Y Z : Type*} [MeasurableSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- An operator-valued Fourier symbol has a uniform essential operator-norm bound and
almost-everywhere strongly measurable orbits on each fixed vector, with respect to `μ`. -/
def IsFourierSymbol (μ : Measure V) (m : V → X →L[ℂ] Y) : Prop :=
  (∃ B : ℝ, ∀ᵐ ξ ∂μ, ‖m ξ‖ ≤ B) ∧
    ∀ x, AEStronglyMeasurable (fun ξ ↦ m ξ x) μ

variable {μ : Measure V} {m n : V → X →L[ℂ] Y}

/-- Characterization of uniformly essentially bounded symbols with almost-everywhere strongly
measurable fixed-vector orbits with respect to `μ`. -/
theorem isFourierSymbol_iff : IsFourierSymbol μ m ↔
    (∃ B : ℝ, ∀ᵐ ξ ∂μ, ‖m ξ‖ ≤ B) ∧
      ∀ x, AEStronglyMeasurable (fun ξ ↦ m ξ x) μ := (Iff.rfl)

/-- A scalar symbol on a nonzero normed fibre is a symbol on every complex normed fibre,
including the zero fibre. -/
theorem IsFourierSymbol.smul_id [Nontrivial X] {m : V → ℂ}
    (hm : IsFourierSymbol μ (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X)) :
    IsFourierSymbol μ (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ Y) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hmeas : AEStronglyMeasurable m μ := by
    apply (aestronglyMeasurable_smul_const_iff hx).mp
    simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] using
      (isFourierSymbol_iff.mp hm).2 x
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp hm).1
  have hb : ∀ᵐ ξ ∂μ, ‖m ξ‖ ≤ B := by
    simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using hB
  refine isFourierSymbol_iff.mpr ⟨⟨B, ?_⟩, fun y ↦ by simpa using hmeas.smul_const y⟩
  filter_upwards [hb] with ξ hξ
  calc
    ‖m ξ • ContinuousLinearMap.id ℂ Y‖ ≤ ‖m ξ‖ * 1 := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
    _ ≤ B := by simpa only [mul_one] using hξ

/-- The scalar operator field `ξ ↦ m ξ • id_X` of an essentially bounded function `m` is a
Fourier symbol. -/
theorem _root_.MeasureTheory.Lp.isFourierSymbol_smul_id (m : Lp ℂ ∞ μ) :
    IsFourierSymbol μ (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) := by
  refine isFourierSymbol_iff.2 ⟨⟨‖m‖, ?_⟩, fun x ↦ ?_⟩
  · filter_upwards [Lp.ae_norm_le_norm_top m] with ξ hξ
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans hξ
  · simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] using
      (Lp.aestronglyMeasurable m).smul_const x

/-- Precomposition by a quasi-measure-preserving map preserves the essential bound and
almost-everywhere strongly measurable fixed-vector orbits of a Fourier symbol. -/
theorem IsFourierSymbol.comp_quasiMeasurePreserving {W : Type*} [MeasurableSpace W]
    {ν : Measure W} {f : W → V} (hm : IsFourierSymbol μ m)
    (hf : QuasiMeasurePreserving f ν μ) : IsFourierSymbol ν (m ∘ f) := by
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp hm).1
  exact isFourierSymbol_iff.mpr ⟨⟨B, hf.ae hB⟩, fun x ↦
    ((isFourierSymbol_iff.mp hm).2 x).comp_quasiMeasurePreserving hf⟩

/-- A Fourier symbol that is Bochner measurable in operator norm belongs to `L∞`. -/
theorem IsFourierSymbol.memLp_top (h : IsFourierSymbol μ m) (hm : AEStronglyMeasurable m μ) :
    MemLp m ∞ μ := by
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp h).1
  exact memLp_top_of_bound hm B hB

/-- Every fixed-vector orbit of a Fourier symbol is essentially bounded. -/
theorem IsFourierSymbol.memLp_top_apply (hm : IsFourierSymbol μ m) (x : X) :
    MemLp (fun ξ ↦ m ξ x) ∞ μ := by
  obtain ⟨⟨B, hB⟩, hmeas⟩ := isFourierSymbol_iff.mp hm
  exact memLp_top_of_bound (hmeas x) (B * ‖x‖)
    (hB.mono fun ξ hξ ↦ (m ξ).le_of_opNorm_le hξ x)

/-- Multiplication by a symbol preserves Bochner integrability of frequency data. -/
theorem IsFourierSymbol.integrable_apply (hm : IsFourierSymbol μ m) {a : V → X}
    (ha : Integrable a μ) : Integrable (fun ξ ↦ m ξ (a ξ)) μ := by
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp hm).1
  exact ha.clm_apply_of_forall (isFourierSymbol_iff.mp hm).2 hB

/-- Almost-everywhere equal symbols have the same boundedness and measurability properties. -/
theorem IsFourierSymbol.congr (hm : IsFourierSymbol μ m) (hmn : m =ᵐ[μ] n) :
    IsFourierSymbol μ n := by
  refine isFourierSymbol_iff.mpr ⟨?_, fun x ↦
    ((isFourierSymbol_iff.mp hm).2 x).congr (hmn.mono fun ξ hξ ↦ congrArg (fun T ↦ T x) hξ)⟩
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp hm).1
  exact ⟨B, hB.congr (hmn.mono fun ξ hξ ↦ by rw [hξ])⟩

/-- A symbol strongly continuous off a point `a` and bounded there is a Fourier symbol for every
measure vanishing on singletons of a second-countable frequency space. -/
theorem isFourierSymbol_of_continuousOn [TopologicalSpace V] [SecondCountableTopology V]
    [OpensMeasurableSpace V] [MeasurableSingletonClass V] [NullSingletonClass μ] {a : V}
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {a}ᶜ) {C : ℝ} (hb : ∀ ξ ≠ a, ‖m ξ‖ ≤ C) :
    IsFourierSymbol μ m :=
  isFourierSymbol_iff.mpr ⟨⟨C, (Measure.ae_ne μ a).mono hb⟩, fun x ↦ by
    simpa only [restrict_compl_singleton] using
      (hm x).aestronglyMeasurable (μ := μ) (measurableSet_singleton a).compl⟩

/-- Every constant operator field is a Fourier symbol. -/
@[simp]
theorem _root_.ContinuousLinearMap.isFourierSymbol_const (A : X →L[ℂ] Y) (μ : Measure V) :
    IsFourierSymbol μ (fun _ : V ↦ A) :=
  isFourierSymbol_iff.mpr
    ⟨⟨‖A‖, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩, fun _ ↦ aestronglyMeasurable_const⟩

/-- Multiplication by an essentially bounded measurable scalar function preserves Fourier
symbols, without requiring operator-norm measurability. -/
theorem _root_.MeasureTheory.MemLp.isFourierSymbol_smul {f : V → ℂ} (hf : MemLp f ∞ μ)
    (hm : IsFourierSymbol μ m) : IsFourierSymbol μ (fun ξ ↦ f ξ • m ξ) := by
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
    (by simpa only [eLpNorm_exponent_top hf.aestronglyMeasurable] using hf.eLpNorm_lt_top)
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp hm).1
  refine isFourierSymbol_iff.mpr ⟨⟨(C : ℝ) * max B 0, ?_⟩, fun x ↦ ?_⟩
  · filter_upwards [hC, hB] with ξ hξ hξ'
    rw [norm_smul]
    exact mul_le_mul (by exact_mod_cast hξ) (hξ'.trans (le_max_left _ _))
      (norm_nonneg _) C.val_nonneg
  · simpa only [FunLike.coe_smul, Pi.smul_apply, Pi.smul_def'] using
      hf.aestronglyMeasurable.smul ((isFourierSymbol_iff.mp hm).2 x)

/-- An essentially bounded measurable scalar function acts as a Fourier symbol on every
complex normed fibre, including the zero fibre. -/
theorem _root_.MeasureTheory.MemLp.isFourierSymbol_smul_id
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] {f : V → ℂ} (hf : MemLp f ∞ μ) :
    IsFourierSymbol μ (fun ξ ↦ f ξ • ContinuousLinearMap.id ℂ X) :=
  hf.isFourierSymbol_smul ((ContinuousLinearMap.id ℂ X).isFourierSymbol_const μ)

/-- The zero operator field is a Fourier symbol for every measure. -/
@[simp]
theorem isFourierSymbol_zero : IsFourierSymbol μ (0 : V → X →L[ℂ] Y) := by
  simpa only [Pi.zero_def] using (0 : X →L[ℂ] Y).isFourierSymbol_const μ

/-- Sums of Fourier symbols are Fourier symbols. -/
theorem IsFourierSymbol.add (hm : IsFourierSymbol μ m) (hn : IsFourierSymbol μ n) :
    IsFourierSymbol μ (m + n) := by
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp hm).1
  obtain ⟨K, hK⟩ := (isFourierSymbol_iff.mp hn).1
  refine isFourierSymbol_iff.mpr ⟨⟨B + K, ?_⟩, fun x ↦ ?_⟩
  · filter_upwards [hB, hK] with ξ hξ hξ'
    exact (norm_add_le _ _).trans (add_le_add hξ hξ')
  · simpa only [FunLike.coe_add, Pi.add_def] using
      ((isFourierSymbol_iff.mp hm).2 x).add ((isFourierSymbol_iff.mp hn).2 x)

/-- Scalar multiples of Fourier symbols are Fourier symbols. -/
theorem IsFourierSymbol.smul (hm : IsFourierSymbol μ m) (c : ℂ) :
    IsFourierSymbol μ (c • m) := by
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp hm).1
  refine isFourierSymbol_iff.mpr ⟨⟨‖c‖ * B, ?_⟩, fun x ↦ ?_⟩
  · filter_upwards [hB] with ξ hξ
    simpa only [Pi.smul_apply, norm_smul] using mul_le_mul_of_nonneg_left hξ (norm_nonneg c)
  · simpa only [FunLike.coe_smul, Pi.smul_def] using
      ((isFourierSymbol_iff.mp hm).2 x).const_smul c

/-- Negatives of Fourier symbols are Fourier symbols. -/
theorem IsFourierSymbol.neg (hm : IsFourierSymbol μ m) : IsFourierSymbol μ (-m) := by
  simpa only [neg_one_smul] using hm.smul (-1)

/-- Differences of Fourier symbols are Fourier symbols. -/
theorem IsFourierSymbol.sub (hm : IsFourierSymbol μ m) (hn : IsFourierSymbol μ n) :
    IsFourierSymbol μ (m - n) := by
  simpa only [sub_eq_add_neg] using hm.add hn.neg

/-- Composable Fourier symbols are closed under pointwise composition. -/
theorem IsFourierSymbol.comp {n : V → Y →L[ℂ] Z} (hn : IsFourierSymbol μ n)
    (hm : IsFourierSymbol μ m) : IsFourierSymbol μ (fun ξ ↦ (n ξ).comp (m ξ)) := by
  obtain ⟨B, hB⟩ := (isFourierSymbol_iff.mp hm).1
  obtain ⟨K, hK⟩ := (isFourierSymbol_iff.mp hn).1
  refine isFourierSymbol_iff.mpr ⟨⟨max K 0 * max B 0, ?_⟩, fun x ↦ ?_⟩
  · filter_upwards [hB, hK] with ξ hξ hξ'
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hξ'.trans (le_max_left _ _)) (hξ.trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _))
  · simpa only [ContinuousLinearMap.comp_apply] using
      ((isFourierSymbol_iff.mp hm).2 x).clm_apply_of_forall (isFourierSymbol_iff.mp hn).2

end Symbols

variable {V X Y Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]

/-- A Fourier multiplier estimate on the full inverse Fourier image of integrable data.
The input inverse transform must belong to `Lᵖ`; the output must also belong to `Lᵖ`
and satisfy the estimate. -/
structure FourierMultiplierBound [CompleteSpace X] [CompleteSpace Y] (p : ℝ≥0∞)
    (m : V → X →L[ℂ] Y) (C : ℝ≥0) : Prop where
  /-- Essential boundedness and almost-everywhere strong measurability of each fixed-vector
  orbit with respect to volume. -/
  isFourierSymbol : IsFourierSymbol volume m
  /-- The output belongs to `Lᵖ` and satisfies the seminorm bound whenever the frequency datum
  is integrable and its inverse Fourier transform belongs to `Lᵖ`. -/
  memLp_and_eLpNorm_le {a : V → X} (ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume) :
    MemLp (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ∧
      eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ≤ C * eLpNorm (𝓕⁻ a) p volume

variable [CompleteSpace X] [CompleteSpace Y]
  {m n : V → X →L[ℂ] Y} {p : ℝ≥0∞} {C D : ℝ≥0}

/-- Characterization by integrable Fourier data and their inverse transforms. Integrability
of the multiplied datum follows from the symbol condition. -/
theorem fourierMultiplierBound_iff : FourierMultiplierBound p m C ↔
    IsFourierSymbol volume m ∧ ∀ a : V → X, Integrable a → MemLp (𝓕⁻ a) p volume →
      MemLp (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ∧
        eLpNorm (𝓕⁻ (fun ξ ↦ m ξ (a ξ))) p volume ≤ C * eLpNorm (𝓕⁻ a) p volume := by
  constructor
  · intro h
    exact ⟨h.isFourierSymbol, fun a ha hap ↦ h.memLp_and_eLpNorm_le ha hap⟩
  · rintro ⟨hm, h⟩
    exact ⟨hm, fun ha hap ↦ h _ ha hap⟩

/-- For a nonzero exponent, an estimate on the full inverse Fourier core implies a
multiplier bound: finiteness of the output seminorm supplies its `MemLp` condition. -/
theorem FourierMultiplierBound.of_eLpNorm_le (hp : p ≠ 0)
    (hm : IsFourierSymbol volume m)
    (h : ∀ a : V → X, Integrable a → MemLp (𝓕⁻ a) p volume →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (a ξ)) p volume ≤ C * eLpNorm (𝓕⁻ a) p volume) :
    FourierMultiplierBound p m C := by
  refine ⟨hm, fun {a} ha hap ↦ ?_⟩
  have hle := h a ha hap
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp).2
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hap.eLpNorm_lt_top)), hle⟩

/-- Enlarging the constant preserves a multiplier bound. -/
theorem FourierMultiplierBound.mono (h : FourierMultiplierBound p m C) (hCD : C ≤ D) :
    FourierMultiplierBound p m D := by
  refine fourierMultiplierBound_iff.mpr ⟨h.isFourierSymbol, fun a ha hap ↦ ?_⟩
  obtain ⟨hmp, hle⟩ := h.memLp_and_eLpNorm_le ha hap
  exact ⟨hmp, hle.trans (by gcongr)⟩

/-- Multiplier bounds are unchanged by almost-everywhere changes to the symbol. -/
theorem FourierMultiplierBound.congr (h : FourierMultiplierBound p m C)
    (hmn : m =ᵐ[volume] n) : FourierMultiplierBound p n C := by
  refine fourierMultiplierBound_iff.mpr ⟨h.isFourierSymbol.congr hmn, fun a ha hap ↦ ?_⟩
  have heq : 𝓕⁻ (fun ξ ↦ m ξ (a ξ)) = 𝓕⁻ (fun ξ ↦ n ξ (a ξ)) :=
    funext (Real.fourierInv_congr_ae (hmn.mono fun ξ hξ ↦ congrArg (fun T ↦ T (a ξ)) hξ))
  simpa only [heq] using h.memLp_and_eLpNorm_le ha hap

/-- The sum rule for Fourier multiplier estimates when `1 ≤ p`. -/
theorem FourierMultiplierBound.add (hm : FourierMultiplierBound p m C)
    (hn : FourierMultiplierBound p n D) (hp : 1 ≤ p) :
    FourierMultiplierBound p (m + n) (C + D) := by
  refine fourierMultiplierBound_iff.mpr ⟨hm.isFourierSymbol.add hn.isFourierSymbol,
    fun a ha hap ↦ ?_⟩
  obtain ⟨hmp, hmle⟩ := hm.memLp_and_eLpNorm_le ha hap
  obtain ⟨hnp, hnle⟩ := hn.memLp_and_eLpNorm_le ha hap
  have heq : 𝓕⁻ (fun ξ ↦ (m + n) ξ (a ξ)) =
      𝓕⁻ (fun ξ ↦ m ξ (a ξ)) + 𝓕⁻ (fun ξ ↦ n ξ (a ξ)) := by
    simpa only [FunLike.coe_add, Pi.add_def] using
      (hm.isFourierSymbol.integrable_apply ha).fourierInv_add
        (hn.isFourierSymbol.integrable_apply ha)
  rw [heq]
  exact ⟨hmp.add hnp, (eLpNorm_add_le hp).trans
    (by simpa only [ENNReal.coe_add, add_mul] using add_le_add hmle hnle)⟩

/-- Scaling a symbol scales its multiplier bound by the norm of the scalar. -/
theorem FourierMultiplierBound.smul (hm : FourierMultiplierBound p m C) (c : ℂ) :
    FourierMultiplierBound p (c • m) (‖c‖₊ * C) := by
  refine fourierMultiplierBound_iff.mpr ⟨hm.isFourierSymbol.smul c, fun a ha hap ↦ ?_⟩
  obtain ⟨hmp, hmle⟩ := hm.memLp_and_eLpNorm_le ha hap
  have heq : 𝓕⁻ (fun ξ ↦ (c • m) ξ (a ξ)) = c • 𝓕⁻ (fun ξ ↦ m ξ (a ξ)) := by
    simpa only [FunLike.coe_smul, Pi.smul_def] using
      Real.fourierInv_const_smul c (fun ξ ↦ m ξ (a ξ))
  rw [heq, eLpNorm_const_smul, ENNReal.coe_mul, mul_assoc, ← eNorm_eq_nnNorm]
  exact ⟨hmp.const_smul c, mul_le_mul_right hmle _⟩

/-- Negating a symbol preserves every multiplier bound. -/
theorem FourierMultiplierBound.neg (hm : FourierMultiplierBound p m C) :
    FourierMultiplierBound p (-m) C := by
  simpa using hm.smul (-1)

/-- The difference rule for Fourier multiplier estimates when `1 ≤ p`. -/
theorem FourierMultiplierBound.sub (hm : FourierMultiplierBound p m C)
    (hn : FourierMultiplierBound p n D) (hp : 1 ≤ p) :
    FourierMultiplierBound p (m - n) (C + D) := by
  simpa only [sub_eq_add_neg] using hm.add hn.neg hp

/-- The product rule for composable Fourier multipliers. -/
theorem FourierMultiplierBound.comp {n : V → Y →L[ℂ] Z}
    (hn : FourierMultiplierBound p n D) (hm : FourierMultiplierBound p m C) :
    FourierMultiplierBound p (fun ξ ↦ (n ξ).comp (m ξ)) (D * C) := by
  refine fourierMultiplierBound_iff.mpr ⟨hn.isFourierSymbol.comp hm.isFourierSymbol,
    fun a ha hap ↦ ?_⟩
  obtain ⟨hmp, hmle⟩ := hm.memLp_and_eLpNorm_le ha hap
  obtain ⟨hnp, hnle⟩ := hn.memLp_and_eLpNorm_le (hm.isFourierSymbol.integrable_apply ha) hmp
  simp only [ContinuousLinearMap.comp_apply]
  refine ⟨hnp, hnle.trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr

/-- A constant symbol has multiplier bound its operator norm. For the fibrewise action
identity, see `ContinuousLinearMap.fourierInv_comp`. -/
theorem _root_.ContinuousLinearMap.fourierMultiplierBound_const
    (A : X →L[ℂ] Y) : FourierMultiplierBound p (fun _ : V ↦ A) ‖A‖₊ := by
  refine fourierMultiplierBound_iff.mpr ⟨A.isFourierSymbol_const volume, fun a ha hap ↦ ?_⟩
  have heq : 𝓕⁻ (fun ξ ↦ A (a ξ)) = fun x ↦ A (𝓕⁻ a x) := funext (A.fourierInv_comp ha)
  rw [heq]
  exact ⟨A.comp_memLp' hap, by simpa only [eNorm_eq_nnNorm] using A.eLpNorm_comp_le⟩

/-- Restricting frequencies to a set `s` with multiplier bound `C` on the input space, and then
applying a fixed operator `A`, has multiplier bound `‖A‖ C`. -/
theorem FourierMultiplierBound.indicator_const {s : Set V}
    (hs : FourierMultiplierBound p (s.indicator fun _ ↦ ContinuousLinearMap.id ℂ X) C)
    (A : X →L[ℂ] Y) : FourierMultiplierBound p (s.indicator fun _ ↦ A) (‖A‖₊ * C) := by
  refine ((A.fourierMultiplierBound_const (V := V)).comp hs).congr (.of_eq ?_)
  simpa only [ContinuousLinearMap.comp_id] using
    Set.comp_indicator_const (s := s) (ContinuousLinearMap.id ℂ X) A.comp A.comp_zero

/-- Applying a fixed operator `A`, and then restricting frequencies to a set `s` with multiplier
bound `C` on the output space, has multiplier bound `‖A‖ C`. -/
theorem FourierMultiplierBound.indicator_const_of_codomain {s : Set V}
    (hs : FourierMultiplierBound p (s.indicator fun _ ↦ ContinuousLinearMap.id ℂ Y) C)
    (A : X →L[ℂ] Y) : FourierMultiplierBound p (s.indicator fun _ ↦ A) (‖A‖₊ * C) := by
  rw [mul_comm]
  refine (hs.comp (A.fourierMultiplierBound_const (V := V))).congr (.of_eq ?_)
  simpa only [ContinuousLinearMap.id_comp] using
    Set.comp_indicator_const (s := s) (ContinuousLinearMap.id ℂ Y) (·.comp A) A.zero_comp

/-- The identity symbol has Fourier multiplier bound one, including on the zero fibre. -/
theorem fourierMultiplierBound_id :
    FourierMultiplierBound p (fun _ : V ↦ ContinuousLinearMap.id ℂ X) 1 := by
  have hnorm : ‖ContinuousLinearMap.id ℂ X‖₊ ≤ 1 := by
    exact_mod_cast (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := X))
  exact ((ContinuousLinearMap.id ℂ X).fourierMultiplierBound_const).mono hnorm

/-- Finite products of scalar Fourier multiplier symbols have the product bound.
No restriction on the exponent is needed. -/
theorem fourierMultiplierBound_finsetProd {ι : Type*} {s : Finset ι} {m : ι → V → ℂ} {C : ι → ℝ≥0}
    (h : ∀ i ∈ s, FourierMultiplierBound p
      (fun ξ ↦ m i ξ • ContinuousLinearMap.id ℂ X) (C i)) :
    FourierMultiplierBound p
      (fun ξ ↦ (∏ i ∈ s, m i ξ) • ContinuousLinearMap.id ℂ X) (∏ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, one_smul] using
      (fourierMultiplierBound_id (V := V) (X := X) (p := p))
  | @insert i s hi ih =>
    have hs := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    have hb := (h i (Finset.mem_insert_self i s)).comp hs
    simpa only [Finset.prod_insert hi, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp, smul_smul,
      mul_comm] using hb

/-- Every nonnegative constant bounds the zero multiplier. -/
@[simp]
theorem fourierMultiplierBound_zero : FourierMultiplierBound p (0 : V → X →L[ℂ] Y) C := by
  refine fourierMultiplierBound_iff.mpr ⟨isFourierSymbol_zero, fun a _ _ ↦ ?_⟩
  have hz : 𝓕⁻ (fun _ : V ↦ (0 : Y)) = 0 := by
    simpa only [zero_smul, Pi.zero_def] using
      (Real.fourierInv_const_smul (0 : ℂ) (0 : V → Y))
  simp [hz]

/-- The sum rule for finitely many Fourier multiplier estimates when `1 ≤ p`: a finite sum of
symbols has the sum of their bounds. -/
theorem fourierMultiplierBound_finsetSum {ι : Type*} {s : Finset ι} {m : ι → V → X →L[ℂ] Y}
    {C : ι → ℝ≥0} (hp : 1 ≤ p) (h : ∀ i ∈ s, FourierMultiplierBound p (m i) (C i)) :
    FourierMultiplierBound p (fun ξ ↦ ∑ i ∈ s, m i ξ) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fourierMultiplierBound_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) hp

end TauCeti
