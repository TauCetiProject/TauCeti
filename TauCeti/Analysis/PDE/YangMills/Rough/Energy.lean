/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TwoFormNorm
public import TauCeti.Analysis.PDE.YangMills.Rough.Curvature
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# The energy of a rough connection potential

Let `S` be a compact matrix structure group with Lie algebra `𝔤`, whose norm is that of the
`Ad`-invariant inner product of `S`, and let `A` be a `𝔤`-valued one-form on an open subset `Ω` of a
real inner product space `E` of finite dimension `d`. The pointwise size of its curvature `F` is

`|F|² = ½ ∑_{j,k} ⟨F_{jk}, F_{jk}⟩ = ∑_{j<k} ⟨F_{jk}, F_{jk}⟩`, `F_{jk} = F(eⱼ, eₖ)`,

for any orthonormal basis `(eⱼ)` of `E` (`TauCeti.twoFormNormSq`), and its energy is

`ℰ(A) = ∫_Ω |F|²`,

an element of `[0, ∞]` (`TauCeti.CompactMatrixStructureGroup.energy`). In dimension four `|F|²` is
the pairing `LinearMap.BilinForm.vectorFormInner` of `F` with itself, in which the pointwise
Bogomol'nyi inequality is stated (`TauCeti.twoFormNormSq_eq_vectorFormInner`).

A potential has **finite energy** on `Ω` when it is a rough potential, that is, of class
`W^{1,d/2}_loc(Ω)`, and its energy is finite
(`TauCeti.CompactMatrixStructureGroup.IsFiniteEnergyPotential`). On `Ω = E = ℝ⁴`, the
energy-critical dimension, these are the potentials in `W^{1,2}_loc(ℝ⁴)` with curvature in `L²(ℝ⁴)`,
the finite-energy connections of Oh and Tataru
(`TauCeti.CompactMatrixStructureGroup.isFiniteEnergyPotential_iff_of_finrank_eq_four`).

The energy is invariant under constant gauge transformations, and in dimension four under the
dilations `A ↦ c A(c ·)`; in dimension `d` a dilation multiplies it by `|c|^{4-d}`.

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.energy`: the energy, computed from any version of the
  curvature by `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.energy_eq`.
* `TauCeti.CompactMatrixStructureGroup.IsFiniteEnergyPotential`: finite-energy potentials.
* `TauCeti.CompactMatrixStructureGroup.energy_dilate`: the scaling of the energy.
* `TauCeti.CompactMatrixStructureGroup.energy_ad`: invariance under constant gauge
  transformations.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

private theorem memLp_two_iff_lintegral_ofReal_sq_norm {α G : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup G] {f : α → G} (hf : AEStronglyMeasurable f ν) :
    MemLp f 2 ν ↔ ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂ν < ∞ := by
  rw [hf.memLp_two_iff_lintegral_enorm_sq_lt_top]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The weight `c²` contributes `|c|^d` to the power `d / 2`. -/
private theorem enorm_sq_smul_rpow {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (c : ℝ)
    (d : ℕ) (y : G) :
    ‖c ^ 2 • y‖ₑ ^ (d / 2 : ℝ) = ENNReal.ofReal (|c| ^ d) * ‖y‖ₑ ^ (d / 2 : ℝ) := by
  have hd : (0 : ℝ) ≤ d / 2 := by positivity
  rw [← ofReal_norm (c ^ 2 • y), norm_smul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm y,
    ENNReal.mul_rpow_of_nonneg _ _ hd, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hd, norm_pow,
    Real.norm_eq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c), Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]

namespace CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- The **energy** `∫_Ω |F|²` on `Ω` of a potential `A` with values in the Lie algebra of `S`, where
`F` is the weak curvature of `A`. It does not depend on the choice of `F` among the functions that
agree almost everywhere (`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.energy_eq`), and it is
`∞` if `A` has no weak curvature on `Ω`. -/
def energy (Ω : Opens E) (A : E → E →L[ℝ] S.NormedLieAlgebra) (μ : Measure E := by volume_tac) :
    ℝ≥0∞ :=
  ⨅ (F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) (_ : S.HasCurvatureOn Ω A F μ),
    ∫⁻ x in Ω, ENNReal.ofReal (twoFormNormSq (F x)) ∂μ

/-- `S.IsFiniteEnergyPotential Ω A μ` says that `A` is the potential on `Ω` of a **finite-energy
connection** on the trivial bundle: it is a rough potential, that is, of class `W^{1,d/2}_loc(Ω)`
with `d = dim E`, and its curvature is square integrable on `Ω`. -/
structure IsFiniteEnergyPotential (Ω : Opens E) (A : E → E →L[ℝ] S.NormedLieAlgebra)
    (μ : Measure E := by volume_tac) : Prop where
  /-- The potential is of class `W^{1,d/2}_loc`. -/
  isRoughPotential : S.IsRoughPotential Ω A μ
  /-- The energy is finite. -/
  energy_lt_top : S.energy Ω A μ < ∞

variable {S} {μ : Measure E} {Ω Ω' : Opens E} {A A' : E → E →L[ℝ] S.NormedLieAlgebra}
  {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

/-- The energy is at most the integral of `|F|²` for a curvature `F`; there is equality by
`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.energy_eq`. -/
theorem HasCurvatureOn.energy_le (h : S.HasCurvatureOn Ω A F μ) :
    S.energy Ω A μ ≤ ∫⁻ x in Ω, ENNReal.ofReal (twoFormNormSq (F x)) ∂μ :=
  iInf₂_le F h

variable [BorelSpace E]

/-- **The energy is `∫_Ω |F|²`** for every version `F` of the curvature. -/
theorem HasCurvatureOn.energy_eq (h : S.HasCurvatureOn Ω A F μ) :
    S.energy Ω A μ = ∫⁻ x in Ω, ENNReal.ofReal (twoFormNormSq (F x)) ∂μ := by
  refine le_antisymm h.energy_le (le_iInf₂ fun F' h' => ?_)
  exact (lintegral_congr_ae ((h.ae_eq h').mono fun x hx => by simp only [hx])).le

omit [BorelSpace E] in
/-- The energy only depends on the almost-everywhere class of the potential. -/
theorem energy_congr_ae (h : A =ᵐ[μ.restrict Ω] A') : S.energy Ω A μ = S.energy Ω A' μ :=
  iInf_congr fun _ => iInf_congr_Prop
    ⟨fun hF => hF.congr_ae h, fun hF => hF.congr_ae h.symm⟩ fun _ => rfl

omit [BorelSpace E] in
/-- The energy increases with the domain. -/
theorem energy_mono (hΩ : Ω' ≤ Ω) : S.energy Ω' A μ ≤ S.energy Ω A μ :=
  le_iInf₂ fun _ hF => (hF.mono hΩ).energy_le.trans (lintegral_mono_set hΩ)

omit [BorelSpace E] in
/-- A potential without a curvature has infinite energy. -/
theorem energy_eq_top (h : ¬∃ F, S.HasCurvatureOn Ω A F μ) : S.energy Ω A μ = ∞ :=
  iInf₂_eq_top.2 fun F hF => (h ⟨F, hF⟩).elim

omit [BorelSpace E] in
/-- The zero potential has zero energy. -/
@[simp]
theorem energy_zero : S.energy Ω 0 μ = 0 :=
  nonpos_iff_eq_zero.1 (hasCurvatureOn_zero.energy_le.trans_eq (by simp))

/-- **Finite energy in terms of the operator norm**: the energy is finite exactly when the
curvature is square integrable. -/
theorem HasCurvatureOn.energy_lt_top_iff
    (h : S.HasCurvatureOn Ω A F μ) : S.energy Ω A μ < ∞ ↔ MemLp F 2 (μ.restrict Ω) := by
  have hF : MemLp F 2 (μ.restrict Ω) ↔ ∫⁻ x in Ω, ENNReal.ofReal (‖F x‖ ^ 2) ∂μ < ∞ :=
    memLp_two_iff_lintegral_ofReal_sq_norm (G := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra)
      h.aestronglyMeasurable
  have hc {f g : E → ℝ} (c : ℝ) (hc : 0 ≤ c) (hfg : ∀ x, f x ≤ c * g x)
      (hg : ∫⁻ x in Ω, ENNReal.ofReal (g x) ∂μ < ∞) :
      ∫⁻ x in Ω, ENNReal.ofReal (f x) ∂μ < ∞ :=
    calc ∫⁻ x in Ω, ENNReal.ofReal (f x) ∂μ
        ≤ ∫⁻ x in Ω, ENNReal.ofReal c * ENNReal.ofReal (g x) ∂μ :=
          lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (hfg x)).trans_eq
            (ENNReal.ofReal_mul hc)
      _ = ENNReal.ofReal c * ∫⁻ x in Ω, ENNReal.ofReal (g x) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg
  rw [h.energy_eq, hF]
  exact ⟨hc 2 two_pos.le fun x => sq_norm_le_two_mul_twoFormNormSq (F x),
    hc _ (by positivity) fun x => twoFormNormSq_le (F x)⟩

private theorem energy_ad_le (g : S.group) (A : E → E →L[ℝ] S.NormedLieAlgebra) :
    S.energy Ω (fun x => (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) μ ≤
      S.energy Ω A μ := by
  refine le_iInf₂ fun F hF => (hF.ad g).energy_le.trans_eq ?_
  refine lintegral_congr fun x => congrArg ENNReal.ofReal (twoFormNormSq_congr fun v w => ?_)
  simp

/-- **The energy is invariant under constant gauge transformations.** -/
theorem energy_ad (g : S.group) :
    S.energy Ω (fun x => (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) μ =
      S.energy Ω A μ := by
  refine le_antisymm (energy_ad_le g A) ?_
  have hA : A = fun x => (S.Ad g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      ((S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) := by
    have hg : S.Ad g⁻¹ * S.Ad g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    ext1 x; ext1 v
    exact (LinearIsometryEquiv.congr_fun hg (A x v)).symm
  conv_lhs => rw [hA]
  exact energy_ad_le g⁻¹ _

section Dilate

variable [μ.IsAddHaarMeasure]

/-- **Scaling of the energy.** In dimension `d` the dilation `A ↦ c A(c ·)` multiplies the energy by
`c⁴ / |c|^d = |c|^{4-d}`. -/
theorem energy_dilate {c : ℝ} (hc : c ≠ 0)
    (hΩ : (Ω' : Set E) = (c • ·) ⁻¹' Ω) :
    S.energy Ω' (fun x => c • A (c • x)) μ =
      ENNReal.ofReal (|c| ^ (4 - finrank ℝ E : ℤ)) * S.energy Ω A μ := by
  by_cases hF : ∃ F, S.HasCurvatureOn Ω A F μ
  swap
  · rw [energy_eq_top hF, ENNReal.mul_top (by simpa using zpow_pos (abs_pos.2 hc) _)]
    refine energy_eq_top fun ⟨F, h⟩ => hF ⟨fun x => c⁻¹ ^ 2 • F (c⁻¹ • x), ?_⟩
    have h' := h.dilate (c := c⁻¹) (Ω' := Ω) fun x hx => by simpa [hΩ, smul_smul, hc] using hx
    simpa only [smul_smul, inv_mul_cancel₀ hc, mul_inv_cancel₀ hc, one_smul] using h'
  obtain ⟨F, h⟩ := hF
  rw [h.energy_eq, (h.dilate fun x hx => by rwa [hΩ] at hx).energy_eq]
  have h1 (x : E) : ENNReal.ofReal (twoFormNormSq (c ^ 2 • F (c • x))) =
      ENNReal.ofReal (c ^ 4) * ENNReal.ofReal (twoFormNormSq (F (c • x))) := by
    rw [twoFormNormSq_smul, ENNReal.ofReal_mul (by positivity), ← pow_mul]
  have hI (f : E → ℝ≥0∞) : ∫⁻ x in Ω', f (c • x) ∂μ =
      ENNReal.ofReal |(c ^ finrank ℝ E)⁻¹| * ∫⁻ x in Ω, f x ∂μ := by
    simpa only [hΩ, zero_add] using Measure.setLIntegral_comp_add_smul μ f 0 hc Ω
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    hI fun x => ENNReal.ofReal (twoFormNormSq (F x)),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [zpow_sub₀ (abs_ne_zero.2 hc), abs_inv, abs_pow, zpow_natCast, div_eq_mul_inv]
  congr 1
  exact (Even.pow_abs (by decide) c).symm

/-- **In dimension four the energy is invariant under dilations.** -/
theorem energy_dilate_of_finrank_eq_four (hE : finrank ℝ E = 4) {c : ℝ}
    (hc : c ≠ 0) (hΩ : (Ω' : Set E) = (c • ·) ⁻¹' Ω) :
    S.energy Ω' (fun x => c • A (c • x)) μ = S.energy Ω A μ := by
  simp [energy_dilate hc hΩ, hE]

/-- **The critical norm of the curvature is invariant under dilations**: in every dimension `d`,
`∫ |c² F(c x)|^{d/2} dx = ∫ |F|^{d/2} dx`. -/
theorem lintegral_enorm_rpow_dilate {c : ℝ} (hc : c ≠ 0)
    (F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) (hΩ : (Ω' : Set E) = (c • ·) ⁻¹' Ω) :
    ∫⁻ x in Ω', ‖c ^ 2 • F (c • x)‖ₑ ^ (finrank ℝ E / 2 : ℝ) ∂μ =
      ∫⁻ x in Ω, ‖F x‖ₑ ^ (finrank ℝ E / 2 : ℝ) ∂μ := by
  have h1 (x : E) : ‖c ^ 2 • F (c • x)‖ₑ ^ (finrank ℝ E / 2 : ℝ) =
      ENNReal.ofReal (|c| ^ finrank ℝ E) * ‖F (c • x)‖ₑ ^ (finrank ℝ E / 2 : ℝ) :=
    enorm_sq_smul_rpow (G := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) c _ _
  have hI (f : E → ℝ≥0∞) : ∫⁻ x in Ω', f (c • x) ∂μ =
      ENNReal.ofReal |(c ^ finrank ℝ E)⁻¹| * ∫⁻ x in Ω, f x ∂μ := by
    simpa only [hΩ, zero_add] using Measure.setLIntegral_comp_add_smul μ f 0 hc Ω
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    hI fun x => ‖F x‖ₑ ^ (finrank ℝ E / 2 : ℝ),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_inv, abs_pow,
    mul_inv_cancel₀ (pow_ne_zero _ (abs_ne_zero.2 hc)), ENNReal.ofReal_one, one_mul]

end Dilate

namespace IsFiniteEnergyPotential

omit [BorelSpace E] in
/-- A finite-energy potential may be changed on a null set. -/
theorem congr_ae (hA : S.IsFiniteEnergyPotential Ω A μ) (h : A =ᵐ[μ.restrict Ω] A') :
    S.IsFiniteEnergyPotential Ω A' μ :=
  ⟨hA.isRoughPotential.congr_ae h, energy_congr_ae h ▸ hA.energy_lt_top⟩

omit [BorelSpace E] in
/-- Finite-energy potentials restrict to smaller open sets. -/
theorem mono (hA : S.IsFiniteEnergyPotential Ω A μ) (hΩ : Ω' ≤ Ω) :
    S.IsFiniteEnergyPotential Ω' A μ :=
  ⟨hA.isRoughPotential.mono hΩ, (energy_mono hΩ).trans_lt hA.energy_lt_top⟩

/-- Constant gauge transformations preserve finite-energy potentials. -/
theorem ad (hA : S.IsFiniteEnergyPotential Ω A μ) (g : S.group) :
    S.IsFiniteEnergyPotential Ω
      (fun x => (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) μ :=
  ⟨hA.isRoughPotential.ad g, (energy_ad g).trans_lt hA.energy_lt_top⟩

/-- Dilations preserve finite-energy potentials. -/
theorem dilate [μ.IsAddHaarMeasure] {c : ℝ} (hA : S.IsFiniteEnergyPotential Ω A μ)
    (hΩ : (Ω' : Set E) = (c • ·) ⁻¹' Ω) :
    S.IsFiniteEnergyPotential Ω' (fun x => c • A (c • x)) μ := by
  refine ⟨hA.isRoughPotential.dilate fun x hx => by rwa [hΩ] at hx, ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · rw [show (fun x => (0 : ℝ) • A ((0 : ℝ) • x)) = 0 from funext fun x => zero_smul ℝ _,
      energy_zero]
    exact ENNReal.zero_lt_top
  · rw [energy_dilate hc hΩ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA.energy_lt_top

end IsFiniteEnergyPotential

omit [BorelSpace E] in
/-- The zero potential has finite energy. -/
theorem isFiniteEnergyPotential_zero : S.IsFiniteEnergyPotential Ω 0 μ :=
  ⟨isRoughPotential_iff.2 memW1pLoc_zero, by simp⟩

/-- **Finite-energy potentials in dimension four** are the potentials of class `W^{1,2}_loc` with
square integrable curvature. -/
theorem isFiniteEnergyPotential_iff_of_finrank_eq_four
    (hE : finrank ℝ E = 4) : S.IsFiniteEnergyPotential Ω A μ ↔
      MemW1pLoc 2 Ω A μ ∧ ∃ F, S.HasCurvatureOn Ω A F μ ∧ MemLp F 2 (μ.restrict Ω) := by
  have h2 : ((finrank ℝ E : ℕ) / 2 : ℝ≥0∞) = 2 := by
    rw [hE, ENNReal.div_eq_inv_mul, show ((4 : ℕ) : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hr : S.IsRoughPotential Ω A μ ↔ MemW1pLoc 2 Ω A μ := by rw [isRoughPotential_iff, h2]
  constructor
  · intro h
    obtain ⟨F, hF⟩ := h.isRoughPotential.exists_hasCurvatureOn
    exact ⟨hr.1 h.isRoughPotential, F, hF, hF.energy_lt_top_iff.1 h.energy_lt_top⟩
  · rintro ⟨hA, F, hF, hF2⟩
    exact ⟨hr.2 hA, hF.energy_lt_top_iff.2 hF2⟩

end CompactMatrixStructureGroup

end TauCeti
