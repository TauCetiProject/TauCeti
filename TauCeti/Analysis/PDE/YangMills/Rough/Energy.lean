/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Bilinear
public import TauCeti.Analysis.PDE.YangMills.Rough.Curvature
public import TauCeti.Analysis.Sobolev.VectorD1p.Membership
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# The energy of a rough connection potential

Let `S` be a compact matrix structure group with Lie algebra `𝔤`, whose norm is that of the
`Ad`-invariant inner product of `S`, and let `A` be a `𝔤`-valued one-form on an open subset `Ω` of a
real inner product space `E` of finite dimension `d`. The pointwise size of its curvature `F` is

`|F|² = ½ ∑_{j,k} ⟨F_{jk}, F_{jk}⟩ = ∑_{j<k} ⟨F_{jk}, F_{jk}⟩`, `F_{jk} = F(eⱼ, eₖ)`,

for any orthonormal basis `(eⱼ)` of `E`, that is half the Hilbert–Schmidt energy
`ContinuousLinearMap.bilinearHilbertSchmidtEnergy` of `F`, and its energy is

`ℰ(A) = ∫_Ω |F|²`,

an element of `[0, ∞]` (`TauCeti.CompactMatrixStructureGroup.energy`). The density
`|F|²` is the pairing `LinearMap.BilinForm.vectorFormInner` of `F` with itself, in which the
pointwise Bogomol'nyi inequality of dimension four is stated
(`ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_two_mul_vectorFormInner`).

A potential has **finite energy** on `Ω` when it is a rough potential, that is, of class
`W^{1,d/2}_loc(Ω)`, and its energy is finite
(`TauCeti.CompactMatrixStructureGroup.IsFiniteEnergyPotential`). On `Ω = E = ℝ⁴`, the
energy-critical dimension, these are the potentials in `W^{1,2}_loc(ℝ⁴)` with curvature in `L²(ℝ⁴)`,
the finite-energy connections of Oh and Tataru
(`TauCeti.CompactMatrixStructureGroup.isFiniteEnergyPotential_iff_of_finrank_eq_four`).

The energy is invariant under translations and constant gauge transformations, and in dimension four
under the dilations `A ↦ c A(c ·)`; in dimension `d` a dilation multiplies it by `|c|^{4-d}`.

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.energy`: the energy, computed from any version of the
  curvature by `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.energy_eq`.
* `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.toReal_energy_eq_integral`: a finite energy as
  a Bochner integral.
* `TauCeti.CompactMatrixStructureGroup.IsFiniteEnergyPotential`: finite-energy potentials, which
  are the rough potentials with square integrable curvature
  (`TauCeti.CompactMatrixStructureGroup.isFiniteEnergyPotential_iff`).
* `HasCurvatureOn.memLpLoc_sqrt_half_bilinearHilbertSchmidtEnergy`, in the namespace
  `TauCeti.CompactMatrixStructureGroup`: `|F|` is in `L^{d/2}_loc` for a rough potential.
* `TauCeti.CompactMatrixStructureGroup.isFiniteEnergyPotential_of_memD1p`: in dimension four,
  potentials in `\dot H¹` have finite energy.
* `TauCeti.CompactMatrixStructureGroup.energy_dilate`: the scaling of the energy.
* `TauCeti.CompactMatrixStructureGroup.energy_Ad`: invariance under constant gauge
  transformations.
* `TauCeti.CompactMatrixStructureGroup.energy_comp_add_right`: invariance under translations.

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

namespace CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- The **energy** `∫_Ω |F|²` on `Ω` of a potential `A` with values in the Lie algebra of `S`, where
`F` is the weak curvature of `A` and `|F|²` is half the Hilbert–Schmidt energy of `F`. It does not
depend on the choice of `F` among the functions that agree almost everywhere
(`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.energy_eq`), and it is `∞` if `A` has no weak
curvature on `Ω`. -/
def energy (Ω : Opens E) (A : E → E →L[ℝ] S.NormedLieAlgebra) (μ : Measure E := by volume_tac) :
    ℝ≥0∞ :=
  ⨅ (F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) (_ : S.HasCurvatureOn Ω A F μ),
    ∫⁻ x in Ω, ENNReal.ofReal (2⁻¹ * (F x).bilinearHilbertSchmidtEnergy) ∂μ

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
    S.energy Ω A μ ≤ ∫⁻ x in Ω, ENNReal.ofReal (2⁻¹ * (F x).bilinearHilbertSchmidtEnergy) ∂μ :=
  iInf₂_le F h

variable [BorelSpace E]

/-- **The energy is `∫_Ω |F|²`** for every version `F` of the curvature. -/
theorem HasCurvatureOn.energy_eq (h : S.HasCurvatureOn Ω A F μ) :
    S.energy Ω A μ = ∫⁻ x in Ω, ENNReal.ofReal (2⁻¹ * (F x).bilinearHilbertSchmidtEnergy) ∂μ := by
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

namespace HasCurvatureOn

omit [BorelSpace E] in
private theorem aestronglyMeasurable_half_energy (h : S.HasCurvatureOn Ω A F μ) :
    AEStronglyMeasurable (fun x => 2⁻¹ * (F x).bilinearHilbertSchmidtEnergy) (μ.restrict Ω) :=
  (continuous_const.mul ContinuousLinearMap.continuous_bilinearHilbertSchmidtEnergy)
    |>.comp_aestronglyMeasurable h.aestronglyMeasurable

omit [MeasurableSpace E] [BorelSpace E] in
private theorem half_energy_nonneg (T : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) :
    0 ≤ 2⁻¹ * T.bilinearHilbertSchmidtEnergy :=
  mul_nonneg (by norm_num) T.bilinearHilbertSchmidtEnergy_nonneg

/-- **The energy as a Bochner integral** `∫_Ω |F|²`. Both sides are `0` if the energy is
infinite. -/
theorem toReal_energy_eq_integral (h : S.HasCurvatureOn Ω A F μ) :
    (S.energy Ω A μ).toReal = ∫ x in Ω, 2⁻¹ * (F x).bilinearHilbertSchmidtEnergy ∂μ := by
  rw [h.energy_eq, integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => half_energy_nonneg (F x))
    h.aestronglyMeasurable_half_energy]

/-- The energy density of a potential of finite energy is integrable. -/
theorem integrableOn_half_bilinearHilbertSchmidtEnergy (h : S.HasCurvatureOn Ω A F μ)
    (hE : S.energy Ω A μ < ∞) :
    IntegrableOn (fun x => 2⁻¹ * (F x).bilinearHilbertSchmidtEnergy) Ω μ := by
  have hne := hE.ne
  rw [h.energy_eq] at hne
  exact (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable_half_energy
    (.of_forall fun x => half_energy_nonneg (F x))).1 hne

end HasCurvatureOn

/-- **Finite energy in terms of the operator norm**: the energy is finite exactly when the
curvature is square integrable. -/
theorem HasCurvatureOn.energy_lt_top_iff
    (h : S.HasCurvatureOn Ω A F μ) : S.energy Ω A μ < ∞ ↔ MemLp F 2 (μ.restrict Ω) := by
  have hF : MemLp F 2 (μ.restrict Ω) ↔ ∫⁻ x in Ω, ENNReal.ofReal (‖F x‖ ^ 2) ∂μ < ∞ := by
    rw [h.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top]
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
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
  exact ⟨hc 2 two_pos.le fun x => by
      simpa using (F x).sq_norm_le_bilinearHilbertSchmidtEnergy,
    hc (2⁻¹ * (finrank ℝ E * finrank ℝ E)) (by positivity) fun x => by
      rw [mul_assoc]
      gcongr
      exact (F x).bilinearHilbertSchmidtEnergy_le_finrank_mul_finrank_mul_sq_norm⟩

/-- **The size `|F| = (½ ∑_{j,k} |F_{jk}|²)^{1/2}` of the curvature of a rough potential lies in
`L^{d/2}_loc`**, in dimension `d`. -/
theorem HasCurvatureOn.memLpLoc_sqrt_half_bilinearHilbertSchmidtEnergy [μ.IsAddHaarMeasure]
    (h : S.HasCurvatureOn Ω A F μ) (hA : S.IsRoughPotential Ω A μ) :
    MemLpLoc (finrank ℝ E / 2) Ω (fun x => √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy)) μ :=
  memLpLoc_iff.2 fun K hKΩ hK =>
    (memLpLoc_iff.1 (h.memLpLoc hA) K hKΩ hK).sqrt_half_bilinearHilbertSchmidtEnergy

private theorem energy_Ad_le (g : S.group) (A : E → E →L[ℝ] S.NormedLieAlgebra) :
    S.energy Ω (fun x => (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) μ ≤
      S.energy Ω A μ := by
  refine le_iInf₂ fun F hF => (hF.Ad g).energy_le.trans_eq ?_
  refine lintegral_congr fun x => ?_
  congr 2
  exact ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_of_norm_eq _ _ fun v w => by simp

/-- **The energy is invariant under constant gauge transformations.** -/
theorem energy_Ad (g : S.group) :
    S.energy Ω (fun x => (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) μ =
      S.energy Ω A μ := by
  refine le_antisymm (energy_Ad_le g A) ?_
  have hA : A = fun x => (S.Ad g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      ((S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) := by
    have hg (y : S.NormedLieAlgebra) : S.Ad g⁻¹ (S.Ad g y) = y := by simp [map_inv]
    ext1 x; ext1 v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, hg]
  conv_lhs => rw [hA]
  exact energy_Ad_le g⁻¹ _

section HaarMeasure

variable [μ.IsAddHaarMeasure]

private theorem energy_comp_add_right_le {b : E} (hΩ : (Ω' : Set E) = (· + b) ⁻¹' Ω)
    (A : E → E →L[ℝ] S.NormedLieAlgebra) :
    S.energy Ω' (fun x => A (x + b)) μ ≤ S.energy Ω A μ := by
  refine le_iInf₂ fun F hF => (hF.comp_add_right hΩ.subset).energy_le.trans_eq ?_
  rw [hΩ]
  exact (measurePreserving_add_right μ b).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight b)
    (fun x => ENNReal.ofReal (2⁻¹ * (F x).bilinearHilbertSchmidtEnergy)) Ω

/-- **The energy is invariant under translations**: the energy of `x ↦ A (x + b)` on `Ω - b` is the
energy of `A` on `Ω`. -/
theorem energy_comp_add_right {b : E} (hΩ : (Ω' : Set E) = (· + b) ⁻¹' Ω) :
    S.energy Ω' (fun x => A (x + b)) μ = S.energy Ω A μ := by
  refine le_antisymm (energy_comp_add_right_le hΩ A) ?_
  have h := energy_comp_add_right_le (S := S) (μ := μ) (Ω := Ω') (Ω' := Ω) (b := -b)
    (by ext x; simp [hΩ]) fun x => A (x + b)
  simpa only [neg_add_cancel_right] using h

/-- The change of variables `x ↦ c x` in a weighted lower integral over `Ω' = c⁻¹ Ω`. -/
private theorem setLIntegral_ofReal_mul_comp_smul {c : ℝ} (hc : c ≠ 0)
    (hΩ : (Ω' : Set E) = (c • ·) ⁻¹' Ω) (t : ℝ) (f : E → ℝ≥0∞) :
    ∫⁻ x in Ω', ENNReal.ofReal t * f (c • x) ∂μ =
      ENNReal.ofReal (|(c ^ finrank ℝ E)⁻¹| * t) * ∫⁻ x in Ω, f x ∂μ := by
  have h := Measure.setLIntegral_comp_add_smul μ f 0 hc Ω
  simp only [zero_add] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hΩ, h, ENNReal.ofReal_mul (abs_nonneg _)]
  ring

/-- **Scaling of the energy.** In dimension `d` the dilation `A ↦ c A(c ·)` multiplies the energy by
`c⁴ / |c|^d = |c|^{4-d}`. -/
theorem energy_dilate {c : ℝ} (hc : c ≠ 0)
    (hΩ : (Ω' : Set E) = (c • ·) ⁻¹' Ω) :
    S.energy Ω' (fun x => c • A (c • x)) μ =
      ENNReal.ofReal (|c| ^ (4 - finrank ℝ E : ℤ)) * S.energy Ω A μ := by
  by_cases hF : ∃ F, S.HasCurvatureOn Ω A F μ
  swap
  · rw [energy_eq_top hF, ENNReal.mul_top (by simpa using zpow_pos (abs_pos.2 hc) _)]
    exact energy_eq_top (mt (exists_hasCurvatureOn_dilate_iff hc hΩ).1 hF)
  obtain ⟨F, h⟩ := hF
  rw [h.energy_eq, (h.dilate fun x hx => by rwa [hΩ] at hx).energy_eq]
  have h1 (x : E) : ENNReal.ofReal (2⁻¹ * (c ^ 2 • F (c • x)).bilinearHilbertSchmidtEnergy) =
      ENNReal.ofReal (c ^ 4) * ENNReal.ofReal (2⁻¹ * (F (c • x)).bilinearHilbertSchmidtEnergy) := by
    rw [← ENNReal.ofReal_mul (by positivity),
      ContinuousLinearMap.bilinearHilbertSchmidtEnergy_smul]
    congr 1
    simp only [norm_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp only [h1]
  rw [setLIntegral_ofReal_mul_comp_smul hc hΩ _
    fun x => ENNReal.ofReal (2⁻¹ * (F x).bilinearHilbertSchmidtEnergy)]
  congr 2
  simp [zpow_sub₀ (abs_ne_zero.2 hc), Even.pow_abs (show Even 4 by decide), div_eq_inv_mul]

/-- **In dimension four the energy is invariant under dilations.** -/
theorem energy_dilate_of_finrank_eq_four (hE : finrank ℝ E = 4) {c : ℝ}
    (hc : c ≠ 0) (hΩ : (Ω' : Set E) = (c • ·) ⁻¹' Ω) :
    S.energy Ω' (fun x => c • A (c • x)) μ = S.energy Ω A μ := by
  simp [energy_dilate hc hΩ, hE]

/-- **The critical norm of the curvature is invariant under dilations**: in every dimension `d`,
`∫ |c² F(c x)|^{d/2} dx = ∫ |F|^{d/2} dx`. -/
theorem setLIntegral_enorm_rpow_dilate {c : ℝ} (hc : c ≠ 0)
    (F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) (hΩ : (Ω' : Set E) = (c • ·) ⁻¹' Ω) :
    ∫⁻ x in Ω', ‖c ^ 2 • F (c • x)‖ₑ ^ (finrank ℝ E / 2 : ℝ) ∂μ =
      ∫⁻ x in Ω, ‖F x‖ₑ ^ (finrank ℝ E / 2 : ℝ) ∂μ := by
  have hc2 : ‖c ^ 2‖ₑ ^ (finrank ℝ E / 2 : ℝ) = ENNReal.ofReal (|c| ^ finrank ℝ E) := by
    rw [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_pow (abs_nonneg c), ← ENNReal.rpow_natCast]
    congr 1
    push_cast
    ring
  -- A shortcut, not found by instance search through the nested spaces of linear maps.
  have : NormSMulClass ℝ (E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) :=
    NormedSpace.toNormSMulClass (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra)
  have h1 (x : E) : ‖c ^ 2 • F (c • x)‖ₑ ^ (finrank ℝ E / 2 : ℝ) =
      ENNReal.ofReal (|c| ^ finrank ℝ E) * ‖F (c • x)‖ₑ ^ (finrank ℝ E / 2 : ℝ) := by
    rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hc2]
  simp only [h1]
  rw [setLIntegral_ofReal_mul_comp_smul hc hΩ _ fun x => ‖F x‖ₑ ^ (finrank ℝ E / 2 : ℝ)]
  simp [abs_pow, hc]

end HaarMeasure

omit [BorelSpace E] in
/-- The zero potential has finite energy. -/
@[simp]
theorem isFiniteEnergyPotential_zero : S.IsFiniteEnergyPotential Ω 0 μ :=
  ⟨isRoughPotential_zero, by simp⟩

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
theorem Ad (hA : S.IsFiniteEnergyPotential Ω A μ) (g : S.group) :
    S.IsFiniteEnergyPotential Ω
      (fun x => (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) μ :=
  ⟨hA.isRoughPotential.Ad g, (energy_Ad g).trans_lt hA.energy_lt_top⟩

/-- Translations preserve finite-energy potentials. -/
theorem comp_add_right [μ.IsAddHaarMeasure] {b : E} (hA : S.IsFiniteEnergyPotential Ω A μ)
    (hΩ : MapsTo (· + b) (Ω' : Set E) Ω) :
    S.IsFiniteEnergyPotential Ω' (fun x => A (x + b)) μ := by
  let V : Opens E := Ω.comap ⟨(· + b), continuous_add_const b⟩
  have hV : S.IsFiniteEnergyPotential V (fun x => A (x + b)) μ :=
    ⟨hA.isRoughPotential.comp_add_right (mapsTo_preimage _ _),
      (energy_comp_add_right (Opens.coe_comap _ _)).trans_lt hA.energy_lt_top⟩
  exact hV.mono hΩ

/-- Dilations preserve finite-energy potentials. -/
theorem dilate [μ.IsAddHaarMeasure] {c : ℝ} (hA : S.IsFiniteEnergyPotential Ω A μ)
    (hΩ : MapsTo (c • ·) (Ω' : Set E) Ω) :
    S.IsFiniteEnergyPotential Ω' (fun x => c • A (c • x)) μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul]
    exact isFiniteEnergyPotential_zero
  let V : Opens E := Ω.comap ⟨(c • ·), continuous_const_smul c⟩
  have hV : S.IsFiniteEnergyPotential V (fun x => c • A (c • x)) μ := by
    refine ⟨hA.isRoughPotential.dilate (mapsTo_preimage _ _), ?_⟩
    rw [energy_dilate hc (Opens.coe_comap _ _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA.energy_lt_top
  exact hV.mono hΩ

end IsFiniteEnergyPotential

/-- **Finite-energy potentials** are the rough potentials with square integrable curvature. -/
theorem isFiniteEnergyPotential_iff : S.IsFiniteEnergyPotential Ω A μ ↔
    S.IsRoughPotential Ω A μ ∧ ∃ F, S.HasCurvatureOn Ω A F μ ∧ MemLp F 2 (μ.restrict Ω) := by
  constructor
  · intro h
    obtain ⟨F, hF⟩ := h.isRoughPotential.exists_hasCurvatureOn
    exact ⟨h.isRoughPotential, F, hF, hF.energy_lt_top_iff.1 h.energy_lt_top⟩
  · rintro ⟨hA, F, hF, hF2⟩
    exact ⟨hA, hF.energy_lt_top_iff.2 hF2⟩

/-- In dimension `d ≥ 4`, a rough potential has finite energy on relatively compact open subsets. -/
theorem IsRoughPotential.isFiniteEnergyPotential [μ.IsAddHaarMeasure] {V : Opens E}
    (hA : S.IsRoughPotential Ω A μ) (hd : 4 ≤ finrank ℝ E)
    (hV : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ Ω) :
    S.IsFiniteEnergyPotential V A μ := by
  obtain ⟨F, hF⟩ := hA.exists_hasCurvatureOn
  have hle : V ≤ Ω := subset_closure.trans hVΩ
  exact isFiniteEnergyPotential_iff.2 ⟨hA.mono hle, F, hF.mono hle,
    (memLpLoc_iff.1 (hF.memLpLoc_two hA hd) _ hVΩ hV).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)⟩

/-- **Finite-energy potentials in dimension four** are the potentials of class `W^{1,2}_loc` with
square integrable curvature. -/
theorem isFiniteEnergyPotential_iff_of_finrank_eq_four
    (hE : finrank ℝ E = 4) : S.IsFiniteEnergyPotential Ω A μ ↔
      MemW1pLoc 2 Ω A μ ∧ ∃ F, S.HasCurvatureOn Ω A F μ ∧ MemLp F 2 (μ.restrict Ω) := by
  rw [isFiniteEnergyPotential_iff, isRoughPotential_iff, ENNReal.natCast_div_two_eq_two_iff.2 hE]

/-- **Potentials in `\dot H¹` have finite energy in dimension four**: if `A ∈ L⁴(Ω)` has a weak
derivative in `L²(Ω)`, then `A` is a rough potential with square integrable curvature. -/
theorem isFiniteEnergyPotential_of_memD1p [IsFiniteMeasureOnCompacts μ] (hE : finrank ℝ E = 4)
    (hA : MemD1p 4 2 Ω A μ) : S.IsFiniteEnergyPotential Ω A μ := by
  obtain ⟨D, hD, hD2⟩ := hA.exists_hasWeakFDerivOn
  exact (isFiniteEnergyPotential_iff_of_finrank_eq_four hE).2
    ⟨hA.memW1pLoc (by norm_num), _, hD.hasCurvatureOn, memLp_curvatureOfFDeriv hA.memLp hD2⟩

end CompactMatrixStructureGroup

end TauCeti
