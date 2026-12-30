/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.GaugeAction
public import TauCeti.MeasureTheory.Function.LpSeminorm.ConcentrationRadius
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt

/-!
# Concentration radii of rough connection potentials

Let `S` be a compact matrix structure group with Lie algebra `𝔤`, let `E` be a real inner product
space of finite dimension `d`, and let `A` be a `𝔤`-valued potential on an open set `Ω ⊆ E` with
weak curvature `F`, whose pointwise size is

`|F| = (½ ∑_{j,k} |F_{jk}|²)^{1/2} = (∑_{j<k} |F_{jk}|²)^{1/2}`,

as in `TauCeti.CompactMatrixStructureGroup.energy`. The critical norm `‖F‖_{L^{d/2}}` is invariant
under the dilations `A ↦ c A(c ·)`, and its concentration in space is measured by two radii.

* The **inner concentration radius** `r_c^η[A]`
  (`TauCeti.CompactMatrixStructureGroup.innerConcentrationRadius`) is the supremum of the `r > 0`
  with `‖F‖_{L^{d/2}(B(x, r) ∩ Ω)} ≤ η` for all `x ∈ Ω`. A real radius is at most `r_c^η[A]`
  exactly when it satisfies this bound, so the supremum is attained when it is positive and finite
  (`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.ofReal_le_innerConcentrationRadius_iff`).
* The **outer concentration radius** `R_c^η[A]`
  (`TauCeti.CompactMatrixStructureGroup.outerConcentrationRadius`) of a potential on the whole
  space is the infimum of the `r > 0` with `‖F‖_{L^{d/2}(E ∖ B(x, r))} ≤ η` for some `x`. Every
  such radius bounds it, and above it such a centre exists
  (`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.outerConcentrationRadius_le_ofReal`).

Both are computed from any version of the curvature. If `F ∈ L^{d/2}`, then for every `η > 0` the
inner radius is positive, for an additive Haar measure, and the outer radius is finite. Both radii
only depend on `|F|`, so they are invariant under every transformation `F ↦ Ad(O) F` of the
curvature by a pointwise gauge transformation `O`, in particular under constant gauge
transformations. In dimension `d ≥ 3` they are invariant under the gauge transformations of class
`W^{2,d/2}_loc` of rough potentials
(`TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.innerConcentrationRadius_eq`,
`TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.outerConcentrationRadius_eq`).
Translations `A ↦ A(· + b)` preserve both radii, and for `c ≠ 0` the dilation `A ↦ c A(c ·)` divides
both by `|c|`. The inner radius increases and the outer radius decreases
with the threshold `η`. For the zero potential the inner radius is `∞` and the outer radius is
`0`.

For a rough potential, Uhlenbeck's lemma gives a good gauge on a ball on which the curvature is
sufficiently small in `L^{d/2}`. When the threshold `η` is below the constant of that lemma, this
applies to every ball contained in `Ω` whose radius is at most the inner radius. This is how the
radii set the scale of the good gauges on balls and, with the outer radius, of the good global
gauge.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal

namespace TauCeti.CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- The **inner concentration radius** `r_c^η[A]` on `Ω` of a potential `A` with weak curvature `F`:
the supremum of the radii `r > 0` such that `‖F‖_{L^{d/2}(B(x, r) ∩ Ω)} ≤ η` for every `x ∈ Ω`,
where `d` is the dimension of `E` and `|F|² = ½ ∑_{j,k} |F_{jk}|²`. It does not depend on the
version of `F` (`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.innerConcentrationRadius_eq`),
and it is `0` if `A` has no weak curvature on `Ω`. -/
def innerConcentrationRadius (Ω : Opens E) (A : E → E →L[ℝ] S.NormedLieAlgebra) (η : ℝ≥0∞)
    (μ : Measure E := by volume_tac) : ℝ≥0∞ :=
  ⨆ (F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) (_ : S.HasCurvatureOn Ω A F μ),
    MeasureTheory.innerConcentrationRadius
      (fun x ↦ √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy)) (finrank ℝ E / 2) η Ω μ

/-- The **outer concentration radius** `R_c^η[A]` of a potential `A` on the whole space with weak
curvature `F`: the infimum of the radii `r > 0` such that `‖F‖_{L^{d/2}(E ∖ B(x, r))} ≤ η` for some
centre `x`, where `d` is the dimension of `E` and `|F|² = ½ ∑_{j,k} |F_{jk}|²`. It does not depend
on the version of `F`
(`TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.outerConcentrationRadius_eq`), and it is `∞`
if `A` has no weak curvature. -/
def outerConcentrationRadius (A : E → E →L[ℝ] S.NormedLieAlgebra) (η : ℝ≥0∞)
    (μ : Measure E := by volume_tac) : ℝ≥0∞ :=
  ⨅ (F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) (_ : S.HasCurvatureOn ⊤ A F μ),
    MeasureTheory.outerConcentrationRadius
      (fun x ↦ √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy)) (finrank ℝ E / 2) η μ

variable {S} {μ : Measure E} {Ω : Opens E} {A A' : E → E →L[ℝ] S.NormedLieAlgebra}
  {F F' : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} {η : ℝ≥0∞}

/-- The inner concentration radius as a supremum over the versions of the curvature. For a given
version see `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.innerConcentrationRadius_eq`. -/
theorem innerConcentrationRadius_def : S.innerConcentrationRadius Ω A η μ =
    ⨆ (F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) (_ : S.HasCurvatureOn Ω A F μ),
      MeasureTheory.innerConcentrationRadius
        (fun x ↦ √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy)) (finrank ℝ E / 2) η Ω μ := by
  rfl

/-- The outer concentration radius as an infimum over the versions of the curvature. For a given
version see `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.outerConcentrationRadius_eq`. -/
theorem outerConcentrationRadius_def : S.outerConcentrationRadius A η μ =
    ⨅ (F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) (_ : S.HasCurvatureOn ⊤ A F μ),
      MeasureTheory.outerConcentrationRadius
        (fun x ↦ √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy)) (finrank ℝ E / 2) η μ := by
  rfl

/-- The inner concentration radius only depends on the potential almost everywhere on `Ω`. -/
theorem innerConcentrationRadius_congr_ae (h : A =ᵐ[μ.restrict Ω] A') :
    S.innerConcentrationRadius Ω A η μ = S.innerConcentrationRadius Ω A' η μ :=
  iSup_congr fun _ ↦ iSup_congr_Prop ⟨(·.congr_ae h), (·.congr_ae h.symm)⟩ fun _ ↦ rfl

/-- The outer concentration radius only depends on the potential almost everywhere. -/
theorem outerConcentrationRadius_congr_ae (h : A =ᵐ[μ] A') :
    S.outerConcentrationRadius A η μ = S.outerConcentrationRadius A' η μ :=
  iInf_congr fun _ ↦ iInf_congr_Prop ⟨(·.congr_ae (ae_restrict_of_ae h)),
    (·.congr_ae (ae_restrict_of_ae h.symm))⟩ fun _ ↦ rfl

/-- A potential without a weak curvature has inner concentration radius `0`. -/
theorem innerConcentrationRadius_eq_zero (h : ¬∃ F, S.HasCurvatureOn Ω A F μ) :
    S.innerConcentrationRadius Ω A η μ = 0 :=
  iSup₂_eq_bot.2 fun F hF ↦ (h ⟨F, hF⟩).elim

/-- A potential without a weak curvature has outer concentration radius `∞`. -/
theorem outerConcentrationRadius_eq_top (h : ¬∃ F, S.HasCurvatureOn ⊤ A F μ) :
    S.outerConcentrationRadius A η μ = ⊤ :=
  iInf₂_eq_top.2 fun F hF ↦ (h ⟨F, hF⟩).elim

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
/-- The critical exponent `d / 2` is finite. -/
private theorem finrank_div_two_ne_top : (finrank ℝ E / 2 : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.natCast_ne_top _) two_ne_zero

omit [MeasurableSpace E] in
/-- In dimension zero every curvature value vanishes. -/
private theorem eq_zero_of_finrank_eq_zero (hd : finrank ℝ E = 0)
    (Φ : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) : Φ = 0 := by
  have : Subsingleton E := finrank_zero_iff.1 hd
  ext v w
  simp [Subsingleton.elim v 0]

/-- In dimension zero every curvature has inner concentration radius `∞`. -/
private theorem innerConcentrationRadius_eq_top_of_finrank_eq_zero (hd : finrank ℝ E = 0)
    {G : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} {s : Set E} :
    MeasureTheory.innerConcentrationRadius (fun x ↦ √(2⁻¹ * (G x).bilinearHilbertSchmidtEnergy))
      (finrank ℝ E / 2) η s μ = ⊤ :=
  MeasureTheory.innerConcentrationRadius_eq_top (by simp [eq_zero_of_finrank_eq_zero hd])

/-- In dimension zero every curvature has outer concentration radius `0`. -/
private theorem outerConcentrationRadius_eq_zero_of_finrank_eq_zero (hd : finrank ℝ E = 0)
    {G : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} :
    MeasureTheory.outerConcentrationRadius (fun x ↦ √(2⁻¹ * (G x).bilinearHilbertSchmidtEnergy))
      (finrank ℝ E / 2) η μ = 0 :=
  MeasureTheory.outerConcentrationRadius_eq_zero (by simp [eq_zero_of_finrank_eq_zero hd])

namespace HasCurvatureOn

/-- If the whole critical norm `‖F‖_{L^{d/2}(Ω)}` is at most `η`, the inner concentration radius is
`∞`. -/
theorem innerConcentrationRadius_eq_top (h : S.HasCurvatureOn Ω A F μ)
    (hF : eLpNorm (fun x ↦ √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy)) (finrank ℝ E / 2)
      (μ.restrict Ω) ≤ η) :
    S.innerConcentrationRadius Ω A η μ = ⊤ :=
  top_le_iff.1 (le_iSup₂_of_le F h (MeasureTheory.innerConcentrationRadius_eq_top hF).ge)

/-- If the whole critical norm `‖F‖_{L^{d/2}}` is at most `η`, the outer concentration radius is
`0`. -/
theorem outerConcentrationRadius_eq_zero (h : S.HasCurvatureOn ⊤ A F μ)
    (hF : eLpNorm (fun x ↦ √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy)) (finrank ℝ E / 2) μ ≤ η) :
    S.outerConcentrationRadius A η μ = 0 :=
  nonpos_iff_eq_zero.1 (iInf₂_le_of_le F h (MeasureTheory.outerConcentrationRadius_eq_zero hF).le)

/-- A radius `r` such that `‖F‖_{L^{d/2}(E ∖ B(x, r))} ≤ η` for some centre `x` bounds the outer
concentration radius. -/
theorem outerConcentrationRadius_le_ofReal (h : S.HasCurvatureOn ⊤ A F μ) {r : ℝ} (x : E)
    (hx : eLpNorm (fun y ↦ √(2⁻¹ * (F y).bilinearHilbertSchmidtEnergy)) (finrank ℝ E / 2)
      (μ.restrict (ball x r)ᶜ) ≤ η) :
    S.outerConcentrationRadius A η μ ≤ ENNReal.ofReal r :=
  iInf₂_le_of_le F h (MeasureTheory.outerConcentrationRadius_le_ofReal x hx)

/-- **Finiteness of the outer concentration radius.** If the curvature lies in `L^{d/2}`, the
outer concentration radius is finite at every threshold `η > 0`. -/
theorem outerConcentrationRadius_lt_top [OpensMeasurableSpace E] (h : S.HasCurvatureOn ⊤ A F μ)
    (hF : MemLp F (finrank ℝ E / 2) μ) (hη : 0 < η) : S.outerConcentrationRadius A η μ < ⊤ :=
  (iInf₂_le_of_le F h le_rfl).trans_lt (MeasureTheory.outerConcentrationRadius_lt_top
    finrank_div_two_ne_top hF.sqrt_half_bilinearHilbertSchmidtEnergy hη)

variable [BorelSpace E]

/-- **The inner concentration radius is computed from any version of the curvature.** -/
theorem innerConcentrationRadius_eq (h : S.HasCurvatureOn Ω A F μ) :
    S.innerConcentrationRadius Ω A η μ = MeasureTheory.innerConcentrationRadius
      (fun x ↦ √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy)) (finrank ℝ E / 2) η Ω μ := by
  refine le_antisymm (iSup₂_le fun F' h' ↦ (MeasureTheory.innerConcentrationRadius_congr_ae ?_).le)
    (le_iSup₂_of_le F h le_rfl)
  filter_upwards [h'.ae_eq h] with x hx
  rw [hx]

/-- **The outer concentration radius is computed from any version of the curvature.** -/
theorem outerConcentrationRadius_eq (h : S.HasCurvatureOn ⊤ A F μ) :
    S.outerConcentrationRadius A η μ = MeasureTheory.outerConcentrationRadius
      (fun x ↦ √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy)) (finrank ℝ E / 2) η μ := by
  refine le_antisymm (iInf₂_le_of_le F h le_rfl)
    (le_iInf₂ fun F' h' ↦ (MeasureTheory.outerConcentrationRadius_congr_ae ?_).le)
  have hae := h'.ae_eq h
  rw [Opens.coe_top, Measure.restrict_univ] at hae
  filter_upwards [hae] with x hx
  rw [hx]

/-- A real radius `r` is at most the inner concentration radius exactly when
`‖F‖_{L^{d/2}(B(x, r) ∩ Ω)} ≤ η` for every `x ∈ Ω`. In particular the supremum defining the inner
concentration radius is attained when it is positive and finite. -/
theorem ofReal_le_innerConcentrationRadius_iff (h : S.HasCurvatureOn Ω A F μ) {r : ℝ} :
    ENNReal.ofReal r ≤ S.innerConcentrationRadius Ω A η μ ↔
      ∀ x ∈ Ω, eLpNorm (fun y ↦ √(2⁻¹ * (F y).bilinearHilbertSchmidtEnergy)) (finrank ℝ E / 2)
        (μ.restrict (ball x r ∩ Ω)) ≤ η := by
  rw [h.innerConcentrationRadius_eq, MeasureTheory.ofReal_le_innerConcentrationRadius_iff]
  simp only [SetLike.mem_coe]

/-- Above the outer concentration radius there is a centre `x` with
`‖F‖_{L^{d/2}(E ∖ B(x, r))} ≤ η`. -/
theorem exists_eLpNorm_restrict_compl_ball_le_of_outerConcentrationRadius_lt
    (h : S.HasCurvatureOn ⊤ A F μ) {r : ℝ}
    (hr : S.outerConcentrationRadius A η μ < ENNReal.ofReal r) :
    ∃ x, eLpNorm (fun y ↦ √(2⁻¹ * (F y).bilinearHilbertSchmidtEnergy)) (finrank ℝ E / 2)
      (μ.restrict (ball x r)ᶜ) ≤ η := by
  rw [h.outerConcentrationRadius_eq] at hr
  exact MeasureTheory.exists_eLpNorm_restrict_compl_ball_le_of_outerConcentrationRadius_lt hr

/-- **Positivity of the inner concentration radius.** If the curvature lies in `L^{d/2}(Ω)`, the
inner concentration radius is positive at every threshold `η > 0`. -/
theorem innerConcentrationRadius_pos [μ.IsAddHaarMeasure] (h : S.HasCurvatureOn Ω A F μ)
    (hF : MemLp F (finrank ℝ E / 2) (μ.restrict Ω)) (hη : 0 < η) :
    0 < S.innerConcentrationRadius Ω A η μ := by
  rw [h.innerConcentrationRadius_eq]
  rcases (finrank ℝ E).eq_zero_or_pos with hd | hd
  · rw [innerConcentrationRadius_eq_top_of_finrank_eq_zero hd]
    exact ENNReal.zero_lt_top
  have : Nontrivial E := finrank_pos_iff.1 hd
  exact MeasureTheory.innerConcentrationRadius_pos finrank_div_two_ne_top
    hF.sqrt_half_bilinearHilbertSchmidtEnergy hη

/-- **The inner concentration radius only depends on `|F|`.** Two potentials whose curvatures
have the same Hilbert–Schmidt energy, and hence the same size `|F|`, almost everywhere on `Ω`
have the same inner concentration radius. -/
theorem innerConcentrationRadius_eq_of_ae_bilinearHilbertSchmidtEnergy_eq
    (h : S.HasCurvatureOn Ω A F μ)
    (h' : S.HasCurvatureOn Ω A' F' μ)
    (hFF' : ∀ᵐ x ∂μ.restrict Ω,
      (F' x).bilinearHilbertSchmidtEnergy = (F x).bilinearHilbertSchmidtEnergy) :
    S.innerConcentrationRadius Ω A' η μ = S.innerConcentrationRadius Ω A η μ := by
  rw [h.innerConcentrationRadius_eq, h'.innerConcentrationRadius_eq]
  exact MeasureTheory.innerConcentrationRadius_congr_ae (hFF'.mono fun x hx ↦ by simp only [hx])

/-- **The outer concentration radius only depends on `|F|`.** Two potentials whose curvatures
have the same Hilbert–Schmidt energy, and hence the same size `|F|`, almost everywhere have the
same outer concentration radius. -/
theorem outerConcentrationRadius_eq_of_ae_bilinearHilbertSchmidtEnergy_eq
    (h : S.HasCurvatureOn ⊤ A F μ)
    (h' : S.HasCurvatureOn ⊤ A' F' μ)
    (hFF' : ∀ᵐ x ∂μ,
      (F' x).bilinearHilbertSchmidtEnergy = (F x).bilinearHilbertSchmidtEnergy) :
    S.outerConcentrationRadius A' η μ = S.outerConcentrationRadius A η μ := by
  rw [h.outerConcentrationRadius_eq, h'.outerConcentrationRadius_eq]
  exact MeasureTheory.outerConcentrationRadius_congr_ae (hFF'.mono fun x hx ↦ by simp only [hx])

/-- **Gauge invariance of the inner concentration radius.** If the curvature of `A'` is
`F' = Ad(O) F` almost everywhere on `Ω`, for a curvature `F` of `A` and a map `O : E → G`, then
`A` and `A'` have the same inner concentration radius. -/
theorem innerConcentrationRadius_eq_of_ae_eq_Ad (h : S.HasCurvatureOn Ω A F μ)
    (h' : S.HasCurvatureOn Ω A' F' μ) (O : E → S.group)
    (hO : ∀ᵐ x ∂μ.restrict Ω, F' x = (ContinuousLinearMap.compL ℝ E _ _
      (S.Ad (O x)).toContinuousLinearEquiv.toContinuousLinearMap) ∘L F x) :
    S.innerConcentrationRadius Ω A' η μ = S.innerConcentrationRadius Ω A η μ :=
  h.innerConcentrationRadius_eq_of_ae_bilinearHilbertSchmidtEnergy_eq h' (hO.mono fun x hx ↦
    ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_of_norm_eq _ _ fun v w ↦ by simp [hx])

/-- **Gauge invariance of the outer concentration radius.** If the curvature of `A'` is
`F' = Ad(O) F` almost everywhere, for a curvature `F` of `A` and a map `O : E → G`, then `A` and
`A'` have the same outer concentration radius. -/
theorem outerConcentrationRadius_eq_of_ae_eq_Ad (h : S.HasCurvatureOn ⊤ A F μ)
    (h' : S.HasCurvatureOn ⊤ A' F' μ) (O : E → S.group)
    (hO : ∀ᵐ x ∂μ, F' x = (ContinuousLinearMap.compL ℝ E _ _
      (S.Ad (O x)).toContinuousLinearEquiv.toContinuousLinearMap) ∘L F x) :
    S.outerConcentrationRadius A' η μ = S.outerConcentrationRadius A η μ :=
  h.outerConcentrationRadius_eq_of_ae_bilinearHilbertSchmidtEnergy_eq h' (hO.mono fun x hx ↦
    ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_of_norm_eq _ _ fun v w ↦ by simp [hx])

end HasCurvatureOn

/-- The inner concentration radius increases with the threshold. -/
theorem monotone_innerConcentrationRadius :
    Monotone fun η ↦ S.innerConcentrationRadius Ω A η μ :=
  fun _ _ hη ↦ iSup₂_mono fun _ _ ↦ MeasureTheory.monotone_innerConcentrationRadius hη

/-- The outer concentration radius decreases as the threshold increases. -/
theorem antitone_outerConcentrationRadius :
    Antitone fun η ↦ S.outerConcentrationRadius A η μ :=
  fun _ _ hη ↦ iInf₂_mono fun _ _ ↦ MeasureTheory.antitone_outerConcentrationRadius hη

/-- The zero potential has inner concentration radius `∞`. -/
@[simp]
theorem innerConcentrationRadius_zero : S.innerConcentrationRadius Ω 0 η μ = ⊤ :=
  hasCurvatureOn_zero.innerConcentrationRadius_eq_top (by simp)

/-- The zero potential has outer concentration radius `0`. -/
@[simp]
theorem outerConcentrationRadius_zero : S.outerConcentrationRadius 0 η μ = 0 :=
  hasCurvatureOn_zero.outerConcentrationRadius_eq_zero (by simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
/-- In dimension `d ≥ 1`, the factor `c²` of the dilated curvature is `|c| ^ (d / (d / 2))`. -/
private theorem abs_sq_eq_rpow_finrank_div (hd : 0 < finrank ℝ E) (c : ℝ) :
    |c ^ 2| = |c| ^ ((finrank ℝ E : ℝ) / (finrank ℝ E / 2 : ℝ≥0∞).toReal) := by
  have hd' : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [div_div_cancel₀ hd']

variable [BorelSpace E]

/-- **Constant gauge transformations** preserve the inner concentration radius. -/
theorem innerConcentrationRadius_Ad (g : S.group) :
    S.innerConcentrationRadius Ω
        (fun x ↦ (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) η μ =
      S.innerConcentrationRadius Ω A η μ := by
  by_cases h : ∃ F, S.HasCurvatureOn Ω A F μ
  · obtain ⟨F, hF⟩ := h
    exact hF.innerConcentrationRadius_eq_of_ae_eq_Ad (hF.Ad g) (fun _ ↦ g) (.of_forall fun _ ↦ rfl)
  · rw [innerConcentrationRadius_eq_zero h,
      innerConcentrationRadius_eq_zero (mt (exists_hasCurvatureOn_Ad_iff g).1 h)]

/-- **Constant gauge transformations** preserve the outer concentration radius. -/
theorem outerConcentrationRadius_Ad (g : S.group) :
    S.outerConcentrationRadius
        (fun x ↦ (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap ∘L A x) η μ =
      S.outerConcentrationRadius A η μ := by
  by_cases h : ∃ F, S.HasCurvatureOn ⊤ A F μ
  · obtain ⟨F, hF⟩ := h
    exact hF.outerConcentrationRadius_eq_of_ae_eq_Ad (hF.Ad g) (fun _ ↦ g) (.of_forall fun _ ↦ rfl)
  · rw [outerConcentrationRadius_eq_top h,
      outerConcentrationRadius_eq_top (mt (exists_hasCurvatureOn_Ad_iff g).1 h)]

variable [μ.IsAddHaarMeasure]

/-- **Translation invariance of the inner concentration radius.** The translate `x ↦ A (x + b)` on
`Ω - b` has the inner concentration radius of `A` on `Ω`. -/
theorem innerConcentrationRadius_comp_add_right {Ω' : Opens E} {b : E}
    (hΩ : (Ω' : Set E) = (· + b) ⁻¹' Ω) :
    S.innerConcentrationRadius Ω' (fun x ↦ A (x + b)) η μ = S.innerConcentrationRadius Ω A η μ := by
  by_cases h : ∃ F, S.HasCurvatureOn Ω A F μ
  swap
  · rw [innerConcentrationRadius_eq_zero h,
      innerConcentrationRadius_eq_zero (mt (exists_hasCurvatureOn_comp_add_right_iff hΩ).1 h)]
  obtain ⟨F, hF⟩ := h
  rw [(hF.comp_add_right fun x hx ↦ by rwa [hΩ] at hx).innerConcentrationRadius_eq,
    hF.innerConcentrationRadius_eq, hΩ]
  exact MeasureTheory.innerConcentrationRadius_comp_add_right μ
    (fun y ↦ √(2⁻¹ * (F y).bilinearHilbertSchmidtEnergy)) b η Ω

/-- **Translation invariance of the outer concentration radius.** The translate `x ↦ A (x + b)` has
the outer concentration radius of `A`. -/
theorem outerConcentrationRadius_comp_add_right (b : E) :
    S.outerConcentrationRadius (fun x ↦ A (x + b)) η μ = S.outerConcentrationRadius A η μ := by
  by_cases h : ∃ F, S.HasCurvatureOn ⊤ A F μ
  swap
  · rw [outerConcentrationRadius_eq_top h, outerConcentrationRadius_eq_top
      (mt (exists_hasCurvatureOn_comp_add_right_iff (by simp)).1 h)]
  obtain ⟨F, hF⟩ := h
  rw [(hF.comp_add_right (Ω' := ⊤) (b := b) fun x _ ↦ by simp).outerConcentrationRadius_eq,
    hF.outerConcentrationRadius_eq]
  exact MeasureTheory.outerConcentrationRadius_comp_add_right μ
    (fun y ↦ √(2⁻¹ * (F y).bilinearHilbertSchmidtEnergy)) b η

/-- **Dilation of the inner concentration radius.** For `c ≠ 0` the dilate `A_c(x) = c A(c x)` on
`c⁻¹ Ω` has inner concentration radius `|c|⁻¹ r_c^η[A]`. -/
theorem innerConcentrationRadius_dilate {Ω' : Opens E} {c : ℝ} (hc : c ≠ 0)
    (hΩ : (Ω' : Set E) = (c • ·) ⁻¹' Ω) :
    S.innerConcentrationRadius Ω' (fun x ↦ c • A (c • x)) η μ =
      ENNReal.ofReal |c|⁻¹ * S.innerConcentrationRadius Ω A η μ := by
  by_cases h : ∃ F, S.HasCurvatureOn Ω A F μ
  swap
  · rw [innerConcentrationRadius_eq_zero h, innerConcentrationRadius_eq_zero
      (mt (exists_hasCurvatureOn_dilate_iff hc hΩ).1 h), mul_zero]
  obtain ⟨F, hF⟩ := h
  have hF' := hF.dilate (Ω' := Ω') fun x hx ↦ by rwa [hΩ] at hx
  rw [hF'.innerConcentrationRadius_eq, hF.innerConcentrationRadius_eq, hΩ]
  rcases (finrank ℝ E).eq_zero_or_pos with hd | hd
  · rw [innerConcentrationRadius_eq_top_of_finrank_eq_zero hd,
      innerConcentrationRadius_eq_top_of_finrank_eq_zero hd, ENNReal.mul_top (by simpa using hc)]
  · simp_rw [ContinuousLinearMap.sqrt_half_bilinearHilbertSchmidtEnergy_smul,
      Real.norm_of_nonneg (sq_nonneg c)]
    exact μ.innerConcentrationRadius_smul_comp_smul
      (fun y ↦ √(2⁻¹ * (F y).bilinearHilbertSchmidtEnergy)) hc
      (abs_sq_eq_rpow_finrank_div hd c) η Ω

/-- **Dilation of the outer concentration radius.** For `c ≠ 0` the dilate `A_c(x) = c A(c x)` has
outer concentration radius `|c|⁻¹ R_c^η[A]`. -/
theorem outerConcentrationRadius_dilate {c : ℝ} (hc : c ≠ 0) :
    S.outerConcentrationRadius (fun x ↦ c • A (c • x)) η μ =
      ENNReal.ofReal |c|⁻¹ * S.outerConcentrationRadius A η μ := by
  by_cases h : ∃ F, S.HasCurvatureOn ⊤ A F μ
  swap
  · rw [outerConcentrationRadius_eq_top h, outerConcentrationRadius_eq_top
      (mt (exists_hasCurvatureOn_dilate_iff hc (by simp)).1 h),
      ENNReal.mul_top (by simpa using hc)]
  obtain ⟨F, hF⟩ := h
  have hF' := hF.dilate (Ω' := ⊤) (c := c) fun x _ ↦ by simp
  rw [hF'.outerConcentrationRadius_eq, hF.outerConcentrationRadius_eq]
  rcases (finrank ℝ E).eq_zero_or_pos with hd | hd
  · rw [outerConcentrationRadius_eq_zero_of_finrank_eq_zero hd,
      outerConcentrationRadius_eq_zero_of_finrank_eq_zero hd, mul_zero]
  · simp_rw [ContinuousLinearMap.sqrt_half_bilinearHilbertSchmidtEnergy_smul,
      Real.norm_of_nonneg (sq_nonneg c)]
    exact μ.outerConcentrationRadius_smul_comp_smul
      (fun y ↦ √(2⁻¹ * (F y).bilinearHilbertSchmidtEnergy)) hc
      (abs_sq_eq_rpow_finrank_div hd c) η

namespace IsGaugeTransformOn

variable {O : E → Matrix n n ℂ}

/-- **Gauge invariance of the inner concentration radius of a rough potential.** In dimension
`d ≥ 3`, a gauge transformation `O` of class `W^{2,d/2}_loc` does not change the inner concentration
radius of a rough potential. -/
theorem innerConcentrationRadius_eq (h : S.IsGaugeTransformOn Ω O A A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsRoughPotential Ω A μ) :
    S.innerConcentrationRadius Ω A' η μ = S.innerConcentrationRadius Ω A η μ := by
  obtain ⟨F, hF⟩ := hA.exists_hasCurvatureOn
  obtain ⟨F', hF'⟩ := (h.isRoughPotential hO hd hA).exists_hasCurvatureOn
  exact hF.innerConcentrationRadius_eq_of_ae_bilinearHilbertSchmidtEnergy_eq hF'
    (h.ae_bilinearHilbertSchmidtEnergy_curvature_eq hO hd hA hF hF')

/-- **Gauge invariance of the outer concentration radius of a rough potential.** In dimension
`d ≥ 3`, a gauge transformation `O` of class `W^{2,d/2}_loc` on the whole space does not change the
outer concentration radius of a rough potential. -/
theorem outerConcentrationRadius_eq (h : S.IsGaugeTransformOn ⊤ O A A' μ)
    (hO : S.group.MemWkpLoc 2 (finrank ℝ E / 2) ⊤ O μ) (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsRoughPotential ⊤ A μ) :
    S.outerConcentrationRadius A' η μ = S.outerConcentrationRadius A η μ := by
  obtain ⟨F, hF⟩ := hA.exists_hasCurvatureOn
  obtain ⟨F', hF'⟩ := (h.isRoughPotential hO hd hA).exists_hasCurvatureOn
  exact hF.outerConcentrationRadius_eq_of_ae_bilinearHilbertSchmidtEnergy_eq hF'
    (by simpa using h.ae_bilinearHilbertSchmidtEnergy_curvature_eq hO hd hA hF hF')

end IsGaugeTransformOn

end TauCeti.CompactMatrixStructureGroup
