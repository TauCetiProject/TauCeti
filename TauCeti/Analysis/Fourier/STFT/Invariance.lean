/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Feichtinger
public import TauCeti.MeasureTheory.Function.Lp.Star
public import TauCeti.MeasureTheory.Group.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.LpSpace.Modulation
import TauCeti.Analysis.InnerProductSpace.L2.Star
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Time-frequency shifts, parity, conjugation and the Fourier transform on Feichtinger's algebra

Feichtinger's algebra `S₀(E)` is invariant under the basic symmetries of time-frequency analysis,
and each of them preserves its norm `‖f‖₀ = ∫ |V_γ f(z)| dz`.

* **Time-frequency shifts.** Covariance `|V_g (π(z) f)(w)| = |V_g f(w - z)|` and translation
  invariance of volume show that `π(z)` preserves integrability of coefficients and their `L¹`
  norms, so `π(z)` restricts to a linear isometry of `S₀(E)`
  (`TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.shift`). The coefficients `V_g (π(z) f)` are
  dominated by translates of the integrable function `|V_g f|` and converge pointwise as `z`
  moves, by strong continuity of the shifts on `L²`. Dominated convergence with translated bounds
  turns this into convergence in `L¹`, so the shifts act strongly continuously on `S₀(E)`.
* **Parity.** Reflection `P f(t) = f(-t)` conjugates `π(z)` into `π(-z)`, which gives
  `V_g (P f)(z) = V_(P g) f(-z)`. The Gaussian window is even, so `P` restricts to an isometric
  involution of `S₀(E)` (`TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.parity`).
* **Conjugation.** Complex conjugation carries `π(x, ω)` to `π(x, -ω)`, which gives
  `V_g (conj f)(x, ω) = conj (V_(conj g) f(x, -ω))`. The Gaussian window is real, so conjugation
  restricts to an isometric conjugate-linear involution of `S₀(E)`, recorded as a normed star group
  and star module structure.
* **The Fourier transform.** The `L²` Fourier transform carries `π(x, ω)` to `π(ω, -x)` up to a
  phase, and Plancherel gives `|V_ĝ f̂(x, ω)| = |V_g f(-ω, x)|`. The Gaussian window is its own
  Fourier transform, so the Fourier transform restricts to a linear isometric equivalence of
  `S₀(E)` (`TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.fourierTransformₗᵢ`), recorded through
  the Fourier transform notation classes.

## Main declarations

* `TauCeti.TimeFrequencyAnalysis.integrable_stft_shift_iff` and
  `TauCeti.TimeFrequencyAnalysis.integral_norm_stft_shift`: shifting the signal preserves
  integrability and the `L¹` norm of a coefficient.
* `TauCeti.TimeFrequencyAnalysis.tendsto_integral_norm_stft_shift_sub`: the coefficients of the
  shifted signals depend continuously on the shift in `L¹`.
* `TauCeti.TimeFrequencyAnalysis.stft_negLpₗᵢ`, `TauCeti.TimeFrequencyAnalysis.stft_star` and
  `TauCeti.TimeFrequencyAnalysis.stft_fourier`: the coefficients of the reflected, the conjugated
  and the Fourier transformed signal.
* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.shift`,
  `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.continuous_shift` and
  `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.shift_shift`: time-frequency shifts as
  strongly continuous isometries of `S₀(E)`, with their composition law.
* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.parity` and the `NormedStarGroup` and
  `StarModule` instances on `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra`: parity and
  conjugation on `S₀(E)`.
* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.fourierTransformₗᵢ` and
  `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.norm_fourier_eq`: the Fourier transform on
  `S₀(E)`.

## References

* Hans G. Feichtinger, *On a new Segal algebra*, Monatsh. Math. 92 (1981).
* Mads S. Jakobsen, *On a (no longer) new Segal algebra*, J. Fourier Anal. Appl. 24 (2018), §4.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TauCeti
open scoped InnerProductSpace ComplexConjugate FourierTransform

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "γ" => SchwartzMap.toLp (unitGaussian E) 2 (volume : Measure E)

/-! ### Time-frequency shifts of the signal -/

/-- Shifting the signal preserves integrability of its coefficient against any window. -/
@[simp]
theorem integrable_stft_shift_iff {g f : H} (z : E × E) :
    Integrable (stft g (shift z f)) ↔ Integrable (stft g f) := by
  rw [← integrable_norm_iff (continuous_stft _ _).aestronglyMeasurable,
    ← integrable_norm_iff (continuous_stft _ _).aestronglyMeasurable]
  simp only [norm_stft_shift]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_sub_right z⟩
  simpa using h.comp_sub_right (-z)

/-- Shifting the signal preserves the `L¹` norm of its coefficient against any window. -/
theorem integral_norm_stft_shift (g f : H) (z : E × E) :
    ∫ w, ‖stft g (shift z f) w‖ = ∫ w, ‖stft g f w‖ := by
  simp only [norm_stft_shift]
  exact integral_sub_right_eq_self (fun w ↦ ‖stft g f w‖) z

/-- **Strong continuity of shifts for integrable coefficients.** If `V_g f` is integrable, then
`V_g (π(z) f)` tends to `V_g (π(z₀) f)` in `L¹` as `z` tends to `z₀`. -/
theorem tendsto_integral_norm_stft_shift_sub {g f : H} (hgf : Integrable (stft g f))
    (z₀ : E × E) :
    Tendsto (fun z ↦ ∫ w, ‖stft g (shift z f) w - stft g (shift z₀ f) w‖) (𝓝 z₀) (𝓝 0) := by
  -- The coefficients are dominated by the translates `|V_g f(· - z)|`, and converge pointwise
  -- by strong continuity of the shifts on `L²`.
  have h := hgf.norm.tendsto_setIntegral_norm_sub_of_norm_le_comp_sub (s := Set.univ)
    (f := fun z w ↦ stft g (shift z f) w) (g := stft g (shift z₀ f)) tendsto_id
    (.of_forall fun _ ↦ (continuous_stft g f).norm.continuousAt)
    (.of_forall fun _ ↦ (continuous_stft _ _).aestronglyMeasurable)
    (continuous_stft _ _).aestronglyMeasurable
    (.of_forall fun z ↦ .of_forall fun w ↦ (norm_stft_shift g f z w).le)
    (.of_forall fun w ↦ (norm_stft_shift g f z₀ w).le)
    (.of_forall fun w ↦
      by simpa only [stft_apply] using
        ((continuous_const (y := shift w g)).inner (𝕜 := ℂ) (continuous_shift f)).tendsto z₀)
  simpa only [Measure.restrict_univ] using h

/-! ### Parity -/

/-- Reflection conjugates the time-frequency shift at `z` into the shift at `-z`. -/
theorem negLpₗᵢ_shift (z : E × E) (g : H) :
    negLpₗᵢ ℂ (shift z g) = shift (-z) (negLpₗᵢ ℂ g) := by
  have hneg : QuasiMeasurePreserving (Neg.neg : E → E) volume volume :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hadd : QuasiMeasurePreserving (· + z.1 : E → E) volume volume :=
    (measurePreserving_add_right volume z.1).quasiMeasurePreserving
  refine Lp.ext ?_
  filter_upwards [coeFn_negLpₗᵢ (𝕜 := ℂ) (shift z g), coeFn_shift (-z) (negLpₗᵢ ℂ g),
    hneg.ae_eq_comp (coeFn_shift z g), hadd.ae_eq_comp (coeFn_negLpₗᵢ (𝕜 := ℂ) g)]
    with t h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₃ h₄
  rw [h₁, h₂, h₃, Prod.fst_neg, Prod.snd_neg, sub_neg_eq_add, h₄, inner_neg_left, inner_neg_right,
    neg_add']

/-- **Coefficient of a reflected signal.** `V_g (P f)(z) = V_(P g) f(-z)`, where `P` is the
reflection `P f(t) = f(-t)`. -/
theorem stft_negLpₗᵢ (g f : H) (z : E × E) :
    stft g (negLpₗᵢ ℂ f) z = stft (negLpₗᵢ ℂ g) f (-z) := by
  rw [stft_apply, stft_apply, ← (negLpₗᵢ ℂ).inner_map_map, negLpₗᵢ_negLpₗᵢ, negLpₗᵢ_shift]

/-- The unit Gaussian window is even. -/
@[simp]
theorem negLpₗᵢ_toLp_unitGaussian : negLpₗᵢ ℂ γ = γ := by
  refine Lp.ext ?_
  have hneg : QuasiMeasurePreserving (Neg.neg : E → E) volume volume :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hγ := (unitGaussian E).coeFn_toLp two_ne_zero volume
  filter_upwards [coeFn_negLpₗᵢ (𝕜 := ℂ) γ, hneg.ae_eq_comp hγ, hγ] with t h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, h₃, unitGaussian_apply, unitGaussian_apply, norm_neg]

/-- Reflection of the signal reflects its Gaussian coefficient. -/
theorem stft_unitGaussian_negLpₗᵢ (f : H) (z : E × E) :
    stft γ (negLpₗᵢ ℂ f) z = stft γ f (-z) := by
  rw [stft_negLpₗᵢ, negLpₗᵢ_toLp_unitGaussian]

/-! ### Conjugation -/

/-- Complex conjugation carries the time-frequency shift at `(x, ω)` to the shift at `(x, -ω)`. -/
theorem star_shift (z : E × E) (g : H) : star (shift z g) = shift (z.1, -z.2) (star g) := by
  have hsub : QuasiMeasurePreserving (· - z.1 : E → E) volume volume :=
    (measurePreserving_sub_right volume z.1).quasiMeasurePreserving
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (shift z g), coeFn_shift z g, coeFn_shift (z.1, -z.2) (star g),
    hsub.ae_eq_comp (Lp.coeFn_star g)] with t h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₄
  rw [h₁, Pi.star_apply, h₂, h₃, h₄, Pi.star_apply, star_mul', inner_neg_right,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.star_def]

/-- **Coefficient of a conjugated signal.** `V_g (conj f)(x, ω) = conj (V_(conj g) f(x, -ω))`. -/
theorem stft_star (g f : H) (z : E × E) :
    stft g (star f) z = conj (stft (star g) f (z.1, -z.2)) := by
  rw [stft_apply, stft_apply, ← star_shift, ← inner_conj_symm, Lp.inner_star_comm]

/-- The unit Gaussian window is real. -/
@[simp]
theorem star_toLp_unitGaussian : star γ = γ :=
  Lp.star_eq_self_of_ae_eq_ofReal (u := fun t : E ↦ 2 ^ ((Module.finrank ℝ E : ℝ) / 4) *
    Real.exp (-Real.pi * ‖t‖ ^ 2))
    (((unitGaussian E).coeFn_toLp two_ne_zero volume).trans
      (.of_forall fun t ↦ unitGaussian_apply t))

/-- Conjugating the signal conjugates its Gaussian coefficient and reflects the frequency. -/
theorem stft_unitGaussian_star (f : H) (z : E × E) :
    stft γ (star f) z = conj (stft γ f (z.1, -z.2)) := by
  rw [stft_star, star_toLp_unitGaussian]

/-! ### The Fourier transform -/

/-- The `L²` Fourier transform carries the shift at `(x, ω)` to the shift at `(ω, -x)`, with the
phase `e(x·ω)`. -/
theorem fourier_shift (z : E × E) (g : H) :
    𝓕 (shift z g) = (Real.fourierChar ⟪z.1, z.2⟫_ℝ : ℂ) • shift (z.2, -z.1) (𝓕 g) := by
  -- Modulation by `ω` becomes translation by `ω`, and translation by `x` becomes modulation
  -- by `-x`.
  have hmod : 𝓕 (shift z g) =
      (volume : Measure E).translateLp 2 (-z.2) (𝓕 ((volume : Measure E).translateLp 2 (-z.1) g)) :=
    Lp.fourier_eq_translateLp_of_ae_eq_fourierChar_smul (by
      filter_upwards [coeFn_shift z g, Measure.coeFn_translateLp (mu := volume) (-z.1) g]
        with t h₁ h₂
      rw [h₁, h₂, Function.comp_apply, smul_eq_mul, real_inner_comm, sub_eq_add_neg])
  have hadd : QuasiMeasurePreserving (· + -z.2 : E → E) volume volume :=
    (measurePreserving_add_right volume (-z.2)).quasiMeasurePreserving
  rw [hmod]
  refine Lp.ext ?_
  filter_upwards [Measure.coeFn_translateLp (mu := volume) (-z.2)
      (𝓕 ((volume : Measure E).translateLp 2 (-z.1) g)),
    hadd.ae_eq_comp (Lp.coeFn_fourier_translateLp (-z.1) g),
    Lp.coeFn_smul (Real.fourierChar ⟪z.1, z.2⟫_ℝ : ℂ) (shift (z.2, -z.1) (𝓕 g)),
    coeFn_shift (z.2, -z.1) (𝓕 g)] with t h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁, h₂, h₃, Pi.smul_apply, h₄, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, inner_neg_left, inner_sub_right,
    inner_neg_right, real_inner_comm t, neg_sub, sub_eq_add_neg]

/-- **Coefficient of Fourier transforms.** `V_ĝ f̂(x, ω) = e(-x·ω) V_g f(-ω, x)`. -/
theorem stft_fourier (g f : H) (z : E × E) :
    stft (𝓕 g) (𝓕 f) z = (Real.fourierChar (-⟪z.1, z.2⟫_ℝ) : ℂ) * stft g f (-z.2, z.1) := by
  have h : stft g f (-z.2, z.1) = (Real.fourierChar ⟪z.1, z.2⟫_ℝ : ℂ) * stft (𝓕 g) (𝓕 f) z := by
    have hs := fourier_shift (-z.2, z.1) g
    simp only [neg_neg, Prod.mk.eta] at hs
    rw [stft_apply, ← Lp.inner_fourier_eq, hs, inner_smul_left, ← stft_apply, inner_neg_left,
      real_inner_comm, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]
  rw [h, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one, Circle.coe_one, one_mul]

/-- The Fourier transform of the signal rotates its Gaussian coefficient in modulus:
`|V_γ f̂(x, ω)| = |V_γ f(-ω, x)|`. -/
theorem norm_stft_unitGaussian_fourier (f : H) (z : E × E) :
    ‖stft γ (𝓕 f) z‖ = ‖stft γ f (-z.2, z.1)‖ := by
  rw [← fourier_toLp_unitGaussian, stft_fourier, norm_mul, Circle.norm_coe, one_mul,
    fourier_toLp_unitGaussian]

/-! ### Feichtinger's algebra -/

/-- The reflection `(x, ω) ↦ (x, -ω)` of the frequency variable. -/
private def negSnd : (E × E) ≃ᵐ (E × E) := MeasurableEquiv.prodCongr (.refl E) (.neg E)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem negSnd_apply (z : E × E) : negSnd z = (z.1, -z.2) := (rfl)

private theorem measurePreserving_negSnd : MeasurePreserving (negSnd (E := E)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

/-- The quarter turn `(x, ω) ↦ (-ω, x)` of phase space. -/
private def quarterTurn : (E × E) ≃ᵐ (E × E) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.prodCongr (.neg E) (.refl E))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem quarterTurn_apply (z : E × E) : quarterTurn z = (-z.2, z.1) := (rfl)

private theorem measurePreserving_quarterTurn :
    MeasurePreserving (quarterTurn (E := E)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)).comp
    Measure.measurePreserving_swap

/-- If `|V_γ f'|` is `|V_γ f|` composed with a volume-preserving measurable equivalence of phase
space, then `V_γ f'` is integrable if and only if `V_γ f` is. -/
private theorem integrable_stft_iff_of_norm_eq {e : (E × E) ≃ᵐ (E × E)}
    (he : MeasurePreserving e volume volume) {f' f : H}
    (h : ∀ z, ‖stft γ f' z‖ = ‖stft γ f (e z)‖) :
    Integrable (stft γ f') ↔ Integrable (stft γ f) := by
  rw [← integrable_norm_iff (continuous_stft _ _).aestronglyMeasurable,
    ← integrable_norm_iff (continuous_stft _ _).aestronglyMeasurable]
  exact (integrable_congr (.of_forall h)).trans
    (he.integrable_comp_emb (g := fun z ↦ ‖stft γ f z‖) e.measurableEmbedding)

/-- If `|V_γ f'|` is `|V_γ f|` composed with a volume-preserving measurable equivalence of phase
space, then the two coefficients have the same `L¹` norm. -/
private theorem integral_norm_stft_eq_of_norm_eq {e : (E × E) ≃ᵐ (E × E)}
    (he : MeasurePreserving e volume volume) {f' f : H}
    (h : ∀ z, ‖stft γ f' z‖ = ‖stft γ f (e z)‖) :
    ∫ z, ‖stft γ f' z‖ = ∫ z, ‖stft γ f z‖ := by
  simp only [h]
  exact he.integral_comp' (fun z ↦ ‖stft γ f z‖)

/-- A time-frequency shift preserves Feichtinger's algebra. -/
theorem shift_mem_feichtingerSubmodule_iff (z : E × E) {f : H} :
    shift z f ∈ feichtingerSubmodule E ↔ f ∈ feichtingerSubmodule E := by
  simp only [mem_feichtingerSubmodule_iff, integrable_stft_shift_iff]

/-- Reflection preserves Feichtinger's algebra. -/
theorem negLpₗᵢ_mem_feichtingerSubmodule_iff {f : H} :
    negLpₗᵢ ℂ f ∈ feichtingerSubmodule E ↔ f ∈ feichtingerSubmodule E := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  simp only [mem_feichtingerSubmodule_iff, funext (stft_unitGaussian_negLpₗᵢ f)]
  exact ⟨fun h ↦ by simpa using h.comp_neg, fun h ↦ h.comp_neg⟩

/-- Complex conjugation preserves Feichtinger's algebra. -/
theorem star_mem_feichtingerSubmodule_iff {f : H} :
    star f ∈ feichtingerSubmodule E ↔ f ∈ feichtingerSubmodule E := by
  simp only [mem_feichtingerSubmodule_iff]
  exact integrable_stft_iff_of_norm_eq measurePreserving_negSnd fun z ↦ by
    rw [stft_unitGaussian_star, Complex.norm_conj, negSnd_apply]

/-- The Fourier transform preserves Feichtinger's algebra. -/
theorem fourier_mem_feichtingerSubmodule_iff {f : H} :
    𝓕 f ∈ feichtingerSubmodule E ↔ f ∈ feichtingerSubmodule E := by
  simp only [mem_feichtingerSubmodule_iff]
  exact integrable_stft_iff_of_norm_eq measurePreserving_quarterTurn fun z ↦ by
    rw [norm_stft_unitGaussian_fourier, quarterTurn_apply]

/-- The inverse Fourier transform preserves Feichtinger's algebra. -/
theorem fourierInv_mem_feichtingerSubmodule_iff {f : H} :
    𝓕⁻ f ∈ feichtingerSubmodule E ↔ f ∈ feichtingerSubmodule E := by
  rw [← fourier_mem_feichtingerSubmodule_iff, FourierTransform.fourier_fourierInv_eq]

namespace FeichtingerAlgebra

/-! #### Time-frequency shifts -/

/-- The time-frequency shift `π(z)` as a linear isometry of Feichtinger's algebra. -/
def shift (z : E × E) : FeichtingerAlgebra E →ₗᵢ[ℂ] FeichtingerAlgebra E where
  toFun f := ⟨TimeFrequencyAnalysis.shift z f.toL2,
    (shift_mem_feichtingerSubmodule_iff z).2 f.toL2_mem⟩
  map_add' f g := FeichtingerAlgebra.ext (map_add _ _ _)
  map_smul' c f := FeichtingerAlgebra.ext (map_smul _ _ _)
  norm_map' f := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_eq_integral_norm_stft,
      integral_norm_stft_shift]

/-- The shift on Feichtinger's algebra is the shift of the underlying signal. -/
@[simp]
theorem toL2_shift (z : E × E) (f : FeichtingerAlgebra E) :
    (shift z f).toL2 = TimeFrequencyAnalysis.shift z f.toL2 := (rfl)

/-- The shift at the origin is the identity. -/
@[simp]
theorem shift_zero_apply (f : FeichtingerAlgebra E) : shift (0 : E × E) f = f :=
  FeichtingerAlgebra.ext (TimeFrequencyAnalysis.shift_zero_apply f.toL2)

/-- Composition of two shifts of Feichtinger's algebra introduces the phase from commuting
translation and modulation. -/
theorem shift_shift (z w : E × E) (f : FeichtingerAlgebra E) :
    shift z (shift w f) = (Real.fourierChar (-⟪z.1, w.2⟫_ℝ) : ℂ) • shift (z + w) f :=
  FeichtingerAlgebra.ext (TimeFrequencyAnalysis.shift_shift z w f.toL2)

/-- Each shift of Feichtinger's algebra is onto. -/
theorem shift_surjective (z : E × E) :
    Function.Surjective (shift z : FeichtingerAlgebra E → _) := by
  intro f
  obtain ⟨g, hg⟩ := TimeFrequencyAnalysis.shift_surjective z f.toL2
  refine ⟨⟨g, (shift_mem_feichtingerSubmodule_iff z).1 (hg ▸ f.toL2_mem)⟩, ?_⟩
  exact FeichtingerAlgebra.ext hg

/-- **Strong continuity.** Shifting a fixed element of Feichtinger's algebra is continuous on
phase space for the norm of the algebra. -/
theorem continuous_shift (f : FeichtingerAlgebra E) : Continuous fun z ↦ shift z f := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  simpa only [norm_eq_integral_norm_stft, toL2_sub, toL2_shift, stft_apply, inner_sub_right] using
    tendsto_integral_norm_stft_shift_sub f.integrable_stft z₀

/-! #### Parity -/

/-- **Parity** `P f(t) = f(-t)` as an isometric involution of Feichtinger's algebra. -/
def parity : FeichtingerAlgebra E ≃ₗᵢ[ℂ] FeichtingerAlgebra E where
  toFun f := ⟨negLpₗᵢ ℂ f.toL2, negLpₗᵢ_mem_feichtingerSubmodule_iff.2 f.toL2_mem⟩
  invFun f := ⟨negLpₗᵢ ℂ f.toL2, negLpₗᵢ_mem_feichtingerSubmodule_iff.2 f.toL2_mem⟩
  left_inv f := FeichtingerAlgebra.ext (negLpₗᵢ_negLpₗᵢ f.toL2)
  right_inv f := FeichtingerAlgebra.ext (negLpₗᵢ_negLpₗᵢ f.toL2)
  map_add' f g := FeichtingerAlgebra.ext (map_add _ _ _)
  map_smul' c f := FeichtingerAlgebra.ext (map_smul _ _ _)
  norm_map' f := by
    have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_eq_integral_norm_stft,
      stft_unitGaussian_negLpₗᵢ]
    exact integral_neg_eq_self (fun z ↦ ‖stft γ f.toL2 z‖) volume

/-- Parity on Feichtinger's algebra is reflection of the underlying signal. -/
@[simp]
theorem toL2_parity (f : FeichtingerAlgebra E) : (parity f).toL2 = negLpₗᵢ ℂ f.toL2 := (rfl)

/-- Parity is an involution. -/
@[simp]
theorem parity_parity (f : FeichtingerAlgebra E) : parity (parity f) = f :=
  FeichtingerAlgebra.ext (negLpₗᵢ_negLpₗᵢ f.toL2)

/-- Parity is its own inverse. -/
@[simp]
theorem parity_symm : (parity (E := E)).symm = parity := (rfl)

/-- Parity conjugates the shift at `z` into the shift at `-z`. -/
theorem parity_shift (z : E × E) (f : FeichtingerAlgebra E) :
    parity (shift z f) = shift (-z) (parity f) :=
  FeichtingerAlgebra.ext (negLpₗᵢ_shift z f.toL2)

/-! #### Conjugation -/

/-- Complex conjugation of the underlying signal. -/
instance : Star (FeichtingerAlgebra E) :=
  ⟨fun f ↦ ⟨star f.toL2, star_mem_feichtingerSubmodule_iff.2 f.toL2_mem⟩⟩

/-- Conjugation on Feichtinger's algebra is conjugation of the underlying signal. -/
@[simp]
theorem toL2_star (f : FeichtingerAlgebra E) : (star f).toL2 = star f.toL2 := (rfl)

instance : InvolutiveStar (FeichtingerAlgebra E) where
  star_involutive f := FeichtingerAlgebra.ext (star_star f.toL2)

instance : StarAddMonoid (FeichtingerAlgebra E) where
  star_add f g := FeichtingerAlgebra.ext (star_add f.toL2 g.toL2)

instance : StarModule ℂ (FeichtingerAlgebra E) where
  star_smul c f := FeichtingerAlgebra.ext (star_smul c f.toL2)

/-- Complex conjugation preserves the norm of Feichtinger's algebra, so `norm_star` applies. -/
instance : NormedStarGroup (FeichtingerAlgebra E) where
  norm_star_le f := by
    rw [norm_eq_integral_norm_stft, norm_eq_integral_norm_stft, toL2_star]
    exact (integral_norm_stft_eq_of_norm_eq measurePreserving_negSnd fun z ↦ by
      rw [stft_unitGaussian_star, Complex.norm_conj, negSnd_apply]).le

/-- Conjugation carries the shift at `(x, ω)` to the shift at `(x, -ω)`. -/
theorem star_shift (z : E × E) (f : FeichtingerAlgebra E) :
    star (shift z f) = shift (z.1, -z.2) (star f) :=
  FeichtingerAlgebra.ext (TimeFrequencyAnalysis.star_shift z f.toL2)

/-! #### The Fourier transform -/

variable (E) in
/-- The Fourier transform as a linear isometric equivalence of Feichtinger's algebra. -/
def fourierTransformₗᵢ : FeichtingerAlgebra E ≃ₗᵢ[ℂ] FeichtingerAlgebra E where
  toFun f := ⟨𝓕 f.toL2, fourier_mem_feichtingerSubmodule_iff.2 f.toL2_mem⟩
  invFun f := ⟨𝓕⁻ f.toL2, fourierInv_mem_feichtingerSubmodule_iff.2 f.toL2_mem⟩
  left_inv f := FeichtingerAlgebra.ext (FourierTransform.fourierInv_fourier_eq f.toL2)
  right_inv f := FeichtingerAlgebra.ext (FourierTransform.fourier_fourierInv_eq f.toL2)
  map_add' f g := FeichtingerAlgebra.ext (FourierTransform.fourier_add f.toL2 g.toL2)
  map_smul' c f := FeichtingerAlgebra.ext (FourierTransform.fourier_smul c f.toL2)
  norm_map' f := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_eq_integral_norm_stft]
    exact integral_norm_stft_eq_of_norm_eq measurePreserving_quarterTurn fun z ↦ by
      rw [norm_stft_unitGaussian_fourier, quarterTurn_apply]

instance instFourierTransform : FourierTransform (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourier := fourierTransformₗᵢ E

instance instFourierTransformInv :
    FourierTransformInv (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourierInv := (fourierTransformₗᵢ E).symm

/-- The Fourier transform on Feichtinger's algebra is the `L²` Fourier transform. -/
@[simp]
theorem toL2_fourier (f : FeichtingerAlgebra E) : (𝓕 f).toL2 = 𝓕 f.toL2 := (rfl)

/-- The inverse Fourier transform on Feichtinger's algebra is the inverse `L²` Fourier
transform. -/
@[simp]
theorem toL2_fourierInv (f : FeichtingerAlgebra E) : (𝓕⁻ f).toL2 = 𝓕⁻ f.toL2 := (rfl)

instance instFourierAdd : FourierAdd (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourier_add := (fourierTransformₗᵢ E).map_add

instance instFourierSMul : FourierSMul ℂ (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourier_smul := (fourierTransformₗᵢ E).map_smul

instance instContinuousFourier :
    ContinuousFourier (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  continuous_fourier := (fourierTransformₗᵢ E).continuous

instance instFourierInvAdd : FourierInvAdd (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourierInv_add := (fourierTransformₗᵢ E).symm.map_add

instance instFourierInvSMul : FourierInvSMul ℂ (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourierInv_smul := (fourierTransformₗᵢ E).symm.map_smul

instance instContinuousFourierInv :
    ContinuousFourierInv (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  continuous_fourierInv := (fourierTransformₗᵢ E).symm.continuous

instance instFourierPair : FourierPair (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourierInv_fourier_eq := (fourierTransformₗᵢ E).symm_apply_apply

instance instFourierPairInv : FourierInvPair (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourier_fourierInv_eq := (fourierTransformₗᵢ E).apply_symm_apply

/-- **Fourier invariance of the norm.** The Fourier transform preserves the norm of Feichtinger's
algebra. -/
@[simp]
theorem norm_fourier_eq (f : FeichtingerAlgebra E) : ‖𝓕 f‖ = ‖f‖ :=
  (fourierTransformₗᵢ E).norm_map f

/-- The unit Gaussian is its own Fourier transform in Feichtinger's algebra. -/
@[simp]
theorem fourier_unitGaussian : 𝓕 (unitGaussian E) = unitGaussian E :=
  FeichtingerAlgebra.ext (by rw [toL2_fourier, toL2_unitGaussian, fourier_toLp_unitGaussian])

/-- The Fourier transform carries the shift at `(x, ω)` to the shift at `(ω, -x)`, with the
phase `e(x·ω)`. -/
theorem fourier_shift (z : E × E) (f : FeichtingerAlgebra E) :
    𝓕 (shift z f) = (Real.fourierChar ⟪z.1, z.2⟫_ℝ : ℂ) • shift (z.2, -z.1) (𝓕 f) :=
  FeichtingerAlgebra.ext (TimeFrequencyAnalysis.fourier_shift z f.toL2)

end FeichtingerAlgebra

end TauCeti.TimeFrequencyAnalysis
