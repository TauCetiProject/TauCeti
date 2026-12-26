/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import TauCeti.Geometry.Manifold.Current.Mass.Polar
public import TauCeti.Geometry.Manifold.Current.SmulLeft
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Function.LocallyIntegrable.WithDensity
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Borel weights and Borel restriction of a current of locally finite mass

Let `T` be a `k`-current of locally finite mass on a second countable manifold without boundary with
a continuous Riemannian metric, with mass measure `‖T‖` and polar density `τ`. A Borel function `w`
which is locally integrable for `‖T‖` defines the current `w T`, with
`(w T) s = ∫ w x τ x (s x) d‖T‖(x)` (`TauCeti.Current.withWeight`). Its mass measure is `|w| ‖T‖`.
For smooth `w` it is the product `s ↦ T (w s)` of a current and a smooth function. Every locally
bounded Borel function is locally integrable for the locally finite measure `‖T‖`
(`MeasureTheory.Measure.FiniteAtFilter.integrableAtFilter`), so locally bounded Borel weights are
allowed.

The weight `1_A` of a Borel set `A` gives the restriction `T ⌞ A`
(`TauCeti.Current.massRestrict`), with mass measure the restriction of `‖T‖` to `A`.

## Main declarations

* `TauCeti.Current.withWeight`: the current `w T`.
* `TauCeti.Current.withWeight_eq_ofMultivector`: it is the current of the measure `‖T‖` and the
  field `w τ`.
* `TauCeti.Current.massMeasure_withWeight`: its mass measure is `|w| ‖T‖`.
* `TauCeti.Current.polarDensity_withWeight_ae_eq`: its polar density is `sign w` times that of `T`.
* `TauCeti.Current.withWeight_withWeight`: iterated weights multiply.
* `TauCeti.Current.withWeight_coe_eq_smulLeftDualCLM`: agreement with smooth multiplication.
* `TauCeti.Current.withWeight_add`, `TauCeti.Current.add_withWeight`: additivity in the weight and
  in the current.
* `TauCeti.Current.massMeasure_smulLeftDualCLM`: the mass measure of a smooth multiple.
* `TauCeti.Current.massRestrict`: the restriction `T ⌞ A` to a Borel set.
* `TauCeti.Current.massMeasure_massRestrict`: its mass measure is the restriction of `‖T‖` to `A`.
* `TauCeti.Current.massRestrict_add_massRestrict_compl`: `T ⌞ A + T ⌞ Aᶜ = T`.
* `TauCeti.Current.massRestrict_massRestrict`: iterated restriction is restriction to the
  intersection.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (the currents `T ⌞ A` and `T ⌞ w` for a current
  representable by integration).
* L. Simon, *Introduction to Geometric Measure Theory*.
-/

public noncomputable section

open Bundle MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [I.Boundaryless] [T2Space M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {k : ℕ}

namespace Current

variable {T : Current I M k} {w w' : M → ℝ} {A B : Set M}

/-! ### Borel weights -/

/-- The norm of `w τ` is `|w|` almost everywhere. -/
private theorem ae_enorm_smul_polarDensity (T : Current I M k) (w : M → ℝ) :
    (fun x ↦ ‖w x • T.polarDensity x‖ₑ) =ᵐ[T.massMeasure] fun x ↦ ‖w x‖ₑ := by
  filter_upwards [T.ae_norm_polarDensity_eq_one] with x hx
  have h₁ : ‖T.polarDensity x‖ₑ = 1 := by rw [← ofReal_norm, hx, ENNReal.ofReal_one]
  rw [eNorm_smul, h₁, mul_one]

/-- The product of the polar density with a locally integrable weight is locally integrable. -/
theorem isLocallyIntegrableMultivector_smul_polarDensity
    (hw : LocallyIntegrable w T.massMeasure) :
    IsLocallyIntegrableMultivector T.massMeasure fun x ↦ w x • T.polarDensity x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  refine ⟨fun s ↦ ?_, fun {K} hK ↦ ?_⟩
  · simpa only [smul_apply, smul_eq_mul] using hw.aestronglyMeasurable.fun_mul
      (T.isLocallyIntegrableMultivector_polarDensity.aestronglyMeasurable_apply s)
  rw [lintegral_congr_ae (ae_restrict_of_ae (T.ae_enorm_smul_polarDensity w))]
  exact (hw.integrableOn_isCompact hK).2

open scoped Classical in
/-- The current **`w T`** of a current `T` of locally finite mass and a weight `w` which is locally
integrable for the mass measure of `T`: its value on a test form `s` is
`∫ w x τ x (s x) d‖T‖(x)`, where `τ` is the polar density of `T`. It has the junk value zero if `w`
is not locally integrable, and if `T` does not have locally finite mass. -/
def withWeight (T : Current I M k) (w : M → ℝ) : Current I M k :=
  if hw : LocallyIntegrable w T.massMeasure then
    ofMultivector T.massMeasure (fun x ↦ w x • T.polarDensity x)
      (isLocallyIntegrableMultivector_smul_polarDensity hw)
  else 0

/-- The current `w T` is the current of the mass measure of `T` and the field `w τ`, where `τ` is
the polar density of `T`. -/
theorem withWeight_eq_ofMultivector (hw : LocallyIntegrable w T.massMeasure) :
    T.withWeight w = ofMultivector T.massMeasure (fun x ↦ w x • T.polarDensity x)
      (isLocallyIntegrableMultivector_smul_polarDensity hw) :=
  dite_eq_left hw

/-- The current `w T` is zero by convention when `w` is not locally integrable for the mass measure
of `T`. -/
@[simp]
theorem withWeight_of_not_locallyIntegrable (hw : ¬LocallyIntegrable w T.massMeasure) :
    T.withWeight w = 0 :=
  dite_eq_right hw

/-- The current `w T` evaluates a test form by integration. -/
theorem withWeight_apply (hw : LocallyIntegrable w T.massMeasure) (s : TestForm I M k) :
    T.withWeight w s =
      ∫ x, w x * T.polarDensity x (TestForm.formEquiv s x) ∂T.massMeasure := by
  rw [withWeight_eq_ofMultivector hw, ofMultivector_apply]
  simp only [smul_apply, smul_eq_mul]

/-- The integrand of `withWeight_apply` is integrable. -/
theorem integrable_mul_polarDensity (hw : LocallyIntegrable w T.massMeasure) (s : TestForm I M k) :
    Integrable (fun x ↦ w x * T.polarDensity x (TestForm.formEquiv s x)) T.massMeasure := by
  simpa only [smul_apply, smul_eq_mul] using
    (isLocallyIntegrableMultivector_smul_polarDensity hw).integrable_apply s

/-- The current `w T` is zero by convention when `T` does not have locally finite mass. -/
@[simp]
theorem withWeight_of_not_hasLocallyFiniteMass (hT : ¬T.HasLocallyFiniteMass) (w : M → ℝ) :
    T.withWeight w = 0 := by
  have hw : LocallyIntegrable w T.massMeasure := by
    rw [massMeasure_of_not_hasLocallyFiniteMass hT]
    exact integrable_zero_measure.locallyIntegrable
  refine DFunLike.ext _ _ fun s ↦ ?_
  rw [withWeight_apply hw, massMeasure_of_not_hasLocallyFiniteMass hT, integral_zero_measure,
    zero_apply]

/-- The current `w T` has locally finite mass. -/
@[simp]
theorem hasLocallyFiniteMass_withWeight (T : Current I M k) (w : M → ℝ) :
    (T.withWeight w).HasLocallyFiniteMass := by
  by_cases hw : LocallyIntegrable w T.massMeasure
  · rw [withWeight_eq_ofMultivector hw]
    exact hasLocallyFiniteMass_ofMultivector _
  · rw [withWeight_of_not_locallyIntegrable hw]
    exact hasLocallyFiniteMass_zero

/-- **The mass measure of `w T` is `|w| ‖T‖`.** -/
@[simp]
theorem massMeasure_withWeight (hw : LocallyIntegrable w T.massMeasure) :
    (T.withWeight w).massMeasure = T.massMeasure.withDensity fun x ↦ ‖w x‖ₑ := by
  rw [withWeight_eq_ofMultivector hw, massMeasure_ofMultivector,
    withDensity_congr_ae (T.ae_enorm_smul_polarDensity w)]

/-- The mass of `w T` is the integral of `|w|` with respect to the mass measure of `T`. -/
@[simp]
theorem mass_withWeight (hw : LocallyIntegrable w T.massMeasure) :
    (T.withWeight w).mass = ∫⁻ x, ‖w x‖ₑ ∂T.massMeasure := by
  rw [withWeight_eq_ofMultivector hw, mass_ofMultivector,
    lintegral_congr_ae (T.ae_enorm_smul_polarDensity w)]

/-- A weight of absolute value at most `C` multiplies the mass by at most `C`. -/
theorem mass_withWeight_le (T : Current I M k) {C : ℝ≥0} (hC : ∀ᵐ x ∂T.massMeasure, ‖w x‖ ≤ C) :
    (T.withWeight w).mass ≤ C * T.mass := by
  by_cases hT : T.HasLocallyFiniteMass
  swap
  · simp [hT]
  by_cases hw : LocallyIntegrable w T.massMeasure
  swap
  · simp [hw]
  rw [mass_withWeight hw, ← massMeasure_univ T hT, ← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [hC] with x hx
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal hx).trans_eq ENNReal.ofReal_coe_nnreal

/-- Weights which agree almost everywhere for the mass measure give the same current. -/
theorem withWeight_congr_ae (h : w =ᵐ[T.massMeasure] w') : T.withWeight w = T.withWeight w' := by
  by_cases hw : LocallyIntegrable w T.massMeasure
  · refine DFunLike.ext _ _ fun s ↦ ?_
    rw [withWeight_apply hw, withWeight_apply (hw.congr h)]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]
  · have hw' : ¬LocallyIntegrable w' T.massMeasure := fun h' ↦ hw (h'.congr h.symm)
    rw [withWeight_of_not_locallyIntegrable hw, withWeight_of_not_locallyIntegrable hw']

/-- The weighted current is additive in the weight. -/
theorem withWeight_add (hw : LocallyIntegrable w T.massMeasure)
    (hw' : LocallyIntegrable w' T.massMeasure) :
    T.withWeight (w + w') = T.withWeight w + T.withWeight w' := by
  refine DFunLike.ext _ _ fun s ↦ ?_
  rw [add_apply, withWeight_apply (hw.add hw'), withWeight_apply hw, withWeight_apply hw',
    ← integral_add (integrable_mul_polarDensity hw s) (integrable_mul_polarDensity hw' s)]
  exact integral_congr_ae (.of_forall fun x ↦ add_mul _ _ _)

/-- The weight `0` gives the zero current. -/
@[simp]
theorem withWeight_zero (T : Current I M k) : T.withWeight 0 = 0 := by
  refine DFunLike.ext _ _ fun s ↦ ?_
  have h₀ : LocallyIntegrable (0 : M → ℝ) T.massMeasure := locallyIntegrable_zero
  rw [withWeight_apply h₀, zero_apply]
  simp only [Pi.zero_apply, zero_mul, integral_zero]

/-- The weighted current is homogeneous in the weight. -/
@[simp]
theorem withWeight_smul (T : Current I M k) (a : ℝ) (w : M → ℝ) :
    T.withWeight (a • w) = a • T.withWeight w := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul, zero_smul, withWeight_zero]
  by_cases hw : LocallyIntegrable w T.massMeasure
  · refine DFunLike.ext _ _ fun s ↦ ?_
    rw [smul_apply, withWeight_apply (hw.smul a), withWeight_apply hw, ← integral_smul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  · have haw : ¬LocallyIntegrable (a • w) T.massMeasure := by
      simpa only [locallyIntegrable_smul_iff, ha, false_or] using hw
    rw [withWeight_of_not_locallyIntegrable hw, withWeight_of_not_locallyIntegrable haw, smul_zero]

/-- The weight `-w` gives the negative of the current `w T`. -/
@[simp]
theorem withWeight_neg (T : Current I M k) (w : M → ℝ) : T.withWeight (-w) = -T.withWeight w := by
  simpa only [neg_one_smul] using T.withWeight_smul (-1) w

/-- **Agreement with smooth multiplication.** For a smooth function `g`, the current `g T` is the
product of `T` and `g`, which evaluates a test form `s` as `T (g s)`. -/
theorem withWeight_coe_eq_smulLeftDualCLM (hT : T.HasLocallyFiniteMass) (g : C^∞⟮I, M; ℝ⟯) :
    T.withWeight g = BundleTest.smulLeftDualCLM g T := by
  refine DFunLike.ext _ _ fun s ↦ ?_
  rw [withWeight_apply g.contMDiff.continuous.locallyIntegrable, BundleTest.smulLeftDualCLM_apply,
    apply_eq_integral_polarDensity hT]
  exact integral_congr_ae (.of_forall fun x ↦
    (TestForm.apply_formEquiv_smulLeftCLM g s (T.polarDensity x)).symm)

/-- The mass measure of the product of a current `T` of locally finite mass and a smooth function
`g` is `|g| ‖T‖`. -/
theorem massMeasure_smulLeftDualCLM (hT : T.HasLocallyFiniteMass) (g : C^∞⟮I, M; ℝ⟯) :
    massMeasure (BundleTest.smulLeftDualCLM g T) = T.massMeasure.withDensity fun x ↦ ‖g x‖ₑ := by
  rw [← withWeight_coe_eq_smulLeftDualCLM hT,
    massMeasure_withWeight g.contMDiff.continuous.locallyIntegrable]

/-- The weight `1` does not change a current of locally finite mass. -/
@[simp]
theorem withWeight_one (hT : T.HasLocallyFiniteMass) : T.withWeight 1 = T := by
  refine DFunLike.ext _ _ fun s ↦ ?_
  have h₁ : LocallyIntegrable (1 : M → ℝ) T.massMeasure := locallyIntegrable_const 1
  rw [withWeight_apply h₁, apply_eq_integral_polarDensity hT s]
  exact integral_congr_ae (.of_forall fun x ↦ one_mul _)

/-- The polar density of `w T` is `sign w` times that of `T`, almost everywhere for the mass measure
of `w T`. -/
theorem polarDensity_withWeight_ae_eq (hw : LocallyIntegrable w T.massMeasure) :
    ∀ᵐ x ∂(T.withWeight w).massMeasure,
      (T.withWeight w).polarDensity x = Real.sign (w x) • T.polarDensity x := by
  have hac : (T.withWeight w).massMeasure ≪ T.massMeasure :=
    massMeasure_withWeight hw ▸ withDensity_absolutelyContinuous _ _
  have h := polarDensity_ofMultivector_ae_eq (isLocallyIntegrableMultivector_smul_polarDensity hw)
  rw [← withWeight_eq_ofMultivector hw] at h
  filter_upwards [h, hac.ae_le (T.ae_enorm_smul_polarDensity w)] with x hx hwx
  have hn : ‖w x • T.polarDensity x‖ = |w x| := by
    rw [← toReal_eNorm, hwx, toReal_eNorm, Real.norm_eq_abs]
  rw [hx, hn, smul_smul]
  rcases eq_or_ne (w x) 0 with hw₀ | hw₀
  · rw [hw₀, mul_zero, Real.sign_zero]
  · rw [(inv_mul_eq_iff_eq_mul₀ (abs_ne_zero.2 hw₀)).2 (Real.abs_mul_sign (w x)).symm]

/-- **Iterated weights.** The product of `w T` with a weight `w'` is the product of `T` with
`w w'`. Both are zero by convention if `w w'` is not locally integrable. -/
theorem withWeight_withWeight (hw : LocallyIntegrable w T.massMeasure) (w' : M → ℝ) :
    (T.withWeight w).withWeight w' = T.withWeight (w * w') := by
  have hμ := massMeasure_withWeight hw
  have hiff : LocallyIntegrable w' (T.withWeight w).massMeasure ↔
      LocallyIntegrable (w * w') T.massMeasure :=
    hμ ▸ TauCeti.MeasureTheory.locallyIntegrable_withDensity_enorm_iff_locallyIntegrable_smul
      hw.aestronglyMeasurable
  by_cases hw' : LocallyIntegrable w' (T.withWeight w).massMeasure
  swap
  · rw [withWeight_of_not_locallyIntegrable hw',
      withWeight_of_not_locallyIntegrable (hiff.not.1 hw')]
  refine DFunLike.ext _ _ fun s ↦ ?_
  have h : (fun x ↦ w' x * (T.withWeight w).polarDensity x (TestForm.formEquiv s x))
      =ᵐ[(T.withWeight w).massMeasure]
      fun x ↦ Real.sign (w x) • (w' x * T.polarDensity x (TestForm.formEquiv s x)) := by
    filter_upwards [polarDensity_withWeight_ae_eq hw] with x hx
    rw [hx, smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  rw [withWeight_apply hw', withWeight_apply (hiff.1 hw'), integral_congr_ae h, hμ,
    TauCeti.MeasureTheory.integral_sign_smul_withDensity_enorm hw.aestronglyMeasurable]
  simp only [smul_eq_mul, Pi.mul_apply, mul_assoc]

/-! ### Weights and the linear structure of currents -/

/-- A weight times the zero current is zero. -/
@[simp]
theorem zero_withWeight (w : M → ℝ) : (0 : Current I M k).withWeight w = 0 := by
  have hw : LocallyIntegrable w (0 : Current I M k).massMeasure := by
    rw [massMeasure_zero]
    exact integrable_zero_measure.locallyIntegrable
  refine DFunLike.ext _ _ fun s ↦ ?_
  rw [withWeight_apply hw, massMeasure_zero, integral_zero_measure, zero_apply]

/-- The weighted current is homogeneous in the current. -/
@[simp]
theorem smul_withWeight (a : ℝ) (T : Current I M k) (w : M → ℝ) :
    (a • T).withWeight w = a • T.withWeight w := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul, zero_smul, zero_withWeight]
  by_cases hT : T.HasLocallyFiniteMass
  · -- The multiple `a • T` is the product of `T` with the constant weight `a`.
    have h₁ : LocallyIntegrable (a • (1 : M → ℝ)) T.massMeasure :=
      (locallyIntegrable_const (1 : ℝ)).smul a
    have h : a • T = T.withWeight (a • (1 : M → ℝ)) := by rw [withWeight_smul, withWeight_one hT]
    rw [h, withWeight_withWeight h₁, smul_mul_assoc, one_mul, withWeight_smul]
  · have haT : ¬(a • T).HasLocallyFiniteMass := fun h ↦
      hT (by simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using h.smul a⁻¹)
    rw [withWeight_of_not_hasLocallyFiniteMass hT, withWeight_of_not_hasLocallyFiniteMass haT,
      smul_zero]

/-- The product of `-T` with a weight is the negative of that of `T`. -/
@[simp]
theorem neg_withWeight (T : Current I M k) (w : M → ℝ) :
    (-T).withWeight w = -T.withWeight w := by
  simpa only [neg_one_smul] using smul_withWeight (-1) T w

/-- For a σ-finite measure `μ` which dominates the mass measure of `T`, the values of the currents
`w T` on a test form are the integrals of `w` against one density for `μ`. -/
private theorem exists_forall_withWeight_apply_eq_integral {μ : Measure M} [SigmaFinite μ]
    (hμ : T.massMeasure ≪ μ) (s : TestForm I M k) :
    ∃ ρ : M → ℝ, Integrable ρ μ ∧ ∀ w : M → ℝ, LocallyIntegrable w T.massMeasure →
      Integrable (fun x ↦ w x * ρ x) μ ∧ T.withWeight w s = ∫ x, w x * ρ x ∂μ := by
  refine ⟨fun x ↦ (T.massMeasure.rnDeriv μ x).toReal • T.polarDensity x (TestForm.formEquiv s x),
    (integrable_rnDeriv_smul_iff hμ).2
      (T.isLocallyIntegrableMultivector_polarDensity.integrable_apply s), fun w hw ↦ ?_⟩
  simp only [mul_smul_comm]
  exact ⟨(integrable_rnDeriv_smul_iff hμ).2 (integrable_mul_polarDensity hw s),
    (withWeight_apply hw s).trans (integral_rnDeriv_smul hμ).symm⟩

/-- The weighted current is additive in the current, for summands of locally finite mass. -/
theorem add_withWeight {S : Current I M k} (hT : T.HasLocallyFiniteMass)
    (hS : S.HasLocallyFiniteMass) (hw : LocallyIntegrable w T.massMeasure)
    (hw' : LocallyIntegrable w S.massMeasure) :
    (T + S).withWeight w = T.withWeight w + S.withWeight w := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have hle : (T + S).massMeasure ≤ T.massMeasure + S.massMeasure := massMeasure_add_le (.inl hT)
  have hw₀ : LocallyIntegrable w (T + S).massMeasure := by
    refine LocallyIntegrable.mono_measure (fun x ↦ ?_) hle
    obtain ⟨U, hU, hwU⟩ := hw x
    obtain ⟨V, hV, hwV⟩ := hw' x
    exact ⟨U ∩ V, Filter.inter_mem hU hV,
      (hwU.mono_set inter_subset_left).add_measure (hwV.mono_set inter_subset_right)⟩
  refine DFunLike.ext _ _ fun s ↦ ?_
  -- The three currents have densities for `‖T‖ + ‖S‖`. Smooth weights show that they add up.
  obtain ⟨ρ₀, hρ₀, h₀⟩ :=
    exists_forall_withWeight_apply_eq_integral hle.absolutelyContinuous s
  obtain ⟨ρ, hρ, h⟩ := exists_forall_withWeight_apply_eq_integral
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl) :
      T.massMeasure ≪ T.massMeasure + S.massMeasure) s
  obtain ⟨ρ', hρ', h'⟩ := exists_forall_withWeight_apply_eq_integral
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl) :
      S.massMeasure ≪ T.massMeasure + S.massMeasure) s
  have key : ∀ᵐ x ∂(T.massMeasure + S.massMeasure), ρ₀ x - (ρ x + ρ' x) = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      (hρ₀.sub (hρ.add hρ')).locallyIntegrable fun g hg _ ↦ ?_
    obtain ⟨G, rfl⟩ : ∃ G : C^∞⟮I, M; ℝ⟯, ⇑G = g := ⟨⟨g, hg⟩, ContMDiffMap.coeFn_mk g hg⟩
    have hG (R : Current I M k) : LocallyIntegrable G R.massMeasure :=
      hg.continuous.locallyIntegrable
    have hsum : (T + S).withWeight G s = T.withWeight G s + S.withWeight G s := by
      rw [withWeight_coe_eq_smulLeftDualCLM (hT.add hS), withWeight_coe_eq_smulLeftDualCLM hT,
        withWeight_coe_eq_smulLeftDualCLM hS, map_add, add_apply]
    simp only [smul_eq_mul, mul_sub, mul_add]
    rw [integral_sub (h₀ G (hG _)).1 ((h G (hG _)).1.fun_add (h' G (hG _)).1),
      integral_add (h G (hG _)).1 (h' G (hG _)).1, ← (h₀ G (hG _)).2, ← (h G (hG _)).2,
      ← (h' G (hG _)).2, hsum, sub_self]
  rw [add_apply, (h₀ w hw₀).2, (h w hw).2, (h' w hw').2, ← integral_add (h w hw).1 (h' w hw').1]
  refine integral_congr_ae ?_
  filter_upwards [key] with x hx
  rw [sub_eq_zero.1 hx, mul_add]

/-! ### Restriction to Borel sets -/

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [I.Boundaryless]
  [SecondCountableTopology M] in
/-- The indicator function of a Borel set is a locally integrable weight. -/
private theorem locallyIntegrable_indicator_one (T : Current I M k) (hA : MeasurableSet A) :
    LocallyIntegrable (A.indicator (1 : M → ℝ)) T.massMeasure :=
  (locallyIntegrable_const 1).indicator hA

/-- The **restriction `T ⌞ A`** of a current `T` of locally finite mass to a Borel set `A`: its
value on a test form `s` is `∫_A τ x (s x) d‖T‖(x)`, where `τ` is the polar density of `T`
(`TauCeti.Current.massRestrict_apply`). It is defined for every set `A` as the product of `T` and
the indicator function of `A`. The integral formula is for measurable `A`; if the indicator function
is not locally integrable for `‖T‖`, the restriction is the junk value zero of
`TauCeti.Current.withWeight`. -/
def massRestrict (T : Current I M k) (A : Set M) : Current I M k :=
  T.withWeight (A.indicator 1)

/-- The restriction `T ⌞ A` is the product of `T` and the indicator function of `A`. -/
theorem massRestrict_def (T : Current I M k) (A : Set M) :
    T.massRestrict A = T.withWeight (A.indicator 1) :=
  (rfl)

/-- The restriction `T ⌞ A` evaluates a test form by integration over `A`. -/
theorem massRestrict_apply (T : Current I M k) (hA : MeasurableSet A) (s : TestForm I M k) :
    T.massRestrict A s =
      ∫ x in A, T.polarDensity x (TestForm.formEquiv s x) ∂T.massMeasure := by
  rw [massRestrict, withWeight_apply (T.locallyIntegrable_indicator_one hA),
    ← integral_indicator hA]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ A <;> simp [hx]

/-- The restriction `T ⌞ A` has locally finite mass. -/
@[simp]
theorem hasLocallyFiniteMass_massRestrict (T : Current I M k) (A : Set M) :
    (T.massRestrict A).HasLocallyFiniteMass :=
  T.hasLocallyFiniteMass_withWeight _

/-- **The mass measure of `T ⌞ A`** is the restriction to `A` of the mass measure of `T`. -/
@[simp]
theorem massMeasure_massRestrict (T : Current I M k) (hA : MeasurableSet A) :
    (T.massRestrict A).massMeasure = T.massMeasure.restrict A := by
  have h : (fun x ↦ ‖(A.indicator 1 : M → ℝ) x‖ₑ) = A.indicator 1 := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [massRestrict, massMeasure_withWeight (T.locallyIntegrable_indicator_one hA), h,
    withDensity_indicator_one hA]

/-- The mass of `T ⌞ A` is `‖T‖(A)`. -/
@[simp]
theorem mass_massRestrict (T : Current I M k) (hA : MeasurableSet A) :
    (T.massRestrict A).mass = T.massMeasure A := by
  rw [← massMeasure_univ _ (T.hasLocallyFiniteMass_massRestrict A), T.massMeasure_massRestrict hA,
    Measure.restrict_apply_univ]

/-- Restriction does not increase the mass. In particular the restriction of a current of finite
mass has finite mass. -/
theorem mass_massRestrict_le (T : Current I M k) (A : Set M) :
    (T.massRestrict A).mass ≤ T.mass := by
  have h (x : M) : ‖(A.indicator 1 : M → ℝ) x‖ ≤ (1 : ℝ≥0) := by
    by_cases hx : x ∈ A <;> simp [hx]
  rw [massRestrict_def]
  simpa only [ENNReal.coe_one, one_mul] using T.mass_withWeight_le (.of_forall h)

/-- Restrictions to sets which agree up to a null set of the mass measure are equal. -/
theorem massRestrict_congr_ae (h : A =ᵐ[T.massMeasure] B) :
    T.massRestrict A = T.massRestrict B :=
  withWeight_congr_ae (indicator_ae_eq_of_ae_eq_set h)

/-- The restriction to a Borel set is zero exactly if the set is null for the mass measure. -/
@[simp]
theorem massRestrict_eq_zero_iff (hA : MeasurableSet A) :
    T.massRestrict A = 0 ↔ T.massMeasure A = 0 := by
  refine ⟨fun h ↦ by rw [← T.mass_massRestrict hA, h, mass_zero], fun h ↦ ?_⟩
  refine DFunLike.ext _ _ fun s ↦ ?_
  rw [T.massRestrict_apply hA, setIntegral_measure_zero _ h, zero_apply]

/-- Restriction to the empty set is zero. -/
@[simp]
theorem massRestrict_empty (T : Current I M k) : T.massRestrict ∅ = 0 :=
  (massRestrict_eq_zero_iff .empty).2 measure_empty

/-- A current of locally finite mass is its own restriction to the whole manifold. -/
@[simp]
theorem massRestrict_univ (hT : T.HasLocallyFiniteMass) : T.massRestrict univ = T := by
  rw [massRestrict, indicator_univ, withWeight_one hT]

/-- Restriction is additive over disjoint Borel sets. -/
theorem massRestrict_union (T : Current I M k) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) : T.massRestrict (A ∪ B) = T.massRestrict A + T.massRestrict B := by
  rw [massRestrict, massRestrict, massRestrict,
    ← withWeight_add (T.locallyIntegrable_indicator_one hA) (T.locallyIntegrable_indicator_one hB),
    indicator_union_of_disjoint hAB, Pi.add_def]

/-- The restriction of the zero current is zero. -/
@[simp]
theorem massRestrict_zero (A : Set M) : (0 : Current I M k).massRestrict A = 0 :=
  zero_withWeight _

/-- Restriction commutes with real multiples. -/
@[simp]
theorem massRestrict_smul (a : ℝ) (T : Current I M k) (A : Set M) :
    (a • T).massRestrict A = a • T.massRestrict A :=
  smul_withWeight a T _

/-- Restriction commutes with negation. -/
@[simp]
theorem massRestrict_neg (T : Current I M k) (A : Set M) :
    (-T).massRestrict A = -T.massRestrict A :=
  T.neg_withWeight _

/-- Restriction to a Borel set is additive in the current, for summands of locally finite mass. -/
theorem massRestrict_add {S : Current I M k} (hT : T.HasLocallyFiniteMass)
    (hS : S.HasLocallyFiniteMass) (hA : MeasurableSet A) :
    (T + S).massRestrict A = T.massRestrict A + S.massRestrict A :=
  add_withWeight hT hS (T.locallyIntegrable_indicator_one hA) (S.locallyIntegrable_indicator_one hA)

/-- A current of locally finite mass is the sum of its restrictions to a Borel set and to the
complement. -/
theorem massRestrict_add_massRestrict_compl (hT : T.HasLocallyFiniteMass) (hA : MeasurableSet A) :
    T.massRestrict A + T.massRestrict Aᶜ = T := by
  rw [← T.massRestrict_union hA hA.compl disjoint_compl_right, union_compl_self,
    massRestrict_univ hT]

/-- **Locality.** The restriction `T ⌞ A` vanishes on test forms which vanish on `A`, up to a null
set of the mass measure. -/
theorem massRestrict_apply_eq_zero_of_ae (hA : MeasurableSet A) {s : TestForm I M k}
    (hs : ∀ᵐ x ∂T.massMeasure, x ∈ A → s x = 0) : T.massRestrict A s = 0 := by
  rw [T.massRestrict_apply hA]
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hs] with x hx hxA
  rw [TestForm.formEquiv_apply_eq_zero_iff.2 (hx hxA), map_zero]

/-- **Locality.** The restriction `T ⌞ A` agrees with `T` on test forms which vanish off `A`, up to
a null set of the mass measure. -/
theorem massRestrict_apply_eq_apply_of_ae (hT : T.HasLocallyFiniteMass) (hA : MeasurableSet A)
    {s : TestForm I M k} (hs : ∀ᵐ x ∂T.massMeasure, x ∉ A → s x = 0) :
    T.massRestrict A s = T s := by
  have h : T.massRestrict A s + T.massRestrict Aᶜ s = T s :=
    DFunLike.congr_fun (massRestrict_add_massRestrict_compl hT hA) s
  rwa [massRestrict_apply_eq_zero_of_ae hA.compl hs, add_zero] at h

/-- The polar density of `T ⌞ A` is that of `T`, almost everywhere on `A`. -/
theorem polarDensity_massRestrict_ae_eq (T : Current I M k) (hA : MeasurableSet A) :
    ∀ᵐ x ∂T.massMeasure.restrict A,
      (T.massRestrict A).polarDensity x = T.polarDensity x := by
  have h := polarDensity_withWeight_ae_eq (T := T) (T.locallyIntegrable_indicator_one hA)
  rw [← massRestrict, T.massMeasure_massRestrict hA] at h
  filter_upwards [h, ae_restrict_mem hA] with x hx hxA
  rw [hx, indicator_of_mem hxA, Pi.one_apply, Real.sign_one, one_smul]

/-- Restricting to a Borel set `A` and then to `B` is restricting to `A ∩ B`. -/
theorem massRestrict_massRestrict (T : Current I M k) (hA : MeasurableSet A) (B : Set M) :
    (T.massRestrict A).massRestrict B = T.massRestrict (A ∩ B) := by
  rw [massRestrict, massRestrict, massRestrict,
    withWeight_withWeight (T.locallyIntegrable_indicator_one hA), inter_indicator_one]

end Current

end TauCeti
