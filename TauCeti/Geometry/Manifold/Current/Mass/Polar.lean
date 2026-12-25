/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Mass.VectorDensity
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.Analysis.Distribution.AELeOfIntegral.ContMDiff
import TauCeti.Analysis.Normed.Operator.Dense.Range
import TauCeti.Geometry.Manifold.Current.Mass.DenseTests
import TauCeti.Geometry.Manifold.Current.Mass.Domination
import TauCeti.Geometry.Manifold.Current.SmulLeft
import TauCeti.MeasureTheory.Function.AEAdditiveFamily

/-!
# Polar representation of a current of locally finite mass

Let `T` be a `k`-current of locally finite mass on a second countable manifold without boundary with
a continuous Riemannian metric, and let `‖T‖` be its mass measure. There is a field `τ` of
`k`-vectors, that is of continuous linear functionals `τ x` on the alternating `k`-forms of `T_x M`,
such that `T s = ∫ τ x (s x) d‖T‖(x)` for every test form `s`. For the norm of `k`-vectors dual to
the comass, `‖τ x‖ = 1` for `‖T‖`-almost every `x`, and `τ` is unique almost everywhere. This is
`TauCeti.Current.polarDensity`. No orientation of `M` is involved.

By the domination `|T s| ≤ ∫ ‖s x‖ d‖T‖(x)`, for each test form `s` the functional `g ↦ T (g s)` on
smooth functions is integration against a function `u` with `|u x| ≤ ‖s x‖` almost everywhere. For
almost every `x`, the values at `x` of these densities, for countably many test forms with dense
values at every point, are an additive function of the value `s x`, bounded by the comass, so they
extend to a functional `τ x` of norm at most one. That the norm is one almost everywhere follows by
comparing the mass measure of `τ ‖T‖`, which is `‖τ‖ ‖T‖`, with that of `T`.

## Main declarations

* `TauCeti.Current.polarDensity`: the polar density of a current.
* `TauCeti.Current.ofMultivector_polarDensity`: the polar decomposition.
* `TauCeti.Current.apply_eq_integral_polarDensity`: the integral representation.
* `TauCeti.Current.ae_norm_polarDensity_eq_one`: the density has norm one almost everywhere.
* `TauCeti.Current.ae_eq_polarDensity`: the density is unique almost everywhere.
* `TauCeti.Current.massMeasure_ofMultivector_of_ae_norm_eq_one` and
  `TauCeti.Current.ae_eq_polarDensity_ofMultivector`: if `‖σ‖ = 1` almost everywhere for `ν`, then
  the mass measure of the current `σ ν` is `ν` and its polar density is `σ`.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (the polar decomposition of a current
  representable by integration).
* L. Simon, *Introduction to Geometric Measure Theory*.
-/

public noncomputable section

open Bundle Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {k : ℕ}

namespace Current

section Existence

variable [SigmaCompactSpace M] {T : Current I M k}

/-- The functional `g ↦ T (g s)` on smooth functions is integration against a function bounded by
the comass of `s`. -/
private theorem exists_scalarDensity (hT : T.HasLocallyFiniteMass) (s : TestForm I M k) :
    ∃ u : M → ℝ, Integrable u T.massMeasure ∧
      (∀ᵐ x ∂T.massMeasure, |u x| ≤ ‖TestForm.formEquiv s x‖) ∧
      ∀ g : C^∞⟮I, M; ℝ⟯, T (BundleTest.smulLeftCLM g s) = ∫ x, g x * u x ∂T.massMeasure := by
  obtain ⟨C, hC⟩ := s.exists_bound_norm_formEquiv
  refine exists_integrable_forall_eq_integral_mul I
    s.continuous_norm_formEquiv.aestronglyMeasurable
    (fun x ↦ (abs_of_nonneg (norm_nonneg (TestForm.formEquiv s x))).trans_le (hC x))
    s.isCompact_tsupport
    (fun x hx ↦ TestForm.norm_formEquiv_eq_zero (Bundle.apply_eq_zero_of_notMem_closure hx))
    { toFun g := T (BundleTest.smulLeftCLM g s)
      map_add' g g' := by rw [BundleTest.smulLeftCLM_add, add_apply, map_add]
      map_smul' a g := by
        rw [RingHom.id_apply, ← map_smul]
        refine congrArg T (BundleTest.ext fun x ↦ ?_)
        rw [BundleTest.smul_apply, BundleTest.smulLeftCLM_apply, BundleTest.smulLeftCLM_apply,
          ← smul_assoc, ContMDiffMap.coe_smul, Pi.smul_apply] } fun g ↦ ?_
  have h := abs_apply_le_integral_massMeasure hT (BundleTest.smulLeftCLM g s)
  simp only [TestForm.norm_formEquiv_smulLeftCLM] at h
  exact h

/-- Densities of `g ↦ T (g s)` and `g ↦ T (g s')` differ by at most the comass of `s - s'`. -/
private theorem ae_abs_sub_le (hT : T.HasLocallyFiniteMass) {s s' : TestForm I M k} {u u' : M → ℝ}
    (hu : Integrable u T.massMeasure) (hu' : Integrable u' T.massMeasure)
    (h : ∀ g : C^∞⟮I, M; ℝ⟯, HasCompactSupport g →
      T (BundleTest.smulLeftCLM g s) = ∫ x, g x * u x ∂T.massMeasure)
    (h' : ∀ g : C^∞⟮I, M; ℝ⟯, HasCompactSupport g →
      T (BundleTest.smulLeftCLM g s') = ∫ x, g x * u' x ∂T.massMeasure) :
    ∀ᵐ x ∂T.massMeasure, |u x - u' x| ≤ ‖TestForm.formEquiv (s - s') x‖ := by
  refine ae_abs_le_of_forall_abs_integral_contMDiff_mul_le I (hu.sub hu').locallyIntegrable
    ((s - s').integrable_norm_formEquiv _).locallyIntegrable fun g hg hgc ↦ ?_
  obtain ⟨G, rfl⟩ : ∃ G : C^∞⟮I, M; ℝ⟯, ⇑G = g := ⟨⟨g, hg⟩, ContMDiffMap.coeFn_mk g hg⟩
  have hint {v : M → ℝ} (hv : Integrable v T.massMeasure) :
      Integrable (fun x ↦ G x * v x) T.massMeasure :=
    hv.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hgc
  have hG : ∫ x, G x * (u x - u' x) ∂T.massMeasure = T (BundleTest.smulLeftCLM G (s - s')) := by
    simp only [mul_sub]
    rw [integral_sub (hint hu) (hint hu'), map_sub, map_sub, h G hgc, h' G hgc]
  have hbound := abs_apply_le_integral_massMeasure hT (BundleTest.smulLeftCLM G (s - s'))
  simp only [TestForm.norm_formEquiv_smulLeftCLM] at hbound
  exact (congrArg abs hG).trans_le hbound

variable [I.Boundaryless] [SecondCountableTopology M]

/-- A current of locally finite mass has a density of norm at most one with respect to its mass
measure. -/
private theorem exists_density (hT : T.HasLocallyFiniteMass) :
    ∃ τ : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ),
      (∀ᵐ x ∂T.massMeasure, ‖τ x‖ ≤ 1) ∧ ∀ s : TestForm I M k,
        AEStronglyMeasurable (fun x ↦ τ x (TestForm.formEquiv s x)) T.massMeasure ∧
          T s = ∫ x, τ x (TestForm.formEquiv s x) ∂T.massMeasure := by
  obtain ⟨Φ, hΦ⟩ := TestForm.exists_addMonoidHom_forall_denseRange (I := I) (M := M) (k := k)
  choose u hu hule hTu using exists_scalarDensity hT
  -- The densities of the countable family are additive almost everywhere.
  have hadd (c c' : ℕ →₀ ℚ) :
      ∀ᵐ x ∂T.massMeasure, u (Φ (c + c')) x = u (Φ c) x + u (Φ c') x := by
    have h := ae_abs_sub_le hT (s := Φ (c + c')) (s' := Φ c + Φ c') (hu _)
      ((hu (Φ c)).add (hu (Φ c'))) (fun g _ ↦ hTu _ g) fun g hg ↦ by
        have hint (d : ℕ →₀ ℚ) : Integrable (fun x ↦ g x * u (Φ d) x) T.massMeasure :=
          (hu (Φ d)).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
            g.contMDiff.continuous hg
        simp only [Pi.add_apply, mul_add]
        rw [map_add, map_add, hTu, hTu, integral_add (hint c) (hint c')]
    filter_upwards [h] with x hx
    have h₀ : ‖TestForm.formEquiv (Φ (c + c') - (Φ c + Φ c')) x‖ = 0 :=
      TestForm.norm_formEquiv_eq_zero (by rw [map_add, sub_self, BundleTest.zero_apply])
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (hx.trans_eq h₀))
  -- So at almost every point they are the values of a functional.
  obtain ⟨τ, hτ⟩ := exists_strongDual_ae_forall_apply_eq (C := 1)
    (W := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) hΦ
    (fun c c' x ↦ by rw [map_add, TestForm.formEquiv.map_add, BundleTest.add_apply]) hadd
    fun c ↦ by simpa only [NNReal.coe_one, one_mul] using hule (Φ c)
  refine ⟨τ, hτ.mono fun x hx ↦ hx.1.trans_eq NNReal.coe_one, fun s ↦ ?_⟩
  -- The density of an arbitrary test form is the value of `τ` on it, by approximation.
  have hs : ∀ᵐ x ∂T.massMeasure, u s x = τ x (TestForm.formEquiv s x) := by
    filter_upwards [hτ, ae_all_iff.2 fun c ↦ ae_abs_sub_le hT (hu s) (hu (Φ c))
      (fun g _ ↦ hTu s g) fun g _ ↦ hTu (Φ c) g] with x hx hxs
    refine ContinuousLinearMap.eq_apply_of_denseRange (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
      (C := 1) (hΦ x) (τ x) fun c ↦ ?_
    rw [one_mul, Real.norm_eq_abs, hx.2 c, ← BundleTest.sub_apply, ← TestForm.formEquiv.map_sub]
    exact hxs c
  refine ⟨(hu s).aestronglyMeasurable.congr hs, ?_⟩
  have h₁ := hTu s 1
  rw [BundleTest.smulLeftCLM_one, ContinuousLinearMap.id_apply] at h₁
  rw [h₁, ← integral_congr_ae hs]
  simp only [ContMDiffMap.coe_one, Pi.one_apply, one_mul]

end Existence

variable [I.Boundaryless] [SecondCountableTopology M] {T : Current I M k}

open scoped Classical in
/-- The **polar density** of a current `T`: the field `τ` of `k`-vectors, of norm one for the norm
dual to the comass, with `T s = ∫ τ x (s x) d‖T‖(x)` for every test form `s`. It is defined up to
null sets of the mass measure `‖T‖`, and has the junk value zero if `T` does not have locally finite
mass. -/
def polarDensity (T : Current I M k) (x : M) :
    StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :=
  if hT : T.HasLocallyFiniteMass then
    have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
    (exists_density hT).choose x
  else 0

/-- The polar density is zero by convention when `T` does not have locally finite mass. -/
@[simp]
theorem polarDensity_of_not_hasLocallyFiniteMass (hT : ¬T.HasLocallyFiniteMass) :
    T.polarDensity = 0 :=
  funext fun _ ↦ dite_eq_right hT

private theorem polarDensity_spec (hT : T.HasLocallyFiniteMass) :
    (∀ᵐ x ∂T.massMeasure, ‖T.polarDensity x‖ ≤ 1) ∧ ∀ s : TestForm I M k,
      AEStronglyMeasurable (fun x ↦ T.polarDensity x (TestForm.formEquiv s x)) T.massMeasure ∧
        T s = ∫ x, T.polarDensity x (TestForm.formEquiv s x) ∂T.massMeasure := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have h : T.polarDensity = (exists_density hT).choose := funext fun _ ↦ dite_eq_left hT
  rw [h]
  exact (exists_density hT).choose_spec

/-- **Integral representation of a current of locally finite mass**: `T s = ∫ τ x (s x) d‖T‖(x)`
for every test form `s`, where `τ` is the polar density and `‖T‖` the mass measure of `T`. -/
theorem apply_eq_integral_polarDensity (hT : T.HasLocallyFiniteMass) (s : TestForm I M k) :
    T s = ∫ x, T.polarDensity x (TestForm.formEquiv s x) ∂T.massMeasure :=
  ((polarDensity_spec hT).2 s).2

/-- The polar density of a current is locally integrable for its mass measure. -/
theorem isLocallyIntegrableMultivector_polarDensity (T : Current I M k) :
    IsLocallyIntegrableMultivector T.massMeasure T.polarDensity := by
  by_cases hT : T.HasLocallyFiniteMass
  · exact .of_ae_norm_le (fun s ↦ ((polarDensity_spec hT).2 s).1) (polarDensity_spec hT).1
  · refine ⟨fun s ↦ ?_, fun _ ↦ ?_⟩ <;> simp [massMeasure_of_not_hasLocallyFiniteMass hT]

/-- **Polar decomposition.** A current of locally finite mass is the current of its mass measure and
its polar density. -/
theorem ofMultivector_polarDensity (hT : T.HasLocallyFiniteMass) :
    ofMultivector T.massMeasure T.polarDensity T.isLocallyIntegrableMultivector_polarDensity = T :=
  DFunLike.ext _ _ fun s ↦
    (ofMultivector_apply _ s).trans (apply_eq_integral_polarDensity hT s).symm

/-- **The polar density has norm one** almost everywhere for the mass measure, for the norm of
`k`-vectors dual to the comass. -/
theorem ae_norm_polarDensity_eq_one (T : Current I M k) :
    ∀ᵐ x ∂T.massMeasure, ‖T.polarDensity x‖ = 1 := by
  by_cases hT : T.HasLocallyFiniteMass
  swap
  · simp [massMeasure_of_not_hasLocallyFiniteMass hT]
  have h := massMeasure_ofMultivector T.isLocallyIntegrableMultivector_polarDensity
  rw [ofMultivector_polarDensity hT] at h
  have hm := aemeasurable_enorm_multivector
    T.isLocallyIntegrableMultivector_polarDensity.aestronglyMeasurable_apply
  have h₁ := (withDensity_eq_iff_of_sigmaFinite (μ := T.massMeasure) hm
    aemeasurable_const).1 (h.symm.trans withDensity_one.symm)
  filter_upwards [h₁] with x hx
  rw [← toReal_eNorm, hx]
  exact ENNReal.toReal_one

/-- **Uniqueness of the polar density.** A locally integrable field of `k`-vectors which represents
`T` with respect to its mass measure is the polar density of `T` almost everywhere. -/
theorem ae_eq_polarDensity {σ : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)}
    (hσ : IsLocallyIntegrableMultivector T.massMeasure σ)
    (h : ofMultivector T.massMeasure σ hσ = T) :
    ∀ᵐ x ∂T.massMeasure, σ x = T.polarDensity x := by
  have hT : T.HasLocallyFiniteMass := h ▸ hasLocallyFiniteMass_ofMultivector hσ
  refine hσ.ae_eq_of_forall_integral_eq T.isLocallyIntegrableMultivector_polarDensity fun s ↦ ?_
  rw [← apply_eq_integral_polarDensity hT, ← ofMultivector_apply hσ, h]

variable {ν : Measure M}
  {σ : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)}

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [T2Space M] [BorelSpace M]
  [I.Boundaryless] [SecondCountableTopology M] in
/-- A measure with a locally integrable field of `k`-vectors of norm one is locally finite. -/
private theorem isLocallyFiniteMeasure_of_ae_norm_eq_one
    (hσ : IsLocallyIntegrableMultivector ν σ) (h₁ : ∀ᵐ x ∂ν, ‖σ x‖ = 1) :
    IsLocallyFiniteMeasure ν := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    have h : ∫⁻ x in K, ‖σ x‖ₑ ∂ν = ν K := by
      rw [← setLIntegral_one]
      refine lintegral_congr_ae (ae_restrict_of_ae (h₁.mono fun x hx ↦ ?_))
      dsimp only
      rw [← ofReal_norm, hx, ENNReal.ofReal_one]
    exact h ▸ hσ.setLIntegral_enorm_lt_top hK⟩
  infer_instance

/-- If `σ` has norm one almost everywhere for `ν`, then `ν` is the mass measure of the current
`σ ν`. -/
theorem massMeasure_ofMultivector_of_ae_norm_eq_one (hσ : IsLocallyIntegrableMultivector ν σ)
    (h₁ : ∀ᵐ x ∂ν, ‖σ x‖ = 1) : (ofMultivector ν σ hσ).massMeasure = ν := by
  have := isLocallyFiniteMeasure_of_ae_norm_eq_one hσ h₁
  have h : (fun x ↦ ‖σ x‖ₑ) =ᵐ[ν] 1 := by
    filter_upwards [h₁] with x hx
    rw [← ofReal_norm, hx, ENNReal.ofReal_one, Pi.one_apply]
  rw [massMeasure_ofMultivector, withDensity_congr_ae h, withDensity_one]

/-- If `σ` has norm one almost everywhere for `ν`, then `σ` is the polar density of the current
`σ ν`, almost everywhere for `ν`. -/
theorem ae_eq_polarDensity_ofMultivector (hσ : IsLocallyIntegrableMultivector ν σ)
    (h₁ : ∀ᵐ x ∂ν, ‖σ x‖ = 1) : ∀ᵐ x ∂ν, σ x = (ofMultivector ν σ hσ).polarDensity x := by
  have hν := massMeasure_ofMultivector_of_ae_norm_eq_one hσ h₁
  have hτ := (ofMultivector ν σ hσ).isLocallyIntegrableMultivector_polarDensity
  have hT := apply_eq_integral_polarDensity (hasLocallyFiniteMass_ofMultivector hσ)
  rw [hν] at hτ hT
  exact hσ.ae_eq_of_forall_integral_eq hτ fun s ↦ (ofMultivector_apply hσ s).symm.trans (hT s)

end Current

end TauCeti
