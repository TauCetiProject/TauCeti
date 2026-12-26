/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Measure
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Distribution.AELeOfIntegral.ContMDiff
import TauCeti.Analysis.Normed.Operator.Dense.Range
import TauCeti.Geometry.Manifold.Current.Mass.Compactness
import TauCeti.Geometry.Manifold.Current.Mass.DenseTests
import TauCeti.Geometry.Manifold.Current.Mass.Domination
import TauCeti.Geometry.Manifold.Current.SmulLeft
import TauCeti.MeasureTheory.Function.AEAdditiveFamily

/-!
# Currents given by a measure and a field of `k`-vectors

Let `M` be a Hausdorff manifold with a continuous Riemannian metric and `ν` a measure on `M`. A
field `σ` of continuous linear functionals `σ x` on the alternating `k`-forms of `T_x M`, that is a
field of `k`-vectors, which is locally integrable for the norm dual to the comass
(`TauCeti.IsLocallyIntegrableMultivector`), defines the `k`-current
`s ↦ ∫ σ x (s x) dν(x)` (`TauCeti.Current.ofMultivector`). It has locally finite mass. If `M` is
second countable without boundary, its mass measure is `‖σ‖ ν`. The measure `ν` need not be locally
finite.

Almost everywhere strong measurability of `σ` is asked of the functions `x ↦ σ x (s x)` for the test
forms `s`. On a second countable manifold without boundary, countably many test forms have dense
values at every point (`TauCeti.TestForm.exists_addMonoidHom_forall_denseRange`), so this gives
almost everywhere measurability of the dual norm `‖σ x‖`, and the integrals `∫ σ x (s x) dν(x)`
determine `σ` almost everywhere.

## Main declarations

* `TauCeti.IsLocallyIntegrableMultivector`: locally integrable fields of `k`-vectors. They are
  closed under real multiples, and, on a second countable manifold without boundary with a
  continuous Riemannian metric, under sums.
* `TauCeti.aemeasurable_enorm_multivector`: on a second countable manifold without boundary, the
  dual norm of a field of `k`-vectors is almost everywhere measurable if its pairings with test
  forms are almost everywhere strongly measurable.
* `TauCeti.IsLocallyIntegrableMultivector.ae_eq_of_forall_integral_eq`: on a second countable
  manifold without boundary, locally integrable fields are determined almost everywhere by their
  integrals against test forms.
* `TauCeti.Current.ofMultivector`: the current of a measure and a field of `k`-vectors.
* `TauCeti.Current.massMeasure_ofMultivector`: on a second countable manifold without boundary, its
  mass measure is `‖σ‖ ν`.
* `TauCeti.Current.ofMultivector_inv_norm_smul`: on a second countable manifold without boundary,
  the current `σ ν` is also the current of the measure `‖σ‖ ν` and the field `‖σ‖⁻¹ σ`.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (currents representable by
  integration).
* L. Simon, *Introduction to Geometric Measure Theory*.
-/

public noncomputable section

open Bundle Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {k : ℕ}

/-- The norm of a `k`-vector at `x`, a continuous linear functional on the alternating `k`-forms of
`T_x M`: it is dual to the comass. -/
instance instNormedAddCommGroupDualForm (x : M) :
    NormedAddCommGroup (StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :=
  -- Instance search does not unify the topologies here, so the domain is given explicitly.
  ContinuousLinearMap.toNormedAddCommGroup (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)

/-- The `k`-vectors at a point form a normed space. -/
instance instNormedSpaceDualForm (x : M) :
    NormedSpace ℝ (StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)

/-! ### Locally integrable fields of `k`-vectors -/

variable [MeasurableSpace M]

/-- A field `σ` of continuous linear functionals on the alternating `k`-forms of the tangent spaces,
that is a field of `k`-vectors, is **locally integrable** with respect to a measure `ν` if its
pairing with every test form is almost everywhere strongly measurable and the integral of its norm
over every compact set is finite. The norm of `σ x` is the one dual to the comass. -/
structure IsLocallyIntegrableMultivector (ν : Measure M)
    (σ : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) : Prop where
  /-- The pairing with a test form is almost everywhere strongly measurable. -/
  aestronglyMeasurable_apply (s : TestForm I M k) :
    AEStronglyMeasurable (fun x ↦ σ x (TestForm.formEquiv s x)) ν
  /-- The norm has finite integral over every compact set. -/
  setLIntegral_enorm_lt_top {K : Set M} (hK : IsCompact K) : ∫⁻ x in K, ‖σ x‖ₑ ∂ν < ⊤

variable {ν : Measure M} {σ σ' : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)}

namespace IsLocallyIntegrableMultivector

/-- The zero field of `k`-vectors is locally integrable. -/
theorem zero : IsLocallyIntegrableMultivector ν
    (0 : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) where
  aestronglyMeasurable_apply s := by
    simpa only [Pi.zero_apply, zero_apply] using aestronglyMeasurable_const
  setLIntegral_enorm_lt_top _ := by
    simp only [Pi.zero_apply, eNorm_zero, lintegral_zero, ENNReal.zero_lt_top]

/-- A real multiple of a locally integrable field of `k`-vectors is locally integrable. -/
theorem smul (hσ : IsLocallyIntegrableMultivector ν σ) (a : ℝ) :
    IsLocallyIntegrableMultivector ν (a • σ) where
  aestronglyMeasurable_apply s := by
    simpa only [Pi.smul_apply, smul_apply] using (hσ.aestronglyMeasurable_apply s).fun_const_smul a
  setLIntegral_enorm_lt_top hK := by
    -- Instance search does not find `NormSMulClass` on the fibre.
    have (x : M) : NormSMulClass ℝ (StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :=
      NormedSpace.toNormSMulClass
    simp only [Pi.smul_apply, eNorm_smul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    exact ENNReal.mul_lt_top eNorm_lt_top (hσ.setLIntegral_enorm_lt_top hK)

/-- The negative of a locally integrable field of `k`-vectors is locally integrable. -/
theorem neg (hσ : IsLocallyIntegrableMultivector ν σ) : IsLocallyIntegrableMultivector ν (-σ) := by
  simpa only [neg_one_smul] using hσ.smul (-1)

/-- A field of `k`-vectors which agrees almost everywhere with a locally integrable one is locally
integrable. -/
theorem congr_ae (hσ : IsLocallyIntegrableMultivector ν σ) (h : ∀ᵐ x ∂ν, σ x = σ' x) :
    IsLocallyIntegrableMultivector ν σ' where
  aestronglyMeasurable_apply s :=
    (hσ.aestronglyMeasurable_apply s).congr (h.mono fun _ hx ↦ DFunLike.congr_fun hx _)
  setLIntegral_enorm_lt_top hK :=
    (lintegral_congr_ae (ae_restrict_of_ae (h.mono fun _ hx ↦ congrArg (‖·‖ₑ) hx))).symm.trans_lt
      (hσ.setLIntegral_enorm_lt_top hK)

/-- For a locally finite measure, a field of `k`-vectors is locally integrable if its pairings with
test forms are almost everywhere strongly measurable and its norm is bounded almost everywhere. -/
theorem of_ae_norm_le [IsLocallyFiniteMeasure ν] {C : ℝ}
    (hσ : ∀ s : TestForm I M k, AEStronglyMeasurable (fun x ↦ σ x (TestForm.formEquiv s x)) ν)
    (hC : ∀ᵐ x ∂ν, ‖σ x‖ ≤ C) : IsLocallyIntegrableMultivector ν σ where
  aestronglyMeasurable_apply := hσ
  setLIntegral_enorm_lt_top {K} hK := by
    calc ∫⁻ x in K, ‖σ x‖ₑ ∂ν ≤ ∫⁻ _ in K, ENNReal.ofReal C ∂ν := by
          refine lintegral_mono_ae (ae_restrict_of_ae (hC.mono fun x hx ↦ ?_))
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hx
      _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

end IsLocallyIntegrableMultivector

/-! ### Fields of `k`-vectors tested against forms -/

/-- The pairing of a field of `k`-vectors with a test form is dominated by the norm of the field
times the comass of the form. -/
theorem lintegral_enorm_multivector_apply_le (ν : Measure M)
    (σ : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) (s : TestForm I M k) :
    ∫⁻ x, ‖σ x (TestForm.formEquiv s x)‖ₑ ∂ν ≤ ∫⁻ x, ‖σ x‖ₑ * ‖TestForm.formEquiv s x‖ₑ ∂ν :=
  lintegral_mono fun x ↦ ContinuousLinearMap.le_opENorm (σ₁₂ := RingHom.id ℝ)
    (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (F := ℝ) (σ x) _

variable [BorelSpace M]

/-- If a test form is supported in `K` and has comass at most `C`, then its pairing with `σ` has
integral at most `C ∫_K ‖σ‖ dν`. -/
theorem lintegral_enorm_multivector_apply_le_mul (ν : Measure M)
    (σ : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) {s : TestForm I M k}
    {K : Set M} (hs : closure {x | s x ≠ 0} ⊆ K) {C : ℝ≥0}
    (hC : ∀ x, ‖TestForm.formEquiv s x‖ ≤ C) :
    ∫⁻ x, ‖σ x (TestForm.formEquiv s x)‖ₑ ∂ν ≤ C * ∫⁻ x in K, ‖σ x‖ₑ ∂ν := by
  have hK : MeasurableSet (closure {x | s x ≠ 0}) := isClosed_closure.measurableSet
  calc ∫⁻ x, ‖σ x (TestForm.formEquiv s x)‖ₑ ∂ν
      ≤ ∫⁻ x, (closure {x | s x ≠ 0}).indicator (fun x ↦ C * ‖σ x‖ₑ) x ∂ν := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ closure {x | s x ≠ 0}
        · rw [indicator_of_mem hx, mul_comm]
          refine (ContinuousLinearMap.le_opENorm (σ₁₂ := RingHom.id ℝ)
            (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (F := ℝ) (σ x) _).trans (mul_le_mul_right ?_ _)
          rw [← ofReal_norm]
          exact (ENNReal.ofReal_le_ofReal (hC x)).trans_eq (ENNReal.ofReal_coe_nnreal)
        · rw [TestForm.formEquiv_eq_zero_of_notMem_tsupport hx, map_zero, eNorm_zero]
          exact zero_le
    _ = C * ∫⁻ x in closure {x | s x ≠ 0}, ‖σ x‖ₑ ∂ν := by
        rw [lintegral_indicator hK, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ ≤ C * ∫⁻ x in K, ‖σ x‖ₑ ∂ν := by gcongr

section SecondCountable

variable [T2Space M] [I.Boundaryless] [SecondCountableTopology M]

omit [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- A property of a point and an alternating form which holds almost everywhere for each test form
holds almost everywhere for a sequence of forms with dense values, simultaneously. -/
private theorem ae_exists_denseRange {p : ∀ x : M, (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) → Prop}
    (h : ∀ s : TestForm I M k, ∀ᵐ x ∂ν, p x (TestForm.formEquiv s x)) :
    ∀ᵐ x ∂ν, ∃ e : (ℕ →₀ ℚ) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ, DenseRange e ∧ ∀ c, p x (e c) := by
  obtain ⟨Φ, hΦ⟩ := TestForm.exists_addMonoidHom_forall_denseRange (I := I) (M := M) (k := k)
  filter_upwards [ae_all_iff.2 fun c ↦ h (Φ c)] with x hx
  exact ⟨_, hΦ x, hx⟩

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Measurability of the norm.** The norm dual to the comass of a field of `k`-vectors is almost
everywhere measurable when its pairings with test forms are almost everywhere strongly
measurable. -/
theorem aemeasurable_enorm_multivector (hσ : ∀ s : TestForm I M k,
      AEStronglyMeasurable (fun x ↦ σ x (TestForm.formEquiv s x)) ν) :
    AEMeasurable (fun x ↦ ‖σ x‖ₑ) ν := by
  obtain ⟨Φ, hΦ⟩ := TestForm.exists_addMonoidHom_forall_denseRange (I := I) (M := M) (k := k)
  exact aemeasurable_enorm_of_denseRange (W := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    hΦ (fun c ↦ (hσ (Φ c)).eNorm) fun c ↦ (Φ c).measurable_enorm_formEquiv.aemeasurable

omit [BorelSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- A pointwise bound `|σ x (s x)| ≤ b x ‖s x‖` for every test form `s`, almost everywhere, bounds
the norm of `σ` almost everywhere. -/
theorem ae_norm_multivector_le_of_forall {b : M → ℝ} (hb : ∀ᵐ x ∂ν, 0 ≤ b x)
    (h : ∀ s : TestForm I M k, ∀ᵐ x ∂ν,
      ‖σ x (TestForm.formEquiv s x)‖ ≤ b x * ‖TestForm.formEquiv s x‖) :
    ∀ᵐ x ∂ν, ‖σ x‖ ≤ b x := by
  filter_upwards [hb, ae_exists_denseRange (p := fun x a ↦ ‖σ x a‖ ≤ b x * ‖a‖) h]
    with x hx ⟨e, he, hσe⟩
  exact ContinuousLinearMap.opNorm_le_of_denseRange (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    he hx hσe

end SecondCountable

namespace IsLocallyIntegrableMultivector

/-- If `σ` is locally integrable for `ν`, then the measure `‖σ‖ ν` is locally finite. The measure
`ν` itself need not be. -/
theorem isLocallyFiniteMeasure_withDensity_enorm [T2Space M]
    (hσ : IsLocallyIntegrableMultivector ν σ) :
    IsLocallyFiniteMeasure (ν.withDensity fun x ↦ ‖σ x‖ₑ) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have : IsFiniteMeasureOnCompacts (ν.withDensity fun x ↦ ‖σ x‖ₑ) := ⟨fun K hK ↦ by
    rw [withDensity_apply _ hK.measurableSet]
    exact hσ.setLIntegral_enorm_lt_top hK⟩
  infer_instance

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The pairing of a locally integrable field of `k`-vectors with a test form is integrable. -/
theorem integrable_apply (hσ : IsLocallyIntegrableMultivector ν σ) (s : TestForm I M k) :
    Integrable (fun x ↦ σ x (TestForm.formEquiv s x)) ν := by
  obtain ⟨C, hC⟩ := s.exists_bound_norm_formEquiv
  exact ⟨hσ.aestronglyMeasurable_apply s,
    (lintegral_enorm_multivector_apply_le_mul ν σ subset_rfl hC).trans_lt (ENNReal.mul_lt_top
      ENNReal.coe_lt_top (hσ.setLIntegral_enorm_lt_top s.isCompact_tsupport))⟩

/-- The product of a smooth function and the pairing of a locally integrable field of `k`-vectors
with a test form is integrable. -/
theorem integrable_mul_apply (hσ : IsLocallyIntegrableMultivector ν σ) (g : C^∞⟮I, M; ℝ⟯)
    (s : TestForm I M k) : Integrable (fun x ↦ g x * σ x (TestForm.formEquiv s x)) ν := by
  simpa only [TestForm.apply_formEquiv_smulLeftCLM] using
    hσ.integrable_apply (BundleTest.smulLeftCLM g s)

variable [T2Space M] [I.Boundaryless] [SecondCountableTopology M]

/-- On a second countable manifold without boundary with a continuous Riemannian metric, the sum of
two locally integrable fields of `k`-vectors is locally integrable. -/
theorem add (hσ : IsLocallyIntegrableMultivector ν σ) (hσ' : IsLocallyIntegrableMultivector ν σ') :
    IsLocallyIntegrableMultivector ν (σ + σ') where
  aestronglyMeasurable_apply s := by
    simpa only [Pi.add_apply, add_apply] using
      (hσ.aestronglyMeasurable_apply s).fun_add (hσ'.aestronglyMeasurable_apply s)
  setLIntegral_enorm_lt_top {K} hK := by
    calc ∫⁻ x in K, ‖(σ + σ') x‖ₑ ∂ν ≤ ∫⁻ x in K, ‖σ x‖ₑ + ‖σ' x‖ₑ ∂ν :=
          lintegral_mono fun x ↦ eNorm_add_le (σ x) (σ' x)
      _ = ∫⁻ x in K, ‖σ x‖ₑ ∂ν + ∫⁻ x in K, ‖σ' x‖ₑ ∂ν := lintegral_add_left'
          (aemeasurable_enorm_multivector hσ.aestronglyMeasurable_apply).restrict _
      _ < ⊤ := ENNReal.add_lt_top.2
          ⟨hσ.setLIntegral_enorm_lt_top hK, hσ'.setLIntegral_enorm_lt_top hK⟩

/-- The field `‖σ‖⁻¹ σ` has norm one almost everywhere for the measure `‖σ‖ ν`. -/
theorem ae_norm_inv_norm_smul_eq_one (hσ : IsLocallyIntegrableMultivector ν σ) :
    ∀ᵐ x ∂(ν.withDensity fun x ↦ ‖σ x‖ₑ), ‖‖σ x‖⁻¹ • σ x‖ = 1 := by
  rw [ae_withDensity_iff' (aemeasurable_enorm_multivector hσ.aestronglyMeasurable_apply)]
  refine .of_forall fun x hx ↦ ?_
  -- Instance search does not find `NormSMulClass` on the fibre.
  have : NormSMulClass ℝ (StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :=
    NormedSpace.toNormSMulClass
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (eNorm_ne_zero.1 hx))]

/-- If `σ` is locally integrable for `ν`, then `‖σ‖⁻¹ σ` is locally integrable for `‖σ‖ ν`. -/
theorem inv_norm_smul (hσ : IsLocallyIntegrableMultivector ν σ) :
    IsLocallyIntegrableMultivector (ν.withDensity fun x ↦ ‖σ x‖ₑ) fun x ↦ ‖σ x‖⁻¹ • σ x := by
  have := hσ.isLocallyFiniteMeasure_withDensity_enorm
  refine .of_ae_norm_le (fun s ↦ ?_) (hσ.ae_norm_inv_norm_smul_eq_one.mono fun _ hx ↦ hx.le)
  have hn : AEStronglyMeasurable (fun x ↦ ‖σ x‖⁻¹) ν := by
    simpa only [toReal_eNorm] using (aemeasurable_enorm_multivector
      hσ.aestronglyMeasurable_apply).ennreal_toReal.fun_inv.aestronglyMeasurable
  simpa only [smul_apply, smul_eq_mul] using
    (hn.fun_mul (hσ.aestronglyMeasurable_apply s)).mono_ac (withDensity_absolutelyContinuous _ _)

/-- **Fields of `k`-vectors are determined by their integrals.** Two locally integrable fields of
`k`-vectors with the same integrals against every test form agree almost everywhere. -/
theorem ae_eq_of_forall_integral_eq
    (hσ : IsLocallyIntegrableMultivector ν σ) (hσ' : IsLocallyIntegrableMultivector ν σ')
    (h : ∀ s : TestForm I M k, ∫ x, σ x (TestForm.formEquiv s x) ∂ν =
      ∫ x, σ' x (TestForm.formEquiv s x) ∂ν) :
    ∀ᵐ x ∂ν, σ x = σ' x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have key (s : TestForm I M k) : ∀ᵐ x ∂ν,
      σ x (TestForm.formEquiv s x) - σ' x (TestForm.formEquiv s x) = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      ((hσ.integrable_apply s).sub (hσ'.integrable_apply s)).locallyIntegrable fun g hg _ ↦ ?_
    obtain ⟨G, rfl⟩ : ∃ G : C^∞⟮I, M; ℝ⟯, ⇑G = g := ⟨⟨g, hg⟩, ContMDiffMap.coeFn_mk g hg⟩
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub (hσ.integrable_mul_apply G s) (hσ'.integrable_mul_apply G s), sub_eq_zero]
    simpa only [TestForm.apply_formEquiv_smulLeftCLM] using h (BundleTest.smulLeftCLM G s)
  filter_upwards [ae_exists_denseRange (p := fun x a ↦ σ x a - σ' x a = 0) key] with x ⟨e, he, hx⟩
  exact DFunLike.coe_injective (he.equalizer (σ x).continuous (σ' x).continuous
    (funext fun c ↦ sub_eq_zero.1 (hx c)))

end IsLocallyIntegrableMultivector

/-! ### The current of a measure and a field of `k`-vectors -/

namespace Current

variable [T2Space M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The **current `σ ν`** of a measure `ν` and a locally integrable field `σ` of `k`-vectors: its
value on a test form `s` is `∫ σ x (s x) dν(x)`. -/
def ofMultivector (ν : Measure M) (σ : ∀ x : M, StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))
    (hσ : IsLocallyIntegrableMultivector ν σ) : Current I M k :=
  let t : TestForm I M k →ₗ[ℝ] ℝ :=
    { toFun s := ∫ x, σ x (TestForm.formEquiv s x) ∂ν
      map_add' s s' := by
        rw [← integral_add (hσ.integrable_apply s) (hσ.integrable_apply s')]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [TestForm.formEquiv.map_add, BundleTest.add_apply, map_add]
      map_smul' a s := by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [TestForm.formEquiv.map_smul, BundleTest.smul_apply, map_smul] }
  { t with
    cont := continuous_of_forall_isCompact fun K hK ↦
      ⟨(∫⁻ x in K, ‖σ x‖ₑ ∂ν).toReal, fun s hs h₁ ↦ by
        have h := (eNorm_integral_le_lintegral_eNorm fun x ↦ σ x (TestForm.formEquiv s x)).trans
          (lintegral_enorm_multivector_apply_le_mul ν σ hs (C := 1) h₁)
        rw [ENNReal.coe_one, one_mul] at h
        rw [← Real.norm_eq_abs, ← toReal_eNorm]
        exact ENNReal.toReal_mono (hσ.setLIntegral_enorm_lt_top hK).ne h⟩ }

/-- The current `σ ν` evaluates a test form by integration. -/
@[simp]
theorem ofMultivector_apply (hσ : IsLocallyIntegrableMultivector ν σ) (s : TestForm I M k) :
    ofMultivector ν σ hσ s = ∫ x, σ x (TestForm.formEquiv s x) ∂ν :=
  (rfl)

/-- The current of the zero field of `k`-vectors is zero. -/
@[simp]
theorem ofMultivector_zero : ofMultivector (I := I) (k := k) ν 0 .zero = 0 := by
  refine DFunLike.ext _ _ fun s ↦ ?_
  simp only [ofMultivector_apply, Pi.zero_apply, zero_apply, integral_zero]

/-- The current `σ ν` is homogeneous in `σ`. -/
theorem ofMultivector_smul (hσ : IsLocallyIntegrableMultivector ν σ) (a : ℝ) :
    ofMultivector ν (a • σ) (hσ.smul a) = a • ofMultivector ν σ hσ := by
  refine DFunLike.ext _ _ fun s ↦ ?_
  simp only [ofMultivector_apply, Pi.smul_apply, smul_apply, integral_smul]

/-- The current of `-σ` is the negative of the current of `σ`. -/
theorem ofMultivector_neg (hσ : IsLocallyIntegrableMultivector ν σ) :
    ofMultivector ν (-σ) hσ.neg = -ofMultivector ν σ hσ := by
  refine DFunLike.ext _ _ fun s ↦ ?_
  simp only [ofMultivector_apply, Pi.neg_apply, neg_apply, integral_neg]

/-- Fields of `k`-vectors which agree almost everywhere have the same current. -/
theorem ofMultivector_congr_ae (hσ : IsLocallyIntegrableMultivector ν σ)
    (h : ∀ᵐ x ∂ν, σ x = σ' x) :
    ofMultivector ν σ hσ = ofMultivector ν σ' (hσ.congr_ae h) := by
  refine DFunLike.ext _ _ fun s ↦ ?_
  rw [ofMultivector_apply, ofMultivector_apply]
  exact integral_congr_ae (h.mono fun _ hx ↦ DFunLike.congr_fun hx _)

/-- The local mass of `σ ν` on a set `K` is at most `∫_K ‖σ‖ dν`. -/
theorem localMass_ofMultivector_le (hσ : IsLocallyIntegrableMultivector ν σ) (K : Set M) :
    (ofMultivector ν σ hσ).localMass K ≤ ∫⁻ x in K, ‖σ x‖ₑ ∂ν := by
  refine localMass_le_iff.2 fun s hs h₁ ↦ ?_
  rw [ofMultivector_apply]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simpa using lintegral_enorm_multivector_apply_le_mul ν σ hs (C := 1) h₁

/-- The current `σ ν` has locally finite mass. -/
@[simp]
theorem hasLocallyFiniteMass_ofMultivector (hσ : IsLocallyIntegrableMultivector ν σ) :
    (ofMultivector ν σ hσ).HasLocallyFiniteMass :=
  hasLocallyFiniteMass_iff_localMass_ne_top.2 fun K hK ↦
    ne_top_of_le_ne_top (hσ.setLIntegral_enorm_lt_top hK).ne (localMass_ofMultivector_le hσ K)

variable [I.Boundaryless] [SecondCountableTopology M]

/-- The current `σ ν` is additive in `σ`. -/
theorem ofMultivector_add (hσ : IsLocallyIntegrableMultivector ν σ)
    (hσ' : IsLocallyIntegrableMultivector ν σ') :
    ofMultivector ν (σ + σ') (hσ.add hσ') = ofMultivector ν σ hσ + ofMultivector ν σ' hσ' := by
  refine DFunLike.ext _ _ fun s ↦ ?_
  rw [add_apply, ofMultivector_apply, ofMultivector_apply, ofMultivector_apply,
    ← integral_add (hσ.integrable_apply s) (hσ'.integrable_apply s)]
  simp only [Pi.add_apply, add_apply]

/-- The current `σ ν` is the current of the measure `‖σ‖ ν` and the field `‖σ‖⁻¹ σ`, which has norm
one almost everywhere for that measure. -/
theorem ofMultivector_inv_norm_smul (hσ : IsLocallyIntegrableMultivector ν σ) :
    ofMultivector (ν.withDensity fun x ↦ ‖σ x‖ₑ) (fun x ↦ ‖σ x‖⁻¹ • σ x) hσ.inv_norm_smul =
      ofMultivector ν σ hσ := by
  refine DFunLike.ext _ _ fun s ↦ ?_
  rw [ofMultivector_apply, ofMultivector_apply, integral_withDensity_eq_integral_toReal_smul₀
    (aemeasurable_enorm_multivector hσ.aestronglyMeasurable_apply)
    (.of_forall fun _ ↦ eNorm_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [toReal_eNorm, smul_apply, smul_smul]
  rcases eq_or_ne (σ x) 0 with hx | hx
  · rw [hx, zero_apply, smul_zero]
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

/-- The mass measure of `σ ν` is at most `‖σ‖ ν`. -/
private theorem massMeasure_ofMultivector_le (hσ : IsLocallyIntegrableMultivector ν σ) :
    (ofMultivector ν σ hσ).massMeasure ≤ ν.withDensity fun x ↦ ‖σ x‖ₑ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have hw := aemeasurable_enorm_multivector hσ.aestronglyMeasurable_apply
  have := hσ.isLocallyFiniteMeasure_withDensity_enorm
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  refine massMeasure_le_of_enorm_apply_le _ _ fun s ↦ ?_
  rw [ofMultivector_apply, lintegral_withDensity_eq_lintegral_mul₀ hw
    s.measurable_enorm_formEquiv.aemeasurable]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_enorm_multivector_apply_le ν σ s)

/-- The mass measure of `σ ν` is `‖σ‖ ν` if `ν` is locally finite. -/
private theorem massMeasure_ofMultivector_of_isLocallyFiniteMeasure [IsLocallyFiniteMeasure ν]
    (hσ : IsLocallyIntegrableMultivector ν σ) :
    (ofMultivector ν σ hσ).massMeasure = ν.withDensity fun x ↦ ‖σ x‖ₑ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have hle := massMeasure_ofMultivector_le hσ
  refine le_antisymm hle ?_
  set S := ofMultivector ν σ hσ
  have hac : S.massMeasure ≪ ν :=
    hle.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  -- The density `r` of the mass measure with respect to `ν` bounds `‖σ‖`.
  let r (x : M) : ℝ := (S.massMeasure.rnDeriv ν x).toReal
  have hr : LocallyIntegrable r ν := locallyIntegrable_iff.2 fun K hK ↦
    Measure.integrableOn_toReal_rnDeriv hK.measure_lt_top.ne
  have hσr : ∀ᵐ x ∂ν, ‖σ x‖ ≤ r x := by
    refine ae_norm_multivector_le_of_forall
      (.of_forall fun _ ↦ ENNReal.toReal_nonneg) fun s ↦ ?_
    have hv : Integrable (fun x ↦ ‖TestForm.formEquiv s x‖ • r x) ν :=
      hr.integrable_smul_left_of_hasCompactSupport s.continuous_norm_formEquiv
        s.hasCompactSupport_norm_formEquiv
    have hv' : LocallyIntegrable (fun x ↦ r x * ‖TestForm.formEquiv s x‖) ν :=
      (hv.congr (.of_forall fun x ↦ mul_comm _ _)).locallyIntegrable
    refine ae_abs_le_of_forall_abs_integral_contMDiff_mul_le I
      (hσ.integrable_apply s).locallyIntegrable hv' fun g hg _ ↦ ?_
    obtain ⟨G, rfl⟩ : ∃ G : C^∞⟮I, M; ℝ⟯, ⇑G = g := ⟨⟨g, hg⟩, ContMDiffMap.coeFn_mk g hg⟩
    have h := abs_apply_le_integral_massMeasure (hasLocallyFiniteMass_ofMultivector hσ)
      (BundleTest.smulLeftCLM G s)
    rw [← integral_rnDeriv_smul hac, ofMultivector_apply] at h
    simp only [TestForm.norm_formEquiv_smulLeftCLM,
      fun x ↦ TestForm.apply_formEquiv_smulLeftCLM G s (σ x), smul_eq_mul] at h
    refine h.trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
    exact mul_left_comm _ _ _
  rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
  refine withDensity_mono ?_
  filter_upwards [hσr] with x hx
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal hx).trans ENNReal.ofReal_toReal_le

/-- **The mass measure of `σ ν` is `‖σ‖ ν`**, for the norm of `k`-vectors dual to the comass. The
measure `ν` need not be locally finite. -/
@[simp]
theorem massMeasure_ofMultivector (hσ : IsLocallyIntegrableMultivector ν σ) :
    (ofMultivector ν σ hσ).massMeasure = ν.withDensity fun x ↦ ‖σ x‖ₑ := by
  -- Replace `ν` by the locally finite measure `‖σ‖ ν` and `σ` by the unit field `‖σ‖⁻¹ σ`.
  have := hσ.isLocallyFiniteMeasure_withDensity_enorm
  have h : (fun x ↦ ‖‖σ x‖⁻¹ • σ x‖ₑ) =ᵐ[ν.withDensity fun x ↦ ‖σ x‖ₑ] 1 := by
    filter_upwards [hσ.ae_norm_inv_norm_smul_eq_one] with x hx
    rw [← ofReal_norm, hx, ENNReal.ofReal_one, Pi.one_apply]
  rw [← ofMultivector_inv_norm_smul hσ,
    massMeasure_ofMultivector_of_isLocallyFiniteMeasure hσ.inv_norm_smul, withDensity_congr_ae h,
    withDensity_one]

/-- The total mass of `σ ν` is the integral of `‖σ‖`. -/
@[simp]
theorem mass_ofMultivector (hσ : IsLocallyIntegrableMultivector ν σ) :
    (ofMultivector ν σ hσ).mass = ∫⁻ x, ‖σ x‖ₑ ∂ν := by
  rw [← massMeasure_univ _ (hasLocallyFiniteMass_ofMultivector hσ), massMeasure_ofMultivector,
    withDensity_apply _ .univ, Measure.restrict_univ]

end Current

end TauCeti
