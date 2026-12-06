/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Perimeter
public import TauCeti.Analysis.Distribution.Rectifiable.IntegerRectifiable
public import TauCeti.Analysis.Distribution.Rectifiable.Mass
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Scalar multiplicities of top-degree currents

An orientation identifies every integer-rectifiable top-dimensional current with a signed
integer multiplicity times ambient volume. The boundary mass of a scalar-weight current is
the total variation of the multiplicity. This identifies truncation of the scalar weight as
a way to obtain set competitors from compactly supported integral fillings.
-/

public noncomputable section

open ContinuousAlternatingMap ContinuousLinearMap Distribution MeasureTheory Module Set
  TestFunction TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  (o : Orientation ℝ E (Fin (k + 1)))

local notation "𝒞[" l "]" => 𝓓(Ω, E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ

/-- Integration of the oriented coefficient of a top-degree form against a scalar weight. -/
def weightedIntegrationCurrent (u : E → ℝ) : 𝒞[k + 1] :=
  frameCurrent u (fun _ ↦ o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1))

/-- A locally integrable measurable integer weight defines an integer-rectifiable top current. -/
theorem isIntegerRectifiable_weightedIntegrationCurrent {u : E → ℤ} (hum : Measurable u)
    (hu : LocallyIntegrableOn (fun x ↦ (u x : ℝ)) Ω volume) :
    IsIntegerRectifiable (o.weightedIntegrationCurrent (Ω := Ω) (fun x ↦ (u x : ℝ))) := by
  have hμ : (μHE[k + 1] : Measure E) = volume := by
    simpa only [(Fact.out : finrank ℝ E = k + 1)] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  apply isIntegerRectifiable_frameCurrent_of_sub_mem_span b.orthonormal 0 hum
  · rw [hμ]
    exact hu
  · intro x _
    rw [← OrthonormalBasis.coe_toBasis, Basis.span_eq]
    exact Submodule.mem_top

/-- The mass of a weighted top current is the integral of the absolute weight. -/
theorem mass_weightedIntegrationCurrent {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) :
    mass (o.weightedIntegrationCurrent (Ω := Ω) u) = ∫⁻ x in Ω, ‖u x‖ₑ ∂volume := by
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hμ : (μHE[k + 1] : Measure E) = volume := by
    simpa only [(Fact.out : finrank ℝ E = k + 1)] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [weightedIntegrationCurrent, mass_frameCurrent (hμ ▸ hu) measurable_const
    (fun _ _ ↦ b.orthonormal), hμ]

/-- The weighted current integrates the coefficient in the oriented orthonormal basis. -/
theorem weightedIntegrationCurrent_apply {u : E → ℝ} (hu : LocallyIntegrableOn u Ω volume)
    (ω : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℝ)) :
    o.weightedIntegrationCurrent u ω = ∫ x, u x *
      ω x (o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)) ∂volume := by
  have hμ : (μHE[k + 1] : Measure E) = volume := by
    simpa only [(Fact.out : finrank ℝ E = k + 1)] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [weightedIntegrationCurrent, frameCurrent_apply (hμ ▸ hu) measurable_const
    (fun _ _ ↦ OrthonormalBasis.orthonormal _), hμ]

private theorem integrable_weightedIntegrationCurrent_integrand {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (b : OrthonormalBasis (Fin (k + 1)) ℝ E)
    (ω : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℝ)) :
    Integrable (fun x ↦ u x * ω x b) volume := by
  have hμ : (μHE[k + 1] : Measure E) = volume := by
    simpa only [(Fact.out : finrank ℝ E = k + 1)] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  rw [← hμ] at hu ⊢
  exact integrable_frameCurrent_integrand hu measurable_const (fun _ _ ↦ b.orthonormal) ω

/-- Scalar weighting is additive on locally integrable functions. -/
theorem weightedIntegrationCurrent_add {u v : E → ℝ} (hu : LocallyIntegrableOn u Ω volume)
    (hv : LocallyIntegrableOn v Ω volume) :
    o.weightedIntegrationCurrent (Ω := Ω) (u + v) = o.weightedIntegrationCurrent u +
      o.weightedIntegrationCurrent v := by
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  ext ω : 1
  rw [add_apply, o.weightedIntegrationCurrent_apply (hu.add hv),
    o.weightedIntegrationCurrent_apply hu, o.weightedIntegrationCurrent_apply hv]
  simp only [Pi.add_apply, add_mul]
  exact integral_add (integrable_weightedIntegrationCurrent_integrand hu b ω)
    (integrable_weightedIntegrationCurrent_integrand hv b ω)

/-- The indicator weight gives the set current. -/
theorem weightedIntegrationCurrent_indicator_one {A : Set E} (hA : MeasurableSet A) :
    o.weightedIntegrationCurrent (A.indicator 1) =
      massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) := by
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  ext ω : 1
  have hAi : LocallyIntegrableOn (A.indicator (1 : E → ℝ)) Ω volume :=
    locallyIntegrableOn_indicator_const hA.nullMeasurableSet (1 : ℝ)
  rw [o.weightedIntegrationCurrent_apply hAi,
    o.massRestrict_integrationCurrent_apply hA b hb, ← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ A <;> simp [hx, b]

/-- Every top-dimensional integer-rectifiable current has a signed integer multiplicity
in the fixed orientation, vanishing almost everywhere off the support of the current. -/
theorem exists_integer_weightedIntegrationCurrent_eq_of_isIntegerRectifiable
    {Q : 𝒞[k + 1]} (hQ : IsIntegerRectifiable Q) :
    ∃ m : E → ℤ, Measurable m ∧ LocallyIntegrableOn (fun x ↦ (m x : ℝ)) Ω volume ∧
      Q = o.weightedIntegrationCurrent (fun x ↦ (m x : ℝ)) ∧
      ∀ᵐ x ∂volume.restrict Ω, x ∉ dsupport Q → m x = 0 := by
  obtain ⟨θ, τ, hθm, hτ, _, hθ, hτo, _, hQeq⟩ := isIntegerRectifiable_iff.mp hQ
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hspan (x : E) (j : Fin (k + 1)) : τ x j ∈ Submodule.span ℝ (range b) := by
    simpa [b.coe_toBasis] using b.toBasis.mem_span (τ x j)
  let d : E → ℝ := fun x ↦ (Matrix.of fun j i ↦ ⟪b i, τ x j⟫_ℝ).det
  have hd : Measurable d := by dsimp only [d]; fun_prop
  have hsign (x : E) (hx : θ x ≠ 0) : d x = 1 ∨ d x = -1 :=
    Orthonormal.det_inner_eq_one_or_eq_neg_one b.orthonormal (hτo x hx) (hspan x)
  let m (x : E) : ℤ := if d x = 1 then θ x else -θ x
  have hm : Measurable m := hθm.piecewise (hd (measurableSet_singleton 1)) hθm.neg
  have heq : (fun x ↦ (m x : ℝ)) = fun x ↦ d x * θ x := by
    funext x
    by_cases hx : θ x = 0
    · simp [m, hx]
    · rcases hsign x hx with h | h
      · simp [m, h]
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [m, h, hne]
  have hdm : LocallyIntegrableOn (fun x ↦ d x * θ x) Ω μHE[k + 1] :=
    hθ.bdd_mul_of_ne_zero (C := 1) hd.aestronglyMeasurable
      (ae_of_all _ fun x hx ↦ by
        rcases hsign x (by exact_mod_cast hx) with h | h <;> simp [h])
  have hμ : (μHE[k + 1] : Measure E) = volume := by
    simpa only [(Fact.out : finrank ℝ E = k + 1)] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E))
  have hmi : LocallyIntegrableOn (fun x ↦ (m x : ℝ)) Ω volume := by
    rw [heq, ← hμ]
    exact hdm
  have hQm : Q = o.weightedIntegrationCurrent (fun x ↦ (m x : ℝ)) := by
    rw [hQeq, weightedIntegrationCurrent, heq]
    exact frameCurrent_eq_det_inner_mul hθ measurable_const (fun _ _ ↦ b.orthonormal)
      hτ (fun x hx ↦ hτo x (by exact_mod_cast hx)) (fun x _ ↦ hspan x)
  refine ⟨m, hm, hmi, hQm, (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_⟩
  have hzero := ae_eq_zero_off_dsupport_frameCurrent (Ω := Ω) (n := ⊤)
    (hμ ▸ hmi) (τ := fun _ ↦ b) measurable_const (fun _ _ ↦ b.orthonormal)
  rw [hμ] at hzero
  rw [hQm, weightedIntegrationCurrent]
  filter_upwards [hzero] with x hx hxΩ hxs
  exact_mod_cast hx hxΩ hxs

/-- The weighted boundary evaluates on a contracted test field by its divergence pairing. -/
theorem weightedIntegrationCurrent_comp_extDerivCLM_apply_curryLeft
    {u : E → ℝ} (hu : LocallyIntegrableOn u Ω volume) (φ : 𝓓(Ω, E)) :
    (o.weightedIntegrationCurrent u ∘L extDerivCLM) (postcompCLM o.volumeFormL.curryLeft φ) =
      ∫ x, divergenceCLM φ x * u x ∂volume := by
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  rw [ContinuousLinearMap.comp_apply, o.weightedIntegrationCurrent_apply hu,
    extDerivCLM_postcompCLM_curryLeft_eq_divergence (Fact.out : finrank ℝ E = k + 1).le]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [postcompCLM_apply, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, smul_eq_mul]
  change u x * (divergenceCLM φ x * o.volumeFormL b) = _
  rw [o.volumeFormL_apply_orthonormal b hb, mul_one, mul_comm]

/-- The mass of a codimension-one current is the variation of a locally integrable weight
when its contraction by the oriented volume form is the divergence pairing with that weight. -/
private theorem mass_eq_totalVariationOn_of_apply_curryLeft
    (T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) {u : E → ℝ}
    (hT : ∀ φ : 𝓓(Ω, E), T (postcompCLM o.volumeFormL.curryLeft φ) =
      ∫ x, divergenceCLM φ x * u x ∂volume) :
    mass T = TauCeti.totalVariationOn volume Ω u := by
  let e := o.volumeFormContractionLinearIsometryEquiv
  let C : 𝓓(Ω, E) →L[ℝ] 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) :=
    postcompCLM e.toContinuousLinearEquiv.toContinuousLinearMap
  have hC : C = postcompCLM o.volumeFormL.curryLeft := by
    ext φ x v
    simp [C, e]
  rw [← mass_comp_postcompCLM_linearIsometryEquiv T e]
  change mass (T ∘L C) = _
  rw [← localMass_univ, localMass_eq_iSup_ofReal_apply, TauCeti.totalVariationOn_def]
  simp only [subset_univ, iSup_pos]
  exact iSup_congr fun φ ↦ iSup_congr fun _ ↦ congrArg ENNReal.ofReal (by simpa [hC] using hT φ)

/-- The regional mass of the boundary of a scalar-weight current is the total variation
of the weight on that open comparison region. -/
theorem localMass_weightedIntegrationCurrent_comp_extDerivCLM {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) {W : Opens E} (hW : W ≤ Ω) :
    localMass (o.weightedIntegrationCurrent u ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) W =
      TauCeti.totalVariationOn volume W u := by
  let T : 𝒞[k + 1] := o.weightedIntegrationCurrent u
  let T' : 𝓓(W, E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ := o.weightedIntegrationCurrent u
  have huW : LocallyIntegrableOn u W volume := hu.mono_set hW
  have hT : T' = T ∘L monoCLM ℝ := by
    ext ω : 1
    rw [ContinuousLinearMap.comp_apply, o.weightedIntegrationCurrent_apply huW,
      o.weightedIntegrationCurrent_apply hu]
    simp [monoCLM_apply, hW]
  change localMass (T ∘L extDerivCLM) W = _
  rw [← mass_comp_monoCLM hW]
  change mass ((T ∘L extDerivCLM) ∘L monoCLM ℝ) = _
  rw [← ContinuousLinearMap.comp_monoCLM_comp_extDerivCLM, ← hT]
  exact mass_eq_totalVariationOn_of_apply_curryLeft o (T' ∘L extDerivCLM)
    (o.weightedIntegrationCurrent_comp_extDerivCLM_apply_curryLeft huW)

end Orientation
