/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Basic
public import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Local mass with a varying comass

The construction `Distribution.localMassWithComass` and its basic API are defined in
`TauCeti.Analysis.Distribution.Mass.Basic`. Here pointwise multiplicative comparisons of
comasses yield reverse multiplicative comparisons of their local masses. For alternating
forms, a change-of-frame bound for the pulled-back operator norm can supply the pointwise
comparison needed by `Distribution.localMassWithComass_le_mul`. Smooth fields of linear
equivalences also transport distributions so that reference local masses equal the original
comass local masses; this transport preserves and reflects locally finite mass.

The transport arguments are adapted from Riccardo Brasca's `VariableComassMeasure.lean`
in ColdingMinicozziTheory at commit `ba6f65bfe13f`:
https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/ba6f65bfe13f

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (mass and lower semicontinuity).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §2 (currents and their mass).
-/

public section
noncomputable section

open Filter Set TestFunction TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {E F G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup V] {Ω : Opens E} {n : ℕ∞}

local notation "Test" => 𝓓^{n}(Ω, F)

variable {p q : E → Seminorm ℝ F} {U : Set E}

/-- If the `q`-comass is at most `c` times the `p`-comass, the mass dual to `p` is at most
`c` times the mass dual to `q`. -/
theorem localMassWithComass_le_mul [NormedSpace ℝ V]
    {𝓕 : Type*} [FunLike 𝓕 Test V] [LinearMapClass 𝓕 ℝ Test V]
    {c : ℝ≥0} (hc : 0 < c) (L : 𝓕)
    (h : ∀ x ∈ U, ∀ v, q x v ≤ (c : ℝ) * p x v) :
    localMassWithComass p L U ≤ (c : ℝ≥0∞) * localMassWithComass q L U := by
  refine localMassWithComass_le_iff.2 fun φ hφ hφp ↦ ?_
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  let ψ := (c : ℝ)⁻¹ • φ
  have hψ : tsupport ψ ⊆ U :=
    (tsupport_smul_subset_right (fun _ : E ↦ (c : ℝ)⁻¹) (φ : E → F)).trans hφ
  have hψq (x : E) (hx : x ∈ U) : q x (ψ x) ≤ 1 := by
    simp only [ψ, smul_apply]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hc'.le), inv_mul_le_iff₀ hc',
      mul_one]
    exact (h x hx _).trans (mul_le_of_le_one_right hc'.le (hφp x hx))
  have hs : (c : ℝ) • ψ = φ := by
    rw [smul_smul, mul_inv_cancel₀ hc'.ne', one_smul]
  calc
    ‖L φ‖ₑ = (c : ℝ≥0∞) * ‖L ψ‖ₑ := by
      conv_lhs => rw [← hs]
      rw [map_smul, eNorm_smul, Real.eNorm_of_nonneg hc'.le]
      simp
    _ ≤ _ := by
      gcongr
      exact enorm_le_localMassWithComass hψ hψq

/-- The comass on `F` obtained by pulling back the norm of `G` along a continuous linear
map, `v ↦ ‖B v‖`. -/
def comassOfContinuousLinearMap (B : F →L[ℝ] G) : Seminorm ℝ F :=
  (normSeminorm ℝ G).comp B.toLinearMap

@[simp] theorem comassOfContinuousLinearMap_apply (B : F →L[ℝ] G) (v : F) :
    comassOfContinuousLinearMap B v = ‖B v‖ := (rfl)

/-- Precompose a distribution with the inverse of the pointwise linear equivalence defining
the comass, giving a distribution on `G`-valued test functions. -/
def mapLinearEquivField [NormedSpace ℝ V] (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] V) : 𝓓^{n}(Ω, G) →L[ℝ] V :=
  T ∘L applyFieldCLM (fun x ↦ (B x).symm.toContinuousLinearMap) hB'

/-- Evaluation of the transported distribution on a test function. -/
@[simp] theorem mapLinearEquivField_apply [NormedSpace ℝ V] (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] V) (φ : 𝓓^{n}(Ω, G)) :
    mapLinearEquivField B hB' T φ =
      T (applyFieldCLM (fun x ↦ (B x).symm.toContinuousLinearMap) hB' φ) := (rfl)

/-- Transporting the zero distribution gives the zero distribution. -/
@[simp] theorem mapLinearEquivField_zero [NormedSpace ℝ V] (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω) :
    mapLinearEquivField B hB' (0 : Test →L[ℝ] V) = 0 := by
  ext φ
  simp

section Linearity

variable [NormedSpace ℝ V] (B : E → F ≃L[ℝ] G)
  (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
  (S T : Test →L[ℝ] V)

/-- Transport through a smooth field commutes with addition of distributions. -/
@[simp] theorem mapLinearEquivField_add :
    mapLinearEquivField B hB' (S + T) =
      mapLinearEquivField B hB' S + mapLinearEquivField B hB' T := rfl

/-- Transport through a smooth field commutes with subtraction of distributions. -/
@[simp] theorem mapLinearEquivField_sub :
    mapLinearEquivField B hB' (S - T) =
      mapLinearEquivField B hB' S - mapLinearEquivField B hB' T := rfl

/-- Transport through a smooth field commutes with negation of distributions. -/
@[simp] theorem mapLinearEquivField_neg :
    mapLinearEquivField B hB' (-T) = -mapLinearEquivField B hB' T := rfl

/-- Transport through a smooth field commutes with scalar multiplication of distributions. -/
@[simp] theorem mapLinearEquivField_smul (c : ℝ) :
    mapLinearEquivField B hB' (c • T) = c • mapLinearEquivField B hB' T := rfl

end Linearity

/-- Transporting by a field and then its inverse recovers the original distribution. -/
@[simp] theorem mapLinearEquivField_symm_mapLinearEquivField [NormedSpace ℝ V]
    (B : E → F ≃L[ℝ] G)
    (hB : ContDiffOn ℝ n (fun x ↦ (B x).toContinuousLinearMap) Ω)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] V) :
    mapLinearEquivField (fun x ↦ (B x).symm) hB (mapLinearEquivField B hB' T) = T := by
  ext φ
  have hBs : ContDiffOn ℝ n (fun x ↦ (B x).symm.symm.toContinuousLinearMap) Ω := by
    simpa only [ContinuousLinearEquiv.symm_symm] using hB
  have heval := mapLinearEquivField_apply (fun x ↦ (B x).symm) hBs
    (mapLinearEquivField B hB' T) φ
  rw [mapLinearEquivField_apply] at heval
  refine heval.trans ?_
  apply congrArg (fun ψ : 𝓓^{n}(Ω, F) ↦ T ψ)
  ext x
  simp

/-- The local mass of the transported distribution is bounded above by the local mass with
the pulled-back comass. Only smoothness of the inverse field is needed for this direction. -/
theorem localMass_mapLinearEquivField_le [NormedSpace ℝ V] (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] V) (U : Set E) :
    localMass (mapLinearEquivField B hB' T) U ≤
      localMassWithComass (fun x ↦ comassOfContinuousLinearMap (B x : F →L[ℝ] G)) T U := by
  refine localMass_le_iff.2 fun φ hφ hn ↦ ?_
  rw [mapLinearEquivField_apply]
  exact enorm_le_localMassWithComass ((tsupport_applyFieldCLM_subset _ _ φ).trans hφ)
    fun x _ ↦ by simpa using hn x

/-- The transported distribution's local mass in the reference norm of `G` agrees with the
original distribution's local mass in the comass `v ↦ ‖B x v‖`. -/
theorem localMass_mapLinearEquivField [NormedSpace ℝ V] [CompleteSpace G]
    (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] V) (U : Set E) :
    localMass (mapLinearEquivField B hB' T) U =
      localMassWithComass (fun x ↦ comassOfContinuousLinearMap (B x : F →L[ℝ] G)) T U := by
  let L := applyFieldCLM (fun x ↦ (B x).toContinuousLinearMap)
    (TauCeti.contDiffOn_toContinuousLinearMap_of_contDiffOn_symm B hB')
  have hL (φ : Test) : tsupport (L φ) ⊆ tsupport φ := tsupport_applyFieldCLM_subset _ _ _
  refine le_antisymm (localMass_mapLinearEquivField_le B hB' T U)
    (localMassWithComass_le_iff.2 fun φ hφ hn ↦ ?_)
  have hLφ (x : E) : ‖L φ x‖ ≤ 1 := by
    by_cases hx : x ∈ U
    · simpa [L] using hn x hx
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ ((hL φ) h))), norm_zero]
      exact zero_le_one
  have h := enorm_le_localMass (f := mapLinearEquivField B hB' T) ((hL φ).trans hφ) hLφ
  rw [mapLinearEquivField_apply] at h
  simpa only [L, applyFieldCLM_symm_applyFieldCLM] using h

/-- A uniform operator-norm bound on the inverse comass transformation gives a uniform
upper bound on the local mass by the reference mass. -/
theorem exists_localMassWithComass_le_mul_localMass [NormedSpace ℝ V]
    {𝓕 : Type*} [FunLike 𝓕 Test V] [LinearMapClass 𝓕 ℝ Test V]
    (B : E → F ≃L[ℝ] G) {U : Set E}
    (hB' : ∃ C : ℝ, ∀ x ∈ U, ‖(B x).symm.toContinuousLinearMap‖ ≤ C) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ T : 𝓕,
      localMassWithComass (fun x ↦ comassOfContinuousLinearMap (B x : F →L[ℝ] G)) T U ≤
        (c : ℝ≥0∞) * localMass T U := by
  obtain ⟨C, hC⟩ := hB'
  let c : ℝ≥0 := C.toNNReal + 1
  have hc : 0 < c := by positivity
  have hcomp (x : E) (hx : x ∈ U) (v : F) : ‖v‖ ≤ (c : ℝ) * ‖B x v‖ := by
    calc
      ‖v‖ = ‖(B x).symm (B x v)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ ‖(B x).symm.toContinuousLinearMap‖ * ‖B x v‖ :=
        (B x).symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hC x hx).trans (by
        dsimp only [c]
        push_cast
        exact (Real.le_coe_toNNReal C).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _)
  refine ⟨c, hc, fun T ↦ ?_⟩
  rw [← localMassWithComass_normSeminorm]
  exact localMassWithComass_le_mul hc T fun x hx v ↦ by simpa using hcomp x hx v

/-- Transport through a smooth, pointwise invertible linear field preserves locally finite mass. -/
theorem HasLocallyFiniteMass.mapLinearEquivField [NormedSpace ℝ V]
    {T : Test →L[ℝ] V} (hT : HasLocallyFiniteMass T) (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω) :
    HasLocallyFiniteMass (mapLinearEquivField B hB' T) := by
  rw [hasLocallyFiniteMass_iff_localMass_ne_top] at hT ⊢
  intro K hK hKΩ
  obtain ⟨c, -, hcomp⟩ := exists_localMassWithComass_le_mul_localMass
    (𝓕 := Test →L[ℝ] V) B (hK.exists_bound_of_continuousOn (hB'.continuousOn.mono hKΩ))
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hT K hK hKΩ))
    ((localMass_mapLinearEquivField_le B hB' T K).trans (hcomp T))

/-- The transformation by an invertible field preserves and reflects locally finite mass. -/
theorem hasLocallyFiniteMass_mapLinearEquivField_iff [NormedSpace ℝ V] [CompleteSpace G]
    (B : E → F ≃L[ℝ] G)
    (hB' : ContDiffOn ℝ n (fun x ↦ (B x).symm.toContinuousLinearMap) Ω)
    (T : Test →L[ℝ] V) :
    HasLocallyFiniteMass (mapLinearEquivField B hB' T) ↔ HasLocallyFiniteMass T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapLinearEquivField B hB'⟩
  have hB := TauCeti.contDiffOn_toContinuousLinearMap_of_contDiffOn_symm B hB'
  simpa only [mapLinearEquivField_symm_mapLinearEquivField B hB hB' T] using
    h.mapLinearEquivField (fun x ↦ (B x).symm)
      hB

end Distribution
