/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import TauCeti.Analysis.Distribution.Mass.Basic

/-!
# Local mass with a varying comass

A pointwise seminorm field on test forms supplies a comass constraint for the dual definition
of local mass. The construction preserves subadditivity and lower semicontinuity under weak
convergence. Pointwise multiplicative comparisons of comasses yield reverse multiplicative
comparisons of their local masses.
-/

public section
noncomputable section

open Filter Set TestFunction TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

local notation "Test" => 𝓓^{n}(Ω, F)

/-- Local mass on `U` tested against smooth forms of pointwise comass at most one for the
seminorm field `p`. -/
@[expose] def localMassWithComass (p : E → Seminorm ℝ F) (T : Test → ℝ)
    (U : Set E) : ℝ≥0∞ :=
  ⨆ (φ : Test) (_ : tsupport φ ⊆ U) (_ : ∀ x ∈ U, p x (φ x) ≤ 1), ‖T φ‖ₑ

variable {p q : E → Seminorm ℝ F} {T S : 𝓓^{n}(Ω, F) → ℝ} {U : Set E} {M : ℝ≥0∞}

/-- Every admissible test is bounded by the local mass with the given comass. -/
theorem enorm_le_localMassWithComass {φ : Test} (hφ : tsupport φ ⊆ U)
    (hφp : ∀ x ∈ U, p x (φ x) ≤ 1) : ‖T φ‖ₑ ≤ localMassWithComass p T U :=
  le_iSup₂_of_le φ hφ (le_iSup_of_le hφp le_rfl)

/-- To bound the comass local mass it suffices to bound the action on all admissible tests. -/
theorem localMassWithComass_le_iff :
    localMassWithComass p T U ≤ M ↔
      ∀ φ : Test, tsupport φ ⊆ U → (∀ x ∈ U, p x (φ x) ≤ 1) → ‖T φ‖ₑ ≤ M := by
  simp only [localMassWithComass, iSup_le_iff]

/-- The locally constant norm field recovers the usual local mass. -/
@[simp] theorem localMassWithComass_normSeminorm :
    localMassWithComass (fun _ ↦ normSeminorm ℝ F) T U = localMass T U := by
  apply le_antisymm
  · refine localMassWithComass_le_iff.2 fun φ hφ hφp ↦ enorm_le_localMass hφ fun x ↦ ?_
    by_cases hx : x ∈ U
    · exact hφp x hx
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ h)), norm_zero]
      exact zero_le_one
  · exact localMass_le_iff.2 fun φ hφ hφp ↦
      enorm_le_localMassWithComass hφ (fun x _ ↦ hφp x)

/-- Local mass with a fixed comass field is subadditive. -/
theorem localMassWithComass_add_le :
    localMassWithComass p (T + S) U ≤ localMassWithComass p T U + localMassWithComass p S U :=
  localMassWithComass_le_iff.2 fun _ h h' ↦ (eNorm_add_le _ _).trans
    (add_le_add (enorm_le_localMassWithComass h h') (enorm_le_localMassWithComass h h'))

/-- Local mass with a fixed comass field is lower semicontinuous in the topology of pointwise
convergence on tests. -/
theorem lowerSemicontinuous_localMassWithComass (p : E → Seminorm ℝ F) (U : Set E) :
    LowerSemicontinuous fun T : Test → ℝ ↦ localMassWithComass p T U :=
  lowerSemicontinuous_biSup fun φ _ ↦ lowerSemicontinuous_iSup fun _ ↦
    (continuous_eNorm.comp (continuous_apply φ)).lowerSemicontinuous

/-- Weak convergence against test functions gives the local mass lower bound for a fixed
comass field. -/
theorem localMassWithComass_le_liminf_of_tendsto_apply
    {Tᵢ : ℕ → Test → ℝ} (hT : ∀ φ, Tendsto (fun i ↦ Tᵢ i φ) atTop (𝓝 (T φ))) :
    localMassWithComass p T U ≤ liminf (fun i ↦ localMassWithComass p (Tᵢ i) U) atTop := by
  calc
    localMassWithComass p T U ≤ liminf (fun S ↦ localMassWithComass p S U) (𝓝 T) :=
      LowerSemicontinuousAt.le_liminf (lowerSemicontinuous_localMassWithComass p U T)
    _ ≤ liminf (fun S ↦ localMassWithComass p S U) (map Tᵢ atTop) :=
      liminf_le_liminf_of_le (tendsto_pi_nhds.2 hT)
    _ = _ := (liminf_comp _ _ _).symm

/-- If the `q`-comass is at most `c` times the `p`-comass, the mass dual to `p` is at most
`c` times the mass dual to `q`. -/
theorem localMassWithComass_le_mul {𝓕 : Type*} [FunLike 𝓕 Test ℝ] [LinearMapClass 𝓕 ℝ Test ℝ]
    {c : ℝ≥0} (hc : 0 < c) (L : 𝓕)
    (h : ∀ x ∈ U, ∀ v, q x v ≤ (c : ℝ) * p x v) :
    localMassWithComass p L U ≤ (c : ℝ≥0∞) * localMassWithComass q L U := by
  refine localMassWithComass_le_iff.2 fun φ hφ hφp ↦ ?_
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  let ψ := (c : ℝ)⁻¹ • φ
  have hψ : tsupport ψ ⊆ U :=
    (tsupport_smul_subset_right (fun _ : E ↦ (c : ℝ)⁻¹) (φ : E → F)).trans hφ
  have hψq (x : E) (hx : x ∈ U) : q x (ψ x) ≤ 1 := by
    change q x ((c : ℝ)⁻¹ • φ x) ≤ 1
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

end Distribution

namespace ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

local notation "Form" => E [⋀^Fin k]→L[ℝ] ℝ

/-- Comass in an orthonormal frame for a new inner product. The frame maps vectors of the
reference norm into vectors of the new norm. -/
@[expose] def frameComass (A : E ≃L[ℝ] E) : Seminorm ℝ Form :=
  (normSeminorm ℝ Form).comp (compContinuousLinearMapCLM A.toContinuousLinearMap).toLinearMap

@[simp] theorem frameComass_apply (A : E ≃L[ℝ] E) (φ : Form) :
    frameComass A φ = ‖φ.compContinuousLinearMap A.toContinuousLinearMap‖ := rfl

/-- The operator norm of the change of frame controls its action on the comass of (k)-forms
by its `k`-th power. -/
theorem frameComass_le_mul_of_norm_comp_le (A B : E ≃L[ℝ] E) (φ : Form)
    {c : ℝ} (h : ‖A.symm.toContinuousLinearMap.comp B.toContinuousLinearMap‖ ≤ c) :
    frameComass B φ ≤ c ^ k * frameComass A φ := by
  have heq : φ.compContinuousLinearMap B.toContinuousLinearMap =
      (φ.compContinuousLinearMap A.toContinuousLinearMap).compContinuousLinearMap
        (A.symm.toContinuousLinearMap.comp B.toContinuousLinearMap) := by
    ext v
    change φ (fun i ↦ B (v i)) = φ (fun i ↦ A (A.symm (B (v i))))
    simp
  rw [frameComass_apply, frameComass_apply, heq, mul_comm]
  refine (norm_compContinuousLinearMap_le _ _).trans ?_
  simpa only [Fintype.card_fin] using
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h k) (norm_nonneg _)

end ContinuousAlternatingMap
