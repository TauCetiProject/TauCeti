/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Basic
public import TauCeti.Analysis.Normed.Module.Alternating.Comass

/-!
# Local mass with a varying comass

A pointwise seminorm field on test values supplies a comass constraint for the dual definition
of local mass. The construction preserves subadditivity and lower semicontinuity under weak
convergence. Pointwise multiplicative comparisons of comasses yield reverse multiplicative
comparisons of their local masses. The imported `ContinuousLinearEquiv.frameComass` seminorm
on `k`-forms has a `k`-th power change-of-frame bound, which supplies the pointwise comparison
needed by `Distribution.localMassWithComass_le_mul`.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (mass and lower semicontinuity).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §2 (currents and their mass).
-/

public section
noncomputable section

open Filter Set TestFunction TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] {Ω : Opens E} {n : ℕ∞}

local notation "Test" => 𝓓^{n}(Ω, F)

/-- The supremum of `‖T φ‖ₑ` over `C^n` test functions supported in `U` with
`p x (φ x) ≤ 1` for every `x ∈ U`. -/
def localMassWithComass (p : E → Seminorm ℝ F) (T : Test → V)
    (U : Set E) : ℝ≥0∞ :=
  ⨆ (φ : Test) (_ : tsupport φ ⊆ U) (_ : ∀ x ∈ U, p x (φ x) ≤ 1), ‖T φ‖ₑ

variable {p q : E → Seminorm ℝ F} {T S : 𝓓^{n}(Ω, F) → V} {U U' : Set E} {M : ℝ≥0∞}

/-- Every admissible test is bounded by the local mass with the given comass. -/
theorem enorm_le_localMassWithComass {φ : Test} (hφ : tsupport φ ⊆ U)
    (hφp : ∀ x ∈ U, p x (φ x) ≤ 1) : ‖T φ‖ₑ ≤ localMassWithComass p T U :=
  le_iSup₂_of_le φ hφ (le_iSup_of_le hφp le_rfl)

/-- To bound the comass local mass it suffices to bound the action on all admissible tests. -/
theorem localMassWithComass_le_iff :
    localMassWithComass p T U ≤ M ↔
      ∀ φ : Test, tsupport φ ⊆ U → (∀ x ∈ U, p x (φ x) ≤ 1) → ‖T φ‖ₑ ≤ M := by
  simp only [localMassWithComass, iSup_le_iff]

/-- Enlarging the set of allowed supports increases local mass. -/
@[gcongr] theorem localMassWithComass_mono (h : U ⊆ U') :
    localMassWithComass p T U ≤ localMassWithComass p T U' := by
  refine localMassWithComass_le_iff.2 fun φ hφ hφp ↦
    enorm_le_localMassWithComass (hφ.trans h) fun x _ ↦ ?_
  by_cases hx : x ∈ U
  · exact hφp x hx
  · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ h)), map_zero]
    exact zero_le_one

/-- Increasing the comass decreases its dual local mass. -/
theorem localMassWithComass_antitone_comass (h : ∀ x ∈ U, q x ≤ p x) :
    localMassWithComass p T U ≤ localMassWithComass q T U :=
  localMassWithComass_le_iff.2 fun φ hφ hφp ↦
    enorm_le_localMassWithComass hφ (fun x hx ↦ (h x hx (φ x)).trans (hφp x hx))

/-- The zero function has zero local mass for any comass field. -/
@[simp] theorem localMassWithComass_zero :
    localMassWithComass p (0 : Test → V) U = 0 := by
  simp [localMassWithComass]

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

/-- Scalar multiplication of the functional scales its local mass by the scalar's norm. -/
@[simp] theorem localMassWithComass_smul [NormedSpace ℝ V] (a : ℝ) :
    localMassWithComass p (a • T) U = ‖a‖ₑ * localMassWithComass p T U := by
  simp only [localMassWithComass, ENNReal.mul_iSup, Pi.smul_apply, eNorm_smul]

/-- Negating the functional preserves its local mass. -/
@[simp] theorem localMassWithComass_neg :
    localMassWithComass p (-T) U = localMassWithComass p T U := by
  simp only [localMassWithComass, Pi.neg_apply, eNorm_neg]

/-- The local mass of a difference is bounded by the sum of the local masses. -/
theorem localMassWithComass_sub_le :
    localMassWithComass p (T - S) U ≤ localMassWithComass p T U + localMassWithComass p S U := by
  simpa [sub_eq_add_neg] using localMassWithComass_add_le (p := p) (T := T) (S := -S) (U := U)

/-- Local mass with a fixed comass field is lower semicontinuous in the topology of pointwise
convergence on tests. -/
theorem lowerSemicontinuous_localMassWithComass (p : E → Seminorm ℝ F) (U : Set E) :
    LowerSemicontinuous fun T : Test → V ↦ localMassWithComass p T U :=
  lowerSemicontinuous_biSup fun φ _ ↦ lowerSemicontinuous_iSup fun _ ↦
    (continuous_eNorm.comp (continuous_apply φ)).lowerSemicontinuous

/-- Weak convergence against test functions gives the local mass lower bound for a fixed
comass field. -/
theorem localMassWithComass_le_liminf_of_tendsto_apply
    {ι : Type*} {l : Filter ι} {Tᵢ : ι → Test → V}
    (hT : ∀ φ, Tendsto (fun i ↦ Tᵢ i φ) l (𝓝 (T φ))) :
    localMassWithComass p T U ≤ liminf (fun i ↦ localMassWithComass p (Tᵢ i) U) l := by
  calc
    localMassWithComass p T U ≤ liminf (fun S ↦ localMassWithComass p S U) (𝓝 T) :=
      LowerSemicontinuousAt.le_liminf (lowerSemicontinuous_localMassWithComass p U T)
    _ ≤ liminf (fun S ↦ localMassWithComass p S U) (map Tᵢ l) :=
      liminf_le_liminf_of_le (tendsto_pi_nhds.2 hT)
    _ = _ := (liminf_comp _ _ _).symm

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

end Distribution
