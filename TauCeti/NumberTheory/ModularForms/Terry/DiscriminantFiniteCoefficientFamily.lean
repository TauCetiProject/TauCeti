/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.FiniteCoefficientFamily
public import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# The discriminant line as an actual coefficient family

The width-one, zero-shift family consists of the actual scalar multiples of the
weight-12 discriminant, embedded in one vector coordinate. Its coefficient at exponent
one is the scalar parameter; every nonpositive coefficient vanishes. The selected
minor is the identity. This example supplies no identification with a full weak-form
space and no general cutoff or positivity theorem.

Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
-/

public noncomputable section

open UpperHalfPlane Module Matrix
open scoped Manifold

namespace TauCeti.UpperHalfPlane

/-- Scalar multiples of the actual discriminant in a single vector coordinate. -/
@[expose]
def discriminantFamilyMap : ℂ →ₗ[ℂ] (ℍ → Unit → ℂ) where
  toFun c := fun τ _ ↦ c * ModularForm.discriminant τ
  map_add' c d := by
    ext τ _i
    simp [add_mul]
  map_smul' a c := by
    ext τ _i
    simp [mul_assoc]

/-- The actual vector-valued discriminant family. -/
@[expose]
def discriminantFamily : Submodule ℂ (ℍ → Unit → ℂ) :=
  LinearMap.range discriminantFamilyMap

/-- A scalar discriminant member with its exact family type. -/
@[expose]
def discriminantFamilyMember (c : ℂ) : discriminantFamily :=
  ⟨discriminantFamilyMap c, ⟨c, rfl⟩⟩

@[simp]
theorem discriminantFamilyMember_coe (c : ℂ) :
    (discriminantFamilyMember c : ℍ → Unit → ℂ) = discriminantFamilyMap c := rfl

/-- Zero shift leaves the scalar discriminant unchanged after the Unit embedding. -/
theorem shiftedGauge_discriminantFamilyMap (c : ℂ) :
    shiftedGauge 1 (fun _ : Unit ↦ 0) (discriminantFamilyMap c) () =
      c • ModularForm.discriminant := by
  ext τ
  simp [shiftedGauge, discriminantFamilyMap]

/-- The embedded discriminant line satisfies the original analytic family hypotheses. -/
theorem discriminantFiniteCoefficientFamily :
    FiniteCoefficientFamily 1 (fun _ : Unit ↦ 0) discriminantFamily where
  width_pos := one_pos
  holomorphic := by
    rintro ⟨F, c, rfl⟩ i
    rcases i with ⟨⟩
    have hd : MDiff ModularForm.discriminant := by
      simpa only [CuspForm.coe_discriminant] using
        ModularFormClass.holo CuspForm.discriminant
    exact mdifferentiable_const.mul hd
  periodic := by
    rintro ⟨F, c, rfl⟩ i
    rcases i with ⟨⟩
    rw [shiftedGauge_discriminantFamilyMap]
    have hp : Function.Periodic (ModularForm.discriminant ∘ ofComplex) (1 : ℂ) := by
      simpa only [CuspForm.coe_discriminant, Complex.ofReal_one] using
        SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
          one_mem_strictPeriods_SL
    intro z
    exact congrArg (fun x : ℂ ↦ c * x) (hp z)
  meromorphic := by
    rintro ⟨F, c, rfl⟩ i
    rcases i with ⟨⟩
    rw [shiftedGauge_discriminantFamilyMap]
    have ha : AnalyticAt ℂ (cuspFunction 1 ModularForm.discriminant) 0 := by
      simpa only [CuspForm.coe_discriminant] using
        ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant
          one_pos one_mem_strictPeriods_SL
    rw [cuspFunction_smul ha.continuousAt]
    exact (ha.const_smul (c := c)).meromorphicAt

/-- Actual Laurent extraction recovers the scalar parameter from exponent one. -/
theorem discriminantFamilyMap_coefficient_one (c : ℂ) :
    (laurentQExpansion 1
      (shiftedGauge 1 (fun _ : Unit ↦ 0) (discriminantFamilyMap c) ())).coeff 1 = c := by
  rw [shiftedGauge_discriminantFamilyMap]
  have ha : AnalyticAt ℂ (cuspFunction 1 ModularForm.discriminant) 0 := by
    simpa only [CuspForm.coe_discriminant] using
      ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant
        one_pos one_mem_strictPeriods_SL
  rw [laurentQExpansion_smul ha.meromorphicAt, HahnSeries.coeff_smul,
    laurentQExpansion_of_analyticAt ha]
  have hc := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ)
    (qExpansion 1 ModularForm.discriminant) 1
  simpa only [Nat.cast_one, ModularForm.discriminant_qExpansion_coeff_one, smul_eq_mul,
    mul_one] using congrArg (fun x : ℂ ↦ c * x) hc

/-- Every nonpositive coefficient of the actual family vanishes, including degree zero. -/
theorem discriminantFamily_coefficient_nonpos (F : discriminantFamily)
    (n : ℤ) (hn : n ≤ 0) : familyCoefficient 1 (fun _ : Unit ↦ 0) F () n = 0 := by
  rcases F with ⟨F, c, rfl⟩
  rw [familyCoefficient_eq]
  change (laurentQExpansion 1
    (shiftedGauge 1 (fun _ : Unit ↦ 0) (discriminantFamilyMap c) ())).coeff n = 0
  rw [shiftedGauge_discriminantFamilyMap]
  have ha : AnalyticAt ℂ (cuspFunction 1 ModularForm.discriminant) 0 := by
    simpa only [CuspForm.coe_discriminant] using
      ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant
        one_pos one_mem_strictPeriods_SL
  rw [laurentQExpansion_smul ha.meromorphicAt, HahnSeries.coeff_smul,
    laurentQExpansion_of_analyticAt ha]
  by_cases hneg : n < 0
  · simp [PowerSeries.coeff_coe, hneg]
  · have hn0 : n = 0 := by omega
    subst n
    have hzero : cuspFunction 1 ModularForm.discriminant 0 = 0 :=
      ModularForm.discriminant_isZeroAtImInfty.cuspFunction_apply_zero one_pos
    simp [PowerSeries.coeff_coe, qExpansion_coeff, hzero]

/-- The selected actual coefficient makes the scalar parametrization injective. -/
theorem discriminantFamilyMap_injective : Function.Injective discriminantFamilyMap := by
  intro c d hcd
  have h := congrArg (fun F : ℍ → Unit → ℂ ↦
    (laurentQExpansion 1 (shiftedGauge 1 (fun _ : Unit ↦ 0) F ())).coeff 1) hcd
  simpa only [discriminantFamilyMap_coefficient_one] using h

/-- The Unit-coordinate family has complex dimension one. -/
theorem finrank_discriminantFamily : Module.finrank ℂ discriminantFamily = 1 := by
  rw [discriminantFamily, LinearMap.finrank_range_of_inj discriminantFamilyMap_injective]
  simp

/-- Exact scalar coordinates on the actual embedded line. -/
def discriminantFamilyEquiv : ℂ ≃ₗ[ℂ] discriminantFamily :=
  LinearEquiv.ofInjective discriminantFamilyMap discriminantFamilyMap_injective

/-- The canonical basis is the original discriminant, with the producer's finrank index. -/
def discriminantFamilyBasis : Basis (Fin (Module.finrank ℂ discriminantFamily)) ℂ
    discriminantFamily :=
  ((Basis.singleton (Fin 1) ℂ).map discriminantFamilyEquiv).reindex
    (finCongr finrank_discriminantFamily.symm)

/-- Every canonical basis entry is the scalar-one actual discriminant. -/
theorem discriminantFamilyBasis_apply (j : Fin (Module.finrank ℂ discriminantFamily)) :
    (discriminantFamilyBasis j : ℍ → Unit → ℂ) = discriminantFamilyMap 1 := by
  simp only [discriminantFamilyBasis, Basis.reindex_apply, Basis.map_apply,
    Basis.singleton_apply]
  rfl

/-- The one selected coordinate is the actual exponent-one coefficient. -/
def discriminantFamilyPositions : Fin (Module.finrank ℂ discriminantFamily) → Unit × ℤ :=
  fun _ ↦ ((), 1)

/-- The original producer's selected coefficient minor is exactly the identity. -/
theorem discriminantFamily_matrix_eq_one :
    familyCoefficientMatrix 1 (fun _ : Unit ↦ 0)
      discriminantFamilyBasis discriminantFamilyPositions = 1 := by
  ext i j
  have hij : i = j := by
    have h : Module.finrank ℂ discriminantFamily = 1 := finrank_discriminantFamily
    have hi : i.val = 0 := by have := i.isLt; omega
    have hj : j.val = 0 := by have := j.isLt; omega
    exact Fin.ext (hi.trans hj.symm)
  subst j
  simp only [familyCoefficientMatrix_apply, familyCoefficient_eq, discriminantFamilyPositions,
    discriminantFamilyBasis_apply, discriminantFamilyMap_coefficient_one,
    Matrix.one_apply_eq]

/-- The actual canonical discriminant line is reconstructed by the existing inverse formula. -/
theorem discriminantFamily_reconstruct (F : discriminantFamily) :
    reconstructFamilyMember 1 (fun _ : Unit ↦ 0) discriminantFamilyBasis
      discriminantFamilyPositions
      (fun j ↦ familyCoefficient 1 (fun _ : Unit ↦ 0) F
        (discriminantFamilyPositions j).1 (discriminantFamilyPositions j).2) = F := by
  apply reconstructFamilyMember_selectedCoefficients discriminantFiniteCoefficientFamily
  intro F G hFG
  rcases F with ⟨F, c, rfl⟩
  rcases G with ⟨G, d, rfl⟩
  have hj : 0 < Module.finrank ℂ discriminantFamily := by
    rw [finrank_discriminantFamily]
    exact zero_lt_one
  have h := congrFun hFG ⟨0, hj⟩
  have hcd : c = d := by
    simpa only [LinearMap.pi_apply, familyCoefficientLinearMap_apply, familyCoefficient_eq,
      discriminantFamilyPositions,
      discriminantFamilyMap_coefficient_one] using h
  subst d
  rfl

/-- The complete two-entry window is realizable exactly when its constant entry is zero. -/
theorem discriminantFamily_window_mem_range_iff
    (v : finiteCoefficientWindow Unit 0 1 → ℂ) :
    v ∈ Set.range
      (familyCoefficientWindowLinearMap discriminantFiniteCoefficientFamily 0 1) ↔
      v ⟨((), 0), by constructor <;> norm_num⟩ = 0 := by
  constructor
  · rintro ⟨F, rfl⟩
    rw [familyCoefficientWindowLinearMap_apply]
    exact discriminantFamily_coefficient_nonpos F 0 le_rfl
  · intro hv
    let c := v ⟨((), 1), by constructor <;> norm_num⟩
    refine ⟨discriminantFamilyMember c, ?_⟩
    funext k
    rw [familyCoefficientWindowLinearMap_apply]
    rcases k with ⟨⟨i, n⟩, hn⟩
    rcases i with ⟨⟩
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · exact (discriminantFamily_coefficient_nonpos _ 0 le_rfl).trans hv.symm
    · rw [familyCoefficient_eq]
      change (laurentQExpansion 1
        (shiftedGauge 1 (fun _ : Unit ↦ 0) (discriminantFamilyMap c) ())).coeff 1 = c
      exact discriminantFamilyMap_coefficient_one c

/-- The constant-only window cannot distinguish distinct functions in the actual line. -/
theorem discriminantFamily_constant_window_not_injective :
    ¬ Function.Injective
      (familyCoefficientWindowLinearMap discriminantFiniteCoefficientFamily 0 0) := by
  intro hi
  have heq :
      familyCoefficientWindowLinearMap discriminantFiniteCoefficientFamily 0 0
        (discriminantFamilyMember 0) =
      familyCoefficientWindowLinearMap discriminantFiniteCoefficientFamily 0 0
        (discriminantFamilyMember 1) := by
    funext k
    simp only [familyCoefficientWindowLinearMap_apply]
    change familyCoefficient 1 (fun _ : Unit ↦ 0)
        (discriminantFamilyMember 0) k.val.1 k.val.2 =
      familyCoefficient 1 (fun _ : Unit ↦ 0)
        (discriminantFamilyMember 1) k.val.1 k.val.2
    have hk : k.val.1 = () := Subsingleton.elim _ _
    rw [hk]
    rw [discriminantFamily_coefficient_nonpos _ _ k.property.2,
      discriminantFamily_coefficient_nonpos _ _ k.property.2]
  have hm := congrArg Subtype.val (hi heq)
  exact zero_ne_one (discriminantFamilyMap_injective hm)

end TauCeti.UpperHalfPlane
