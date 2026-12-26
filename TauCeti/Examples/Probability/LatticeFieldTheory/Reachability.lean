/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.Reachability.Structure

/-!
# Examples: fields reachable from trivial spins

For the class `{δ₀}` the spins vanish, so the block second moment of every lattice field is `0`, and
by the convention `0⁻¹ = 0` for the normalisation the rescaled fields vanish. A field is therefore
reachable from `{δ₀}` exactly when it is a random field on a probability space that vanishes almost
surely at every test function. This is why results about reachable fields, such as the
normalisation `ReachabilityScheme.integral_field_indicator_sq`, exclude `δ₀`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.LatticeFieldTheory
open scoped CompactlySupported

variable {d : ℕ}

namespace TauCeti.LatticeFieldTheory.ReachabilityScheme

/-- The rescaled fields of a scheme with trivial spins vanish. -/
theorem field_eq_zero_of_dirac (S : ReachabilityScheme d {Measure.dirac 0}) (n k : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : (Fin d → ℤ) → ℝ) : S.field n k f ω = 0 := by
  have hρ : S.ρ n = Measure.dirac 0 := S.mem n
  have := S.isProbabilityMeasure_ρ n
  have hadm : IsAdmissible (S.ρ n) := by simpa only [hρ] using isAdmissible_dirac 0
  have h := (blockSecondMoment_eq_zero_iff (S.L n) (hadm.partitionFunction_ne_top _)
    fun x _ ↦ S.memLp_two_eval n k x).mpr hρ
  rw [field, h, rescaledField_zero_normalization]

/-- A scheme with trivial spins, at the scales `n + 1` and in the boxes of radius `n + 1 + k`. -/
noncomputable def diracZero (d : ℕ) : ReachabilityScheme d {Measure.dirac 0} :=
  .ofIsAdmissible (fun _ ↦ .dirac 0) 0 (fun n ↦ n + 1) (fun n k ↦ n + 1 + k) (fun _ ↦ rfl)
    (fun _ ↦ inferInstance) (fun _ ↦ isAdmissible_dirac 0) (fun _ ↦ le_rfl) (fun n ↦ by simp)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) (fun n k ↦ by push_cast; simp)
    fun n ↦ tendsto_atTop_mono (fun k ↦ Nat.le_add_left k (n + 1)) tendsto_id

end TauCeti.LatticeFieldTheory.ReachabilityScheme

/-- **Reachability from `{δ₀}`.** A random field is reachable from `{δ₀}` if and only if it is a
family of random variables on a probability space, each almost surely zero. -/
theorem isReachableField_dirac_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : C_c(EuclideanSpace ℝ (Fin d), ℝ) → Ω → ℝ} :
    IsReachableField {Measure.dirac 0} T P ↔
      IsProbabilityMeasure P ∧ ∀ f, Measurable (T f) ∧ T f =ᵐ[P] 0 := by
  constructor
  · intro h
    have := h.isProbabilityMeasure
    refine ⟨this, fun f ↦ ?_⟩
    have hT := h.isLinearRandomField.measurable
    refine ⟨hT f, ?_⟩
    obtain ⟨S, hS⟩ := isReachableField_iff.mp h
    have h0 := (hS.hasLimitLaw fun _ : Unit ↦ f).ae_mem_of_isClosed (K := {0}) isClosed_singleton
      fun n k ↦ .of_forall fun ω ↦ funext fun _ ↦ S.field_eq_zero_of_dirac n k f ω
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure] at h0
    have hT' : Measurable fun ω (_ : Unit) ↦ T f ω := by fun_prop
    exact (ae_of_ae_map hT'.aemeasurable h0).mono fun ω hω ↦ congrFun hω ()
  · rintro ⟨hP, hT⟩
    let S := ReachabilityScheme.diracZero d
    refine ReachabilityScheme.HasLimitField.isReachableField (S := S)
      ⟨⟨fun f ↦ (hT f).1, fun f g a b ↦ ?_⟩, fun F ↦ ?_⟩
    · filter_upwards [(hT (a • f + b • g)).2, (hT f).2, (hT g).2] with ω h₁ h₂ h₃
      simp [h₁, h₂, h₃]
    · have hlaw (n k : ℕ) : (S.fieldLaw n k fun f : F ↦ f.val : Measure (F → ℝ)) = .dirac 0 := by
        rw [ReachabilityScheme.toMeasure_fieldLaw]
        simp_rw [S.field_eq_zero_of_dirac]
        exact (Measure.map_const _ _).trans (by simp; rfl)
      have hconst (n k : ℕ) : S.fieldLaw n k (fun f : F ↦ f.val) =
          S.fieldLaw 0 0 fun f : F ↦ f.val :=
        ProbabilityMeasure.toMeasure_injective ((hlaw n k).trans (hlaw 0 0).symm)
      refine ⟨S.fieldLaw 0 0 fun f : F ↦ f.val, ReachabilityScheme.hasLimitLaw_iff.mpr
        ⟨fun _ ↦ S.fieldLaw 0 0 fun f : F ↦ f.val, fun n ↦ ?_, tendsto_const_nhds⟩, ?_⟩
      · simp only [hconst]
        exact tendsto_const_nhds
      · have h0 : (fun ω (f : F) ↦ T f ω) =ᵐ[P] fun _ ↦ 0 := by
          filter_upwards [ae_all_iff.mpr fun f : F ↦ (hT f).2] with ω hω
          exact funext hω
        rw [hlaw, Measure.map_congr h0, Measure.map_const, measure_univ, one_smul]
