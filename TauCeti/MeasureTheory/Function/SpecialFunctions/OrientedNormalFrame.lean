/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.SpecialFunctions.NormalFrame
public import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.MeasureTheory.Function.SpecialFunctions.FrameSign

/-!
# Measurable oriented frames perpendicular to a normal

A measurable normal field determines a measurable orthonormal tangent frame and integer signs
`θ = ±1` such that `θ * vol(v, τ) = ⟪v, ν⟫` wherever the normal has norm one. This includes an
empty tangent frame in dimension one. On a reduced boundary, the identity turns Gauss–Green
normal flux into the signed frame-current integrand.

The unsigned frame is selected in `TauCeti.MeasureTheory.Function.SpecialFunctions.NormalFrame`.
The signs use `TauCeti.frameSign` relative to a fixed positively oriented orthonormal basis.
The contraction identity `Orientation.volumeForm_cons_succ_orthonormalBasis` isolates the
basis-evaluation step of `TauCeti.volumeForm_cons_mfderiv_subtypeVal_boundary`.
-/

public section
noncomputable section

open InnerProductSpace Module Set
open scoped InnerProductSpace

namespace Orientation

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

/-- A measurable normal field admits a jointly selected measurable tangent frame and measurable
integer signs. Where the normal has norm one, the frame spans its perpendicular hyperplane and
the signed normal-first volume equals inner product with the normal, including an empty frame.
The volume calculation uses the basis-evaluation step of
`TauCeti.volumeForm_cons_mfderiv_subtypeVal_boundary`. -/
theorem exists_measurable_oriented_frame_orthogonal
    (o : Orientation ℝ E (Fin (k + 1))) [Fact (finrank ℝ E = k + 1)]
    {ν : X → E} (hν : Measurable ν) :
    ∃ (θ : X → ℤ) (τ : X → Fin k → E), Measurable θ ∧ Measurable τ ∧
      (∀ x, θ x = 1 ∨ θ x = -1) ∧ (∀ x, Orthonormal ℝ (τ x)) ∧
      ∀ x, ‖ν x‖ = 1 →
        Submodule.span ℝ (range (τ x)) = (ℝ ∙ ν x)ᗮ ∧
        ∀ v, (θ x : ℝ) * o.volumeForm (Fin.cons v (τ x)) = ⟪v, ν x⟫_ℝ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos
    ((Fact.out : finrank ℝ E = k + 1) ▸ k.succ_pos)
  obtain ⟨b, hb, hhead⟩ := TauCeti.exists_measurable_orthonormalBasis_with_head
    (Fact.out : finrank ℝ E = k + 1) hν
  let a := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  let θ : X → ℤ := fun x ↦ TauCeti.frameSign (b x) a
  have ha : o.volumeForm a = 1 := by
    rw [o.volumeForm_robust a (o.finOrthonormalBasis_orientation _ _)]
    simpa only [OrthonormalBasis.coe_toBasis] using a.toBasis.det_self
  have hθ : Measurable θ := (measurable_pi_iff.mpr hb).frameSign measurable_const
  refine ⟨θ, fun x i ↦ b x i.succ, hθ, measurable_pi_iff.mpr fun i ↦ hb i.succ,
    fun x ↦ (abs_eq zero_le_one).1 (TauCeti.abs_frameSign (b x) a),
    fun x ↦ (b x).orthonormal.comp _ (Fin.succ_injective k), fun x hx ↦ ?_⟩
  have hsign : (θ x : ℝ) * o.volumeForm (b x) = 1 := by
    have h := o.volumeForm.map_eq_frameSign_smul_of_mem_span (b x).orthonormal a.orthonormal
      (fun j ↦ by
        simpa only [OrthonormalBasis.coe_toBasis] using (b x).toBasis.mem_span (a j))
    simpa only [ha, zsmul_eq_mul, θ] using h.symm
  refine ⟨((b x).span_range_succ_eq_orthogonal_singleton_zero).trans
    (by rw [hhead x hx]), fun v ↦ ?_⟩
  rw [o.volumeForm_cons_succ_orthonormalBasis, hhead x hx, mul_left_comm, hsign, mul_one]

end Orientation
