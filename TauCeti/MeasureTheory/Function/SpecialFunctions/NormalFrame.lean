/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.MeasureTheory.Function.SpecialFunctions.Reflection

/-!
# Measurable orthonormal frames perpendicular to a normal

A measurable vector field admits a componentwise measurable orthonormal basis whose head is
the given vector wherever it has norm one. The tail is a measurable orthonormal frame of its
perpendicular hyperplane. The companion module
`TauCeti.MeasureTheory.Function.SpecialFunctions.OrientedNormalFrame` supplies measurable signs
converting volume-form evaluation into normal flux.

The reflected-basis construction follows `OrthonormalBasis.exists_apply_eq_of_apply_eq_smul`,
fixing the index at zero and adding measurability, using Mathlib's `Submodule.reflection_sub`.
-/

public section
noncomputable section

open InnerProductSpace Module Set
open scoped InnerProductSpace

namespace TauCeti

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

private def reflectedNormalBasis (b : OrthonormalBasis (Fin (k + 1)) ℝ E) (v : E) :
    OrthonormalBasis (Fin (k + 1)) ℝ E :=
  b.map (ℝ ∙ (b 0 - v))ᗮ.reflection

omit [MeasurableSpace E] [BorelSpace E] in
private theorem reflectedNormalBasis_head (b : OrthonormalBasis (Fin (k + 1)) ℝ E)
    {v : E} (hv : ‖v‖ = 1) : reflectedNormalBasis b v 0 = v := by
  rw [reflectedNormalBasis, OrthonormalBasis.map_apply]
  exact Submodule.reflection_sub ((b.orthonormal.1 0).trans hv.symm)

/-- A measurable vector field can be extended to a componentwise measurable orthonormal
basis wherever the vector has norm one. -/
theorem exists_measurable_orthonormalBasis_with_head (hE : finrank ℝ E = k + 1)
    {ν : X → E} (hν : Measurable ν) :
    ∃ b : X → OrthonormalBasis (Fin (k + 1)) ℝ E,
      (∀ i, Measurable (fun x ↦ b x i)) ∧ ∀ x, ‖ν x‖ = 1 → b x 0 = ν x := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (hE ▸ k.succ_pos)
  let b₀ := (stdOrthonormalBasis ℝ E).reindex (finCongr hE)
  refine ⟨fun x ↦ reflectedNormalBasis b₀ (ν x), ?_, fun _ hx ↦ reflectedNormalBasis_head b₀ hx⟩
  intro i
  simpa only [reflectedNormalBasis, OrthonormalBasis.map_apply, Pi.sub_apply] using
    (measurable_const.sub hν).reflection_orthogonal_singleton_apply
      (measurable_const (a := b₀ i))

/-- A measurable unit normal determines a measurable orthonormal frame of its perpendicular
hyperplane. The frame is defined everywhere and the span assertion holds at every point
where the specified normal has norm one. -/
theorem exists_measurable_orthonormal_frame_orthogonal (hE : finrank ℝ E = k + 1)
    {ν : X → E} (hν : Measurable ν) :
    ∃ τ : X → Fin k → E, Measurable τ ∧ (∀ x, Orthonormal ℝ (τ x)) ∧
      ∀ x, ‖ν x‖ = 1 → Submodule.span ℝ (range (τ x)) = (ℝ ∙ ν x)ᗮ := by
  obtain ⟨b, hb, hhead⟩ := exists_measurable_orthonormalBasis_with_head hE hν
  exact ⟨fun x i ↦ b x i.succ, measurable_pi_iff.mpr fun i ↦ hb i.succ,
    fun x ↦ (b x).orthonormal.comp _ (Fin.succ_injective k), fun x hx ↦
      ((b x).span_range_succ_eq_orthogonal_singleton_zero).trans (by rw [hhead x hx])⟩

end TauCeti
