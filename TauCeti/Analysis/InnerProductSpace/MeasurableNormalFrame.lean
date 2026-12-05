/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# Measurable orthonormal frames perpendicular to a normal

For a measurable vector field, reflect a fixed orthonormal basis so that its first vector
lands on the given vector wherever it has norm one. The reflected basis is measurable
componentwise, and its remaining vectors span the perpendicular hyperplane.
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

private theorem measurable_reflectedNormalBasis_apply (b : OrthonormalBasis (Fin (k + 1)) ℝ E)
    {ν : X → E} (hν : Measurable ν) (i : Fin (k + 1)) :
    Measurable (fun x ↦ reflectedNormalBasis b (ν x) i) := by
  simp only [reflectedNormalBasis, OrthonormalBasis.map_apply,
    reflection_orthogonal_singleton_apply_div_norm_sq]
  fun_prop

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
  exact ⟨fun x ↦ reflectedNormalBasis b₀ (ν x), measurable_reflectedNormalBasis_apply b₀ hν,
    fun _ hx ↦ reflectedNormalBasis_head b₀ hx⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem span_succ_eq_orthogonal (b : OrthonormalBasis (Fin (k + 1)) ℝ E) :
    Submodule.span ℝ (range (fun i : Fin k ↦ b i.succ)) = (ℝ ∙ b 0)ᗮ := by
  have hhead : b.toBasis.repr (b 0) 0 ≠ 0 := by simp
  have htail (i : Fin k) : (ℝ ∙ b 0)ᗮ.starProjection (b i.succ) = b i.succ :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.mem_orthogonal_singleton_iff_inner_left.2
      (b.orthonormal.2 (Fin.succ_ne_zero i)))
  simpa only [OrthonormalBasis.coe_toBasis, htail] using
    Submodule.span_range_starProjection_orthogonal_basis_succ b.toBasis hhead

/-- A measurable unit normal determines a measurable orthonormal frame of its perpendicular
hyperplane. The frame is defined everywhere and the span assertion holds at every point
where the specified normal has norm one. -/
theorem exists_measurable_orthonormalFrame_orthogonal (hE : finrank ℝ E = k + 1)
    {ν : X → E} (hν : Measurable ν) :
    ∃ τ : X → Fin k → E, Measurable τ ∧ (∀ x, Orthonormal ℝ (τ x)) ∧
      ∀ x, ‖ν x‖ = 1 → Submodule.span ℝ (range (τ x)) = (ℝ ∙ ν x)ᗮ := by
  obtain ⟨b, hb, hhead⟩ := exists_measurable_orthonormalBasis_with_head hE hν
  exact ⟨fun x i ↦ b x i.succ, measurable_pi_iff.mpr fun i ↦ hb i.succ,
    fun x ↦ (b x).orthonormal.comp _ (Fin.succ_injective k), fun x hx ↦
      (span_succ_eq_orthogonal (b x)).trans (by rw [hhead x hx])⟩

/-- Measurable normal frames can be given measurable integer signs that orient the frame
with the normal first, including the case of an empty tangent frame. -/
theorem exists_measurable_signed_orthonormalFrame_orthogonal
    (o : Orientation ℝ E (Fin (k + 1))) [Fact (finrank ℝ E = k + 1)]
    {ν : X → E} (hν : Measurable ν) :
    ∃ (θ : X → ℤ) (τ : X → Fin k → E), Measurable θ ∧ Measurable τ ∧
      (∀ x, θ x = 1 ∨ θ x = -1) ∧ (∀ x, Orthonormal ℝ (τ x)) ∧
      ∀ x, ‖ν x‖ = 1 →
        Submodule.span ℝ (range (τ x)) = (ℝ ∙ ν x)ᗮ ∧
        ∀ v, (θ x : ℝ) * o.volumeForm (Fin.cons v (τ x)) = ⟪v, ν x⟫_ℝ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos
    ((Fact.out : finrank ℝ E = k + 1) ▸ k.succ_pos)
  obtain ⟨b, hb, hhead⟩ := exists_measurable_orthonormalBasis_with_head
    (Fact.out : finrank ℝ E = k + 1) hν
  let τ : X → Fin k → E := fun x i ↦ b x i.succ
  let d : X → ℝ := fun x ↦ o.volumeForm (b x)
  have hd : Measurable d := by
    rw [show d = o.volumeFormL ∘ fun x ↦ (b x : Fin (k + 1) → E) from
      funext fun x ↦ (o.volumeFormL_apply (b x)).symm]
    exact o.volumeFormL.coe_continuous.measurable.comp (measurable_pi_iff.mpr hb)
  let θ : X → ℤ := fun x ↦ if 0 ≤ d x then 1 else -1
  have hθ : Measurable θ :=
    measurable_const.ite (isClosed_Ici.measurableSet.preimage hd) measurable_const
  refine ⟨θ, τ, hθ, measurable_pi_iff.mpr fun i ↦ hb i.succ, fun x ↦ ?_,
    fun x ↦ (b x).orthonormal.comp _ (Fin.succ_injective k), fun x hx ↦ ?_⟩
  · by_cases h : 0 ≤ d x <;> simp [θ, h]
  · refine ⟨(span_succ_eq_orthogonal (b x)).trans (by rw [hhead x hx]), fun v ↦ ?_⟩
    have habs : |d x| = 1 := o.abs_volumeForm_apply_of_orthonormal (b x)
    have hsign : (θ x : ℝ) * d x = 1 := by
      by_cases h : 0 ≤ d x
      · simpa [θ, h, abs_of_nonneg h] using habs
      · simpa [θ, h, abs_of_neg (lt_of_not_ge h)] using habs
    have hcons : Fin.cons v (τ x) =
        Matrix.vecCons v ((0 : Fin (k + 1)).removeNth (b x).toBasis) := by
      ext i
      exact Fin.cases rfl (fun j ↦ by simp [τ, Fin.tail]) i
    rw [hcons, o.volumeForm.map_vecCons_removeNth_basis (b x).toBasis v 0,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      real_inner_comm v ((b x) 0), hhead x hx]
    simp only [Fin.val_zero, pow_zero, one_mul, smul_eq_mul, OrthonormalBasis.coe_toBasis]
    change (θ x : ℝ) * (⟪v, ν x⟫_ℝ * d x) = ⟪v, ν x⟫_ℝ
    rw [mul_left_comm, hsign, mul_one]

end TauCeti
