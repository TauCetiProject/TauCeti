/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Skeleton
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.IntegralCurve.Prod

/-!
# Escape on a symplectization

The Liouville field of the symplectization form translates the real coordinate. Forward
escape makes the skeleton empty. Every orbit meets the strip $[0,1] × M$, compact for
compact $M$, but backward escape excludes a Liouville completion when $M$ is nonempty.
See Wrapped Fukaya Categories Dictionary §1.1.
-/

public section

open Filter Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

section Translation

variable [IsManifold I 1 M] [BoundarylessManifold I M]

/-- The flow of the Liouville field of a symplectization is translation in the real factor. -/
theorem flowOf_symplectization (t : ℝ) (p : ℝ × M) :
    flowOf (Manifold.prodVectorField (constVectorField (1 : ℝ))
      (0 : (x : M) → TangentSpace I x)) t p = (p.1 + t, p.2) := by
  have hγ : IsMIntegralCurve (fun s : ℝ ↦ (p.1 + s • (1 : ℝ), p.2))
      (Manifold.prodVectorField (constVectorField (1 : ℝ)) (0 : (x : M) → TangentSpace I x)) :=
    Manifold.isMIntegralCurve_prodVectorField_iff.mpr
      ⟨by rw [constVectorField_eq]; exact isMIntegralCurve_translation 1 p.1,
        isMIntegralCurve_const rfl⟩
  simpa only [smul_eq_mul, mul_one, add_zero, Prod.mk.eta] using!
    flowOf_eq_of_isMIntegralCurve (Manifold.contMDiff_prodVectorField
      (contMDiff_constVectorField 1) (Bundle.contMDiff_zeroSection ℝ (TangentSpace I))) hγ t

/-- Every orbit meets the unit strip, even though no compact domain traps its negative end. -/
theorem exists_flowOf_symplectization_mem_strip (p : ℝ × M) :
    ∃ t : ℝ, flowOf (Manifold.prodVectorField (constVectorField (1 : ℝ))
      (0 : (x : M) → TangentSpace I x)) t p ∈ Icc (0 : ℝ) 1 ×ˢ univ := by
  exact ⟨-p.1, by rw [flowOf_symplectization]; simp⟩

/-- The skeleton of the symplectization is empty, since every point escapes forwards. -/
theorem liouvilleSkeleton_symplectization :
    liouvilleSkeleton (Manifold.prodVectorField (constVectorField (1 : ℝ))
      (0 : (x : M) → TangentSpace I x)) = ∅ := by
  refine eq_empty_of_forall_notMem fun p ↦ notMem_liouvilleSkeleton_of_tendsto_atTop
    continuous_fst ?_
  simp only [flowOf_symplectization]
  exact tendsto_atTop_add_const_left _ _ tendsto_id

end Translation

/-- A nonempty symplectization cannot be a Liouville completion with its standard primitive.
At a minimum of the real coordinate on the domain, backward invariance would give a
point with strictly smaller coordinate. -/
theorem SmoothForm.not_isLiouvilleCompletion_symplectization [IsManifold I ∞ M]
    [BoundarylessManifold I M] [Nonempty M] (α : SmoothForm I M ℝ 1)
    (σ : SmoothTwoForm (𝓘(ℝ).prod I) (ℝ × M)) (W : Set (ℝ × M)) :
    ¬IsLiouvilleCompletion σ α.symplectization W := by
  intro h
  have hZ : RoughForm.interior (Manifold.prodVectorField (constVectorField (1 : ℝ))
      (0 : (x : M) → TangentSpace I x)) σ.val = α.symplectization.val := by
    rw [← h.mextDeriv_eq]
    exact α.interior_mextDeriv_symplectization
  obtain ⟨y⟩ := ‹Nonempty M›
  obtain ⟨t, ht⟩ := h.exists_flowOf_mem hZ (0, y)
  obtain ⟨p, hp, hmin⟩ := h.isCompact.exists_isMinOn ⟨_, ht⟩ continuous_fst.continuousOn
  have hm := h.flowOf_neg_mem hZ (h.isCompleteVectorField hZ) hp zero_le_one
  rw [flowOf_symplectization] at hm
  exact (add_lt_of_neg_right p.1 (neg_lt_zero.mpr zero_lt_one)).not_ge (hmin hm)

end TauCeti
