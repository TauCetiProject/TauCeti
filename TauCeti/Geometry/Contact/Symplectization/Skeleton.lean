/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Basic
public import TauCeti.Geometry.Symplectic.Liouville.Skeleton
import TauCeti.Geometry.Manifold.Flow.Prod
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# Escape on a symplectization

The Liouville field of the symplectization form translates the real coordinate. Forward
escape makes the skeleton empty. Every orbit meets the strip $[0,1] × M$, compact for
compact $M$, but backward escape excludes a Liouville completion when $M$ is nonempty.
-/

public section

open Filter Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Every orbit of the unit translation field meets the strip `[0, 1] × M`. -/
theorem exists_flowOf_prodVectorField_constVectorField_one_zero_mem_Icc_prod_univ (p : ℝ × M) :
    ∃ t : ℝ, flowOf (Manifold.prodVectorField (constVectorField (1 : ℝ))
      (0 : (x : M) → TangentSpace I x)) t p ∈ Icc (0 : ℝ) 1 ×ˢ univ := by
  exact ⟨-p.1, by constructor <;> simp⟩

/-- The skeleton of the symplectization is empty, since every point escapes forwards. -/
theorem liouvilleSkeleton_prodVectorField_constVectorField_one_zero :
    liouvilleSkeleton (Manifold.prodVectorField (constVectorField (1 : ℝ))
      (0 : (x : M) → TangentSpace I x)) = ∅ := by
  refine eq_empty_of_forall_notMem fun p ↦ notMem_liouvilleSkeleton_of_tendsto_atTop
    continuous_fst ?_
  simp only [fst_flowOf_prodVectorField_constVectorField_zero, smul_eq_mul, mul_one]
  exact tendsto_atTop_add_const_left _ _ tendsto_id

/-- At minimum height, backward translation contradicts the outward condition for a
nonempty Liouville domain with the symplectization primitive. -/
theorem SmoothForm.not_isLiouvilleDomain_symplectization [IsManifold I ∞ M]
    (α : SmoothForm I M ℝ 1) (σ : SmoothTwoForm (𝓘(ℝ).prod I) (ℝ × M))
    {W : Set (ℝ × M)} (hW : W.Nonempty) : ¬IsLiouvilleDomain σ α.symplectization W := by
  intro h
  have hZ : RoughForm.interior (Manifold.prodVectorField (constVectorField (1 : ℝ))
      (0 : (x : M) → TangentSpace I x)) σ.val = α.symplectization.val := by
    rw [← h.mextDeriv_eq]
    exact α.interior_mextDeriv_symplectization
  obtain ⟨p, hp, hmin⟩ := h.isCompact.exists_isMinOn hW continuous_fst.continuousOn
  obtain ⟨f, c, hf, rfl, hfc⟩ := h.exists_sublevel_of_interior_eq hZ
  have hγ := Manifold.isMIntegralCurve_prodVectorField_constVectorField_zero (I := I) (1 : ℝ) p
  simp only [smul_eq_mul, mul_one] at hγ
  have hm := (hγ.isMIntegralCurveOn univ).apply_lt_of_apply_le (f := f) (c := c)
    (a := -1) (b := 0) isOpen_univ (subset_univ _) (hf.comp hγ.continuous).continuousOn
    (fun _ _ he ↦ ⟨(hfc _ he).1.mdifferentiableAt (by simp), (hfc _ he).2⟩)
    (by simpa using (show f p ≤ c from hp)) (t := -1) ⟨le_rfl, neg_one_lt_zero⟩
  exact (add_lt_of_neg_right p.1 neg_one_lt_zero).not_ge (hmin (show
    (p.1 + -1, p.2) ∈ {x | f x ≤ c} from hm.le))

/-- For nonempty `M`, no subset of `ℝ × M` has the symplectization as its Liouville
completion with the standard primitive, for any two-form. -/
theorem SmoothForm.not_isLiouvilleCompletion_symplectization [IsManifold I ∞ M]
    [Nonempty M] (α : SmoothForm I M ℝ 1)
    (σ : SmoothTwoForm (𝓘(ℝ).prod I) (ℝ × M)) (W : Set (ℝ × M)) :
    ¬IsLiouvilleCompletion σ α.symplectization W := by
  intro h
  obtain ⟨y⟩ := ‹Nonempty M›
  obtain ⟨_, ht⟩ := h.exists_flowOf_mem
    (by rw [← h.mextDeriv_eq]; exact α.interior_mextDeriv_symplectization) (0, y)
  exact α.not_isLiouvilleDomain_symplectization σ ⟨_, ht⟩ h.toIsLiouvilleDomain

end TauCeti
