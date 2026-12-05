/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polar.Basic
public import TauCeti.Analysis.Convex.FenchelMoreau
public import Mathlib.Analysis.LocallyConvex.WeakSpace

/-!
# The one-sided bipolar theorem

The bipolar for a real bilinear pairing representing the continuous dual is the closed convex
hull after adjoining zero. This is the one-sided version of the bipolar theorem: no absolute
value occurs in the polar inequality. In particular, no symmetry of the original set is needed.

`convexPolar_flip_convexPolar` treats a locally convex space paired with any vector space that
represents its continuous linear functionals. The Hilbert-space specialization is
`convexPolar_innerₗ_convexPolar_innerₗ`. The fixed points of the bipolar operation are exactly
the closed convex sets containing zero.

Adjoining zero matters even for nonempty closed convex sets. The result also holds for the
empty set, whose bipolar is the singleton consisting of zero in a Hausdorff space.

## References

* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed.,
  Springer, 2006, Theorem 4.1.5, p. 67.
-/

public section

open Set

namespace TauCeti

section DualPairing

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [AddCommMonoid F] [Module ℝ F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}

/-- A point outside the closed convex hull of a set together with zero is strictly separated
by an element of its one-sided polar, if the pairing represents the continuous dual. -/
theorem exists_mem_convexPolar_lt
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x) {C : Set E} {x : E}
    (hx : x ∉ closure (convexHull ℝ (insert 0 C))) :
    ∃ y ∈ convexPolar B C, 1 < B x y := by
  obtain ⟨ℓ, r, hr, hrx⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (insert 0 C)).closure isClosed_closure hx
  have hrpos : 0 < r := by
    simpa using hr 0 (subset_closure (subset_convexHull ℝ _ (mem_insert 0 C)))
  obtain ⟨y, hy⟩ := hB ℓ
  refine ⟨r⁻¹ • y, ?_, ?_⟩
  · apply mem_convexPolar.mpr
    intro c hc
    have hcr := (hr c (subset_closure (subset_convexHull ℝ _ (mem_insert_of_mem 0 hc)))).le
    simpa only [map_smul, smul_eq_mul, hy, ← div_eq_inv_mul] using
      (div_le_one hrpos).2 hcr
  · simpa only [map_smul, smul_eq_mul, hy, ← div_eq_inv_mul] using
      (one_lt_div hrpos).2 hrx

/-- **The one-sided bipolar theorem.** For a continuous pairing representing the continuous
dual of a real locally convex space, the bipolar is the closed convex hull with zero adjoined.
No closedness, convexity, nonemptiness or symmetry of `C` is assumed. -/
theorem convexPolar_flip_convexPolar
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x)
    (hBc : ∀ y, Continuous fun x ↦ B x y) (C : Set E) :
    convexPolar B.flip (convexPolar B C) = closure (convexHull ℝ (insert 0 C)) := by
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · by_contra h
    obtain ⟨y, hy, hxy⟩ := exists_mem_convexPolar_lt hB h
    exact hxy.not_ge (mem_convexPolar.mp hx y hy)
  · refine closure_minimal (convexHull_min ?_ (convex_convexPolar B.flip _))
      (isClosed_convexPolar B.flip hBc _)
    rintro x (rfl | hx)
    · simp
    · exact mem_convexPolar.mpr fun y hy ↦ mem_convexPolar.mp hy x hx

/-- A set is fixed by the one-sided bipolar precisely when it is closed, convex and contains
zero. This characterization does not require the set to be nonempty as a separate hypothesis. -/
theorem convexPolar_flip_convexPolar_eq_self_iff
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x)
    (hBc : ∀ y, Continuous fun x ↦ B x y) (C : Set E) :
    convexPolar B.flip (convexPolar B C) = C ↔ IsClosed C ∧ Convex ℝ C ∧ 0 ∈ C := by
  constructor
  · intro h
    rw [← h]
    exact ⟨isClosed_convexPolar B.flip hBc _, convex_convexPolar B.flip _,
      zero_mem_convexPolar B.flip _⟩
  · rintro ⟨hc, hv, hz⟩
    rw [convexPolar_flip_convexPolar hB hBc, insert_eq_of_mem hz, hv.convexHull_eq,
      hc.closure_eq]

end DualPairing

section Evaluation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- The one-sided bipolar theorem for a real locally convex space paired with its continuous
dual, with closure in the original topology. -/
theorem convexPolar_topDualPairing_convexPolar_flip (C : Set E) :
    convexPolar (topDualPairing ℝ E)
      (convexPolar (topDualPairing ℝ E).flip C) = closure (convexHull ℝ (insert 0 C)) := by
  simpa only [LinearMap.flip_flip] using
    convexPolar_flip_convexPolar (B := (topDualPairing ℝ E).flip)
    (fun ℓ ↦ ⟨ℓ, fun x ↦ by simp only [LinearMap.flip_apply, topDualPairing_apply]⟩)
    (fun ℓ ↦ ℓ.continuous) C

/-- The one-sided bipolar theorem with closure in the weak topology, expressed using the
canonical linear equivalence from the original space to its weak-topology synonym. -/
theorem toWeakSpace_convexPolar_topDualPairing_convexPolar_flip (C : Set E) :
    (toWeakSpace ℝ E) '' convexPolar (topDualPairing ℝ E)
      (convexPolar (topDualPairing ℝ E).flip C) =
      closure (convexHull ℝ ((toWeakSpace ℝ E) '' insert 0 C)) := by
  rw [convexPolar_topDualPairing_convexPolar_flip,
    (convex_convexHull ℝ _).toWeakSpace_closure ℝ]
  exact congrArg closure ((toWeakSpace ℝ E).toLinearMap.image_convexHull _)

end Evaluation

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **The one-sided bipolar theorem in a real Hilbert space.** The bipolar of any set is its
closed convex hull after adjoining zero. -/
theorem convexPolar_innerₗ_convexPolar_innerₗ (C : Set H) :
    convexPolar (innerₗ H) (convexPolar (innerₗ H) C) =
      closure (convexHull ℝ (insert 0 C)) := by
  simpa only [flip_innerₗ] using
    convexPolar_flip_convexPolar exists_innerₗ_eq continuous_innerₗ_apply_left C

end Hilbert

end TauCeti
