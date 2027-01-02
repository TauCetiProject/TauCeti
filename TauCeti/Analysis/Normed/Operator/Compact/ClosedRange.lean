/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Algebra.Module.FiniteDimension.CompactNhds

/-!
# Closed range of a compact operator

For a compact operator into a Banach space, closed range is equivalent to finite rank.
In particular, a compact operator of infinite rank between Hilbert spaces cannot have
a bounded generalized inverse.

See H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems* (1996),
Proposition 2.7, and R. Kress, *Linear Integral Equations*, 3rd ed., Theorem 15.4.
-/

open Set Metric

/-- A compact operator into a complete normed space has closed range exactly when its
range is finite-dimensional. The source need not be complete. -/
public theorem IsCompactOperator.isClosed_range_iff_finiteDimensional
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {K : E →L[𝕜] F} (hK : IsCompactOperator K) :
    IsClosed (Set.range K) ↔ FiniteDimensional 𝕜 K.range := by
  refine ⟨fun hclosed ↦ ?_, fun _ ↦ K.range.isClosed_of_finiteDimensional⟩
  have : CompleteSpace K.range := hclosed.completeSpace_coe
  let T := K.toLinearMap.rangeRestrict
  have hT : IsCompactOperator T :=
    hK.codRestrict (V := K.range) (fun x ↦ K.mem_range_self x) hclosed
  -- Baire's theorem gives a compact neighbourhood in the range.
  have hcover : ⋃ n : ℕ, closure (T '' ball 0 n) = univ := by
    refine eq_univ_of_univ_subset ?_
    calc
      univ = ⋃ n : ℕ, T '' ball 0 n := by
        rw [← image_iUnion, iUnion_ball_nat, image_univ,
          K.toLinearMap.surjective_rangeRestrict.range_eq]
      _ ⊆ _ := iUnion_mono fun _ ↦ subset_closure
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_closure) hcover
  exact (hT.isCompact_closure_image_ball n).finiteDimensional_of_mem_nhds 𝕜
    (mem_interior_iff_mem_nhds.mp hx)
