/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear
public import TauCeti.Analysis.CStarAlgebra.MinTensor.CompletelyPositive
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.Matrix

/-!
# Nuclear C*-algebras are exact

Tensoring a closed-ideal sequence with a full matrix algebra preserves exactness entrywise.
The completely positive factorizations of the identity on a nuclear C*-algebra through matrix
algebras still converge pointwise in norm after tensoring with a C*-algebra. They therefore
approximate each element of the kernel of the tensored quotient map by elements of the closed
image of the tensored inclusion.
-/

public section

noncomputable section

open Filter
open scoped CStarAlgebra ComplexOrder Topology

universe w

namespace TauCeti.CStarAlgebra

open CompletelyPositiveMap MinTensorProduct TwoSidedIdeal.Quotient

/-- A possibly nonunital nuclear C*-algebra is exact. -/
theorem IsNuclear.isExact {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [IsNuclear A] : IsExact.{w} A := by
  classical
  obtain ⟨n, α, β, hα, hβ, ht⟩ := (IsNuclear.isNuclearContraction_id (A := A)).exists_tendsto
  refine isExact_iff.2 fun B _ J _ x hx ↦ ?_
  have hlim : Tendsto (fun i ↦ rTensorCP B ((β i).comp (α i)) x) atTop (𝓝 x) :=
    tendsto_rTensorCP_apply_of_contracting
      (fun i a ↦ by simpa [comp_apply] using (hβ i _).trans (hα i a))
      (by simpa using ht) x
  refine (NonUnitalStarAlgHom.isClosed_setRange _).mem_of_tendsto hlim
    (Eventually.of_forall fun i ↦ ?_)
  let M := CStarMatrix (Fin (n i)) (Fin (n i)) ℂ
  have hker : map (.id ℂ M) (mkStarAlgHom J) (rTensorCP B (α i) x) = 0 := by
    rw [map_rTensorCP_apply, hx, map_zero]
  obtain ⟨z, hz⟩ := (IsExact.exact_map (A := M) B J _).1 hker
  refine ⟨rTensorCP J (β i) z, ?_⟩
  rw [map_rTensorCP_apply, hz, rTensorCP_comp, ContinuousLinearMap.comp_apply]

end TauCeti.CStarAlgebra
