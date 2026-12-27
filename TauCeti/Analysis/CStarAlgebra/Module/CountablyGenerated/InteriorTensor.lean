/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.TmulLeft
import TauCeti.Topology.Algebra.Module.Span

/-!
# Countable generation of interior tensor products

The interior tensor product `E ⊗_B F` of two countably generated Hilbert C⋆-modules is countably
generated, by the tensors of the generators.

## Main statements

* `TauCeti.InteriorTensorProduct.isCountablyGenerated`: countable generation of `E ⊗_B F`.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct CStarModule

namespace TauCeti

variable {A B E F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F}

open InteriorTensor

namespace InteriorTensorProduct

/-- The interior tensor product of two countably generated modules is countably generated, by the
tensors of the generators. -/
theorem isCountablyGenerated (hE : IsCountablyGenerated Bᵐᵒᵖ E)
    (hF : IsCountablyGenerated A F) : IsCountablyGenerated A (InteriorTensorProduct E φ) := by
  obtain ⟨s, hs, hsd⟩ := isCountablyGenerated_iff.1 hE
  obtain ⟨t, ht, htd⟩ := isCountablyGenerated_iff.1 hF
  refine isCountablyGenerated_of_topologicalClosure_eq_top
    (hs.image2 ht (tmul E φ)) (eq_top_iff.2 ?_)
  set P := (Submodule.span ℂ {z | ∃ a : A, ∃ x ∈ Set.image2 (tmul E φ) s t,
    a • x = z}).topologicalClosure
  have hPc : IsClosed (P : Set (InteriorTensorProduct E φ)) :=
    Submodule.isClosed_topologicalClosure _
  -- first `x ⊗ y ∈ P` for a generator `x` and every `y`, then for every `x`
  have h₁ (x : E) (hx : x ∈ s) (y : F) : tmul E φ x y ∈ P := by
    rw [← tmulLeft_apply]
    refine (map_continuous (tmulLeft φ x)).apply_mem_of_dense_span htd hPc ?_ y
    rintro _ ⟨a, y, hy, rfl⟩
    rw [tmulLeft_apply]
    exact Submodule.le_topologicalClosure _ <| Submodule.subset_span
      ⟨a, _, Set.mem_image2_of_mem hx hy, coeff_smul_tmul a x y⟩
  have h₂ (x : E) (y : F) : tmul E φ x y ∈ P := by
    rw [← tmulRight_apply]
    refine (tmulRight E φ y).continuous.apply_mem_of_dense_span hsd hPc ?_ x
    rintro _ ⟨b, x, hx, rfl⟩
    rw [tmulRight_apply, ← op_unop b, op_smul_tmul]
    exact h₁ x hx _
  rw [← topologicalClosure_span_range_tmul E φ]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hPc
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact h₂ x y

end InteriorTensorProduct

end TauCeti
