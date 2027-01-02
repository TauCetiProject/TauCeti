/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Basic
import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.TmulLeft

/-!
# Countable generation of interior tensor products

The interior tensor product `E ⊗_B F` of two countably generated Hilbert C⋆-modules is countably
generated, by the tensors of the generators.

## Main statements

* `CStarModule.IsCountablyGenerated.interiorTensorProduct`: countable generation of `E ⊗_B F`.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
-/

public section

open MulOpposite TensorProduct TauCeti TauCeti.InteriorTensorProduct

namespace CStarModule

variable {A B E F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F}

open TauCeti.InteriorTensor

/-- The interior tensor product of two countably generated modules is countably generated, by the
tensors of the generators. -/
theorem IsCountablyGenerated.interiorTensorProduct (hE : IsCountablyGenerated Bᵐᵒᵖ E)
    (hF : IsCountablyGenerated A F) : IsCountablyGenerated A (InteriorTensorProduct E φ) := by
  obtain ⟨s, hs, hsd⟩ := isCountablyGenerated_iff.1 hE
  refine hF.of_denseRange_tensorProduct (denseRange_ofTensor E φ)
    (fun y ↦ (tmulRight E φ y).continuous.congr fun _ ↦ by simp)
    (fun x ↦ (tmulLeft φ x).continuous.congr fun _ ↦ by simp)
    (fun x a y ↦ by simp) hs hsd ?_
  rintro _ ⟨b, x, hx, rfl⟩ y
  exact ⟨x, hx, φ (unop b) y, by simpa using op_smul_tmul (φ := φ) (unop b) x y⟩

end CStarModule
