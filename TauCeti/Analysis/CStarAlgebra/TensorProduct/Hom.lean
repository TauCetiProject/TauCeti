/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.TensorProduct
import TauCeti.Analysis.CStarAlgebra.Hom

/-!
# Pointwise convergence on C⋆-tensor products

To test point-norm convergence of star homomorphisms on a completed tensor product it
suffices to test elementary tensors. This applies to any C⋆-tensor norm.
-/

public section

open Filter Topology TauCeti TauCeti.CStarTensorProduct
open scoped TensorProduct

namespace NonUnitalStarAlgHom

variable {A B D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] {N : CStarTensorNorm A B}

/-- Pointwise convergence of star homomorphisms on elementary tensors implies pointwise
convergence on the entire C⋆-tensor product. -/
theorem tendsto_of_tmul {ι : Type*} {l : Filter ι} {f : ι → CStarTensorProduct N →⋆ₙₐ[ℂ] D}
    {g : CStarTensorProduct N →⋆ₙₐ[ℂ] D}
    (h : ∀ a b, Tendsto (fun i ↦ f i (of N (a ⊗ₜ b))) l (𝓝 (g (of N (a ⊗ₜ b)))))
    (x : CStarTensorProduct N) : Tendsto (fun i ↦ f i x) l (𝓝 (g x)) := by
  refine tendsto_of_dense_adjoin
    (s := Set.range fun p : A × B ↦ of N (p.1 ⊗ₜ p.2)) ?_ ?_ x
  · rw [dense_iff_closure_eq, ← NonUnitalStarSubalgebra.coe_topologicalClosure,
      topologicalClosure_adjoin_tmul]
    simp
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact h a b

end NonUnitalStarAlgHom
