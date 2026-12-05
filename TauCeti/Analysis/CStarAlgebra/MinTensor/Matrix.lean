/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.Tensor
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Product

/-!
# Minimal tensor products with full matrix algebras

The algebraic identification `M_n(ℂ) ⊗[ℂ] A ≃ M_n(A)` extends to the minimal tensor
product. Under this identification, a star homomorphism on the right factor acts entrywise.
-/

public section

noncomputable section

open TensorProduct
open scoped ComplexOrder

namespace TauCeti.MinTensorProduct

open CStarTensorProduct

variable (n : Type*) [Fintype n] [DecidableEq n]
variable (A : Type*) [NonUnitalCStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]

/-- The minimal tensor product `M_n(ℂ) ⊗min A` is naturally isomorphic to `M_n(A)`. -/
def cstarMatrixEquiv : MinTensorProduct (CStarMatrix n n ℂ) A ≃⋆ₐ[ℂ] CStarMatrix n n A :=
  let f := (cstarMatrixTensorEquiv n A).toNonUnitalStarAlgHom
  have hn : ∀ x, ‖f x‖ = minCStarTensorNorm (CStarMatrix n n ℂ) A x :=
    fun x ↦ by
      rw [minCStarTensorNorm_apply, minTensorNorm_eq_norm_of_bijective (Φ := f)
        (cstarMatrixTensorEquiv n A).bijective]
  .ofBijective (extend f fun x ↦ (hn x).le)
    ⟨extend_injective f hn,
      extend_surjective f _ (cstarMatrixTensorEquiv n A).surjective.denseRange⟩

variable {n A}

/-- The completed matrix identification agrees with the algebraic identification. -/
@[simp]
theorem cstarMatrixEquiv_of (x : CStarMatrix n n ℂ ⊗[ℂ] A) :
    cstarMatrixEquiv n A (of (minCStarTensorNorm (CStarMatrix n n ℂ) A) x) =
      cstarMatrixTensorEquiv n A x := by
  exact extend_of (cstarMatrixTensorEquiv n A).toNonUnitalStarAlgHom _ x

/-- A map on the right factor acts entrywise on the corresponding matrices. -/
theorem cstarMatrixEquiv_map {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : A →⋆ₙₐ[ℂ] B)
    (x : MinTensorProduct (CStarMatrix n n ℂ) A) :
    cstarMatrixEquiv n B (map (NonUnitalStarAlgHom.id ℂ (CStarMatrix n n ℂ)) f x) =
      CStarMatrix.mapₙₐ f (cstarMatrixEquiv n A x) := by
  let left := (cstarMatrixEquiv n B).toNonUnitalStarAlgHom.comp (map (.id ℂ _) f)
  let right := (CStarMatrix.mapₙₐ f).comp (cstarMatrixEquiv n A).toNonUnitalStarAlgHom
  have h : left = right := by
    apply starAlgHom_ext
    intro m a
    ext i j
    simp only [left, right, NonUnitalStarAlgHom.comp_apply, map_of_tmul,
      StarAlgEquiv.toNonUnitalStarAlgHom_apply, cstarMatrixEquiv_of, CStarMatrix.mapₙₐ_apply,
      CStarMatrix.mapₗ_apply, CStarMatrix.map_apply, LinearMap.coe_ofClass,
      NonUnitalStarAlgHom.coe_id, id_eq, cstarMatrixTensorEquiv_apply_tmul, map_smul]
  simpa only [left, right, NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply]
    using DFunLike.congr_fun h x

end TauCeti.MinTensorProduct
