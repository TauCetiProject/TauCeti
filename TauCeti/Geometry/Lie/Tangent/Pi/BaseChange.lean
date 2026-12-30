/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Pi.BaseChange
public import TauCeti.Geometry.Lie.Tangent.Pi

/-!
# Extending scalars in the Lie algebra of a finite product of Lie groups

The Lie algebra of a finite product is the product of the Lie algebras.
This identification commutes with extension of scalars and takes the differential
of the inclusion of a factor to the inclusion of that coordinate.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.Lie

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] (A : Type*) [CommRing A] [Algebra 𝕜 A]
  {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, CompleteSpace (E i)] {H : ι → Type*} [∀ i, TopologicalSpace (H i)]
  (I : ∀ i, ModelWithCorners 𝕜 (E i) (H i))
  (G : ι → Type*) [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H i) (G i)]
  [∀ i, Group (G i)] [∀ i, LieGroup (I i) (minSmoothness 𝕜 3) (G i)]

local notation "J" => ModelWithCorners.pi I

/-- The Lie algebra of a finite product, extended from `𝕜` to `A`, is the product of
the Lie algebras of the factors extended to `A`. -/
def baseChangeGroupLieAlgebraPiEquiv :
    (A ⊗[𝕜] GroupLieAlgebra J (∀ i, G i)) ≃ₗ⁅A⁆ ∀ i, A ⊗[𝕜] GroupLieAlgebra (I i) (G i) :=
  ((groupLieAlgebraPiEquiv I G).baseChange A).trans
    (LieAlgebra.Pi.baseChangeEquiv 𝕜 A _)

@[simp]
theorem baseChangeGroupLieAlgebraPiEquiv_tmul (c : A) (X : GroupLieAlgebra J (∀ i, G i)) (i : ι) :
    baseChangeGroupLieAlgebraPiEquiv A I G (c ⊗ₜ[𝕜] X) i =
      c ⊗ₜ[𝕜] groupLieAlgebraPiEquiv I G X i := by
  rw [baseChangeGroupLieAlgebraPiEquiv, LieEquiv.trans_apply, LieEquiv.baseChange_tmul,
    LieAlgebra.Pi.baseChangeEquiv_tmul]

/-- The inverse equivalence sends a tensor supported in one coordinate to the tensor
obtained by differentiating the inclusion of that factor. -/
@[simp]
theorem baseChangeGroupLieAlgebraPiEquiv_symm_single_tmul [DecidableEq ι] (i : ι)
    (c : A) (X : GroupLieAlgebra (I i) (G i)) :
    (baseChangeGroupLieAlgebraPiEquiv A I G).symm (Pi.single i (c ⊗ₜ[𝕜] X)) =
      c ⊗ₜ[𝕜] (MonoidHom.mulSingle G i).groupLieAlgebraMap (I i) J X := by
  rw [baseChangeGroupLieAlgebraPiEquiv, LieEquiv.symm_trans, LieEquiv.trans_apply,
    LieAlgebra.Pi.baseChangeEquiv_symm_single_tmul, LieEquiv.baseChange_symm,
    LieEquiv.baseChange_tmul, groupLieAlgebraPiEquiv_symm_single]

end

end TauCeti.Lie
