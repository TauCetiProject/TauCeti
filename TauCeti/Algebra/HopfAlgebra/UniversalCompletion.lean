/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Star
public import TauCeti.Analysis.CStarAlgebra.UniversalSeminorm.Completion
public import TauCeti.Analysis.CStarAlgebra.MinTensor.TensorMap
import TauCeti.Algebra.HopfAlgebra.CStarCompletion

/-!
# Coalgebra operations on the universal C*-completion

The universal property extends the counit and coproduct of a star bialgebra with bounded
representation seminorms. The extended maps satisfy the coalgebra laws for the minimal
C*-tensor product. For a Hopf star algebra, algebraic cancellation gives norm-dense
cancellation spans.

## References

* E. Bédos, G. J. Murphy and L. Tuset, *Co-Amenability of Compact Quantum Groups*, Section 3.
-/

public noncomputable section

namespace TauCeti.CStarAlgebra.UniversalCompletion

open CStarTensorProduct (includeLeft includeRight)
open MinTensorProduct

section Bialgebra

variable {A : Type*} [Ring A] [StarRing A] [Bialgebra ℂ A] [StarModule ℂ A]
  [StarCoalgebra ℂ A] (hA : BddAbove (representationSeminorms A))

local notation "ι" => UniversalCompletion.of hA
local notation "U" => UniversalCompletion hA

/-- The counit on the universal completion is the extension of the algebraic counit. -/
def universalCounit : U →⋆ₐ[ℂ] ℂ :=
  UniversalCompletion.extend hA
    { Bialgebra.counitAlgHom ℂ A with map_star' := StarCoalgebra.counit_star }

/-- The completed counit restricts to the algebraic counit on the core. -/
@[simp]
theorem universalCounit_of (a : A) : universalCounit hA (ι a) = Coalgebra.counit a := by
  rw [universalCounit, UniversalCompletion.extend_of]
  rfl

/-- The universal C*-completion of a star bialgebra with bounded representation seminorms is
nontrivial. -/
instance : Nontrivial (UniversalCompletion hA) :=
  (universalCounit hA).toAlgHom.toRingHom.domain_nontrivial

/-- The coproduct on the universal completion, with values in the minimal tensor square. -/
def universalComul : U →⋆ₐ[ℂ] MinTensorProduct U U :=
  UniversalCompletion.extend hA
    ((tensorMap ι ι).comp
      { Bialgebra.comulAlgHom ℂ A with map_star' := StarCoalgebra.comul_star })

/-- The completed coproduct agrees with the algebraic coproduct on the core. -/
@[simp]
theorem universalComul_of (a : A) :
    universalComul hA (ι a) = tensorMap ι ι (Coalgebra.comul a) := by
  rw [universalComul, UniversalCompletion.extend_of]
  rfl

/-- The universal coproduct is coassociative for the minimal tensor associator. -/
theorem universalComul_coassoc (x : U) :
    assoc U U U (mapStarAlgHom (universalComul hA) (StarAlgHom.id ℂ U) (universalComul hA x)) =
      mapStarAlgHom (StarAlgHom.id ℂ U) (universalComul hA) (universalComul hA x) :=
  comul_coassoc_of_denseRange (denseRange_of hA) (universalComul_of hA) x

/-- Applying the counit in the first leg of the coproduct leaves the second leg. -/
theorem rTensor_universalCounit_universalComul (x : U) :
    mapStarAlgHom (universalCounit hA) (StarAlgHom.id ℂ U) (universalComul hA x) =
      includeRight (minCStarTensorNorm ℂ U) x :=
  rTensor_counit_comul_of_denseRange (denseRange_of hA) (universalComul_of hA)
    (universalCounit_of hA) x

/-- Applying the counit in the second leg of the coproduct leaves the first leg. -/
theorem lTensor_universalCounit_universalComul (x : U) :
    mapStarAlgHom (StarAlgHom.id ℂ U) (universalCounit hA) (universalComul hA x) =
      includeLeft (minCStarTensorNorm U ℂ) x :=
  lTensor_counit_comul_of_denseRange (denseRange_of hA) (universalComul_of hA)
    (universalCounit_of hA) x

end Bialgebra

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [StarCoalgebra ℂ A] (hA : BddAbove (representationSeminorms A))

local notation "U" => UniversalCompletion hA
local notation "N" => minCStarTensorNorm U U

/-- The linear span of the coproduct times the right tensor leg is norm dense. -/
theorem dense_span_universalComul_mul_includeRight :
    Dense (Submodule.span ℂ
      {z | ∃ a b, universalComul hA a * includeRight N b = z} : Set (MinTensorProduct U U)) :=
  dense_span_comul_mul_includeRight_of_denseRange (denseRange_of hA) (universalComul_of hA)

/-- The linear span of the coproduct times the left tensor leg is norm dense. -/
theorem dense_span_universalComul_mul_includeLeft :
    Dense (Submodule.span ℂ
      {z | ∃ a b, universalComul hA a * includeLeft N b = z} : Set (MinTensorProduct U U)) :=
  dense_span_comul_mul_includeLeft_of_denseRange (denseRange_of hA) (universalComul_of hA)
    HopfAlgebra.antipode_bijective

end TauCeti.CStarAlgebra.UniversalCompletion
