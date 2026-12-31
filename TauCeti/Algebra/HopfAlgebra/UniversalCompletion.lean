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
cancellation spans. When the antipode is involutive, it extends to an isometric star
anti-automorphism of the universal completion (`universalAntipode`).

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

section Antipode

open MulOpposite
open scoped _root_.CStarAlgebra

variable (hS : Function.Involutive (HopfAlgebra.antipode ℂ : A → A))

local notation "ι" => UniversalCompletion.of hA

/-- The extension into the opposite algebra, before identifying its inverse. -/
private def antipodeHom : U →⋆ₐ[ℂ] Uᵐᵒᵖ :=
  extend hA
    { (AlgHom.op (ι).toAlgHom).comp (HopfAlgebra.antipodeAlgHomOp ℂ A) with
      map_star' := fun a => by
        simp [AlgHom.op_apply_apply, HopfAlgebra.antipode_star_iff_involutive.mpr hS,
          map_star, op_star] }

private theorem antipodeHom_of (a : A) :
    antipodeHom hA hS (ι a) = op (ι (HopfAlgebra.antipode ℂ a)) := by
  rw [antipodeHom, extend_of]
  rfl

private theorem antipodeHom_involutive :
    Function.Involutive (unop ∘ antipodeHom hA hS) := by
  have hc := continuous_unop.comp (map_continuous (antipodeHom hA hS))
  intro x
  refine (denseRange_of hA).induction_on x (isClosed_eq (hc.comp hc) continuous_id) ?_
  intro a
  simp only [Function.comp_apply, antipodeHom_of, unop_op, hS a]

/-- The bounded antipode of the universal completion in the Kac case. As a star algebra
equivalence onto the opposite C*-algebra it is isometric by `StarAlgEquiv.norm_map`. -/
def universalAntipode : U ≃⋆ₐ[ℂ] Uᵐᵒᵖ :=
  { antipodeHom hA hS with
    invFun := fun x => (antipodeHom hA hS x.unop).unop
    left_inv := antipodeHom_involutive hA hS
    right_inv := fun x => unop_injective (antipodeHom_involutive hA hS x.unop) }

/-- The completed antipode agrees with the algebraic antipode on the core. -/
@[simp]
theorem universalAntipode_of (a : A) :
    universalAntipode hA hS (ι a) = op (ι (HopfAlgebra.antipode ℂ a)) :=
  antipodeHom_of hA hS a

/-- Forgetting the opposite, the completed antipode is an involution. -/
theorem universalAntipode_involutive :
    Function.Involutive (unop ∘ universalAntipode hA hS) :=
  antipodeHom_involutive hA hS

/-- The antipode takes the image of an element back to the opposite of that element. -/
@[simp]
theorem universalAntipode_unop_universalAntipode (x : U) :
    universalAntipode hA hS (universalAntipode hA hS x).unop = op x :=
  unop_injective (universalAntipode_involutive hA hS x)

/-- The inverse anti-isomorphism uses the same antipode. -/
@[simp]
theorem universalAntipode_symm_apply (x : Uᵐᵒᵖ) :
    (universalAntipode hA hS).symm x = (universalAntipode hA hS x.unop).unop := (rfl)

/-- The extended counit is invariant under the completed antipode. -/
@[simp]
theorem universalCounit_unop_universalAntipode (x : U) :
    universalCounit hA (universalAntipode hA hS x).unop = universalCounit hA x := by
  have hc := map_continuous (universalCounit hA)
  have hs := continuous_unop.comp (map_continuous (universalAntipode hA hS))
  refine (denseRange_of hA).induction_on x (isClosed_eq (hc.comp hs) hc) ?_
  intro a
  simp

end Antipode

end TauCeti.CStarAlgebra.UniversalCompletion
