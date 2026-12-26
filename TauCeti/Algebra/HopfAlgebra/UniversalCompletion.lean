/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Star
public import TauCeti.Analysis.CStarAlgebra.UniversalSeminorm.Completion
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Unital
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Assoc
import TauCeti.Algebra.HopfAlgebra.Cancellation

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

open TensorProduct
open scoped TensorProduct

namespace TauCeti.CStarAlgebra.UniversalCompletion

open CStarTensorProduct hiding of

section Algebra

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (hA : BddAbove (representationSeminorms A))

local notation "ι" => UniversalCompletion.of hA
local notation "U" => UniversalCompletion hA
local notation "N" => minCStarTensorNorm U U

/-- The map from the algebraic tensor square to the minimal tensor square of the completion. -/
def coreTensorMap : A ⊗[ℂ] A →⋆ₐ[ℂ] MinTensorProduct U U where
  __ := (ofStarAlgHom N).toNonUnitalStarAlgHom.comp
    (Algebra.TensorProduct.mapNonUnitalStarAlgHom (ι).toNonUnitalStarAlgHom
      (ι).toNonUnitalStarAlgHom)
  map_one' := by
    simp [Algebra.TensorProduct.one_def, Algebra.TensorProduct.mapNonUnitalStarAlgHom_tmul]
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      Algebra.TensorProduct.mapNonUnitalStarAlgHom_tmul]

/-- On elementary tensors the completed tensor map is the tensor of the core inclusions. -/
@[simp]
theorem coreTensorMap_tmul (a b : A) :
    coreTensorMap hA (a ⊗ₜ[ℂ] b) = CStarTensorProduct.of N (ι a ⊗ₜ[ℂ] ι b) := by
  simp [coreTensorMap, Algebra.TensorProduct.coe_mapNonUnitalStarAlgHom]

/-- The completed tensor map has dense range. -/
theorem denseRange_coreTensorMap : DenseRange (coreTensorMap hA) := by
  let R := LinearMap.range (coreTensorMap hA : A ⊗[ℂ] A →ₗ[ℂ] MinTensorProduct U U)
  have hd : Dense (Submodule.span ℂ (Set.range ι) : Set U) :=
    (UniversalCompletion.denseRange_of hA).mono
      Submodule.subset_span
  intro z
  exact CStarTensorProduct.apply_mem_of_forall_tmul_mem
    (minCStarTensorNorm_tmul_le (A := U) (B := U))
    (ContinuousLinearMap.id ℂ _) R.isClosed_topologicalClosure hd hd
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        exact R.le_topologicalClosure ⟨a ⊗ₜ[ℂ] b, by simp⟩) z

private theorem mapStarAlgHom_coreTensorMap {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    (φ : U →⋆ₐ[ℂ] B) (ψ : U →⋆ₐ[ℂ] C) (v : A ⊗[ℂ] A) :
    MinTensorProduct.mapStarAlgHom φ ψ (coreTensorMap hA v) =
      CStarTensorProduct.of (minCStarTensorNorm B C)
        (TensorProduct.map ((φ.comp ι).toAlgHom.toLinearMap)
          ((ψ.comp ι).toAlgHom.toLinearMap) v) := by
  rw [MinTensorProduct.mapStarAlgHom_apply]
  change MinTensorProduct.map φ.toNonUnitalStarAlgHom ψ.toNonUnitalStarAlgHom
      (ofStarAlgHom N
        (Algebra.TensorProduct.mapNonUnitalStarAlgHom (ι).toNonUnitalStarAlgHom
          (ι).toNonUnitalStarAlgHom v)) = _
  rw [ofStarAlgHom_apply, MinTensorProduct.map_of]
  simp only [Algebra.TensorProduct.coe_mapNonUnitalStarAlgHom,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rfl

private theorem assoc_of_coreTensorMap (v : (A ⊗[ℂ] A) ⊗[ℂ] A) :
    MinTensorProduct.assoc U U U
        (CStarTensorProduct.of (minCStarTensorNorm (MinTensorProduct U U) U)
          (TensorProduct.map (coreTensorMap hA).toAlgHom.toLinearMap (ι).toAlgHom.toLinearMap v)) =
      CStarTensorProduct.of (minCStarTensorNorm U (MinTensorProduct U U))
        (TensorProduct.map (ι).toAlgHom.toLinearMap (coreTensorMap hA).toAlgHom.toLinearMap
          (TensorProduct.assoc ℂ A A A v)) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul b c => simp

private theorem dense_span_of_algebraic_cancellation {s : Set (A ⊗[ℂ] A)}
    {t : Set (MinTensorProduct U U)} (hspan : Submodule.span ℂ s = ⊤)
    (hst : Set.MapsTo (coreTensorMap hA) s t) :
    Dense (Submodule.span ℂ t : Set (MinTensorProduct U U)) := by
  apply (denseRange_coreTensorMap hA).mono
  rintro _ ⟨x, rfl⟩
  have hs : Submodule.span ℂ s ≤
      (Submodule.span ℂ t).comap (coreTensorMap hA : A ⊗[ℂ] A →ₗ[ℂ] MinTensorProduct U U) :=
    Submodule.span_le.mpr fun y hy => Submodule.subset_span (hst hy)
  exact hs (by rw [hspan]; trivial)

end Algebra

section Bialgebra

variable {A : Type*} [Ring A] [StarRing A] [Bialgebra ℂ A] [StarModule ℂ A]
  [StarCoalgebra ℂ A] (hA : BddAbove (representationSeminorms A))

local notation "ι" => UniversalCompletion.of hA
local notation "U" => UniversalCompletion hA
local notation "N" => minCStarTensorNorm U U

/-- The counit on the universal completion is the extension of the algebraic counit. -/
def universalCounit : U →⋆ₐ[ℂ] ℂ :=
  UniversalCompletion.extend hA
    { Bialgebra.counitAlgHom ℂ A with map_star' := StarCoalgebra.counit_star }

/-- The completed counit restricts to the algebraic counit on the core. -/
@[simp]
theorem universalCounit_of (a : A) : universalCounit hA (ι a) = Coalgebra.counit a := by
  rw [universalCounit, UniversalCompletion.extend_of]
  rfl

/-- The coproduct on the universal completion, with values in the minimal tensor square. -/
def universalComul : U →⋆ₐ[ℂ] MinTensorProduct U U :=
  UniversalCompletion.extend hA
    ((coreTensorMap hA).comp
      { Bialgebra.comulAlgHom ℂ A with map_star' := StarCoalgebra.comul_star })

/-- The completed coproduct agrees with the algebraic coproduct on the core. -/
@[simp]
theorem universalComul_of (a : A) :
    universalComul hA (ι a) = coreTensorMap hA (Coalgebra.comul a) := by
  rw [universalComul, UniversalCompletion.extend_of]
  rfl

open MinTensorProduct in
/-- The universal coproduct is coassociative for the minimal tensor associator. -/
theorem universalComul_coassoc (x : U) :
    MinTensorProduct.assoc U U U
        (mapStarAlgHom (universalComul hA) (StarAlgHom.id ℂ U) (universalComul hA x)) =
      mapStarAlgHom (StarAlgHom.id ℂ U) (universalComul hA) (universalComul hA x) := by
  have hcomul : ((universalComul hA).comp ι).toAlgHom.toLinearMap =
      (coreTensorMap hA).toAlgHom.toLinearMap.comp (Coalgebra.comul (R := ℂ)) :=
    LinearMap.ext (universalComul_of hA)
  have hid : ((StarAlgHom.id ℂ U).comp ι).toAlgHom.toLinearMap = (ι).toAlgHom.toLinearMap :=
    LinearMap.ext fun _ => rfl
  open scoped _root_.CStarAlgebra in
  refine (denseRange_of hA).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  rw [universalComul_of, mapStarAlgHom_coreTensorMap, mapStarAlgHom_coreTensorMap, hcomul, hid,
    ← LinearMap.map_rTensor, assoc_of_coreTensorMap, Coalgebra.coassoc_apply, LinearMap.map_lTensor]

open MinTensorProduct in
/-- Applying the counit in the first leg of the coproduct leaves the second leg. -/
theorem rTensor_universalCounit_universalComul (x : U) :
    mapStarAlgHom (universalCounit hA) (StarAlgHom.id ℂ U) (universalComul hA x) =
      includeRight (minCStarTensorNorm ℂ U) x := by
  have hcounit : ((universalCounit hA).comp ι).toAlgHom.toLinearMap =
      LinearMap.id.comp (Coalgebra.counit (R := ℂ)) := LinearMap.ext (universalCounit_of hA)
  open scoped _root_.CStarAlgebra in
  refine (denseRange_of hA).induction_on x
    (isClosed_eq (by fun_prop) ((continuous_of_tmul_right
      (minCStarTensorNorm_tmul_le (A := ℂ) (B := U)) 1).congr
        fun b => (includeRight_apply b).symm)) fun a => ?_
  rw [universalComul_of, mapStarAlgHom_coreTensorMap, hcounit, ← LinearMap.map_rTensor,
    Coalgebra.rTensor_counit_comul]
  simp [includeRight_apply]

open MinTensorProduct in
/-- Applying the counit in the second leg of the coproduct leaves the first leg. -/
theorem lTensor_universalCounit_universalComul (x : U) :
    mapStarAlgHom (StarAlgHom.id ℂ U) (universalCounit hA) (universalComul hA x) =
      includeLeft (minCStarTensorNorm U ℂ) x := by
  have hcounit : ((universalCounit hA).comp ι).toAlgHom.toLinearMap =
      LinearMap.id.comp (Coalgebra.counit (R := ℂ)) := LinearMap.ext (universalCounit_of hA)
  open scoped _root_.CStarAlgebra in
  refine (denseRange_of hA).induction_on x
    (isClosed_eq (by fun_prop) ((continuous_of_tmul_left
      (minCStarTensorNorm_tmul_le (A := U) (B := ℂ)) 1).congr
        fun a => (includeLeft_apply a).symm)) fun a => ?_
  rw [universalComul_of, mapStarAlgHom_coreTensorMap, hcounit, ← LinearMap.map_lTensor,
    Coalgebra.lTensor_counit_comul]
  simp [includeLeft_apply]

end Bialgebra

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [StarCoalgebra ℂ A] (hA : BddAbove (representationSeminorms A))

local notation "ι" => UniversalCompletion.of hA
local notation "U" => UniversalCompletion hA
local notation "N" => minCStarTensorNorm U U

/-- The linear span of the coproduct times the right tensor leg is norm dense. -/
theorem dense_span_universalComul_mul_includeRight :
    Dense (Submodule.span ℂ
      {z | ∃ a b, universalComul hA a * includeRight N b = z} : Set (MinTensorProduct U U)) := by
  apply dense_span_of_algebraic_cancellation hA (HopfAlgebra.span_comul_mul_one_tmul (R := ℂ))
  rintro _ ⟨a, b, rfl⟩
  exact ⟨ι a, ι b, by simp [includeRight_apply]⟩

/-- The linear span of the coproduct times the left tensor leg is norm dense. -/
theorem dense_span_universalComul_mul_includeLeft :
    Dense (Submodule.span ℂ
      {z | ∃ a b, universalComul hA a * includeLeft N b = z} : Set (MinTensorProduct U U)) := by
  apply dense_span_of_algebraic_cancellation hA
    (HopfAlgebra.span_comul_mul_tmul_one (R := ℂ) HopfAlgebra.antipode_bijective)
  rintro _ ⟨a, b, rfl⟩
  exact ⟨ι a, ι b, by simp [includeLeft_apply]⟩

end TauCeti.CStarAlgebra.UniversalCompletion
