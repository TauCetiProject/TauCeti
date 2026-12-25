/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Integral.Universal.Norm
public import TauCeti.Analysis.CStarAlgebra.UniversalSeminorm.Completion
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Unital
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Assoc
import TauCeti.Algebra.HopfAlgebra.Cancellation
import TauCeti.Algebra.HopfAlgebra.Star

/-!
# Universal completion of a compact-type Hopf star algebra

The algebraic core embeds densely in its universal C*-completion. The universal property
extends the counit and coproduct, and algebraic Hopf cancellation gives norm-dense cancellation
spans in the minimal tensor square.

## References

* E. Bédos, G. J. Murphy and L. Tuset, *Co-Amenability of Compact Quantum Groups*, Section 3.
-/

public noncomputable section

open TensorProduct
open scoped TensorProduct

namespace TauCeti.AlgebraicHaar

open TauCeti.CStarAlgebra CStarTensorProduct

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [StarCoalgebra ℂ A] (h : AlgebraicHaar A)

/-- The universal C*-completion of a compact-type Hopf star algebra. -/
abbrev UniversalCompletion := CStarAlgebra.UniversalCompletion h.bddAbove_representationSeminorms

local notation "ι" => UniversalCompletion.of h.bddAbove_representationSeminorms
local notation "U" => h.UniversalCompletion
local notation "N" => minCStarTensorNorm U U

/-- The canonical map from the algebraic core into the universal completion is injective. -/
theorem universalCompletion_of_injective : Function.Injective ι :=
  (injective_iff_map_eq_zero _).mpr fun a ha =>
    (h.universalSeminorm_eq_zero_iff a).mp (by
      rw [← UniversalCompletion.norm_of h.bddAbove_representationSeminorms, ha, norm_zero])

/-- The counit on the universal completion is the extension of the algebraic counit. -/
def universalCounit : U →⋆ₐ[ℂ] ℂ :=
  UniversalCompletion.extend h.bddAbove_representationSeminorms
    { Bialgebra.counitAlgHom ℂ A with map_star' := StarCoalgebra.counit_star }

/-- The completed counit restricts to the algebraic counit on the core. -/
@[simp]
theorem universalCounit_of (a : A) : h.universalCounit (ι a) = Coalgebra.counit a := by
  rw [universalCounit, UniversalCompletion.extend_of]
  rfl

/-- The map from the algebraic tensor square to the minimal tensor square of the completion. -/
def universalTensor : A ⊗[ℂ] A →⋆ₐ[ℂ] MinTensorProduct U U where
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
theorem universalTensor_tmul (a b : A) :
    h.universalTensor (a ⊗ₜ[ℂ] b) = of N (ι a ⊗ₜ[ℂ] ι b) := by
  simp [universalTensor, Algebra.TensorProduct.coe_mapNonUnitalStarAlgHom]

/-- The completed tensor map has dense range. -/
theorem denseRange_universalTensor : DenseRange h.universalTensor := by
  let R := LinearMap.range (h.universalTensor : A ⊗[ℂ] A →ₗ[ℂ] MinTensorProduct U U)
  have hd : Dense (Submodule.span ℂ (Set.range ι) : Set U) :=
    (UniversalCompletion.denseRange_of h.bddAbove_representationSeminorms).mono
      Submodule.subset_span
  intro z
  exact CStarTensorProduct.apply_mem_of_forall_tmul_mem
    (minCStarTensorNorm_tmul_le (A := U) (B := U))
    (ContinuousLinearMap.id ℂ _) R.isClosed_topologicalClosure hd hd
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        exact R.le_topologicalClosure ⟨a ⊗ₜ[ℂ] b, by simp⟩) z

/-- The coproduct on the universal completion, with values in the minimal tensor square. -/
def universalComul : U →⋆ₐ[ℂ] MinTensorProduct U U :=
  UniversalCompletion.extend h.bddAbove_representationSeminorms
    (h.universalTensor.comp
      { Bialgebra.comulAlgHom ℂ A with map_star' := StarCoalgebra.comul_star })

/-- The completed coproduct agrees with the algebraic coproduct on the core. -/
@[simp]
theorem universalComul_of (a : A) :
    h.universalComul (ι a) = h.universalTensor (Coalgebra.comul a) := by
  rw [universalComul, UniversalCompletion.extend_of]
  rfl

open MinTensorProduct in
/-- The universal coproduct is coassociative for the minimal tensor associator. -/
theorem universalComul_coassoc (x : U) :
    MinTensorProduct.assoc U U U
        (mapStarAlgHom h.universalComul (StarAlgHom.id ℂ U) (h.universalComul x)) =
      mapStarAlgHom (StarAlgHom.id ℂ U) h.universalComul (h.universalComul x) := by
  let T := MinTensorProduct U (MinTensorProduct U U)
  let i : A →ₗ[ℂ] U := ι
  let j : A ⊗[ℂ] (A ⊗[ℂ] A) →ₗ[ℂ] T :=
    (of (minCStarTensorNorm U (MinTensorProduct U U)) : _ →ₗ[ℂ] T).comp
      (TensorProduct.map i h.universalTensor.toAlgHom.toLinearMap)
  have hleft (v : A ⊗[ℂ] A) :
      MinTensorProduct.assoc U U U
          (mapStarAlgHom h.universalComul (StarAlgHom.id ℂ U) (h.universalTensor v)) =
        j (TensorProduct.assoc ℂ A A A ((Coalgebra.comul (R := ℂ)).rTensor A v)) := by
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul a b =>
      simp only [universalTensor_tmul, mapStarAlgHom_apply, map_of_tmul,
        StarAlgHom.coe_toNonUnitalStarAlgHom, StarAlgHom.coe_id, id_eq, universalComul_of,
        LinearMap.rTensor_tmul]
      generalize Coalgebra.comul (R := ℂ) a = w
      induction w using TensorProduct.inductionOn with
      | add v w hv hw => simp_all [TensorProduct.add_tmul, map_add]
      | tmul c d => simp [j, i]
  have hright (v : A ⊗[ℂ] A) :
      mapStarAlgHom (StarAlgHom.id ℂ U) h.universalComul (h.universalTensor v) =
        j ((Coalgebra.comul (R := ℂ)).lTensor A v) := by
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul a b => simp [j, i]
  open scoped _root_.CStarAlgebra in
  refine (UniversalCompletion.denseRange_of h.bddAbove_representationSeminorms).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  rw [universalComul_of, hleft, hright, Coalgebra.coassoc_apply]

open MinTensorProduct in
/-- Applying the counit in the first leg of the coproduct leaves the second leg. -/
theorem universalCounit_rTensor (x : U) :
    mapStarAlgHom h.universalCounit (StarAlgHom.id ℂ U) (h.universalComul x) =
      includeRight (minCStarTensorNorm ℂ U) x := by
  let j : ℂ ⊗[ℂ] A →ₗ[ℂ] MinTensorProduct ℂ U :=
    (of (minCStarTensorNorm ℂ U) : _ →ₗ[ℂ] _).comp
      (TensorProduct.map LinearMap.id (ι : A →ₗ[ℂ] U))
  have heq (v : A ⊗[ℂ] A) :
      mapStarAlgHom h.universalCounit (StarAlgHom.id ℂ U) (h.universalTensor v) =
        j ((Coalgebra.counit (R := ℂ)).rTensor A v) := by
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul a b => simp [j]
  open scoped _root_.CStarAlgebra in
  refine (UniversalCompletion.denseRange_of h.bddAbove_representationSeminorms).induction_on x
    (isClosed_eq (by fun_prop) ((continuous_of_tmul_right
      (minCStarTensorNorm_tmul_le (A := ℂ) (B := U)) 1).congr
        fun b => (includeRight_apply b).symm)) fun a => ?_
  rw [universalComul_of, heq, Coalgebra.rTensor_counit_comul]
  simp [j, includeRight_apply]

open MinTensorProduct in
/-- Applying the counit in the second leg of the coproduct leaves the first leg. -/
theorem universalCounit_lTensor (x : U) :
    mapStarAlgHom (StarAlgHom.id ℂ U) h.universalCounit (h.universalComul x) =
      includeLeft (minCStarTensorNorm U ℂ) x := by
  let j : A ⊗[ℂ] ℂ →ₗ[ℂ] MinTensorProduct U ℂ :=
    (of (minCStarTensorNorm U ℂ) : _ →ₗ[ℂ] _).comp
      (TensorProduct.map (ι : A →ₗ[ℂ] U) LinearMap.id)
  have heq (v : A ⊗[ℂ] A) :
      mapStarAlgHom (StarAlgHom.id ℂ U) h.universalCounit (h.universalTensor v) =
        j ((Coalgebra.counit (R := ℂ)).lTensor A v) := by
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul a b => simp [j]
  open scoped _root_.CStarAlgebra in
  refine (UniversalCompletion.denseRange_of h.bddAbove_representationSeminorms).induction_on x
    (isClosed_eq (by fun_prop) ((continuous_of_tmul_left
      (minCStarTensorNorm_tmul_le (A := U) (B := ℂ)) 1).congr
        fun a => (includeLeft_apply a).symm)) fun a => ?_
  rw [universalComul_of, heq, Coalgebra.lTensor_counit_comul]
  simp [j, includeLeft_apply]

private theorem dense_span_of_algebraic_cancellation {s : Set (A ⊗[ℂ] A)}
    {t : Set (MinTensorProduct U U)} (hspan : Submodule.span ℂ s = ⊤)
    (hst : Set.MapsTo h.universalTensor s t) :
    Dense (Submodule.span ℂ t : Set (MinTensorProduct U U)) := by
  apply h.denseRange_universalTensor.mono
  rintro _ ⟨x, rfl⟩
  have hs : Submodule.span ℂ s ≤
      (Submodule.span ℂ t).comap (h.universalTensor : A ⊗[ℂ] A →ₗ[ℂ] MinTensorProduct U U) :=
    Submodule.span_le.mpr fun y hy => Submodule.subset_span (hst hy)
  exact hs (by rw [hspan]; trivial)

/-- The linear span of the coproduct times the right tensor leg is norm dense. -/
theorem dense_span_universalComul_mul_includeRight :
    Dense (Submodule.span ℂ
      {z | ∃ a b, h.universalComul a * includeRight N b = z} : Set (MinTensorProduct U U)) := by
  apply h.dense_span_of_algebraic_cancellation (HopfAlgebra.span_comul_mul_one_tmul (R := ℂ))
  rintro _ ⟨a, b, rfl⟩
  exact ⟨ι a, ι b, by simp [includeRight_apply]⟩

/-- The linear span of the coproduct times the left tensor leg is norm dense. -/
theorem dense_span_universalComul_mul_includeLeft :
    Dense (Submodule.span ℂ
      {z | ∃ a b, h.universalComul a * includeLeft N b = z} : Set (MinTensorProduct U U)) := by
  apply h.dense_span_of_algebraic_cancellation
    (HopfAlgebra.span_comul_mul_tmul_one (R := ℂ) HopfAlgebra.antipode_bijective)
  rintro _ ⟨a, b, rfl⟩
  exact ⟨ι a, ι b, by simp [includeLeft_apply]⟩

end TauCeti.AlgebraicHaar
