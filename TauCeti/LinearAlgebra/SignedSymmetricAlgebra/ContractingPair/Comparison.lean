/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.ContractingPair.Pair
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Parity.Decomposition
import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality

/-!
# Symmetric and exterior factors of the polynomial pair

The two parity pieces of the label module identify canonically with the module
itself. Under these identifications the algebra comparison
`SignedSym.symTensorExteriorEquiv` sends `c` to the symmetric generators and
`z` to the exterior generators. The first factor is even, so the ordinary
tensor product has the correct multiplication.
-/

public section

noncomputable section

namespace TauCeti.KoszulTate

open SignedSym
open scoped TensorProduct

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

local notation "G" => grading R V
local notation "P" => parityGrading (InternalGrading.piece (grading R V))

private theorem even_inl (x : V) : (x, (0 : V)) ∈ P 0 := by
  have hx : (x, (0 : V)) ∈ (grading R V).piece 2 := by simp [mem_grading_iff]
  have h : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [← h]
  exact mem_parityGrading_of_mem hx

private theorem odd_inr (x : V) : ((0 : V), x) ∈ P 1 := by
  have hx : ((0 : V), x) ∈ (grading R V).piece 1 := by simp [mem_grading_iff]
  simpa only [Int.cast_one] using mem_parityGrading_of_mem hx

private theorem even_snd : P 0 ≤ LinearMap.ker (LinearMap.snd R V V) := by
  refine parityGrading_le_iff.mpr fun n hn x hx ↦ (mem_grading_iff R V n x).mp hx |>.2 ?_
  rintro rfl
  exact absurd hn (by decide)

private theorem odd_fst : P 1 ≤ LinearMap.ker (LinearMap.fst R V V) := by
  refine parityGrading_le_iff.mpr fun n hn x hx ↦ (mem_grading_iff R V n x).mp hx |>.1 ?_
  rintro rfl
  exact absurd hn (by decide)

private def evenEquiv : P 0 ≃ₗ[R] V where
  toFun x := x.val.1
  invFun x := ⟨(x, 0), even_inl R V x⟩
  left_inv x := Subtype.ext (Prod.ext rfl (show x.val.2 = 0 from even_snd R V x.property).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def oddEquiv : P 1 ≃ₗ[R] V where
  toFun x := x.val.2
  invFun x := ⟨(0, x), odd_inr R V x⟩
  left_inv x := Subtype.ext (Prod.ext (show x.val.1 = 0 from odd_fst R V x.property).symm rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def oddAlgebraEquiv : ExteriorAlgebra R (P 1) ≃ₐ[R] ExteriorAlgebra R V :=
  AlgEquiv.ofAlgHom (ExteriorAlgebra.map (oddEquiv R V).toLinearMap)
    (ExteriorAlgebra.map (oddEquiv R V).symm.toLinearMap)
    (by rw [ExteriorAlgebra.map_comp_map, LinearEquiv.comp_symm, ExteriorAlgebra.map_id])
    (by rw [ExteriorAlgebra.map_comp_map, LinearEquiv.symm_comp, ExteriorAlgebra.map_id])

private theorem oddAlgebraEquiv_apply (x : P 1) :
    oddAlgebraEquiv R V (ExteriorAlgebra.ι R x) = ExteriorAlgebra.ι R x.val.2 :=
  ExteriorAlgebra.map_apply_ι (oddEquiv R V).toLinearMap x

variable [Invertible (2 : R)]

/-- The algebra of polynomial pairs in symmetric and exterior coordinates. -/
def tensorEquiv :
    SignedSym G ≃ₐ[R] SymmetricAlgebra R V ⊗[R] ExteriorAlgebra R V :=
  (symTensorExteriorEquiv G).trans
    (Algebra.TensorProduct.congr (SymmetricAlgebra.mapEquiv R (evenEquiv R V))
      (oddAlgebraEquiv R V))

@[simp] theorem tensorEquiv_c (x : V) :
    tensorEquiv R V (c R V x) = SymmetricAlgebra.ι R V x ⊗ₜ[R] 1 := by
  rw [tensorEquiv, c_apply, AlgEquiv.trans_apply, symTensorExteriorEquiv_apply,
    toSymTensorExterior_generator_of_mem_parityGrading_zero G (even_inl R V x),
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
  exact congrArg (fun a ↦ a ⊗ₜ[R] (1 : ExteriorAlgebra R V))
    (SymmetricAlgebra.mapEquiv_ι R (evenEquiv R V) _)

@[simp] theorem tensorEquiv_z (x : V) :
    tensorEquiv R V (z R V x) = 1 ⊗ₜ[R] ExteriorAlgebra.ι R x := by
  rw [tensorEquiv, z_apply, AlgEquiv.trans_apply, symTensorExteriorEquiv_apply,
    toSymTensorExterior_generator_of_mem_parityGrading_one G (odd_inr R V x),
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
  exact congrArg (fun a ↦ (1 : SymmetricAlgebra R V) ⊗ₜ[R] a)
    (oddAlgebraEquiv_apply R V _)

end TauCeti.KoszulTate
