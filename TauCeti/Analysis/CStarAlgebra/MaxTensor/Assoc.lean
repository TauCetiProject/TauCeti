/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MaxTensor.Unital

/-!
# Associativity of the maximal tensor product of unital C*-algebras

For unital C*-algebras `A`, `B`, `C` in one universe the maximal tensor product is associative:
there is a star isomorphism
`TauCeti.MaxTensorProduct.assoc : (A ⊗max B) ⊗max C ≃ A ⊗max (B ⊗max C)` sending `(a ⊗ b) ⊗ c` to
`a ⊗ (b ⊗ c)`.

Both maps come from the unital universal property `TauCeti.MaxTensorProduct.liftStarAlgHom`. In
`A ⊗max (B ⊗max C)` the three inclusions `a ↦ a ⊗ 1`, `b ↦ 1 ⊗ (b ⊗ 1)` and `c ↦ 1 ⊗ (1 ⊗ c)`
commute pairwise; the first two integrate to a unital star homomorphism
`A ⊗max B → A ⊗max (B ⊗max C)` whose range commutes with the third
(`TauCeti.MaxTensorProduct.commute_of_forall_tmul`: a star homomorphism out of `A ⊗max B` whose
values on elementary tensors commute with `y` has all its values commuting with `y`), so the
universal property applies again. The inverse is built in the same way, and the two composites
are the identity by `TauCeti.CStarTensorProduct.starAlgHom_ext'`.
The algebras share a universe because the universal property `TauCeti.MaxTensorProduct.lift` maps
into C*-algebras in the universe of `A ⊗max B`.

## Main declarations

* `TauCeti.MaxTensorProduct.assoc`: the associator for unital `A`, `B`, `C`.

## Main statements

* `TauCeti.MaxTensorProduct.assoc_of_of_tmul`: the associator on elementary tensors.
* `TauCeti.MaxTensorProduct.assoc_symm_of_tmul_of`: its inverse on elementary tensors.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.9.2.1–II.9.2.3 (the maximal tensor product and its universal property).
-/

public section

noncomputable section

open TensorProduct
open scoped CStarAlgebra

universe u v

namespace TauCeti

namespace MaxTensorProduct

open CStarTensorProduct

section Commute

variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {D : Type*} [NonUnitalCStarAlgebra D]

/-- If a star homomorphism `φ` out of `A ⊗max B` sends every elementary tensor to an element
commuting with `y`, then every value of `φ` commutes with `y`. -/
theorem commute_of_forall_tmul (φ : MaxTensorProduct A B →⋆ₙₐ[ℂ] D) {y : D}
    (h : ∀ a b, Commute (φ (of (maxCStarTensorNorm A B) (a ⊗ₜ b))) y)
    (x : MaxTensorProduct A B) : Commute (φ x) y := by
  induction x using CStarTensorProduct.induction_on with
  | hp =>
    exact isClosed_eq ((map_continuous φ).mul continuous_const)
      (continuous_const.mul (map_continuous φ))
  | ih t =>
    induction t using TensorProduct.inductionOn with
    | tmul a b => exact h a b
    | add t t' ht ht' => simpa using ht.add_left ht'

end Commute

variable {A B C : Type u} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

/-- The unital star homomorphism `A ⊗max B → A ⊗max (B ⊗max C)`, `a ⊗ b ↦ a ⊗ (b ⊗ 1)`. -/
private def assocLeft :
    MaxTensorProduct A B →⋆ₐ[ℂ] MaxTensorProduct A (MaxTensorProduct B C) :=
  liftStarAlgHom (includeLeft _)
    ((includeRight (maxCStarTensorNorm A (MaxTensorProduct B C))).comp (includeLeft _))
    fun _ _ ↦ by rw [StarAlgHom.comp_apply]; exact commute_includeLeft_includeRight _ _

/-- The inclusion `C → A ⊗max (B ⊗max C)`, `c ↦ 1 ⊗ (1 ⊗ c)`. -/
private def assocRight : C →⋆ₐ[ℂ] MaxTensorProduct A (MaxTensorProduct B C) :=
  (includeRight (maxCStarTensorNorm A (MaxTensorProduct B C))).comp (includeRight _)

private theorem assocLeft_of_tmul (a : A) (b : B) :
    assocLeft (C := C) (of _ (a ⊗ₜ b)) =
      includeLeft _ a * includeRight _ (includeLeft (maxCStarTensorNorm B C) b) :=
  liftStarAlgHom_of_tmul _ _ _ a b

private theorem assocRight_apply (c : C) :
    assocRight (A := A) (B := B) c =
      includeRight (maxCStarTensorNorm A (MaxTensorProduct B C)) (includeRight _ c) :=
  rfl

private theorem commute_assocLeft_assocRight (x : MaxTensorProduct A B) (c : C) :
    Commute (assocLeft (C := C) x) (assocRight (A := A) (B := B) c) := by
  refine commute_of_forall_tmul (assocLeft (C := C)).toNonUnitalStarAlgHom (fun a b ↦ ?_) x
  change Commute (assocLeft (of _ (a ⊗ₜ b))) _
  rw [assocLeft_of_tmul, assocRight_apply]
  exact (commute_includeLeft_includeRight a _).mul_left
    ((commute_includeLeft_includeRight (N := maxCStarTensorNorm B C) b c).map
      (includeRight (maxCStarTensorNorm A (MaxTensorProduct B C))))

/-- The unital star homomorphism `(A ⊗max B) ⊗max C → A ⊗max (B ⊗max C)`. -/
private def assocHom :
    MaxTensorProduct (MaxTensorProduct A B) C →⋆ₐ[ℂ] MaxTensorProduct A (MaxTensorProduct B C) :=
  liftStarAlgHom assocLeft assocRight commute_assocLeft_assocRight

/-- The inclusion `A → (A ⊗max B) ⊗max C`, `a ↦ (a ⊗ 1) ⊗ 1`. -/
private def assocSymmLeft : A →⋆ₐ[ℂ] MaxTensorProduct (MaxTensorProduct A B) C :=
  (includeLeft (maxCStarTensorNorm (MaxTensorProduct A B) C)).comp (includeLeft _)

/-- The unital star homomorphism `B ⊗max C → (A ⊗max B) ⊗max C`, `b ⊗ c ↦ (1 ⊗ b) ⊗ c`. -/
private def assocSymmRight :
    MaxTensorProduct B C →⋆ₐ[ℂ] MaxTensorProduct (MaxTensorProduct A B) C :=
  liftStarAlgHom ((includeLeft (maxCStarTensorNorm (MaxTensorProduct A B) C)).comp
    (includeRight _)) (includeRight _) fun _ _ ↦ by
      rw [StarAlgHom.comp_apply]; exact commute_includeLeft_includeRight _ _

private theorem assocSymmRight_of_tmul (b : B) (c : C) :
    assocSymmRight (A := A) (of _ (b ⊗ₜ c)) =
      includeLeft _ (includeRight (maxCStarTensorNorm A B) b) * includeRight _ c :=
  liftStarAlgHom_of_tmul _ _ _ b c

private theorem assocSymmLeft_apply (a : A) :
    assocSymmLeft (B := B) (C := C) a =
      includeLeft (maxCStarTensorNorm (MaxTensorProduct A B) C) (includeLeft _ a) :=
  rfl

private theorem commute_assocSymmLeft_assocSymmRight (a : A) (x : MaxTensorProduct B C) :
    Commute (assocSymmLeft (B := B) (C := C) a) (assocSymmRight (A := A) x) := by
  refine (commute_of_forall_tmul (assocSymmRight (A := A)).toNonUnitalStarAlgHom
    (fun b c ↦ ?_) x).symm
  change Commute (assocSymmRight (of _ (b ⊗ₜ c))) _
  rw [assocSymmRight_of_tmul, assocSymmLeft_apply]
  exact Commute.mul_left (((commute_includeLeft_includeRight (N := maxCStarTensorNorm A B) a b).map
      (includeLeft (maxCStarTensorNorm (MaxTensorProduct A B) C))).symm)
    (commute_includeLeft_includeRight _ c).symm

/-- The unital star homomorphism `A ⊗max (B ⊗max C) → (A ⊗max B) ⊗max C`. -/
private def assocSymmHom :
    MaxTensorProduct A (MaxTensorProduct B C) →⋆ₐ[ℂ] MaxTensorProduct (MaxTensorProduct A B) C :=
  liftStarAlgHom assocSymmLeft assocSymmRight commute_assocSymmLeft_assocSymmRight

private theorem assocSymmHom_comp_assocHom :
    (assocSymmHom (A := A) (B := B) (C := C)).comp assocHom = StarAlgHom.id ℂ _ := by
  refine starAlgHom_ext' (starAlgHom_ext' ?_ ?_) ?_ <;> ext x <;>
    simp [assocHom, assocSymmHom, assocLeft, assocRight, assocSymmLeft, assocSymmRight]

private theorem assocHom_comp_assocSymmHom :
    (assocHom (A := A) (B := B) (C := C)).comp assocSymmHom = StarAlgHom.id ℂ _ := by
  refine starAlgHom_ext' ?_ (starAlgHom_ext' ?_ ?_) <;> ext x <;>
    simp [assocHom, assocSymmHom, assocLeft, assocRight, assocSymmLeft, assocSymmRight]

variable (A B C) in
/-- **Associativity of the maximal tensor product** of unital C*-algebras: the star isomorphism
`(A ⊗max B) ⊗max C ≃ A ⊗max (B ⊗max C)` sending `(a ⊗ b) ⊗ c` to `a ⊗ (b ⊗ c)`
(`TauCeti.MaxTensorProduct.assoc_of_of_tmul`). -/
def assoc :
    MaxTensorProduct (MaxTensorProduct A B) C ≃⋆ₐ[ℂ] MaxTensorProduct A (MaxTensorProduct B C) :=
  StarAlgEquiv.ofStarAlgHom assocHom assocSymmHom assocSymmHom_comp_assocHom
    assocHom_comp_assocSymmHom

/-- The associator sends `(a ⊗ b) ⊗ c` to `a ⊗ (b ⊗ c)`. -/
@[simp]
theorem assoc_of_of_tmul (a : A) (b : B) (c : C) :
    assoc A B C (of (maxCStarTensorNorm _ C) (of (maxCStarTensorNorm A B) (a ⊗ₜ b) ⊗ₜ c)) =
      of (maxCStarTensorNorm A _) (a ⊗ₜ of (maxCStarTensorNorm B C) (b ⊗ₜ c)) := by
  change assocHom _ = _
  rw [assocHom, liftStarAlgHom_of_tmul, assocLeft_of_tmul, assocRight_apply]
  rw [mul_assoc, ← map_mul, includeLeft_mul_includeRight, includeLeft_mul_includeRight]

/-- The inverse of the associator sends `a ⊗ (b ⊗ c)` to `(a ⊗ b) ⊗ c`. -/
@[simp]
theorem assoc_symm_of_tmul_of (a : A) (b : B) (c : C) :
    (assoc A B C).symm
        (of (maxCStarTensorNorm A _) (a ⊗ₜ of (maxCStarTensorNorm B C) (b ⊗ₜ c))) =
      of (maxCStarTensorNorm _ C) (of (maxCStarTensorNorm A B) (a ⊗ₜ b) ⊗ₜ c) := by
  rw [StarAlgEquiv.symm_apply_eq, assoc_of_of_tmul]

end MaxTensorProduct

end TauCeti
