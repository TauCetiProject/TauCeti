/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Bott.Periodicity
public import TauCeti.Analysis.CStarAlgebra.Cone.KOneSuspension

/-!
# Two-periodicity of operator K-theory

For a C⋆-algebra `A`, possibly without unit, composing the Bott isomorphism `K₀(A) ≃ K₁(SA)` with
the index isomorphism `K₁(SA) ≃ K₀(S²A)` of the cone extension of `SA` gives the periodicity
isomorphism `K₀(A) ≃ K₀(S²A)` (`TauCeti.UnitizationKZero.doubleSuspensionEquiv`). In the other
parity, the index isomorphism `K₁(A) ≃ K₀(SA)` followed by the Bott isomorphism of `SA` gives
`K₁(A) ≃ K₁(S²A)` (`TauCeti.UnitizationKOne.doubleSuspensionEquiv`). Both are natural in `A`.

The double suspension `S²A` is identified with `C₀(ℂ, A)` by
`TauCeti.CStarSuspension.doubleEquivComplex`.

## Main definitions

* `TauCeti.UnitizationKZero.doubleSuspensionEquiv`: the isomorphism `K₀(A) ≃+ K₀(S²A)`.
* `TauCeti.UnitizationKOne.doubleSuspensionEquiv`: the isomorphism `K₁(A) ≃+ K₁(S²A)`.

## Main statements

* `TauCeti.UnitizationKZero.doubleSuspensionEquiv_map`,
  `TauCeti.UnitizationKOne.doubleSuspensionEquiv_map`: naturality.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), Theorem 9.2.1 and Section 9.3.
* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*, London
  Mathematical Society Student Texts 49, Cambridge University Press (2000), Chapter 11.
-/

public section

noncomputable section

namespace TauCeti

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-! ## The periodicity isomorphisms -/

namespace UnitizationKZero

variable (A) in
/-- **Two-periodicity of `K₀`**: the isomorphism `K₀(A) ≃ K₀(S²A)`, the Bott isomorphism
`K₀(A) ≃ K₁(SA)` followed by the index isomorphism `K₁(SA) ≃ K₀(S²A)`. -/
def doubleSuspensionEquiv :
    UnitizationKZero ℂ A ≃+ UnitizationKZero ℂ (CStarSuspension (CStarSuspension A)) :=
  (bottEquiv A).trans (UnitizationKOne.suspensionEquiv (CStarSuspension A))

/-- The isomorphism `K₀(A) ≃ K₀(S²A)` is the Bott map followed by the index map of the cone
extension of `SA`. -/
theorem doubleSuspensionEquiv_apply (x : UnitizationKZero ℂ A) :
    doubleSuspensionEquiv A x = UnitizationKOne.suspensionEquiv (CStarSuspension A) (bott x) := by
  simp [doubleSuspensionEquiv]

/-- The inverse of `K₀(A) ≃ K₀(S²A)` is the inverse of the index map of the cone extension of `SA`
followed by the inverse of the Bott isomorphism. -/
theorem doubleSuspensionEquiv_symm_apply
    (x : UnitizationKZero ℂ (CStarSuspension (CStarSuspension A))) :
    (doubleSuspensionEquiv A).symm x =
      (bottEquiv A).symm ((UnitizationKOne.suspensionEquiv (CStarSuspension A)).symm x) := by
  rw [doubleSuspensionEquiv, AddEquiv.symm_trans_apply]

/-- **The isomorphism `K₀(A) ≃ K₀(S²A)` is natural** in `A`. -/
theorem doubleSuspensionEquiv_map (φ : A →⋆ₙₐ[ℂ] B) (x : UnitizationKZero ℂ A) :
    doubleSuspensionEquiv B (map φ x) =
      map (CStarSuspension.map (CStarSuspension.map φ)) (doubleSuspensionEquiv A x) := by
  have h := DFunLike.congr_fun (bott_comp_map φ) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply] at h
  rw [doubleSuspensionEquiv_apply, h, UnitizationKOne.suspensionEquiv_map, ofMul_toMul,
    doubleSuspensionEquiv_apply]

end UnitizationKZero

namespace UnitizationKOne

variable (A) in
/-- **Two-periodicity of `K₁`**: the isomorphism `K₁(A) ≃ K₁(S²A)`, the index isomorphism
`K₁(A) ≃ K₀(SA)` followed by the Bott isomorphism `K₀(SA) ≃ K₁(S²A)`. -/
def doubleSuspensionEquiv :
    Additive (UnitizationKOne ℂ A) ≃+
      Additive (UnitizationKOne ℂ (CStarSuspension (CStarSuspension A))) :=
  (suspensionEquiv A).trans (UnitizationKZero.bottEquiv (CStarSuspension A))

/-- The isomorphism `K₁(A) ≃ K₁(S²A)` is the index map of the cone extension of `A` followed by the
Bott map of `SA`. -/
theorem doubleSuspensionEquiv_apply (x : Additive (UnitizationKOne ℂ A)) :
    doubleSuspensionEquiv A x = UnitizationKZero.bott (suspensionEquiv A x) := by
  simp [doubleSuspensionEquiv]

/-- The inverse of `K₁(A) ≃ K₁(S²A)` is the inverse of the Bott isomorphism of `SA` followed by the
inverse of the index map of the cone extension of `A`. -/
theorem doubleSuspensionEquiv_symm_apply
    (x : Additive (UnitizationKOne ℂ (CStarSuspension (CStarSuspension A)))) :
    (doubleSuspensionEquiv A).symm x =
      (suspensionEquiv A).symm ((UnitizationKZero.bottEquiv (CStarSuspension A)).symm x) := by
  rw [doubleSuspensionEquiv, AddEquiv.symm_trans_apply]

/-- **The isomorphism `K₁(A) ≃ K₁(S²A)` is natural** in `A`. -/
theorem doubleSuspensionEquiv_map (φ : A →⋆ₙₐ[ℂ] B) (x : UnitizationKOne ℂ A) :
    doubleSuspensionEquiv B (.ofMul (map φ x)) =
      .ofMul (map (CStarSuspension.map (CStarSuspension.map φ))
        (doubleSuspensionEquiv A (.ofMul x)).toMul) := by
  have h := DFunLike.congr_fun (UnitizationKZero.bott_comp_map (CStarSuspension.map φ))
    (suspensionEquiv A (.ofMul x))
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply] at h
  rw [doubleSuspensionEquiv_apply, suspensionEquiv_map, h, doubleSuspensionEquiv_apply]

end UnitizationKOne

end TauCeti
