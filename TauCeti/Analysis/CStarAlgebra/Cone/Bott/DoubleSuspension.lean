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

The double suspension `S²A` consists of functions of two variables `s, t ∈ (0, 1)`, where `s` is
the variable of the outer suspension. The homeomorphism
`(s, t) ↦ tan (π(s - 1/2)) + i tan (π(t - 1/2))` identifies the open square with the complex plane
(`TauCeti.iooProdHomeomorphComplex`), with the outer variable real, and so `S²A` with `C₀(ℂ, A)`
(`TauCeti.CStarSuspension.doubleEquivComplex`). The order of the two coordinates fixes the
orientation of the plane, and with it the sign of the Bott class.

## Main definitions

* `TauCeti.UnitizationKZero.doubleSuspensionEquiv`: the isomorphism `K₀(A) ≃+ K₀(S²A)`.
* `TauCeti.UnitizationKOne.doubleSuspensionEquiv`: the isomorphism `K₁(A) ≃+ K₁(S²A)`.
* `TauCeti.CStarSuspension.doubleEquivComplex`: the star isomorphism `S²A ≃ C₀(ℂ, A)`.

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

open Set
open scoped ZeroAtInfty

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
      (bottEquiv A).symm ((UnitizationKOne.suspensionEquiv (CStarSuspension A)).symm x) :=
  (rfl)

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
      (suspensionEquiv A).symm ((UnitizationKZero.bottEquiv (CStarSuspension A)).symm x) :=
  (rfl)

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

/-! ## The double suspension as functions on the plane -/

namespace CStarSuspension

variable (A) in
/-- **The double suspension as functions on the plane**: the star isomorphism `S²A ≃ C₀(ℂ, A)`
given by the coordinate `z = tan (π(s - 1/2)) + i tan (π(t - 1/2))`, where `s` is the variable of
the outer suspension and `t` that of the inner one. -/
def doubleEquivComplex : CStarSuspension (CStarSuspension A) ≃⋆ₐ[ℂ] C₀(ℂ, A) :=
  (ZeroAtInftyContinuousMap.uncurryStarAlgEquiv ℂ (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) A).trans
    (ZeroAtInftyContinuousMap.congrLeftStarAlgEquiv ℂ A iooProdHomeomorphComplex)

/-- The function on the plane attached to an element of the double suspension. -/
@[simp]
theorem doubleEquivComplex_apply (f : CStarSuspension (CStarSuspension A)) (z : ℂ) :
    doubleEquivComplex A f z =
      f (iooZeroOneHomeomorphReal.symm z.re) (iooZeroOneHomeomorphReal.symm z.im) := by
  simp [doubleEquivComplex]

/-- The element of the double suspension attached to a function on the plane. -/
@[simp]
theorem doubleEquivComplex_symm_apply (f : C₀(ℂ, A)) (s t : Ioo (0 : ℝ) 1) :
    (doubleEquivComplex A).symm f s t =
      f ⟨iooZeroOneHomeomorphReal s, iooZeroOneHomeomorphReal t⟩ := by
  rw [← iooProdHomeomorphComplex_apply (s, t)]
  simp [doubleEquivComplex, -iooProdHomeomorphComplex_apply]

end CStarSuspension

end TauCeti
