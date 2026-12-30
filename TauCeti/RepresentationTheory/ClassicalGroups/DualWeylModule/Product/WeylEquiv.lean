/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylEquiv
public import TauCeti.RepresentationTheory.Tensor.Pi.External

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Irreducible

/-!
# Multi-place equivalence between product Schur representations and rational Weyl modules

For a finite index type `Φ`, ranks `N : Φ → ℕ`, Young diagrams `μ : Φ → YoungDiagram`, and
determinant twists `e : Φ → ℤ`, the product-group representation
`Representation.ofGL (prodSchurRep (R := R) (N := N) μ e)` on
`(∀ τ, BoundedSSYT (N τ) (μ τ)) → R` acts by the Kronecker product of the one-place Schur
matrices `schurRep (μ τ) (e τ)`. Identifying `(∀ τ, BoundedSSYT (N τ) (μ τ)) → R` with the
tensor product `⨂[R] τ, (BoundedSSYT (N τ) (μ τ) → R)` via the tensor product of standard bases
gives an explicit `Representation.Equiv` with the external tensor product
`Representation.piExternalTensor` of the one-place representations
(`TauCeti.DualWeylModule.prodSchurRepEquivPiExternalTensor`) over any commutative ring `R`.

Over `ℂ`, combining this identification with the one-place equivalence
`TauCeti.DualWeylModule.nonempty_equiv_ofGL_schurRep_rationalWeylRep` shows that whenever
`(μ τ).colLen 0 ≤ N τ` for every `τ`, `Representation.ofGL (prodSchurRep μ e)` is equivalent to
the external tensor product of the rational Weyl modules
`rationalWeylRep ℂ (N τ) ((weightOfShape (N τ) (μ τ)).shift (e τ))`
(`TauCeti.DualWeylModule.nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_rationalWeylRep`),
and that `Representation.ofGL (prodSchurRep μ e)` is irreducible.

## Main definitions

* `TauCeti.DualWeylModule.prodSchurRepEquivPiExternalTensor`: explicit equivalence over any
  commutative ring `R` between `Representation.ofGL (prodSchurRep μ e)` and
  `Representation.piExternalTensor fun τ ↦ Representation.ofGL (schurRep (μ τ) (e τ))`.

## Main results

* `TauCeti.DualWeylModule.toMatrix_piExternalTensor_ofGL_schurRep`: in the tensor product of
  the standard bases, the matrix of the external tensor product of one-place Schur
  representations at `g` equals `prodSchurRep μ e g`.
* `TauCeti.DualWeylModule.ofGL_prodSchurRep_repr_eq_repr_piExternalTensor`: the coordinate
  action of `prodSchurRep μ e g` agrees with `piExternalTensor` in the tensor product of the
  standard bases.
* `TauCeti.DualWeylModule.prodSchurRepEquivPiExternalTensor_symm_apply`: identifies the inverse
  map with `(Basis.piTensorProduct fun τ ↦ Pi.basisFun R _).equivFun`.
* `TauCeti.DualWeylModule.prodSchurRepEquivPiExternalTensor_single`: evaluates the forward map
  on a standard basis vector `Pi.single q 1` as `⨂ₜ[R] τ, Pi.single (q τ) 1`.
* `TauCeti.DualWeylModule.prodSchurRepEquivPiExternalTensor_symm_tprod`: evaluates the inverse
  equivalence on pure tensors `⨂ₜ[R] τ, v τ` as `fun p ↦ ∏ τ, v τ (p τ)`.
* `TauCeti.DualWeylModule.nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_rationalWeylRep`:
  over `ℂ`, equivalence with the external tensor product of rational Weyl modules when every
  `μ τ` has at most `N τ` rows.
* `TauCeti.DualWeylModule.nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_weylRepOfShape`:
  the untwisted (`e = 0`) equivalence with the external tensor product of `weylRepOfShape`
  (with no row-count restriction).
* `TauCeti.DualWeylModule.isIrreducible_ofGL_prodSchurRep`: irreducibility of
  `Representation.ofGL (prodSchurRep μ e)` over `ℂ`.

## Provenance

Original formalization with no external formal source; combines the one-place equivalence in
`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylEquiv` with
`TauCeti.RepresentationTheory.Tensor.Pi.External`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 15.
* R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants* (2009), Chapter 5.
-/

public section

open Matrix
open scoped TensorProduct

namespace TauCeti.DualWeylModule

section CommRing

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
variable {N : Φ → ℕ} (μ : Φ → YoungDiagram) (e : Φ → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]

/-- In the tensor product of the standard bases, the matrix of the external tensor product of
the one-place Schur representations at `g` equals `prodSchurRep μ e g`. -/
theorem toMatrix_piExternalTensor_ofGL_schurRep (g : ∀ τ : Φ, GL (Fin (N τ)) R) :
    LinearMap.toMatrix
      (Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ)))
      (Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ)))
      (Representation.piExternalTensor
        (fun τ ↦ Representation.ofGL (schurRep (R := R) (N := N τ) (μ τ) (e τ))) g) =
      (prodSchurRep μ e g : Matrix _ _ R) := by
  ext p q
  rw [Representation.toMatrix_piExternalTensor, coe_prodSchurRep_eq_kroneckerPi,
    Matrix.kroneckerPi_apply]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  simp [LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_apply']

/-- In the tensor product of the standard bases, the coordinate action of `prodSchurRep μ e g`
agrees with the external tensor product of the one-place Schur representations. -/
theorem ofGL_prodSchurRep_repr_eq_repr_piExternalTensor (g : ∀ τ : Φ, GL (Fin (N τ)) R)
    (x : ⨂[R] τ, (BoundedSSYT (N τ) (μ τ) → R)) :
    Representation.ofGL (prodSchurRep (R := R) (N := N) μ e) g
        ((Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ))).repr x) =
      (Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ))).repr
        (Representation.piExternalTensor
          (fun τ ↦ Representation.ofGL (schurRep (R := R) (N := N τ) (μ τ) (e τ))) g x) := by
  rw [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    ← toMatrix_piExternalTensor_ofGL_schurRep]
  exact LinearMap.toMatrix_mulVec_repr _ _ _ x

/-- Over any commutative ring `R`, the product Schur representation
`Representation.ofGL (prodSchurRep μ e)` is equivalent to the external tensor product of the
one-place Schur representations `Representation.ofGL (schurRep (μ τ) (e τ))`. -/
noncomputable def prodSchurRepEquivPiExternalTensor :
    (Representation.ofGL (prodSchurRep (R := R) (N := N) μ e)).Equiv
      (Representation.piExternalTensor fun τ ↦
        Representation.ofGL (schurRep (R := R) (N := N τ) (μ τ) (e τ))) :=
  (Representation.Equiv.ofBasisAction
    (Representation.piExternalTensor fun τ ↦
      Representation.ofGL (schurRep (R := R) (N := N τ) (μ τ) (e τ)))
    (Representation.ofGL (prodSchurRep (R := R) (N := N) μ e))
    (LinearEquiv.refl R _)
    (Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ)))
    (fun g ↦ Representation.piExternalTensor
      (fun τ ↦ Representation.ofGL (schurRep (R := R) (N := N τ) (μ τ) (e τ))) g)
    (fun _ _ ↦ rfl)
    (ofGL_prodSchurRep_repr_eq_repr_piExternalTensor μ e)).symm

/-- The inverse of `prodSchurRepEquivPiExternalTensor` is the coordinate equivalence
`(Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ))).equivFun`. -/
theorem prodSchurRepEquivPiExternalTensor_symm_apply
    (x : ⨂[R] τ, (BoundedSSYT (N τ) (μ τ) → R)) :
    (prodSchurRepEquivPiExternalTensor (R := R) (N := N) μ e).symm x =
      (Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ))).equivFun x :=
  Representation.Equiv.ofBasisAction_apply _ _ _ _ _ _ _ x

/-- The tensor-basis coordinates of `prodSchurRepEquivPiExternalTensor μ e v` recover `v`. -/
@[simp]
theorem repr_prodSchurRepEquivPiExternalTensor_apply
    (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    (Basis.piTensorProduct fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ))).repr
      (prodSchurRepEquivPiExternalTensor (R := R) (N := N) μ e v) T = v T := by
  rw [← Module.Basis.equivFun_apply, ← prodSchurRepEquivPiExternalTensor_symm_apply]
  exact congrFun ((prodSchurRepEquivPiExternalTensor (R := R) (N := N) μ e).symm_apply_apply v) T

/-- The inverse of `prodSchurRepEquivPiExternalTensor` sends a pure tensor `⨂ₜ[R] τ, v τ`
to the coordinatewise product `fun p ↦ ∏ τ, v τ (p τ)`. -/
@[simp]
theorem prodSchurRepEquivPiExternalTensor_symm_tprod
    (v : ∀ τ, BoundedSSYT (N τ) (μ τ) → R) (p : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    (prodSchurRepEquivPiExternalTensor (R := R) (N := N) μ e).symm
      (PiTensorProduct.tprod R v) p = ∏ τ, v τ (p τ) := by
  rw [prodSchurRepEquivPiExternalTensor_symm_apply, Module.Basis.equivFun_apply,
    Basis.piTensorProduct_repr_tprod_apply]
  simp only [Pi.basisFun_repr]

/-- `prodSchurRepEquivPiExternalTensor` sends the standard basis vector `Pi.single q 1` to the
pure tensor `⨂ₜ[R] τ, Pi.single (q τ) 1`. -/
@[simp]
theorem prodSchurRepEquivPiExternalTensor_single (q : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    prodSchurRepEquivPiExternalTensor (R := R) (N := N) μ e (Pi.single q 1) =
      PiTensorProduct.tprod R fun τ ↦ Pi.single (q τ) 1 := by
  apply (prodSchurRepEquivPiExternalTensor (R := R) (N := N) μ e).symm.injective
  ext p
  simp [Pi.single_apply, Finset.prod_boole, funext_iff, eq_comm]

end CommRing

section Complex

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
variable (N : Φ → ℕ) (μ : Φ → YoungDiagram) (e : Φ → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]

/-- **Multi-place equivalence with rational Weyl modules.** Over `ℂ`, whenever
`(μ τ).colLen 0 ≤ N τ` for every `τ`, `Representation.ofGL (prodSchurRep μ e)` is equivalent to
the external tensor product of `rationalWeylRep ℂ (N τ) ((weightOfShape (N τ) (μ τ)).shift (e τ))`.
-/
theorem nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_rationalWeylRep
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) :
    Nonempty ((Representation.ofGL (prodSchurRep (R := ℂ) (N := N) μ e)).Equiv
      (Representation.piExternalTensor fun τ ↦
        rationalWeylRep ℂ (N τ) ((weightOfShape (N τ) (μ τ)).shift (e τ)))) :=
  ⟨(prodSchurRepEquivPiExternalTensor (R := ℂ) (N := N) μ e).trans
    (Representation.Equiv.piExternalTensor fun τ ↦
      Classical.choice (nonempty_equiv_ofGL_schurRep_rationalWeylRep (N τ) (μ τ) (hμ τ) (e τ)))⟩

/-- **Untwisted multi-place equivalence with polynomial Weyl modules.** Over `ℂ`, for any family
of Young diagrams `μ`, `Representation.ofGL (prodSchurRep μ 0)` is equivalent to the external
tensor product of `weylRepOfShape ℂ (N τ) (μ τ)`. -/
theorem nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_weylRepOfShape :
    Nonempty ((Representation.ofGL (prodSchurRep (R := ℂ) (N := N) μ 0)).Equiv
      (Representation.piExternalTensor fun τ ↦ weylRepOfShape ℂ (N τ) (μ τ))) :=
  ⟨(prodSchurRepEquivPiExternalTensor (R := ℂ) (N := N) μ 0).trans
    (Representation.Equiv.piExternalTensor fun τ ↦
      Classical.choice (nonempty_equiv_ofGL_schurRep_weylRepOfShape (N τ) (μ τ)))⟩

/-- Over `ℂ`, `Representation.ofGL (prodSchurRep μ e)` is irreducible whenever
`(μ τ).colLen 0 ≤ N τ` for every `τ`. -/
theorem isIrreducible_ofGL_prodSchurRep (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) :
    Representation.IsIrreducible (Representation.ofGL (prodSchurRep (R := ℂ) (N := N) μ e)) := by
  have hirr : ∀ τ, Representation.IsIrreducible
      (Representation.ofGL (schurRep (R := ℂ) (N := N τ) (μ τ) (e τ))) :=
    fun τ ↦ isIrreducible_ofGL_schurRep (N τ) (μ τ) (hμ τ) (e τ)
  exact (prodSchurRepEquivPiExternalTensor (R := ℂ) (N := N) μ e).symm.isIrreducible
    (Representation.isIrreducible_piExternalTensor (k := ℂ)
      (fun τ ↦ Representation.ofGL (schurRep (R := ℂ) (N := N τ) (μ τ) (e τ))) hirr)

end Complex

end TauCeti.DualWeylModule
