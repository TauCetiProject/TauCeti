/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.ProductRep
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylEquiv
public import TauCeti.RepresentationTheory.Tensor.Pi.External

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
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
and that both `Representation.ofGL (prodSchurRep μ e)` and its restriction to the product of
unitary groups `∀ τ, Matrix.unitaryGroup (Fin (N τ)) ℂ` are irreducible.

## Main definitions

* `TauCeti.DualWeylModule.prodSchurRepEquivPiExternalTensor`: explicit equivalence over
  any commutative ring `R` between `Representation.ofGL (prodSchurRep μ e)` and
  `Representation.piExternalTensor fun τ ↦ Representation.ofGL (schurRep (μ τ) (e τ))`.

## Main results

* `TauCeti.DualWeylModule.prodSchurRepEquivPiExternalTensor_symm_tprod`: evaluates the
  inverse equivalence on pure tensors `⨂ₜ[R] τ, v τ` as `fun p ↦ ∏ τ, v τ (p τ)`.
* `TauCeti.DualWeylModule.nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_rationalWeylRep`:
  over `ℂ`, equivalence with the external tensor product of rational Weyl modules when every
  `μ τ` has at most `N τ` rows.
* `TauCeti.DualWeylModule.nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_weylRepOfShape`:
  the untwisted (`e = 0`) equivalence with the external tensor product of `weylRepOfShape`
  (with no row-count restriction).
* `TauCeti.DualWeylModule.isIrreducible_ofGL_prodSchurRep`: irreducibility of
  `Representation.ofGL (prodSchurRep μ e)` over `ℂ`.
* `TauCeti.DualWeylModule.isIrreducible_ofGL_prodSchurRep_comp_piUnitary`: irreducibility of
  its restriction to `∀ τ, Matrix.unitaryGroup (Fin (N τ)) ℂ`.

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

/-- Over any commutative ring `R`, the product Schur representation
`Representation.ofGL (prodSchurRep μ e)` is equivalent to the external tensor product of the
one-place Schur representations `Representation.ofGL (schurRep (μ τ) (e τ))`. -/
noncomputable def prodSchurRepEquivPiExternalTensor :
    (Representation.ofGL (prodSchurRep (R := R) (N := N) μ e)).Equiv
      (Representation.piExternalTensor fun τ ↦
        Representation.ofGL (schurRep (R := R) (N := N τ) (μ τ) (e τ))) := by
  let b : ∀ τ, Module.Basis (BoundedSSYT (N τ) (μ τ)) R (BoundedSSYT (N τ) (μ τ) → R) :=
    fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ))
  let B := Basis.piTensorProduct b
  refine Representation.Equiv.mk B.equivFun.symm fun g ↦ ?_
  apply (Pi.basisFun R (∀ τ, BoundedSSYT (N τ) (μ τ))).ext
  intro q
  apply B.equivFun.injective
  ext p
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    Representation.ofGL_apply]
  have hL : B.equivFun (Representation.piExternalTensor
      (fun τ ↦ Representation.ofGL (schurRep (R := R) (N := N τ) (μ τ) (e τ))) g
      (B.equivFun.symm (Pi.basisFun R (∀ τ, BoundedSSYT (N τ) (μ τ)) q))) p =
      LinearMap.toMatrix B B (Representation.piExternalTensor
        (fun τ ↦ Representation.ofGL (schurRep (R := R) (N := N τ) (μ τ) (e τ))) g) p q := by
    rw [LinearMap.toMatrix_apply, Module.Basis.equivFun_apply, Module.Basis.equivFun_symm_apply,
      Pi.basisFun_apply]
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hL, Representation.toMatrix_piExternalTensor]
  simp only [b, Representation.ofGL_apply, LinearMap.toMatrix_eq_toMatrix',
    coe_prodSchurRep_eq_kroneckerPi, Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin,
    Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.kroneckerPi_apply]

/-- The inverse of `prodSchurRepEquivPiExternalTensor` sends a pure tensor `⨂ₜ[R] τ, v τ`
to the coordinatewise product `fun p ↦ ∏ τ, v τ (p τ)`. -/
@[simp]
theorem prodSchurRepEquivPiExternalTensor_symm_tprod
    (v : ∀ τ, BoundedSSYT (N τ) (μ τ) → R) (p : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    (prodSchurRepEquivPiExternalTensor (R := R) (N := N) μ e).symm
      (PiTensorProduct.tprod R v) p = ∏ τ, v τ (p τ) :=
  (Basis.piTensorProduct_repr_tprod_apply
    (fun τ ↦ Pi.basisFun R (BoundedSSYT (N τ) (μ τ))) v p).trans (by simp)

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

/-- Over `ℂ`, the restriction of `Representation.ofGL (prodSchurRep μ e)` to the product of
unitary groups `∀ τ, Matrix.unitaryGroup (Fin (N τ)) ℂ` is irreducible whenever
`(μ τ).colLen 0 ≤ N τ` for every `τ`. -/
theorem isIrreducible_ofGL_prodSchurRep_comp_piUnitary (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) :
    Representation.IsIrreducible
      ((Representation.ofGL (prodSchurRep (R := ℂ) (N := N) μ e)).comp
        (MonoidHom.pi fun τ ↦
          (Unitary.toUnits (R := Matrix (Fin (N τ)) (Fin (N τ)) ℂ)).comp
            (Pi.evalMonoidHom (fun τ ↦ Matrix.unitaryGroup (Fin (N τ)) ℂ) τ))) := by
  have hirr : ∀ τ, Representation.IsIrreducible
      ((Representation.ofGL (schurRep (R := ℂ) (N := N τ) (μ τ) (e τ))).comp
        Unitary.toUnits) :=
    fun τ ↦ isIrreducible_ofGL_schurRep_comp_toUnits (N τ) (μ τ) (hμ τ) (e τ)
  have hcomp :
      Representation.Equiv
        ((Representation.ofGL (prodSchurRep (R := ℂ) (N := N) μ e)).comp
          (MonoidHom.pi fun τ ↦
            (Unitary.toUnits (R := Matrix (Fin (N τ)) (Fin (N τ)) ℂ)).comp
              (Pi.evalMonoidHom (fun τ ↦ Matrix.unitaryGroup (Fin (N τ)) ℂ) τ)))
        (Representation.piExternalTensor fun τ ↦
          (Representation.ofGL (schurRep (R := ℂ) (N := N τ) (μ τ) (e τ))).comp
            Unitary.toUnits) :=
    .mk (prodSchurRepEquivPiExternalTensor (R := ℂ) (N := N) μ e).toLinearEquiv
      fun u ↦ by
        simpa only [MonoidHom.comp_apply, MonoidHom.pi_apply, Pi.evalMonoidHom_apply,
          Representation.piExternalTensor_apply] using
          (prodSchurRepEquivPiExternalTensor (R := ℂ) (N := N) μ e).isIntertwining'
            ((MonoidHom.pi fun τ ↦
              (Unitary.toUnits (R := Matrix (Fin (N τ)) (Fin (N τ)) ℂ)).comp
                (Pi.evalMonoidHom (fun τ ↦ Matrix.unitaryGroup (Fin (N τ)) ℂ) τ)) u)
  exact hcomp.symm.isIrreducible
    (Representation.isIrreducible_piExternalTensor (k := ℂ)
      (fun τ ↦ (Representation.ofGL (schurRep (R := ℂ) (N := N τ) (μ τ) (e τ))).comp
        Unitary.toUnits) hirr)

end Complex

end TauCeti.DualWeylModule
