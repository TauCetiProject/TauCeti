/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AlgebraicWeight.Representation
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.WeylEquiv
import TauCeti.RepresentationTheory.Irreducible

/-!
# Coordinates on the coefficient space of an embedding-indexed weight

Let `a` be a weight indexed by a finite type `ι` (`TauCeti.EmbeddingWeight ι n`), with coefficient
representation `a.coefficientRep` of `ι → GL_n(ℂ)` on the tensor product
`a.CoefficientSpace = ⨂_i W(a i)` of rational Weyl modules. Each `a i` is the weight of the Young
diagram `μ_i = (a i).detShiftShape` twisted by `det ^ (a i).detShift`, so the factor `W(a i)` is
equivalent to the Schur representation `schurRep μ_i (a i).detShift` on the coordinates
`BoundedSSYT n μ_i → ℂ` in the standard basis of semistandard tableaux. Together these give the
**coordinate representation** `a.coordinateRep` of `ι → GL_n(ℂ)` on the functions of families of
tableaux, `(∀ i, BoundedSSYT n μ_i) → ℂ`, acting by the Kronecker product of the Schur matrices
(`TauCeti.DualWeylModule.prodSchurRep`), and an equivalence of representations
`a.coordinateEquiv` from it to `a.coefficientRep`.

The equivalence is a choice: both representations are irreducible, so by Schur's lemma any other
equivalence is a scalar multiple of it (`TauCeti.EmbeddingWeight.exists_eq_smul_coordinateEquiv`).
Statements that are homogeneous in the coordinates, such as the vanishing of a linear form or an
identity of the form `f = c • g` with `c` unspecified, do not depend on the choice.

## Main definitions

* `TauCeti.EmbeddingWeight.coordinateRep`: the coordinate representation on
  `(∀ i, BoundedSSYT n (a i).detShiftShape) → ℂ`.
* `TauCeti.EmbeddingWeight.coordinateEquiv`: an equivalence of representations from
  `a.coordinateRep` to `a.coefficientRep`.

## Main results

* `TauCeti.EmbeddingWeight.coordinateRep_apply`: `a.coordinateRep g` is multiplication by the
  Kronecker product over `ι` of `det (g i) ^ (a i).detShift • schurMatrix μ_i (g i)`.
* `TauCeti.EmbeddingWeight.coordinateEquiv_coordinateRep`: the equivalence intertwines the two
  representations.
* `TauCeti.EmbeddingWeight.exists_eq_smul_coordinateEquiv`: every equivalence from
  `a.coordinateRep` to `a.coefficientRep` is a scalar multiple of `a.coordinateEquiv`.

## Attribution

The coordinate model follows that of `New.WeylIndexFamily` in
`src/Lib/GLn/SchurModule/Basic.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), where vectors of
the Weyl modules are functions of families of tableaux.
-/

public section

open Matrix Representation

namespace TauCeti.EmbeddingWeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (a : EmbeddingWeight ι n)

open scoped Classical in
/-- The coordinate representation of `ι → GL_n(ℂ)` on the functions of families of semistandard
tableaux of the shapes `(a i).detShiftShape`: `g` acts by the Kronecker product over `ι` of the
Schur representations `schurRep (a i).detShiftShape (a i).detShift (g i)`. -/
noncomputable def coordinateRep :
    Representation ℂ (ι → GL (Fin n) ℂ) ((∀ i, BoundedSSYT n (a i).detShiftShape) → ℂ) :=
  Representation.ofGL (DualWeylModule.prodSchurRep (R := ℂ) (N := fun _ ↦ n)
    (fun i ↦ (a i).detShiftShape) (fun i ↦ (a i).detShift))

open scoped Classical in
/-- `a.coordinateRep g` multiplies by the Kronecker product of the matrices
`det (g i) ^ (a i).detShift • schurMatrix (a i).detShiftShape (g i)`. -/
theorem coordinateRep_apply (g : ι → GL (Fin n) ℂ)
    (x : (∀ i, BoundedSSYT n (a i).detShiftShape) → ℂ) :
    a.coordinateRep g x = kroneckerPi (fun i ↦
      (DualWeylModule.schurRep (a i).detShiftShape (a i).detShift (g i) :
        Matrix (BoundedSSYT n (a i).detShiftShape) (BoundedSSYT n (a i).detShiftShape) ℂ)) *ᵥ
      x := by
  rw [coordinateRep, Representation.ofGL_apply, DualWeylModule.coe_prodSchurRep_eq_kroneckerPi,
    toLin'_apply', mulVecLin_apply]

open scoped Classical in
/-- The Schur representation of the shape `l.detShiftShape` twisted by `det ^ l.detShift` is
equivalent to the rational Weyl representation of the weight `l`. -/
theorem _root_.TauCeti.DominantWeight.nonempty_equiv_ofGL_schurRep_rationalWeylRep
    (l : DominantWeight n) :
    Nonempty ((Representation.ofGL
      (DualWeylModule.schurRep (R := ℂ) (N := n) l.detShiftShape l.detShift)).Equiv
        (rationalWeylRep ℂ n l)) := by
  have h := DualWeylModule.nonempty_equiv_ofGL_schurRep_rationalWeylRep n l.detShiftShape
    l.colLen_zero_detShiftShape_le l.detShift
  rwa [DominantWeight.shift_weightOfShape_detShiftShape] at h

open scoped Classical in
/-- An equivalence of representations from the coordinate representation `a.coordinateRep` to the
coefficient representation `a.coefficientRep`: the tensor product over `ι` of chosen equivalences
of the Schur representations with the rational Weyl modules, after the identification of
`(∀ i, BoundedSSYT n μ_i) → ℂ` with `⨂_i (BoundedSSYT n μ_i → ℂ)` in the standard bases. It is
unique up to a scalar (`exists_eq_smul_coordinateEquiv`). -/
noncomputable def coordinateEquiv : a.coordinateRep.Equiv a.coefficientRep := by
  rw [coefficientRep_eq]
  exact (DualWeylModule.prodSchurRepEquivPiExternalTensor (R := ℂ) (N := fun _ ↦ n)
    (fun i ↦ (a i).detShiftShape) (fun i ↦ (a i).detShift)).trans
      (Representation.Equiv.piExternalTensor fun i ↦
        Classical.choice ((a i).nonempty_equiv_ofGL_schurRep_rationalWeylRep))

open scoped Classical in
/-- `a.coordinateEquiv` intertwines the coordinate and the coefficient representations. -/
theorem coordinateEquiv_coordinateRep (g : ι → GL (Fin n) ℂ)
    (x : (∀ i, BoundedSSYT n (a i).detShiftShape) → ℂ) :
    a.coordinateEquiv (a.coordinateRep g x) = a.coefficientRep g (a.coordinateEquiv x) :=
  LinearMap.congr_fun (a.coordinateEquiv.isIntertwining' g) x

open scoped Classical in
/-- The inverse of `a.coordinateEquiv` intertwines the coefficient and the coordinate
representations. -/
theorem coordinateEquiv_symm_coefficientRep (g : ι → GL (Fin n) ℂ) (v : a.CoefficientSpace) :
    a.coordinateEquiv.symm (a.coefficientRep g v) = a.coordinateRep g (a.coordinateEquiv.symm v) :=
  LinearMap.congr_fun (a.coordinateEquiv.symm.isIntertwining' g) v

open scoped Classical in
/-- **Uniqueness up to a scalar.** Every equivalence `ψ` from the coordinate representation to the
coefficient representation is `c • a.coordinateEquiv` for some `c : ℂ`, since the coefficient
representation is irreducible. -/
theorem exists_eq_smul_coordinateEquiv (ψ : a.coordinateRep.Equiv a.coefficientRep) :
    ∃ c : ℂ, ∀ x, ψ x = c • a.coordinateEquiv x := by
  -- `ψ ∘ coordinateEquiv⁻¹` is an endomorphism of the irreducible coefficient representation.
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_forall_apply_eq_smul
    (ρ := a.coefficientRep)
    (ψ.toLinearEquiv.toLinearMap ∘ₗ a.coordinateEquiv.toLinearEquiv.symm.toLinearMap)
    fun g v ↦
      -- both sides agree after unfolding the composite, by the two intertwining properties
      (congrArg ψ (a.coordinateEquiv_symm_coefficientRep g v)).trans
        (LinearMap.congr_fun (ψ.isIntertwining' g) (a.coordinateEquiv.symm v))
  refine ⟨c, fun x ↦ ?_⟩
  have hx : a.coordinateEquiv.toLinearEquiv.symm (a.coordinateEquiv x) = x :=
    a.coordinateEquiv.toLinearEquiv.symm_apply_apply x
  have h := hc (a.coordinateEquiv x)
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hx] at h
  exact h

end TauCeti.EmbeddingWeight
