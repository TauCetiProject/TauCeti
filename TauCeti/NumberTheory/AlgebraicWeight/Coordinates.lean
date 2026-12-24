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
equivalence is a nonzero multiple of it (`TauCeti.EmbeddingWeight.exists_eq_smul_coordinateEquiv`).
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
  `a.coordinateRep` to `a.coefficientRep` is a unit multiple of `a.coordinateEquiv`.
* `TauCeti.EmbeddingWeight.nonempty_equiv_ofGL_prodSchurRep_coefficientRep`: for any Young diagrams
  `μ i` with at most `n` rows, the Schur representation of the `μ i` twisted by `det ^ e i` is
  equivalent to the coefficient representation of the weight `i ↦ μ i + e i`.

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
@[simp]
theorem coordinateRep_apply (g : ι → GL (Fin n) ℂ)
    (x : (∀ i, BoundedSSYT n (a i).detShiftShape) → ℂ) :
    a.coordinateRep g x = kroneckerPi (fun i ↦
      (DualWeylModule.schurRep (a i).detShiftShape (a i).detShift (g i) :
        Matrix (BoundedSSYT n (a i).detShiftShape) (BoundedSSYT n (a i).detShiftShape) ℂ)) *ᵥ
      x := by
  rw [coordinateRep, Representation.ofGL_apply, DualWeylModule.coe_prodSchurRep_eq_kroneckerPi,
    toLin'_apply', mulVecLin_apply]

open scoped Classical in
/-- An equivalence of representations from the coordinate representation `a.coordinateRep` to the
coefficient representation `a.coefficientRep`: the tensor product over `ι` of chosen equivalences
of the Schur representations with the rational Weyl modules, after the identification of
`(∀ i, BoundedSSYT n μ_i) → ℂ` with `⨂_i (BoundedSSYT n μ_i → ℂ)` in the standard bases. It is
unique up to a scalar (`exists_eq_smul_coordinateEquiv`). -/
noncomputable def coordinateEquiv : a.coordinateRep.Equiv a.coefficientRep :=
  let φ := (DualWeylModule.prodSchurRepEquivPiExternalTensor (R := ℂ) (N := fun _ ↦ n)
    (fun i ↦ (a i).detShiftShape) (fun i ↦ (a i).detShift)).trans
      (Representation.Equiv.piExternalTensor fun i ↦
        Classical.choice ((a i).nonempty_equiv_ofGL_schurRep_rationalWeylRep))
  -- `coefficientRep` is this tensor product (`coefficientRep_eq`); only the proof is rewritten.
  .mk φ.toLinearEquiv fun g ↦ by
    rw [coefficientRep_eq]
    exact φ.isIntertwining' g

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
coefficient representation is `c • a.coordinateEquiv` for a unit `c`, since the coefficient
representation, and with it the coordinate representation, is irreducible. -/
theorem exists_eq_smul_coordinateEquiv (ψ : a.coordinateRep.Equiv a.coefficientRep) :
    ∃ c : ℂˣ, ∀ x, ψ x = (c : ℂ) • a.coordinateEquiv x :=
  haveI := a.coordinateEquiv.symm.isIrreducible inferInstance
  IsIrreducible.exists_unit_smul_of_equiv a.coordinateEquiv ψ

/-- For Young diagrams `μ i` with at most `n` rows, the product of the Schur representations of the
`μ i` twisted by `det ^ e i` is equivalent to the coefficient representation of the weight whose
components are the highest weights of the `μ i` shifted by `e i`. -/
theorem nonempty_equiv_ofGL_prodSchurRep_coefficientRep {μ : ι → YoungDiagram}
    (hμ : ∀ i, (μ i).colLen 0 ≤ n) (e : ι → ℤ) [∀ i, DecidableEq (BoundedSSYT n (μ i))] :
    Nonempty ((Representation.ofGL (DualWeylModule.prodSchurRep (R := ℂ) (N := fun _ : ι ↦ n)
      μ e)).Equiv
        (coefficientRep fun i ↦ (weightOfShape n (μ i)).shift (e i))) := by
  rw [coefficientRep_eq]
  exact DualWeylModule.nonempty_equiv_ofGL_prodSchurRep_piExternalTensor_rationalWeylRep
    (fun _ : ι ↦ n) μ e hμ

end TauCeti.EmbeddingWeight
