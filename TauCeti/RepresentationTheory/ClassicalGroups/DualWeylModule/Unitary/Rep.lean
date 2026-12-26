/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.DominantWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Highest.Coefficient
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurOrthogonality
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Unitary.Irreducible
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeightVector
import TauCeti.RepresentationTheory.Continuous.Intertwining
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RepresentationTheory.Irreducible

/-!
# The irreducible unitary representations of a product of unitary groups

Let `Φ` be a finite type, `N : Φ → ℕ`, `μ : Φ → YoungDiagram` with at most `N τ` rows in `μ τ`, and
`e : Φ → ℤ`. The product `∏ τ, U(N τ)` acts on the tensor product over `τ` of the Weyl modules of
highest weights `μ τ`, twisted by the powers `det ^ e τ`. In the coordinates of
`TauCeti.DualWeylModule.WeylCoord N μ` this action preserves the inner product `⟪x, y⟫ = xᴴ G y`
given by the Gram matrix `G`, so it is a unitary representation. It is irreducible, and its
coefficient at the unit extremal weight vector `extremalWeightVector`, whose coordinates are the
product evaluation vector at a family of permutation matrices, is a product of principal minors.

## Main definitions and results

* `TauCeti.DualWeylModule.WeylCoord.unitaryRep`: the representation of `∏ τ, U(N τ)` on
  `WeylCoord N μ`.
* `TauCeti.DualWeylModule.WeylCoord.isUnitary_unitaryRep`,
  `TauCeti.DualWeylModule.WeylCoord.continuous_unitaryRep` and
  `TauCeti.DualWeylModule.WeylCoord.isIrreducible_unitaryRep`: it is unitary, strongly continuous
  and irreducible.
* `TauCeti.DualWeylModule.WeylCoord.extremalWeightVector`: the unit extremal weight vector whose
  coordinates are the product evaluation vector at a family of permutation matrices.
* `TauCeti.DualWeylModule.WeylCoord.inner_extremalWeightVector_unitaryRep`: its coefficient is a
  product of principal minors.
* `TauCeti.DualWeylModule.WeylCoord.unitaryRep_extremalWeightVector_of_diagonal`: it is a weight
  vector of the diagonal unitary matrices.
* `TauCeti.DualWeylModule.WeylCoord.prodGramMatrix_mulVec_coords_unitaryRep`: the Gram matrix
  carries the representation to the transposes of the matrices of the transposed elements.
* `TauCeti.DualWeylModule.WeylCoord.finrank_detShiftShape`: its dimension, for dominant weights, is
  the product of Weyl's dimensions.

## Provenance

Adapted from `New.Data.exists_unitary_schur_rep` in `src/New/Spanning/Bessel/FillingData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the
representation of one group `U(κ)` is made unitary by a square root of the Gram matrix; here the
Gram matrix is the inner product.
-/

public section

open Matrix Finset
open scoped InnerProductSpace

namespace TauCeti.DualWeylModule.WeylCoord

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}
  [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]

variable (N μ) in
/-- The representation of `∏ τ, U(N τ)` on the coordinate space `WeylCoord N μ` of the tensor
product of the Weyl modules of highest weights `μ τ`, twisted by the powers `det ^ e τ`. -/
noncomputable def unitaryRep (e : Φ → ℤ) :
    ContRepresentation ℂ (∀ τ, unitaryGroup (Fin (N τ)) ℂ) (WeylCoord N μ) :=
  Representation.toContRepresentation
    ((kroneckerPiSchurRep N μ e).transport (toCoords N μ).symm)

/-- `unitaryRep N μ e u` multiplies the coordinates by the matrix `prodSchurRep μ e u`. -/
@[simp]
theorem coords_unitaryRep (e : Φ → ℤ) (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) (x : WeylCoord N μ) :
    (unitaryRep N μ e u x).coords =
      (prodSchurRep μ e fun τ ↦ Unitary.toUnits (u τ)).val *ᵥ x.coords := by
  rw [unitaryRep, Representation.toContRepresentation_apply, Representation.transport_apply,
    kroneckerPiSchurRep_apply, coe_prodSchurRep_eq_kroneckerPi]
  simp

/-- The representation `unitaryRep N μ e` preserves the inner product. -/
theorem isUnitary_unitaryRep (e : Φ → ℤ) : (unitaryRep N μ e).IsUnitary := by
  refine (ContRepresentation.isUnitary_iff_norm_map _).2 fun u x ↦ ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, toCoords_apply,
    toCoords_apply, coords_unitaryRep, coe_prodSchurRep_eq_kroneckerPi]
  exact congrArg Complex.re (star_dotProduct_prodGramMatrix_mulVec_schurRep e u _ _)

/-- The orbit maps of `unitaryRep N μ e` are continuous. -/
@[fun_prop]
theorem continuous_unitaryRep (e : Φ → ℤ) (x : WeylCoord N μ) :
    Continuous fun u ↦ unitaryRep N μ e u x := by
  have h := (toCoords N μ).symm.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_kroneckerPiSchurRep N μ e (toCoords N μ x))
  refine h.congr fun u ↦ ?_
  simp [unitaryRep, Representation.transport_apply]

/-- If every `μ τ` has at most `N τ` rows, the representation `unitaryRep N μ e` is irreducible. -/
theorem isIrreducible_unitaryRep (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (e : Φ → ℤ) :
    (unitaryRep N μ e).toRepresentation.IsIrreducible := by
  rw [unitaryRep, Representation.toContRepresentation_toRepresentation]
  exact ((kroneckerPiSchurRep N μ e).transportEquiv (toCoords N μ).symm).isIrreducible
    (isIrreducible_kroneckerPiSchurRep hμ e)

/-- **Transposed matrices.** Multiplication by the Gram matrix carries the action of `u` on
coordinates to the transpose of the matrix of the transposed element `uᵀ`. Since the Gram matrix is
invertible, `unitaryRep N μ e` is equivalent to `u ↦ (prodSchurRep μ e uᵀ)ᵀ`. -/
theorem prodGramMatrix_mulVec_coords_unitaryRep (e : Φ → ℤ) (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ)
    {b : ∀ τ, GL (Fin (N τ)) ℂ} (hb : ∀ τ, (b τ).val = (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᵀ)
    (x : WeylCoord N μ) :
    prodGramMatrix ℂ N μ *ᵥ (unitaryRep N μ e u x).coords =
      (prodSchurRep μ e b).valᵀ *ᵥ (prodGramMatrix ℂ N μ *ᵥ x.coords) := by
  rw [coords_unitaryRep, mulVec_mulVec, mulVec_mulVec,
    prodGramMatrix_mul_prodSchurRep fun τ ↦ by rw [hb, Unitary.val_toUnits_apply]]

omit [DecidableEq Φ] [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] in
/-- For dominant weights `κ τ` of `GL (N τ)`, the dimension of the Weyl module of the shapes
`(κ τ).detShiftShape` is the product of Weyl's dimensions of the `κ τ`. -/
theorem finrank_detShiftShape (κ : ∀ τ, DominantWeight (N τ)) :
    Module.finrank ℂ (WeylCoord N fun τ ↦ (κ τ).detShiftShape) = ∏ τ, weylDimension (κ τ) := by
  classical
  rw [(toCoords _ _).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_pi]
  refine prod_congr rfl fun τ _ ↦ ?_
  rw [← dualWeylLattice.finrank_eq_weylDimension (R := ℂ),
    Module.finrank_eq_card_basis (dualWeylLattice.standardBasis ℂ (κ τ))]

/-! ### The vectors `extremalWeightVector` -/

section ExtremalWeightVector

variable (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (p : ∀ τ, Equiv.Perm (Fin (N τ)))

omit [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]

/-- The **extremal weight vector** of `WeylCoord N μ` for the permutations `p τ`: the vector whose
coordinates are the product evaluation vector `TauCeti.DualWeylModule.prodEvalVector` at the
permutation matrices of the `p τ`. Its coordinate at a family of tableaux is the product of the
standard minor products evaluated at these matrices. Its weight for the diagonal torus is the Weyl
conjugate `a ↦ e τ + (μ τ).rowLen (p τ a)` of the highest weight
(`TauCeti.DualWeylModule.WeylCoord.unitaryRep_extremalWeightVector_of_diagonal`). For `p = 1`
its coordinates are those of the family of highest weight tableaux
(`TauCeti.DualWeylModule.prodEvalVector_one`). -/
noncomputable def extremalWeightVector : WeylCoord N μ :=
  ofCoords (prodEvalVector μ hμ fun τ ↦ (p τ).permMatrix ℂ)

omit [DecidableEq Φ] in
/-- The coordinates of `extremalWeightVector`. -/
@[simp]
theorem coords_extremalWeightVector :
    (extremalWeightVector hμ p).coords = prodEvalVector μ hμ fun τ ↦ (p τ).permMatrix ℂ :=
  (rfl)

/-- The vectors `extremalWeightVector hμ p` are unit vectors. -/
@[simp]
theorem norm_extremalWeightVector : ‖extremalWeightVector hμ p‖ = 1 := by
  have h := norm_sq_eq (extremalWeightVector hμ p)
  rw [toCoords_apply, coords_extremalWeightVector, prodEvalVector_def, prodGramMatrix_def,
    star_prod_evalVector_permMatrix_dotProduct_kroneckerPi_gramMatrix_mulVec_self hμ p,
    Complex.one_re] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- **Coefficients at `extremalWeightVector`.** The coefficient of `unitaryRep N μ e` at the unit
vector `extremalWeightVector hμ p` is the product over `τ` of the products of principal minors of
`u τ` of the weight `a ↦ e τ + (μ τ).rowLen (p τ a)`. -/
theorem inner_extremalWeightVector_unitaryRep [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (e : Φ → ℤ) (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) :
    ⟪extremalWeightVector hμ p, unitaryRep N μ e u (extremalWeightVector hμ p)⟫_ℂ =
      ∏ τ, (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ).principalMinorProd
        fun a ↦ e τ + ((μ τ).rowLen (p τ a) : ℤ) := by
  -- `star` fixes each factor of the coordinates of `extremalWeightVector`.
  have hstar : star (extremalWeightVector hμ p).coords = (extremalWeightVector hμ p).coords := by
    funext j
    rw [Pi.star_apply, coords_extremalWeightVector, prodEvalVector_apply, star_prod]
    exact prod_congr rfl fun τ _ ↦ by
      simpa only [Pi.star_apply] using congrFun (star_evalVector_permMatrix (hμ τ) (p τ)) (j τ)
  rw [inner_eq, toCoords_apply, toCoords_apply, coords_unitaryRep, hstar,
    coords_extremalWeightVector, prodEvalVector_def, prodGramMatrix_def,
    coe_prodSchurRep_eq_kroneckerPi]
  exact prod_evalVector_permMatrix_dotProduct_kroneckerPi_gramMatrix_mulVec_kroneckerPi_schurRep
    hμ p e fun τ ↦ Unitary.toUnits (u τ)

/-- **Torus weights of `extremalWeightVector`.** If every `u τ` is the diagonal matrix of `d τ`,
then `unitaryRep N μ e u` multiplies `extremalWeightVector hμ p` by
`∏ τ, ∏ a, d τ a ^ (e τ + (μ τ).rowLen (p τ a))`. -/
theorem unitaryRep_extremalWeightVector_of_diagonal [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (e : Φ → ℤ) (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) {d : ∀ τ, Fin (N τ) → ℂ}
    (hd : ∀ τ, (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ) = diagonal (d τ)) :
    unitaryRep N μ e u (extremalWeightVector hμ p) =
      (∏ τ, ∏ a, d τ a ^ (e τ + ((μ τ).rowLen (p τ a) : ℤ))) • extremalWeightVector hμ p := by
  -- each tensor factor is a torus weight vector
  have key (τ : Φ) :
      (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) :
          Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) ℂ) *ᵥ
        evalVector (μ τ) (hμ τ) ((p τ).permMatrix ℂ) =
      (∏ a, d τ a ^ (e τ + ((μ τ).rowLen (p τ a) : ℤ))) •
        evalVector (μ τ) (hμ τ) ((p τ).permMatrix ℂ) := by
    have hd0 (a : Fin (N τ)) : d τ a ≠ 0 := norm_ne_zero_iff.1 <| by
      rw [CStarRing.norm_of_mem_unitary (Pi.mem_unitary_iff.1
        (diagonal_mem_unitary.1 (hd τ ▸ (u τ).property)) a)]
      exact one_ne_zero
    have hrep : (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) :
          Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) ℂ) =
        (∏ a, d τ a) ^ e τ • schurMatrix (μ τ) (diagonal (d τ)) := by
      simp [coe_schurRep_apply, hd]
    -- the weight without the determinant twist
    have hweight : schurMatrix (μ τ) (diagonal (d τ)) *ᵥ
          evalVector (μ τ) (hμ τ) ((p τ).permMatrix ℂ) =
        (∏ a, d τ a ^ (μ τ).rowLen (p τ a)) •
          evalVector (μ τ) (hμ τ) ((p τ).permMatrix ℂ) := by
      have hperm : schurMatrix (μ τ) ((p τ).permMatrix ℂ) *ᵥ evalVector (μ τ) (hμ τ) 1 =
          evalVector (μ τ) (hμ τ) ((p τ).permMatrix ℂ) := by
        rw [schurMatrix_mulVec_evalVector, Matrix.mul_one]
      rw [← hperm]
      exact schurMatrix_diagonal_mulVec_schurMatrix_permMatrix_mulVec
        (w := fun a ↦ (μ τ).rowLen a) (fun x ↦ by
          simpa only [diagonal_apply_eq] using schurMatrix_mulVec_evalVector_one_of_blockTriangular
            (μ τ) (hμ τ) (blockTriangular_diagonal x)) (p τ) (d τ)
    have hscalar : (∏ a, d τ a) ^ e τ * ∏ a, d τ a ^ (μ τ).rowLen (p τ a) =
        ∏ a, d τ a ^ (e τ + ((μ τ).rowLen (p τ a) : ℤ)) := by
      simp [zpow_add₀ (hd0 _), prod_mul_distrib, prod_zpow]
    rw [hrep, smul_mulVec, hweight, smul_smul, hscalar]
  ext : 1
  rw [coords_unitaryRep, coords_smul, coords_extremalWeightVector, coe_prodSchurRep_eq_kroneckerPi,
    prodEvalVector_def, kroneckerPi_mulVec_prod]
  funext j
  simp only [key, Pi.smul_apply, smul_eq_mul, prod_mul_distrib]

end ExtremalWeightVector

end TauCeti.DualWeylModule.WeylCoord
