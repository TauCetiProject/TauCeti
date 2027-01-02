/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import TauCeti.Algebra.MvPolynomial.Laurent.ReversalPair
public import TauCeti.LinearAlgebra.Matrix.Compound
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GraphAutomorphism
public import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
public import TauCeti.RepresentationTheory.Tensor.DualExtension

/-!
# The exterior-power tensor-dual representation of `GL_{n+1} ⋊ W`

Let `θ(g) = Q (g⁻¹)ᵀ Q⁻¹` be the pinned graph automorphism of `GL_{n+1}(A)`, where `Q` is the signed
reversal matrix, and let a group `W` act on `GL_{n+1}(A)` through a character `ε : W → {1, -1}` and
`θ`. For the quadratic character `ε` of an unramified extension this semidirect product is the
L-group of the unitary group in `n + 1` variables. The representation `⋀ᵈ ⊗ (⋀ᵈ)*` of `GL_{n+1}(A)`
extends to the semidirect product: an element `w` with `ε w = -1` acts by the swap
`v ⊗ φ ↦ B⁻¹ φ ⊗ B v`, for the equivalence `B` of `⋀ᵈ A^{n+1}` with its dual induced by `Q`.

The trace of the extended representation at `(g, w)` with `ε w = -1` is the trace of `⋀ᵈ` at
`g θ(g)`. At a diagonal matrix with entries `t i` it is the elementary symmetric function of degree
`d` of the ratios `t i / t i.rev`. This is a Laurent polynomial in the ratios for the pairs of
indices exchanged by the reversal, and it is invariant under the signed permutations of these pairs.

## Main definitions

* `TauCeti.typeAGraphForm`: the equivalence of `A^{n+1}` with its dual given by `Q`.
* `TauCeti.extPowerTensorDualRep`: the extended exterior-power tensor-dual representation.

## Main results

* `TauCeti.typeAGraphForm_stdRep`: the equivalence carries the standard representation to the dual
  of its twist by `θ`.
* `TauCeti.toMatrix_extPowerTensorDualRep_inl`: the matrix entries are products of minors of `g` and
  `g⁻¹`.
* `TauCeti.trace_extPowerTensorDualRep`: the trace at `(g, w)` for `ε w = -1`.
* `TauCeti.trace_extPowerTensorDualRep_diagonal`: the trace at a diagonal matrix, as a sum over the
  subsets of `Fin (n + 1)` of cardinality `d`.
* `TauCeti.trace_extPowerTensorDualRep_diagonal_eq_aeval`: the trace at a diagonal matrix, as the
  value of the invariant Laurent polynomial `TauCeti.reversalEsymm`.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson-Bloch-Kato conjecture for
  Rankin-Selberg motives*, Invent. Math. 228 (2022), Appendix B.1.
-/

public section

noncomputable section

open Matrix
open scoped Kronecker TensorProduct

namespace TauCeti

universe u

variable (n d : ℕ) (A : Type u) [CommRing A] {W : Type*} [Group W]

section Form

/-- The equivalence of `A ^ (n + 1)` with its dual given by the signed reversal matrix `Q`:
`v ↦ (u ↦ (Q v) ⬝ᵥ u)`. -/
def typeAGraphForm : (Fin (n + 1) → A) ≃ₗ[A] Module.Dual A (Fin (n + 1) → A) :=
  (GeneralLinearGroup.toLin (typeAGraphConjugator n A)).toLinearEquiv.trans
    (dotProductEquiv A (Fin (n + 1)))

variable {n A}

/-- The form pairs `v` and `u` to `(Q v) ⬝ᵥ u`. -/
theorem typeAGraphForm_apply_apply (v u : Fin (n + 1) → A) :
    typeAGraphForm n A v u =
      ((typeAGraphConjugator n A : Matrix (Fin (n + 1)) (Fin (n + 1)) A) *ᵥ v) ⬝ᵥ u := by
  simp [typeAGraphForm]

/-- The form carries the standard representation to the dual of its twist by the pinned graph
automorphism. -/
theorem typeAGraphForm_stdRep (g : GL (Fin (n + 1)) A) (v : Fin (n + 1) → A) :
    typeAGraphForm n A (stdRep A (n + 1) g v) =
      (stdRep A (n + 1)).dual (typeAGraphAutomorphism n A g) (typeAGraphForm n A v) := by
  refine LinearMap.ext fun u ↦ ?_
  have hQ : ((typeAGraphConjugator n A)⁻¹ : GL (Fin (n + 1)) A).val =
      (typeAGraphConjugator n A : Matrix (Fin (n + 1)) (Fin (n + 1)) A)ᵀ := by
    rw [GeneralLinearGroup.coe_inv, typeAGraphConjugator_inv_eq_transpose]
  have hQQ : (typeAGraphConjugator n A : Matrix (Fin (n + 1)) (Fin (n + 1)) A)ᵀ *
      (typeAGraphConjugator n A : Matrix (Fin (n + 1)) (Fin (n + 1)) A) = 1 := by
    rw [← hQ, Units.inv_mul]
  have hθ : ((typeAGraphAutomorphism n A g)⁻¹ : GL (Fin (n + 1)) A).val =
      (typeAGraphConjugator n A).val * g.valᵀ * (typeAGraphConjugator n A).valᵀ := by
    rw [typeAGraphAutomorphism_apply, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv,
      ← map_inv, Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_inverseTranspose, inv_inv, hQ,
      mul_assoc]
  rw [typeAGraphForm_apply_apply, Representation.dual_apply, Module.Dual.transpose_apply,
    LinearMap.comp_apply, typeAGraphForm_apply_apply, stdRep_apply_apply, stdRep_apply_apply, hθ,
    dotProduct_mulVec, ← mulVec_transpose, transpose_mul, transpose_mul, transpose_transpose,
    transpose_transpose, mulVec_mulVec, mulVec_mulVec, mul_assoc, mul_assoc, hQQ, mul_one]

end Form

section Extension

variable (ε : W →* ℤˣ)

/-- **The extended exterior-power tensor-dual representation**: the representation `⋀ᵈ ⊗ (⋀ᵈ)*` of
`GL_{n+1}(A)`, extended to the semidirect product with a group `W` that acts through `ε` and the
pinned graph automorphism. An element `w` with `ε w = -1` acts by the swap defined by the form of
Gram matrix `Q`, and an element `w` with `ε w = 1` acts trivially. -/
def extPowerTensorDualRep : Representation A
    (GL (Fin (n + 1)) A ⋊[(typeAGraphMulAut n A).comp ε] W)
    ((⋀[A]^d (Fin (n + 1) → A)) ⊗[A] Module.Dual A (⋀[A]^d (Fin (n + 1) → A))) :=
  Representation.tprodDualExtension (extPowerRep A (n + 1) d) (typeAGraphMulAut n A)
    ((typeAGraphForm n A).exteriorPowerDual d)
    (fun g ↦ Representation.exteriorPowerDual_exteriorPower_apply
      (fun v ↦ by rw [typeAGraphMulAut_neg_one, typeAGraphForm_stdRep]) d) ε

variable {n d A ε}

/-- On `GL_{n+1}`, the representation is `⋀ᵈ ⊗ (⋀ᵈ)*`. -/
@[simp]
theorem extPowerTensorDualRep_inl (g : GL (Fin (n + 1)) A) :
    extPowerTensorDualRep n d A ε (.inl g) =
      (extPowerRep A (n + 1) d).tprod (extPowerRep A (n + 1) d).dual g :=
  Representation.tprodDualExtension_inl _ g

/-- An element `w` with `ε w = -1` acts by the swap. -/
theorem extPowerTensorDualRep_inr_of_eq_neg_one {w : W} (hw : ε w = -1) :
    extPowerTensorDualRep n d A ε (.inr w) =
      (Representation.dualSwap ((typeAGraphForm n A).exteriorPowerDual d)).toLinearMap := by
  rw [extPowerTensorDualRep, Representation.tprodDualExtension_apply_of_eq_neg_one _ (by simpa),
    SemidirectProduct.left_inr, map_one, Module.End.one_eq_id, LinearMap.id_comp]

/-- **The matrix entries are products of a minor of `g` and a minor of `g⁻¹`.** In the basis
`e_S ⊗ e_T*` given by the ordered wedges of the standard basis, the matrix of `g` is the Kronecker
product of the compound matrix of `g` and the transposed compound matrix of `g⁻¹`. -/
theorem toMatrix_extPowerTensorDualRep_inl (g : GL (Fin (n + 1)) A) :
    LinearMap.toMatrix
      (((Pi.basisFun A (Fin (n + 1))).exteriorPower d).tensorProduct
        ((Pi.basisFun A (Fin (n + 1))).exteriorPower d).dualBasis)
      (((Pi.basisFun A (Fin (n + 1))).exteriorPower d).tensorProduct
        ((Pi.basisFun A (Fin (n + 1))).exteriorPower d).dualBasis)
      (extPowerTensorDualRep n d A ε (.inl g)) =
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A).compound d ⊗ₖ
      (((g⁻¹ : GL (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) A).compound d)ᵀ := by
  have h (g : GL (Fin (n + 1)) A) : extPowerRep A (n + 1) d g =
      exteriorPower.map d (Matrix.toLin' (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A)) := by
    rw [Representation.exteriorPower_apply, stdRep_apply, toLin'_apply']
  rw [extPowerTensorDualRep_inl, Representation.toMatrix_tprod_dual, h, h,
    toMatrix_exteriorPower_map_toLin', toMatrix_exteriorPower_map_toLin']

/-- Scalar matrices act trivially: the action on the exterior power cancels the dual action. -/
theorem extPowerTensorDualRep_inl_scalar (u : Aˣ) :
    extPowerTensorDualRep n d A ε (.inl (GeneralLinearGroup.scalar (Fin (n + 1)) u)) = 1 := by
  rw [extPowerTensorDualRep_inl]
  refine Representation.tprod_dual_apply_of_eq_smul (c := (u : A) ^ d) ?_
  rw [Representation.exteriorPower_apply, show stdRep A (n + 1) _ = (u : A) • LinearMap.id from
    LinearMap.ext fun v ↦ by simp [GeneralLinearGroup.scalar],
    exteriorPower.map_smul_eq_pow_smul, exteriorPower.map_id]
  rfl

/-- For `d = 0`, the representation is trivial. In particular every `w` acts with sign `1`. -/
theorem extPowerTensorDualRep_zero : extPowerTensorDualRep n 0 A ε = 1 :=
  Representation.tprodDualExtension_eq_one _ (exteriorPower.zeroEquiv A _)

/-- In the top degree, the representation is trivial: the determinant cancels its inverse. -/
theorem extPowerTensorDualRep_top : extPowerTensorDualRep n (n + 1) A ε = 1 :=
  Representation.tprodDualExtension_eq_one _
    (Pi.basisFun A (Fin (n + 1))).exteriorPowerTopEquiv

/-- **The trace on the component of Frobenius**: if `ε w = -1`, the trace at `(g, w)` is the trace
of `⋀ᵈ` at `g θ(g)`, for the pinned graph automorphism `θ`. -/
theorem trace_extPowerTensorDualRep {x : GL (Fin (n + 1)) A ⋊[(typeAGraphMulAut n A).comp ε] W}
    (hx : ε x.right = -1) : LinearMap.trace A _ (extPowerTensorDualRep n d A ε x) =
      (extPowerRep A (n + 1) d).character (x.left * typeAGraphAutomorphism n A x.left) := by
  rw [← typeAGraphMulAut_neg_one]
  exact Representation.character_tprodDualExtension_of_eq_neg_one _ hx

/-- **The trace on the component of Frobenius at a diagonal matrix** is the sum of the products of
the ratios `t i / t i.rev` over the subsets of cardinality `d`. -/
theorem trace_extPowerTensorDualRep_diagonal (t : Fin (n + 1) → Aˣ) {w : W} (hw : ε w = -1) :
    LinearMap.trace A _ (extPowerTensorDualRep n d A ε ⟨GeneralLinearGroup.diagonal t, w⟩) =
      ∑ S ∈ Finset.powersetCard d Finset.univ, ∏ i ∈ S, ((t i / t i.rev : Aˣ) : A) := by
  rw [trace_extPowerTensorDualRep hw, typeAGraphAutomorphism_diagGL, ← map_mul,
    char_extPowerRep_diagonal]
  simp [MvPolynomial.esymm, div_eq_mul_inv]

/-- The trace at a diagonal matrix is the value of the Laurent polynomial `reversalEsymm`, which is
invariant under signed permutations, at the ratios `t i / t i.rev` of the pairs. -/
theorem trace_extPowerTensorDualRep_diagonal_eq_aeval (t : Fin (n + 1) → Aˣ) {w : W}
    (hw : ε w = -1) :
    LinearMap.trace A _ (extPowerTensorDualRep n d A ε ⟨GeneralLinearGroup.diagonal t, w⟩) =
      LaurentRing.aeval (R := A) (fun i : ReversalPair (n + 1) ↦ t i / t (i : Fin (n + 1)).rev)
        (reversalEsymm (n + 1) A d) := by
  rw [trace_extPowerTensorDualRep_diagonal t hw, aeval_reversalEsymm]

end Extension

-- Check: in rank two, the swap sends `e₀ ⊗ e₀*` to `-(e₁ ⊗ e₁*)`, with the sign of the pinning.
example : Representation.dualSwap (typeAGraphForm 1 A)
    ((Pi.single 0 1 : Fin 2 → A) ⊗ₜ dotProductEquiv A (Fin 2) (Pi.single 0 1)) =
      -((Pi.single 1 1 : Fin 2 → A) ⊗ₜ dotProductEquiv A (Fin 2) (Pi.single 1 1)) := by
  have h₀ : typeAGraphForm 1 A (Pi.single 0 1) = -dotProductEquiv A (Fin 2) (Pi.single 1 1) := by
    ext i
    fin_cases i <;> simp [typeAGraphForm_apply_apply]
  have h₁ : typeAGraphForm 1 A (Pi.single 1 1) = dotProductEquiv A (Fin 2) (Pi.single 0 1) := by
    ext i
    fin_cases i <;> simp [typeAGraphForm_apply_apply]
  rw [Representation.dualSwap_tmul, h₀, ← h₁, LinearEquiv.symm_apply_apply, TensorProduct.tmul_neg]

end TauCeti
