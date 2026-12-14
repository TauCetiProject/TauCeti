/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Restriction.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Coinvariant.LastStrand
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Module.TransferInstance

/-!
# The last-strand tensor model and the nilHecke action

The tensor product model of the coinvariant algebra on `n + 1` variables intertwines the
restriction to `NHₙ ⊗ NH₁`. On the first factor `NHₙ` acts by its polynomial representation;
on the truncated coefficient factor `NH₁ = R[t]` acts by multiplication. The balancing
relation is `e_r ↦ (-t)^r`, so this is a tensor product over the symmetric polynomials,
rather than over the coefficient ring.

The action formulas hold over every commutative ring, including for an empty first block.
They give the ungraded realization underlying the last-strand case of Kato's theorem.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 (background on the coinvariant representation) and Proposition 3.11 (background on
  restriction). The explicit tensor realization is constructed in `Coinvariant.LastStrand`.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial PolynomialCoinvariant
open scoped TensorProduct PolynomialCoinvariant

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The restricted nilHecke action commutes with multiplication by every truncated
last-variable coefficient. -/
theorem smul_lastStrandCoefficientMap_mul
    (z : NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R 1)
    (q : LastStrandCoefficients R n) (v : PolynomialCoinvariant R (Fin (n + 1))) :
    z • (lastStrandCoefficientMap R n q * v) = lastStrandCoefficientMap R n q * (z • v) := by
  let φ := (Algebra.lmul R (PolynomialCoinvariant R (Fin (n + 1)))).comp
    (lastStrandCoefficientMap R n)
  have hq : φ q ∈ Algebra.adjoin R
      (φ '' {AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R)}) := by
    rw [_root_.Algebra.adjoin_image_eq_range _ AdjoinRoot.adjoinRoot_eq_top]
    exact φ.mem_range_self q
  have h : Commute (coinvariantRepresentation R (n + 1) (concat n 1 z)) (φ q) := by
    rw [Set.image_singleton] at hq
    refine Algebra.commute_of_mem_adjoin_singleton_of_commute hq ?_
    have hc := (commute_concat_x_last z).map (coinvariantRepresentation R (n + 1))
    rw [coinvariantRepresentation_x] at hc
    have hφ : φ (AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R)) =
        LinearMap.mulLeft R (mk R _ (X (Fin.last n))) := by
      ext v
      simp only [φ, AlgHom.comp_apply, Algebra.coe_lmul_eq_mul,
        LinearMap.mul_apply', LinearMap.mulLeft_apply, lastStrandCoefficientMap_root]
    rwa [hφ]
  simpa [φ] using DFunLike.congr_fun h.eq v

/-- The first nilHecke block acts on the polynomial factor of the last-strand model. -/
@[simp↓]
theorem blockMap_zero_smul_lastStrandTensorEquiv_tmul (a : NilHeckeAlgebra R n)
    (p : MvPolynomial (Fin n) R) (q : LastStrandCoefficients R n) :
    blockMap 0 n (n + 1) (by omega) a • lastStrandTensorEquiv R n (p ⊗ₜ q) =
      lastStrandTensorEquiv R n (polynomialRepresentation R n a p ⊗ₜ q) := by
  have h := smul_lastStrandCoefficientMap_mul (a ⊗ₜ (1 : NilHeckeAlgebra R 1)) q
    (mk R _ (rename Fin.castSucc p))
  simp only [tensorProduct_smul_eq_concat_smul, concat_tmul, map_one, mul_one] at h
  rw [lastStrandTensorEquiv_tmul,
    mul_comm (mk R _ (rename Fin.castSucc p)) (lastStrandCoefficientMap R n q), h,
    smul_eq_coinvariantRepresentation,
    Fin.castSucc, coinvariantRepresentation_blockMap_zero_mk_rename_castAdd, ← Fin.castSucc,
    lastStrandTensorEquiv_tmul]
  exact mul_comm _ _

private theorem coinvariantRepresentation_comp_blockMap_last :
    (coinvariantRepresentation R (n + 1)).comp (blockMap n 1 (n + 1) (by omega)) =
      ((Algebra.lmul R (PolynomialCoinvariant R (Fin (n + 1)))).comp
        ((lastStrandCoefficientMap R n).comp
          (AdjoinRoot.mkₐ (Polynomial.X ^ (n + 1) : Polynomial R)))).comp
        (oneStrandAlgEquiv R).toAlgHom := by
  apply hom_ext
  · intro i
    apply LinearMap.ext
    intro v
    have hi' : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    simp [hi']
  · intro r
    exact Fin.elim0 r

/-- The last nilHecke block acts by the residue of its polynomial in the truncated factor. -/
@[simp↓]
theorem blockMap_last_smul_lastStrandTensorEquiv_tmul (b : NilHeckeAlgebra R 1)
    (p : MvPolynomial (Fin n) R) (q : LastStrandCoefficients R n) :
    blockMap n 1 (n + 1) (by omega) b • lastStrandTensorEquiv R n (p ⊗ₜ q) =
      lastStrandTensorEquiv R n
        (p ⊗ₜ (AdjoinRoot.mk _ (oneStrandAlgEquiv R b) * q)) := by
  have h := DFunLike.congr_fun (coinvariantRepresentation_comp_blockMap_last (R := R) (n := n)) b
  rw [AlgHom.comp_apply] at h
  rw [smul_eq_coinvariantRepresentation, h]
  simp [lastStrandTensorEquiv_tmul, mul_left_comm]

/-- **Action of `NHₙ ⊗ NH₁` on the last-strand tensor model.** In this ungraded formula,
a pure tensor of operators acts on the polynomial and truncated factors separately. -/
@[simp↓]
theorem tmul_smul_lastStrandTensorEquiv_tmul
    (a : NilHeckeAlgebra R n) (b : NilHeckeAlgebra R 1)
    (p : MvPolynomial (Fin n) R) (q : LastStrandCoefficients R n) :
    (a ⊗ₜ[R] b) • lastStrandTensorEquiv R n (p ⊗ₜ q) =
      lastStrandTensorEquiv R n (polynomialRepresentation R n a p ⊗ₜ
        (AdjoinRoot.mk _ (oneStrandAlgEquiv R b) * q)) := by
  rw [tensorProduct_smul_eq_concat_smul, concat_tmul, mul_smul,
    blockMap_last_smul_lastStrandTensorEquiv_tmul, blockMap_zero_smul_lastStrandTensorEquiv_tmul]

/-- The restricted nilHecke module structure transported to the last-strand tensor model.
Open the `TauCeti.NilHeckeAlgebra` scope to use this action. -/
scoped instance (R : Type*) [CommRing R] (n : ℕ) :
    Module (NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R 1) (LastStrandModel R n) :=
  (lastStrandTensorEquiv R n).toAddEquiv.module _

/-- The ungraded last-strand tensor model as a module equivalence for both nilHecke blocks. -/
def lastStrandTensorLinearEquiv (R : Type*) [CommRing R] (n : ℕ) :
    LastStrandModel R n ≃ₗ[NilHeckeAlgebra R n ⊗[R] NilHeckeAlgebra R 1]
      PolynomialCoinvariant R (Fin (n + 1)) :=
  (lastStrandTensorEquiv R n).toAddEquiv.linearEquiv _

/-- The bundled module equivalence evaluates by the underlying algebra equivalence. -/
@[simp]
theorem lastStrandTensorLinearEquiv_apply (v : LastStrandModel R n) :
    lastStrandTensorLinearEquiv R n v = lastStrandTensorEquiv R n v :=
  AddEquiv.linearEquiv_apply _ _

/-- The inverse bundled module equivalence evaluates by the inverse algebra equivalence. -/
@[simp]
theorem lastStrandTensorLinearEquiv_symm_apply (v : PolynomialCoinvariant R (Fin (n + 1))) :
    (lastStrandTensorLinearEquiv R n).symm v = (lastStrandTensorEquiv R n).symm v :=
  AddEquiv.linearEquiv_symm_apply _ _

/-- A pure tensor of nilHecke operators acts separately on the two tensor factors. -/
@[simp↓]
theorem tmul_smul_lastStrandModel_tmul
    (a : NilHeckeAlgebra R n) (b : NilHeckeAlgebra R 1)
    (p : MvPolynomial (Fin n) R) (q : LastStrandCoefficients R n) :
    (a ⊗ₜ[R] b) • (p ⊗ₜ q : LastStrandModel R n) =
      polynomialRepresentation R n a p ⊗ₜ (AdjoinRoot.mk _ (oneStrandAlgEquiv R b) * q) := by
  apply (lastStrandTensorLinearEquiv R n).injective
  rw [map_smul, lastStrandTensorLinearEquiv_apply, lastStrandTensorLinearEquiv_apply,
    tmul_smul_lastStrandTensorEquiv_tmul]

end TauCeti.NilHeckeAlgebra
