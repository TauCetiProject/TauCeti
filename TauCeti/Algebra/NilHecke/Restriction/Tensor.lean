/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Restriction.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Coinvariant.LastStrand
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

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
  §2.2 and Proposition 3.11.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial PolynomialCoinvariant
open scoped TensorProduct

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
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hq ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp ht
    have hc := (commute_concat_x_last z).map (coinvariantRepresentation R (n + 1))
    rw [coinvariantRepresentation_x] at hc
    -- The bundled multiplication homomorphism evaluates to the left multiplication map.
    change Commute _ (LinearMap.mulLeft R (lastStrandCoefficientMap R n
      (AdjoinRoot.root (Polynomial.X ^ (n + 1) : Polynomial R))))
    rwa [lastStrandCoefficientMap_root]
  simpa [φ] using DFunLike.congr_fun h.eq v

/-- The first nilHecke block acts on the polynomial factor of the last-strand model. -/
theorem blockMap_smul_lastStrandTensorEquiv_tmul (a : NilHeckeAlgebra R n)
    (p : MvPolynomial (Fin n) R) (q : LastStrandCoefficients R n) :
    blockMap 0 n (n + 1) (by omega) a • lastStrandTensorEquiv R n (p ⊗ₜ q) =
      lastStrandTensorEquiv R n (polynomialRepresentation R n a p ⊗ₜ q) := by
  have h := smul_lastStrandCoefficientMap_mul (a ⊗ₜ (1 : NilHeckeAlgebra R 1)) q
    (mk R _ (rename Fin.castSucc p))
  simp only [tensorProduct_smul_eq_concat_smul, concat_tmul, map_one, mul_one] at h
  rw [lastStrandTensorEquiv_tmul, mul_comm, h, mul_comm,
    smul_eq_coinvariantRepresentation, coinvariantRepresentation_blockMap_mk_rename,
    lastStrandTensorEquiv_tmul]

private theorem coinvariantRepresentation_lastBlock :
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
theorem lastBlock_smul_lastStrandTensorEquiv_tmul (b : NilHeckeAlgebra R 1)
    (p : MvPolynomial (Fin n) R) (q : LastStrandCoefficients R n) :
    blockMap n 1 (n + 1) (by omega) b • lastStrandTensorEquiv R n (p ⊗ₜ q) =
      lastStrandTensorEquiv R n
        (p ⊗ₜ (AdjoinRoot.mk _ (oneStrandAlgEquiv R b) * q)) := by
  have h := DFunLike.congr_fun (coinvariantRepresentation_lastBlock (R := R) (n := n)) b
  rw [AlgHom.comp_apply] at h
  rw [smul_eq_coinvariantRepresentation, h]
  simp [lastStrandTensorEquiv_tmul, mul_left_comm]

/-- **Kato's last-strand tensor model, with both block actions.** A pure tensor of nilHecke
operators acts on the polynomial factor and the truncated factor separately. -/
theorem tensorProduct_smul_lastStrandTensorEquiv_tmul
    (a : NilHeckeAlgebra R n) (b : NilHeckeAlgebra R 1)
    (p : MvPolynomial (Fin n) R) (q : LastStrandCoefficients R n) :
    (a ⊗ₜ[R] b) • lastStrandTensorEquiv R n (p ⊗ₜ q) =
      lastStrandTensorEquiv R n (polynomialRepresentation R n a p ⊗ₜ
        (AdjoinRoot.mk _ (oneStrandAlgEquiv R b) * q)) := by
  rw [tensorProduct_smul_eq_concat_smul, concat_tmul, mul_smul,
    lastBlock_smul_lastStrandTensorEquiv_tmul, blockMap_smul_lastStrandTensorEquiv_tmul]

end TauCeti.NilHeckeAlgebra
