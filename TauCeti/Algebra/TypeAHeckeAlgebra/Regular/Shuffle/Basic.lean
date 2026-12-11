/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Regular.Matrix
public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Matrix
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# The shuffle action on the regular shuffle carrier

The shuffle module `Sh_k(H_l^reg)` of the left regular module of the Hecke algebra on `l`
strands is realized on the fixed carrier indexed by `ShuffleMask k l × Equiv.Perm (Fin l)`: a
mask together with a PBW index. In these coordinates the generators `g_i = √Q T_i` of the Hecke
algebra on `k + l` strands have the explicit matrices
`TauCeti.TypeAHeckeAlgebra.regularShuffleMatrix k l Q i`, which are symmetric and continuous in
`Q`, including through `Q = 1`. For every positive `q` the whole shuffle action is the algebra
map `TauCeti.TypeAHeckeAlgebra.regularShuffleRep k l q`, sending `g_i` to the matrix at `Q = q ^ 2`
and the reversal anti-automorphism to the transpose.

The projections on this carrier and their rank constancy are in
`TauCeti.Algebra.TypeAHeckeAlgebra.Regular.Shuffle.Projector`.

## References

* H. Wenzl, *Hecke algebras of type A and subfactors*, Invent. Math. 92 (1988), 349–383,
  Section 2.
* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open Matrix

section Generators

variable (k l : ℕ)

/-- The matrix of `g_i = √Q T_i` on the regular shuffle carrier: the shuffle matrix whose rest
matrices are the left regular Hecke matrices at `√Q`. -/
noncomputable def regularShuffleMatrix (Q : ℝ) (i : Fin (k + l - 1)) :
    Matrix (ShuffleMask k l × Equiv.Perm (Fin l)) (ShuffleMask k l × Equiv.Perm (Fin l)) ℝ :=
  shuffleMatrix k (Real.sqrt Q) ((permCoxeterSystem l).heckeLeftMatrix (Real.sqrt Q)) i

/-- The regular shuffle matrices are the shuffle matrices of the left regular matrices. -/
theorem regularShuffleMatrix_def (Q : ℝ) (i : Fin (k + l - 1)) :
    regularShuffleMatrix k l Q i =
      shuffleMatrix k (Real.sqrt Q) ((permCoxeterSystem l).heckeLeftMatrix (Real.sqrt Q)) i :=
  (rfl)

/-- The regular shuffle matrices depend continuously on `Q`, including at `Q = 1`. -/
@[fun_prop]
theorem continuous_regularShuffleMatrix (i : Fin (k + l - 1)) :
    Continuous fun Q : ℝ => regularShuffleMatrix k l Q i :=
  continuous_shuffleMatrix Real.continuous_sqrt
    (fun j => (permCoxeterSystem l).continuous_heckeLeftMatrix_sqrt j) i

/-- The regular shuffle matrices are symmetric. -/
@[simp]
theorem transpose_regularShuffleMatrix (Q : ℝ) (i : Fin (k + l - 1)) :
    (regularShuffleMatrix k l Q i)ᵀ = regularShuffleMatrix k l Q i :=
  transpose_shuffleMatrix _ (fun j => (permCoxeterSystem l).transpose_heckeLeftMatrix _ j) i

/-- The shuffle action on the left regular module, in the product of the mask basis and the
PBW basis. -/
noncomputable def regularShuffleRep (q : ℝˣ) :
    TypeAHeckeAlgebra ℝ q (k + l) →ₐ[ℝ]
      Matrix (ShuffleMask k l × Equiv.Perm (Fin l)) (ShuffleMask k l × Equiv.Perm (Fin l)) ℝ :=
  (LinearMap.toMatrixAlgEquiv (shuffleBasis k l (basisTw q (permCoxeterSystem l)))).toAlgHom.comp
    (shuffleRep k (Algebra.lmul ℝ (TypeAHeckeAlgebra ℝ q l)))

variable {k l}

/-- The entries of the regular shuffle action are PBW coordinates. -/
theorem regularShuffleRep_apply (q : ℝˣ) (x : TypeAHeckeAlgebra ℝ q (k + l))
    (a b : ShuffleMask k l × Equiv.Perm (Fin l)) :
    regularShuffleRep k l q x a b =
      (basisTw q (permCoxeterSystem l)).repr
        (shuffleRep k (Algebra.lmul ℝ (TypeAHeckeAlgebra ℝ q l)) x
          (Pi.single b.1 (Tw q (permCoxeterSystem l) b.2)) a.1) a.2 := by
  simp [regularShuffleRep, LinearMap.toMatrixAlgEquiv_apply]

/-- At any unit parameter, the shuffle generators act by the explicit shuffle matrices. -/
theorem regularShuffleRep_T_eq_inv_smul_shuffleMatrix (q : ℝˣ) (i : Fin (k + l - 1)) :
    regularShuffleRep k l q (T q i) = (q : ℝ)⁻¹ •
      shuffleMatrix k (q : ℝ) ((permCoxeterSystem l).heckeLeftMatrix (q : ℝ)) i := by
  classical
  have h := shuffleMatrix_eq_toMatrix (k := k) (Algebra.lmul ℝ (TypeAHeckeAlgebra ℝ q l))
    (basisTw q (permCoxeterSystem l)) (G := (permCoxeterSystem l).heckeLeftMatrix (q : ℝ))
    (fun j => by
      rw [CoxeterSystem.heckeLeftMatrix_eq_leftMulMatrix, Algebra.leftMulMatrix_apply,
        map_smul]) i
  rw [h, map_smul, smul_smul, inv_mul_cancel₀ (Units.ne_zero q), one_smul]
  ext a b
  simp [regularShuffleRep, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]

/-- At a positive parameter `q`, the generator `g_i = q T_i` acts on the regular shuffle carrier
by the explicit matrix at `Q = q ^ 2`. -/
theorem regularShuffleRep_T {q : ℝˣ} (hq : 0 < (q : ℝ)) (i : Fin (k + l - 1)) :
    regularShuffleRep k l q (T q i) = (q : ℝ)⁻¹ • regularShuffleMatrix k l ((q : ℝ) ^ 2) i := by
  simpa only [regularShuffleMatrix_def, Real.sqrt_sq hq.le] using
    regularShuffleRep_T_eq_inv_smul_shuffleMatrix q i

/-- At any unit parameter the regular shuffle action intertwines reversal with transposition. -/
theorem regularShuffleRep_reverse {q : ℝˣ}
    (x : TypeAHeckeAlgebra ℝ q (k + l)) :
    regularShuffleRep k l q (reverse q x) = (regularShuffleRep k l q x)ᵀ := by
  have hx : x ∈ Algebra.adjoin ℝ (Set.range (T (n := k + l) q)) := by
    rw [adjoin_range_T]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [reverse_T, regularShuffleRep_T_eq_inv_smul_shuffleMatrix, transpose_smul,
      transpose_shuffleMatrix _ (fun j => (permCoxeterSystem l).transpose_heckeLeftMatrix _ j)]
  | algebraMap r =>
    rw [reverse_algebraMap, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_transpose]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, transpose_add]
  | mul x y _ _ hx hy => rw [reverse_mul, map_mul, map_mul, hx, hy, transpose_mul]

end Generators

end TauCeti.TypeAHeckeAlgebra
