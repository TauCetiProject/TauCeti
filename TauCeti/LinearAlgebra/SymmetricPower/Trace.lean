/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.NumberTheory.LucasSequence.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.Charpoly.FinrankTwo
import TauCeti.LinearAlgebra.SymmetricPower.Charpoly
import TauCeti.LinearAlgebra.SymmetricPower.Coordinates
import TauCeti.NumberTheory.LucasSequence.Specializations
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Traces on symmetric powers

The trace of the endomorphism `Sym^n f` induced on the `n`-th symmetric power by an endomorphism
`f` of a finite free module is a universal polynomial in the matrix entries of `f`: the matrix of
`Sym^n f` in the basis `Module.Basis.symmetricPower` is read off from the coordinates of pure
symmetric tensors. Consequently it is compatible with every ring homomorphism
(`RingHom.map_trace_symmetricPower_map`), which is how a trace computed over one ring, after
extension of scalars, is transported to another.

In rank two the trace of `Sym^n f` depends only on the trace `t` and the determinant `d` of `f`,
through the sequence `h₀ = 1`, `h₁ = t`, `h_{n+2} = t h_{n+1} - d h_n`, which is the Lucas sequence
`TauCeti.lucasU t d` shifted by one (`LinearMap.trace_symmetricPower_map_eq_lucasU`). If `f` has
eigenvalues `α` and `β` this is `∑_{i ≤ n} αⁱ β^{n-i}`, the complete homogeneous symmetric
polynomial `h_n(α, β)`. Over an algebraically closed field this is the sum of the eigenvalues
`α^{n-j} β^j` of `Sym^n f` (`LinearMap.map_charpoly_symmetricPower_map`), whether or not `f` is
diagonalizable, and the identity holds over every commutative ring. It is proved for the generic
matrix over `ℤ[a, b, c, d]`, after extension of scalars to an algebraic closure of its fraction
field, and then specialized along the ring homomorphism evaluating the generic entries.

These are the traces of the symmetric powers of the rank-two Kloosterman sheaf, whose Frobenius at
a point has trace `-Kl₂(a)` and determinant `q`; their sum over `a` is the symmetric-power moment
of Kloosterman sums.

## Main results

* `RingHom.map_trace_symmetricPower_map`: if the matrix of `f'` is the image of the matrix of `f`
  under a ring homomorphism `g`, then `g` carries the trace of `Sym^n f` to that of `Sym^n f'`.
* `LinearMap.trace_symmetricPower_map_eq_lucasU`: for an endomorphism `f` of a free module of
  rank two, the trace of `Sym^n f` is `lucasU (trace f) (det f) (n + 1)`.

## References

* W. Fulton, J. Harris, *Representation Theory: A First Course*, Springer GTM 129 (1991),
  Exercise 6.12 and §11.1, for the characters of the symmetric powers of the standard
  representation of `GL₂`.
* J. Fresán, C. Sabbah, J.-D. Yu, *Hodge theory of Kloosterman connections*, Duke Math. J. **171**
  (2022), §1.1, for the symmetric-power traces of the rank-two Kloosterman sheaf.
-/

public section

open Module Finset
open scoped TensorProduct

/-- **The trace on a symmetric power is compatible with ring homomorphisms.** Let `f` and `f'` be
endomorphisms of modules with finite bases `b` and `b'` indexed by the same type, over commutative
semirings `R` and `S`. If `g : R →+* S` carries the matrix of `f` in `b` to the matrix of `f'` in
`b'`, then `g` carries the trace of `Sym^n f` to the trace of `Sym^n f'`. -/
theorem RingHom.map_trace_symmetricPower_map {R S M N κ : Type*} [CommSemiring R]
    [CommSemiring S] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N] [Fintype κ]
    [DecidableEq κ] (g : R →+* S) (b : Basis κ R M) (b' : Basis κ S N) (f : M →ₗ[R] M)
    (f' : N →ₗ[S] N) (h : (LinearMap.toMatrix b b f).map g = LinearMap.toMatrix b' b' f')
    (n : ℕ) :
    g (LinearMap.trace R (Sym[R]^n M) (SymmetricPower.map (ι := Fin n) f)) =
      LinearMap.trace S (Sym[S]^n N) (SymmetricPower.map (ι := Fin n) f') := by
  rw [LinearMap.trace_eq_matrix_trace R (b.symmetricPower n),
    LinearMap.trace_eq_matrix_trace S (b'.symmetricPower n),
    ← g.map_toMatrix_symmetricPower_map b b' f f' h n, AddMonoidHom.map_trace]

namespace SymmetricPower

open TauCeti

section RankTwo

variable {R : Type*} [CommRing R]

/-- Over an algebraically closed field, the trace of the symmetric powers of a `2 × 2` matrix is
given by the Lucas sequence of its trace and determinant: it is the sum of the eigenvalues
`α ^ (n - j) β ^ j` of `Sym^n A` (`LinearMap.map_charpoly_symmetricPower_map`), whether or not `A`
is diagonalizable. -/
private theorem trace_map_toLin'_eq_lucasU_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) K) (n : ℕ) :
    LinearMap.trace K (Sym[K]^n (Fin 2 → K)) (map (ι := Fin n) (Matrix.toLin' A)) =
      lucasU A.trace A.det (n + 1) := by
  -- the two roots `α` and `β` of the characteristic polynomial `(X - α) (X - β)`
  obtain ⟨α, β, hchar, hαβ, htr⟩ :=
    A.mulVecLin.exists_map_charpoly_eq_mul_of_finrank_eq_two K (by simp)
  have hsym := A.mulVecLin.map_charpoly_symmetricPower_map (by simp) hchar n
  rw [Algebra.algebraMap_self, Polynomial.map_id] at hsym
  rw [Algebra.algebraMap_self, RingHom.id_apply, Matrix.det_mulVecLin] at hαβ
  rw [Algebra.algebraMap_self, RingHom.id_apply, Matrix.trace_mulVecLin_eq] at htr
  -- the trace of `Sym^n A` is the sum of the roots `α ^ (n - j) β ^ j` of its charpoly
  rw [Matrix.toLin'_apply', Module.End.trace_eq_sum_roots_charpoly_of_splits
      (IsAlgClosed.splits _), hsym, Polynomial.roots_prod_X_sub_C_map, Finset.sum_map_val, htr,
    hαβ, add_comm α, mul_comm α, lucasU_add_mul_succ]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The defect `trace (Sym^n A) - lucasU (trace A) (det A) (n + 1)` of a `2 × 2` matrix is
compatible with ring homomorphisms. -/
private theorem map_trace_map_toLin'_sub_lucasU {S : Type*} [CommRing S] (g : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    g (LinearMap.trace R (Sym[R]^n (Fin 2 → R)) (map (ι := Fin n) (Matrix.toLin' A)) -
        lucasU A.trace A.det (n + 1)) =
      LinearMap.trace S (Sym[S]^n (Fin 2 → S)) (map (ι := Fin n) (Matrix.toLin' (A.map g))) -
        lucasU (A.map g).trace (A.map g).det (n + 1) := by
  rw [map_sub, g.map_trace_symmetricPower_map (Pi.basisFun _ _) (Pi.basisFun _ _)
      (Matrix.toLin' A) (Matrix.toLin' (A.map g)) (by simp) n,
    map_lucasU, AddMonoidHom.map_trace g, RingHom.map_det, RingHom.mapMatrix_apply]

/-- The rank-two trace formula for a `2 × 2` matrix over an arbitrary commutative ring, obtained
from the generic matrix over `ℤ[a, b, c, d]`: this ring embeds in an algebraically closed field,
where the formula holds for every matrix. -/
private theorem trace_map_toLin'_eq_lucasU (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    LinearMap.trace R (Sym[R]^n (Fin 2 → R)) (map (ι := Fin n) (Matrix.toLin' A)) =
      lucasU A.trace A.det (n + 1) := by
  let P := MvPolynomial (Fin 2 × Fin 2) ℤ
  let X := Matrix.mvPolynomialX (Fin 2) (Fin 2) ℤ
  let K := AlgebraicClosure (FractionRing P)
  let ι : P →+* K := (algebraMap (FractionRing P) K).comp (algebraMap P _)
  have hι : Function.Injective ι := fun x y h ↦
    IsFractionRing.injective P (FractionRing P) ((algebraMap _ K).injective h)
  -- the generic case, checked after embedding in an algebraically closed field
  have hX : LinearMap.trace P (Sym[P]^n (Fin 2 → P)) (map (ι := Fin n) (Matrix.toLin' X)) -
      lucasU X.trace X.det (n + 1) = 0 := by
    refine hι ?_
    rw [map_trace_map_toLin'_sub_lucasU, map_zero, sub_eq_zero]
    exact trace_map_toLin'_eq_lucasU_of_isAlgClosed _ n
  -- specialize the generic entries to those of `A`
  let g := MvPolynomial.eval₂Hom (Int.castRingHom R) fun p : Fin 2 × Fin 2 ↦ A p.1 p.2
  have hg : X.map g = A := Matrix.mvPolynomialX_map_eval₂ _ A
  rw [← sub_eq_zero, ← hg, ← map_trace_map_toLin'_sub_lucasU, hX, map_zero]

end RankTwo

end SymmetricPower

/-- **The trace on the symmetric powers of a rank-two module.** For an endomorphism `f` of a free
module of rank two over a commutative ring, the trace of the induced endomorphism of the `n`-th
symmetric power is `lucasU (trace f) (det f) (n + 1)`, the value `h_n(t, d)` of the sequence
`h₀ = 1`, `h₁ = t`, `h_{n+2} = t h_{n+1} - d h_n` at the trace `t` and determinant `d` of `f`.
When `f` has eigenvalues `α` and `β` this is `∑_{i ≤ n} αⁱ β^{n-i}`
(`TauCeti.lucasU_add_mul_succ`), not `(α + β) ^ n`. -/
theorem LinearMap.trace_symmetricPower_map_eq_lucasU {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] (f : M →ₗ[R] M) (hM : Module.finrank R M = 2) (n : ℕ) :
    LinearMap.trace R (Sym[R]^n M) (SymmetricPower.map (ι := Fin n) f) =
      TauCeti.lucasU (LinearMap.trace R M f) (LinearMap.det f) (n + 1) := by
  have : Nontrivial R := by
    by_contra hR
    rw [not_nontrivial_iff_subsingleton] at hR
    have := Module.subsingleton R M
    simp at hM
  have : Module.Finite R M := Module.finite_of_finrank_eq_succ hM
  let b := Module.finBasisOfFinrankEq R M hM
  let A := LinearMap.toMatrix b b f
  rw [← RingHom.id_apply (LinearMap.trace R _ _),
    (RingHom.id R).map_trace_symmetricPower_map b (Pi.basisFun R (Fin 2)) f (Matrix.toLin' A)
      (by simp [A]),
    SymmetricPower.trace_map_toLin'_eq_lucasU, LinearMap.trace_eq_matrix_trace R b,
    ← LinearMap.det_toMatrix b]
