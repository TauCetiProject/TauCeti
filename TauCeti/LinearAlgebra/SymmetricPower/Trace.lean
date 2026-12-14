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
import TauCeti.LinearAlgebra.SymmetricPower.Coordinates
import TauCeti.NumberTheory.LucasSequence.Specializations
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
polynomial `h_n(α, β)`, which `Module.Basis.trace_map_symmetricPower_of_apply` gives for a
diagonal `f`. Neither a trace nor a determinant sees whether `f` is diagonalizable, and the
identity holds over every commutative ring. It is proved for the generic matrix over
`ℤ[a, b, c, d]`, which after extension of scalars to an algebraic closure of its fraction field
has distinct eigenvalues and is therefore diagonalizable, and then specialized along the ring
homomorphism evaluating the generic entries.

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

/-- For an endomorphism diagonal in a basis of a rank-two module, with eigenvalues `a 0` and
`a 1`, the trace on `Sym^n` is `lucasU (a 0 + a 1) (a 0 * a 1) (n + 1)`. -/
private theorem trace_map_eq_lucasU_of_apply {M : Type*} [AddCommGroup M] [Module R M]
    (b : Basis (Fin 2) R M) (f : M →ₗ[R] M) (a : Fin 2 → R) (hf : ∀ i, f (b i) = a i • b i)
    (n : ℕ) :
    LinearMap.trace R (Sym[R]^n M) (map (ι := Fin n) f) =
      lucasU (a 0 + a 1) (a 0 * a 1) (n + 1) := by
  rw [b.trace_map_symmetricPower_of_apply f a n hf, lucasU_add_mul_succ_eq_eval_hsymm,
    eval_hsymm]

/-- Over an algebraically closed field, a `2 × 2` matrix whose characteristic polynomial has
nonzero discriminant has two distinct eigenvalues, hence is diagonalizable, and the trace of its
symmetric powers is given by the Lucas sequence of its trace and determinant. -/
private theorem trace_map_toLin'_eq_lucasU_of_discr_ne_zero {K : Type*} [Field K] [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A.trace ^ 2 - 4 * A.det ≠ 0) (n : ℕ) :
    LinearMap.trace K (Sym[K]^n (Fin 2 → K)) (map (ι := Fin n) (Matrix.toLin' A)) =
      lucasU A.trace A.det (n + 1) := by
  -- the two roots `α` and `β` of the characteristic polynomial `(X - α) (X - β)`
  obtain ⟨α, β, hchar, hαβ⟩ :=
    A.mulVecLin.exists_map_charpoly_eq_mul_of_finrank_eq_two K (by simp)
  rw [Algebra.algebraMap_self, Polynomial.map_id, Matrix.charpoly_mulVecLin] at hchar
  rw [Algebra.algebraMap_self, RingHom.id_apply, Matrix.det_mulVecLin, eq_comm] at hαβ
  have htr : A.trace = α + β := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, hchar, Fintype.card_fin, Nat.add_one_sub_one,
      ← zero_add 1, Polynomial.coeff_mul_X_sub_C]
    simp only [zero_add, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_one, Polynomial.coeff_C_succ]
    ring
  have hne : α ≠ β := fun h ↦ hA (by rw [htr, ← hαβ, h]; ring)
  -- an eigenvector for each root
  have heig (μ : K) (hμ : A.charpoly.IsRoot μ) :
      ∃ v, Module.End.HasEigenvector A.mulVecLin μ v :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).2
      (by rwa [Matrix.charpoly_mulVecLin])).exists_hasEigenvector
  obtain ⟨v, hv⟩ := heig α (by simp [hchar])
  obtain ⟨w, hw⟩ := heig β (by simp [hchar])
  -- the eigenvectors form a basis, in which `A` is diagonal
  have hμ : Function.Injective ![α, β] := Matrix.injective_pair_iff_ne.2 hne
  have hli : LinearIndependent K ![v, w] :=
    Module.End.eigenvectors_linearIndependent' A.mulVecLin ![α, β] hμ ![v, w]
      fun i ↦ by fin_cases i <;> assumption
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  rw [trace_map_eq_lucasU_of_apply b _ ![α, β] fun i ↦ by
    fin_cases i <;> simp [b, hv.apply_eq_smul, hw.apply_eq_smul]]
  simp [htr, hαβ]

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
where the generic matrix has nonzero discriminant. -/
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
    refine trace_map_toLin'_eq_lucasU_of_discr_ne_zero _ ?_ n
    have hdiscr : X.trace ^ 2 - 4 * X.det ≠ 0 := fun h ↦ by
      simpa [X, Matrix.trace_fin_two, Matrix.det_fin_two] using
        congrArg (MvPolynomial.eval fun p : Fin 2 × Fin 2 ↦ if p = (0, 0) then (1 : ℤ) else 0) h
    simpa [AddMonoidHom.map_trace, RingHom.map_det, map_ofNat] using (map_ne_zero_iff ι hι).2 hdiscr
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
