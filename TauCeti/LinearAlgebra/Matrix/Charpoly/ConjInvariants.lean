/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
-- `Polynomial.freeMonic`, whose companion matrix is the companion section.
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
public import TauCeti.LinearAlgebra.Matrix.ConjInvariants

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic

/-!
# The conjugation invariants of square matrices are the characteristic polynomial coefficients

Let `n` be a finite index type with `d = Fintype.card n` elements. The coefficients
`c₀, …, c_{d-1}` of the characteristic polynomial of the generic matrix `(X i j)` are polynomial
functions on the square matrices `Matrix n n R` invariant under conjugation. This file shows that
they are algebraically independent over every commutative ring, and that over an infinite field
`K` they generate the ring of conjugation invariants:

`K[c₀, …, c_{d-1}] ≅ K[gl_n]^{GL_n}`

(`TauCeti.Matrix.conjInvariantsEquiv`). This is Chevalley restriction for `gl_n`: the adjoint
quotient of `gl_n` is the affine space `𝔸^d`, with quotient map the non-leading coefficients of the
characteristic polynomial, recorded from the constant coefficient upward.

Both halves use the companion matrix of the free monic polynomial
`T ^ d + c_{d-1} T ^ (d-1) + ⋯ + c₀`, indexed by `n` along `Fintype.equivFin n`, which is a section
of the characteristic polynomial map. Its characteristic
polynomial has coefficients `c₀, …, c_{d-1}`, so the coefficient map has a left inverse, the
pullback along this section. Conversely, a matrix `Z` with a cyclic vector is conjugate to the
companion matrix of its characteristic polynomial
(`Matrix.exists_mul_mul_inv_eq_reindex_companion`), so a conjugation invariant `P` and the
pullback of its restriction to companion matrices agree at `Z`. A matrix has the cyclic vector
`(1, …, 1)` when the determinant of the vectors `Z ^ k (1, …, 1)` is nonzero; this determinant is
a polynomial function of `Z` which is nonzero, because at a diagonal matrix with distinct entries
it is a Vandermonde determinant. Over an infinite field the two polynomial functions therefore
agree after multiplication by a nonzero polynomial, hence agree.

The field must be infinite, because `TauCeti.Matrix.conjInvariants` asks for invariance only at
the points with values in the field. Over `𝔽₂` in size two, `X₀₀ ^ 2 - X₀₀` vanishes at every
point, so it is a conjugation invariant. It is not a polynomial in `c₀, c₁`: over `𝔽₄ = 𝔽₂(ω)` the
matrices `diag(ω, 0)` and `diag(0, ω)` have the same characteristic polynomial, but it takes the
values `1` and `0` there.

## Main definitions

* `TauCeti.Matrix.charpolyCoeffAlgHom`: the algebra map `R[c₀, …, c_{d-1}] → R[gl_n]` sending
  `cᵢ` to the `i`-th coefficient of the characteristic polynomial of the generic matrix.
* `TauCeti.Matrix.companionSection`: the companion matrix of the free monic polynomial, a section
  of the characteristic polynomial coefficients.
* `TauCeti.Matrix.companionPullback`: restriction of polynomial functions on `gl_n` to companion
  matrices, a left inverse of `TauCeti.Matrix.charpolyCoeffAlgHom`.
* `TauCeti.Matrix.conjInvariantsEquiv`: over an infinite field, the isomorphism
  `K[c₀, …, c_{d-1}] ≃ K[gl_n]^{GL_n}`, with inverse restriction to companion matrices.

## Main results

* `TauCeti.Matrix.eval_charpolyCoeffAlgHom`: the value at a matrix `Z` of the image of `Q` is the
  value of `Q` at the coefficients of the characteristic polynomial of `Z`.
* `TauCeti.Matrix.charpolyCoeffAlgHom_injective`: the coefficients are algebraically independent.
* `TauCeti.Matrix.range_charpolyCoeffAlgHom`: over an infinite field, they generate the
  conjugation invariants.

## References

* B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §1.1,
  Théorème 1.1.1 (Chevalley restriction) and the description of the characteristic map of
  `gl_n`, arXiv:0801.0446.
-/

public section

open MvPolynomial
open scoped Matrix Polynomial

namespace TauCeti.Matrix

section CommRing

variable (R : Type*) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n]

/-- The algebra map `R[c₀, …, c_{d-1}] → R[gl_n]`, with `d = Fintype.card n`, sending the variable
`cᵢ` to the `i`-th coefficient of the characteristic polynomial of the generic matrix
`Matrix.mvPolynomialX n n R`. Over an infinite field it is an isomorphism onto the conjugation
invariants (`TauCeti.Matrix.conjInvariantsEquiv`). -/
noncomputable def charpolyCoeffAlgHom :
    MvPolynomial (Fin (Fintype.card n)) R →ₐ[R] MvPolynomial (n × n) R :=
  aeval fun i ↦ (Matrix.mvPolynomialX n n R).charpoly.coeff i

variable {R n}

/-- `TauCeti.Matrix.charpolyCoeffAlgHom` sends `cᵢ` to the `i`-th coefficient of the
characteristic polynomial of the generic matrix. -/
@[simp]
theorem charpolyCoeffAlgHom_X (i : Fin (Fintype.card n)) :
    charpolyCoeffAlgHom R n (X i) = (Matrix.mvPolynomialX n n R).charpoly.coeff i :=
  aeval_X _ _

/-- The value at a matrix `Z` of the image of `Q` under `TauCeti.Matrix.charpolyCoeffAlgHom` is the
value of `Q` at the coefficients of the characteristic polynomial of `Z`. -/
@[simp]
theorem eval_charpolyCoeffAlgHom {Z : Matrix n n R} (Q : MvPolynomial (Fin (Fintype.card n)) R) :
    eval (fun p ↦ Z p.1 p.2) (charpolyCoeffAlgHom R n Q) =
      eval (fun i : Fin (Fintype.card n) ↦ Z.charpoly.coeff i) Q := by
  simp only [charpolyCoeffAlgHom, map_aeval]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r ↦ by simp) fun i ↦ ?_
  simp only [eval₂Hom_X', eval_X]
  have hZ : Matrix.of (fun p : n × n ↦ Z p.1 p.2).curry = Z := by ext; rfl
  have h := Matrix.charpoly.univ_coeff_eval₂Hom n (RingHom.id R) (fun p ↦ Z p.1 p.2) i
  rwa [Matrix.charpoly.univ, coe_eval₂Hom, eval₂_id, hZ] at h

/-- Polynomials in the characteristic polynomial coefficients are conjugation invariant. -/
theorem charpolyCoeffAlgHom_mem_conjInvariants (Q : MvPolynomial (Fin (Fintype.card n)) R) :
    charpolyCoeffAlgHom R n Q ∈ conjInvariants R n := mem_conjInvariants_iff.2 fun g Z ↦ by
  rw [eval_charpolyCoeffAlgHom, eval_charpolyCoeffAlgHom, Matrix.coe_units_inv,
    Matrix.charpoly_units_conj]

/-! ### The companion section -/

variable (R n) in
/-- The companion section: the companion matrix of the free monic polynomial
`T ^ d + c_{d-1} T ^ (d-1) + ⋯ + c₀` (`Polynomial.freeMonic`), `d = Fintype.card n`, with
coefficients the variables `c = (c₀, …, c_{d-1})`, indexed by `n` along `Fintype.equivFin n`.
Its characteristic polynomial is the free monic polynomial, so it is a section of the
characteristic polynomial coefficients. -/
noncomputable def companionSection [Nontrivial R] :
    Matrix n n (MvPolynomial (Fin (Fintype.card n)) R) :=
  let e := (finCongr (Polynomial.natDegree_freeMonic R _)).trans (Fintype.equivFin n).symm
  Matrix.reindex e e (Polynomial.freeMonic R (Fintype.card n)).companion

variable (R n) in
/-- The pullback of polynomial functions on `gl_n` along the companion section
`TauCeti.Matrix.companionSection`, which sends `c = (c₀, …, c_{d-1})`, `d = Fintype.card n`, to the
companion matrix of the free monic polynomial `T ^ d + c_{d-1} T ^ (d-1) + ⋯ + c₀`. It is a left
inverse of `TauCeti.Matrix.charpolyCoeffAlgHom`
(`TauCeti.Matrix.companionPullback_comp_charpolyCoeffAlgHom`), and over an infinite field it
induces the inverse of `TauCeti.Matrix.conjInvariantsEquiv`. -/
noncomputable def companionPullback [Nontrivial R] :
    MvPolynomial (n × n) R →ₐ[R] MvPolynomial (Fin (Fintype.card n)) R :=
  aeval fun p ↦ companionSection R n p.1 p.2

omit [DecidableEq n] in
/-- The companion section `TauCeti.Matrix.companionSection` is the companion matrix of the free
monic polynomial `Polynomial.freeMonic`, indexed by `n` along `Fintype.equivFin n`. -/
theorem companionSection_eq_reindex [Nontrivial R] :
    companionSection R n =
      Matrix.reindex
        ((finCongr (Polynomial.natDegree_freeMonic R _)).trans (Fintype.equivFin n).symm)
        ((finCongr (Polynomial.natDegree_freeMonic R _)).trans (Fintype.equivFin n).symm)
        (Polynomial.freeMonic R (Fintype.card n)).companion := by
  rw [companionSection]

omit [DecidableEq n] in
/-- `TauCeti.Matrix.companionPullback` sends the variable `X (a, b)` to the `(a, b)` entry of the
companion section. -/
@[simp]
theorem companionPullback_X [Nontrivial R] (p : n × n) :
    companionPullback R n (X p) = companionSection R n p.1 p.2 :=
  aeval_X _ _

omit [DecidableEq n] in
/-- `TauCeti.Matrix.companionPullback` sends the generic matrix to the companion section. -/
@[simp]
theorem mvPolynomialX_map_companionPullback [Nontrivial R] :
    (Matrix.mvPolynomialX n n R).map (companionPullback R n) = companionSection R n := by
  ext a b
  simp

/-- The characteristic polynomial of the companion section `TauCeti.Matrix.companionSection` is the
free monic polynomial `Polynomial.freeMonic`. -/
@[simp]
theorem charpoly_companionSection [Nontrivial R] :
    (companionSection R n).charpoly = Polynomial.freeMonic R (Fintype.card n) := by
  rw [companionSection_eq_reindex, Matrix.charpoly_reindex,
    Polynomial.charpoly_companion (Polynomial.monic_freeMonic R _)]

omit [DecidableEq n] in
/-- `TauCeti.Matrix.companionPullback` is restriction to companion matrices: its value at the
coefficients of a polynomial `q` of degree `Fintype.card n` is the value of the original polynomial
at the companion matrix of `q`, indexed by `n` along `Fintype.equivFin n`. -/
theorem eval_coeff_companionPullback [Nontrivial R] (q : R[X])
    (hq : q.natDegree = Fintype.card n) (P : MvPolynomial (n × n) R) :
    eval (fun i : Fin (Fintype.card n) ↦ q.coeff i) (companionPullback R n P) =
      eval (fun p ↦ Matrix.reindex ((finCongr hq).trans (Fintype.equivFin n).symm)
        ((finCongr hq).trans (Fintype.equivFin n).symm) q.companion p.1 p.2) P := by
  simp only [companionPullback, map_aeval]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r ↦ by simp) fun p ↦ ?_
  simp [companionSection_eq_reindex, Polynomial.coeff_freeMonic, Polynomial.natDegree_freeMonic, hq,
    apply_ite (eval _)]

/-- The companion section is a section of the characteristic polynomial coefficients, so
`TauCeti.Matrix.companionPullback` is a left inverse of `TauCeti.Matrix.charpolyCoeffAlgHom`. -/
@[simp]
theorem companionPullback_comp_charpolyCoeffAlgHom [Nontrivial R] :
    (companionPullback R n).comp (charpolyCoeffAlgHom R n) = AlgHom.id R _ := by
  ext i : 1
  have h := congrArg (·.coeff i)
    (Matrix.charpoly_map (Matrix.mvPolynomialX n n R) (companionPullback R n).toRingHom)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvPolynomialX_map_companionPullback,
    charpoly_companionSection, Polynomial.coeff_map] at h
  simpa [Polynomial.coeff_freeMonic] using h.symm

/-- `TauCeti.Matrix.companionPullback` undoes `TauCeti.Matrix.charpolyCoeffAlgHom`. -/
@[simp]
theorem companionPullback_charpolyCoeffAlgHom [Nontrivial R]
    (Q : MvPolynomial (Fin (Fintype.card n)) R) :
    companionPullback R n (charpolyCoeffAlgHom R n Q) = Q :=
  AlgHom.congr_fun companionPullback_comp_charpolyCoeffAlgHom Q

/-- **The characteristic polynomial coefficients are algebraically independent.** Over every
commutative ring, `TauCeti.Matrix.charpolyCoeffAlgHom` is injective: the restriction to companion
matrices is a left inverse. -/
theorem charpolyCoeffAlgHom_injective : Function.Injective (charpolyCoeffAlgHom R n) := by
  nontriviality R
  exact Function.LeftInverse.injective companionPullback_charpolyCoeffAlgHom

end CommRing

section Field

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

variable (K n) in
/-- The determinant of the vectors `Z ^ k (1, …, 1)`, `k < Fintype.card n`, as a polynomial
function of `Z`: a matrix at which it does not vanish has the cyclic vector `(1, …, 1)`. -/
private noncomputable def krylovDet : MvPolynomial (n × n) K :=
  (Matrix.of fun a b : n ↦
    ((Matrix.mvPolynomialX n n K ^ (Fintype.equivFin n b : ℕ)) *ᵥ (fun _ ↦ 1)) a).det

private theorem eval_krylovDet {Z : Matrix n n K} :
    eval (fun p ↦ Z p.1 p.2) (krylovDet K n) =
      (Matrix.of fun a b : n ↦ ((Z ^ (Fintype.equivFin n b : ℕ)) *ᵥ (fun _ ↦ 1)) a).det := by
  rw [krylovDet, RingHom.map_det]
  congr 1
  ext a b
  simp [Matrix.mulVec, dotProduct]

/-- At a diagonal matrix with distinct entries the polynomial `krylovDet` is a Vandermonde
determinant, so it is a nonzero polynomial over an infinite field. -/
private theorem krylovDet_ne_zero [Infinite K] : krylovDet K n ≠ 0 := by
  intro h
  set e := Fintype.equivFin n
  let t : n → K := fun a ↦ Infinite.natEmbedding K (e a)
  have ht : Function.Injective (t ∘ e.symm) := fun i j hij ↦ by
    simpa [t, Fin.val_inj] using hij
  have h0 := congrArg (eval fun p ↦ Matrix.diagonal t p.1 p.2) h
  rw [eval_krylovDet, map_zero] at h0
  have hV : (Matrix.of fun a b : n ↦ ((Matrix.diagonal t ^ (e b : ℕ)) *ᵥ (fun _ ↦ 1)) a) =
      Matrix.reindex e.symm e.symm (Matrix.vandermonde (t ∘ e.symm)) := by
    ext a b
    simp [Matrix.diagonal_pow, Matrix.mulVec_diagonal, Matrix.vandermonde_apply]
  rw [hV, Matrix.det_reindex_self] at h0
  exact Matrix.det_vandermonde_ne_zero_iff.2 ht h0

/-- A conjugation invariant agrees with the pullback of its restriction to companion matrices at
every matrix with the cyclic vector `(1, …, 1)`. -/
private theorem eval_charpolyCoeffAlgHom_companionPullback {P : MvPolynomial (n × n) K}
    (hP : P ∈ conjInvariants K n) {Z : Matrix n n K}
    (hZ : eval (fun p ↦ Z p.1 p.2) (krylovDet K n) ≠ 0) :
    eval (fun p ↦ Z p.1 p.2) (charpolyCoeffAlgHom K n (companionPullback K n P)) =
      eval (fun p ↦ Z p.1 p.2) P := by
  have hd : Z.charpoly.natDegree = Fintype.card n := Matrix.charpoly_natDegree_eq_dim Z
  rw [eval_charpolyCoeffAlgHom, eval_coeff_companionPullback Z.charpoly hd]
  set e₁ : Fin Z.charpoly.natDegree ≃ n := (finCongr hd).trans (Fintype.equivFin n).symm
  rw [eval_krylovDet] at hZ
  have hli := Matrix.linearIndependent_cols_of_det_ne_zero hZ
  have hcol : (Matrix.of fun a b : n ↦ ((Z ^ (Fintype.equivFin n b : ℕ)) *ᵥ (fun _ ↦ 1)) a).col =
      fun b ↦ (Z ^ (Fintype.equivFin n b : ℕ)) *ᵥ (fun _ ↦ 1) := by
    ext b a
    simp [Matrix.col_apply]
  rw [hcol] at hli
  have hv : LinearIndependent K fun k : Fin Z.charpoly.natDegree ↦
      (Z ^ (k : ℕ)) *ᵥ (fun _ ↦ (1 : K)) := by
    convert hli.comp e₁ e₁.injective using 1
    ext k : 1
    simp [e₁]
  obtain ⟨g, hg⟩ := Z.exists_mul_mul_inv_eq_reindex_companion e₁ hv
  rw [← hg]
  exact mem_conjInvariants_iff.1 hP g Z

/-- Over an infinite field, a conjugation invariant is the image under
`TauCeti.Matrix.charpolyCoeffAlgHom` of its restriction to companion matrices. -/
private theorem charpolyCoeffAlgHom_companionPullback [Infinite K] {P : MvPolynomial (n × n) K}
    (hP : P ∈ conjInvariants K n) : charpolyCoeffAlgHom K n (companionPullback K n P) = P := by
  -- Multiply by `krylovDet`: the identity then holds at every point.
  refine mul_left_cancel₀ (krylovDet_ne_zero (K := K) (n := n)) (MvPolynomial.funext fun x ↦ ?_)
  set Z : Matrix n n K := Matrix.of fun i j ↦ x (i, j)
  have hx : x = fun p ↦ Z p.1 p.2 := by
    ext p
    simp [Z]
  rw [map_mul, map_mul, hx]
  by_cases h : eval (fun p ↦ Z p.1 p.2) (krylovDet K n) = 0
  · rw [h, zero_mul, zero_mul]
  · rw [eval_charpolyCoeffAlgHom_companionPullback hP h]

/-- **Chevalley restriction for `gl_n`.** Over an infinite field, the polynomial functions on square
matrices invariant under conjugation are exactly the polynomials in the coefficients of the
characteristic polynomial of the generic matrix. -/
theorem range_charpolyCoeffAlgHom [Infinite K] :
    (charpolyCoeffAlgHom K n).range = conjInvariants K n :=
  le_antisymm (by rintro _ ⟨Q, rfl⟩; exact charpolyCoeffAlgHom_mem_conjInvariants Q)
    fun _ hP ↦ ⟨_, charpolyCoeffAlgHom_companionPullback hP⟩

variable (K n) in
/-- **The adjoint quotient of `gl_n` is affine space.** Over an infinite field `K`,
`TauCeti.Matrix.charpolyCoeffAlgHom` is an isomorphism from the polynomial ring
`K[c₀, …, c_{d-1}]`, `d = Fintype.card n`, onto the conjugation-invariant polynomial functions on
square matrices. -/
noncomputable def conjInvariantsEquiv [Infinite K] :
    MvPolynomial (Fin (Fintype.card n)) K ≃ₐ[K] conjInvariants K n :=
  (AlgEquiv.ofInjective _ charpolyCoeffAlgHom_injective).trans
    (Subalgebra.equivOfEq _ _ range_charpolyCoeffAlgHom)

@[simp]
theorem coe_conjInvariantsEquiv_apply [Infinite K] (Q : MvPolynomial (Fin (Fintype.card n)) K) :
    (conjInvariantsEquiv K n Q : MvPolynomial (n × n) K) = charpolyCoeffAlgHom K n Q := by
  simp [conjInvariantsEquiv]

/-- The inverse of `TauCeti.Matrix.conjInvariantsEquiv` is restriction to companion matrices,
`TauCeti.Matrix.companionPullback`. -/
@[simp]
theorem conjInvariantsEquiv_symm_apply [Infinite K] (P : conjInvariants K n) :
    (conjInvariantsEquiv K n).symm P = companionPullback K n P :=
  (conjInvariantsEquiv K n).symm_apply_eq.mpr <| Subtype.ext <|
    (charpolyCoeffAlgHom_companionPullback P.property).symm

end Field

end TauCeti.Matrix
