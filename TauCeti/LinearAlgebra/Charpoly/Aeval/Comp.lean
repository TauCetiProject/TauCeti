/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The characteristic polynomial of a polynomial in a matrix

For a square matrix `Y` over a commutative ring and a polynomial `q`, the characteristic
polynomial of `Y` divides `χ ∘ q`, where `χ` is the characteristic polynomial of `q(Y)`: in
matrices over `R[X]` the matrix `X - Y` divides `q(X) - q(Y)`, and determinants are
multiplicative. In particular, if `q(f)` is nilpotent then the characteristic polynomial of `f`
divides `q ^ rank`. As a consequence, an endomorphism `f` of a finite-dimensional vector space with
`P(f)` nilpotent, for an irreducible monic `P`, has characteristic polynomial a power of `P`. This
remains true when `P` has coefficients in a subfield `K` of the field of scalars `L`, provided the
characteristic polynomial of `f` also has coefficients in `K`: over `L` the polynomial `P` may
factor, but then all of its factors occur with the same multiplicity.

## Main results

* `Matrix.charpoly_dvd_charpoly_aeval_comp`, `LinearMap.charpoly_dvd_charpoly_aeval_comp`: the
  characteristic polynomial of `Y` divides `(q(Y)).charpoly.comp q`.
* `LinearMap.charpoly_dvd_pow_of_isNilpotent_aeval`: if `q(f)` is nilpotent, the characteristic
  polynomial of `f` divides `q ^ rank`.
* `LinearMap.exists_charpoly_eq_pow_of_isNilpotent_aeval`: if `P(f)` is nilpotent, with `P`
  monic and irreducible, the characteristic polynomial of `f` is a power of `P`.
* `LinearMap.exists_charpoly_eq_map_pow_of_mem_lifts`: the same for `P` with coefficients in a
  subfield `K`, when the characteristic polynomial of `f` has coefficients in `K`.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
  Anthropic PBC): `New.charpoly_dvd_charpoly_aeval_comp` in
  `src/Lib/General/LinearAlgebra/MatrixPolynomials.lean` (with Mathlib's
  `Polynomial.map_aeval_eq_aeval_map` in place of `New.map_aeval_matrix`), and
  `New.charpoly_eq_pow_of_isNilpotent` in `src/Lib/LocalGL/Green/CuspidalFunctions.lean`.
-/

public section

open Polynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The characteristic polynomial of `Y` divides `χ ∘ q`, with `χ` the characteristic polynomial
of `q(Y)`. -/
theorem charpoly_dvd_charpoly_aeval_comp (Y : Matrix n n R) (q : R[X]) :
    Y.charpoly ∣ (aeval Y q).charpoly.comp q := by
  -- In `R[X][X]` the polynomial `C X - X` divides `C q - q.map C`. Evaluate the outer variable at
  -- `Y`: as matrices over `R[X]`, `X - Y` divides `q(X) - q(Y)`; take determinants.
  have h_poly : (C X - X : R[X][X]) ∣ C q - q.map C := by
    simpa [eval_map] using ((q.map C).map C).sub_dvd_eval_sub (C X) X
  have h_map : (aeval Y q).map C = aeval (Y.map C) (q.map C) :=
    map_aeval_eq_aeval_map (ψ := (C : R →+* R[X]).mapMatrix)
      (RingHom.ext fun r ↦ by simp [algebraMap_eq_diagonal, Pi.algebraMap_def]) q Y
  have h_mat : charmatrix Y ∣ scalar n q - (aeval Y q).map C := by
    simpa [charmatrix, h_map, algebraMap_eq_diagonal, Pi.algebraMap_def] using
      aeval_dvd (x := Y.map C) h_poly
  have h_det : det (scalar n q - (aeval Y q).map C) = (aeval Y q).charpoly.comp q := by
    rw [← eval_charpoly, charpoly_map, eval_map, Polynomial.comp]
  simpa only [coe_detMonoidHom, h_det, ← charpoly.eq_def] using map_dvd detMonoidHom h_mat

end Matrix

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- The characteristic polynomial of `f` divides `χ ∘ q`, with `χ` the characteristic polynomial
of `q(f)`. -/
theorem charpoly_dvd_charpoly_aeval_comp (f : Module.End R M) (q : R[X]) :
    f.charpoly ∣ (aeval f q).charpoly.comp q := by
  let b := Module.Free.chooseBasis R M
  have h := (toMatrix b b f).charpoly_dvd_charpoly_aeval_comp q
  have he (g : Module.End R M) : toMatrixAlgEquiv b g = toMatrix b b g := by
    ext i j
    rw [toMatrixAlgEquiv_apply, toMatrix_apply]
  have h_aeval : aeval (toMatrix b b f) q = toMatrix b b (aeval f q) := by
    rw [← he, ← he, ← AlgEquiv.coe_toAlgHom, aeval_algHom_apply]
  rwa [charpoly_toMatrix, h_aeval, charpoly_toMatrix] at h

/-- If `q(f)` is nilpotent, the characteristic polynomial of `f` divides `q ^ rank M`. -/
theorem charpoly_dvd_pow_of_isNilpotent_aeval [IsDomain R] (f : Module.End R M) {q : R[X]}
    (h : IsNilpotent (aeval f q)) : f.charpoly ∣ q ^ Module.finrank R M := by
  simpa [h.charpoly_eq_X_pow_finrank] using f.charpoly_dvd_charpoly_aeval_comp q

/-- Let `T` be an endomorphism of a finite-dimensional `L`-vector space whose characteristic
polynomial has coefficients in a subfield `K`, and such that `p(T)` is nilpotent for an irreducible
monic `p ∈ K[X]`. Then the characteristic polynomial of `T` is `p ^ k` with `k * deg p = dim V`.
Over `L` the polynomial `p` may factor, and rationality of the characteristic polynomial forces all
of its factors over `L` to occur with the same multiplicity. -/
theorem exists_charpoly_eq_map_pow_of_mem_lifts {K L V : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module L V] [Module.Finite L V] (T : Module.End L V) {p : K[X]}
    (hp : Irreducible p) (hpm : p.Monic) (hT : IsNilpotent (aeval T (p.map (algebraMap K L))))
    (hc : T.charpoly ∈ lifts (algebraMap K L)) :
    ∃ k, T.charpoly = p.map (algebraMap K L) ^ k ∧ k * p.natDegree = Module.finrank L V := by
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hc
  -- `χ(T)` divides `p ^ dim V` over `L`, hence over `K`, and `p` is prime in `K[X]`
  have hdvd := T.charpoly_dvd_pow_of_isNilpotent_aeval hT
  rw [← hq, ← Polynomial.map_pow, map_dvd_map'] at hdvd
  obtain ⟨k, -, hk⟩ := (dvd_prime_pow hp.prime _).1 hdvd
  have hqk : q = p ^ k :=
    eq_of_monic_of_associated (monic_map_iff.1 (hq ▸ T.charpoly_monic)) (hpm.pow k) hk
  refine ⟨k, by rw [← hq, hqk, Polynomial.map_pow], ?_⟩
  rw [← T.charpoly_natDegree, ← hq, hqk, natDegree_map, hpm.natDegree_pow]

/-- If `P(f)` is nilpotent for a monic irreducible `P`, the characteristic polynomial of `f` is a
power of `P`. -/
theorem exists_charpoly_eq_pow_of_isNilpotent_aeval {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (f : Module.End K V) {P : K[X]} (hP : Irreducible P)
    (hP_monic : P.Monic) (h : IsNilpotent (aeval f P)) : ∃ j : ℕ, f.charpoly = P ^ j := by
  obtain ⟨j, hj, -⟩ := f.exists_charpoly_eq_map_pow_of_mem_lifts (L := K) hP hP_monic
    (by simpa using h) (mem_lifts_of_surjective Function.surjective_id _)
  exact ⟨j, by simpa using hj⟩

end LinearMap
