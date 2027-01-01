/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
public import TauCeti.RingTheory.Polynomial.Tschirnhaus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.NumberTheory.WeilPolynomial.Reciprocal
import TauCeti.RingTheory.AdjoinRoot.Trace
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Weil powers of a monic polynomial

For a monic polynomial `P` over a commutative ring `R` and a natural number `r`, the *Weil power*
`TauCeti.weilPower hP r` is the characteristic polynomial of multiplication by `root P ^ r` on
`AdjoinRoot P`, in the power basis `AdjoinRoot.powerBasis' hP`, and `TauCeti.weilPowerSum hP r`
is the trace of that multiplication. Both are defined over `R` without choosing roots. When `P`
splits over an integral domain `K`, with roots `α₁, …, αₙ` counted with multiplicity, the Weil
power is `∏ (X - αᵢ ^ r)` and the power sum is `∑ αᵢ ^ r` (`TauCeti.map_weilPower_of_splits`,
`TauCeti.weilPowerSum_eq_of_splits`).

If `P` is the characteristic polynomial of the Frobenius of a curve or an abelian variety over a
field with `q` elements, then `weilPower hP r` is that of the Frobenius over the extension of
degree `r`, and for a curve `q ^ r + 1 - weilPowerSum hP r` is its number of points over that
extension. On the polynomial side, the `r`-th Weil power of a Weil `q`-polynomial is a Weil
`q ^ r`-polynomial, and conversely for positive `r` (`TauCeti.isWeilPolynomial_weilPower_iff`).

## Main results

* `TauCeti.weilPower_eq_charpoly_companion_pow`, `TauCeti.weilPower_eq_resultant`: the Weil power
  is the characteristic polynomial of the `r`-th power of the companion matrix of `P`, and the
  resultant `Res_Y(P(Y), X - Y ^ r)`.
* `TauCeti.weilPower_eq_tschirnhausPolynomial`: it is the Tschirnhaus transform of `P` by `X ^ r`.
* `Polynomial.Monic.neg_one_pow_mul_coeff_zero_weilPower`: the product of the roots of the Weil
  power, read off the constant term, is the `r`-th power of that of `P`.
* `TauCeti.weilPower_one`, `TauCeti.weilPower_zero`: the first power is `P` and the zeroth is
  `(X - 1) ^ natDegree P`.
* `TauCeti.weilPower_mul`, `TauCeti.weilPower_weilPower`: Weil powers are multiplicative in `P`
  and compose by multiplying exponents.
* `TauCeti.weilPowerSum_mul`, `TauCeti.weilPowerSum_multiset_prod`: power sums turn products into
  sums.
* `TauCeti.dvd_expand_weilPower`: `P(X)` divides `P⁽ʳ⁾(X ^ r)`.
* `TauCeti.weilPower_monic_one`: every Weil power of the polynomial `1` is `1`.
* `TauCeti.aroots_weilPower`, `TauCeti.weilPowerSum_eq`: over an algebraically closed field the
  roots of the Weil power are the `r`-th powers of the roots of `P`, and the power sum is their
  sum, with multiplicity.
* `TauCeti.weilPower_eq_weilPower_iff`: over an algebraically closed field, two monic polynomials
  have the same `r`-th Weil power exactly when the `r`-th powers of their roots agree, with
  multiplicity.
* `TauCeti.prod_nthRootsFinset_comp_weilPower`: for `0 < r`,
  `∏_{μ ^ r = 1} P(μ X) = (-1) ^ ((r - 1) n) P⁽ʳ⁾(X ^ r)` over any field containing a primitive
  `r`-th root of unity, such as `ℂ`, where `n = natDegree P`.
* `TauCeti.isWeilPolynomial_weilPower_iff`: for `0 < r`, the Weil power is a Weil
  `q ^ r`-polynomial exactly when `P` is a Weil `q`-polynomial.
* `TauCeti.IsWeilSymmetric.weilPower`: for monic `P`, symmetry transports from `q` to `q ^ r`.
* `TauCeti.IsWeilPolynomial.abs_weilPowerSum_le`: the power sums of a Weil `q`-polynomial of
  degree `n` satisfy `|weilPowerSum hP r| ≤ n * √q ^ r`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. École Norm. Sup. (4) 2
  (1969), Chapter 2.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer (2009), §5.1 (the `L`-polynomial of a constant field extension).
-/

public section

namespace TauCeti

open Polynomial

variable {R : Type*} [CommRing R] {P : R[X]}

/-- The `r`-th Weil power of a monic polynomial `P`: the characteristic polynomial of
multiplication by `root P ^ r` on `AdjoinRoot P`, in the power basis `AdjoinRoot.powerBasis' hP`.
Its roots are the `r`-th powers of the roots of `P`, with multiplicity (`aroots_weilPower`). -/
noncomputable def weilPower (hP : P.Monic) (r : ℕ) : R[X] :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hP).basis (AdjoinRoot.root P ^ r)).charpoly

/-- The `r`-th power sum of the roots of a monic polynomial `P`: the trace of multiplication by
`root P ^ r` on `AdjoinRoot P`. It is the sum of the `r`-th powers of the roots of `P`, with
multiplicity (`weilPowerSum_eq`). -/
noncomputable def weilPowerSum (hP : P.Monic) (r : ℕ) : R :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hP).basis (AdjoinRoot.root P ^ r)).trace

/-- The defining formula of `weilPower`. -/
theorem weilPower_def (hP : P.Monic) (r : ℕ) :
    weilPower hP r =
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hP).basis
        (AdjoinRoot.root P ^ r)).charpoly := by
  rw [weilPower]

/-- The defining formula of `weilPowerSum`. -/
theorem weilPowerSum_def (hP : P.Monic) (r : ℕ) :
    weilPowerSum hP r =
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hP).basis
        (AdjoinRoot.root P ^ r)).trace := by
  rw [weilPowerSum]

/-- The Weil power is the characteristic polynomial of the `r`-th power of the companion matrix
of `P`. -/
theorem weilPower_eq_charpoly_companion_pow (hP : P.Monic) (r : ℕ) :
    weilPower hP r = (P.companion ^ r).charpoly := by
  rw [weilPower, map_pow, leftMulMatrix_root_eq_companion hP]
  -- The two sides differ only in the index type `Fin (powerBasis' hP).dim` of the matrix, which is
  -- `Fin P.natDegree` by definition of `AdjoinRoot.powerBasis'`.
  rfl

/-- The power sum is the algebra trace of `root P ^ r` in `AdjoinRoot P` over `R`. -/
theorem weilPowerSum_eq_trace (hP : P.Monic) (r : ℕ) :
    weilPowerSum hP r = Algebra.trace R (AdjoinRoot P) (AdjoinRoot.root P ^ r) := by
  classical
  rw [weilPowerSum, Algebra.trace_eq_matrix_trace (AdjoinRoot.powerBasis' hP).basis]

/-- The power sum is the trace of the `r`-th power of the companion matrix of `P`. -/
theorem weilPowerSum_eq_trace_companion_pow (hP : P.Monic) (r : ℕ) :
    weilPowerSum hP r = (P.companion ^ r).trace := by
  rw [weilPowerSum_eq_trace, ← AdjoinRoot.mk_X, ← map_pow,
    AdjoinRoot.trace_mk_eq_trace_aeval_companion hP, aeval_X_pow]

/-- The first Weil power of `P` is `P`. -/
@[simp]
theorem weilPower_one (hP : P.Monic) : weilPower hP 1 = P := by
  rw [weilPower_eq_charpoly_companion_pow, pow_one, charpoly_companion hP]

/-- The zeroth Weil power of `P` is `(X - 1) ^ natDegree P`. -/
@[simp]
theorem weilPower_zero (hP : P.Monic) : weilPower hP 0 = (X - 1) ^ P.natDegree := by
  rw [weilPower_eq_charpoly_companion_pow, pow_zero, Matrix.charpoly_one, Fintype.card_fin]

/-- The Weil powers of a monic polynomial are monic. -/
theorem monic_weilPower (hP : P.Monic) (r : ℕ) : (weilPower hP r).Monic :=
  Matrix.charpoly_monic _

/-- The Weil powers of `P` have the degree of `P`. -/
@[simp]
theorem natDegree_weilPower (hP : P.Monic) (r : ℕ) :
    (weilPower hP r).natDegree = P.natDegree := by
  cases subsingleton_or_nontrivial R
  · simp only [natDegree_of_subsingleton]
  · rw [weilPower_eq_charpoly_companion_pow, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- **The constant term of a Weil power.** For a monic polynomial `P` of degree `n`, the product
of the roots `(-1) ^ n * a₀` of the `r`-th Weil power is the `r`-th power of that of `P`. -/
theorem _root_.Polynomial.Monic.neg_one_pow_mul_coeff_zero_weilPower (hP : P.Monic) (r : ℕ) :
    (-1) ^ P.natDegree * (weilPower hP r).coeff 0 =
      ((-1) ^ P.natDegree * P.coeff 0) ^ r := by
  have hpow := Matrix.det_eq_sign_charpoly_coeff (P.companion ^ r)
  rw [Fintype.card_fin, ← weilPower_eq_charpoly_companion_pow hP] at hpow
  rw [← hpow, Matrix.det_pow, det_companion hP]

/-- The zeroth power sum of `P` is its degree. -/
@[simp]
theorem weilPowerSum_zero (hP : P.Monic) : weilPowerSum hP 0 = P.natDegree := by
  rw [weilPowerSum_eq_trace_companion_pow, pow_zero, Matrix.trace_one, Fintype.card_fin]

/-- The power sum is minus the next-to-leading coefficient of the Weil power. -/
theorem weilPowerSum_eq_neg_nextCoeff (hP : P.Monic) (r : ℕ) :
    weilPowerSum hP r = -(weilPower hP r).nextCoeff := by
  rw [weilPowerSum_eq_trace_companion_pow, weilPower_eq_charpoly_companion_pow,
    Matrix.trace_eq_neg_charpoly_nextCoeff]

/-- The first power sum of `P` is minus its next-to-leading coefficient. -/
@[simp]
theorem weilPowerSum_one (hP : P.Monic) : weilPowerSum hP 1 = -P.nextCoeff := by
  rw [weilPowerSum_eq_neg_nextCoeff, weilPower_one]

/-- **The Weil power as a resultant.** The `r`-th Weil power of `P` is
`Res_Y(P(Y), X - Y ^ r)`, computed in `R[X][Y]` with degree bounds `natDegree P` and `r`. -/
theorem weilPower_eq_resultant (hP : P.Monic) (r : ℕ) :
    weilPower hP r = (P.map C).resultant (C X - (X ^ r : R[X]).map C) P.natDegree r := by
  rw [weilPower_eq_charpoly_companion_pow, ← aeval_X_pow (R := R),
    Matrix.charpoly_aeval_eq_resultant _ _ (natDegree_X_pow_le r), charpoly_companion hP,
    Fintype.card_fin]

/-- **A polynomial divides its Weil power evaluated at `X ^ r`.** For the `r`-th Weil power
`P⁽ʳ⁾` of a monic polynomial `P`, the polynomial `P(X)` divides `P⁽ʳ⁾(X ^ r)`. -/
theorem dvd_expand_weilPower (hP : P.Monic) (r : ℕ) : P ∣ expand R r (weilPower hP r) := by
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, expand_aeval]
  exact Algebra.aeval_charpoly_leftMulMatrix (AdjoinRoot.powerBasis' hP).basis
    (AdjoinRoot.root P ^ r)

/-- Every Weil power of the polynomial `1` is `1`. -/
@[simp]
theorem weilPower_monic_one (r : ℕ) : weilPower (monic_one (R := R)) r = 1 :=
  eq_one_of_monic_natDegree_zero (monic_weilPower _ r) (by
    rw [natDegree_weilPower, natDegree_one])

/-- The power sums of the polynomial `1`, which has no roots, vanish. -/
@[simp]
theorem weilPowerSum_monic_one (r : ℕ) : weilPowerSum (monic_one (R := R)) r = 0 := by
  rw [weilPowerSum_eq_neg_nextCoeff, weilPower_monic_one, ← C_1, nextCoeff_C_eq_zero, neg_zero]

/-- The `r`-th Weil power of `P` is its Tschirnhaus transform by `X ^ r`. -/
theorem weilPower_eq_tschirnhausPolynomial (hP : P.Monic) (r : ℕ) :
    weilPower hP r = tschirnhausPolynomial P (X ^ r) :=
  (weilPower_eq_resultant hP r).trans
    (tschirnhausPolynomial_eq_resultant hP _ (natDegree_X_pow_le r)).symm

/-- **Composition of Weil powers.** The `s`-th Weil power of the `r`-th Weil power of `P` is its
`r * s`-th Weil power. -/
@[simp]
theorem weilPower_weilPower (hP : P.Monic) (r s : ℕ) :
    weilPower (monic_weilPower hP r) s = weilPower hP (r * s) := by
  rw [weilPower_eq_resultant, natDegree_weilPower, weilPower_eq_charpoly_companion_pow hP (r * s),
    pow_mul, ← aeval_X_pow (R := R) (x := P.companion ^ r),
    Matrix.charpoly_aeval_eq_resultant _ _ (natDegree_X_pow_le s),
    ← weilPower_eq_charpoly_companion_pow, Fintype.card_fin]

/-- **Weil powers are multiplicative.** The `r`-th Weil power of a product of monic polynomials
is the product of their `r`-th Weil powers. -/
@[simp]
theorem weilPower_mul {Q : R[X]} (hP : P.Monic) (hQ : Q.Monic) (r : ℕ) :
    weilPower (hP.mul hQ) r = weilPower hP r * weilPower hQ r := by
  nontriviality R
  have hdeg : (C X - (X ^ r : R[X]).map C).natDegree ≤ r :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_map_le.trans (natDegree_X_pow_le r)))
  have hmap (S : R[X]) : (S.map (C : R →+* R[X])).natDegree = S.natDegree :=
    natDegree_map_eq_of_injective C_injective S
  rw [weilPower_eq_resultant, weilPower_eq_resultant, weilPower_eq_resultant, hP.natDegree_mul hQ,
    Polynomial.map_mul, ← hmap P, ← hmap Q, resultant_mul_left _ _ _ _ hdeg]

/-- The power sum of the `r`-th Weil power of `P` at `s` is the power sum of `P` at `r * s`. -/
@[simp]
theorem weilPowerSum_weilPower (hP : P.Monic) (r s : ℕ) :
    weilPowerSum (monic_weilPower hP r) s = weilPowerSum hP (r * s) := by
  rw [weilPowerSum_eq_neg_nextCoeff, weilPowerSum_eq_neg_nextCoeff, weilPower_weilPower]

/-- Power sums are additive: the power sum of a product of monic polynomials is the sum of their
power sums. -/
@[simp]
theorem weilPowerSum_mul {Q : R[X]} (hP : P.Monic) (hQ : Q.Monic) (r : ℕ) :
    weilPowerSum (hP.mul hQ) r = weilPowerSum hP r + weilPowerSum hQ r := by
  rw [weilPowerSum_eq_trace, weilPowerSum_eq_trace, weilPowerSum_eq_trace,
    AdjoinRoot.trace_root_pow_mul hP hQ]

/-- The power sum of a product of monic polynomials over a multiset is the sum of their power
sums. -/
theorem weilPowerSum_multiset_prod {ι : Type*} (s : Multiset ι) {f : ι → R[X]}
    (hf : ∀ i, (f i).Monic) (r : ℕ) :
    weilPowerSum (monic_multiset_prod_of_monic s f fun i _ ↦ hf i) r =
      (s.map fun i ↦ weilPowerSum (hf i) r).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [weilPowerSum_mul (hf i) (monic_multiset_prod_of_monic s f fun i _ ↦ hf i), ih]

/-- **Base change of Weil powers.** Mapping the `r`-th Weil power of `P` along a ring
homomorphism `f` gives the `r`-th Weil power of the image of `P`. -/
@[simp]
theorem map_weilPower {S : Type*} [CommRing S] (f : R →+* S) (hP : P.Monic) (r : ℕ) :
    (weilPower hP r).map f = weilPower (hP.map f) r := by
  nontriviality S
  rw [weilPower_eq_charpoly_companion_pow, weilPower_eq_charpoly_companion_pow,
    ← Matrix.charpoly_map, Matrix.map_pow, map_companion hP, ← Matrix.coe_reindexAlgEquiv S S,
    ← map_pow, Matrix.coe_reindexAlgEquiv, Matrix.charpoly_reindex]

/-- **Base change of power sums.** Mapping the `r`-th power sum of `P` along a ring homomorphism
`f` gives the `r`-th power sum of the image of `P`. -/
@[simp]
theorem map_weilPowerSum {S : Type*} [CommRing S] (f : R →+* S) (hP : P.Monic) (r : ℕ) :
    f (weilPowerSum hP r) = weilPowerSum (hP.map f) r := by
  nontriviality S
  rw [weilPowerSum_eq_neg_nextCoeff, weilPowerSum_eq_neg_nextCoeff, ← map_weilPower, map_neg,
    nextCoeff_map_eq_of_isUnit_leadingCoeff f (by simp [monic_weilPower hP r])]

section Splits

variable {K : Type*} [CommRing K] [Algebra R K]

/-- If `P` splits over a commutative ring `K`, so does its `r`-th Weil power. -/
theorem splits_map_weilPower (hP : P.Monic) (hs : (P.map (algebraMap R K)).Splits) (r : ℕ) :
    ((weilPower hP r).map (algebraMap R K)).Splits := by
  rw [weilPower_eq_tschirnhausPolynomial]
  exact splits_map_tschirnhausPolynomial hs _

/-- If `P` splits over an integral domain `K`, the set of roots in `K` of the `r`-th Weil power of
`P` is the set of the `r`-th powers of the roots of `P`. -/
theorem rootSet_weilPower_of_splits [IsDomain K] (hP : P.Monic)
    (hs : (P.map (algebraMap R K)).Splits) (r : ℕ) :
    (weilPower hP r).rootSet K = (· ^ r) '' P.rootSet K := by
  rw [weilPower_eq_tschirnhausPolynomial, rootSet_tschirnhausPolynomial hP hs]
  simp

end Splits

section Roots

section IsDomain

variable {K : Type*} [CommRing K] [IsDomain K] [Algebra R K]

/-- If `P` splits over an integral domain `K`, the `r`-th Weil power of `P` splits over `K` as
`∏ (X - α ^ r)`, the product running over the roots `α` of `P` in `K` with multiplicity. -/
theorem map_weilPower_of_splits (hP : P.Monic) (hs : (P.map (algebraMap R K)).Splits) (r : ℕ) :
    (weilPower hP r).map (algebraMap R K) = ((P.aroots K).map fun α ↦ X - C (α ^ r)).prod := by
  have hc : (P.companion.map (algebraMap R K)).charpoly = P.map (algebraMap R K) := by
    rw [Matrix.charpoly_map, charpoly_companion hP]
  rw [weilPower_eq_charpoly_companion_pow, ← Matrix.charpoly_map, Matrix.map_pow,
    ← aeval_X_pow (R := K), Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits (hc ▸ hs), hc,
    aroots_def]
  simp

/-- If `P` splits over an integral domain `K`, the roots in `K` of the `r`-th Weil power of `P` are
the `r`-th powers of the roots of `P`, with multiplicity. -/
theorem aroots_weilPower_of_splits (hP : P.Monic) (hs : (P.map (algebraMap R K)).Splits)
    (r : ℕ) : (weilPower hP r).aroots K = (P.aroots K).map (· ^ r) := by
  have h := roots_multiset_prod_X_sub_C ((P.aroots K).map (· ^ r))
  rw [Multiset.map_map, Function.comp_def] at h
  rw [aroots_def, map_weilPower_of_splits hP hs, h]

/-- If `P` splits over an integral domain `K`, the `r`-th power sum of `P` is the sum in `K` of the
`r`-th powers of the roots of `P`, with multiplicity. -/
theorem weilPowerSum_eq_of_splits (hP : P.Monic) (hs : (P.map (algebraMap R K)).Splits)
    (r : ℕ) : algebraMap R K (weilPowerSum hP r) = ((P.aroots K).map (· ^ r)).sum := by
  rw [weilPowerSum_eq_trace, ← AdjoinRoot.mk_X, ← map_pow,
    AdjoinRoot.map_trace_mk_eq_sum_roots_of_splits _ hP hs, aroots_def]
  simp

/-- Let `P` and `Q` split over an integral domain `K` containing `R`. Their `r`-th Weil powers agree
exactly when the `r`-th powers of their roots in `K` agree, with multiplicity. -/
theorem weilPower_eq_weilPower_iff_of_splits [FaithfulSMul R K] {Q : R[X]} (hP : P.Monic)
    (hQ : Q.Monic) (hsP : (P.map (algebraMap R K)).Splits) (hsQ : (Q.map (algebraMap R K)).Splits)
    (r : ℕ) : weilPower hP r = weilPower hQ r ↔
      (P.aroots K).map (· ^ r) = (Q.aroots K).map (· ^ r) := by
  refine ⟨fun h ↦ ?_, fun h ↦ map_injective _ (FaithfulSMul.algebraMap_injective R K) ?_⟩
  · rw [← aroots_weilPower_of_splits hP hsP, ← aroots_weilPower_of_splits hQ hsQ, h]
  · simpa only [map_weilPower_of_splits hP hsP, map_weilPower_of_splits hQ hsQ,
      Multiset.map_map, Function.comp_def] using
        congrArg (fun m : Multiset K ↦ (m.map fun a ↦ X - C a).prod) h

end IsDomain

variable {K : Type*} [Field K] [Algebra R K]

/-- **The Weil power and roots of unity.** If a field `K` contains a primitive `r`-th root of
unity, with `0 < r`, then `∏_{μ ^ r = 1} P(μ X) = (-1) ^ ((r - 1) n) P⁽ʳ⁾(X ^ r)` over `K`, where
`n` is the degree of `P` and `P⁽ʳ⁾` its `r`-th Weil power. Over `ℂ`, take
`ζ = exp (2 π i / r)` (`Complex.isPrimitiveRoot_exp`). -/
theorem prod_nthRootsFinset_comp_weilPower (hP : P.Monic) {r : ℕ} (hr : 0 < r) {ζ : K}
    (hζ : IsPrimitiveRoot ζ r) :
    ∏ μ ∈ nthRootsFinset r (1 : K), (P.map (algebraMap R K)).comp (C μ * X) =
      (-1) ^ ((r - 1) * P.natDegree) * ((weilPower hP r).map (algebraMap R K)).comp (X ^ r) := by
  -- First prove the identity over an algebraic closure `L` of `K`, where `P` splits, root by root.
  let L := AlgebraicClosure K
  have hs : (P.map (algebraMap R L)).Splits := IsAlgClosed.splits _
  have hη := hζ.map_of_injective (algebraMap K L).injective
  have split : ∏ μ ∈ nthRootsFinset r (1 : L), (P.map (algebraMap R L)).comp (C μ * X) =
      (-1) ^ ((r - 1) * P.natDegree) * ((weilPower hP r).map (algebraMap R L)).comp (X ^ r) := by
    have hcard : Multiset.card (P.aroots L) = P.natDegree := by
      rw [aroots_def, ← hs.natDegree_eq_card_roots, hP.natDegree_map]
    rw [map_weilPower_of_splits hP hs, hs.eq_prod_roots_of_monic (hP.map _), ← aroots_def, ← hcard]
    exact hη.prod_nthRootsFinset_multiset_prod_comp hr _
  -- Then descend to `K`, comparing both products as products over `μ = ζ ^ j`.
  have hi : (algebraMap K L).comp (algebraMap R K) = algebraMap R L :=
    (IsScalarTower.algebraMap_eq _ _ _).symm
  rw [hη.prod_nthRootsFinset_eq_prod_range] at split
  apply map_injective (algebraMap K L) (algebraMap K L).injective
  rw [hζ.prod_nthRootsFinset_eq_prod_range]
  simp only [Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_pow,
    Polynomial.map_neg, Polynomial.map_one, Polynomial.map_map, hi, Polynomial.map_C,
    Polynomial.map_X, map_pow] at split ⊢
  exact split

variable [IsAlgClosed K]

/-- Over an algebraically closed field `K`, the roots of the `r`-th Weil power of `P` are the
`r`-th powers of the roots of `P`, with multiplicity. -/
@[simp]
theorem aroots_weilPower (hP : P.Monic) (r : ℕ) :
    (weilPower hP r).aroots K = (P.aroots K).map (· ^ r) :=
  aroots_weilPower_of_splits hP (IsAlgClosed.splits _) r

/-- Over an algebraically closed field `K`, the `r`-th power sum of `P` is the sum of the `r`-th
powers of the roots of `P`, with multiplicity. -/
theorem weilPowerSum_eq (hP : P.Monic) (r : ℕ) :
    algebraMap R K (weilPowerSum hP r) = ((P.aroots K).map (· ^ r)).sum :=
  weilPowerSum_eq_of_splits hP (IsAlgClosed.splits _) r

/-- Over an algebraically closed field `K` containing `R`, the `r`-th Weil powers of `P` and `Q`
agree exactly when the `r`-th powers of their roots agree, with multiplicity. -/
theorem weilPower_eq_weilPower_iff [FaithfulSMul R K] {Q : R[X]} (hP : P.Monic) (hQ : Q.Monic)
    (r : ℕ) : weilPower hP r = weilPower hQ r ↔
      (P.aroots K).map (· ^ r) = (Q.aroots K).map (· ^ r) :=
  weilPower_eq_weilPower_iff_of_splits hP hQ (IsAlgClosed.splits _) (IsAlgClosed.splits _) r

end Roots

/-- The `r`-th Weil power of a Weil `q`-polynomial is a Weil `q ^ r`-polynomial. -/
theorem IsWeilPolynomial.weilPower {q : ℕ} {P : ℤ[X]} (h : IsWeilPolynomial q P) (r : ℕ) :
    IsWeilPolynomial (q ^ r) (TauCeti.weilPower h.monic r) := by
  refine ⟨monic_weilPower h.monic r, fun z hz ↦ ?_⟩
  rw [aroots_weilPower (K := ℂ)] at hz
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hz
  rw [norm_pow, h.norm_eq_of_mem_aroots hα, Nat.cast_pow, Real.sqrt_pow_eq_rpow (Nat.cast_nonneg q),
    Real.pow_sqrt_eq_rpow (Nat.cast_nonneg q)]

/-- **Symmetry transports to Weil powers.** If a monic polynomial `P` is `q`-symmetric of genus
`g`, then its `r`-th Weil power is `q ^ r`-symmetric of genus `g`. -/
theorem IsWeilSymmetric.weilPower {q g : ℕ} {P : ℤ[X]} (hP : IsWeilSymmetric q g P)
    (hm : P.Monic) (r : ℕ) : IsWeilSymmetric (q ^ r) g (TauCeti.weilPower hm r) := by
  have hd : (TauCeti.weilPower hm r).natDegree = 2 * g := by
    rw [natDegree_weilPower, hP.natDegree_eq]
  have h0 : (TauCeti.weilPower hm r).coeff 0 = ((q ^ r : ℕ) : ℤ) ^ g := by
    have h := hm.neg_one_pow_mul_coeff_zero_weilPower r
    simp only [hP.natDegree_eq, (even_two_mul g).neg_one_pow, one_mul,
      hP.coeff_zero_of_monic hm] at h
    rw [h, Nat.cast_pow, pow_right_comm]
  rcases (q ^ r).eq_zero_or_pos with hq | hq
  · -- for `q ^ r = 0` only the constant term imposes a condition
    refine isWeilSymmetric_iff.2 ⟨hd, fun j hj ↦ ?_⟩
    rcases j.eq_zero_or_pos with rfl | hj0
    · have hlc : (TauCeti.weilPower hm r).coeff (2 * g) = 1 :=
        hd ▸ (monic_weilPower hm r).coeff_natDegree
      simpa [hlc] using h0
    · simp only [hq, Nat.cast_zero, zero_pow hj0.ne', zero_pow (by omega : g ≠ 0), zero_mul]
  · rw [isWeilSymmetric_iff_aroots_map_div (K := ℂ) hq hd, (monic_weilPower hm r).leadingCoeff,
      mul_one, aroots_weilPower]
    refine ⟨h0, ?_⟩
    rcases r.eq_zero_or_pos with rfl | hr
    · simp
    have hq0 : (q : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 fun h ↦ by simp [h, zero_pow hr.ne'] at hq
    conv_rhs => rw [← hP.aroots_map_div hq0]
    rw [Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun α _ ↦ by simp [div_pow]

/-- **Weil powers of Weil polynomials.** For `0 < r`, the `r`-th Weil power of a monic integer
polynomial `P` is a Weil `q ^ r`-polynomial if and only if `P` is a Weil `q`-polynomial. -/
theorem isWeilPolynomial_weilPower_iff {q : ℕ} {P : ℤ[X]} (hP : P.Monic) {r : ℕ}
    (hr : 0 < r) :
    IsWeilPolynomial (q ^ r) (weilPower hP r) ↔ IsWeilPolynomial q P := by
  refine ⟨fun h ↦ ⟨hP, fun z hz ↦ ?_⟩, fun h ↦ h.weilPower r⟩
  have hz' : z ^ r ∈ (weilPower hP r).aroots ℂ := by
    rw [aroots_weilPower (K := ℂ)]
    exact Multiset.mem_map_of_mem _ hz
  have := h.norm_eq_of_mem_aroots hz'
  rwa [norm_pow, Nat.cast_pow, Real.sqrt_pow_eq_rpow (Nat.cast_nonneg q),
    ← Real.pow_sqrt_eq_rpow (Nat.cast_nonneg q),
    pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg _) hr.ne'] at this

/-- **The Weil bound for the power sums.** The `r`-th power sum of a Weil `q`-polynomial `P` is a
sum of `P.natDegree` complex numbers of modulus `√q ^ r`, so its absolute value is at most
`P.natDegree * √q ^ r`. -/
theorem IsWeilPolynomial.abs_weilPowerSum_le {q : ℕ} {P : ℤ[X]} (h : IsWeilPolynomial q P)
    (r : ℕ) : |((weilPowerSum h.monic r : ℤ) : ℝ)| ≤ P.natDegree * Real.sqrt q ^ r := by
  have hs := weilPowerSum_eq (K := ℂ) h.monic r
  rw [algebraMap_int_eq, eq_intCast] at hs
  rw [← Complex.norm_intCast, hs, ← IsAlgClosed.card_aroots_eq_natDegree (B := ℂ) (p := P)]
  exact Multiset.norm_sum_map_pow_le (fun α hα ↦ (h.norm_eq_of_mem_aroots hα).le) r

end TauCeti
