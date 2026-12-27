/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Equiv
public import TauCeti.Algebra.Polynomial.HermiteMatrix
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.FiniteAlgebra
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Recursive
import TauCeti.RingTheory.AdjoinRoot.Basic

/-! # Sign determination on finite algebras in one variable

For a polynomial `p` over a commutative ring `K` and an ordered `K`-algebra `R`, the `K`-algebra
maps `AdjoinRoot p → R` are the evaluations at the roots of `p` in `R`. So the Tarski query of the
class of `g` in `AdjoinRoot p`, the sum of the signs of `φ (mk p g)` over these maps, is the
univariate Tarski query `TaQ(g, p)` of the images of `p` and `g` in `R[X]`: the sum of the signs
of `g` at the distinct roots of `p` in `R` (`AdjoinRoot.weightedQuery_mk`). Likewise the sign
counts of the classes of test polynomials are the numbers of distinct roots of `p` at which the
tests have prescribed signs (`AdjoinRoot.algHomSignCount_mk`). Repeated roots of `p` are counted
once and roots outside `R` not at all.

For `p ≠ 0` over a field, the weighted Hermite matrix of `mk p g` in the power basis
`1, x, …, xⁿ⁻¹` of `AdjoinRoot p` is Hermite's matrix `Her(p, g)`
(`Polynomial.hermiteMatrix_eq_weightedHermiteMatrix`). Over an ordered field `K` and a real closed
field `R` containing it as an ordered subfield, the number of sign variations of the
characteristic polynomial of `Her(p, g)` minus that of its reflection is therefore `TaQ(g, p)`
over `R` (`Polynomial.charpolySignVariationsDiff_hermiteMatrix`). This holds for every `p`,
including non-squarefree polynomials, nonzero constants, for which the matrix is empty and `p` has
no roots, and `p = 0`, for which the matrix is empty and Mathlib's `roots 0` is empty. The same
number is the signature of `Her(p, g)` over `R` (`Polynomial.sigPos_sub_sigNeg_hermiteMatrix`)
and is computed by Sturm sequences (`TauCeti.Sturm.sum_sign_sturmSeq_univ`). Fed with these
queries, the univariate recursive sign determination returns the numbers of distinct roots of `p`
in `R` with every sign condition on the tests, from computations over `K` alone
(`TauCeti.SignDetermination.determineSigns_hermiteMatrix`).

In `MvPolynomial σ K` with a single variable, the quotient by `(f)` is
`AdjoinRoot (uniqueAlgEquiv K σ f)`, so the Tarski queries and sign counts of polynomial quotients
in one variable are the univariate ones (`MvPolynomial.weightedQuery_mk_span_singleton`,
`MvPolynomial.algHomSignCount_mk_span_singleton`), and the points of `(f)` with prescribed signs
of the tests are counted by the roots of `uniqueAlgEquiv K σ f`
(`MvPolynomial.ncard_sep_zeroLocus_span_singleton`).

## Main results

* `AdjoinRoot.weightedQuery_mk`: the Tarski query on `AdjoinRoot p` is the univariate Tarski query.
* `AdjoinRoot.algHomSignCount_mk`: the sign counts on `AdjoinRoot p` count roots of `p`.
* `Polynomial.hermiteMatrix_eq_weightedHermiteMatrix`: Hermite's matrix is the weighted Hermite
  matrix in the power basis.
* `Polynomial.charpolySignVariationsDiff_hermiteMatrix`: the sign variations of the characteristic
  polynomial of Hermite's matrix compute the Tarski query in a real closed extension.
* `TauCeti.SignDetermination.determineSigns_hermiteMatrix`: the recursive sign determination with
  Hermite queries computes the sign counts at the roots in a real closed extension.
* `MvPolynomial.weightedQuery_mk_span_singleton`, `MvPolynomial.algHomSignCount_mk_span_singleton`,
  `MvPolynomial.ncard_sep_zeroLocus_span_singleton`: the same for polynomial quotients in one
  variable.

## References

* S. Basu, R. Pollack, M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  2nd ed., Springer, 2006. Theorem 4.57, pp. 130–131, for the signature of Hermite's matrix;
  §4.6, pp. 150–152, for the multivariate Hermite matrix; Algorithm 10.13, p. 396, for univariate
  sign determination.
-/

public section

open Polynomial TauCeti TauCeti.SignDetermination

namespace AdjoinRoot

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- **The Tarski query in one variable.** The sum of the signs of `φ (mk p g)` over the
`K`-algebra maps `φ : AdjoinRoot p → R` is the univariate Tarski query of the images of `p` and `g`
in `R[X]`: the sum of the signs of `g` at the distinct roots of `p` in `R`. When the image of `p`
is `0` both sides are `0`: the maps are the evaluations at all points of the infinite ring `R`,
and Mathlib's `roots 0` is empty. -/
theorem weightedQuery_mk [LinearOrder R] [IsStrictOrderedRing R] (p g : K[X]) :
    weightedQuery K R (mk p g) =
      (p.map (algebraMap K R)).tarskiQuery (g.map (algebraMap K R)) := by
  -- The algebra maps `AdjoinRoot p → R` are the evaluations at the roots of `p` in `R`.
  have hsum : weightedQuery K R (mk p g) =
      ∑ᶠ x ∈ {x : R | aeval x p = 0}, (SignType.sign (aeval x g) : ℤ) := by
    rw [weightedQuery_def, ← finsum_comp_equiv (f := fun φ : AdjoinRoot p →ₐ[K] R =>
      (SignType.sign (φ (mk p g)) : ℤ)) (algHomEquiv R p).symm]
    simp only [algHomEquiv_symm_apply_mk]
    exact finsum_set_coe_eq_finsum_mem (f := fun x => (SignType.sign (aeval x g) : ℤ))
      {x : R | aeval x p = 0}
  rw [hsum, tarskiQuery_eq_sum]
  by_cases hp : p.map (algebraMap K R) = 0
  · have huniv : {x : R | aeval x p = 0} = Set.univ :=
      Set.eq_univ_of_forall fun x => by
        rw [Set.mem_ofPred_eq, ← eval_map_algebraMap, hp, eval_zero]
    rw [hp, roots_zero, Multiset.toFinset_zero, Finset.sum_empty, huniv, finsum_mem_univ]
    by_cases hg : g.map (algebraMap K R) = 0
    · simp [← eval_map_algebraMap, hg]
    · -- The signs are nonzero away from the finitely many roots of `g`, so at infinitely many
      -- points.
      refine finsum_of_infinite_support
        ((g.map (algebraMap K R)).roots.toFinset.finite_toSet.infinite_compl.mono fun x hx => ?_)
      have hne : aeval x g ≠ 0 := by simpa [← eval_map_algebraMap, mem_roots hg] using hx
      rcases hne.lt_or_gt with h | h
      · simp [sign_neg h]
      · simp [sign_pos h]
  · have hroots : {x : R | aeval x p = 0} = ↑(p.map (algebraMap K R)).roots.toFinset := by
      ext x
      simp [mem_roots hp, eval_map_algebraMap]
    rw [hroots, finsum_mem_coe_finset]
    simp [eval_map_algebraMap]

/-- **Sign counts in one variable.** If the image of `p` in `R[X]` is nonzero, the number of
`K`-algebra maps `φ : AdjoinRoot p → R` at which the classes of the tests `Q j` have the signs
`τ j` is the number of distinct roots of `p` in `R` at which the tests have these signs. -/
theorem algHomSignCount_mk [IsDomain R] [LinearOrder R] {p : K[X]}
    (hp : p.map (algebraMap K R) ≠ 0) {J : Type*} (Q : J → K[X]) (τ : J → SignType) :
    algHomSignCount K R (fun j => mk p (Q j)) τ =
      (p.map (algebraMap K R)).roots.toFinset.signCount
        (fun j => (Q j).map (algebraMap K R)) τ := by
  rw [algHomSignCount_eq_card, Finset.signCount_eq_occCount, Function.occCount_def]
  refine Nat.card_congr <|
    ((algHomEquiv R p).trans (Equiv.subtypeEquivRight fun x => ?_)).subtypeEquiv fun φ => ?_
  · simp [mem_roots hp, eval_map_algebraMap]
  · simp [funext_iff, eval_map_algebraMap, algHom_mk]

end AdjoinRoot

namespace Polynomial

/-- **Hermite's matrix as a weighted Hermite matrix.** For `p ≠ 0`, Hermite's matrix `Her(p, g)`
is the weighted Hermite matrix of the class of `g` in the power basis `1, x, …, xⁿ⁻¹` of
`AdjoinRoot p`. -/
theorem hermiteMatrix_eq_weightedHermiteMatrix {K : Type*} [Field K] {p : K[X]} (hp : p ≠ 0)
    (g : K[X]) :
    hermiteMatrix p g =
      weightedHermiteMatrix (AdjoinRoot.powerBasis hp).basis (AdjoinRoot.mk p g) := by
  -- The power basis is indexed by `Fin (powerBasis hp).dim`, which is `Fin p.natDegree` by
  -- definition, so the Gram matrix identity is applied by unification rather than by rewriting.
  rw [weightedHermiteMatrix_eq_toMatrix]
  exact hermiteMatrix_eq_toMatrix_traceForm_compl₂_lmul hp g

/-- **The univariate Tarski query by Hermite's method.** Let `R` be a real closed field containing
the ordered field `K` as an ordered subfield. For polynomials `p` and `g` over `K`, the number of
sign variations of the characteristic polynomial `P` of Hermite's matrix `Her(p, g)` minus that of
`P(-X)` is the Tarski query of the images of `p` and `g` in `R[X]`: the number of distinct roots
of `p` in `R` at which `g` is positive minus the number at which `g` is negative. For `p = 0` both
sides are `0`: the matrix is empty, and Mathlib's `roots 0` is empty. -/
theorem charpolySignVariationsDiff_hermiteMatrix {K R : Type*} [Field K] [LinearOrder K] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Algebra K R]
    (hKR : StrictMono (algebraMap K R)) (p g : K[X]) :
    (hermiteMatrix p g).charpolySignVariationsDiff =
      (p.map (algebraMap K R)).tarskiQuery (g.map (algebraMap K R)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · have : IsEmpty (Fin (natDegree (0 : K[X]))) := by
      rw [natDegree_zero]
      infer_instance
    rw [show hermiteMatrix (0 : K[X]) g = 0 from Matrix.ext fun i => isEmptyElim i,
      Matrix.charpolySignVariationsDiff_zero, Polynomial.map_zero, tarskiQuery_zero_left]
  · -- As in `hermiteMatrix_eq_weightedHermiteMatrix`, the index types `Fin (powerBasis hp).dim`
    -- and `Fin p.natDegree` agree by definition, so the identity is rewritten in a hypothesis and
    -- closed by unification.
    have h := weightedQuery_eq_weightedHermiteQuery R hKR (AdjoinRoot.powerBasis hp).basis
      (AdjoinRoot.mk p g)
    rw [AdjoinRoot.weightedQuery_mk, Module.Basis.weightedHermiteQuery_def,
      ← hermiteMatrix_eq_weightedHermiteMatrix hp] at h
    exact h.symm

end Polynomial

namespace TauCeti.SignDetermination

/-- **Univariate sign determination by Hermite's method.** Let `R` be a real closed field
containing the ordered field `K` as an ordered subfield. Run the recursive sign determination on
tests `Q j` over `K`, with the query of `q` given by the sign variations of the characteristic
polynomial of Hermite's matrix `Her(p, q)`, which are computed over `K`. The result is the number
of distinct roots of `p` in `R` at which the tests have the signs `τ j`. This needs no hypothesis
on `p`: repeated roots are counted once, and a constant `p` has no roots. -/
theorem determineSigns_hermiteMatrix {K R : Type*} [Field K] [LinearOrder K] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Algebra K R]
    (hKR : StrictMono (algebraMap K R)) (p : K[X]) {n : ℕ} (Q : Fin n → K[X])
    (τ : Fin n → SignType) :
    determineSigns (fun q => ((hermiteMatrix p q).charpolySignVariationsDiff : ℚ)) n Q τ =
      ((p.map (algebraMap K R)).roots.toFinset.signCount
        (fun j => (Q j).map (algebraMap K R)) τ : ℚ) := by
  simp_rw [charpolySignVariationsDiff_hermiteMatrix hKR p]
  rw [determineSigns_map (algebraMap K R)
    (fun q => ((p.map (algebraMap K R)).tarskiQuery q : ℚ))]
  exact determineSigns_tarskiQuery _ _ τ

end TauCeti.SignDetermination

namespace MvPolynomial

variable {K R σ : Type*} [Unique σ]

/-- **The Tarski query of a polynomial quotient in one variable.** In `MvPolynomial σ K` with a
single variable, the Tarski query of the class of `g` modulo `(f)` is the univariate Tarski query
of the images of `uniqueAlgEquiv K σ f` and `uniqueAlgEquiv K σ g` in `R[X]`. -/
theorem weightedQuery_mk_span_singleton [CommRing K] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Algebra K R] (f g : MvPolynomial σ K) :
    weightedQuery K R (Ideal.Quotient.mk (Ideal.span {f}) g) =
      ((uniqueAlgEquiv K σ f).map (algebraMap K R)).tarskiQuery
        ((uniqueAlgEquiv K σ g).map (algebraMap K R)) := by
  rw [← weightedQuery_algEquiv (quotientSpanAlgEquivAdjoinRoot f),
    quotientSpanAlgEquivAdjoinRoot_mk, AdjoinRoot.weightedQuery_mk]

/-- **Sign counts of a polynomial quotient in one variable.** In `MvPolynomial σ K` with a single
variable, if the image of `uniqueAlgEquiv K σ f` in `R[X]` is nonzero, the sign counts of the
classes of the tests `q j` modulo `(f)` are the numbers of distinct roots of that image at which
the images of the `uniqueAlgEquiv K σ (q j)` have the prescribed signs. -/
theorem algHomSignCount_mk_span_singleton [CommRing K] [CommRing R] [IsDomain R] [LinearOrder R]
    [Algebra K R] {f : MvPolynomial σ K}
    (hf : (uniqueAlgEquiv K σ f).map (algebraMap K R) ≠ 0) {J : Type*}
    (q : J → MvPolynomial σ K) (τ : J → SignType) :
    algHomSignCount K R (fun j => Ideal.Quotient.mk (Ideal.span {f}) (q j)) τ =
      ((uniqueAlgEquiv K σ f).map (algebraMap K R)).roots.toFinset.signCount
        (fun j => (uniqueAlgEquiv K σ (q j)).map (algebraMap K R)) τ := by
  rw [← algHomSignCount_algEquiv (quotientSpanAlgEquivAdjoinRoot f)]
  simp only [quotientSpanAlgEquivAdjoinRoot_mk]
  exact AdjoinRoot.algHomSignCount_mk hf _ τ

/-- **Points of a hypersurface in one variable.** In `MvPolynomial σ K` with a single variable,
if the image of `uniqueAlgEquiv K σ f` in `R[X]` is nonzero, the number of points of `(f)` over
`R` at which the tests `q j` have the signs `τ j` is the number of distinct roots of that image at
which the images of the `uniqueAlgEquiv K σ (q j)` have these signs. -/
theorem ncard_sep_zeroLocus_span_singleton [Field K] [Field R] [LinearOrder R] [Algebra K R]
    {f : MvPolynomial σ K} (hf : (uniqueAlgEquiv K σ f).map (algebraMap K R) ≠ 0) {J : Type*}
    (q : J → MvPolynomial σ K) (τ : J → SignType) :
    {a ∈ zeroLocus R (Ideal.span {f}) | ∀ j, SignType.sign (aeval a (q j)) = τ j}.ncard =
      ((uniqueAlgEquiv K σ f).map (algebraMap K R)).roots.toFinset.signCount
        (fun j => (uniqueAlgEquiv K σ (q j)).map (algebraMap K R)) τ := by
  rw [← Ideal.algHomSignCount_mk, algHomSignCount_mk_span_singleton hf]

end MvPolynomial
