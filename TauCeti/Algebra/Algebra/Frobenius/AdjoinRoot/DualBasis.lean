/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.PerfectPairing
public import TauCeti.Algebra.Algebra.Frobenius.Coalgebra.Handle
public import TauCeti.RingTheory.AdjoinRoot.Horner

/-!
# Explicit dual bases and coproducts on monic polynomial quotients

For a monic polynomial `g` of degree `d`, the basis dual to `1, x, …, x^(d-1)`
under the last-coefficient pairing consists of the Horner tails
`g.coeff (i+1) + g.coeff (i+2) * x + ⋯ + x^(d-i-1)`.
These formulas give an explicit coproduct formula over every commutative ring, including
inseparable quotients and rings with zero divisors. No division by a derivative
or by a scalar is involved.

The construction uses `Polynomial.divX` and its iterates to express the Horner
recursion. The coproduct is the unique Frobenius coproduct reconstructed from
`AdjoinRoot.lastCoeff`, rather than a separately chosen coalgebra structure; it is
named `AdjoinRoot.lastCoeffCoalgebra`.
The handle element is the class of `g.derivative`. Consequently the genus-`k`
evaluation of a decoration `p` is the last coefficient of `p * g.derivative ^ k`
modulo `g`. For the relation `X^n`, the dual basis reverses the powers of `x`.
Pairing with the class of `g.derivative` computes the algebra trace
(`AdjoinRoot.lastCoeff_mul_mk_derivative`), so this evaluation is a trace as soon as `k` is
positive.

For the coefficient-extraction Frobenius structure and its surface interpretation,
see J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, Chapter 2.
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {g : R[X]}

private theorem lastCoeff_mk_iterate_divX (hg : g.Monic) (hd : 0 < g.natDegree) (i : ℕ) :
    lastCoeff hg (mk g (divX^[i + 1] g)) = if i = 0 then 1 else 0 := by
  nontriviality R
  have hdeg : (divX^[i + 1] g).degree < g.degree := by
    rw [degree_eq_natDegree hg.ne_zero, degree_lt_iff_coeff_zero]
    intro n hn
    rw [coeff_iterate_divX]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [lastCoeff_mk, (modByMonic_eq_self_iff hg).mpr hdeg, coeff_iterate_divX]
  split_ifs with hi
  · subst i
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ g.natDegree)] using hg.coeff_natDegree
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Pairing a Horner tail with a power of the root gives the Kronecker delta.
This is valid over arbitrary commutative rings, without separability assumptions. -/
@[simp] theorem lastCoeff_mk_iterate_divX_mul_root_pow (hg : g.Monic) (i : ℕ) {k : ℕ}
    (hk : k < g.natDegree) :
    lastCoeff hg (mk g (divX^[i] g.divX) * root g ^ k) = if i = k then 1 else 0 := by
  rw [← Function.iterate_succ_apply]
  induction k generalizing i with
  | zero => simpa using lastCoeff_mk_iterate_divX hg (by omega) i
  | succ k ih =>
    have hk0 : lastCoeff hg (root g ^ k) = 0 := by
      rw [lastCoeff_root_pow hg (by omega), ite_eq_right (by omega)]
    cases i with
    | zero =>
      rw [pow_succ', ← mul_assoc, mk_iterate_divX_mul_root]
      simp [-algebraMap_eq, ← Algebra.smul_def, hk0]
    | succ i =>
      rw [pow_succ', ← mul_assoc, mk_iterate_divX_mul_root]
      simpa [sub_mul, -algebraMap_eq, ← Algebra.smul_def, hk0] using ih i (by omega)

/-- The trace-dual of the `i`-th power-basis vector is the class of the polynomial
obtained by dropping the lowest `i+1` coefficients of the monic relator.
In particular its leading coefficient is one. -/
@[simp] theorem traceDualBasis_lastCoeff (hg : g.Monic) (i : Fin g.natDegree) :
    (lastCoeff hg).traceDualBasis (powerBasisAux' hg) i = mk g (divX^[i.val + 1] g) := by
  let := hg.free_adjoinRoot
  let := hg.finite_adjoinRoot
  apply ((LinearMap.mul R (AdjoinRoot g)).compr₂ (lastCoeff hg)).toPerfPair.injective
  apply (powerBasisAux' hg).ext
  intro j
  simp only [LinearMap.toPerfPair_apply, LinearMap.compr₂_apply, LinearMap.mul_apply_apply]
  rw [LinearMap.traceDualBasis_mul, Module.Basis.repr_self]
  have hpow := powerBasisAux'_apply hg j
  rw [hpow, Function.iterate_succ_apply, lastCoeff_mk_iterate_divX_mul_root_pow hg i.val j.isLt]
  simp only [Finsupp.single_apply]
  grind

/-- The Frobenius coalgebra structure on `R[x]/(g)`, for monic `g`, whose counit is the last
coefficient modulo `g`. -/
@[instance_reducible]
def lastCoeffCoalgebra (hg : g.Monic) : Coalgebra R (AdjoinRoot g) :=
  letI := hg.free_adjoinRoot
  letI := hg.finite_adjoinRoot
  (lastCoeff hg).frobeniusCoalgebra

/-- The last-coefficient coalgebra is the Frobenius coalgebra of the trace `lastCoeff hg`. -/
theorem lastCoeffCoalgebra_def (hg : g.Monic) :
    lastCoeffCoalgebra hg =
      letI := hg.free_adjoinRoot
      letI := hg.finite_adjoinRoot
      (lastCoeff hg).frobeniusCoalgebra := (rfl)

/-- The counit of the last-coefficient coalgebra is the last coefficient. The priority puts this
rule before the general `LinearMap.frobeniusCoalgebra_counit`. -/
@[simp high] theorem lastCoeffCoalgebra_counit (hg : g.Monic) :
    (lastCoeffCoalgebra hg).counit = lastCoeff hg :=
  letI := hg.free_adjoinRoot
  letI := hg.finite_adjoinRoot
  (lastCoeff hg).frobeniusCoalgebra_counit

/-- The last-coefficient coalgebra satisfies the Frobenius law. -/
theorem lastCoeffCoalgebra_isFrobenius (hg : g.Monic) :
    letI := lastCoeffCoalgebra hg
    Coalgebra.IsFrobenius R (AdjoinRoot g) :=
  letI := hg.free_adjoinRoot
  letI := hg.finite_adjoinRoot
  (lastCoeff hg).frobeniusCoalgebra_isFrobenius

/-- The Frobenius coproduct with last-coefficient counit is the explicit Horner-tail sum.
It gives neck cutting in the polynomial-quotient Frobenius algebra. -/
theorem lastCoeffCoalgebra_comul (hg : g.Monic) (a : AdjoinRoot g) :
    (lastCoeffCoalgebra hg).comul a =
      ∑ i : Fin g.natDegree, (root g ^ i.val) ⊗ₜ[R] (mk g (divX^[i.val + 1] g) * a) := by
  let := hg.free_adjoinRoot
  let := hg.finite_adjoinRoot
  simpa only [powerBasisAux'_apply, traceDualBasis_lastCoeff] using
    (lastCoeff hg).frobeniusCoalgebra_comul_eq_sum (powerBasisAux' hg) a

/-- The handle element of the coefficient-extraction Frobenius structure is the
class of the derivative of the monic relator. This remains valid for inseparable
polynomials, where this element need not be a unit and can even vanish. -/
theorem lastCoeffCoalgebra_handleElem (hg : g.Monic) :
    let := lastCoeffCoalgebra hg
    Coalgebra.handleElem R (AdjoinRoot g) = mk g g.derivative := by
  dsimp only
  let := lastCoeffCoalgebra hg
  calc
    Coalgebra.handleElem R (AdjoinRoot g) =
        ∑ i : Fin g.natDegree, root g ^ i.val * mk g (divX^[i.val + 1] g) := by
      rw [Coalgebra.handleElem_def, lastCoeffCoalgebra_comul, map_sum]
      simp
    _ = mk g g.derivative := by
      rw [derivative_eq_sum_X_pow_mul_iterate_divX g g.natDegree le_rfl]
      simp only [map_sum, map_mul, map_pow, mk_X]
      exact Fin.sum_univ_eq_sum_range (fun i ↦ root g ^ i * mk g (divX^[i + 1] g)) _

/-- **Euler's trace formula** over a commutative ring: for monic `g`, the last coefficient of
`a * g'` modulo `g` is the trace of `a`. No separability hypothesis is needed. -/
theorem lastCoeff_mul_mk_derivative (hg : g.Monic) (a : AdjoinRoot g) :
    lastCoeff hg (a * mk g g.derivative) = Algebra.trace R (AdjoinRoot g) a := by
  have := hg.free_adjoinRoot
  let := lastCoeffCoalgebra hg
  have := lastCoeffCoalgebra_isFrobenius hg
  rw [← lastCoeffCoalgebra_handleElem hg, ← Coalgebra.counit_mul_handleElem,
    lastCoeffCoalgebra_counit]

/-- Attaching `k` handles to an element in a monic polynomial quotient multiplies
it by the `k`-th power of the derivative class. -/
theorem lastCoeffCoalgebra_iterate_handleOp (hg : g.Monic)
    (k : ℕ) (a : AdjoinRoot g) :
    let := lastCoeffCoalgebra hg
    (Coalgebra.handleOp R (AdjoinRoot g))^[k] a = a * mk g g.derivative ^ k := by
  dsimp only
  let := lastCoeffCoalgebra hg
  have := lastCoeffCoalgebra_isFrobenius hg
  rw [Coalgebra.iterate_handleOp_apply, lastCoeffCoalgebra_handleElem]

/-- The genus-`k` coefficient-extraction evaluation of a decorated component can
be computed by a single polynomial remainder: multiply the decoration by the
`k`-th power of the derivative and extract its last coefficient modulo `g`. -/
theorem lastCoeff_iterate_handleOp_mk (hg : g.Monic) (k : ℕ) (p : R[X]) :
    let := lastCoeffCoalgebra hg
    lastCoeff hg ((Coalgebra.handleOp R (AdjoinRoot g))^[k] (mk g p)) =
      ((p * g.derivative ^ k) %ₘ g).coeff (g.natDegree - 1) := by
  dsimp only
  rw [lastCoeffCoalgebra_iterate_handleOp, ← map_pow, ← map_mul, lastCoeff_mk]

end AdjoinRoot
