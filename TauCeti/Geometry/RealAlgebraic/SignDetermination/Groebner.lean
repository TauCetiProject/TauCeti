/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.SignDetermination.FiniteAlgebra
public import TauCeti.RingTheory.MvPolynomial.Groebner.MultiplicationTable

/-!
# Sign determination from a standard monomial table

After reducing the individual tests, the unit and the pairwise products of basis monomials,
one can compute every required Tarski query using only the resulting coordinates. In
particular the products of powers used in the moment equations need no further division.
Any enumeration of the standard monomials works, including the empty one for the unit ideal.

See S. Basu, R. Pollack, M.-F. Roy,
[*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
2nd ed., Algorithms 12.7–12.8.
-/

public section

open scoped Matrix
open MvPolynomial TauCeti TauCeti.SignDetermination

namespace MonomialOrder.IsGroebnerBasis

variable {ι K : Type*} {m : MonomialOrder ι} {n s : ℕ}

/-- Computing a moment from standard monomial coordinates gives the Hermite query of the
product of powers in the quotient. -/
theorem tarskiQuery_prodPowCoords [CommRing K] [LinearOrder K]
    {I : Ideal (MvPolynomial ι K)} {G : Set (MvPolynomial ι K)} (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) (d : Fin n ≃ m.standardMonomials I)
    (q : Fin s → MvPolynomial ι K) (e : Fin s → ℕ) :
    let t := h.multiplicationTable hG d
    t.tarskiQuery (t.prodPowCoords (fun j k => (h.normalForm hG (q j)).coeff (d k)) e) =
      ((h.basisQuotient hG).reindex d.symm).weightedHermiteQuery
        (Ideal.Quotient.mk I (∏ j, q j ^ e j)) := by
  let b := (h.basisQuotient hG).reindex d.symm
  let t := h.multiplicationTable hG d
  have ht : t.Represents b := h.multiplicationTable_represents hG d
  have hv : (fun j k => (h.normalForm hG (q j)).coeff (d k)) =
      fun j k => b.repr (Ideal.Quotient.mk I (q j)) k := by
    simp only [b, Module.Basis.repr_reindex_apply, Equiv.symm_symm, basisQuotient_repr_mk]
  dsimp only
  rw [hv, t.prodPowCoords_eq_repr b ht]
  simp only [map_prod, map_pow]
  exact t.tarskiQuery_eq_weightedHermiteQuery b ht _

/-- **Sparse sign determination from a Gröbner basis.** With `n` standard monomials,
at most `1 + 2 * s * n` table queries on products of the test vectors and their squares
uniquely determine the sign counts on the real zero locus. -/
theorem exists_finset_card_le_signCount_iff [Field K] [LinearOrder K]
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Algebra K R]
    {I : Ideal (MvPolynomial ι K)} {G : Set (MvPolynomial ι K)} (h : m.IsGroebnerBasis G I)
    (hKR : StrictMono (algebraMap K R)) (d : Fin n ≃ m.standardMonomials I)
    (q : Fin s → MvPolynomial ι K) :
    let t := h.multiplicationTable (fun _ _ => m.isUnit_leadingCoeff.2) d
    let v := fun j k => (h.normalForm (fun _ _ => m.isUnit_leadingCoeff.2) (q j)).coeff (d k)
    ∃ T : Finset (Fin s → Fin 3), T.card ≤ 1 + 2 * s * n ∧
      ∀ c : (Fin s → SignType) → ℕ,
        (∀ e ∈ T, (fullMatrix (Fin s) *ᵥ fun σ => (c σ : ℚ)) e =
          (t.tarskiQuery (t.prodPowCoords v (fun j => (e j).val)) : ℚ)) ↔
        c = fun τ => {a ∈ zeroLocus R I | ∀ j, SignType.sign (aeval a (q j)) = τ j}.ncard := by
  let b := (h.basisQuotient (fun _ _ => m.isUnit_leadingCoeff.2)).reindex d.symm
  simpa only [tarskiQuery_prodPowCoords, Module.finrank_eq_card_basis b, Fintype.card_fin] using
    I.exists_finset_card_le_mulVec_eq_weightedHermiteQuery_mk_iff hKR b q

end MonomialOrder.IsGroebnerBasis
