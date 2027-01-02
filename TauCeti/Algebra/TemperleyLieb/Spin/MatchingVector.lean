/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.MarkovTrace
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Weight
public import TauCeti.Combinatorics.PlanarMatching.DyckWord
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import Mathlib.Order.PiLex
import TauCeti.Algebra.TemperleyLieb.Spin.CupDet
import TauCeti.Combinatorics.Enumerative.PerfectMatching.ArcProduct
import TauCeti.LinearAlgebra.Basis.OfTriangular

/-!
# The vectors of perfect matchings in tensor powers of the plane

A perfect matching `D` of a linearly ordered set of `k` points gives a vector in the `k`-th tensor
power of `R²`: the product
over the arcs of `D` of the cups of the spin model of the Temperley–Lieb algebras
(`TauCeti.TemperleyLieb.matchingVector`).

* For every unit `q` of a commutative ring, the vectors of the planar matchings are linearly
  independent (`TauCeti.PlanarMatching.linearIndependent_matchingVector`). More precisely, a
  linear combination of them is determined by its values at the opening words of the planar
  matchings (`TauCeti.PerfectMatching.openingWord`), and these values are arbitrary
  (`TauCeti.PlanarMatching.bijective_sum_mul_matchingVector_openingWord`).
* At `q = 1` a matrix multiplies the cup by its determinant. So a matrix `g` multiplies the vector
  of every perfect matching, planar or not, by `det g ^ (k / 2)`
  (`Matrix.kroneckerPower_mulVec_matchingVector`), so the matrices of determinant one
  fix it (`Matrix.kroneckerPower_mulVec_matchingVector_of_det_eq_one`).
  This is a statement about matrices with entries in `R`, not about the comodule of the tensor power
  over the coordinate ring of `SL₂`.

## Main definitions

* `TauCeti.TemperleyLieb.matchingVector`: the vector of a perfect matching.

## References

* G. Rumer, E. Teller and H. Weyl, *Eine für die Valenztheorie geeignete Basis der binären
  Vektorinvarianten*, Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1932), 499–504.
* G. Kuperberg, *Spiders for rank 2 Lie algebras*, Comm. Math. Phys. 180 (1996), 109–151,
  Theorem 2.2.
-/

public section

open Finset Module Matrix

namespace TauCeti.TemperleyLieb

variable {R α : Type*} [CommRing R] [Fintype α] [LinearOrder α]

/-- The vector of a perfect matching of `k` points in the `k`-th tensor power of `R²`: the product
of the cups over the arcs. -/
def matchingVector (q : Rˣ) (D : PerfectMatching α) (s : α → Bool) : R :=
  D.weight fun i j ↦ spinCup q (s i) (s j)

/-- The entry of the vector of a perfect matching at a word is the weight of the matching for the
cups. -/
theorem matchingVector_def (q : Rˣ) (D : PerfectMatching α) (s : α → Bool) :
    matchingVector q D s = D.weight fun i j ↦ spinCup q (s i) (s j) := (rfl)

/-- The entry of the vector of a perfect matching at a word is the product of the cups over the
arcs. -/
theorem matchingVector_apply (q : Rˣ) (D : PerfectMatching α) (s : α → Bool) :
    matchingVector q D s = ∏ i with i < D.val i, spinCup q (s i) (s (D.val i)) := by
  rw [matchingVector_def, PerfectMatching.weight_def, prod_filter]

/-- A ring homomorphism takes the vector of a perfect matching for the unit `q` to the vector of the
same matching for the image of `q`. -/
@[simp]
theorem _root_.RingHom.map_matchingVector {S : Type*} [CommRing S] (f : R →+* S) (q : Rˣ)
    (D : PerfectMatching α) (s : α → Bool) :
    f (matchingVector q D s) = matchingVector (Units.map (f : R →* S) q) D s := by
  have hcup (a b : Bool) : f (spinCup q a b) = spinCup (Units.map (f : R →* S) q) a b := by
    cases a <;> cases b <;> simp
  simp only [matchingVector_apply, map_prod, hcup]

/-- The value of the vector of a perfect matching at its opening word is a unit. -/
theorem isUnit_matchingVector_openingWord (q : Rˣ) (D : PerfectMatching α) :
    IsUnit (matchingVector q D D.openingWord) := by
  rw [matchingVector_apply]
  refine IsUnit.prod_iff.2 fun i hi ↦ ?_
  have hi : i < D.val i := (mem_filter.1 hi).2
  rw [PerfectMatching.openingWord_eq_true_iff.2 hi,
    PerfectMatching.openingWord_eq_false_iff.2 (by rwa [D.apply_apply]), spinCup_true_false]
  exact q.isUnit.neg

/-- The vector of a perfect matching vanishes at every word that is lexicographically greater than
the opening word of the matching. -/
theorem toLex_le_toLex_openingWord_of_matchingVector_ne_zero {q : Rˣ}
    {D : PerfectMatching α} {s : α → Bool} (h : matchingVector q D s ≠ 0) :
    toLex s ≤ toLex D.openingWord := by
  by_contra! hlt
  -- By definition of the lexicographic order, there is a first letter at which the words differ.
  obtain ⟨i, hi, hsi⟩ : ∃ i, (∀ j < i, D.openingWord j = s j) ∧ D.openingWord i < s i := hlt
  obtain ⟨hf, ht⟩ := Bool.lt_iff.1 hsi
  have hclose : D.val i < i := PerfectMatching.openingWord_eq_false_iff.1 hf
  have hopen : D.val i < D.val (D.val i) := by rwa [D.apply_apply]
  refine h ((matchingVector_apply q D s).trans
    (prod_eq_zero (mem_filter.2 ⟨mem_univ (D.val i), hopen⟩) ?_))
  rw [D.apply_apply, ht, ← hi _ hclose, PerfectMatching.openingWord_eq_true_iff.2 hopen,
    spinCup_self]

/-- **The vectors of the planar matchings at the opening words of the planar matchings**: a linear
combination of the vectors is determined by its values at these words, and the values are
arbitrary. -/
theorem _root_.TauCeti.PlanarMatching.bijective_sum_mul_matchingVector_openingWord {k : ℕ}
    (q : Rˣ) : Function.Bijective fun (c : PlanarMatching k → R) (y : PlanarMatching k) ↦
      ∑ x, c x * matchingVector q x.val y.val.openingWord := by
  classical
  -- The matrix of values is triangular with units on the diagonal, so its rows are a basis.
  let v (x y : PlanarMatching k) : R := matchingVector q x.val y.val.openingWord
  let B := (Pi.basisFun R (PlanarMatching k)).ofTriangular (fun x ↦ toLex x.val.openingWord)
    (v := v) (u := fun x ↦ v x x) (fun x ↦ isUnit_matchingVector_openingWord q x.val) fun x ↦ by
      refine Pi.mem_spanSubset_iff.2 fun y hy ↦ ?_
      rcases eq_or_ne y x with rfl | hyx
      · simp
      · have h : v x y = 0 := by
          by_contra h
          exact hy ((toLex_le_toLex_openingWord_of_matchingVector_ne_zero h).lt_of_ne fun h ↦
            hyx (PlanarMatching.openingWord_injective (toLex_inj.1 h)))
        simp [hyx, h]
  have hB (x) : B x = v x := Basis.ofTriangular_apply ..
  convert B.equivFun.symm.bijective using 1
  funext c y
  simp [Basis.equivFun_symm_apply, hB, v]

/-- **The vectors of the planar matchings are linearly independent**, for every unit `q` of a
commutative ring. -/
theorem _root_.TauCeti.PlanarMatching.linearIndependent_matchingVector {k : ℕ} (q : Rˣ) :
    LinearIndependent R fun x : PlanarMatching k ↦ matchingVector q x.val := by
  refine Fintype.linearIndependent_iff.2 fun c hc ↦ congrFun ?_
  refine (PlanarMatching.bijective_sum_mul_matchingVector_openingWord q).injective
    (funext fun y ↦ ?_)
  simpa using congrFun hc y.val.openingWord

/-! ### The action of matrices -/

/-- At `q = 1`, a matrix `g` acting on every factor of the `k`-th tensor power multiplies the vector
of every perfect matching of `k` points by `det g ^ (k / 2)`, one factor for each arc. -/
theorem _root_.Matrix.kroneckerPower_mulVec_matchingVector (g : Matrix Bool Bool R)
    (D : PerfectMatching α) :
    (g.kroneckerPower α).mulVec (matchingVector 1 D) =
      g.det ^ (Fintype.card α / 2) • matchingVector 1 D := by
  have harc (h : α → R) : ∏ i with i < D.val i, h i = ∏ i : {i // i < D.val i}, h i :=
    prod_subtype _ (fun i ↦ by simp) h
  have hdet : ∏ _i : {i // i < D.val i}, g.det = g.det ^ (Fintype.card α / 2) := by
    rw [prod_const, card_univ, D.card_arcs]
  funext s
  simp only [Matrix.mulVec, dotProduct, kroneckerPower_apply, matchingVector_apply, harc,
    Pi.smul_apply, smul_eq_mul, D.prod_eq_prod_arcs fun i ↦ g (s i) _, ← prod_mul_distrib]
  rw [D.bijective_apply_arcs.sum_comp fun f : {i // i < D.val i} → Bool × Bool ↦
    ∏ i : {i // i < D.val i}, g (s i) (f i).1 * g (s (D.val i)) (f i).2 * spinCup 1 (f i).1 (f i).2]
  rw [← Fintype.prod_sum fun (i : {i // i < D.val i}) (p : Bool × Bool) ↦
    g (s i) p.1 * g (s (D.val i)) p.2 * spinCup 1 p.1 p.2]
  refine (prod_congr rfl fun (i : {i // i < D.val i}) _ ↦
    g.sum_mul_mul_spinCup_one_eq_det_mul (s i) (s (D.val i))).trans ?_
  rw [prod_mul_distrib, hdet]

/-- **Matrices of determinant one fix the vectors of perfect matchings.** At `q = 1`, the vector
of every perfect matching of `k` points is fixed by the `k`-th Kronecker power of every matrix of
determinant one. -/
theorem _root_.Matrix.kroneckerPower_mulVec_matchingVector_of_det_eq_one {g : Matrix Bool Bool R}
    (hg : g.det = 1) (D : PerfectMatching α) :
    (g.kroneckerPower α).mulVec (matchingVector 1 D) = matchingVector 1 D := by
  rw [g.kroneckerPower_mulVec_matchingVector, hg, one_pow, one_smul]

end TauCeti.TemperleyLieb
