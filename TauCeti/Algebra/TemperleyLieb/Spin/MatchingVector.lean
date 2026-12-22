/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.MarkovTrace
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Weight
public import TauCeti.Combinatorics.PlanarMatching.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import Mathlib.Order.PiLex
import TauCeti.Combinatorics.PlanarMatching.DyckWord
import TauCeti.LinearAlgebra.Basis.OfTriangular
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic.LinearCombination

/-!
# The vectors of perfect matchings in tensor powers of the plane

A perfect matching `D` of `k` points gives a vector in the `k`-th tensor power of `R²`: the product
over the arcs of `D` of the cups of the spin model of the Temperley–Lieb algebras
(`TauCeti.TemperleyLieb.matchingVector`).

* For every unit `q` of a commutative ring, the vectors of the planar matchings are linearly
  independent (`TauCeti.TemperleyLieb.linearIndependent_matchingVector`). More precisely, they are
  determined by their values at the words that have `true` where an arc opens and `false` where it
  closes, and these values are arbitrary
  (`TauCeti.TemperleyLieb.bijective_sum_mul_matchingVector_openingWord`).
* At `q = 1` the cup is the invariant tensor of `SL₂`. A matrix `g` multiplies the vector of every
  perfect matching, planar or not, by `det g ^ (k / 2)`
  (`TauCeti.TemperleyLieb.kroneckerPower_mulVec_matchingVector`), so the matrices of determinant one
  fix it (`TauCeti.TemperleyLieb.kroneckerPower_mulVec_matchingVector_of_det_eq_one`).

## Main definitions

* `TauCeti.TemperleyLieb.matchingVector`: the vector of a perfect matching.
* `TauCeti.TemperleyLieb.openingWord`: the word of the points at which the arcs open.

## References

* G. Rumer, E. Teller and H. Weyl, *Eine für die Valenztheorie geeignete Basis der binären
  Vektorinvarianten*, Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1932), 499–504.
* G. Kuperberg, *Spiders for rank 2 Lie algebras*, Comm. Math. Phys. 180 (1996), 109–151,
  Theorem 2.2.
-/

public section

open Finset Module Matrix

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R] {k : ℕ}

/-- The vector of a perfect matching of `k` points in the `k`-th tensor power of `R²`: the product
of the cups over the arcs. -/
def matchingVector (q : Rˣ) (D : PerfectMatching (Fin k)) (s : Fin k → Bool) : R :=
  D.weight fun i j ↦ spinCup q (s i) (s j)

/-- The entry of the vector of a perfect matching at a word is the product of the cups over the
arcs. -/
theorem matchingVector_apply (q : Rˣ) (D : PerfectMatching (Fin k)) (s : Fin k → Bool) :
    matchingVector q D s = ∏ i with i < D.val i, spinCup q (s i) (s (D.val i)) := by
  rw [matchingVector, PerfectMatching.weight_def, prod_filter]

/-- The word of a perfect matching, with `true` at the points where an arc opens. -/
def openingWord (D : PerfectMatching (Fin k)) (i : Fin k) : Bool := decide (i < D.val i)

/-- The word of a perfect matching is `true` exactly where an arc opens. -/
@[simp]
theorem openingWord_eq_true_iff {D : PerfectMatching (Fin k)} {i : Fin k} :
    openingWord D i = true ↔ i < D.val i := decide_eq_true_iff

/-- The word of a perfect matching is `false` exactly where an arc closes. -/
@[simp]
theorem openingWord_eq_false_iff {D : PerfectMatching (Fin k)} {i : Fin k} :
    openingWord D i = false ↔ D.val i < i := by
  rw [← Bool.not_eq_true, openingWord_eq_true_iff, not_lt]
  exact ⟨fun h ↦ h.lt_of_ne (D.apply_ne i), le_of_lt⟩

/-- A planar matching is determined by the points at which its arcs open. -/
theorem openingWord_injective :
    Function.Injective fun x : PlanarMatching k ↦ openingWord x.val := fun x y h ↦ by
  refine PlanarMatching.dyckStep_injective (funext fun i ↦ ?_)
  have hi : i < x.val.val i ↔ i < y.val.val i := by
    rw [← openingWord_eq_true_iff, ← openingWord_eq_true_iff]
    exact iff_of_eq (congrArg (· = true) (congrFun h i))
  by_cases hx : i < x.val.val i
  · rw [PlanarMatching.dyckStep_eq_U_iff.2 hx, PlanarMatching.dyckStep_eq_U_iff.2 (hi.1 hx)]
  · rw [PlanarMatching.dyckStep_eq_D_iff.2 ((not_lt.1 hx).lt_of_ne (x.val.apply_ne i)),
      PlanarMatching.dyckStep_eq_D_iff.2
        ((not_lt.1 (mt hi.2 hx)).lt_of_ne (y.val.apply_ne i))]

/-- The value of the vector of a perfect matching at its own word is a unit. -/
theorem isUnit_matchingVector_openingWord (q : Rˣ) (D : PerfectMatching (Fin k)) :
    IsUnit (matchingVector q D (openingWord D)) := by
  rw [matchingVector_apply]
  refine IsUnit.prod_iff.2 fun i hi ↦ ?_
  have hi : i < D.val i := (mem_filter.1 hi).2
  rw [openingWord_eq_true_iff.2 hi, openingWord_eq_false_iff.2 (by rwa [D.apply_apply]),
    spinCup_true_false]
  exact q.isUnit.neg

/-- The word of a perfect matching is the lexicographically greatest one at which its vector does
not vanish. -/
theorem toLex_le_toLex_openingWord {q : Rˣ} {D : PerfectMatching (Fin k)} {s : Fin k → Bool}
    (h : matchingVector q D s ≠ 0) : toLex s ≤ toLex (openingWord D) := by
  by_contra! hlt
  obtain ⟨i, hi, hsi⟩ : ∃ i, (∀ j < i, openingWord D j = s j) ∧ openingWord D i < s i := hlt
  obtain ⟨hf, ht⟩ := Bool.lt_iff.1 hsi
  have hclose : D.val i < i := openingWord_eq_false_iff.1 hf
  have hopen : D.val i < D.val (D.val i) := by rwa [D.apply_apply]
  refine h ((matchingVector_apply q D s).trans
    (prod_eq_zero (mem_filter.2 ⟨mem_univ (D.val i), hopen⟩) ?_))
  rw [D.apply_apply, ht, ← hi _ hclose, openingWord_eq_true_iff.2 hopen, spinCup_self]

/-- **The vectors of the planar matchings are triangular at the words of the planar matchings**,
with units on the diagonal.
A linear combination of the vectors of the planar matchings is determined by its values at these
words, and the values are arbitrary. -/
theorem bijective_sum_mul_matchingVector_openingWord (q : Rˣ) :
    Function.Bijective fun (c : PlanarMatching k → R) (y : PlanarMatching k) ↦
      ∑ x, c x * matchingVector q x.val (openingWord y.val) := by
  classical
  let E : (PlanarMatching k → R) →ₗ[R] PlanarMatching k → R :=
    Fintype.linearCombination R fun x y ↦ matchingVector q x.val (openingWord y.val)
  suffices hE : Function.Surjective E by
    have h : (E : (PlanarMatching k → R) → PlanarMatching k → R) = fun c y ↦
        ∑ x, c x * matchingVector q x.val (openingWord y.val) := by
      ext c y
      simp [E, Fintype.linearCombination_apply]
    rw [← h]
    exact ⟨OrzechProperty.injective_of_surjective_endomorphism E hE, hE⟩
  rw [← LinearMap.range_eq_top]
  have hval (x y) : E (Pi.single x 1) y = matchingVector q x.val (openingWord y.val) := by
    simp [E, Fintype.linearCombination_apply_single]
  let b := Pi.basisFun R (PlanarMatching k)
  refine b.eq_top_of_mem_of_sub_smul_mem_span_image_apply_lt
    (fun x ↦ toLex (openingWord x.val)) (v := fun x ↦ E (Pi.single x 1))
    (u := fun x ↦ E (Pi.single x 1) x)
    (fun x ↦ by rw [hval]; exact isUnit_matchingVector_openingWord q x.val) (fun x ↦ ?_)
    (fun x ↦ ⟨_, rfl⟩)
  rw [Basis.mem_span_image]
  intro y hy
  have hne : (E (Pi.single x 1) - E (Pi.single x 1) x • b x) y ≠ 0 := by
    simpa [b] using Finsupp.mem_support_iff.1 hy
  have hyx : y ≠ x := by
    rintro rfl
    simp [b] at hne
  have h : matchingVector q x.val (openingWord y.val) ≠ 0 := by
    rw [← hval]
    simpa [b, hyx] using hne
  exact (toLex_le_toLex_openingWord h).lt_of_ne fun h ↦ hyx (openingWord_injective (toLex_inj.1 h))

/-- **The vectors of the planar matchings are linearly independent**, for every unit `q` of a
commutative ring. -/
theorem linearIndependent_matchingVector (q : Rˣ) :
    LinearIndependent R fun x : PlanarMatching k ↦ matchingVector q x.val := by
  refine Fintype.linearIndependent_iff.2 fun c hc ↦ congrFun ?_
  refine (bijective_sum_mul_matchingVector_openingWord q).injective (funext fun y ↦ ?_)
  simpa using congrFun hc (openingWord y.val)

/-! ### Invariance under `SL₂` -/

/-- A product over the points is a product over the arcs, one factor for each end. -/
private theorem prod_eq_prod_openings {M : Type*} [CommMonoid M] (D : PerfectMatching (Fin k))
    (f : Fin k → M) : ∏ i, f i = ∏ i : {i // i < D.val i}, f i * f (D.val i) := by
  refine (D.weight_apply_mul_apply f).symm.trans ?_
  rw [PerfectMatching.weight_def, ← prod_filter]
  exact prod_subtype _ (fun i ↦ by simp) _

/-- The spins at the two ends of each arc of a perfect matching determine all spins. -/
private theorem bijective_openings (D : PerfectMatching (Fin k)) :
    Function.Bijective fun (t : Fin k → Bool) (i : {i // i < D.val i}) ↦ (t i, t (D.val i)) := by
  refine ⟨fun t t' h ↦ funext fun i ↦ ?_, fun f ↦ ?_⟩
  · rcases lt_or_gt_of_ne (D.apply_ne i) with hi | hi
    · have := congrArg Prod.snd (congrFun h ⟨D.val i, by rwa [D.apply_apply]⟩)
      simpa only [D.apply_apply] using this
    · exact congrArg Prod.fst (congrFun h ⟨i, hi⟩)
  · refine ⟨fun i ↦ if h : i < D.val i then (f ⟨i, h⟩).1 else
      (f ⟨D.val i, by rw [D.apply_apply]; exact (not_lt.1 h).lt_of_ne (D.apply_ne i)⟩).2, ?_⟩
    funext ⟨i, hi⟩
    simp [hi, D.apply_apply, hi.not_gt]

/-- At `q = 1`, a matrix multiplies the cup by its determinant. -/
private theorem sum_mul_mul_spinCup_one (g : Matrix Bool Bool R) (a b : Bool) :
    ∑ p : Bool × Bool, g a p.1 * g b p.2 * spinCup 1 p.1 p.2 = g.det * spinCup 1 a b := by
  have hdet : g false false * g true true - g false true * g true false = g.det := by
    rw [← Matrix.det_reindex_self finTwoEquiv.symm g, Matrix.det_fin_two]
    rfl
  rw [Fintype.sum_prod_type]
  cases a <;> cases b <;>
    simp only [Fintype.sum_bool, spinCup_self, mul_zero, spinCup_true_false, Units.val_one,
      spinCup_false_true, zero_add, add_zero] <;>
    first | linear_combination hdet | linear_combination -hdet | ring1

/-- At `q = 1`, a matrix `g` acting on every factor of the `k`-th tensor power multiplies the vector
of every perfect matching of `k` points by `det g ^ (k / 2)`, one factor for each arc. -/
theorem kroneckerPower_mulVec_matchingVector (g : Matrix Bool Bool R)
    (D : PerfectMatching (Fin k)) :
    (g.kroneckerPower (Fin k)).mulVec (matchingVector 1 D) =
      g.det ^ (k / 2) • matchingVector 1 D := by
  have harc (h : Fin k → R) : ∏ i with i < D.val i, h i = ∏ i : {i // i < D.val i}, h i :=
    prod_subtype _ (fun i ↦ by simp) h
  have hdet : ∏ _i : {i // i < D.val i}, g.det = g.det ^ (k / 2) := by
    refine (harc fun _ ↦ g.det).symm.trans ((prod_filter _ _).trans ?_)
    refine (D.weight_def fun _ _ ↦ g.det).symm.trans ?_
    rw [PerfectMatching.weight_const, Fintype.card_fin]
  funext s
  simp only [Matrix.mulVec, dotProduct, kroneckerPower_apply, matchingVector_apply, harc,
    Pi.smul_apply, smul_eq_mul, prod_eq_prod_openings D fun i ↦ g (s i) _, ← prod_mul_distrib]
  rw [(bijective_openings D).sum_comp fun f : {i // i < D.val i} → Bool × Bool ↦
    ∏ i : {i // i < D.val i}, g (s i) (f i).1 * g (s (D.val i)) (f i).2 * spinCup 1 (f i).1 (f i).2]
  rw [← Fintype.prod_sum fun (i : {i // i < D.val i}) (p : Bool × Bool) ↦
    g (s i) p.1 * g (s (D.val i)) p.2 * spinCup 1 p.1 p.2]
  refine (prod_congr rfl fun (i : {i // i < D.val i}) _ ↦
    sum_mul_mul_spinCup_one g (s i) (s (D.val i))).trans ?_
  rw [prod_mul_distrib, hdet]

/-- **The vectors of perfect matchings are invariants of `SL₂`.** At `q = 1`, the vector of every
perfect matching of `k` points is fixed by the `k`-th Kronecker power of every matrix of determinant
one. -/
theorem kroneckerPower_mulVec_matchingVector_of_det_eq_one {g : Matrix Bool Bool R}
    (hg : g.det = 1) (D : PerfectMatching (Fin k)) :
    (g.kroneckerPower (Fin k)).mulVec (matchingVector 1 D) = matchingVector 1 D := by
  rw [kroneckerPower_mulVec_matchingVector, hg, one_pow, one_smul]

end TauCeti.TemperleyLieb
