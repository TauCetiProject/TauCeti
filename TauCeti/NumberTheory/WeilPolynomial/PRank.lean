/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Data.ZMod.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The `p`-rank of an integer polynomial and ordinary Weil polynomials

The `p`-rank of `P : ℤ[X]` is its degree minus the least index of a coefficient that `p` does not
divide. It is used to define ordinary and almost ordinary Weil polynomials over `𝔽_q`, with `p`
the smallest prime factor of `q`, and to test both properties on the middle coefficients.

## Main definitions

* `TauCeti.pRank p P`: `P.natDegree - sInf {j | ¬(p : ℤ) ∣ P.coeff j}`.
* `TauCeti.IsOrdinary q g P`: `pRank q.minFac P = g`.
* `TauCeti.IsAlmostOrdinary q g P`: `pRank q.minFac P + 1 = g`.

## Main statements

* `TauCeti.pRank_eq_natDegree_sub_natTrailingDegree`: the `p`-rank is the degree of `P` minus the
  trailing degree of its reduction modulo `p`.
* `TauCeti.pRank_mul`: for a prime `p`, the `p`-rank is additive on two polynomials whose
  reductions modulo `p` are nonzero, for instance on monic polynomials.
* `TauCeti.IsWeilSymmetric.pRank_le` and `TauCeti.IsWeilSymmetric.pRank_eq_iff_not_dvd_coeff`:
  for `0 < q`, `p ∣ q`, symmetric `P` of genus `g` with nonzero reduction modulo `p`, the
  `p`-rank is at most `g`, with equality if and only if `p` does not divide `P.coeff g`.
* `TauCeti.IsWeilSymmetric.isOrdinary_iff_not_dvd_coeff`: a monic symmetric polynomial is
  ordinary if and only if `p` does not divide its middle coefficient.
* `TauCeti.IsWeilSymmetric.isAlmostOrdinary_iff_dvd_coeff_and_not_dvd_coeff`: a symmetric
  polynomial is almost ordinary if and only if `p` divides `P.coeff g` and does not divide
  `P.coeff (g + 1)`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS (4) 2 (1969), 521–560.
-/

public section

namespace TauCeti

open Polynomial

/-- The **`p`-rank** of an integer polynomial `P`: its degree minus the least index `j` such that
`p` does not divide `P.coeff j`. When there is no such index, the infimum is `0` and the `p`-rank is
the degree. -/
noncomputable def pRank (p : ℕ) (P : ℤ[X]) : ℕ :=
  P.natDegree - sInf {j | ¬(p : ℤ) ∣ P.coeff j}

/-- A polynomial `P` is **ordinary** at `(q, g)` if its `p`-rank is `g`, where `p` is the smallest
prime factor of `q`. -/
def IsOrdinary (q g : ℕ) (P : ℤ[X]) : Prop :=
  pRank q.minFac P = g

/-- A polynomial `P` is **almost ordinary** at `(q, g)` if its `p`-rank is one less than `g`, where
`p` is the smallest prime factor of `q`. -/
def IsAlmostOrdinary (q g : ℕ) (P : ℤ[X]) : Prop :=
  pRank q.minFac P + 1 = g

variable {p q g : ℕ} {P Q : ℤ[X]}

/-- The defining formula of `pRank`. -/
theorem pRank_def (p : ℕ) (P : ℤ[X]) :
    pRank p P = P.natDegree - sInf {j | ¬(p : ℤ) ∣ P.coeff j} := by
  rw [pRank]

/-- The defining condition of `IsOrdinary`. -/
theorem isOrdinary_iff : IsOrdinary q g P ↔ pRank q.minFac P = g := by
  rw [IsOrdinary]

/-- The defining condition of `IsAlmostOrdinary`. -/
theorem isAlmostOrdinary_iff : IsAlmostOrdinary q g P ↔ pRank q.minFac P + 1 = g := by
  rw [IsAlmostOrdinary]

/-- The `p`-rank of `P` is the degree of `P` minus the trailing degree of its reduction
modulo `p`. -/
theorem pRank_eq_natDegree_sub_natTrailingDegree (p : ℕ) (P : ℤ[X]) :
    pRank p P = P.natDegree - (P.map (Int.castRingHom (ZMod p))).natTrailingDegree := by
  have hset : {j | ¬(p : ℤ) ∣ P.coeff j} =
      {j | (P.map (Int.castRingHom (ZMod p))).coeff j ≠ 0} := by
    ext j
    simp [ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [pRank_def, hset]
  congr 1
  by_cases h : P.map (Int.castRingHom (ZMod p)) = 0
  · simp [h]
  · exact IsLeast.csInf_eq ⟨mem_support_iff.1 (natTrailingDegree_mem_support_of_ne_zero h),
      fun j hj ↦ natTrailingDegree_le_of_ne_zero hj⟩

/-- The `p`-rank of a polynomial is at most its degree. -/
theorem pRank_le_natDegree (p : ℕ) (P : ℤ[X]) : pRank p P ≤ P.natDegree := by
  rw [pRank_def]
  exact Nat.sub_le _ _

/-- The `p`-rank of `1` is zero. -/
@[simp]
theorem pRank_one (p : ℕ) : pRank p 1 = 0 := by
  simp [pRank_def]

/-- **The `p`-rank is additive on products**: for a prime `p` and polynomials `P`, `Q` whose
reductions modulo `p` are nonzero (for instance, monic polynomials). -/
theorem pRank_mul (hp : p.Prime) (hP : P.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ≠ 0) : pRank p (P * Q) = pRank p P + pRank p Q := by
  have : Fact p.Prime := ⟨hp⟩
  have hP0 : P ≠ 0 := fun h ↦ hP (by rw [h, Polynomial.map_zero])
  have hQ0 : Q ≠ 0 := fun h ↦ hQ (by rw [h, Polynomial.map_zero])
  simp only [pRank_eq_natDegree_sub_natTrailingDegree, Polynomial.map_mul]
  rw [natDegree_mul hP0 hQ0, natTrailingDegree_mul hP hQ]
  have hle (R : ℤ[X]) : (R.map (Int.castRingHom (ZMod p))).natTrailingDegree ≤ R.natDegree :=
    (natTrailingDegree_le_natDegree _).trans natDegree_map_le
  have := hle P
  have := hle Q
  omega

/-- For `0 < q`, a divisor `p` of `q` divides every coefficient of a `q`-symmetric polynomial of
genus `g` below the middle degree `g`. -/
theorem IsWeilSymmetric.dvd_coeff_of_lt (hP : IsWeilSymmetric q g P) (hq : 0 < q) (hpq : p ∣ q)
    {j : ℕ} (hj : j < g) : (p : ℤ) ∣ P.coeff j := by
  have h := hP.coeff_sub_eq hq (Nat.sub_le g j)
  rw [Nat.sub_sub_self hj.le] at h
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_pow (Int.natCast_dvd_natCast.2 hpq) (by omega)) _

/-- For `0 < q` and `p ∣ q`, the reduction modulo `p` of a `q`-symmetric polynomial of genus `g`
has trailing degree at least `g`, when this reduction is nonzero. -/
theorem IsWeilSymmetric.le_natTrailingDegree_map (hP : IsWeilSymmetric q g P) (hq : 0 < q)
    (hpq : p ∣ q) (h0 : P.map (Int.castRingHom (ZMod p)) ≠ 0) :
    g ≤ (P.map (Int.castRingHom (ZMod p))).natTrailingDegree := by
  refine le_natTrailingDegree h0 fun j hj ↦ ?_
  rw [coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hP.dvd_coeff_of_lt hq hpq hj

/-- For `0 < q` and `p ∣ q`, a `q`-symmetric polynomial of genus `g` whose reduction modulo `p` is
nonzero has `p`-rank at most `g`. -/
theorem IsWeilSymmetric.pRank_le (hP : IsWeilSymmetric q g P) (hq : 0 < q) (hpq : p ∣ q)
    (h0 : P.map (Int.castRingHom (ZMod p)) ≠ 0) : pRank p P ≤ g := by
  have := hP.le_natTrailingDegree_map hq hpq h0
  rw [pRank_eq_natDegree_sub_natTrailingDegree, hP.natDegree_eq]
  omega

/-- For `0 < q` and `p ∣ q`, a `q`-symmetric polynomial of genus `g` whose reduction modulo `p` is
nonzero has `p`-rank `g` if and only if `p` does not divide its middle coefficient. -/
theorem IsWeilSymmetric.pRank_eq_iff_not_dvd_coeff (hP : IsWeilSymmetric q g P) (hq : 0 < q)
    (hpq : p ∣ q) (h0 : P.map (Int.castRingHom (ZMod p)) ≠ 0) :
    pRank p P = g ↔ ¬(p : ℤ) ∣ P.coeff g := by
  have hge := hP.le_natTrailingDegree_map hq hpq h0
  have hle : (P.map (Int.castRingHom (ZMod p))).natTrailingDegree ≤ 2 * g :=
    hP.natDegree_eq ▸ (natTrailingDegree_le_natDegree _).trans natDegree_map_le
  have hcoeff : (P.map (Int.castRingHom (ZMod p))).coeff g ≠ 0 ↔ ¬(p : ℤ) ∣ P.coeff g := by
    rw [coeff_map, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [pRank_eq_natDegree_sub_natTrailingDegree, hP.natDegree_eq, ← hcoeff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm : (P.map (Int.castRingHom (ZMod p))).natTrailingDegree = g := by omega
    have := mem_support_iff.1 (natTrailingDegree_mem_support_of_ne_zero h0)
    rwa [hm] at this
  · have := natTrailingDegree_le_of_ne_zero h
    omega

/-- For `0 < q`, `p ∣ q` and a `q`-symmetric polynomial `P` of genus `g`, one has
`pRank p P + 1 = g` if and only if `p` divides `P.coeff g` and does not divide `P.coeff (g + 1)`. -/
theorem IsWeilSymmetric.pRank_add_one_eq_iff_dvd_coeff_and_not_dvd_coeff
    (hP : IsWeilSymmetric q g P) (hq : 0 < q) (hpq : p ∣ q) :
    pRank p P + 1 = g ↔ (p : ℤ) ∣ P.coeff g ∧ ¬(p : ℤ) ∣ P.coeff (g + 1) := by
  have hcoeff (j : ℕ) : (P.map (Int.castRingHom (ZMod p))).coeff j = 0 ↔ (p : ℤ) ∣ P.coeff j := by
    rw [coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  -- If `p` divides all coefficients, both sides are false.
  by_cases h0 : P.map (Int.castRingHom (ZMod p)) = 0
  · rw [pRank_eq_natDegree_sub_natTrailingDegree, h0, hP.natDegree_eq, natTrailingDegree_zero]
    refine iff_of_false (by omega) fun h ↦ h.2 ?_
    rw [← hcoeff, h0, coeff_zero]
  have hge := hP.le_natTrailingDegree_map hq hpq h0
  have hle : (P.map (Int.castRingHom (ZMod p))).natTrailingDegree ≤ 2 * g :=
    hP.natDegree_eq ▸ (natTrailingDegree_le_natDegree _).trans natDegree_map_le
  have hne := mem_support_iff.1 (natTrailingDegree_mem_support_of_ne_zero h0)
  rw [pRank_eq_natDegree_sub_natTrailingDegree, hP.natDegree_eq, ← hcoeff, ← hcoeff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have ht : (P.map (Int.castRingHom (ZMod p))).natTrailingDegree = g + 1 := by omega
    exact ⟨coeff_eq_zero_of_lt_natTrailingDegree (by omega), ht ▸ hne⟩
  · have := natTrailingDegree_le_of_ne_zero h2
    have : (P.map (Int.castRingHom (ZMod p))).natTrailingDegree ≠ g := fun ht ↦ hne (by rwa [ht])
    omega

/-- **Ordinarity is read off the middle coefficient**: for `0 < q` with `q ≠ 1`, a monic
`q`-symmetric polynomial of genus `g` is ordinary if and only if the smallest prime factor of `q`
does not divide its coefficient of degree `g`. -/
theorem IsWeilSymmetric.isOrdinary_iff_not_dvd_coeff (hP : IsWeilSymmetric q g P) (hm : P.Monic)
    (hq : 0 < q) (hq1 : q ≠ 1) : IsOrdinary q g P ↔ ¬(q.minFac : ℤ) ∣ P.coeff g := by
  have : Fact q.minFac.Prime := ⟨Nat.minFac_prime hq1⟩
  rw [isOrdinary_iff]
  exact hP.pRank_eq_iff_not_dvd_coeff hq q.minFac_dvd (hm.map _).ne_zero

/-- **Almost ordinarity is read off two coefficients**: for `0 < q`, a `q`-symmetric polynomial of
genus `g` is almost ordinary if and only if the smallest prime factor of `q` divides its
coefficient of degree `g` and does not divide its coefficient of degree
`g + 1`. -/
theorem IsWeilSymmetric.isAlmostOrdinary_iff_dvd_coeff_and_not_dvd_coeff
    (hP : IsWeilSymmetric q g P) (hq : 0 < q) :
    IsAlmostOrdinary q g P ↔
      (q.minFac : ℤ) ∣ P.coeff g ∧ ¬(q.minFac : ℤ) ∣ P.coeff (g + 1) := by
  rw [isAlmostOrdinary_iff]
  exact hP.pRank_add_one_eq_iff_dvd_coeff_and_not_dvd_coeff hq q.minFac_dvd

/-- The polynomial `X ^ 4 - X ^ 3 - 2 * X + 4` is almost ordinary and not ordinary at `(2, 2)`. -/
example : IsAlmostOrdinary 2 2 (X ^ 4 - X ^ 3 - 2 * X + 4) ∧
    ¬IsOrdinary 2 2 (X ^ 4 - X ^ 3 - 2 * X + 4) := by
  have hm : (X ^ 4 - X ^ 3 - 2 * X + 4 : ℤ[X]).Monic := by monicity!
  have hP : IsWeilSymmetric 2 2 (X ^ 4 - X ^ 3 - 2 * X + 4) := by
    refine isWeilSymmetric_iff.2 ⟨by compute_degree!, fun j hj ↦ ?_⟩
    interval_cases j <;> norm_num [coeff_X, coeff_X_pow]
  rw [hP.isAlmostOrdinary_iff_dvd_coeff_and_not_dvd_coeff two_pos,
    hP.isOrdinary_iff_not_dvd_coeff hm two_pos (by norm_num)]
  norm_num [Nat.minFac_two, coeff_X, coeff_X_pow]

end TauCeti
