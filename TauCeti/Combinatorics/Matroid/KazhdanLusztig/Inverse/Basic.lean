/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.SignTwist
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.StrictChain
public import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Incidence
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.GeometricInverse
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Restriction
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Units
import TauCeti.Order.Interval.Set.OrderIso
import Mathlib.Tactic.LinearCombination

/-!
# The inverse Kazhdan–Lusztig polynomial of a matroid

Let `f` be the Kazhdan–Lusztig function of the lattice of flats of a finite matroid `M`
(`Matroid.kazhdanLusztigIncidence`), whose entry at `F ≤ G` is the Kazhdan–Lusztig polynomial of the
interval minor `(M ↾ G) ／ F`. It is `1` on the diagonal, so it is a unit of the incidence algebra.
The *inverse Kazhdan–Lusztig polynomial* `Q_M` is the entry at the whole lattice of flats of
`(-1) ^ (r(G) - r(F)) f⁻¹(F, G)`. For a loopless matroid of positive rank it is determined
recursively by

`∑ F, (-1) ^ r(F) P_{M ↾ F} Q_{M ／ F} = 0`,

and equally by the same relation with `P` and `Q` exchanged.

## Main declarations

* `Matroid.inverseKazhdanLusztigIncidence`, `Matroid.inverseKazhdanLusztigPolynomial`: the signed
  inverse of the Kazhdan–Lusztig function and the inverse Kazhdan–Lusztig polynomial.
* `Matroid.inverseKazhdanLusztigIncidence_apply_of_le`: the entry at `F ≤ G` of the former is the
  inverse Kazhdan–Lusztig polynomial of `(M ↾ G) ／ F`.
* `Matroid.inverseKazhdanLusztigPolynomial_eq_of_orderIso`: the polynomial depends only on the
  lattice of flats.
* `Matroid.sum_neg_one_pow_mul_kazhdanLusztigPolynomial_mul_inverseKazhdanLusztigPolynomial` and
  `Matroid.sum_neg_one_pow_mul_inverseKazhdanLusztigPolynomial_mul_kazhdanLusztigPolynomial`: the
  two relations above.
* `Matroid.inverseKazhdanLusztigIncidence_apply_eq_sum_strictChains`: the expansion over the strict
  chains of flats.
* `Matroid.two_mul_natDegree_inverseKazhdanLusztigPolynomial_lt`: the degree is less than half the
  rank.

## References

* A. L. L. Gao and M. H. Y. Xie, *The inverse Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:2007.15349.
* T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *Singular Hodge theory for
  combinatorial geometries*, arXiv:2010.06088v2, Remark 1.16.
-/

public section

open Finset Polynomial IncidenceAlgebra TauCeti
open scoped Ring

namespace Matroid

variable {α β : Type*}

section Defs

variable (M : Matroid α)

open scoped Classical in
/-- The **inverse Kazhdan–Lusztig function** of the lattice of flats of a finite matroid: the
inverse of the Kazhdan–Lusztig function in the incidence algebra, with the entry at `F ≤ G`
multiplied by the sign `(-1) ^ (r(G) - r(F))`. -/
noncomputable def inverseKazhdanLusztigIncidence [M.Finite] : IncidenceAlgebra ℤ[X] M.Flat :=
  incidenceSignTwist (grade ℕ) M.kazhdanLusztigIncidence⁻¹ʳ

open scoped Classical in
/-- The **inverse Kazhdan–Lusztig polynomial** of a finite matroid: the entry of the inverse
Kazhdan–Lusztig function at the whole lattice of flats. It depends only on the lattice of flats, so
loops do not matter. Its value at an infinite matroid is `0` and has no significance. -/
noncomputable def inverseKazhdanLusztigPolynomial : ℤ[X] :=
  if _ : M.Finite then M.inverseKazhdanLusztigIncidence ⊥ ⊤ else 0

end Defs

variable {M : Matroid α} {N : Matroid β} [M.Finite] [N.Finite]

/-- The entry of the inverse Kazhdan–Lusztig function at the whole lattice of flats. -/
lemma inverseKazhdanLusztigIncidence_bot_top :
    M.inverseKazhdanLusztigIncidence ⊥ ⊤ = M.inverseKazhdanLusztigPolynomial := by
  rw [inverseKazhdanLusztigPolynomial, dite_eq_left ‹M.Finite›]

section Convolution

variable [DecidableEq M.Flat]

/-- The inverse Kazhdan–Lusztig function is the sign twist of the inverse of the Kazhdan–Lusztig
function. -/
theorem inverseKazhdanLusztigIncidence_def :
    M.inverseKazhdanLusztigIncidence =
      incidenceSignTwist (grade ℕ) M.kazhdanLusztigIncidence⁻¹ʳ := by
  rw [inverseKazhdanLusztigIncidence]
  congr!

/-- The inverse Kazhdan–Lusztig function is a right inverse of the sign twist of the
Kazhdan–Lusztig function. -/
@[simp] theorem incidenceSignTwist_kazhdanLusztigIncidence_mul_inverseKazhdanLusztigIncidence :
    incidenceSignTwist (grade ℕ) M.kazhdanLusztigIncidence * M.inverseKazhdanLusztigIncidence =
      1 := by
  rw [inverseKazhdanLusztigIncidence_def, ← map_mul,
    Ring.mul_inverse_cancel _ isUnit_kazhdanLusztigIncidence, map_one]

/-- The inverse Kazhdan–Lusztig function is a left inverse of the sign twist of the
Kazhdan–Lusztig function. -/
@[simp] theorem inverseKazhdanLusztigIncidence_mul_incidenceSignTwist_kazhdanLusztigIncidence :
    M.inverseKazhdanLusztigIncidence * incidenceSignTwist (grade ℕ) M.kazhdanLusztigIncidence =
      1 := by
  rw [inverseKazhdanLusztigIncidence_def, ← map_mul,
    Ring.inverse_mul_cancel _ isUnit_kazhdanLusztigIncidence, map_one]

/-- **The strict-chain expansion.** The entry of the inverse Kazhdan–Lusztig function at `F ≤ G` is
the sum over the strict chains of flats `F = F₀ < ⋯ < Fₘ = G` of `(-1) ^ (r(G) - r(F) + m)` times
the product of the Kazhdan–Lusztig polynomials of the minors `(M ↾ Fᵢ) ／ Fᵢ₋₁`. A chain has at
most `r(G) - r(F)` steps. If `F ≤ G` does not hold, there are no chains and both sides are zero. -/
theorem inverseKazhdanLusztigIncidence_apply_eq_sum_strictChains (F G : M.Flat) :
    M.inverseKazhdanLusztigIncidence F G =
      ∑ m ∈ range (grade ℕ G - grade ℕ F + 1), ∑ l ∈ strictChains F G m,
        (-1) ^ (grade ℕ G - grade ℕ F + m) *
          (l.zipWith M.kazhdanLusztigIncidence l.tail).prod := by
  by_cases hFG : F ≤ G
  swap
  · rw [apply_eq_zero_of_not_le hFG]
    exact (sum_eq_zero fun m _ ↦ sum_eq_zero fun l hl ↦
      absurd (le_of_mem_strictChains hl) hFG).symm
  have hf : 1 - -(M.kazhdanLusztigIncidence - 1) = M.kazhdanLusztigIncidence := by
    rw [neg_sub, sub_sub_cancel]
  have hinv : M.kazhdanLusztigIncidence⁻¹ʳ =
      (-(M.kazhdanLusztigIncidence - 1)).geometricInverse (grade ℕ) := by
    rw [geometricInverse_eq_inverse_one_sub _ _ (fun F ↦ by simp [IncidenceAlgebra.sub_apply])
      grade_strictMono, hf]
  rw [inverseKazhdanLusztigIncidence_def, incidenceSignTwist_apply_of_le _ _ (grade_mono hFG), hinv,
    geometricInverse_neg_sub_one_apply_eq_sum_strictChains _ kazhdanLusztigIncidence_self]
  simp only [mul_sum, pow_add, mul_assoc]

end Convolution

/-- The inverse Kazhdan–Lusztig function is `1` on the diagonal. -/
@[simp] lemma inverseKazhdanLusztigIncidence_self (F : M.Flat) :
    M.inverseKazhdanLusztigIncidence F F = 1 := by
  classical
  have h := incidenceSignTwist_kazhdanLusztigIncidence_mul_inverseKazhdanLusztigIncidence (M := M)
  simpa using (mul_eq_one_iff.1 h).1 F

/-- The entries of the inverse Kazhdan–Lusztig function only depend on the isomorphism type of the
interval of flats. -/
theorem inverseKazhdanLusztigIncidence_apply_eq_of_Icc {F G : M.Flat} {F' G' : N.Flat}
    (e : Set.Icc F G ≃o Set.Icc F' G') :
    M.inverseKazhdanLusztigIncidence F G = N.inverseKazhdanLusztigIncidence F' G' := by
  classical
  refine e.inv_apply_eq_of_Icc
    inverseKazhdanLusztigIncidence_mul_incidenceSignTwist_kazhdanLusztigIncidence
    incidenceSignTwist_kazhdanLusztigIncidence_mul_inverseKazhdanLusztigIncidence fun x y hxy ↦ ?_
  -- the interval `[x, y]` is isomorphic to its image under `e`
  let e' : Set.Icc (x : M.Flat) y ≃o Set.Icc (e x : N.Flat) (e y) :=
    (Set.Icc.iccOrderIso x y).symm.trans ((e.Icc x y).trans (Set.Icc.iccOrderIso (e x) (e y)))
  have hxy' : e x ≤ e y := e.monotone hxy
  have hrank := congrArg ENat.toNat <| Flat.eRank_eq_of_orderIso
    ((Flat.iccOrderIso (F := (x : M.Flat)) hxy).symm.trans
      (e'.trans (Flat.iccOrderIso (F := (e x : N.Flat)) hxy')))
  rw [Flat.toNat_eRank_restrict_contract hxy, Flat.toNat_eRank_restrict_contract hxy'] at hrank
  rw [incidenceSignTwist_apply_of_le _ _ (grade_mono (Subtype.coe_le_coe.2 hxy)),
    incidenceSignTwist_apply_of_le _ _ (grade_mono (Subtype.coe_le_coe.2 hxy')),
    kazhdanLusztigIncidence_apply_eq_of_Icc e']
  simp only [Flat.grade_eq_toNat_eRk, hrank]

/-- The inverse Kazhdan–Lusztig polynomial of a finite matroid depends only on its lattice of
flats. -/
theorem inverseKazhdanLusztigPolynomial_eq_of_orderIso (e : M.Flat ≃o N.Flat) :
    M.inverseKazhdanLusztigPolynomial = N.inverseKazhdanLusztigPolynomial := by
  rw [← inverseKazhdanLusztigIncidence_bot_top, ← inverseKazhdanLusztigIncidence_bot_top,
    ← map_bot e, ← map_top e]
  exact inverseKazhdanLusztigIncidence_apply_eq_of_Icc (e.Icc ⊥ ⊤)

/-- The entry of the inverse Kazhdan–Lusztig function at `F ≤ G` is the inverse Kazhdan–Lusztig
polynomial of the interval minor `(M ↾ G) ／ F`. -/
theorem inverseKazhdanLusztigIncidence_apply_of_le {F G : M.Flat} (hFG : F ≤ G) :
    M.inverseKazhdanLusztigIncidence F G =
      ((M ↾ (G : Set α)) ／ (F : Set α)).inverseKazhdanLusztigPolynomial := by
  rw [← inverseKazhdanLusztigIncidence_bot_top]
  exact inverseKazhdanLusztigIncidence_apply_eq_of_Icc ((Flat.iccOrderIso hFG).trans
    (OrderIso.Set.univ.symm.trans (Set.orderIsoOfEq _ _ Set.Icc_bot_top.symm)))

/-- The entry of the inverse Kazhdan–Lusztig function at `⊥ ≤ F` is the inverse Kazhdan–Lusztig
polynomial of the restriction `M ↾ F`. -/
@[simp] lemma inverseKazhdanLusztigIncidence_bot (F : M.Flat) :
    M.inverseKazhdanLusztigIncidence ⊥ F =
      (M ↾ (F : Set α)).inverseKazhdanLusztigPolynomial := by
  rw [← inverseKazhdanLusztigIncidence_bot_top]
  exact inverseKazhdanLusztigIncidence_apply_eq_of_Icc
    ((Set.orderIsoOfEq _ _ Set.Icc_bot).trans ((Flat.iicOrderIso F).trans
      (OrderIso.Set.univ.symm.trans (Set.orderIsoOfEq _ _ Set.Icc_bot_top.symm))))

/-- The entry of the inverse Kazhdan–Lusztig function at `F ≤ M.E` is the inverse Kazhdan–Lusztig
polynomial of the contraction `M ／ F`. -/
@[simp] lemma inverseKazhdanLusztigIncidence_top (F : M.Flat) :
    M.inverseKazhdanLusztigIncidence F ⊤ =
      (M ／ (F : Set α)).inverseKazhdanLusztigPolynomial := by
  simp [inverseKazhdanLusztigIncidence_apply_of_le]

/-- Contracting the loops does not change the inverse Kazhdan–Lusztig polynomial. -/
@[simp] lemma inverseKazhdanLusztigPolynomial_contract_loops :
    (M ／ M.loops).inverseKazhdanLusztigPolynomial = M.inverseKazhdanLusztigPolynomial := by
  rw [← Flat.coe_bot, ← inverseKazhdanLusztigIncidence_top, inverseKazhdanLusztigIncidence_bot_top]

/-- Relabelling the ground set does not change the inverse Kazhdan–Lusztig polynomial. -/
@[simp] theorem inverseKazhdanLusztigPolynomial_map {f : α → β} (hf : Set.InjOn f M.E) :
    (M.map f hf).inverseKazhdanLusztigPolynomial = M.inverseKazhdanLusztigPolynomial :=
  (inverseKazhdanLusztigPolynomial_eq_of_orderIso (Flat.mapOrderIso hf)).symm

/-- Restricting a finite matroid to a set of elements that meets every parallel class does not
change its inverse Kazhdan–Lusztig polynomial. In particular a matroid and its simplification have
the same inverse Kazhdan–Lusztig polynomial. -/
theorem inverseKazhdanLusztigPolynomial_restrict_of_representatives {R : Set α} (hR : R ⊆ M.E)
    (h : ∀ e ∈ M.E \ M.loops, ∃ r ∈ R, e ∈ M.closure {r}) :
    (M ↾ R).inverseKazhdanLusztigPolynomial = M.inverseKazhdanLusztigPolynomial :=
  have := (M.restrict_isRestriction R hR).finite
  (inverseKazhdanLusztigPolynomial_eq_of_orderIso
    (Flat.restrictOrderIsoOfRepresentatives hR h)).symm

/-- The inverse Kazhdan–Lusztig polynomial of a finite matroid of rank zero is `1`. -/
theorem inverseKazhdanLusztigPolynomial_eq_one_of_eRank_eq_zero (h : M.eRank = 0) :
    M.inverseKazhdanLusztigPolynomial = 1 := by
  rw [← inverseKazhdanLusztigIncidence_bot_top, Flat.bot_eq_top_iff.2 h,
    inverseKazhdanLusztigIncidence_self]

/-- The inverse Kazhdan–Lusztig polynomial of the empty matroid is `1`. -/
@[simp] theorem inverseKazhdanLusztigPolynomial_emptyOn :
    (emptyOn α).inverseKazhdanLusztigPolynomial = 1 :=
  inverseKazhdanLusztigPolynomial_eq_one_of_eRank_eq_zero (eRank_emptyOn α)

/-- **The strict half-degree bound** for the entries of the inverse Kazhdan–Lusztig function off the
diagonal. -/
theorem two_mul_natDegree_inverseKazhdanLusztigIncidence_lt {F G : M.Flat} (hFG : F < G) :
    2 * (M.inverseKazhdanLusztigIncidence F G).natDegree < grade ℕ G - grade ℕ F := by
  classical
  refine two_mul_natDegree_apply_lt_of_mul_eq_one
    incidenceSignTwist_kazhdanLusztigIncidence_mul_inverseKazhdanLusztigIncidence
    (fun F ↦ by simp) (fun F G h ↦ ?_) hFG
  rw [natDegree_incidenceSignTwist_apply]
  exact two_mul_natDegree_kazhdanLusztigIncidence_lt h

/-- The degree of the inverse Kazhdan–Lusztig polynomial of a finite matroid of positive rank is
less than half the rank. -/
theorem two_mul_natDegree_inverseKazhdanLusztigPolynomial_lt (h : 0 < M.eRank) :
    2 * M.inverseKazhdanLusztigPolynomial.natDegree < M.eRank.toNat := by
  have hlt : (⊥ : M.Flat) < ⊤ := bot_le.lt_of_ne fun htop ↦
    h.ne' (Flat.bot_eq_top_iff.1 htop)
  simpa using two_mul_natDegree_inverseKazhdanLusztigIncidence_lt hlt

/-- The degree of an entry of the inverse Kazhdan–Lusztig function is at most the rank of the
interval. -/
theorem natDegree_inverseKazhdanLusztigIncidence_le (F G : M.Flat) :
    (M.inverseKazhdanLusztigIncidence F G).natDegree ≤ grade ℕ G - grade ℕ F := by
  by_cases hFG : F ≤ G
  · obtain rfl | hlt := hFG.eq_or_lt
    · simp
    · have := two_mul_natDegree_inverseKazhdanLusztigIncidence_lt hlt
      omega
  · simp [apply_eq_zero_of_not_le hFG]

variable (M)

/-- For a finite loopless matroid `M`, the sum over the flats `F` of
`(-1) ^ r(F) P_{M ↾ F} Q_{M ／ F}` is `1` in rank zero and `0` in positive rank. -/
theorem sum_neg_one_pow_mul_kazhdanLusztigPolynomial_mul_inverseKazhdanLusztigPolynomial
    [M.Loopless] :
    ∑ F ∈ Icc (⊥ : M.Flat) ⊤, (-1) ^ (M.eRk F).toNat *
      (M ↾ (F : Set α)).kazhdanLusztigPolynomial *
        (M ／ (F : Set α)).inverseKazhdanLusztigPolynomial = if M.eRank = 0 then 1 else 0 := by
  classical
  simp only [← Flat.bot_eq_top_iff]
  rw [← IncidenceAlgebra.one_apply,
    ← incidenceSignTwist_kazhdanLusztigIncidence_mul_inverseKazhdanLusztigIncidence,
    IncidenceAlgebra.mul_apply]
  refine sum_congr rfl fun F _ ↦ ?_
  simp

/-- For a finite matroid `M`, the sum over the flats `F` of
`(-1) ^ r(F) Q_{M ↾ F} P_{M ／ F}` is `1` in rank zero and `0` in positive rank. -/
theorem sum_neg_one_pow_mul_inverseKazhdanLusztigPolynomial_mul_kazhdanLusztigPolynomial :
    ∑ F ∈ Icc (⊥ : M.Flat) ⊤, (-1) ^ (M.eRk F).toNat *
      (M ↾ (F : Set α)).inverseKazhdanLusztigPolynomial *
        (M ／ (F : Set α)).kazhdanLusztigPolynomial = if M.eRank = 0 then 1 else 0 := by
  classical
  have hs : (-1 : ℤ[X]) ^ M.eRank.toNat * (-1) ^ M.eRank.toNat = 1 := neg_one_pow_mul_neg_one_pow _
  have h : ∑ F ∈ Icc (⊥ : M.Flat) ⊤, (-1) ^ (M.eRk F).toNat *
      (M ↾ (F : Set α)).inverseKazhdanLusztigPolynomial *
        (M ／ (F : Set α)).kazhdanLusztigPolynomial =
      (-1) ^ M.eRank.toNat * (1 : IncidenceAlgebra ℤ[X] M.Flat) ⊥ ⊤ := by
    rw [← inverseKazhdanLusztigIncidence_mul_incidenceSignTwist_kazhdanLusztigIncidence,
      IncidenceAlgebra.mul_apply, mul_sum]
    refine sum_congr rfl fun F _ ↦ ?_
    simp only [inverseKazhdanLusztigIncidence_bot, incidenceSignTwist_apply,
      Flat.grade_eq_toNat_eRk, Flat.coe_top, eRk_ground, kazhdanLusztigIncidence_top, pow_add]
    linear_combination -((-1) ^ (M.eRk F).toNat *
      (M ↾ (F : Set α)).inverseKazhdanLusztigPolynomial *
        (M ／ (F : Set α)).kazhdanLusztigPolynomial) * hs
  rw [h, IncidenceAlgebra.one_apply]
  simp only [Flat.bot_eq_top_iff]
  split_ifs with hr <;> simp [hr]

end Matroid
