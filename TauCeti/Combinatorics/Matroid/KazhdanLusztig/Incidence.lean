/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Reflect
public import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Existence
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Units
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Flats
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Interval
import TauCeti.Combinatorics.Matroid.Rank.ENat
import TauCeti.Order.Interval.Set.OrderIso

/-!
# The Kazhdan–Lusztig function of the lattice of flats

For a finite matroid `M`, the Kazhdan–Lusztig polynomials and the characteristic polynomials of the
interval minors `(M ↾ G) ／ F` are the entries of two incidence functions `f` and `κ` on the lattice
of flats of `M`. In the incidence algebra of the lattice of flats, with `IncidenceAlgebra.reflect`
the reversal of polynomials in the rank of the interval,

* the reversal of `κ` is the inverse of `κ`
  (`Matroid.reflect_characteristicIncidence_mul_characteristicIncidence`), and
* the reversal of `f` is `κ * f` (`Matroid.reflect_kazhdanLusztigIncidence`).

So `κ` is a kernel and `f` its Kazhdan–Lusztig function, in the sense of Kazhdan–Lusztig–Stanley
theory. No hypothesis on loops is needed, since the interval minors are always loopless.

## References

* B. Elias, N. Proudfoot and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:1412.7408v2, Lemma 2.1 and Theorem 2.2.
* N. Proudfoot, *The algebraic geometry of Kazhdan–Lusztig–Stanley polynomials*,
  arXiv:1712.01250, §2.
-/

public section

open Finset Polynomial IncidenceAlgebra

namespace Matroid

variable {α β : Type*}

section Defs

variable (M : Matroid α)

open scoped Classical in
/-- The Kazhdan–Lusztig function of the lattice of flats of a matroid: the entry at `F ≤ G` is the
Kazhdan–Lusztig polynomial of the interval minor `(M ↾ G) ／ F`. -/
noncomputable def kazhdanLusztigIncidence : IncidenceAlgebra ℤ[X] M.Flat where
  toFun F G := if F ≤ G then ((M ↾ (G : Set α)) ／ (F : Set α)).kazhdanLusztigPolynomial else 0
  eq_zero_of_not_le' _ _ h := ite_eq_right h

open scoped Classical in
/-- The incidence function on the lattice of flats of a finite matroid whose entry at `F ≤ G` is the
characteristic polynomial of the interval minor `(M ↾ G) ／ F`. -/
noncomputable def characteristicIncidence [M.Finite] : IncidenceAlgebra ℤ[X] M.Flat where
  toFun F G := if F ≤ G then ((M ↾ (G : Set α)) ／ (F : Set α)).characteristicPolynomial else 0
  eq_zero_of_not_le' _ _ h := ite_eq_right h

end Defs

variable {M : Matroid α} {N : Matroid β} {F G : M.Flat} {F' G' : N.Flat}

lemma kazhdanLusztigIncidence_apply_of_le (hFG : F ≤ G) :
    M.kazhdanLusztigIncidence F G =
      ((M ↾ (G : Set α)) ／ (F : Set α)).kazhdanLusztigPolynomial :=
  ite_eq_left hFG

/-- In a loopless matroid the entry of the Kazhdan–Lusztig function at `∅ ≤ F` is the
Kazhdan–Lusztig polynomial of the restriction `M ↾ F`. -/
@[simp] lemma kazhdanLusztigIncidence_bot [M.Loopless] (F : M.Flat) :
    M.kazhdanLusztigIncidence ⊥ F = (M ↾ (F : Set α)).kazhdanLusztigPolynomial := by
  simp [kazhdanLusztigIncidence_apply_of_le]

/-- The entry of the Kazhdan–Lusztig function at `F ≤ M.E` is the Kazhdan–Lusztig polynomial of the
contraction `M ／ F`. -/
@[simp] lemma kazhdanLusztigIncidence_top (F : M.Flat) :
    M.kazhdanLusztigIncidence F ⊤ = (M ／ (F : Set α)).kazhdanLusztigPolynomial := by
  simp [kazhdanLusztigIncidence_apply_of_le]

lemma characteristicIncidence_apply_of_le [M.Finite] (hFG : F ≤ G) :
    M.characteristicIncidence F G =
      ((M ↾ (G : Set α)) ／ (F : Set α)).characteristicPolynomial :=
  ite_eq_left hFG

/-- The entry of the characteristic function at `F ≤ M.E` is the characteristic polynomial of the
contraction `M ／ F`. -/
@[simp] lemma characteristicIncidence_top [M.Finite] (F : M.Flat) :
    M.characteristicIncidence F ⊤ = (M ／ (F : Set α)).characteristicPolynomial := by
  simp [characteristicIncidence_apply_of_le]

/-- In a loopless matroid the entry of the characteristic function at `∅ ≤ F` is the characteristic
polynomial of the restriction `M ↾ F`. -/
@[simp] lemma characteristicIncidence_bot [M.Finite] [M.Loopless] (F : M.Flat) :
    M.characteristicIncidence ⊥ F = (M ↾ (F : Set α)).characteristicPolynomial := by
  simp [characteristicIncidence_apply_of_le]

/-- The characteristic function is `1` on the diagonal. -/
@[simp] lemma characteristicIncidence_self [M.Finite] (F : M.Flat) :
    M.characteristicIncidence F F = 1 := by
  have := Flat.restrict_contract_loopless F F
  have h : (M ↾ (F : Set α)) ／ (F : Set α) = emptyOn α :=
    eRank_eq_zero_iff_eq_emptyOn.1 (by simp [eRank_def])
  rw [characteristicIncidence_apply_of_le le_rfl]
  simp only [h, characteristicPolynomial_emptyOn]

/-- The Kazhdan–Lusztig function is `1` on the diagonal. -/
@[simp] lemma kazhdanLusztigIncidence_self (F : M.Flat) :
    M.kazhdanLusztigIncidence F F = 1 := by
  rw [kazhdanLusztigIncidence_apply_of_le le_rfl]
  refine TauCeti.isKL_kazhdanLusztigPolynomial.eq_one_of_eRank_eq_zero
    (Flat.restrict_contract_loopless F F) ?_
  simp [eRank_def]

/-- The Kazhdan–Lusztig function is a unit of the incidence algebra. -/
theorem isUnit_kazhdanLusztigIncidence [M.Finite] [DecidableEq M.Flat] :
    IsUnit M.kazhdanLusztigIncidence :=
  isUnit_iff_forall_isUnit_apply_self.2 fun F ↦ by simp

/-- To compare entries of two incidence functions on isomorphic intervals of flats, it is enough to
compare them when the endpoints are comparable, given an isomorphism between the lattices of flats
of the interval minors, which are loopless. -/
private theorem apply_eq_of_Icc {R : Type*} [Zero R] {f : IncidenceAlgebra R M.Flat}
    {g : IncidenceAlgebra R N.Flat} (e : Set.Icc F G ≃o Set.Icc F' G')
    (h : ∀ (_ : F ≤ G) (_ : F' ≤ G') [((M ↾ (G : Set α)) ／ (F : Set α)).Loopless]
      [((N ↾ (G' : Set β)) ／ (F' : Set β)).Loopless],
      ((M ↾ (G : Set α)) ／ (F : Set α)).Flat ≃o ((N ↾ (G' : Set β)) ／ (F' : Set β)).Flat →
        f F G = g F' G') :
    f F G = g F' G' := by
  by_cases hFG : F ≤ G
  · have hFG' := e.le_iff_le_of_Icc.1 hFG
    have := Flat.restrict_contract_loopless F G
    have := Flat.restrict_contract_loopless F' G'
    exact h hFG hFG' ((Flat.iccOrderIso hFG).symm.trans (e.trans (Flat.iccOrderIso hFG')))
  · rw [apply_eq_zero_of_not_le hFG, apply_eq_zero_of_not_le (mt e.le_iff_le_of_Icc.2 hFG)]

/-- The entries of the Kazhdan–Lusztig function only depend on the isomorphism type of the interval
of flats. -/
theorem kazhdanLusztigIncidence_apply_eq_of_Icc [M.Finite] [N.Finite]
    (e : Set.Icc F G ≃o Set.Icc F' G') :
    M.kazhdanLusztigIncidence F G = N.kazhdanLusztigIncidence F' G' :=
  apply_eq_of_Icc e fun h h' _ _ e' ↦ by
    simpa only [kazhdanLusztigIncidence_apply_of_le, h, h'] using
      kazhdanLusztigPolynomial_eq_of_orderIso e'

/-- The entries of the characteristic function only depend on the isomorphism type of the interval
of flats. -/
theorem characteristicIncidence_apply_eq_of_Icc [M.Finite] [N.Finite]
    (e : Set.Icc F G ≃o Set.Icc F' G') :
    M.characteristicIncidence F G = N.characteristicIncidence F' G' :=
  apply_eq_of_Icc e fun h h' _ _ e' ↦ by
    simpa only [characteristicIncidence_apply_of_le, h, h'] using
      characteristicPolynomial_eq_of_orderIso e'

variable [M.Finite]

/-- The strict half-degree bound for the entries of the Kazhdan–Lusztig function off the
diagonal. -/
theorem two_mul_natDegree_kazhdanLusztigIncidence_lt (hFG : F < G) :
    2 * (M.kazhdanLusztigIncidence F G).natDegree < grade ℕ G - grade ℕ F := by
  have hlt := grade_strictMono (𝕆 := ℕ) hFG
  have hrank := Flat.toNat_eRank_restrict_contract hFG.le
  simp only [Flat.grade_eq_toNat_eRk] at hlt ⊢
  rw [kazhdanLusztigIncidence_apply_of_le hFG.le, ← hrank]
  refine TauCeti.isKL_kazhdanLusztigPolynomial.two_mul_natDegree_lt
    (Flat.restrict_contract_loopless F G) (pos_of_ne_zero fun h ↦ ?_)
  rw [h, ENat.toNat_zero] at hrank
  omega

/-- The degree of an entry of the Kazhdan–Lusztig function is at most the rank of the interval. -/
theorem natDegree_kazhdanLusztigIncidence_le (F G : M.Flat) :
    (M.kazhdanLusztigIncidence F G).natDegree ≤ grade ℕ G - grade ℕ F := by
  by_cases hFG : F ≤ G
  · obtain rfl | hlt := hFG.eq_or_lt
    · simp
    · have := two_mul_natDegree_kazhdanLusztigIncidence_lt hlt
      omega
  · simp [apply_eq_zero_of_not_le hFG]

/-- The degree of an entry of the characteristic function is at most the rank of the interval. -/
theorem natDegree_characteristicIncidence_le (F G : M.Flat) :
    (M.characteristicIncidence F G).natDegree ≤ grade ℕ G - grade ℕ F := by
  by_cases hFG : F ≤ G
  · rw [characteristicIncidence_apply_of_le hFG, Flat.grade_eq_toNat_eRk, Flat.grade_eq_toNat_eRk,
      ← Flat.toNat_eRank_restrict_contract hFG]
    exact natDegree_characteristicPolynomial_le _
  · simp [apply_eq_zero_of_not_le hFG]

/-- The constant term of an entry of the characteristic function is the Möbius function. -/
theorem coeff_zero_characteristicIncidence [DecidableEq M.Flat] (F G : M.Flat) :
    (M.characteristicIncidence F G).coeff 0 = mu ℤ F G := by
  by_cases hFG : F ≤ G
  · rw [characteristicIncidence_apply_of_le hFG, characteristicPolynomial_restrict_contract_eq_sum
      hFG, finsetSum_coeff, sum_eq_single_of_mem G (right_mem_Icc.2 hFG)]
    · rw [Nat.sub_self, pow_zero, mul_one, coeff_C_zero]
    · intro H hH hHG
      have hlt := grade_strictMono (𝕆 := ℕ) (lt_of_le_of_ne (mem_Icc.1 hH).2 hHG)
      simp only [Flat.grade_eq_toNat_eRk] at hlt
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · rw [apply_eq_zero_of_not_le hFG, apply_eq_zero_of_not_le hFG, coeff_zero]

/-- The reversal of the characteristic function of the lattice of flats is its inverse. -/
theorem reflect_characteristicIncidence_mul_characteristicIncidence [DecidableEq M.Flat] :
    reflect (grade ℕ) M.characteristicIncidence * M.characteristicIncidence = 1 := by
  refine IncidenceAlgebra.ext fun E G _ ↦ ?_
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply,
    ← sum_reflect_characteristicPolynomial_mul]
  refine sum_congr rfl fun F hF ↦ ?_
  obtain ⟨hEF, hFG⟩ := mem_Icc.1 hF
  rw [reflect_apply, characteristicIncidence_apply_of_le hEF,
    characteristicIncidence_apply_of_le hFG, Flat.grade_eq_toNat_eRk, Flat.grade_eq_toNat_eRk]

/-- **The Kazhdan–Lusztig recursion in the incidence algebra.** The reversal of the Kazhdan–Lusztig
function of the lattice of flats is the convolution of the characteristic function with it. -/
theorem reflect_kazhdanLusztigIncidence :
    reflect (grade ℕ) M.kazhdanLusztigIncidence =
      M.characteristicIncidence * M.kazhdanLusztigIncidence := by
  refine IncidenceAlgebra.ext fun F G hFG ↦ ?_
  let e := Flat.iccOrderIso hFG
  rw [reflect_apply, kazhdanLusztigIncidence_apply_of_le hFG, Flat.grade_eq_toNat_eRk,
    Flat.grade_eq_toNat_eRk, ← Flat.toNat_eRank_restrict_contract hFG,
    TauCeti.isKL_kazhdanLusztigPolynomial.reflect_eq_sum (Flat.restrict_contract_loopless F G),
    IncidenceAlgebra.mul_apply]
  -- a flat `H` of the interval `[F, G]` corresponds to the flat `H \ F` of the interval minor
  refine (sum_bij' (fun H hH ↦ e ⟨H, mem_Icc.1 hH⟩) (fun X _ ↦ (e.symm X : M.Flat))
    (by simp) (fun X _ ↦ mem_Icc.2 (e.symm X).property) (by simp) (by simp) fun H hH ↦ ?_).symm
  obtain ⟨hFH, hHG⟩ := mem_Icc.1 hH
  have hFH' : (F : Set α) ⊆ H := SetLike.coe_subset_coe.2 hFH
  have hHG' : (H : Set α) ⊆ G := SetLike.coe_subset_coe.2 hHG
  rw [characteristicIncidence_apply_of_le hFH, kazhdanLusztigIncidence_apply_of_le hHG]
  simp only [e, Flat.coe_iccOrderIso, contract_contract, Set.union_sdiff_cancel hFH',
    ← restrict_contract_eq_contract_restrict _ hFH', restrict_restrict_eq _ hHG']

end Matroid
