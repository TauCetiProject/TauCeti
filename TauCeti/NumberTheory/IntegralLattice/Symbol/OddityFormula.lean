/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Oddity
public import TauCeti.NumberTheory.IntegralLattice.Symbol.RationalExcess
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Characteristic
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.Even.Basic
import TauCeti.LinearAlgebra.BilinearForm.Odd.LocalRing
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.NumberTheory.Padics.BilinearForm.Classification.Invariants
import TauCeti.NumberTheory.Padics.BilinearForm.Unimodular
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The oddity formula for integral lattices

The genus symbol of an integral lattice `L` of nonzero determinant is the family of its `p`-adic
symbols at the primes `p ∣ 2 · det L`. Besides the rank, determinant and sign compatibilities
(`TauCeti.IntegralLattice.legendreSym_determinant_div_eq_prod_oddPadicSymbol_sign`,
`TauCeti.IntegralLattice.χ₈_determinant_div_eq_prod_twoAdicSymbol_sign`), the symbols of `L` are
tied together by the **oddity formula** of Conway and Sloane: with `(n₊, n₀, n₋)` the signature
of `L`,

`n₊ - n₋ + ∑_{p odd} e_p(L) ≡ o(L)  (mod 8)`,

where `e_p(L)` is the `p`-excess of the `p`-adic symbol (`TauCeti.IntegralLattice.oddPadicExcess`)
and `o(L)` is the total oddity of the `2`-adic symbol (`TauCeti.IntegralLattice.twoAdicOddity`).
This file proves it:
`TauCeti.IntegralLattice.twoAdicOddity_eq_sigPos_sub_sigNeg_add_sum_oddPadicExcess`.

The formula for diagonal forms over `ℚ` is Hilbert's product formula
(`TauCeti.sum_padicTwoOddity_eq_sum_sign_add_sum_sum_padicExcess`), and the odd-prime excesses of
the symbols are those of the rational form
(`TauCeti.IntegralLattice.oddPadicExcess_eq_sum_padicExcess`). What remains is the dyadic
counterpart: the total oddity of the `2`-adic symbol of any Jordan splitting of a symmetric form
`B` over `ℤ_2` is the oddity `∑ᵢ o(wᵢ)` of any diagonalization `⟨w₁, …, wₙ⟩` of `B` over `ℚ_2`
(`LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_totalOddity_eq_sum_padicTwoOddity`).

Unlike at odd primes, a dyadic Jordan constituent need not have an orthogonal basis, so the proof
builds, inside each constituent `Lᵢ = 2ⁱ Cᵢ`, an orthogonal family of `rank Cᵢ` integral vectors
with nonzero norms; together these form an orthogonal basis over `ℚ_2`, and the oddity sum over
`ℚ_2` does not depend on the diagonalization (`TauCeti.sum_padicTwoOddity_eq_of_equivalent`).

* If `Cᵢ` is odd, it has an orthogonal basis of units `uⱼ`. The oddity of `2ⁱ uⱼ` is `uⱼ`, plus
  four when `i` is odd and `χ₈(uⱼ) = -1`. Summed, this is the oddity `∑ⱼ uⱼ` of `Cᵢ` plus four
  when `i` is odd and the sign `χ₈(det Cᵢ) = ∏ⱼ χ₈(uⱼ)` is `-1`.
* If `Cᵢ` is even, it is an orthogonal sum of binary blocks with even diagonal and unit
  determinant `D`. Such a block contains `u` of norm `2ε`, `ε` a unit, and the vector
  `y = C u u • z - C u z • u`, orthogonal to `u`, of norm `2εD` for a suitable `z`. As
  `D ≡ -1 (mod 4)`, the oddities of `2ⁱ⁺¹ε` and `2ⁱ⁺¹εD` add up to four when `i` is odd and
  `χ₈(D) = -1`, and to zero otherwise. Summed over the blocks, this is the oddity `0` of `Cᵢ`
  plus four when `i` is odd and its sign is `-1`.

In both cases the contribution of `Lᵢ` is its term in `TauCeti.TwoAdicSymbol.totalOddity`.

For example, `⟨3⟩` has the symbols `1_3^{-1}` at `2` and `3^{+1}` at `3`, of oddity `3` and
`3`-excess `2`, and signature `(1, 0, 0)`: indeed `1 + 2 = 3`. The symbol `1_5^{-1} 3^{+1}`, which
has the signs forced by the determinant `3`, violates the formula, so it is the symbol of no
lattice.

## Main results

* `LinearMap.BilinForm.IsJordanSplitting.twoAdicSymbol_totalOddity_eq_sum_padicTwoOddity`: the
  total oddity of the `2`-adic symbol of a Jordan splitting of a symmetric form over `ℤ_2` is the
  oddity of any diagonalization of its base change to `ℚ_2`.
* `TauCeti.IntegralLattice.twoAdicOddity_eq_sum_padicTwoOddity`,
  `TauCeti.IntegralLattice.twoAdicOddity_eq_sum_padicTwoOddity_of_iIsOrtho`: the dyadic oddity
  of a lattice is the oddity of a diagonalization of its completed rational form, for instance
  one given by an orthogonal basis of `V`.
* `TauCeti.IntegralLattice.twoAdicOddity_eq_sigPos_sub_sigNeg_add_sum_oddPadicExcess`: the
  oddity formula.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.7
  (the oddity formula).
* D. Allcock, I. Gal and A. Mark, *The Conway–Sloane calculus for 2-adic lattices*,
  L'Enseignement Math. 66 (2020), §3.
* O. T. O'Meara, *Introduction to Quadratic Forms*, §93.
-/

public section

open Module PadicInt
open ZMod (χ₈)

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open TauCeti

/-- Four times the indicator of `χ₈ = -1`, summed over a family of units modulo eight, is four
times the indicator of `χ₈ = -1` at their product. -/
private theorem sum_ite_χ₈_eq_neg_one {ι : Type*} (s : Finset ι) (r : ι → ZMod 8)
    (hr : ∀ j ∈ s, r j * r j = 1) (q : Prop) [Decidable q] :
    ∑ j ∈ s, (if q ∧ χ₈ (r j) = -1 then (4 : ZMod 8) else 0) =
      if q ∧ χ₈ (∏ j ∈ s, r j) = -1 then 4 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      ih fun j hj ↦ hr j (Finset.mem_insert_of_mem hj), map_mul]
    have h1 := hr a (Finset.mem_insert_self a s)
    have h2 : (∏ j ∈ s, r j) * ∏ j ∈ s, r j = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j hj ↦ hr j (Finset.mem_insert_of_mem hj)
    generalize r a = x at h1 ⊢
    generalize ∏ j ∈ s, r j = y at h2 ⊢
    by_cases hq : q
    · simp only [hq, true_and]
      revert x y
      decide
    · simp [hq]

variable {P : Type*} [AddCommGroup P] [Module ℤ_[2] P] {C : BilinForm ℤ_[2] P}

/-- At the scale `2 ^ (i + 1)`, a unit `ε` and its multiple `ε D` by a unit `D ≡ 4 ε c - 1`
modulo eight have oddities adding up to four exactly when `i` is odd and `χ₈(D) = -1`, and to
zero otherwise. -/
private theorem padicTwoOddity_add_padicTwoOddity_eq {i : ℕ} {ε D c : ℤ_[2]} (hε : IsUnit ε)
    (hDu : IsUnit D) (hD : toZModPow 3 D = 2 * toZModPow 3 ε * (2 * toZModPow 3 c) - 1)
    {a b : ℚ_[2]ˣ} (ha : (a : ℚ_[2]) = 2 ^ ((i : ℤ) + 1) * (ε : ℚ_[2]))
    (hb : (b : ℚ_[2]) = 2 ^ ((i : ℤ) + 1) * ((ε * D : ℤ_[2]) : ℚ_[2])) :
    padicTwoOddity a + padicTwoOddity b = if Odd i ∧ χ₈ (toZModPow 3 D) = -1 then 4 else 0 := by
  rw [padicTwoOddity_of_eq (u := hε.unit) (by rw [ha, IsUnit.unit_spec]),
    padicTwoOddity_of_eq (u := (hε.mul hDu).unit) (by rw [hb, IsUnit.unit_spec]),
    IsUnit.unit_spec, IsUnit.unit_spec, map_mul, hD]
  have hodd : Odd ((i : ℤ) + 1) ↔ ¬Odd i := by
    rw [← Nat.cast_add_one, Int.odd_natCast, Nat.odd_add_one]
  simp only [hodd]
  -- What is left is an identity between residues modulo eight.
  have hr := isUnit_iff_toZModPow_three_mul_self.mp hε
  revert hr
  generalize toZModPow 3 ε = r
  generalize toZModPow 3 c = g
  by_cases hi : Odd i
  · simp only [hi, not_true_eq_false, false_and, ↓reduceIte, true_and, add_zero]
    revert r g
    decide
  · simp only [hi, not_false_eq_true, true_and, false_and, ↓reduceIte]
    revert r g
    decide

/-- **An orthogonal pair in an even block.** Over `ℤ_[2]`, let `u` have norm `2 ε` for a unit `ε`,
let `z` have even norm with `C u z` a unit, and let `D = C u u * C z z - C u z * C u z`. Then
`y = C u u • z - C u z • u` is orthogonal to `u`, and at the scale `2 ^ i` the oddities of the
norms of `u` and `y` add up to four exactly when `i` is odd and `χ₈(D) = -1`, and to zero
otherwise. -/
private theorem IsSymm.exists_padicTwoOddity_add_eq_of_apply_self_eq_two_mul (hC : C.IsSymm)
    {u z : P} {ε D : ℤ_[2]} (hε : IsUnit ε) (hu : C u u = 2 * ε) (hz : 2 ∣ C z z)
    (huz : IsUnit (C u z)) (hD : C u u * C z z - C u z * C u z = D) (i : ℕ) :
    ∃ (y : P) (a b : ℚ_[2]ˣ), C u y = 0 ∧ (a : ℚ_[2]) = 2 ^ i * (C u u : ℚ_[2]) ∧
      (b : ℚ_[2]) = 2 ^ i * (C y y : ℚ_[2]) ∧
      padicTwoOddity a + padicTwoOddity b =
        if Odd i ∧ χ₈ (toZModPow 3 D) = -1 then 4 else 0 := by
  obtain ⟨c, hc⟩ := hz
  have hzu : C z u = C u z := hC.eq z u
  set y := C u u • z - C u z • u with hy
  have huy : C u y = 0 := by
    simp only [hy, map_sub, map_smul, smul_eq_mul]
    ring
  have hyy : C y y = C u u * D := by
    rw [← hD]
    simp only [hy, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hzu]
    ring
  -- Modulo eight, `D ≡ 4 ε c - 1` for `C z z = 2 c`, since the unit `C u z` squares to `1`.
  have hDr : toZModPow 3 D = 2 * toZModPow 3 ε * (2 * toZModPow 3 c) - 1 := by
    rw [← hD, hu, hc, map_sub, map_mul, map_mul, map_mul, map_mul,
      isUnit_iff_toZModPow_three_mul_self.mp huz, map_ofNat]
  have hDu : IsUnit D := by
    refine isUnit_iff_toZModPow_three_mul_self.mpr ?_
    have hr := isUnit_iff_toZModPow_three_mul_self.mp hε
    rw [hDr]
    revert hr
    generalize toZModPow 3 ε = r
    generalize toZModPow 3 c = g
    revert r g
    decide
  have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
  have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by simpa using PadicInt.coe_natCast (p := 2) 2
  have hε0 : (ε : ℚ_[2]) ≠ 0 := PadicInt.coe_ne_zero.mpr hε.ne_zero
  have hD0 : (D : ℚ_[2]) ≠ 0 := PadicInt.coe_ne_zero.mpr hDu.ne_zero
  have ha : (2 : ℚ_[2]) ^ i * (C u u : ℚ_[2]) = 2 ^ ((i : ℤ) + 1) * (ε : ℚ_[2]) := by
    rw [hu, PadicInt.coe_mul, h2c, zpow_add₀ h2, zpow_natCast, zpow_one]
    ring
  have hb : (2 : ℚ_[2]) ^ i * (C y y : ℚ_[2]) =
      2 ^ ((i : ℤ) + 1) * ((ε * D : ℤ_[2]) : ℚ_[2]) := by
    rw [hyy, hu, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_mul, h2c, zpow_add₀ h2,
      zpow_natCast, zpow_one]
    ring
  have hne : (2 : ℚ_[2]) ^ ((i : ℤ) + 1) ≠ 0 := zpow_ne_zero _ h2
  refine ⟨y, Units.mk0 _ (ha ▸ mul_ne_zero hne hε0),
    Units.mk0 _ (hb ▸ mul_ne_zero hne (by rw [PadicInt.coe_mul]; exact mul_ne_zero hε0 hD0)),
    huy, rfl, rfl, padicTwoOddity_add_padicTwoOddity_eq hε hDu hDr ha hb⟩

/-- A unit of `ℤ_[2]` plus an even element is a unit. -/
private theorem isUnit_add_two_mul {x : ℤ_[2]} (hx : IsUnit x) (y : ℤ_[2]) :
    IsUnit (x + 2 * y) := by
  by_contra h
  obtain ⟨t, ht⟩ : (2 : ℤ_[2]) ∣ x + 2 * y := by simpa using not_isUnit_iff_dvd.mp h
  exact not_isUnit_two (isUnit_of_dvd_unit ⟨t - y, by linear_combination ht⟩ hx)

/-- **An orthogonal pair in an even binary block.** Over `ℤ_[2]`, let `e₀` and `e₁` have even
norms and a Gram matrix of unit determinant `D`. Then there are orthogonal vectors `u` and `y`,
integral combinations of `e₀` and `e₁`, whose norms at the scale `2 ^ i` have oddities adding up
to four exactly when `i` is odd and `χ₈(D) = -1`, and to zero otherwise. -/
private theorem IsSymm.exists_padicTwoOddity_add_eq_of_even (hC : C.IsSymm) {e₀ e₁ : P}
    (h₀ : 2 ∣ C e₀ e₀) (h₁ : 2 ∣ C e₁ e₁)
    (hdet : IsUnit (C e₀ e₀ * C e₁ e₁ - C e₀ e₁ * C e₁ e₀)) (i : ℕ) :
    ∃ (u y : P) (a b : ℚ_[2]ˣ), C u y = 0 ∧ (a : ℚ_[2]) = 2 ^ i * (C u u : ℚ_[2]) ∧
      (b : ℚ_[2]) = 2 ^ i * (C y y : ℚ_[2]) ∧
      padicTwoOddity a + padicTwoOddity b = if Odd i ∧
        χ₈ (toZModPow 3 (C e₀ e₀ * C e₁ e₁ - C e₀ e₁ * C e₁ e₀)) = -1 then 4 else 0 := by
  obtain ⟨a₀, ha₀⟩ := h₀
  obtain ⟨a₁, ha₁⟩ := h₁
  have h10 : C e₁ e₀ = C e₀ e₁ := hC.eq e₁ e₀
  -- The off-diagonal entry is a unit, since the determinant is.
  have hβ : IsUnit (C e₀ e₁) := by
    by_contra hβ
    obtain ⟨t, ht⟩ : (2 : ℤ_[2]) ∣ C e₀ e₁ := by simpa using not_isUnit_iff_dvd.mp hβ
    refine not_isUnit_two (isUnit_of_dvd_unit ⟨2 * a₀ * a₁ - 2 * t * t, ?_⟩ hdet)
    rw [ha₀, ha₁, h10, ht]
    ring
  by_cases hu₀ : IsUnit a₀
  · obtain ⟨y, a, b, h⟩ := hC.exists_padicTwoOddity_add_eq_of_apply_self_eq_two_mul hu₀ ha₀
      ⟨a₁, ha₁⟩ hβ (D := C e₀ e₀ * C e₁ e₁ - C e₀ e₁ * C e₁ e₀) (by rw [h10]) i
    exact ⟨e₀, y, a, b, h⟩
  by_cases hu₁ : IsUnit a₁
  · obtain ⟨y, a, b, h⟩ := hC.exists_padicTwoOddity_add_eq_of_apply_self_eq_two_mul hu₁ ha₁
      ⟨a₀, ha₀⟩ (h10 ▸ hβ) (D := C e₀ e₀ * C e₁ e₁ - C e₀ e₁ * C e₁ e₀) (by rw [h10]; ring) i
    exact ⟨e₁, y, a, b, h⟩
  -- Otherwise `e₀ + e₁` has norm `2 (a₀ + a₁ + C e₀ e₁)`, twice a unit.
  obtain ⟨s₀, hs₀⟩ : (2 : ℤ_[2]) ∣ a₀ := by simpa using not_isUnit_iff_dvd.mp hu₀
  obtain ⟨s₁, hs₁⟩ : (2 : ℤ_[2]) ∣ a₁ := by simpa using not_isUnit_iff_dvd.mp hu₁
  have hε : IsUnit (a₀ + a₁ + C e₀ e₁) := by
    simpa [hs₀, hs₁, mul_add, add_comm, add_left_comm, add_assoc] using
      isUnit_add_two_mul hβ (s₀ + s₁)
  have huu : C (e₀ + e₁) (e₀ + e₁) = 2 * (a₀ + a₁ + C e₀ e₁) := by
    simp only [map_add, LinearMap.add_apply, ha₀, ha₁, h10]
    ring
  have huz : C (e₀ + e₁) e₁ = C e₀ e₁ + 2 * a₁ := by
    simp only [map_add, LinearMap.add_apply, ha₁]
  obtain ⟨y, a, b, h⟩ := hC.exists_padicTwoOddity_add_eq_of_apply_self_eq_two_mul hε huu
    ⟨a₁, ha₁⟩ (huz ▸ isUnit_add_two_mul hβ a₁) (D := C e₀ e₀ * C e₁ e₁ - C e₀ e₁ * C e₁ e₀)
    (by rw [huu, huz, ha₀, ha₁, h10]; ring) i
  exact ⟨e₀ + e₁, y, a, b, h⟩

variable [Module.Free ℤ_[2] P] [Module.Finite ℤ_[2] P]

/-- **A rational diagonalization of an even unimodular form over `ℤ_[2]`.** An even symmetric
perfect pairing `C` over `ℤ_[2]` has an orthogonal family of `rank C` vectors whose norms, at the
scale `2 ^ i`, are nonzero and have oddities adding up to four exactly when `i` is odd and the
sign `χ₈(det C)` is `-1`, and to zero otherwise. The family consists of one orthogonal pair in
each block of an orthogonal splitting of `C` into binary blocks. -/
private theorem IsSymm.exists_iIsOrtho_sum_padicTwoOddity_of_even [C.IsPerfPair] (hC : C.IsSymm)
    (heven : ∀ x, 2 ∣ C x x) (i : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (x : κ → P) (c : κ → ℚ_[2]ˣ),
      Fintype.card κ = finrank ℤ_[2] P ∧ C.iIsOrtho x ∧
      (∀ j, (c j : ℚ_[2]) = 2 ^ i * (C (x j) (x j) : ℚ_[2])) ∧
      ∑ j, padicTwoOddity (c j) =
        if Odd i ∧ χ₈ (toZModPow 3 (C.toMatrix (Module.finBasis ℤ_[2] P)).det) = -1 then 4
        else 0 := by
  classical
  have hdiag (x : P) : ¬IsUnit (C x x) := fun hx ↦ not_isUnit_two (isUnit_of_dvd_unit (heven x) hx)
  obtain ⟨k, Q, hQ, horth, hQb⟩ := hC.exists_binary_orthogonal_decomposition C hdiag
  let d (t : Fin k) : Basis (Fin 2) ℤ_[2] (Q t) := (hQb t).1.some
  -- The Gram determinant of each block is a unit.
  have hdet (t : Fin k) : IsUnit ((C.restrict (Q t)).toMatrix (d t)).det := by
    have := Basis.isUnit_det_of_isPerfPair (d t) (d t) _ (hQb t).2
    rwa [← LinearMap.BilinForm.toMatrix_eq_toMatrix₂] at this
  have hdet' (t : Fin k) : ((C.restrict (Q t)).toMatrix (d t)).det =
      C.restrict (Q t) (d t 0) (d t 0) * C.restrict (Q t) (d t 1) (d t 1) -
        C.restrict (Q t) (d t 0) (d t 1) * C.restrict (Q t) (d t 1) (d t 0) := by
    rw [Matrix.det_fin_two]
    simp only [toMatrix_apply]
  choose u y a b huy ha hb hsum using fun t ↦
    (hC.restrict (Q t)).exists_padicTwoOddity_add_eq_of_even (heven _) (heven _)
      (hdet' t ▸ hdet t) i
  refine ⟨Fin k × Fin 2, inferInstance, fun p ↦ ((![u p.1, y p.1] p.2 : Q p.1) : P),
    fun p ↦ ![a p.1, b p.1] p.2, ?_, ?_, ?_, ?_⟩
  · rw [Module.finrank_eq_card_basis (hQ.collectedBasis d)]
    simp
  · refine iIsOrtho_def.mpr fun ⟨t, j⟩ ⟨t', j'⟩ hne ↦ ?_
    by_cases htt : t = t'
    · subst htt
      have hjj : j ≠ j' := fun h ↦ hne (by rw [h])
      have huy' : C (u t) (y t) = 0 := huy t
      fin_cases j <;> fin_cases j'
      · exact absurd rfl hjj
      · simpa using huy'
      · simpa [hC.eq (y t : P)] using huy'
      · exact absurd rfl hjj
    · exact horth t t' htt _ (Submodule.coe_mem _) _ (Submodule.coe_mem _)
  · rintro ⟨t, j⟩
    fin_cases j
    · simpa using ha t
    · simpa using hb t
  · rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hsum]
    rw [sum_ite_χ₈_eq_neg_one _ _ fun t _ ↦ isUnit_iff_toZModPow_three_mul_self.mp
      ((hdet' t ▸ hdet t)), ← map_prod]
    -- The Gram matrix in the collected basis is block diagonal.
    let bb := hQ.collectedBasis d
    have hbb : (C.toMatrix bb).det = ∏ t, ((C.restrict (Q t)).toMatrix (d t)).det := by
      rw [toMatrix_collectedBasis hQ horth d, Matrix.det_blockDiagonal']
    let e : (Σ _ : Fin k, Fin 2) ≃ Fin (finrank ℤ_[2] P) :=
      Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis bb).symm
    rw [C.χ₈_toZModPow_three_det_toMatrix_eq (Module.finBasis ℤ_[2] P) (bb.reindex e),
      det_toMatrix_reindex, hbb]
    simp only [hdet']

/-- **A rational diagonalization of an odd unimodular form over `ℤ_[2]`.** An odd symmetric
perfect pairing `C` over `ℤ_[2]` has an orthogonal basis of units `u j`, and at the scale `2 ^ i`
the norms `2 ^ i u j` have oddities adding up to the oddity `C w w` of `C`, plus four when `i` is
odd and the sign `χ₈(det C)` is `-1`. -/
private theorem IsSymm.exists_iIsOrtho_sum_padicTwoOddity_of_odd [C.IsPerfPair] (hC : C.IsSymm)
    (hodd : ∃ x, IsUnit (C x x)) (i : ℕ) {w : P} (hw : C.IsCharacteristic w) :
    ∃ (κ : Type) (_ : Fintype κ) (x : κ → P) (c : κ → ℚ_[2]ˣ),
      Fintype.card κ = finrank ℤ_[2] P ∧ C.iIsOrtho x ∧
      (∀ j, (c j : ℚ_[2]) = 2 ^ i * (C (x j) (x j) : ℚ_[2])) ∧
      ∑ j, padicTwoOddity (c j) = toZModPow 3 (C w w) +
        if Odd i ∧ χ₈ (toZModPow 3 (C.toMatrix (Module.finBasis ℤ_[2] P)).det) = -1 then 4
        else 0 := by
  classical
  let b := Module.finBasis ℤ_[2] P
  have hdet : IsUnit (C.toMatrix b).det := by
    have := Basis.isUnit_det_of_isPerfPair b b C ‹_›
    rwa [← LinearMap.BilinForm.toMatrix_eq_toMatrix₂] at this
  obtain ⟨e, he, heu⟩ := hC.exists_orthogonal_basis_isUnit_of_exists_isUnit_apply_self b hdet hodd
  have h0 (j : Fin (finrank ℤ_[2] P)) : (2 : ℚ_[2]) ^ i * (C (e j) (e j) : ℚ_[2]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (PadicInt.coe_ne_zero.mpr (heu j).ne_zero)
  refine ⟨Fin (finrank ℤ_[2] P), inferInstance, e, fun j ↦ Units.mk0 _ (h0 j), by simp, he,
    fun j ↦ rfl, ?_⟩
  have ho (j : Fin (finrank ℤ_[2] P)) : padicTwoOddity (Units.mk0 _ (h0 j)) =
      toZModPow 3 (C (e j) (e j)) +
        if Odd i ∧ χ₈ (toZModPow 3 (C (e j) (e j))) = -1 then 4 else 0 := by
    rw [padicTwoOddity_of_eq (α := i) (u := (heu j).unit) (by simp), IsUnit.unit_spec]
    simp only [Int.odd_natCast]
  simp only [ho, Finset.sum_add_distrib]
  rw [← he.toZModPow_three_apply_self_eq_sum heu hw, he.χ₈_det_toMatrix_eq b,
    sum_ite_χ₈_eq_neg_one _ _ fun j _ ↦ isUnit_iff_toZModPow_three_mul_self.mp (heu j)]

/-- **A rational diagonalization of a unimodular form over `ℤ_[2]`.** A symmetric perfect pairing
`C` over `ℤ_[2]` has an orthogonal family of `rank C` vectors whose norms, at the scale `2 ^ i`,
are nonzero and have oddities adding up to the oddity `C w w` of `C`, plus four when `i` is odd
and the sign `χ₈(det C)` is `-1`. -/
private theorem IsSymm.exists_iIsOrtho_sum_padicTwoOddity [C.IsPerfPair] (hC : C.IsSymm) (i : ℕ)
    {w : P} (hw : C.IsCharacteristic w) :
    ∃ (κ : Type) (_ : Fintype κ) (x : κ → P) (c : κ → ℚ_[2]ˣ),
      Fintype.card κ = finrank ℤ_[2] P ∧ C.iIsOrtho x ∧
      (∀ j, (c j : ℚ_[2]) = 2 ^ i * (C (x j) (x j) : ℚ_[2])) ∧
      ∑ j, padicTwoOddity (c j) = toZModPow 3 (C w w) +
        if Odd i ∧ χ₈ (toZModPow 3 (C.toMatrix (Module.finBasis ℤ_[2] P)).det) = -1 then 4
        else 0 := by
  by_cases hodd : ∃ x, IsUnit (C x x)
  · exact hC.exists_iIsOrtho_sum_padicTwoOddity_of_odd hodd i hw
  · have heven (x : P) : 2 ∣ C x x := by
      simpa using not_isUnit_iff_dvd.mp (not_exists.mp hodd x)
    obtain ⟨κ, _, x, c, hcard, hx, hc, hsum⟩ :=
      hC.exists_iIsOrtho_sum_padicTwoOddity_of_even heven i
    refine ⟨κ, inferInstance, x, c, hcard, hx, hc, ?_⟩
    -- An even unimodular form has oddity zero.
    have h8 : toZModPow 3 0 = toZModPow 3 (C w w) := eight_dvd_sub_iff_toZModPow_three_eq.mp
      (by simpa using hw.eight_dvd_apply_self_of_forall_two_dvd heven)
    rw [hsum, ← h8, map_zero, zero_add]

variable {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] [Module.Free ℤ_[2] M]
  [Module.Finite ℤ_[2] M] {B : BilinForm ℤ_[2] M} {N : ℕ → Submodule ℤ_[2] M}

/-- An orthogonal family of `rank M` vectors with nonzero norms over `ℤ_[2]` becomes an orthogonal
basis over `ℚ_[2]`, so it diagonalizes the base change of the form. -/
private theorem iIsOrtho.equivalent_baseChange_weightedSumSquares {ι : Type*} [Fintype ι]
    {v : ι → M} (hv : B.iIsOrtho v) (hv0 : ∀ j, B (v j) (v j) ≠ 0)
    (hcard : Fintype.card ι = finrank ℤ_[2] M) :
    (B.baseChange ℚ_[2]).toQuadraticMap.Equivalent
      (QuadraticMap.weightedSumSquares ℚ_[2] fun j ↦ (B (v j) (v j) : ℚ_[2])) := by
  have hv' := hv.baseChange (A := ℚ_[2])
  have hv0' (j : ι) : B.baseChange ℚ_[2] ((1 : ℚ_[2]) ⊗ₜ v j) ((1 : ℚ_[2]) ⊗ₜ v j) ≠ 0 := by
    rw [baseChange_one_tmul_one_tmul, PadicInt.algebraMap_apply]
    exact PadicInt.coe_ne_zero.mpr (hv0 j)
  let bb := basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_of_iIsOrtho hv' hv0')
    (by rw [Module.finrank_baseChange, hcard])
  have hbb : (B.baseChange ℚ_[2]).iIsOrtho bb := by
    rwa [coe_basisOfLinearIndependentOfCardEqFinrank']
  convert hbb.equivalent_weightedSumSquares using 3 with j
  rw [coe_basisOfLinearIndependentOfCardEqFinrank', baseChange_one_tmul_one_tmul,
    PadicInt.algebraMap_apply]

/-- **The oddity of a `2`-adic symbol is the oddity of the rational form.** Let `N` be a Jordan
splitting of a symmetric bilinear form `B` over `ℤ_[2]`, and let `⟨w i⟩` be a diagonalization of
the base change of `B` to `ℚ_[2]`. Then the total oddity of the `2`-adic symbol of `N` is the sum
of the oddities of the `w i`. -/
theorem IsJordanSplitting.twoAdicSymbol_totalOddity_eq_sum_padicTwoOddity
    (h : B.IsJordanSplitting 2 N) (hB : B.IsSymm) {ι : Type*} [Fintype ι] (w : ι → ℚ_[2]ˣ)
    (hw : (B.baseChange ℚ_[2]).toQuadraticMap.Equivalent
      (QuadraticMap.weightedSumSquares ℚ_[2] fun i ↦ (w i : ℚ_[2]))) :
    (h.twoAdicSymbol hB).totalOddity = ∑ i, padicTwoOddity (w i) := by
  classical
  -- Each constituent carries an orthogonal family whose oddities add up to its contribution.
  have hex (i : ℕ) : ∃ (κ : Type) (_ : Fintype κ) (x : κ → N i) (c : κ → ℚ_[2]ˣ),
      Fintype.card κ = finrank ℤ_[2] (N i) ∧ (h.constituentForm i).iIsOrtho x ∧
      (∀ j, (c j : ℚ_[2]) = 2 ^ i * (h.constituentForm i (x j) (x j) : ℚ_[2])) ∧
      ∑ j, padicTwoOddity (c j) = h.constituentOddity hB i +
        if Odd i ∧ h.constituentSignBool i = true then 4 else 0 := by
    have := h.free i; have := h.finite i; have := h.isPerfPair_constituentForm i
    obtain ⟨κ, _, x, c, h₁, h₂, h₃, h₄⟩ :=
      (h.isSymm_constituentForm hB i).exists_iIsOrtho_sum_padicTwoOddity i
        (h.isCharacteristic_constituentCharVec hB i)
    refine ⟨κ, inferInstance, x, c, h₁, h₂, h₃, ?_⟩
    rw [h₄, h.constituentOddity_eq hB (h.pow_smul_constituentForm i)
      (h.isCharacteristic_constituentCharVec hB i)]
    simp only [h.constituentSignBool_eq_true_iff,
      h.constituentSign_eq (h.pow_smul_constituentForm i) (Module.finBasis ℤ_[2] (N i))]
  choose κ hκ x c hcard hx hc hsum using hex
  let s := h.ranks.support
  let X : (Σ i : s, κ i) → M := fun a ↦ (x a.1 a.2 : M)
  let c' : (Σ i : s, κ i) → ℚ_[2]ˣ := fun a ↦ c a.1 a.2
  -- The norms of the collected family.
  have hB' (i : ℕ) (y z : N i) : B y z = 2 ^ i * h.constituentForm i y z := by
    simpa using (LinearMap.congr_fun₂ (h.pow_smul_constituentForm i) y z).symm
  have hnorm (a : Σ i : s, κ i) : (c' a : ℚ_[2]) = (B (X a) (X a) : ℚ_[2]) := by
    rw [hc, hB', PadicInt.coe_mul, PadicInt.coe_pow]
    congr 2
  have hX : B.iIsOrtho X := by
    refine iIsOrtho_def.mpr fun ⟨i, j⟩ ⟨i', j'⟩ hne ↦ ?_
    by_cases hii : i = i'
    · subst hii
      have hjj : j ≠ j' := fun h ↦ hne (by rw [h])
      rw [hB', iIsOrtho_def.mp (hx i) j j' hjj, mul_zero]
    · exact h.apply_eq_zero i i' (fun h ↦ hii (Subtype.ext h)) _ (x i j).prop _ (x i' j').prop
  have hX0 (a : Σ i : s, κ i) : B (X a) (X a) ≠ 0 := fun h0 ↦
    (c' a).ne_zero (by rw [hnorm, h0, PadicInt.coe_zero])
  have hcard' : Fintype.card (Σ i : s, κ i) = finrank ℤ_[2] M := by
    rw [Fintype.card_sigma, ← h.degree_ranks_eq_finrank, Finsupp.degree_apply]
    simp only [hcard]
    rw [Finset.sum_coe_sort s fun i ↦ finrank ℤ_[2] (N i)]
    exact Finset.sum_congr rfl fun i _ ↦ (h.ranks_apply i).symm
  have hO := hX.equivalent_baseChange_weightedSumSquares hX0 hcard'
  rw [show (fun a ↦ (B (X a) (X a) : ℚ_[2])) = fun a ↦ (c' a : ℚ_[2]) from
    funext fun a ↦ (hnorm a).symm] at hO
  rw [sum_padicTwoOddity_eq_of_equivalent (hw.symm.trans hO), Fintype.sum_sigma]
  simp only [c', hsum]
  rw [Finset.sum_coe_sort s fun i ↦ h.constituentOddity hB i +
      if Odd i ∧ h.constituentSignBool i = true then 4 else 0,
    TwoAdicSymbol.totalOddity_def, twoAdicSymbol_toDyadicJordanProfile,
    dyadicJordanProfile_ranks]
  simp only [twoAdicSymbol_oddity, twoAdicSymbol_sign, s]

end LinearMap.BilinForm

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **The dyadic oddity of a lattice is the oddity of its completed rational form.** The oddity
of an integral lattice is the sum of the oddities of any diagonalization `⟨w i⟩` of its completed
rational form `ℚ_2 ⊗[ℚ] V`. Such a lattice is nondegenerate. -/
theorem twoAdicOddity_eq_sum_padicTwoOddity {L : IntegralLattice V} {ι : Type*} [Fintype ι]
    (w : ι → ℚ_[2]ˣ)
    (hw : (L.completedRationalForm 2).toQuadraticMap.Equivalent
      (QuadraticMap.weightedSumSquares ℚ_[2] fun i ↦ (w i : ℚ_[2]))) :
    L.twoAdicOddity = ∑ i, TauCeti.padicTwoOddity (w i) := by
  obtain ⟨N, hN⟩ := L.exists_isJordanSplitting_localIntegralForm 2
    (nondegenerate_of_completedRationalForm_equivalent hw)
  rw [twoAdicOddity_eq hN]
  exact hN.twoAdicSymbol_totalOddity_eq_sum_padicTwoOddity (L.isSymm_localIntegralForm 2) w
    ((LinearMap.BilinForm.Equivalent.toQuadraticMap
      ⟨L.completedRationalFormIsometryEquiv 2⟩).trans hw)

/-- **The dyadic oddity of a lattice, from an orthogonal basis of its rational form.** If `v` is
an orthogonal basis of `V` for the form `B` of an integral lattice `L` whose self-pairings
`w i = B (v i) (v i)` are nonzero, then the oddity of `L` is the sum of the oddities of the
`w i`, viewed in `ℚ_2`. -/
theorem twoAdicOddity_eq_sum_padicTwoOddity_of_iIsOrtho {L : IntegralLattice V} {ι : Type*}
    [Fintype ι] {v : Basis ι ℚ V} (hv : L.form.iIsOrtho v) (w : ι → ℚˣ)
    (hw : ∀ i, (w i : ℚ) = L.form (v i) (v i)) :
    L.twoAdicOddity =
      ∑ i, TauCeti.padicTwoOddity (Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom (w i)) :=
  twoAdicOddity_eq_sum_padicTwoOddity _
    (completedRationalForm_equivalent_weightedSumSquares_of_iIsOrtho 2 hv w hw)

/-- Summed over a finite family of rationals, the signs count the positive terms minus the
negative ones. -/
private theorem sum_sign_eq_ncard_sub_ncard {ι : Type*} [Fintype ι] (a : ι → ℚ) :
    ∑ i, (SignType.sign (a i) : ZMod 8) = ({i | 0 < a i}.ncard : ZMod 8) - {i | a i < 0}.ncard := by
  classical
  have h (i : ι) : (SignType.sign (a i) : ZMod 8) =
      (if 0 < a i then 1 else 0) - (if a i < 0 then 1 else 0) := by
    rcases lt_trichotomy (a i) 0 with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_boole, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred]

/-- **The oddity formula** (Conway–Sloane). Let `L` be an integral lattice of nonzero
determinant, with signature `(n₊, n₀, n₋)`, and let `S` be a finite set of odd primes containing
every odd prime dividing the determinant. Then the dyadic oddity of `L` is `n₊ - n₋` plus the sum
over `p ∈ S` of the `p`-excesses of `L`, modulo eight. -/
theorem twoAdicOddity_eq_sigPos_sub_sigNeg_add_sum_oddPadicExcess {L : IntegralLattice V}
    (hdet : L.determinant ≠ 0) {S : Finset Nat.Primes} (hS : ∀ p ∈ S, (p : ℕ) ≠ 2)
    (hdvd : ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → ((p : ℕ) : ℤ) ∣ L.determinant → p ∈ S) :
    L.twoAdicOddity = (L.sigPos : ZMod 8) - L.sigNeg + ∑ p ∈ S, L.oddPadicExcess p := by
  have := L.finiteDimensional
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp L.isSymm)
  replace hv : L.form.iIsOrtho v := hv
  have hv0 (i : Fin (Module.finrank ℚ V)) : L.form (v i) (v i) ≠ 0 :=
    hv.not_isOrtho_basis_self_of_separatingLeft (L.determinant_ne_zero_iff.mp hdet).1 i
  rw [twoAdicOddity_eq_sum_padicTwoOddity_of_iIsOrtho hv (fun i ↦ Units.mk0 _ (hv0 i))
      fun _ ↦ rfl,
    sum_padicTwoOddity_eq_sum_sign_add_sum_oddPadicExcess hv _ (fun _ ↦ rfl) hS hdvd]
  congr 1
  have heq := hv.equivalent_weightedSumSquares
  rw [sigPos, QuadraticForm.sigPos_of_equiv_weightedSumSquares heq, sigNeg,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares heq]
  exact sum_sign_eq_ncard_sub_ncard _

end TauCeti.IntegralLattice
