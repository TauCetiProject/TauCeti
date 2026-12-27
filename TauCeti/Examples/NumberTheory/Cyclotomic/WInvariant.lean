/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.LocalField
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.OddPrimary
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Finite
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion

/-!
# Checks for `w_i(ℚ)` and for `w_i` of local fields

* The `3`-primary parts of `W_1(ℚ)`, `W_2(ℚ)` and `W_6(ℚ)` have orders `1`, `3` and `9`: the first
  tests the divisibility condition `ℓ - 1 ∣ i`, the last the contribution of `v_ℓ(i)`.
* The number `w_2(ℚ)` is divisible by `8`. The group `Gal(ℚ(μ₈) / ℚ)` has order `4` and exponent
  `2`, so at `ℓ = 2` the exponent of the Galois group cannot be replaced by its order.
* In weight zero, `W_0(ℚ)` contains the `n`-th roots of unity for every `n ≠ 0`.
* For the `p`-adic numbers, `w_2(ℚ_3) = (3² - 1) · 3 = 24`, and `w_2(ℚ_p) = p² - 1` for `p ≥ 5`.
  The `3`-primary part of `W_6(ℚ_3)` has order `9`, and the `p`-primary part of `W_1(ℚ_p)` is
  trivial for `p` odd.
* For an unramified extension `L` of `ℚ_p`, the `p`-primary part of `W_2(L)` has the same order as
  for `ℚ_p`, namely `3` if `p = 3` and `1` if `p ≥ 5`.
* For a local field `F` whose residue field has `q` elements and characteristic `p`, the number
  `w_1(F)` is `(q - 1) · #μ_{p^∞}(F)`, the number of roots of unity of `F`.
-/

public section

open TauCeti.WInvariant ValuativeRel

namespace TauCeti.Examples.WInvariant

/-- The `3`-primary part of `W_1(ℚ)` is trivial, as `3 - 1` does not divide `1`. -/
theorem natCard_primary_one_three : Nat.card (primary ℚ (AlgebraicClosure ℚ) 1 3) = 1 := by
  rw [natCard_primary_rat _ (by norm_num) one_ne_zero, ite_eq_right (by norm_num)]

/-- The `3`-primary part of `W_2(ℚ)` has order `3`. -/
theorem natCard_primary_two_three : Nat.card (primary ℚ (AlgebraicClosure ℚ) 2 3) = 3 := by
  rw [natCard_primary_rat _ (by norm_num) two_ne_zero, ite_eq_left (by norm_num),
    padicValInt.eq_zero_of_not_dvd (by norm_num), add_zero, pow_one]

private theorem padicValInt_three_six : padicValInt 3 6 = 1 := by
  rw [show (6 : ℤ) = 3 * 2 by norm_num, padicValInt.mul (by norm_num) (by norm_num),
    show padicValInt 3 3 = 1 from padicValInt_self,
    padicValInt.eq_zero_of_not_dvd (by norm_num)]

/-- The `3`-primary part of `W_6(ℚ)` has order `9`, as `3` divides `6`. -/
theorem natCard_primary_six_three : Nat.card (primary ℚ (AlgebraicClosure ℚ) 6 3) = 9 := by
  rw [natCard_primary_rat _ (by norm_num) (by norm_num), ite_eq_left (by norm_num),
    padicValInt_three_six]
  norm_num

/-- The number `w_2(ℚ)` is divisible by `8`, as `Gal(ℚ(μ₈) / ℚ)` has exponent `2`. -/
theorem eight_dvd_wInvariant_two : 8 ∣ wInvariant ℚ (AlgebraicClosure ℚ) 2 := by
  have := finite_of_numberField ℚ (AlgebraicClosure ℚ) (i := 2) two_ne_zero
  have : IsCyclotomicExtension {8} ℚ (CyclotomicField 8 ℚ) :=
    CyclotomicField.isCyclotomicExtension 8 ℚ
  -- The square of every unit modulo `8` is `1`.
  rw [dvd_wInvariant_iff (CyclotomicField 8 ℚ), Group.exponent_dvd_iff_forall_zpow_eq_one]
  intro σ
  refine (IsCyclotomicExtension.zeta_spec 8 ℚ (CyclotomicField 8 ℚ)).autToPow_injective ℚ ?_
  rw [map_zpow, map_one]
  exact (by decide : ∀ u : (ZMod 8)ˣ, u ^ (2 : ℤ) = 1) _

/-- The group `W_0(ℚ)` contains all `n`-th roots of unity. -/
theorem torsionBy_le_zero (n : ℕ) [NeZero n] :
    Submodule.torsionBy ℤ _ (n : ℤ) ≤ WInvariant ℚ (AlgebraicClosure ℚ) 0 :=
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  torsionBy_le_of_exponent_dvd (CyclotomicField n ℚ) (dvd_zero _)

section LocalField

/-- The number `w_2(ℚ_3)` is `(3 ^ 2 - 1) * 3 = 24`. -/
theorem wInvariant_two_ratPadic_three : wInvariant ℚ_[3] (AlgebraicClosure ℚ_[3]) 2 = 24 := by
  rw [wInvariant_ratPadic _ (by norm_num) two_ne_zero, ite_eq_left (by norm_num),
    padicValInt.eq_zero_of_not_dvd (by norm_num)]
  norm_num

/-- For `p ≥ 5` the number `w_2(ℚ_p)` is `p ^ 2 - 1`, as `p - 1` does not divide `2`. -/
theorem wInvariant_two_ratPadic {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    wInvariant ℚ_[p] (AlgebraicClosure ℚ_[p]) 2 = p ^ 2 - 1 := by
  have h : ¬ ((p - 1 : ℕ) : ℤ) ∣ 2 := fun h ↦ by
    have := Int.le_of_dvd two_pos h
    omega
  rw [wInvariant_ratPadic _ (by omega) two_ne_zero, ite_eq_right h]
  simp

/-- The `3`-primary part of `W_6(ℚ_3)` has order `9`, as for `ℚ`. -/
theorem natCard_primary_six_ratPadic_three :
    Nat.card (primary ℚ_[3] (AlgebraicClosure ℚ_[3]) 6 3) = 9 := by
  rw [natCard_primary_ratPadic _ (by norm_num) (by norm_num), ite_eq_left (by norm_num),
    padicValInt_three_six]
  norm_num

/-- The `p`-primary part of `W_1(ℚ_p)` is trivial for `p` odd: `ℚ_p` contains no root of unity of
order `p`. -/
theorem natCard_primary_one_ratPadic {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card (primary ℚ_[p] (AlgebraicClosure ℚ_[p]) 1 p) = 1 := by
  rw [natCard_primary_ratPadic _ hp2 one_ne_zero, ite_eq_right]
  have := hp.out.two_le
  exact fun h ↦ hp2 (by have := Int.le_of_dvd one_pos h; omega)

/-- For an unramified extension `L` of `ℚ_p`, where `p` is odd, the `p`-primary part of `W_2(L)` has
order `3` if `p = 3`, and is trivial if `p ≥ 5`. -/
theorem natCard_primary_two_of_isUnramified {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (L : Type*)
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] [IsUnramified ℚ_[p] L] (K : Type*) [Field K]
    [Algebra L K] [Normal L K] [∀ n, HasEnoughRootsOfUnity K (p ^ n)] :
    Nat.card (primary L K 2 p) = if p = 3 then 3 else 1 := by
  have hL : Irreducible (p : 𝒪[L]) := by
    simpa using IsUnramified.irreducible_algebraMap (L := L) (Padic.irreducible_natCast_self p)
  rw [natCard_primary_of_irreducible_natCast hp2 hL two_ne_zero]
  split_ifs with hdvd h3 h3
  · subst h3
    rw [padicValInt.eq_zero_of_not_dvd (by norm_num), add_zero, pow_one]
  · have := Int.le_of_dvd two_pos hdvd
    have := hp.out.two_le
    omega
  · exact absurd (by subst h3; norm_num) hdvd
  · rfl

/-- The number `w_1(F)` of a local field `F` is `(q - 1) * #μ_{p^∞}(F)`, the number of roots of
unity of `F`. -/
theorem wInvariant_one_of_isNonarchimedeanLocalField (F K : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [Normal F K] :
    wInvariant F K 1 = (Nat.card 𝓀[F] - 1) * Nat.card (pPowerRootsOfUnity (ringChar 𝓀[F]) F) := by
  rw [wInvariant_def, Nat.card_congr (oneEquivRootsOfUnity F K).toEquiv,
    Nat.card_congr Additive.toMul, natCard_torsion_units]

end LocalField

end TauCeti.Examples.WInvariant
