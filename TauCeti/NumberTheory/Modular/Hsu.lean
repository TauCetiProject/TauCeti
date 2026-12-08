/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Modular.CongruenceAction
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.TraceZeroOne
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo

/-!
# Hsu's congruence test

Let `Γ'` be a subgroup of finite index of `PSL(2, ℤ)` with general level `N`, and let
`L = σinf` and `R = σ0 * σ1` be the permutations of `T = !![1, 1; 0, 1]` and
`T′ = !![1, 0; 1, 1]` on its cosets. Hsu's theorem decides whether the full preimage `±Γ'` is a
congruence subgroup by finitely many word identities between `L` and `R`: one when `N` is odd,
three when `N` is a power of two, and seven otherwise. This file defines that test, `hsuTest`, for
two elements of any group, and proves that it is necessary: the relations hold for the images of
`T` and `T′` in `SL(2, ℤ/N) / ⟨-1⟩`, and hence on the cosets of every congruence subgroup.

In the words, a fractional power `L ^ (1 / k)` stands for `L ^ h` with `h` the natural
representative of the inverse of `k` modulo the relevant modulus, `(k : ZMod N)⁻¹.val`, and the
exponents of the mixed case are explicit Chinese remainder residues.

All relations are matrix identities over a commutative ring in which `2` or `5` is invertible.
With `ℓ` and `ρ` the images of `T` and `T′`, the element `ℓ ρ⁻¹ ℓ` has trace `0`, the elements
`ℓ⁻¹ ρ` and `ρ² ℓ^(-1/2)` have trace `1`, and `ℓ²⁰ ρ^(1/5) ℓ⁻⁴ ρ⁻¹` is the diagonal matrix
`!![5, 0; 0, 1/5]`. The odd relation evaluates to `-1` in `SL(2, ℤ/N)`; the relations of the two
even cases evaluate to `1` there, the mixed case one prime-power part at a time through the Chinese
remainder theorem. So the test also holds on the cosets of a congruence subgroup of `SL(2, ℤ)`,
with or without `-1`, at every even multiple of its strict level.

The converse, that the relations present `SL(2, ℤ/N) / ⟨-1⟩` and so characterize congruence, is
the other half of Hsu's theorem and is not proved here.

## Main definitions

* `TauCeti.ModularGroup.hsuOddRelation`, `TauCeti.ModularGroup.hsuSignedOddRelations`,
  `TauCeti.ModularGroup.hsuTwoPowerRelations`, `TauCeti.ModularGroup.hsuMixedRelations`: the
  relation sets of the odd, power-of-two and mixed cases.
* `TauCeti.ModularGroup.hsuTest`: Hsu's test at level `N`, the relation set of the case of `N`.

## Main results

* `TauCeti.ModularGroup.hsuTest_iff_of_odd`, `TauCeti.ModularGroup.hsuTest_two_pow_iff`,
  `TauCeti.ModularGroup.hsuTest_two_pow_mul_iff`: the test in each of its three cases.
* `TauCeti.ModularGroup.hsuTest.map`: the test is preserved by group homomorphisms.
* `TauCeti.ModularGroup.hsuTest_map_T_tPrime`: at an even level `N` the reductions of `T` and `T′`
  in `SL(2, ℤ/N)` pass the test.
* `TauCeti.ModularGroup.hsuTest_psl2zToSignedQuotient`: the images of `T` and `T′` in
  `SL(2, ℤ/N) / ⟨-1⟩` pass the test, at every level `N ≠ 0`.
* `TauCeti.ModularGroup.hsuTest_of_isCongruenceSubgroup_liftSL`: if `±Γ'` is a congruence
  subgroup, then `σinf` and `σ0 * σ1` pass the test at every nonzero multiple of the general level.
* `TauCeti.ModularGroup.hsuTest_of_isCongruenceSubgroup`: if `Γ ≤ SL(2, ℤ)` is a congruence
  subgroup, the permutations of `T` and `T′` on its cosets pass the test at every even nonzero
  multiple of its strict level.
* `TauCeti.ModularGroup.not_hsuTest_indexEightTriple`: the noncongruence triple
  `indexEightTriple` fails the test at level `8`.

## References

* T. Hsu, *Identifying congruence subgroups of the modular group*, Proc. Amer. Math. Soc. 124
  (1996), 1351–1359, Theorem 3.1.
* C. A. Hamilton and D. Loeffler, *Computing with modular forms and noncongruence subgroups*,
  arXiv:1307.0625, Proposition 3 and the relations following it.
-/

open scoped MatrixGroups

public section

namespace TauCeti.ModularGroup

open _root_.ModularGroup _root_.CongruenceSubgroup _root_.Matrix.SpecialLinearGroup Equiv
open TauCeti.Matrix (SignedQuotient)

/-! ### The relations -/

section Relations

variable {G H : Type*} [Group G] [Group H] {L R : G} {N : ℕ}

/-- **Hsu's relation at an odd level** `N`: `(R² L^(-1/2))³ = 1`, where `L^(1/2) = L ^ h` for `h`
the inverse of `2` modulo `N`. On the images of `T` and `T′` in `SL(2, ℤ/N)` the word is `-1`, so
this is a relation of `SL(2, ℤ/N) / ⟨-1⟩` but not of `SL(2, ℤ/N)`. -/
def hsuOddRelation (L R : G) (N : ℕ) : Prop :=
  (R ^ 2 * (L ^ ((2 : ZMod N)⁻¹).val)⁻¹) ^ 3 = 1

theorem hsuOddRelation_def :
    hsuOddRelation L R N ↔ (R ^ 2 * (L ^ ((2 : ZMod N)⁻¹).val)⁻¹) ^ 3 = 1 :=
  Iff.rfl

/-- **The signed odd relations** at an odd modulus `N`, the odd part of the mixed case of Hsu's
test: with `X = L R⁻¹ L`, `X⁴ = 1`, `X² (L⁻¹ R)³ = 1` and `X² = (R² L^(-1/2))³`, where
`L^(1/2) = L ^ h` for `h` the inverse of `2` modulo `N`. -/
def hsuSignedOddRelations (L R : G) (N : ℕ) : Prop :=
  (L * R⁻¹ * L) ^ 4 = 1 ∧ (L * R⁻¹ * L) ^ 2 * (L⁻¹ * R) ^ 3 = 1 ∧
    (L * R⁻¹ * L) ^ 2 = (R ^ 2 * (L ^ ((2 : ZMod N)⁻¹).val)⁻¹) ^ 3

theorem hsuSignedOddRelations_def :
    hsuSignedOddRelations L R N ↔
      (L * R⁻¹ * L) ^ 4 = 1 ∧ (L * R⁻¹ * L) ^ 2 * (L⁻¹ * R) ^ 3 = 1 ∧
        (L * R⁻¹ * L) ^ 2 = (R ^ 2 * (L ^ ((2 : ZMod N)⁻¹).val)⁻¹) ^ 3 :=
  Iff.rfl

/-- **Hsu's relations at a power of two** `N`: with `X = L R⁻¹ L` and
`S = L²⁰ R^(1/5) L⁻⁴ R⁻¹`, where `R^(1/5) = R ^ u` for `u` the inverse of `5` modulo `N`,
`X⁻¹ S X S = 1`, `S⁻¹ R S = R²⁵` and `(S R⁵ X)³ = X²`. -/
def hsuTwoPowerRelations (L R : G) (N : ℕ) : Prop :=
  let X := L * R⁻¹ * L
  let S := L ^ 20 * R ^ ((5 : ZMod N)⁻¹).val * (L ^ 4)⁻¹ * R⁻¹
  X⁻¹ * S * X * S = 1 ∧ S⁻¹ * R * S = R ^ 25 ∧ (S * R ^ 5 * X) ^ 3 = X ^ 2

theorem hsuTwoPowerRelations_def :
    hsuTwoPowerRelations L R N ↔
      let X := L * R⁻¹ * L
      let S := L ^ 20 * R ^ ((5 : ZMod N)⁻¹).val * (L ^ 4)⁻¹ * R⁻¹
      X⁻¹ * S * X * S = 1 ∧ S⁻¹ * R * S = R ^ 25 ∧ (S * R ^ 5 * X) ^ 3 = X ^ 2 :=
  Iff.rfl

/-- **Hsu's relations at a mixed level** `e * m`, for `e > 1` a power of two and `m > 1` odd. Let
`c = e * (e⁻¹ mod m)` and `d = m * (m⁻¹ mod e)`, so that `c ≡ 1 (mod m)`, `c ≡ 0 (mod e)`,
`d ≡ 0 (mod m)` and `d ≡ 1 (mod e)`. The elements `a = L ^ c`, `b = R ^ c`, `l = L ^ d` and
`r = R ^ d` satisfy `a⁻¹ r⁻¹ a r = 1`, the signed odd relations at `m` in `a` and `b`, and the
power-of-two relations at `e` in `l` and `r`. -/
def hsuMixedRelations (L R : G) (e m : ℕ) : Prop :=
  let c := e * ((e : ZMod m)⁻¹).val
  let d := m * ((m : ZMod e)⁻¹).val
  (L ^ c)⁻¹ * (R ^ d)⁻¹ * L ^ c * R ^ d = 1 ∧ hsuSignedOddRelations (L ^ c) (R ^ c) m ∧
    hsuTwoPowerRelations (L ^ d) (R ^ d) e

theorem hsuMixedRelations_def {e m : ℕ} :
    hsuMixedRelations L R e m ↔
      let c := e * ((e : ZMod m)⁻¹).val
      let d := m * ((m : ZMod e)⁻¹).val
      (L ^ c)⁻¹ * (R ^ d)⁻¹ * L ^ c * R ^ d = 1 ∧ hsuSignedOddRelations (L ^ c) (R ^ c) m ∧
        hsuTwoPowerRelations (L ^ d) (R ^ d) e :=
  Iff.rfl

/-- **Hsu's congruence test** at level `N` for two elements `L` and `R` of a group: write
`N = e * m` with `e` the largest power of two dividing `N`; the test is `hsuOddRelation` if
`e = 1`, `hsuTwoPowerRelations` if `m = 1`, and `hsuMixedRelations L R e m` otherwise. It is meant
for the permutations of `T` and `T′ = !![1, 0; 1, 1]` on the cosets of a subgroup of `PSL(2, ℤ)`
of general level `N ≠ 0`. -/
def hsuTest (L R : G) (N : ℕ) : Prop :=
  let e := 2 ^ N.factorization 2
  let m := N / e
  if e = 1 then hsuOddRelation L R N
  else if m = 1 then hsuTwoPowerRelations L R N
  else hsuMixedRelations L R e m

/-- At an odd level, Hsu's test is the odd relation. -/
theorem hsuTest_iff_of_odd (hN : Odd N) : hsuTest L R N ↔ hsuOddRelation L R N := by
  simp [hsuTest, Nat.factorization_eq_zero_of_not_dvd hN.not_two_dvd_nat]

/-- At a level `2 ^ k` with `k ≠ 0`, Hsu's test is the set of power-of-two relations. -/
theorem hsuTest_two_pow_iff {k : ℕ} (hk : k ≠ 0) :
    hsuTest L R (2 ^ k) ↔ hsuTwoPowerRelations L R (2 ^ k) := by
  simp [hsuTest, Nat.prime_two.factorization_pow, hk]

/-- At a level `2 ^ k * m` with `k ≠ 0` and `m ≠ 1` odd, Hsu's test is the set of mixed
relations. -/
theorem hsuTest_two_pow_mul_iff {k m : ℕ} (hk : k ≠ 0) (hm : Odd m) (hm₁ : m ≠ 1) :
    hsuTest L R (2 ^ k * m) ↔ hsuMixedRelations L R (2 ^ k) m := by
  have hfac : (2 ^ k * m).factorization 2 = k := by
    rw [Nat.factorization_mul (by positivity) hm.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat]
    simp
  simp [hsuTest, hfac, hk, hm₁]

/-- The odd relation is preserved by group homomorphisms. -/
theorem hsuOddRelation.map (φ : G →* H) (h : hsuOddRelation L R N) :
    hsuOddRelation (φ L) (φ R) N := by
  simpa only [hsuOddRelation, map_pow, map_mul, map_inv, map_one] using congrArg φ h

/-- The signed odd relations are preserved by group homomorphisms. -/
theorem hsuSignedOddRelations.map (φ : G →* H) (h : hsuSignedOddRelations L R N) :
    hsuSignedOddRelations (φ L) (φ R) N := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact ⟨by simpa only [map_pow, map_mul, map_inv, map_one] using congrArg φ h₁,
    by simpa only [map_pow, map_mul, map_inv, map_one] using congrArg φ h₂,
    by simpa only [map_pow, map_mul, map_inv, map_one] using congrArg φ h₃⟩

/-- The power-of-two relations are preserved by group homomorphisms. -/
theorem hsuTwoPowerRelations.map (φ : G →* H) (h : hsuTwoPowerRelations L R N) :
    hsuTwoPowerRelations (φ L) (φ R) N := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact ⟨by simpa only [map_pow, map_mul, map_inv, map_one] using congrArg φ h₁,
    by simpa only [map_pow, map_mul, map_inv, map_one] using congrArg φ h₂,
    by simpa only [map_pow, map_mul, map_inv, map_one] using congrArg φ h₃⟩

/-- The mixed relations are preserved by group homomorphisms. -/
theorem hsuMixedRelations.map {e m : ℕ} (φ : G →* H) (h : hsuMixedRelations L R e m) :
    hsuMixedRelations (φ L) (φ R) e m := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_pow, map_mul, map_inv, map_one] using congrArg φ h₁
  · simpa only [map_pow] using h₂.map φ
  · simpa only [map_pow] using h₃.map φ

/-- Hsu's test is preserved by group homomorphisms. -/
theorem hsuTest.map (φ : G →* H) (h : hsuTest L R N) : hsuTest (φ L) (φ R) N := by
  dsimp only [hsuTest] at h ⊢
  split_ifs at h ⊢
  · exact h.map φ
  · exact h.map φ
  · exact h.map φ

end Relations

/-! ### Reducing the mixed relations to one prime-power part -/

section Mixed

variable {G H : Type*} [Group G] [Group H] {e m : ℕ}

/-- If `x ^ e = 1` and `d ≡ 1 (mod e)`, then `x ^ d = x`. -/
private theorem pow_eq_self_of_natCast_eq_one {x : G} {d : ℕ} (hx : x ^ e = 1)
    (hd : (d : ZMod e) = 1) : x ^ d = x := by
  have hmod : d % e = 1 % e := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' d 1 e).1 (by simpa using hd)
  rw [pow_eq_pow_mod d hx, hmod, ← pow_eq_pow_mod 1 hx, pow_one]

/-- `m * (m⁻¹ mod e) ≡ 1 (mod e)` for `m` coprime to `e`. -/
private theorem natCast_mul_inv_val_eq_one (hcop : m.Coprime e) [NeZero e] :
    ((m * ((m : ZMod e)⁻¹).val : ℕ) : ZMod e) = 1 := by
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one m hcop]

/-- On elements of exponent dividing `e`, the mixed relations at `e * m` reduce to the
power-of-two relations at `e`. -/
private theorem hsuMixedRelations_of_pow_eq_one_left {L R : G} (hcop : e.Coprime m) (he : e ≠ 0)
    (hL : L ^ e = 1) (hR : R ^ e = 1) (h : hsuTwoPowerRelations L R e) :
    hsuMixedRelations L R e m := by
  have : NeZero e := ⟨he⟩
  have hd := natCast_mul_inv_val_eq_one (e := e) hcop.symm
  have hLc : L ^ (e * ((e : ZMod m)⁻¹).val) = 1 := by rw [pow_mul, hL, one_pow]
  have hRc : R ^ (e * ((e : ZMod m)⁻¹).val) = 1 := by rw [pow_mul, hR, one_pow]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [hLc, hRc, pow_eq_self_of_natCast_eq_one hL hd, pow_eq_self_of_natCast_eq_one hR hd]
  · simp
  · simp [hsuSignedOddRelations]
  · exact h

/-- On elements of exponent dividing `m`, the mixed relations at `e * m` reduce to the signed odd
relations at `m`. -/
private theorem hsuMixedRelations_of_pow_eq_one_right {L R : G} (hcop : e.Coprime m) (hm : m ≠ 0)
    (hL : L ^ m = 1) (hR : R ^ m = 1) (h : hsuSignedOddRelations L R m) :
    hsuMixedRelations L R e m := by
  have : NeZero m := ⟨hm⟩
  have hc := natCast_mul_inv_val_eq_one (e := m) hcop
  have hLd : L ^ (m * ((m : ZMod e)⁻¹).val) = 1 := by rw [pow_mul, hL, one_pow]
  have hRd : R ^ (m * ((m : ZMod e)⁻¹).val) = 1 := by rw [pow_mul, hR, one_pow]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [hLd, hRd, pow_eq_self_of_natCast_eq_one hL hc, pow_eq_self_of_natCast_eq_one hR hc]
  · simp
  · exact h
  · simp [hsuTwoPowerRelations]

/-- The mixed relations hold for pairs whose two components satisfy them. -/
private theorem hsuMixedRelations_prod_mk {L₁ R₁ : G} {L₂ R₂ : H}
    (h₁ : hsuMixedRelations L₁ R₁ e m) (h₂ : hsuMixedRelations L₂ R₂ e m) :
    hsuMixedRelations (L₁, L₂) (R₁, R₂) e m := by
  obtain ⟨a₁, ⟨b₁, c₁, d₁⟩, f₁, g₁, k₁⟩ := h₁
  obtain ⟨a₂, ⟨b₂, c₂, d₂⟩, f₂, g₂, k₂⟩ := h₂
  simp only [hsuMixedRelations, hsuSignedOddRelations, hsuTwoPowerRelations, Prod.pow_mk,
    Prod.inv_mk, Prod.mk_mul_mk, Prod.mk_eq_one, Prod.mk.injEq]
  exact ⟨⟨a₁, a₂⟩, ⟨⟨b₁, b₂⟩, ⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩, ⟨f₁, f₂⟩, ⟨g₁, g₂⟩, ⟨k₁, k₂⟩⟩

end Mixed

/-! ### The relations in `SL(2, R)` -/

section SL

variable {A : Type*} [CommRing A]

/-- The image of `T` in `SL(2, A)`. -/
private theorem map_T_eq_transvection (f : ℤ →+* A) :
    map f T = transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 1 := by
  rw [T_eq_transvection, map_transvection, map_one]

/-- The image of `T′ = !![1, 0; 1, 1]` in `SL(2, A)`. -/
private theorem map_tPrime_eq_transvection (f : ℤ →+* A) :
    map f tPrime = transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 1 := by
  rw [tPrime_eq_transvection, map_transvection, map_one]

/-- The word `T T′⁻¹ T` is `!![0, 1; -1, 0]`, of trace `0`. -/
private theorem coe_X :
    ((transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : A) *
        (transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 1)⁻¹ *
          transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 1 : SL(2, A)) :
        Matrix (Fin 2) (Fin 2) A) = !![0, 1; -1, 0] := by
  simp [transvection_inv]

/-- `(T T′⁻¹ T)² = -1`. -/
private theorem X_sq :
    (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : A) *
        (transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 1)⁻¹ *
          transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 1) ^ 2 = -1 :=
  sq_eq_neg_one_of_trace_eq_zero (by rw [coe_X, Matrix.trace_fin_two_of]; ring)

/-- With `h` an inverse of `2`, `(T′² T^(-h))³ = -1`. -/
private theorem odd_word_pow_three {h : ℕ} (hh : 2 * (h : A) = 1) :
    (transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (1 : A) ^ 2 *
        (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 1 ^ h)⁻¹) ^ 3 = -1 := by
  refine pow_three_eq_neg_one_of_trace_eq_one ?_
  simp only [transvection_pow, transvection_inv, coe_mul, coe_transvection_one_zero,
    coe_transvection_zero_one, Matrix.mul_fin_two, Matrix.trace_fin_two_of, nsmul_eq_mul,
    mul_one]
  linear_combination -hh

/-- The signed odd relations hold for the transvections `T` and `T′` in `SL(2, A)` when `2` is
invertible in `A`, with the inverse of `2` modulo `N`. -/
private theorem hsuSignedOddRelations_transvection (hh : 2 * (((2 : ZMod N)⁻¹).val : A) = 1) :
    hsuSignedOddRelations (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : A))
      (transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 1) N := by
  have hY : (((transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : A))⁻¹ *
      transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 1) ^ 3 : SL(2, A)) = -1 :=
    pow_three_eq_neg_one_of_trace_eq_one (by
      simp only [transvection_inv, coe_mul, coe_transvection_one_zero, coe_transvection_zero_one,
        Matrix.mul_fin_two, Matrix.trace_fin_two_of]
      ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [show 4 = 2 * 2 from rfl, pow_mul, X_sq, neg_one_sq]
  · rw [X_sq, hY, neg_one_mul, neg_neg]
  · rw [X_sq, odd_word_pow_three hh]

/-- With `u` an inverse of `5`, Hsu's element `S = T²⁰ T′^u T⁻⁴ T′⁻¹` is `!![5, 0; 0, u]`. -/
private theorem coe_S {u : ℕ} (hu : 5 * (u : A) = 1) :
    ((transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : A) ^ 20 *
        transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 1 ^ u *
        (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 1 ^ 4)⁻¹ *
        (transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 1)⁻¹ : SL(2, A)) :
        Matrix (Fin 2) (Fin 2) A) = !![5, 0; 0, (u : A)] := by
  simp only [transvection_pow, transvection_inv, coe_mul, coe_transvection_one_zero,
    coe_transvection_zero_one, Matrix.mul_fin_two, nsmul_eq_mul, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination 20 * hu
  · linear_combination -16 * hu
  · linear_combination hu
  · linear_combination -hu

/-- The power-of-two relations hold for the transvections `T` and `T′` in `SL(2, A)` when `5` is
invertible in `A`, with the inverse of `5` modulo `N`. -/
private theorem hsuTwoPowerRelations_transvection (hu : 5 * (((5 : ZMod N)⁻¹).val : A) = 1) :
    hsuTwoPowerRelations (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : A))
      (transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 1) N := by
  refine ⟨?_, ?_, ?_⟩
  · refine Subtype.ext ?_
    rw [coe_mul, coe_mul, coe_mul, coe_S hu, coe_inv, coe_X]
    simp [Matrix.adjugate_fin_two, Matrix.one_fin_two, mul_comm, hu]
  · refine Subtype.ext ?_
    rw [coe_mul, coe_mul, coe_inv, coe_S hu, transvection_pow]
    simp [Matrix.adjugate_fin_two, mul_comm, hu]
    norm_num
  · rw [X_sq]
    refine pow_three_eq_neg_one_of_trace_eq_one ?_
    rw [coe_mul, coe_mul, coe_S hu, coe_X, transvection_pow]
    simp
    linear_combination hu

end SL

/-! ### The images of `T` and `T′` modulo `N` -/

section ZMod

variable {N : ℕ}

/-- `2 * (2⁻¹ mod N) = 1` in `ZMod N` for odd `N`. -/
private theorem two_mul_inv_val (hN : Odd N) :
    2 * (((2 : ZMod N)⁻¹).val : ZMod N) = 1 := by
  have : NeZero N := ⟨hN.pos.ne'⟩
  rw [ZMod.natCast_zmod_val]
  exact_mod_cast ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.2 hN)

/-- `5 * (5⁻¹ mod 2 ^ k) = 1` in `ZMod (2 ^ k)`. -/
private theorem five_mul_inv_val (k : ℕ) :
    5 * (((5 : ZMod (2 ^ k))⁻¹).val : ZMod (2 ^ k)) = 1 := by
  rw [ZMod.natCast_zmod_val]
  exact_mod_cast ZMod.coe_mul_inv_eq_one 5 (Nat.Coprime.pow_right k (by norm_num))

/-- **The test in `SL(2, ℤ/N)`.** At an even level `N ≠ 0`, the reductions of `T` and
`T′ = !![1, 0; 1, 1]` modulo `N` pass Hsu's test. -/
theorem hsuTest_map_T_tPrime [NeZero N] (hN : Even N) :
    hsuTest (map (Int.castRingHom (ZMod N)) T) (map (Int.castRingHom (ZMod N)) tPrime) N := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hN
    exact Nat.not_even_iff_odd.2 hm hN
  by_cases hm₁ : m = 1
  · subst hm₁
    rw [mul_one, hsuTest_two_pow_iff hk, map_T_eq_transvection, map_tPrime_eq_transvection]
    exact hsuTwoPowerRelations_transvection (five_mul_inv_val k)
  rw [hsuTest_two_pow_mul_iff hk hm hm₁]
  have hcop : (2 ^ k).Coprime m := Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hm)
  -- reduction modulo `2 ^ k * m` is reduction modulo `2 ^ k` and modulo `m`, by the Chinese
  -- remainder theorem
  let E := (mapEquiv (Fin 2) (ZMod.chineseRemainder hcop)).trans
    (prodEquiv (Fin 2) (ZMod (2 ^ k)) (ZMod m))
  have hE (g : SL(2, ℤ)) : map (Int.castRingHom (ZMod (2 ^ k * m))) g =
      E.symm (map (Int.castRingHom (ZMod (2 ^ k))) g, map (Int.castRingHom (ZMod m)) g) := by
    rw [MulEquiv.eq_symm_apply]
    ext i j <;> simp [E]
  rw [hE, hE]
  refine hsuMixedRelations.map E.symm.toMonoidHom (hsuMixedRelations_prod_mk ?_ ?_)
  · rw [map_T_eq_transvection, map_tPrime_eq_transvection]
    refine hsuMixedRelations_of_pow_eq_one_left hcop (by positivity) ?_ ?_
      (hsuTwoPowerRelations_transvection (five_mul_inv_val k)) <;>
      simp [transvection_pow]
  · rw [map_T_eq_transvection, map_tPrime_eq_transvection]
    refine hsuMixedRelations_of_pow_eq_one_right hcop hm.pos.ne' ?_ ?_
      (hsuSignedOddRelations_transvection (two_mul_inv_val hm)) <;>
      simp [transvection_pow]

/-- **The test in `SL(2, ℤ/N) / ⟨-1⟩`.** At every level `N ≠ 0`, the images of `T` and
`T′ = !![1, 0; 1, 1]` under `TauCeti.CongruenceSubgroup.psl2zToSignedQuotient N` pass Hsu's
test. -/
theorem hsuTest_psl2zToSignedQuotient [NeZero N] :
    hsuTest (TauCeti.CongruenceSubgroup.psl2zToSignedQuotient N (T : PSL(2, ℤ)))
      (TauCeti.CongruenceSubgroup.psl2zToSignedQuotient N (tPrime : PSL(2, ℤ))) N := by
  simp only [TauCeti.CongruenceSubgroup.psl2zToSignedQuotient_mk]
  rcases Nat.even_or_odd N with hN | hN
  · exact (hsuTest_map_T_tPrime hN).map (QuotientGroup.mk' _)
  · -- the odd word is `-1` in `SL(2, ℤ/N)`, hence trivial modulo `⟨-1⟩`
    rw [hsuTest_iff_of_odd hN, hsuOddRelation_def, map_T_eq_transvection,
      map_tPrime_eq_transvection]
    have h := congrArg (QuotientGroup.mk' (Subgroup.zpowers (-1 : SL(2, ZMod N))))
      (odd_word_pow_three (two_mul_inv_val hN))
    have hneg : ((-1 : SL(2, ZMod N)) : SignedQuotient (Fin 2) (ZMod N)) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
    simpa only [map_pow, map_mul, map_inv, QuotientGroup.mk'_apply, hneg] using h

end ZMod

/-! ### Necessity of the test -/

/-- **Hsu's test is necessary.** If the full preimage `±Γ'` of `Γ' ≤ PSL(2, ℤ)` is a congruence
subgroup, then the permutations `σinf` and `σ0 * σ1` of `T` and `T′ = !![1, 0; 1, 1]` on the cosets
of `Γ'` pass Hsu's test at every nonzero multiple `M` of the general level, in particular at the
general level itself. -/
theorem hsuTest_of_isCongruenceSubgroup_liftSL {n M : ℕ} [NeZero M] {Γ' : Subgroup PSL(2, ℤ)}
    {e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n} (hM : generalLevel Γ' e ∣ M)
    (h : IsCongruenceSubgroup Γ'.liftSL) :
    hsuTest (permT Γ' e) ((modularTriple Γ' e).σ0 * (modularTriple Γ' e).σ1) M := by
  obtain ⟨φ, hT, hT'⟩ := (isCongruenceSubgroup_liftSL_iff_exists_map_T_tPrime hM).1 h
  rw [← hT, ← hT']
  exact hsuTest_psl2zToSignedQuotient.map φ

/-- **Hsu's test is necessary, for subgroups of `SL(2, ℤ)`.** If `Γ ≤ SL(2, ℤ)` is a congruence
subgroup, with or without `-1`, then the permutations of `T` and `T′ = !![1, 0; 1, 1]` on the
cosets of `Γ` pass Hsu's test at every even nonzero multiple `M` of the strict level of `Γ`, for
instance at twice the strict level. -/
theorem hsuTest_of_isCongruenceSubgroup {Γ : Subgroup SL(2, ℤ)} {β : Type*}
    (e : SL(2, ℤ) ⧸ Γ ≃ β) {M : ℕ} [NeZero M] (hM : Γ.strictLevel ∣ M) (hM₂ : Even M)
    (h : IsCongruenceSubgroup Γ) :
    hsuTest (e.permutationRepresentation T) (e.permutationRepresentation tPrime) M := by
  obtain ⟨φ, hT, hT'⟩ := (isCongruenceSubgroup_iff_exists_map_T_tPrime e hM).1 h
  rw [← hT, ← hT']
  exact (hsuTest_map_T_tPrime hM₂).map φ

/-! ### The noncongruence subgroups of index `8` -/

/-- **The noncongruence triple `indexEightTriple` fails Hsu's test** at its level `8`: already the
first power-of-two relation `X⁻¹ S X S = 1` fails. So by
`TauCeti.ModularGroup.hsuTest_of_isCongruenceSubgroup_liftSL`, the subgroups of `PSL(2, ℤ)` with
this modular triple have noncongruence full preimage. -/
theorem not_hsuTest_indexEightTriple :
    ¬ hsuTest indexEightTriple.σinf (indexEightTriple.σ0 * indexEightTriple.σ1) 8 := by
  have hu : ((5 : ZMod (2 ^ 3))⁻¹).val = 5 := by
    rw [ZMod.inv_eq_of_mul_eq_one _ _ 5 (by decide)]
    rfl
  intro h
  have h' := (hsuTest_two_pow_iff (k := 3) (by decide)).1 h
  simp only [hsuTwoPowerRelations_def, hu] at h'
  exact absurd h'.1 (by decide +kernel)

end TauCeti.ModularGroup
