/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Rational representatives of the square classes of `ℚ_2`

Every nonzero `2`-adic number is, up to a square, exactly one of the eight rational numbers

`(-1) ^ e · 2 ^ a · 5 ^ b`,  `e, a, b ∈ {0, 1}`.

Here `a` is the parity of the valuation, and `e`, `b` are Serre's signs `ε(u)`, `ω(u)` of the unit
part `u`, which are read off the residue of `u` modulo `8`. This file records these
representatives as rational numbers, `TauCeti.dyadicRepresentative e a b`, and proves that they
classify the square classes of `ℚ_2` with explicit exponents.

The four numbers `(-1) ^ e · 2 ^ a`, `TauCeti.dyadicGlobalTwist e a`, are the units `1, -1, 2, -2`
of `ℤ[1/2]`, one in each square class of those units. They account for the sign and the
valuation bit of a representative: `(-1) ^ e 2 ^ a 5 ^ b · (-1) ^ e 2 ^ a = 5 ^ b (2 ^ a) ²`. So
for every `c ∈ ℚ_2ˣ` exactly one of the four global units `u` moves `c` into the class of `1` or of
`5`, which are the classes of `ℚ_2` that become squares in the unramified quadratic extension.
This is how a quadratic twist over `ℚ_2` is matched by a twist defined over `ℤ[1/2]` up to an
unramified local twist, as in Schröer's comparison of the canonical double covers of an Enriques
family over `ℤ`.

The classification itself is the basis `-1`, `2`, `5` of the square-class group
`ℚ_2ˣ/(ℚ_2ˣ)²`, `TauCeti.padicTwoSquareClassBasis`; this file reads it on rational
representatives and on elements of `ℚ_2`, not of `ℚ_2ˣ`.

## Main definitions

* `TauCeti.dyadicRepresentative e a b`: the rational number `(-1) ^ e · 2 ^ a · 5 ^ b`.
* `TauCeti.dyadicGlobalTwist e a`: the rational number `(-1) ^ e · 2 ^ a`.

## Main results

* `TauCeti.isSquare_div_dyadicRepresentative_iff`: for `x = 2 ^ n u` with `u ∈ ℤ_2ˣ`, the quotient
  `x / ((-1) ^ e 2 ^ a 5 ^ b)` is a square exactly when `e = ε(u)`, `a ≡ n` and `b = ω(u)`
  modulo `2`.
* `TauCeti.existsUnique_isSquare_div_dyadicRepresentative`: every nonzero `x ∈ ℚ_2` has exactly one
  triple `(e, a, b)` for which `x / ((-1) ^ e 2 ^ a 5 ^ b)` is a square.
* `TauCeti.dyadicRepresentative_mul_dyadicGlobalTwist`:
  `(-1) ^ e 2 ^ a 5 ^ b · (-1) ^ e 2 ^ a = 5 ^ b (2 ^ a) ²`.
* `TauCeti.existsUnique_exists_isSquare_mul_dyadicGlobalTwist_div_five_pow`: for every nonzero
  `c ∈ ℚ_2` exactly one `u ∈ {1, -1, 2, -2}` makes `c u` a square or `5` times a square.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter II, §3.3, Theorem 4.
* S. Schröer, *There is no Enriques surface over the integers*, Annals of Mathematics 197 (2023),
  Proposition 5.5.
-/

public section

namespace TauCeti

/-- The rational number `(-1) ^ e · 2 ^ a · 5 ^ b` for exponents `e, a, b ∈ {0, 1}`. Read in `ℚ_2`,
these eight numbers represent the eight square classes
(`TauCeti.existsUnique_isSquare_div_dyadicRepresentative`). -/
def dyadicRepresentative (e a b : Fin 2) : ℚ :=
  (-1) ^ e.val * 2 ^ a.val * 5 ^ b.val

/-- The rational number `(-1) ^ e · 2 ^ a` for exponents `e, a ∈ {0, 1}`. These are the units
`1, -1, 2, -2` of `ℤ[1/2]`, and they remove the sign and valuation bits of
`TauCeti.dyadicRepresentative e a b` (`TauCeti.dyadicRepresentative_mul_dyadicGlobalTwist`). -/
def dyadicGlobalTwist (e a : Fin 2) : ℚ :=
  (-1) ^ e.val * 2 ^ a.val

theorem dyadicRepresentative_def (e a b : Fin 2) :
    dyadicRepresentative e a b = (-1) ^ e.val * 2 ^ a.val * 5 ^ b.val :=
  (rfl)

theorem dyadicGlobalTwist_def (e a : Fin 2) :
    dyadicGlobalTwist e a = (-1) ^ e.val * 2 ^ a.val :=
  (rfl)

/-- The image of `TauCeti.dyadicRepresentative e a b` in a division ring of characteristic zero. -/
@[simp]
theorem cast_dyadicRepresentative {K : Type*} [DivisionRing K] [CharZero K] (e a b : Fin 2) :
    ((dyadicRepresentative e a b : ℚ) : K) = (-1) ^ e.val * 2 ^ a.val * 5 ^ b.val := by
  simp [dyadicRepresentative_def]

/-- The image of `TauCeti.dyadicGlobalTwist e a` in a division ring of characteristic zero. -/
@[simp]
theorem cast_dyadicGlobalTwist {K : Type*} [DivisionRing K] [CharZero K] (e a : Fin 2) :
    ((dyadicGlobalTwist e a : ℚ) : K) = (-1) ^ e.val * 2 ^ a.val := by
  simp [dyadicGlobalTwist_def]

theorem dyadicRepresentative_ne_zero (e a b : Fin 2) : dyadicRepresentative e a b ≠ 0 := by
  simp [dyadicRepresentative_def]

theorem dyadicGlobalTwist_ne_zero (e a : Fin 2) : dyadicGlobalTwist e a ≠ 0 := by
  simp [dyadicGlobalTwist_def]

/-- A representative is its global twist times `5 ^ b`. -/
theorem dyadicRepresentative_eq_dyadicGlobalTwist_mul (e a b : Fin 2) :
    dyadicRepresentative e a b = dyadicGlobalTwist e a * 5 ^ b.val :=
  (rfl)

/-- **Removing the sign and valuation bits.** Multiplying `(-1) ^ e 2 ^ a 5 ^ b` by the global twist
`(-1) ^ e 2 ^ a` leaves `5 ^ b` times the square `(2 ^ a) ²`. -/
theorem dyadicRepresentative_mul_dyadicGlobalTwist (e a b : Fin 2) :
    dyadicRepresentative e a b * dyadicGlobalTwist e a = 5 ^ b.val * (2 ^ a.val) ^ 2 := by
  rw [dyadicRepresentative_eq_dyadicGlobalTwist_mul, dyadicGlobalTwist_def, mul_right_comm,
    ← sq, mul_pow, ← pow_mul, (Even.mul_left even_two _).neg_one_pow, one_mul, mul_comm]

/-! ### The square classes of `ℚ_2` -/

/-- The square class of `w² (-1) ^ e 2 ^ a 5 ^ b` has coordinates `(e, a, b)` modulo `2` in the
basis `-1`, `2`, `5`. -/
private theorem squareClass_eq_equivFun_symm {X W : ℚ_[2]ˣ} {e b : ℕ} {a : ℤ}
    (hX : X = W ^ 2 * ((-1) ^ e * Units.mk0 2 two_ne_zero ^ a * Units.mk0 5 (by norm_num) ^ b)) :
    squareClass X =
      padicTwoSquareClassBasis.equivFun.symm ![(e : ZMod 2), (a : ZMod 2), (b : ZMod 2)] := by
  rw [hX, squareClass_sq_mul, Module.Basis.equivFun_symm_apply, Fin.sum_univ_three,
    coe_padicTwoSquareClassBasis]
  simp only [squareClass_mul, squareClass_pow, squareClass_zpow, Nat.cast_smul_eq_nsmul (ZMod 2),
    Int.cast_smul_eq_zsmul (ZMod 2), Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- **The square class of `x / ((-1) ^ e 2 ^ a 5 ^ b)` in `ℚ_2`.** For `x = 2 ^ n u` with `u` a
unit of `ℤ_2`, the quotient `x / ((-1) ^ e 2 ^ a 5 ^ b)` is a square exactly when `e` is Serre's
sign `ε(u)`, `a ≡ n`, and `b` is Serre's sign `ω(u)`, all modulo `2`. -/
theorem isSquare_div_dyadicRepresentative_iff {x : ℚ_[2]} {n : ℤ} {u : ℤ_[2]ˣ}
    (hx : x = 2 ^ n * u) (e a b : Fin 2) :
    IsSquare (x / dyadicRepresentative e a b) ↔
      (e.val : ZMod 2) = serreEps u ∧ (a.val : ZMod 2) = n ∧ (b.val : ZMod 2) = serreOmega u := by
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact mul_ne_zero (zpow_ne_zero _ two_ne_zero) (PadicInt.coe_ne_zero.mpr u.ne_zero)
  have hr0 : ((dyadicRepresentative e a b : ℚ) : ℚ_[2]) ≠ 0 :=
    Rat.cast_ne_zero.mpr (dyadicRepresentative_ne_zero e a b)
  -- Both `x` and the representative are, up to a square, products of `-1`, `2` and `5`.
  obtain ⟨w, hw⟩ := exists_eq_neg_one_pow_mul_five_pow_mul_sq u
  have hw0 : ((w : ℤ_[2]) : ℚ_[2]) ≠ 0 := PadicInt.coe_ne_zero.mpr w.ne_zero
  have h5 : ((5 : ℤ_[2]) : ℚ_[2]) = 5 := by norm_cast
  have hX : squareClass (Units.mk0 x hx0) = padicTwoSquareClassBasis.equivFun.symm
      ![((serreEps u).val : ZMod 2), (n : ZMod 2), ((serreOmega u).val : ZMod 2)] := by
    refine squareClass_eq_equivFun_symm (W := Units.mk0 _ hw0) (Units.ext ?_)
    simp only [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val,
      Units.val_neg, Units.val_one]
    rw [hx, hw]
    push_cast [h5]
    ring
  have hR : squareClass (Units.mk0 _ hr0) = padicTwoSquareClassBasis.equivFun.symm
      ![(e.val : ZMod 2), (a.val : ZMod 2), (b.val : ZMod 2)] := by
    refine squareClass_eq_equivFun_symm (W := 1) (a := (a.val : ℤ)) (Units.ext ?_)
    simp only [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, zpow_natCast, one_pow, one_mul, cast_dyadicRepresentative]
  -- A quotient is a square exactly when the two square classes agree.
  have hsq : IsSquare (x / dyadicRepresentative e a b) ↔
      squareClass (Units.mk0 x hx0) = squareClass (Units.mk0 _ hr0) := by
    have hdiv : x / dyadicRepresentative e a b =
        x * dyadicRepresentative e a b * ((dyadicRepresentative e a b : ℚ_[2])⁻¹) ^ 2 := by
      field_simp
    rw [hdiv, isSquare_mul_sq_iff (inv_ne_zero hr0), squareClass_eq_iff_isSquare_mul,
      ← Units.isSquare_coe_iff, Units.val_mul, Units.val_mk0, Units.val_mk0]
  rw [hsq, eq_comm, hX, hR, padicTwoSquareClassBasis.equivFun.symm.injective.eq_iff]
  simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, funext_iff, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]

/-- **The eight square classes of `ℚ_2`.** Every nonzero `x ∈ ℚ_2` has exactly one triple
`(e, a, b) ∈ {0, 1}³` for which `x / ((-1) ^ e 2 ^ a 5 ^ b)` is a square. The nonvanishing of `x`
is needed: for `x = 0` all eight quotients are the square `0`. -/
theorem existsUnique_isSquare_div_dyadicRepresentative {x : ℚ_[2]} (hx : x ≠ 0) :
    ∃! t : Fin 2 × Fin 2 × Fin 2, IsSquare (x / dyadicRepresentative t.1 t.2.1 t.2.2) := by
  obtain ⟨u, hu⟩ := Padic.exists_eq_zpow_valuation_mul hx
  have hx' : x = 2 ^ x.valuation * u := by exact_mod_cast hu
  -- Distinct exponents in `{0, 1}` stay distinct modulo `2`.
  have hinj : ∀ i j : Fin 2, (i.val : ZMod 2) = j.val → i = j := by decide
  refine ⟨(⟨(serreEps u).val, ZMod.val_lt _⟩, ⟨(x.valuation : ZMod 2).val, ZMod.val_lt _⟩,
    ⟨(serreOmega u).val, ZMod.val_lt _⟩), ?_, ?_⟩
  · exact (isSquare_div_dyadicRepresentative_iff hx' _ _ _).mpr (by simp)
  · rintro ⟨e, a, b⟩ h
    obtain ⟨he, ha, hb⟩ := (isSquare_div_dyadicRepresentative_iff hx' e a b).mp h
    simp only [Prod.mk.injEq]
    refine ⟨hinj _ _ ?_, hinj _ _ ?_, hinj _ _ ?_⟩ <;> simpa

/-- **Matching a dyadic class by a global unit.** For every nonzero `c ∈ ℚ_2` exactly one of the
four units `(-1) ^ e 2 ^ a ∈ {1, -1, 2, -2}` of `ℤ[1/2]` moves `c` into the square class of `1` or
of `5`: `c (-1) ^ e 2 ^ a / 5 ^ b` is a square for some `b ∈ {0, 1}`. If `c` lies in the class of
`(-1) ^ e 2 ^ a 5 ^ b`, the unit is `(-1) ^ e 2 ^ a` and the remaining class is that of `5 ^ b`. -/
theorem existsUnique_exists_isSquare_mul_dyadicGlobalTwist_div_five_pow {c : ℚ_[2]} (hc : c ≠ 0) :
    ∃! s : Fin 2 × Fin 2, ∃ b : Fin 2,
      IsSquare (c * dyadicGlobalTwist s.1 s.2 / 5 ^ b.val) := by
  -- `c u / 5 ^ b` is `c / ((-1) ^ e 2 ^ a 5 ^ b)` times the nonzero square `u²`.
  have key (e a b : Fin 2) : IsSquare (c * dyadicGlobalTwist e a / 5 ^ b.val) ↔
      IsSquare (c / dyadicRepresentative e a b) := by
    have hu : ((dyadicGlobalTwist e a : ℚ) : ℚ_[2]) ≠ 0 :=
      Rat.cast_ne_zero.mpr (dyadicGlobalTwist_ne_zero e a)
    have h : c * dyadicGlobalTwist e a / 5 ^ b.val =
        c / dyadicRepresentative e a b * (dyadicGlobalTwist e a : ℚ_[2]) ^ 2 := by
      rw [dyadicRepresentative_eq_dyadicGlobalTwist_mul]
      push_cast
      field_simp
    rw [h, isSquare_mul_sq_iff hu]
  obtain ⟨⟨e, a, b⟩, ht, huniq⟩ := existsUnique_isSquare_div_dyadicRepresentative hc
  refine ⟨(e, a), ⟨b, (key e a b).mpr ht⟩, ?_⟩
  rintro ⟨e', a'⟩ ⟨b', h'⟩
  have := huniq (e', a', b') ((key e' a' b').mp h')
  simp only [Prod.mk.injEq] at this ⊢
  exact ⟨this.1, this.2.1⟩

end TauCeti
