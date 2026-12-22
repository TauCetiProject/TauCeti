/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Place.Basic
public import TauCeti.Analysis.AbsoluteValue.Discrete
public import TauCeti.Analysis.AbsoluteValue.Equivalence
public import TauCeti.Analysis.AbsoluteValue.ResidueField
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean

/-!
# Places of the rational numbers

This file defines the real place `realPlace` and the finite places `padicPlace p` of ℚ.

* `eq_realPlace_or_eq_padicPlace` deduces the classification of places from Mathlib's
  Ostrowski theorem for absolute values, `Rat.AbsoluteValue.equiv_real_or_padic`.
* `rep_prime_ne_one_iff` shows that the representative `v.rep` takes a prime `p` to a
  value different from one exactly when `v` is `realPlace` or `padicPlace p`.
* `ratPlaceEquiv : Option Nat.Primes ≃ Place ℚ` sends `none` to the real place and
  gives the `Countable` and `Infinite` instances for `Place ℚ`.
* `Rat.AbsoluteValue.isDiscrete_padic` and `Rat.AbsoluteValue.hasFiniteResidueField_padic`:
  the `p`-adic absolute value is discrete and has finite residue field.
-/

public section

namespace Rat.AbsoluteValue

variable (p : ℕ) [Fact p.Prime]

/-- The `p`-adic absolute value of `ℚ` is discrete: its values below `1` are at most `1 / p`. -/
theorem isDiscrete_padic : (padic p).IsDiscrete := by
  refine AbsoluteValue.isDiscrete_iff.2 ⟨(p : ℝ)⁻¹,
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt), fun x hx ↦ ?_⟩
  rw [padic_eq_padicNorm, ← Padic.eq_padicNorm] at hx ⊢
  -- A `p`-adic norm below `p ^ 0` is at most `p ^ (0 - 1)`.
  simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (x : ℚ_[p]) 0).1 (by simpa using hx)

/-- The `p`-adic absolute value of `ℚ` has finite residue field: every rational number of
`p`-adic absolute value at most `1` is congruent to one of `0, 1, …, p - 1` modulo elements of
absolute value less than `1`. -/
theorem hasFiniteResidueField_padic : (padic p).HasFiniteResidueField := by
  refine AbsoluteValue.hasFiniteResidueField_iff.2
    ⟨(Finset.range p).image (Nat.cast : ℕ → ℚ), fun x hx ↦ ?_⟩
  have hx' : ‖(x : ℚ_[p])‖ ≤ 1 := by
    rw [Padic.eq_padicNorm]
    rw [padic_eq_padicNorm] at hx
    exact_mod_cast hx
  -- Reduce the `p`-adic integer `x` modulo `p`.
  let z : ℤ_[p] := ⟨x, hx'⟩
  obtain ⟨n, hnp, hn⟩ := PadicInt.exists_mem_range z
  refine ⟨n, Finset.mem_image_of_mem _ (Finset.mem_range.2 hnp), ?_⟩
  have heq : ((z - n : ℤ_[p]) : ℚ_[p]) = ((x - n : ℚ) : ℚ_[p]) := by
    rw [PadicInt.coe_sub, PadicInt.coe_natCast, Rat.cast_sub, Rat.cast_natCast]
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_def, heq,
    Padic.eq_padicNorm] at hn
  rw [padic_eq_padicNorm]
  exact_mod_cast hn

end Rat.AbsoluteValue

namespace TauCeti.Field.Place

open Rat.AbsoluteValue

noncomputable section

/-- The real place of ℚ. -/
def realPlace : Place ℚ := mk real IsStandard.real.isNontrivial

/-- The place of ℚ defined by the `p`-adic absolute value. -/
def padicPlace (p : ℕ) [Fact p.Prime] : Place ℚ :=
  mk (padic p) (IsStandard.padic p).isNontrivial

@[simp]
theorem mk_real : mk real IsStandard.real.isNontrivial = realPlace := (rfl)

@[simp]
theorem mk_padic (p : ℕ) [Fact p.Prime] :
    mk (padic p) (IsStandard.padic p).isNontrivial = padicPlace p := (rfl)

/-- The representative at infinity is equivalent to the usual absolute value. -/
theorem isEquiv_rep_realPlace : realPlace.rep.IsEquiv real :=
  isEquiv_rep_mk _ _

/-- The representative at a finite place is equivalent to the corresponding `p`-adic norm. -/
theorem isEquiv_rep_padicPlace (p : ℕ) [Fact p.Prime] :
    (padicPlace p).rep.IsEquiv (padic p) :=
  isEquiv_rep_mk _ _

@[simp]
theorem isArchimedean_realPlace : realPlace.IsArchimedean :=
  isArchimedean_mk_iff.2 not_isNonarchimedean_real

@[simp]
theorem not_isArchimedean_padicPlace (p : ℕ) [Fact p.Prime] :
    ¬ (padicPlace p).IsArchimedean :=
  isArchimedean_mk_iff.not.2 <| not_not.2 <|
    AbsoluteValue.isNonarchimedean_iff_forall_natCast_le_one.mpr fun n ↦ by
      exact_mod_cast padic_le_one p n

@[simp]
theorem realPlace_ne_padicPlace (p : ℕ) [Fact p.Prime] : realPlace ≠ padicPlace p :=
  fun h ↦ not_isArchimedean_padicPlace p (h ▸ isArchimedean_realPlace)

@[simp]
theorem padicPlace_ne_realPlace (p : ℕ) [Fact p.Prime] : padicPlace p ≠ realPlace :=
  (realPlace_ne_padicPlace p).symm

/-- **Ostrowski's theorem** for places of ℚ. -/
theorem eq_realPlace_or_eq_padicPlace (v : Place ℚ) :
    v = realPlace ∨ ∃ (p : ℕ) (_ : Fact p.Prime), v = padicPlace p := by
  rcases equiv_real_or_padic v.rep v.isNontrivial_rep with h | ⟨p, ⟨hp, h⟩, -⟩
  · exact .inl (mk_eq_iff.2 (AbsoluteValue.IsEquiv.symm h)).symm
  · exact .inr ⟨p, hp, (mk_eq_iff.2 (AbsoluteValue.IsEquiv.symm h)).symm⟩

/-- The real place is the unique archimedean place of ℚ. -/
theorem isArchimedean_iff_eq_realPlace {v : Place ℚ} : v.IsArchimedean ↔ v = realPlace := by
  rcases v.eq_realPlace_or_eq_padicPlace with rfl | ⟨p, hp, rfl⟩ <;> simp

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- At the real place every natural number greater than one has value greater than one. -/
@[simp]
theorem one_lt_realPlace_rep_natCast {n : ℕ} (hn : 1 < n) : 1 < realPlace.rep n := by
  apply isEquiv_rep_realPlace.one_lt_iff.2
  rw [real_eq_abs, Nat.abs_cast]
  exact_mod_cast hn

/-- At the `p`-adic place, `p` has value less than one. -/
@[simp]
theorem padicPlace_rep_self_lt_one (p : ℕ) [Fact p.Prime] : (padicPlace p).rep p < 1 := by
  apply (isEquiv_rep_padicPlace p).lt_one_iff.2
  rw [padic_eq_padicNorm]
  exact_mod_cast padicNorm.padicNorm_p_lt_one_of_prime (p := p)

/-- Every other prime is a unit at the `p`-adic place. -/
@[simp]
theorem padicPlace_rep_eq_one_of_ne (h : p ≠ q) : (padicPlace p).rep q = 1 := by
  apply (isEquiv_rep_padicPlace p).eq_one_iff.2
  rw [padic_eq_padicNorm]
  exact_mod_cast padicNorm.padicNorm_of_prime_of_ne h

@[simp]
theorem padicPlace_inj : padicPlace p = padicPlace q ↔ p = q := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  by_contra hpq
  have he := padicPlace_rep_eq_one_of_ne hpq
  rw [h] at he
  exact (padicPlace_rep_self_lt_one q).ne he

/-- A prime detects its own finite place by strict contraction. -/
theorem rep_prime_lt_one_iff {v : Place ℚ} : v.rep p < 1 ↔ v = padicPlace p := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact padicPlace_rep_self_lt_one p⟩
  rcases v.eq_realPlace_or_eq_padicPlace with rfl | ⟨q, hq, rfl⟩
  · exact absurd h (one_lt_realPlace_rep_natCast (Fact.out : p.Prime).one_lt).not_gt
  · exact padicPlace_inj.2 (by_contra fun hne ↦ h.ne (padicPlace_rep_eq_one_of_ne hne))

/-- A natural number greater than one has value greater than one precisely at the real place. -/
theorem one_lt_rep_natCast_iff {v : Place ℚ} {n : ℕ} (hn : 1 < n) :
    1 < v.rep n ↔ v = realPlace := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact one_lt_realPlace_rep_natCast hn⟩
  apply isArchimedean_iff_eq_realPlace.1
  apply isArchimedean_iff.2
  exact fun hv ↦ h.not_ge (AbsoluteValue.isNonarchimedean_iff_forall_natCast_le_one.1 hv n)

/-- The two places contributing to the product formula at a prime. -/
theorem rep_prime_ne_one_iff {v : Place ℚ} :
    v.rep p ≠ 1 ↔ v = realPlace ∨ v = padicPlace p := by
  rw [ne_iff_lt_or_gt, rep_prime_lt_one_iff,
    one_lt_rep_natCast_iff (Fact.out : p.Prime).one_lt, or_comm]

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The places of ℚ indexed by the primes and one extra point at infinity. -/
def ratPlaceEquiv : Option Nat.Primes ≃ Place ℚ :=
  Equiv.ofBijective (fun o ↦ o.elim realPlace fun p ↦ padicPlace p.val) <| by
    constructor
    · rintro (_ | p) (_ | q) <;> simp [Nat.Primes.coe_nat_inj]
    · intro v
      rcases v.eq_realPlace_or_eq_padicPlace with rfl | ⟨p, hp, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨p, hp.out⟩, rfl⟩

@[simp]
theorem ratPlaceEquiv_none : ratPlaceEquiv none = realPlace := (rfl)

@[simp]
theorem ratPlaceEquiv_some (p : Nat.Primes) :
    ratPlaceEquiv (some p) = padicPlace p.val := (rfl)

@[simp]
theorem ratPlaceEquiv_symm_realPlace : ratPlaceEquiv.symm realPlace = none :=
  ratPlaceEquiv.symm_apply_eq.2 ratPlaceEquiv_none.symm

@[simp]
theorem ratPlaceEquiv_symm_padicPlace (p : ℕ) [hp : Fact p.Prime] :
    ratPlaceEquiv.symm (padicPlace p) = some ⟨p, hp.out⟩ :=
  ratPlaceEquiv.symm_apply_eq.2 (ratPlaceEquiv_some ⟨p, hp.out⟩).symm

instance : Countable (Place ℚ) := Countable.of_equiv _ ratPlaceEquiv

instance : Infinite (Place ℚ) := Infinite.of_injective _ ratPlaceEquiv.injective

end

end TauCeti.Field.Place
