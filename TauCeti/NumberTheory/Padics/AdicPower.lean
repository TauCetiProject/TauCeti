/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Continuous p-adic powers of a principal unit

If an ideal contains p and q minus one, then modulo its n-th power
the order of q divides p to the n. The finite characters thus lift
to a continuous character of the additive p-adic integers.
-/

public noncomputable section

namespace PadicInt

open Multiplicative

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {I : Ideal R}
  (hp : (p : R) ∈ I) {q : R} (hq : q - 1 ∈ I)

omit [Fact p.Prime] in
include hp hq in
theorem pow_pow_sub_one_mem (n : ℕ) : q ^ (p ^ n) - 1 ∈ I ^ (n + 1) := by
  induction n with
  | zero => simpa using hq
  | succ n ih =>
    have h : Ideal.Quotient.mk I (q ^ (p ^ n)) = 1 := by
      rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
      exact Ideal.pow_le_self (Nat.succ_ne_zero _) ih
    rw [pow_succ p, pow_mul, ← geom_sum_mul, pow_succ' I]
    refine Ideal.mul_mem_mul ?_ ih
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h' := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr hp
    simpa [map_sum, h] using h'

omit [Fact p.Prime] in
include hp hq in
theorem quotient_pow_pow_eq_one (n : ℕ) :
    Ideal.Quotient.mk (I ^ n) q ^ (p ^ n) = 1 := by
  rw [← map_pow, ← map_one (Ideal.Quotient.mk (I ^ n)), Ideal.Quotient.eq]
  exact Ideal.pow_le_pow_right (Nat.le_succ n) (pow_pow_sub_one_mem hp hq n)

private theorem smul_top_pow (n : ℕ) : (I ^ n • ⊤ : Submodule R R) = I ^ n := by
  change I ^ n * (⊤ : Ideal R) = _
  simp

include hp hq in
private theorem mk_approx {m n : ℕ} (h : m ≤ n) (x : ℤ_[p]) :
    Ideal.Quotient.mk (I ^ m) (q ^ (toZModPow n x).val) =
      AddChar.zmodChar _ (quotient_pow_pow_eq_one hp hq m) (toZModPow m x) := by
  rw [map_pow, ← AddChar.zmodChar_apply' (quotient_pow_pow_eq_one hp hq m)]
  congr 1
  rw [← cast_toZModPow m n h x]
  exact (ZMod.cast_eq_val _).symm

variable [IsAdicComplete I R]

include hp hq in
private theorem exists_power (x : ℤ_[p]) :
    ∃ a : R, ∀ n : ℕ, Ideal.Quotient.mk (I ^ n) a =
      AddChar.zmodChar _ (quotient_pow_pow_eq_one hp hq n) (toZModPow n x) := by
  let f := fun n ↦ q ^ (toZModPow n x).val
  have h : ∀ {m n}, m ≤ n → f m ≡ f n [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    intro m n h
    rw [smul_top_pow, SModEq.sub_mem, ← Ideal.Quotient.eq]
    exact (mk_approx hp hq le_rfl x).trans (mk_approx hp hq h x).symm
  obtain ⟨a, ha⟩ := IsPrecomplete.prec inferInstance h
  refine ⟨a, fun n ↦ ?_⟩
  have hn := ha n
  rw [smul_top_pow, SModEq.sub_mem, ← Ideal.Quotient.eq] at hn
  exact hn.symm.trans (mk_approx hp hq le_rfl x)

/-- Raise a principal unit of an adically complete ring to a p-adic integral power. -/
def adicPower (x : ℤ_[p]) : R := (exists_power hp hq x).choose

theorem mk_adicPower (x : ℤ_[p]) (n : ℕ) :
    Ideal.Quotient.mk (I ^ n) (adicPower hp hq x) =
      AddChar.zmodChar _ (quotient_pow_pow_eq_one hp hq n) (toZModPow n x) :=
  (exists_power hp hq x).choose_spec n

private theorem adic_ext {x y : R} (h : ∀ n : ℕ,
    Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk (I ^ n) y) : x = y := by
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro n
  rw [smul_top_pow, SModEq.sub_mem]
  exact Ideal.Quotient.eq.mp (h n)

theorem adicPower_natCast (n : ℕ) : adicPower hp hq (n : ℤ_[p]) = q ^ n := by
  apply adic_ext (I := I)
  intro m
  rw [mk_adicPower, map_natCast, AddChar.zmodChar_apply', map_pow]

theorem adicPower_add (x y : ℤ_[p]) :
    adicPower hp hq (x + y) = adicPower hp hq x * adicPower hp hq y := by
  apply adic_ext (I := I)
  intro n
  rw [map_mul, mk_adicPower, mk_adicPower, mk_adicPower, map_add, AddChar.map_add_eq_mul]

variable [t : TopologicalSpace R] (ht : t = I.adicTopology)

include ht in
theorem continuous_adicPower : Continuous (adicPower hp hq) := by
  rw [ht, Ideal.adicTopology_eq_iInf_induced_pow, continuous_iInf_rng]
  intro n
  rw [continuous_induced_rng]
  have h : Ideal.Quotient.mk (I ^ n) ∘ adicPower hp hq =
      AddChar.zmodChar _ (quotient_pow_pow_eq_one hp hq n) ∘ toZModPow n :=
    funext fun x ↦ mk_adicPower hp hq x n
  rw [h]
  let : TopologicalSpace (R ⧸ I ^ n) := ⊥
  let : DiscreteTopology (R ⧸ I ^ n) := ⟨rfl⟩
  exact continuous_of_discreteTopology.comp (continuous_toZModPow n)

/-- The continuous character taking the additive generator to q. -/
def adicCharacter : Multiplicative ℤ_[p] →ₜ* R where
  toFun x := adicPower hp hq x.toAdd
  map_one' := by simpa using adicPower_natCast hp hq 0
  map_mul' x y := adicPower_add hp hq x.toAdd y.toAdd
  continuous_toFun := (continuous_adicPower hp hq ht).comp continuous_toAdd

theorem adicCharacter_natCast (n : ℕ) :
    adicCharacter hp hq ht (ofAdd (n : ℤ_[p])) = q ^ n :=
  adicPower_natCast hp hq n

theorem adicCharacter_one :
    adicCharacter hp hq ht (ofAdd (1 : ℤ_[p])) = q := by
  simpa using adicCharacter_natCast hp hq ht 1

theorem adicCharacter_intCast (u : Rˣ) (hu : (u : R) = q) (n : ℤ) :
    adicCharacter hp hq ht (ofAdd (n : ℤ_[p])) = (↑(u ^ n) : R) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [Int.cast_natCast, adicCharacter_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hu]
  · rw [Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast]
    apply (u ^ m).isUnit.mul_right_inj.mp
    rw [Units.mul_inv, Units.val_pow_eq_pow_val, hu, ← adicCharacter_natCast hp hq ht, ← map_mul]
    simp

end PadicInt
