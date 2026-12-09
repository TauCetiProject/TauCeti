/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.DirichletCharacter.FrobeniusCoset
public import TauCeti.NumberTheory.NumberField.Cyclotomic.ShortOrbit
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Data.ZMod.DyadicOrder
import TauCeti.Data.ZMod.ExactDivisor
import TauCeti.Data.ZMod.Units
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Uniform transfer for the short Frobenius orbit budget

Choose the dyadic order cutoff from `x ^ α`. A finite logarithmic reciprocal sum bound
at that cutoff gives a `1 / x` budget uniformly in the host, prime cutoff and discarded
set. This is the scale comparison in the short-orbit part of Levent Alpöge's
`Formalism.RankGapBounds.WeightedMeanData.Data.LoP` in [`MeanBoundSecondForm.lean`][alpoege].

For signed Artin orders on a host containing the real cyclotomic subfield of level
`2 ^ (n + 2)`, the finite bound holds by
`TauCeti.IsCyclotomicExtension.Rat.sum_log_div_le_of_not_two_pow_dvd_orderOf_cyclotomicArtin`,
so the `1 / x` budget needs no further input
(`eventually_sum_log_div_le_one_div_of_short_orbit_cyclotomicArtin`).

The same holds for the signed Frobenius `f (-1) * g p` of a homomorphism `f` from the units
modulo `N` whose kernel reduces into the signs modulo `2 ^ (n + 2)`, with `g p` in the Frobenius
coset of an unramified prime `p`: such a `p` is odd, and `f (-1) * g p` is the image of a lift of
`-p`, so it is the signed Artin class of `p`
(`eventually_sum_log_div_le_one_div_of_short_orbit_frobeniusCoset`). The identification of the
signed Frobenius with the class of `-p` is that of `New.Parameters.q_eq_pow_lcm_of_inert` in
[`src/New/Derivatives/Field/PrimeDecomposition.lean`][community], ported to the Frobenius
cosets of `TauCeti.NumberTheory.DirichletCharacter.FrobeniusCoset`.

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/RankGapBounds/MeanBoundSecondForm.lean
[community]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/New/Derivatives/Field/PrimeDecomposition.lean
-/

public section

open Filter Finset Real IntermediateField

universe u

namespace TauCeti

-- Use one order cutoff for both types of discarded primes.
private theorem not_dvd_of_short_or_odd {r : ℕ} {x α : ℝ} (hx : 1 ≤ x)
    (h : (0 < r ∧ (r : ℝ) ≤ x ^ α) ∨ Odd r) :
    ¬ 2 ^ (Nat.log 2 ⌊x ^ max α 0⌋₊ + 1) ∣ r := by
  intro hd
  rcases h with ⟨hr, hshort⟩ | hodd
  · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x ^ max α 0⌋₊
    have hle := Nat.le_floor (hshort.trans (rpow_le_rpow_of_exponent_le hx (le_max_left α 0)))
    exact (hle.trans_lt hlt).not_ge (Nat.le_of_dvd hr hd)
  · exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr
      ((pow_dvd_pow 2 (Nat.le_add_left 1 _)).trans hd)) hodd

/-- A finite `log X * (1 + log X) / 2 ^ (n - j)` weight bound for orders not divisible by
`2 ^ (j + 1)` gives a uniform `1 / x` budget for short or odd orders. The function `r`
gives the orbit lengths (for instance, signed Artin orders). Each index `p ≥ 2` is at most
`X` and has `r p` either positive and at most `x ^ α`, or odd. The threshold is independent
of the layer, cutoff, order function, and discarded set. Indices `0` and `1` are unrestricted. -/
theorem eventually_sum_log_div_le_one_div_of_short_orbit_bound (A α δ : ℝ)
    (hsmall : max α 0 + 2 * max δ 0 < 1) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {n : ℕ}, x ^ 2 ≤ (2 : ℝ) ^ n → ∀ {X : ℝ}, log (2 * X) ≤ A * x ^ δ →
        ∀ {P : Finset ℕ} {r : ℕ → ℕ},
        (∀ p ∈ P, 2 ≤ p → (p : ℝ) ≤ X ∧ ((0 < r p ∧ (r p : ℝ) ≤ x ^ α) ∨ Odd (r p))) →
        (∀ j ≤ n, 2 ≤ X → (∀ p ∈ P, 2 ≤ p → ¬ 2 ^ (j + 1) ∣ r p) →
          ∑ p ∈ P, log p / (p : ℝ) ≤ log X * (1 + log X) / (2 : ℝ) ^ (n - j)) →
        ∑ p ∈ P, log p / (p : ℝ) ≤ 1 / x := by
  set C := max A 0
  set a := max α 0
  set d := max δ 0
  have ha₀ : 0 ≤ a := le_max_right α 0
  have hd₀ : 0 ≤ d := le_max_right δ 0
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_const_mul_rpow_le_rpow hsmall
    (C * (1 + C))] with x hx hbudget
  intro n hn X hX P r hP hfinite
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  by_cases hXlt : X < 2
  · have hzero : (∑ p ∈ P, log p / (p : ℝ)) = 0 := sum_eq_zero fun p hp ↦ by
      have hp₂ : ¬ 2 ≤ p := fun hp₂ ↦ hXlt.not_ge ((Nat.cast_le.mpr hp₂).trans (hP p hp hp₂).1)
      have hp' : p = 0 ∨ p = 1 := by omega
      rcases hp' with rfl | rfl <;> simp
    rw [hzero]
    positivity
  let j := Nat.log 2 ⌊x ^ a⌋₊
  have hfloor : 1 ≤ ⌊x ^ a⌋₊ := Nat.le_floor (by
    simpa only [Nat.cast_one] using one_le_rpow hx ha₀)
  have hj' : (2 : ℝ) ^ j ≤ (⌊x ^ a⌋₊ : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hfloor)
  have hj : (2 : ℝ) ^ j ≤ x ^ a := hj'.trans (Nat.floor_le (by positivity))
  have hjn : j ≤ n := by
    have ha₂ : x ^ a ≤ x ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le hx (by linarith)
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      (hj.trans (ha₂.trans (by simpa only [rpow_two] using hn)))
  have hX₂ : (2 : ℝ) ≤ X := le_of_not_gt hXlt
  have hlog₀ := log_nonneg (by linarith : 1 ≤ X)
  have hlog : log X ≤ C * x ^ d := calc
    _ ≤ log (2 * X) := log_le_log (by linarith) (by linarith)
    _ ≤ A * x ^ δ := hX
    _ ≤ C * x ^ δ := mul_le_mul_of_nonneg_right (le_max_left A 0) (by positivity)
    _ ≤ _ := by gcongr; exact le_max_left δ 0
  have hsum := hfinite j hjn hX₂ fun p hp hp₂ ↦ not_dvd_of_short_or_odd hx (hP p hp hp₂).2
  have hdx : 1 ≤ x ^ d := one_le_rpow hx hd₀
  calc
    _ ≤ log X * (1 + log X) / (2 : ℝ) ^ (n - j) := hsum
    -- Dividing by `2 ^ (n - j)` is multiplying by `2 ^ j / 2 ^ n`.
    _ = log X * (1 + log X) * (2 : ℝ) ^ j / (2 : ℝ) ^ n := by
      rw [pow_sub₀ _ two_ne_zero hjn]
      field_simp
    _ ≤ (C * x ^ d) * ((1 + C) * x ^ d) * x ^ a / x ^ 2 := by
      gcongr
      linarith only [hlog, hlog₀, hdx]
    _ = C * (1 + C) * x ^ (a + 2 * d) / x ^ 2 := by
      rw [two_mul, rpow_add hx₀, rpow_add hx₀]
      ring
    _ ≤ x ^ (1 : ℝ) / x ^ 2 := div_le_div_of_nonneg_right hbudget (sq_nonneg _)
    _ = 1 / x := by rw [rpow_one]; field_simp

/-- The discarded short or odd signed Artin orbits have total `log p / p` weight at most `1 / x`.
Let the exponents satisfy `max α 0 + 2 * max δ 0 < 1`. For all large `x`, take a layer `n` with
`x ^ 2 ≤ 2 ^ n` and a cutoff `X` with `log (2 * X) ≤ A * x ^ δ`. Let the host `E` contain the real
cyclotomic subfield of level `2 ^ (n + 2)`, and let each index `p ≥ 2` be at most `X`, coprime to
`N`, and have signed Artin order on `E` either at most `x ^ α`, or odd. The threshold is
independent of the layer, cutoff, host, and discarded set. -/
theorem eventually_sum_log_div_le_one_div_of_short_orbit_cyclotomicArtin (A α δ : ℝ)
    (hsmall : max α 0 + 2 * max δ 0 < 1) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {n : ℕ}, x ^ 2 ≤ (2 : ℝ) ^ n → ∀ {X : ℝ}, log (2 * X) ≤ A * x ^ δ →
        ∀ {N : ℕ} [NeZero N] {L : Type u} [Field L] [NumberField L]
          [_root_.IsCyclotomicExtension {N} ℚ L] (h : 2 ^ (n + 2) ∣ N) (E : IntermediateField ℚ L),
        IsCyclotomicExtension.Rat.realCyclotomicSubfield h ≤ E → ∀ {P : Finset ℕ},
        (∀ p ∈ P, 2 ≤ p → (p : ℝ) ≤ X ∧ ∃ hp : p.Coprime N,
          (orderOf (E.cyclotomicArtin N (-ZMod.unitOfCoprime p hp)) : ℝ) ≤ x ^ α ∨
          Odd (orderOf (E.cyclotomicArtin N (-ZMod.unitOfCoprime p hp)))) →
        ∑ p ∈ P, log p / (p : ℝ) ≤ 1 / x := by
  filter_upwards [eventually_sum_log_div_le_one_div_of_short_orbit_bound A α δ hsmall]
    with x hx
  intro n hn X hX N _ L _ _ _ h E hE P hP
  classical
  -- The order function is irrelevant off the coprime indices, which the hypotheses exclude.
  let r (p : ℕ) : ℕ :=
    if hp : p.Coprime N then orderOf (E.cyclotomicArtin N (-ZMod.unitOfCoprime p hp)) else 0
  have hr (p : ℕ) (hp : p.Coprime N) :
      r p = orderOf (E.cyclotomicArtin N (-ZMod.unitOfCoprime p hp)) :=
    dite_eq_left hp
  refine hx hn hX (r := r) (fun p hp hp₂ ↦ ?_) fun j hj hX₂ hdvd ↦ ?_
  · obtain ⟨hpX, hcop, hord⟩ := hP p hp hp₂
    rw [hr p hcop]
    exact ⟨hpX, hord.imp_left (⟨orderOf_pos _, ·⟩)⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [Nat.add_sub_cancel]
    refine IsCyclotomicExtension.Rat.sum_log_div_le_of_not_two_pow_dvd_orderOf_cyclotomicArtin
      h E hE (by linarith) fun p hp hp₂ ↦ ?_
    obtain ⟨hpX, hcop, -⟩ := hP p hp hp₂
    have hd := hdvd p hp hp₂
    rw [hr p hcop] at hd
    exact ⟨hpX, hcop, hd⟩

end TauCeti

namespace MonoidHom

variable {N n : ℕ} [NeZero N] {G : Type*} [Group G] {f : (ZMod N)ˣ →* G}

/-- If the kernel of `f` reduces into the signs modulo `2 ^ (n + 2)` with `n ≠ 0`, then the
prime `2` is ramified for `f`: its inertia image is nontrivial. -/
theorem cyclotomicInertia_two_ne_bot_of_ker_le (h : 2 ^ (n + 2) ∣ N) (hn : n ≠ 0)
    (hf : f.ker ≤ (Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 2)))ˣ)).comap (ZMod.unitsMap h)) :
    f.cyclotomicInertia 2 ≠ ⊥ := by
  -- A unit that is `5` modulo `2 ^ (n + 2)` and `1` modulo the odd part of `N` lies in the inertia.
  have : Subsingleton (ZMod (ordCompl[2] (2 ^ (n + 2)))) := by
    rw [Nat.ordCompl_self_pow Nat.prime_two]
    infer_instance
  obtain ⟨w, hw, hw'⟩ := (ZMod.exists_unitsMap_eq_and_eq_ordCompl_iff h 2 ZMod.unitFive 1).mpr
    (Subsingleton.elim _ _)
  intro hbot
  have hin : f w ∈ f.cyclotomicInertia 2 := (mem_cyclotomicInertia_iff f).mpr ⟨w, hw', rfl⟩
  rw [hbot, Subgroup.mem_bot] at hin
  have hsign : ZMod.unitFive ∈ Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 2)))ˣ) := by
    rw [← hw, ← Subgroup.mem_comap]
    exact hf hin
  have hfive := Subgroup.disjoint_def.mp (ZMod.disjoint_zpowers_unitFive_neg_one _)
    (Subgroup.mem_zpowers _) hsign
  have hord := ZMod.orderOf_unitFive (n + 2)
  rw [hfive, orderOf_one, Nat.add_sub_cancel] at hord
  exact hn (Nat.pow_eq_one.mp hord.symm |>.resolve_left (by decide))

/-- Let the kernel of `f` reduce into the signs modulo `2 ^ (n + k + 2)`, and let `g` lie in the
Frobenius coset of an odd prime `p`. If the signed Frobenius `f (-1) * g` has order not divisible by
`2 ^ (k + 1)`, then `p ≡ ±1` modulo `2 ^ (n + 2)`. -/
theorem natCast_eq_one_or_neg_one_of_not_two_pow_dvd_orderOf_neg_one_mul {k p : ℕ}
    (h : 2 ^ (n + k + 2) ∣ N)
    (hf : f.ker ≤ (Subgroup.zpowers (-1 : (ZMod (2 ^ (n + k + 2)))ˣ)).comap (ZMod.unitsMap h))
    (hp : p.Prime) (hp₂ : p ≠ 2) {g : G} (hg : g ∈ f.frobeniusCoset hp 1)
    (hord : ¬ 2 ^ (k + 1) ∣ orderOf (f (-1) * g)) :
    (p : ZMod (2 ^ (n + 2))) = 1 ∨ (p : ZMod (2 ^ (n + 2))) = -1 := by
  obtain ⟨u, hu, rfl⟩ := (mem_frobeniusCoset_iff f hp).mp hg
  rw [pow_one] at hu
  rw [← map_mul, neg_one_mul] at hord
  -- The prime-to-`p` part of `N` keeps the whole dyadic level, where `u` is the class of `p`.
  have hd : 2 ^ (n + 2) ∣ ordCompl[p] N := Nat.dvd_ordCompl_of_dvd_not_dvd
    ((pow_dvd_pow 2 (by omega)).trans h)
    fun hdvd ↦ hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))
  have hs := ZMod.unitsMap_eq_one_or_neg_one_of_not_two_pow_dvd_orderOf h hf hord
  rw [ZMod.unitsMap_neg, ← ZMod.unitsMap_comp hd (Nat.ordCompl_dvd N p), MonoidHom.comp_apply, hu,
    ZMod.unitsMap_unitOfCoprime, Units.ext_iff, Units.ext_iff] at hs
  simpa only [Units.val_neg, ZMod.coe_unitOfCoprime, Units.val_one, neg_eq_iff_eq_neg, neg_neg,
    or_comm] using hs

end MonoidHom

namespace TauCeti

/-- The discarded short or odd signed Frobenius orbits have total `log p / p` weight at most
`1 / x`. Let `max α 0 + 2 * max δ 0 < 1`. For all large `x`, take a layer `n` with
`x ^ 2 ≤ 2 ^ n`, a cutoff `X` with `log (2 * X) ≤ A * x ^ δ`, and a homomorphism `f` from the units
modulo `N` whose kernel reduces into the signs modulo `2 ^ (n + 2)`. Let each `p ∈ P` be a prime
at most `X` with trivial inertia for `f`, and let `g p` lie in its Frobenius coset, with the order
of the signed Frobenius `f (-1) * g p` either at most `x ^ α`, or odd. The threshold is
independent of the layer, cutoff, level, homomorphism, Frobenius choice and discarded set. -/
theorem eventually_sum_log_div_le_one_div_of_short_orbit_frobeniusCoset (A α δ : ℝ)
    (hsmall : max α 0 + 2 * max δ 0 < 1) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {n : ℕ}, x ^ 2 ≤ (2 : ℝ) ^ n → ∀ {X : ℝ}, log (2 * X) ≤ A * x ^ δ →
        ∀ {N : ℕ} [NeZero N] {G : Type u} [Group G] {f : (ZMod N)ˣ →* G}
          (h : 2 ^ (n + 2) ∣ N),
        f.ker ≤ (Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 2)))ˣ)).comap (ZMod.unitsMap h) →
        ∀ {g : ℕ → G} {P : Finset ℕ},
        (∀ p ∈ P, ∃ hp : p.Prime, (p : ℝ) ≤ X ∧ f.cyclotomicInertia p = ⊥ ∧
          g p ∈ f.frobeniusCoset hp 1 ∧
          ((orderOf (f (-1) * g p) : ℝ) ≤ x ^ α ∨ Odd (orderOf (f (-1) * g p)))) →
        ∑ p ∈ P, log p / (p : ℝ) ≤ 1 / x := by
  filter_upwards [eventually_sum_log_div_le_one_div_of_short_orbit_bound A α δ hsmall,
    eventually_ge_atTop (2 : ℝ)] with x hx hx₂
  intro n hn X hX N _ G _ f h hf g P hP
  -- Since `x ≥ 2`, the layer is positive, so `2` is ramified and every `p ∈ P` is odd.
  have hn₀ : n ≠ 0 := by
    rintro rfl
    nlinarith
  have hodd {p : ℕ} (hp : p ∈ P) : p ≠ 2 := by
    rintro rfl
    obtain ⟨-, -, hI, -⟩ := hP 2 hp
    exact f.cyclotomicInertia_two_ne_bot_of_ker_le h hn₀ hf hI
  refine hx hn hX (r := fun p ↦ orderOf (f (-1) * g p)) (fun p hp _ ↦ ?_)
    fun j hj hX₂ hdvd ↦ ?_
  · obtain ⟨hpp, hpX, -, hg, hord⟩ := hP p hp
    obtain ⟨u, -, hu⟩ := (f.mem_frobeniusCoset_iff hpp).mp hg
    have hpos : 0 < orderOf (f (-1) * g p) := by
      rw [← hu, ← map_mul]
      exact (f.isOfFinOrder (isOfFinOrder_of_finite _)).orderOf_pos
    exact ⟨hpX, hord.imp_left (⟨hpos, ·⟩)⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [Nat.add_sub_cancel]
    refine sum_log_div_le_of_natCast_eq_one_or_neg_one_two_pow (by linarith) fun p hp hp₂ ↦ ?_
    obtain ⟨hpp, hpX, -, hg, -⟩ := hP p hp
    exact ⟨hpX, f.natCast_eq_one_or_neg_one_of_not_two_pow_dvd_orderOf_neg_one_mul h hf hpp
      (hodd hp) hg (hdvd p hp hp₂)⟩

end TauCeti
