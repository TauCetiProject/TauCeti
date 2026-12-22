/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.GroupTheory.Sylow
import TauCeti.LinearAlgebra.End.PrimePowOrder
import TauCeti.RepresentationTheory.Character.CardDvd
import TauCeti.RepresentationTheory.OfGL

/-!
# Minkowski's bound for finite groups of rational matrices

Minkowski's bound in dimension `n` is the integer

`M(n) = ∏_p p ^ (∑_k ⌊n / (p ^ k * (p - 1))⌋)`,

the product being over the primes `p`, of which only those with `p ≤ n + 1` contribute. This file
defines it (`TauCeti.minkowskiBound`) and proves Minkowski's theorem: the order of every finite
subgroup of `GL_n(ℚ)` divides `M(n)` (`Subgroup.card_dvd_minkowskiBound`). The first values are
`M(0) = 1`, `M(1) = 2`, `M(2) = 24`, `M(3) = 48` and `M(4) = 5760`.

The proof is Schur's. By Sylow's theorem it is enough to treat a `p`-group `P` acting faithfully
on a rational vector space of dimension `n`. With `m = ⌊n / (p - 1)⌋`, the character of `P` takes
its values away from the identity among the integers `n - p * y` with `1 ≤ y ≤ m`, so the order of
`P` divides `∏_{y ≤ m} p * y = p ^ m * m!`, and Legendre's formula identifies the exponent of `p`.

## References

* H. Minkowski, *Zur Theorie der positiven quadratischen Formen*, J. reine angew. Math. 101
  (1887), 196–202.
* I. Schur, *Über eine Klasse von endlichen Gruppen linearer Substitutionen*, Sitzungsber. Preuss.
  Akad. Wiss. (1905), 77–91.
* J.-P. Serre, *Bounds for the orders of the finite subgroups of G(k)*, arXiv:1011.0346, §1.1 and
  §2.
-/

public section

open Module
open scoped MatrixGroups Nat

namespace TauCeti

/-- **Minkowski's bound** `M(n) = ∏_p p ^ (∑_k ⌊n / (p ^ k * (p - 1))⌋)`, the product being over
the primes `p ≤ n + 1`; the exponent of every other prime would be `0`. -/
def minkowskiBound (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 2)).filter Nat.Prime,
    p ^ (∑ k ∈ Finset.range (n + 1), n / (p ^ k * (p - 1)))

theorem minkowskiBound_def (n : ℕ) :
    minkowskiBound n = ∏ p ∈ (Finset.range (n + 2)).filter Nat.Prime,
      p ^ (∑ k ∈ Finset.range (n + 1), n / (p ^ k * (p - 1))) :=
  (rfl)

theorem minkowskiBound_pos (n : ℕ) : 0 < minkowskiBound n :=
  Finset.prod_pos fun _ hp ↦ pow_pos (Finset.mem_filter.1 hp).2.pos _

/-- The exponent of any prime `p`, whether or not `p ≤ n + 1`, in Minkowski's bound. -/
theorem factorization_minkowskiBound (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (minkowskiBound n).factorization p =
      ∑ k ∈ Finset.range (n + 1), n / (p ^ k * (p - 1)) := by
  rw [minkowskiBound_def, Nat.factorization_prod_apply fun q hq ↦
    pow_ne_zero _ (Finset.mem_filter.1 hq).2.ne_zero, Finset.sum_eq_single p]
  · simp [hp.factorization_pow]
  · intro q hq hqp
    simp [(Finset.mem_filter.1 hq).2.factorization_pow, hqp]
  · intro hpn
    have hn : n < p - 1 := by
      simp only [Finset.mem_filter, Finset.mem_range, hp, and_true, not_lt] at hpn
      omega
    rw [Finset.sum_eq_zero fun k _ ↦ Nat.div_eq_of_lt
      (hn.trans_le (Nat.le_mul_of_pos_left _ (pow_pos hp.pos k)))]
    simp

@[simp]
theorem minkowskiBound_zero : minkowskiBound 0 = 1 := by decide

@[simp]
theorem minkowskiBound_one : minkowskiBound 1 = 2 := by decide

theorem minkowskiBound_two : minkowskiBound 2 = 24 := by decide

theorem minkowskiBound_three : minkowskiBound 3 = 48 := by decide

theorem minkowskiBound_four : minkowskiBound 4 = 5760 := by decide

/-- The exponent of `p` in `p ^ m * m!`, for `m = ⌊n / (p - 1)⌋`, is the exponent of `p` in
Minkowski's bound. -/
private theorem factorization_prime_pow_mul_factorial (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (p ^ (n / (p - 1)) * (n / (p - 1))!).factorization p =
      (minkowskiBound n).factorization p := by
  have hlog : Nat.log p (n / (p - 1)) < n + 1 :=
    Nat.lt_succ_of_le ((Nat.log_le_self _ _).trans (Nat.div_le_self _ _))
  rw [factorization_minkowskiBound n hp, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
    (Nat.factorial_ne_zero _), add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_factorial hp hlog, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot n.succ_pos]
  simp [Nat.div_div_eq_div_mul, mul_comm]

end TauCeti

namespace Representation

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- **Schur's bound for rational `p`-groups**: the order of a finite `p`-group with a faithful
rational representation of dimension `n` divides `p ^ m * m!`, where `m = ⌊n / (p - 1)⌋`. -/
theorem card_dvd_prime_pow_mul_factorial {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (ρ : Representation ℚ G V) (hρ : Function.Injective ρ) :
    Nat.card G ∣ p ^ (finrank ℚ V / (p - 1)) * (finrank ℚ V / (p - 1))! := by
  have hinj : Function.Injective fun i : ℕ ↦ (finrank ℚ V : ℤ) - p * (i + 1) := fun i j h ↦ by
    have : (p : ℤ) * i = p * j := by linear_combination -h
    exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) this
  have h := ρ.card_dvd_prod_finrank_sub
    ((Finset.range (finrank ℚ V / (p - 1))).map ⟨_, hinj⟩) fun g hg ↦ by
      obtain ⟨k, hk⟩ := hG g
      obtain ⟨y, hy, htr, hy0⟩ := Module.End.exists_trace_eq_finrank_sub_prime_mul hp
        (f := ρ g) (k := k) (by rw [← map_pow, hk, map_one])
      have hy1 : y ≠ 0 := fun h0 ↦ hg (hρ (by rw [hy0.1 h0, map_one]))
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy1
      refine ⟨_, Finset.mem_map_of_mem _ (Finset.mem_range.2 (Nat.lt_of_succ_le
        ((Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.one_lt)).2 hy))), ?_⟩
      rw [character, htr]
      simp
  rw [Finset.prod_map] at h
  simp only [Function.Embedding.coeFn_mk, sub_sub_cancel] at h
  rw [← Finset.prod_range_add_one_eq_factorial, Finset.pow_eq_prod_const,
    ← Finset.prod_mul_distrib]
  exact_mod_cast h

/-- **Minkowski's theorem** for representations: the order of a finite group with a faithful
rational representation of dimension `n` divides Minkowski's bound `M(n)`. -/
theorem card_dvd_minkowskiBound (ρ : Representation ℚ G V) (hρ : Function.Injective ρ) :
    Nat.card G ∣ TauCeti.minkowskiBound (finrank ℚ V) := by
  refine (Nat.factorization_prime_le_iff_dvd Nat.card_pos.ne'
    (TauCeti.minkowskiBound_pos _).ne').1 fun p hp ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hP := card_dvd_prime_pow_mul_factorial hp P.isPGroup (ρ.comp (P : Subgroup G).subtype)
    (hρ.comp Subtype.val_injective)
  rw [← TauCeti.factorization_prime_pow_mul_factorial _ hp,
    ← hp.pow_dvd_iff_le_factorization
      (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Nat.factorial_ne_zero _)),
    ← P.card_eq_multiplicity]
  exact hP

end Representation

/-- **Minkowski's theorem**: the order of a finite subgroup of `GL_n(ℚ)` divides Minkowski's
bound `M(n) = ∏_p p ^ (∑_k ⌊n / (p ^ k * (p - 1))⌋)`. -/
theorem Subgroup.card_dvd_minkowskiBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (GL ι ℚ)) [Finite H] :
    Nat.card H ∣ TauCeti.minkowskiBound (Fintype.card ι) := by
  have h := (Representation.ofGL H.subtype).card_dvd_minkowskiBound fun g h hgh ↦ by
    simp only [Representation.ofGL_apply] at hgh
    exact Subtype.ext (Units.ext (Matrix.toLin'.injective hgh))
  rwa [finrank_fintype_fun_eq_card] at h
