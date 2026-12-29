/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Ideal.Maps

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Data.Nat.GCD
import Mathlib.Tactic.FieldSimp
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# The order of special linear groups over `ℤ/Nℤ`

The order of `SL₂(ℤ/Nℤ)` is `N³ ∏_{p ∣ N} (1 - 1/p²)`. It is the index of the principal congruence
subgroup `Γ(N)` in `SL₂(ℤ)`, and for `N ≥ 3` twice the index in `PSL₂(ℤ)` of the image of `Γ(N)`,
the order of `SL₂(ℤ/Nℤ)/{±1}`.

The formula comes from two reductions, valid for `SL n` of any size:

* **Prime powers.** The reduction `ℤ/mʳ → ℤ/m` is a surjective local homomorphism with kernel of
  order `m ^ (r - 1)`. Along such a map the orders of `GL n` and of the units are multiplied by
  `|ker| ^ (n²)` and `|ker|`, so that of `SL n = ker det` is multiplied by `|ker| ^ (n² - 1)`.
* **Coprime moduli.** By the Chinese remainder theorem `SL n (ℤ/abℤ) ≃* SL n (ℤ/aℤ) × SL n (ℤ/bℤ)`
  for coprime `a` and `b`.

Combined with `|SL₂(𝔽_p)| = p (p² - 1)` this gives the closed formula, first with denominators
cleared and then as an identity in an arbitrary field. At `N = 0` both sides vanish, since `SL n R`
is infinite for an infinite ring `R` and `n ≥ 2`.

## Main results

* `Matrix.SpecialLinearGroup.instInfinite`: `SL n R` is infinite for infinite `R` and `n ≥ 2`.
* `Matrix.natCard_SL_eq_natCard_ker_pow_mul`: `|SL n R| = |ker f| ^ (n² - 1) · |SL n S|` for a
  surjective local homomorphism `f : R →+* S` out of a finite ring.
* `Matrix.natCard_SL_zmod_pow`: `|SL n (ℤ/mʳ)| = m ^ ((r - 1)(n² - 1)) · |SL n (ℤ/m)|`.
* `Matrix.natCard_SL_zmod_mul`: `|SL n (ℤ/ab)| = |SL n (ℤ/a)| · |SL n (ℤ/b)|` for coprime `a`, `b`.
* `Matrix.natCard_SL_zmod_eq_prod_factorization`: the order of `SL n (ℤ/N)` as a product over the
  prime powers exactly dividing `N`.
* `TauCeti.natCard_SL_fin_two`, `TauCeti.natCard_SL_fin_two_zmod`: `|SL₂(𝔽_q)| = q (q² - 1)`.
* `TauCeti.not_sq_dvd_natCard_SL_fin_two_zmod`: `p²` does not divide `|SL₂(𝔽_p)|`.
* `Subgroup.index_SL_fin_two_of_natCard_eq`: a subgroup of `SL₂(𝔽_q)` of order `q` has index
  `q² - 1`.
* `TauCeti.natCard_SL_fin_two_zmod_prime_pow`: `|SL₂(ℤ/p^kℤ)| = p^(3k - 2) (p² - 1)` for `1 ≤ k`.
* `TauCeti.natCard_SL_fin_two_zmod_eq_mul_prod`: `|SL₂(ℤ/N)| = N³ ∏_{p ∣ N} (1 - 1/p²)`, with
  denominators cleared in `TauCeti.natCard_SL_fin_two_zmod_mul_prod_primeFactors`.
* `TauCeti.dvd_natCard_SL_fin_two_zmod`: `N` divides `|SL₂(ℤ/N)|`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §1.2 (the index of `Γ(N)`).
-/

public section

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- `SL n R` is infinite when `R` is and `n` has two distinct indices `i ≠ j`: the transvections
`1 + c E_{ij}` are pairwise distinct. -/
instance instInfinite {n R : Type*} [Fintype n] [DecidableEq n] [Nontrivial n] [CommRing R]
    [Infinite R] : Infinite (SpecialLinearGroup n R) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  refine Infinite.of_injective
    (fun c : R ↦ ⟨Matrix.transvection i j c, det_transvection_of_ne i j hij c⟩) fun a b h ↦ ?_
  simpa [Matrix.transvection, hij] using congrFun (congrFun (congrArg Subtype.val h) i) j

end Matrix.SpecialLinearGroup

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The order of `SL n` along a surjective local homomorphism.** If `f : R →+* S` is a
surjective homomorphism of commutative rings that reflects units and `R` is finite, then
`|SL n R| = |ker f| ^ (n² - 1) · |SL n S|`. The general linear groups and the unit groups grow by
the factors `|ker f| ^ (n²)` and `|ker f|`, and `SL n` is the kernel of the surjective determinant.
-/
theorem natCard_SL_eq_natCard_ker_pow_mul {R S : Type*} [CommRing R] [CommRing S] [Finite R]
    (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) :
    Nat.card (SpecialLinearGroup n R) =
      Nat.card (RingHom.ker f) ^ (Fintype.card n * Fintype.card n - 1) *
        Nat.card (SpecialLinearGroup n S) := by
  cases isEmpty_or_nonempty n with
  | inl _ =>
    -- Over the empty index type both special linear groups are trivial.
    simp [Nat.card_unique]
  | inr _ =>
    have := Finite.of_surjective f hf
    have hR := card_SL_mul_card_units (n := n) (R := R)
    rw [natCard_GL_eq_natCard_ker_pow_mul f hf, ← card_SL_mul_card_units (n := n) (R := S),
      f.natCard_units_eq_natCard_ker_mul hf] at hR
    have hn : Fintype.card n * Fintype.card n = (Fintype.card n * Fintype.card n - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by simp [Fintype.card_ne_zero]))).symm
    rw [hn, pow_succ] at hR
    refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.card_pos (α := RingHom.ker f))
      (Nat.card_pos (α := Sˣ))) ?_
    rw [hR]
    ring

/-- **The order of `SL n` over `ℤ/mʳ`**: for `r ≠ 0`,
`|SL n (ℤ/mʳ)| = m ^ ((r - 1)(n² - 1)) · |SL n (ℤ/m)|`. At `m = 0` both sides are the order of
`SL n ℤ`, which vanishes when the power of `m` does, as `SL n ℤ` is then infinite. -/
theorem natCard_SL_zmod_pow {m r : ℕ} (hr : r ≠ 0) :
    Nat.card (SpecialLinearGroup n (ZMod (m ^ r))) =
      m ^ ((r - 1) * (Fintype.card n * Fintype.card n - 1)) *
        Nat.card (SpecialLinearGroup n (ZMod m)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_pow hr]
    rcases Nat.eq_zero_or_pos ((r - 1) * (Fintype.card n * Fintype.card n - 1)) with h | h
    · rw [h, pow_zero, one_mul]
    · -- a positive exponent forces two distinct indices, so `SL n ℤ` is infinite
      have hn := Nat.pos_of_ne_zero (right_ne_zero_of_mul h.ne')
      have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp <| by
        by_contra hc
        have := Nat.mul_self_le_mul_self (not_lt.mp hc)
        omega
      rw [zero_pow h.ne', zero_mul, Nat.card_eq_zero_of_infinite]
  have : NeZero m := ⟨hm⟩
  have : NeZero (m ^ r) := ⟨pow_ne_zero _ hm⟩
  have := ZMod.isLocalHom_castHom_pow (n := m) hr
  rw [natCard_SL_eq_natCard_ker_pow_mul _ (ZMod.castHom_surjective (dvd_pow_self m hr)),
    ZMod.natCard_ker_castHom m (pow_sub_one_mul hr m) hm, pow_mul]

/-- **The order of `SL n (ℤ/N)` is multiplicative in `N`**: for coprime `a` and `b`, the Chinese
remainder theorem gives `SL n (ℤ/ab) ≃* SL n (ℤ/a) × SL n (ℤ/b)`. -/
theorem natCard_SL_zmod_mul {a b : ℕ} (hab : a.Coprime b) :
    Nat.card (SpecialLinearGroup n (ZMod (a * b))) =
      Nat.card (SpecialLinearGroup n (ZMod a)) * Nat.card (SpecialLinearGroup n (ZMod b)) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (SpecialLinearGroup.chineseRemainder n hab).toEquiv

/-- **The order of `SL n (ℤ/N)`** as a product over the prime factorization of `N ≠ 0`:
`|SL n (ℤ/N)| = ∏_{pᵏ ∥ N} p ^ ((k - 1)(n² - 1)) · |SL n (𝔽_p)|`. -/
theorem natCard_SL_zmod_eq_prod_factorization {N : ℕ} (hN : N ≠ 0) :
    Nat.card (SpecialLinearGroup n (ZMod N)) = N.factorization.prod fun p k ↦
      p ^ ((k - 1) * (Fintype.card n * Fintype.card n - 1)) *
        Nat.card (SpecialLinearGroup n (ZMod p)) := by
  rw [Nat.multiplicative_factorization (fun N ↦ Nat.card (SpecialLinearGroup n (ZMod N)))
    (fun _ _ ↦ natCard_SL_zmod_mul)
    (Nat.card_eq_one_iff_unique.mpr ⟨⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩, ⟨1⟩⟩) hN]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  exact natCard_SL_zmod_pow (Finsupp.mem_support_iff.mp hp)

end Matrix

namespace TauCeti

/-- **The order of `SL₂` over a field** `𝔽_q` is `q (q² - 1)`. For an infinite field both sides
vanish. -/
theorem natCard_SL_fin_two (F : Type*) [Field F] :
    Nat.card SL(2, F) = Nat.card F * (Nat.card F ^ 2 - 1) := by
  rcases finite_or_infinite F with _ | _
  · have h := Matrix.card_SL_mul_card_units (n := Fin 2) (R := F)
    rw [natCard_GL_fin_two_eq_sq_sub_one_mul, Nat.card_units] at h
    refine Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (Finite.one_lt_card (α := F))) ?_
    rw [h]
    ring
  · simp [Nat.card_eq_zero_of_infinite]

/-- **The order of `SL₂(𝔽_p)`** is `p (p² - 1)`. -/
theorem natCard_SL_fin_two_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card SL(2, ZMod p) = p * (p ^ 2 - 1) := by
  rw [natCard_SL_fin_two, Nat.card_zmod]

/-- `p ^ 2` does not divide `|SL₂(𝔽_p)| = p (p ^ 2 - 1)`. -/
theorem not_sq_dvd_natCard_SL_fin_two_zmod (p : ℕ) [Fact p.Prime] :
    ¬ p ^ 2 ∣ Nat.card SL(2, ZMod p) := by
  have hp : p.Prime := Fact.out
  rw [natCard_SL_fin_two_zmod, pow_two p, Nat.mul_dvd_mul_iff_left hp.pos, ← pow_two]
  exact hp.coprime_iff_not_dvd.1 (Nat.coprime_pow_sub_one hp.ne_zero two_ne_zero)

/-- **The order of `SL₂(ℤ/p^kℤ)`** for a prime `p` and `1 ≤ k` is `p ^ (3 * k - 2) * (p ^ 2 - 1)`.
-/
theorem natCard_SL_fin_two_zmod_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.card SL(2, ZMod (p ^ k)) = p ^ (3 * k - 2) * (p ^ 2 - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Matrix.natCard_SL_zmod_pow (by omega), Fintype.card_fin, natCard_SL_fin_two_zmod,
    ← mul_assoc, ← pow_succ]
  congr 1; exact congrArg (p ^ ·) (by omega)

/-- **The order of `SL₂(ℤ/Nℤ)`** is `N³ ∏_{p ∣ N} (1 - 1/p²)`, here with the denominators
cleared. At `N = 0` both sides vanish, since `SL₂(ℤ)` is infinite. -/
theorem natCard_SL_fin_two_zmod_mul_prod_primeFactors (N : ℕ) :
    Nat.card SL(2, ZMod N) * ∏ p ∈ N.primeFactors, p ^ 2 =
      N ^ 3 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [Nat.card_eq_zero_of_infinite]
  rw [Matrix.natCard_SL_zmod_eq_prod_factorization hN, Finsupp.prod, Nat.support_factorization,
    ← Finset.prod_mul_distrib]
  rw [show N ^ 3 = (N.factorization.prod (· ^ ·)) ^ 3 by
    rw [Nat.prod_factorization_pow_eq_self hN]]
  rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero
    (Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hp))
  rw [natCard_SL_fin_two_zmod, hk, Fintype.card_fin, Nat.add_sub_cancel]
  ring

/-- `N` divides the order of `SL₂(ℤ/Nℤ)`. At `N = 0` that order is `0`, since `SL₂(ℤ)` is infinite.
-/
theorem dvd_natCard_SL_fin_two_zmod (N : ℕ) : N ∣ Nat.card SL(2, ZMod N) := by
  have h := natCard_SL_fin_two_zmod_mul_prod_primeFactors N
  rw [Finset.prod_pow] at h
  -- the product `r` of the primes dividing `N` divides `N`, so `N³` is a multiple of `N r²`
  obtain ⟨m, hm⟩ := pow_dvd_pow_of_dvd (Nat.prod_primeFactors_dvd N) 2
  have hr : 0 < (∏ p ∈ N.primeFactors, p) ^ 2 :=
    pow_pos (Finset.prod_pos fun p hp ↦ Nat.pos_of_mem_primeFactors hp) 2
  refine ⟨m * ∏ p ∈ N.primeFactors, (p ^ 2 - 1), Nat.eq_of_mul_eq_mul_right hr ?_⟩
  rw [h, pow_succ, hm]
  ring

/-- **The order of `SL₂(ℤ/Nℤ)`** is `N³ ∏_{p ∣ N} (1 - 1/p²)`, as an identity in any field `K`. If
`N = 0` in `K`, both sides vanish. -/
theorem natCard_SL_fin_two_zmod_eq_mul_prod {K : Type*} [Field K] (N : ℕ) :
    (Nat.card SL(2, ZMod N) : K) = N ^ 3 * ∏ p ∈ N.primeFactors, (1 - 1 / (p : K) ^ 2) := by
  by_cases hN : (N : K) = 0
  · rw [hN, zero_pow three_ne_zero, zero_mul]
    exact zero_dvd_iff.mp (hN ▸ Nat.cast_dvd_cast (dvd_natCard_SL_fin_two_zmod N))
  have hp₀ {p : ℕ} (hp : p ∈ N.primeFactors) : (p : K) ≠ 0 :=
    ne_zero_of_dvd_ne_zero hN (Nat.cast_dvd_cast (Nat.dvd_of_mem_primeFactors hp))
  have hne : ∏ p ∈ N.primeFactors, (p : K) ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero 2 (hp₀ hp)
  refine mul_right_cancel₀ hne ?_
  have h := congrArg (Nat.cast : ℕ → K) (natCard_SL_fin_two_zmod_mul_prod_primeFactors N)
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow] at h
  rw [h, mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun p hp ↦ ?_)
  have := hp₀ hp
  rw [Nat.cast_pred (pow_pos (Nat.pos_of_mem_primeFactors hp) 2), Nat.cast_pow]
  field_simp

end TauCeti

namespace Subgroup

/-- Every subgroup of `SL₂(𝔽_q)` whose order is `q` has index `q ^ 2 - 1`. -/
theorem index_SL_fin_two_of_natCard_eq {F : Type*} [Field F] [Finite F] (H : Subgroup SL(2, F))
    (hH : Nat.card H = Nat.card F) : H.index = Nat.card F ^ 2 - 1 := by
  have h := H.index_mul_card
  rw [hH, TauCeti.natCard_SL_fin_two] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (by rw [h, mul_comm])

end Subgroup
