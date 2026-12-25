/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Data.ZMod.Defs
public import TauCeti.LinearAlgebra.Submodule.Zeta
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.Regular.NatCast
import TauCeti.NumberTheory.QuadraticOrder.CyclicQuotient
import TauCeti.NumberTheory.QuadraticOrder.Reduction
import TauCeti.RingTheory.Ideal.Colon
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Ideals of finite index in a quadratic order and their zeta function

Let `ℤ[ω] = QuadraticAlgebra ℤ a b`, so `ω² = a + b ω`, for arbitrary integers `a` and `b`. The
ideals of `ℤ[ω]` with residue ring `ℤ/N` correspond to the roots of `X² - b X - a` modulo `N`
(`QuadraticAlgebra.zmodRootEquivIdeal`). This file writes every nonzero ideal as an integer
multiple of an ideal of this kind, and deduces a formula for the zeta function
`∑_I [ℤ[ω] : I]^(-s)` over the ideals of finite index.

* **Content.** Let `I` be a nonzero ideal. The second coordinates of its elements form a subgroup
  `m ℤ` of `ℤ`. If `x ∈ I`, then `m` divides the second coordinates `x.im` of `x` and
  `x.re + b x.im` of `ω x`, so it divides both coordinates of `x`; in particular `m ≠ 0`. Hence
  `I = m I₀`, where the ideal `I₀` contains an element with second coordinate `1`. Modulo `I₀`
  the generator `ω` is then congruent to an integer, so the residue ring of `I₀` is `ℤ/N` for
  some `N`. The integer `m ≥ 1` and the ideal `I₀` are unique.
* **Index.** `[ℤ[ω] : m I₀] = m² [ℤ[ω] : I₀]`, which is `m² N` for `I₀` as above.
* **Zeta function.** Let `r(n)` be the number of roots of `X² - b X - a` in `ℤ/n`. Summing over
  the ideals of finite index `m I₀`, with `m ≥ 1` and `N ≥ 1`, gives
  `∑_I [ℤ[ω] : I]^(-s) = ζ(2 s) ∑_{n ≥ 1} r(n) n^(-s)`. This is an identity in `[0, ∞]`, so there
  is no condition on `s`.

Nothing is assumed about the discriminant `D = b² + 4 a`: the order `ℤ[ω]` need not be maximal, and
it may have zero divisors. Since `(2 u - b)² - D = 4 (u² - b u - a)`, the number `r(n)` is also the
number of classes `β` modulo `2 n` with `β² ≡ D (mod 4 n)`. For the ring of integers of a number
field and `s ≥ 2`, the left side is the Dedekind zeta function
(`TauCeti.submoduleZeta_eq_ofReal_dedekindZeta_re`); the zeta function of an order depends only on
the order up to ring isomorphism (`RingEquiv.submoduleZeta_self_eq`).

## Main results

* `QuadraticAlgebra.existsUnique_span_natCast_mul_eq`: a nonzero ideal is `m I₀` for a unique
  `m ≥ 1` and a unique ideal `I₀` with residue ring `ℤ/N` for some `N`.
* `QuadraticAlgebra.cardQuot_span_natCast_mul`: `[ℤ[ω] : m I] = m² [ℤ[ω] : I]`, which is `m² N` when
  the residue ring of `I` is `ℤ/N`
  (`QuadraticAlgebra.cardQuot_span_natCast_mul_of_quotient_ringEquiv_zmod`).
* `QuadraticAlgebra.submoduleZeta_eq_tsum_mul_tsum_card_root`:
  `∑_I [ℤ[ω] : I]^(-s) = ζ(2 s) ∑_{n ≥ 1} r(n) n^(-s)` in `[0, ∞]`.

## References

* H. Cohen, *A Course in Computational Algebraic Number Theory*, GTM 138, §5.2, for the ideals of
  a quadratic order.
* D. Zagier, *Modular forms whose Fourier coefficients involve zeta-functions of quadratic
  fields*, in *Modular functions of one variable VI*, Lecture Notes in Mathematics 627, Springer,
  1977, 105–169, for the series `ζ(2 s) ∑ r(n) n^(-s)`.
-/

public section

open scoped ENNReal

namespace QuadraticAlgebra

variable {a b : ℤ}

/-- **The index of `m I` is `m²` times the index of `I`**, for every ideal `I` of `ℤ[ω]` and every
natural number `m`. Both sides are `0` when `m = 0` or `I` has infinite index. -/
@[simp]
theorem cardQuot_span_natCast_mul (m : ℕ) (I : Ideal (QuadraticAlgebra ℤ a b)) :
    (Ideal.span {(m : QuadraticAlgebra ℤ a b)} * I).cardQuot = m ^ 2 * I.cardQuot := by
  have : HasUniqueDiv (QuadraticAlgebra ℤ a b) := .of_isTorsionFree ℤ _
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply,
      Ideal.natCard_quotient_span_singleton_mul_ideal I (TauCeti.natCast_mem_nonZeroDivisors hm),
      card_quotient_span_natCast]

/-- **The index of `m I` is `m² N`** if the residue ring of `I` is `ℤ/N`. -/
theorem cardQuot_span_natCast_mul_of_quotient_ringEquiv_zmod (m : ℕ) {N : ℕ}
    {I : Ideal (QuadraticAlgebra ℤ a b)} (e : QuadraticAlgebra ℤ a b ⧸ I ≃+* ZMod N) :
    (Ideal.span {(m : QuadraticAlgebra ℤ a b)} * I).cardQuot = m ^ 2 * N := by
  rw [cardQuot_span_natCast_mul, Submodule.cardQuot_apply, Nat.card_congr e.toEquiv, Nat.card_zmod]

/-- The second coordinates of the elements of an ideal `I` of `ℤ[ω]` are the multiples of one of
them, `m`, and `m` divides both coordinates of every element of `I`. -/
private theorem exists_im_eq_natCast_and_le_span (I : Ideal (QuadraticAlgebra ℤ a b)) :
    ∃ m : ℕ, (∃ y ∈ I, y.im = m) ∧ I ≤ Ideal.span {(m : QuadraticAlgebra ℤ a b)} := by
  let J : Ideal ℤ := (I.restrictScalars ℤ).map (imₗ a b)
  have hJ (k : ℤ) : (Ideal.absNorm J : ℤ) ∣ k ↔ ∃ x ∈ I, x.im = k := by
    rw [← Ideal.mem_span_singleton, Int.ideal_span_absNorm_eq_self]
    simp [J, Submodule.mem_map]
  refine ⟨Ideal.absNorm J, (hJ _).mp dvd_rfl, fun x hx ↦ mem_span_natCast_iff.mpr ?_⟩
  -- The second coordinate of `ω x` is `x.re + b x.im`.
  have him := (hJ _).mpr ⟨x, hx, rfl⟩
  have hre := (hJ _).mpr ⟨ω * x, I.mul_mem_left _ hx, rfl⟩
  rw [im_mul, re_omega, im_omega, zero_mul, zero_add, one_mul, mul_one] at hre
  exact ⟨(dvd_add_left (him.mul_left b)).mp hre, him⟩

/-- Existence in `existsUnique_span_natCast_mul_eq`. -/
private theorem exists_span_natCast_mul_eq {I : Ideal (QuadraticAlgebra ℤ a b)} (hI : I ≠ ⊥) :
    ∃ (m : ℕ+) (I₀ : Ideal (QuadraticAlgebra ℤ a b)), (∃ y ∈ I₀, y.im = 1) ∧
      Ideal.span {((m : ℕ) : QuadraticAlgebra ℤ a b)} * I₀ = I := by
  obtain ⟨m, ⟨y, hy, hym⟩, hIm⟩ := exists_im_eq_natCast_and_le_span I
  have hm : m ≠ 0 := by
    rintro rfl
    exact hI (by simpa using hIm)
  -- `I₀` is the colon ideal `(I : m)`
  have h := (Ideal.inf_span_singleton_eq_span_singleton_mul_colon I
    (m : QuadraticAlgebra ℤ a b)).symm.trans (inf_eq_left.mpr hIm)
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.mp (h ▸ hy)
  exact ⟨⟨m, hm.pos⟩, _, ⟨z, hz, by simpa [hm] using hym⟩, h⟩

/-- If `m I ⊆ n J` and `I` contains an element with second coordinate `1`, then `n ∣ m`. -/
private theorem dvd_of_span_natCast_mul_le {m n : ℕ} {I J : Ideal (QuadraticAlgebra ℤ a b)}
    (hI : ∃ y ∈ I, y.im = 1) (h : Ideal.span {(m : QuadraticAlgebra ℤ a b)} * I ≤
      Ideal.span {(n : QuadraticAlgebra ℤ a b)} * J) : n ∣ m := by
  obtain ⟨y, hy, hy1⟩ := hI
  have hmem := Ideal.mul_le_left (h (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hy))
  simpa [hy1, Int.natCast_dvd_natCast] using (mem_span_natCast_iff.mp hmem).2

/-- **Every nonzero ideal of `ℤ[ω]` is a positive integer times an ideal with cyclic residue
ring**, in exactly one way: `I = m I₀` for a unique integer `m ≥ 1` and a unique ideal `I₀` whose
residue ring is `ℤ/N` for some `N`. By `cardQuot_span_natCast_mul_of_quotient_ringEquiv_zmod` the
index of `I` is `m² N`, so `I` has finite index exactly when `N ≥ 1`. -/
theorem existsUnique_span_natCast_mul_eq {I : Ideal (QuadraticAlgebra ℤ a b)} (hI : I ≠ ⊥) :
    ∃! p : ℕ+ × Ideal (QuadraticAlgebra ℤ a b),
      (∃ N : ℕ, Nonempty (QuadraticAlgebra ℤ a b ⧸ p.2 ≃+* ZMod N)) ∧
        Ideal.span {((p.1 : ℕ) : QuadraticAlgebra ℤ a b)} * p.2 = I := by
  simp only [exists_nonempty_quotient_ringEquiv_zmod_iff_exists_im_eq_one]
  obtain ⟨m, I₀, hI₀, rfl⟩ := exists_span_natCast_mul_eq hI
  refine ⟨(m, I₀), ⟨hI₀, rfl⟩, ?_⟩
  rintro ⟨n, J₀⟩ ⟨hJ₀, h⟩
  obtain rfl : n = m := PNat.eq <| Nat.dvd_antisymm (dvd_of_span_natCast_mul_le hI₀ h.ge)
    (dvd_of_span_natCast_mul_le hJ₀ h.le)
  have : HasUniqueDiv (QuadraticAlgebra ℤ a b) := .of_isTorsionFree ℤ _
  have hn : IsSMulRegular (QuadraticAlgebra ℤ a b) ((n : ℕ) : QuadraticAlgebra ℤ a b) :=
    (TauCeti.isRegular_natCast_of_ne_zero n.ne_zero).left.isSMulRegular
  exact congrArg (Prod.mk n) (hn.span_singleton_mul_right_inj.mp h)

/-- The ideal `m I`, which has finite index, for a positive integer `m` and an ideal `I` with
residue ring `ℤ/n`, `n ≥ 1`. -/
private def mulCyclic (p : ℕ+ × Σ n : ℕ+, {I : Ideal (QuadraticAlgebra ℤ a b) //
      Nonempty (QuadraticAlgebra ℤ a b ⧸ I ≃+* ZMod n)}) :
    {I : Ideal (QuadraticAlgebra ℤ a b) // I.cardQuot ≠ 0} :=
  ⟨Ideal.span {((p.1 : ℕ) : QuadraticAlgebra ℤ a b)} * p.2.2, by
    rw [cardQuot_span_natCast_mul_of_quotient_ringEquiv_zmod _ p.2.2.property.some]
    positivity⟩

/-- Every ideal of finite index is `m I` for a unique `m ≥ 1` and a unique ideal `I` with residue
ring `ℤ/n`, `n ≥ 1`. -/
private theorem bijective_mulCyclic : Function.Bijective (mulCyclic (a := a) (b := b)) := by
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨I, hI⟩
  obtain ⟨⟨m, I₀⟩, ⟨⟨n, hn⟩, rfl⟩, huniq⟩ := existsUnique_span_natCast_mul_eq (I := I) (by
    rintro rfl
    simp at hI)
  have hn0 : 0 < n := Nat.pos_of_ne_zero <| right_ne_zero_of_mul <| by
    rwa [cardQuot_span_natCast_mul_of_quotient_ringEquiv_zmod _ hn.some] at hI
  refine ⟨(m, ⟨⟨n, hn0⟩, I₀, hn⟩), rfl, ?_⟩
  rintro ⟨m', n', J, hJ⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (huniq (m', J) ⟨⟨n', hJ⟩, congrArg Subtype.val h⟩)
  obtain rfl : n' = ⟨n, hn0⟩ := PNat.eq <| by
    simpa using Nat.card_congr (hJ.some.symm.trans hn.some).toEquiv
  rfl

/-- **The zeta function of a quadratic order.** Summed over the ideals `I` of finite index of
`ℤ[ω]`, where `ω² = a + b ω`,
`∑_I [ℤ[ω] : I]^(-s) = (∑_{m ≥ 1} m^(-2 s)) (∑_{n ≥ 1} r(n) n^(-s))`, where `r(n)` is the number of
roots of `X² - b X - a` in `ℤ/n`. The identity holds in `[0, ∞]` for all integers `a`, `b` and
every natural number `s`. -/
theorem submoduleZeta_eq_tsum_mul_tsum_card_root (a b : ℤ) (s : ℕ) :
    Module.submoduleZeta (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℤ a b) s =
      (∑' m : ℕ+, ((m : ℕ) : ℝ≥0∞)⁻¹ ^ (2 * s)) *
        ∑' n : ℕ+, (Nat.card {u : ZMod n // u * u = a • 1 + b • u} : ℝ≥0∞) *
          ((n : ℕ) : ℝ≥0∞)⁻¹ ^ s := by
  have hterm (m n : ℕ+) (I : {I : Ideal (QuadraticAlgebra ℤ a b) //
      Nonempty (QuadraticAlgebra ℤ a b ⧸ I ≃+* ZMod n)}) :
      ((mulCyclic (m, ⟨n, I⟩)).val.cardQuot : ℝ≥0∞)⁻¹ ^ s =
        ((m : ℕ) : ℝ≥0∞)⁻¹ ^ (2 * s) * ((n : ℕ) : ℝ≥0∞)⁻¹ ^ s := by
    rw [mulCyclic, cardQuot_span_natCast_mul_of_quotient_ringEquiv_zmod _ I.property.some,
      Nat.cast_mul, Nat.cast_pow, ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _))
      (.inr (by simp)), mul_pow, ENNReal.inv_pow, ← pow_mul]
  rw [Module.submoduleZeta_def, ← (Equiv.ofBijective _ bijective_mulCyclic).tsum_eq, tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun m ↦ ?_
  rw [tsum_sigma', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  -- The ideals with residue ring `ℤ/n` contribute equal terms, one for each root modulo `n`.
  simp only [Equiv.ofBijective_apply]
  rw [tsum_congr (hterm m n), ENNReal.tsum_const, ← ENat.card_congr zmodRootEquivIdeal,
    ENat.card_eq_coe_natCard, ENat.toENNReal_coe, mul_left_comm]

end QuadraticAlgebra
