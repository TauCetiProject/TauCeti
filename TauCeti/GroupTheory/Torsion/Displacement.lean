/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum

/-!
# Displacement of `p`-power torsion by maps that fix the `p`-torsion

Let `p` be an odd prime and let `σ` be an additive endomorphism of an abelian group `A` that fixes
every `x` with `p • x = 0`. If `P` has `p`-power order and `σ P ≠ P`, then some iterate
`σ ^ p ^ k` moves `P` by an element of order exactly `p`. For a monoid acting on `A` by additive
maps that fix the `p`-torsion, a point of `p`-power order that some element moves is moved by
some element onto a nonzero point of `p`-torsion.

This is the group-theoretic part of Boxall's lemma (Roessler, *Note*, Proposition 3). There `G`
is a Galois group that acts on the `p`-primary torsion points of an abelian variety and fixes the
`p`-torsion points. A torsion point that `G` moves is then moved onto a nonzero `p`-torsion point.
The proof follows the proof in the *Note*: at the last level, expand `σ ^ p = (1 + (σ - 1)) ^ p`.

The statement is false for `p = 2`: on `ZMod 8` with `σ = -1` and `P = 1`, every `σ ^ k P - P` is
`0` or `-2`, and `-2` has order `4`.

## Main results

* `Module.End.pow_nsmul_pow_apply_eq_zero`: an endomorphism that kills the `p`-torsion maps
  each element killed by `p ^ (j + i)`, after `i` applications, to an element killed by `p ^ j`.
* `Module.End.pow_nsmul_pow_apply_sub_eq`: if `p ^ (m + 2)` kills `σ P - P`, then
  `p ^ m • (σ ^ p P - P) = p ^ (m + 1) • (σ P - P)`.
* `Module.End.exists_addOrderOf_pow_pow_apply_sub_eq`: Boxall's lemma for one endomorphism, some
  `σ ^ p ^ k P - P` has order `p`.
* `TauCeti.exists_smul_sub_ne_zero_and_nsmul_eq_zero`: Boxall's lemma for a monoid acting on `A`.

## References

* D. Roessler, *A note on the Manin–Mumford conjecture*, arXiv:math/0409083 (2004),
  Proposition 3 (Boxall), pp. 4–5.
-/
public section

namespace Module.End

variable {R A : Type*}

/-- An `R`-linear endomorphism `f` that kills every `x` with `p • x = 0` sends an element killed by
`p ^ (j + i)`, after `i` applications, to an element killed by `p ^ j`. -/
theorem pow_nsmul_pow_apply_eq_zero [Semiring R] [AddCommMonoid A] [Module R A] {p : ℕ}
    {f : Module.End R A} (hf : ∀ x : A, p • x = 0 → f x = 0) (j : ℕ) {i : ℕ} {y : A}
    (hy : p ^ (j + i) • y = 0) : p ^ j • (f ^ i) y = 0 := by
  induction i generalizing y with
  | zero => simpa using hy
  | succ i ih =>
    rw [pow_succ, mul_apply_eq_comp]
    refine ih ?_
    rw [← map_nsmul]
    exact hf _ (by rwa [smul_smul, ← pow_succ'])

/-- Let `p` be an odd prime and let `f` kill every `x` with `p • x = 0`. If `p ^ (m + 2)` kills
`f y`, then `p ^ m` kills `p.choose i • (f ^ i) y` for every `2 ≤ i ≤ p`. This is the step of
`pow_nsmul_pow_apply_sub_eq` for one binomial term. -/
private theorem pow_nsmul_choose_nsmul_pow_apply_eq_zero [Semiring R] [AddCommMonoid A] [Module R A]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {f : Module.End R A}
    (hf : ∀ x : A, p • x = 0 → f x = 0) {m i : ℕ} (hi : 2 ≤ i) (hip : i ≤ p) {y : A}
    (hy : p ^ (m + 2) • f y = 0) : p ^ m • p.choose i • (f ^ i) y = 0 := by
  have dvd : ∀ {a b : ℕ} {z : A}, a • z = 0 → a ∣ b → b • z = 0 := fun hz hab ↦
    addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_of_nsmul_eq_zero hz).trans hab)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [pow_succ, mul_apply_eq_comp]
  rcases hip.lt_or_eq with hj | hj
  · obtain ⟨c, hc⟩ := hp.out.dvd_choose_self (by omega) hj
    rw [hc, smul_smul]
    exact dvd (pow_nsmul_pow_apply_eq_zero hf (m + 1) (dvd hy (pow_dvd_pow p (by omega))))
      ⟨c, by ring⟩
  · have := hp.out.two_le
    rw [smul_comm, pow_nsmul_pow_apply_eq_zero hf m (dvd hy (pow_dvd_pow p (by omega))),
      smul_zero]

/-- If `σ` fixes every `x` with `p • x = 0` for an odd prime `p`, and `p ^ (m + 2)` kills
`σ P - P`, then `p ^ m • ((σ ^ p) P - P) = p ^ (m + 1) • (σ P - P)`. -/
theorem pow_nsmul_pow_apply_sub_eq [Ring R] [AddCommGroup A] [Module R A] {p : ℕ}
    [hp : Fact p.Prime] (hp2 : p ≠ 2) (σ : Module.End R A) (hσ : ∀ x : A, p • x = 0 → σ x = x)
    {m : ℕ} {P : A} (hP : p ^ (m + 2) • (σ P - P) = 0) :
    p ^ m • ((σ ^ p) P - P) = p ^ (m + 1) • (σ P - P) := by
  have hR : (σ - 1) P = σ P - P := by simp
  have hN : ∀ x : A, p • x = 0 → (σ - 1) x = 0 := fun x hx ↦ by simp [hσ x hx]
  have hS : p ^ m • ∑ i ∈ Finset.Ico 2 (p + 1),
      ((σ - 1) ^ i * 1 ^ (p - i) * (p.choose i : Module.End R A)) P = 0 := by
    rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    simp only [one_pow, mul_one, mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul]
    exact pow_nsmul_choose_nsmul_pow_apply_eq_zero hp2 hN hi.1 (by omega) (by rwa [hR])
  have hsplit (g : ℕ → A) : p ^ m • (∑ i ∈ Finset.range (p + 1), g i - P) =
      p ^ m • (g 0 + g 1 - P) + p ^ m • ∑ i ∈ Finset.Ico 2 (p + 1), g i := by
    rw [← Finset.sum_range_add_sum_Ico _ (by have := hp.out.two_le; omega : 2 ≤ p + 1),
      add_sub_right_comm, smul_add]
    simp [Finset.sum_range_succ]
  have h := congrArg (· P) ((Commute.one_right (σ - 1)).add_pow p)
  rw [sub_add_cancel] at h
  rw [h, LinearMap.sum_apply, hsplit, hS, add_zero]
  simp [smul_sub, smul_smul, ← pow_succ]

/-- **Boxall's lemma** for one endomorphism (Roessler, *Note*, Proposition 3). Let `p` be an odd
prime and let `σ` be an `R`-linear endomorphism of `A` that fixes every `x` with `p • x = 0`. If
`p ^ n • P = 0` and `σ P ≠ P`, then for some `k` the element `(σ ^ p ^ k) P - P` has additive
order `p`. -/
theorem exists_addOrderOf_pow_pow_apply_sub_eq [Ring R] [AddCommGroup A] [Module R A] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (σ : Module.End R A) (hσ : ∀ x : A, p • x = 0 → σ x = x)
    {n : ℕ} {P : A} (hP : p ^ n • P = 0) (hσP : σ P ≠ P) :
    ∃ k, addOrderOf ((σ ^ p ^ k) P - P) = p := by
  have hR : p ^ n • (σ P - P) = 0 := by rw [smul_sub, ← map_nsmul, hP, map_zero, sub_zero]
  clear hP
  rcases n with _ | n
  · exact absurd (sub_eq_zero.mp (by simpa using hR)) hσP
  induction n generalizing σ with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_one]
    exact addOrderOf_eq_prime (by simpa using hR) (sub_ne_zero.mpr hσP)
  | succ m ih =>
    by_cases h : p ^ (m + 1) • (σ P - P) = 0
    · exact ih σ hσ hσP h
    have key := pow_nsmul_pow_apply_sub_eq hp2 σ hσ hR
    have hτ : ∀ x : A, p • x = 0 → (σ ^ p) x = x := fun x hx ↦ by
      rw [pow_apply_eq_iterate]
      exact Function.iterate_fixed (hσ x hx) p
    obtain ⟨k, hk⟩ := ih (σ ^ p) hτ (fun he ↦ h (by rw [← key, he, sub_self, smul_zero]))
      (by rw [pow_succ', mul_smul, key, smul_smul, ← pow_succ']; exact hR)
    exact ⟨k + 1, by rwa [pow_succ', pow_mul]⟩

end Module.End

namespace TauCeti

/-- **Boxall's lemma** (Roessler, *Note*, Proposition 3). Let `p` be an odd prime and let a monoid
`G` act on `A` by additive maps that fix every `x` with `p • x = 0`. If `p ^ n • P = 0` and
`g • P ≠ P`, then some `τ : G` gives a nonzero `τ • P - P` with `p • (τ • P - P) = 0`. -/
theorem exists_smul_sub_ne_zero_and_nsmul_eq_zero {G A : Type*} [Monoid G] [AddCommGroup A]
    [DistribMulAction G A] {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hG : ∀ g : G, ∀ x : A, p • x = 0 → g • x = x) {n : ℕ} {P : A} (hP : p ^ n • P = 0) {g : G}
    (hg : g • P ≠ P) : ∃ τ : G, τ • P - P ≠ 0 ∧ p • (τ • P - P) = 0 := by
  obtain ⟨k, hk⟩ := Module.End.exists_addOrderOf_pow_pow_apply_sub_eq hp2
    (DistribMulAction.toModuleEnd ℤ A g) (by simpa using hG g) hP (by simpa using hg)
  rw [← map_pow] at hk
  simp only [DistribMulAction.toModuleEnd_apply, DistribSMul.toLinearMap_apply] at hk
  refine ⟨g ^ p ^ k, fun h ↦ ?_, ?_⟩
  · rw [h, addOrderOf_zero] at hk
    exact hp.out.one_lt.ne hk
  · have := addOrderOf_nsmul_eq_zero (g ^ p ^ k • P - P)
    rwa [hk] at this

end TauCeti
