/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.FieldTheory.GaloisCohomology.KalethaGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.Duality

/-!
# The first cohomology of Kaletha's group over the real numbers

Let `F` be `ℝ`, or the completion of a field at an infinite place, and let `Γ` be its absolute
Galois group. Then `H¹(Γ, u) = 0` for Kaletha's profinite group `u = lim Res_{E/F} μ_n / μ_n`.

Every nontrivial element of `Γ` is a complex conjugation and inverts the roots of unity. So `Γ` acts
trivially on `Coind μ_n / μ_n` and on `u`
(`TauCeti.KalethaGroup.smul_eq_self_of_forall_smul_eq_neg`). A cocycle is then a homomorphism
`Γ → u`, and this is zero because `Γ` has order at most two and `u` is torsion-free.

## Main results

* `TauCeti.KalethaGroup.subsingleton_H1_real`: `H¹(Γ, u) = 0` for `F = ℝ`.
* `TauCeti.KalethaGroup.subsingleton_H1_completion`: `H¹(Γ, u) = 0` for the completion at an
  infinite place.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Theorem 3.1, where the case `F = ℝ`
  is part of the statement.
-/

public section

namespace TauCeti.KalethaGroup

open ContCohomology NumberField

section Inverting

variable {F : Type*} [Field F]
  (hneg : ∀ (n : ℕ) [NeZero n] (g : AbsoluteGaloisGroup F), g ≠ 1 →
    ∀ ζ : KummerCoeff F n, g • ζ = -ζ)

include hneg

/-- If every nontrivial element inverts the roots of unity, the product of two nontrivial elements
is trivial: otherwise it both fixes and inverts all roots of unity of order `3` or `5`. -/
private theorem mul_eq_one_of_ne_one {g h : AbsoluteGaloisGroup F} (hg : g ≠ 1) (hh : h ≠ 1) :
    g * h = 1 := by
  by_contra hgh
  obtain ⟨n, hn1, hodd, hn⟩ : ∃ n : ℕ, n ≠ 1 ∧ Nat.Coprime 2 n ∧ (n : F) ≠ 0 := by
    by_cases h3 : ((3 : ℕ) : F) = 0
    · refine ⟨5, by decide, by decide, fun h5 => one_ne_zero (α := F) ?_⟩
      push_cast at h3 h5
      linear_combination 2 * h3 - h5
    · exact ⟨3, by decide, by decide, h3⟩
  have : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  have h0 (ζ : KummerCoeff F n) : ζ = 0 := by
    have h2 : 2 • ζ = 0 := by
      have := hneg n _ hgh ζ
      rw [mul_smul, hneg n h hh, hneg n g hg, neg_neg] at this
      rw [two_nsmul, ← eq_neg_iff_add_eq_zero]
      exact this
    exact (nsmul_eq_zero_iff_of_coprime hodd).1 ⟨h2, nsmul_kummerCoeff_eq_zero ζ⟩
  have : Subsingleton (KummerCoeff F n) := subsingleton_of_forall_eq 0 h0
  exact hn1 ((natCard_kummerCoeff hn.isUnit).symm.trans (Nat.card_of_subsingleton 0))

/-- **If every nontrivial element of the absolute Galois group inverts the roots of unity, then the
absolute Galois group acts trivially on `u`.** -/
theorem smul_eq_self_of_forall_smul_eq_neg (g : AbsoluteGaloisGroup F) (x : KalethaGroup F) :
    g • x = x := by
  by_cases hg : g = 1
  · rw [hg, one_smul]
  have hG : Nat.card (AbsoluteGaloisGroup F) = 2 := (Nat.card_eq_two_iff' 1).2
    ⟨g, hg, fun h hh => mul_right_cancel ((mul_eq_one_of_ne_one hneg hh hg).trans
      (mul_eq_one_of_ne_one hneg hg hg).symm)⟩
  exact KalethaGroup.ext fun i => by
    rw [map_smul, CoindQuotient.smul_eq_self_of_natCard_eq_two hG (hneg i.exponent)]

/-- **If every nontrivial element of the absolute Galois group inverts the roots of unity, then
`H¹(Γ, u) = 0`**: a cocycle is a homomorphism from a group killed by two to `u`, which is
torsion-free. -/
theorem subsingleton_H1_of_forall_smul_eq_neg :
    Subsingleton (H1 (AbsoluteGaloisGroup F) (KalethaGroup F)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    have hc : (c : AbsoluteGaloisGroup F → KalethaGroup F) = 0 := funext fun g => by
      have h := map_pow_of_smul_eq_self_of_mem_Z1 c.property
        (smul_eq_self_of_forall_smul_eq_neg hneg g) 2
      have hg : g ^ 2 = 1 := by
        by_cases hg : g = 1
        · rw [hg, one_pow]
        · rw [sq, mul_eq_one_of_ne_one hneg hg hg]
      rw [hg, map_one_of_mem_Z1 c.property] at h
      exact (nsmul_eq_zero_iff_right two_ne_zero).1 h.symm
    rw [H1pi_eq_zero_iff, hc]
    exact zero_mem _

end Inverting

/-- **The first cohomology of `u` vanishes over `ℝ`** (Kaletha, Theorem 3.1). -/
theorem subsingleton_H1_real : Subsingleton (H1 (AbsoluteGaloisGroup ℝ) (KalethaGroup ℝ)) :=
  subsingleton_H1_of_forall_smul_eq_neg fun _ _ _ hg =>
    ClassFieldTheory.smul_kummerCoeff_real_eq_neg hg

/-- **The first cohomology of `u` vanishes over the completion at an infinite place**, real or
complex. -/
theorem subsingleton_H1_completion {K : Type*} [Field K] (w : InfinitePlace K) :
    Subsingleton (H1 (AbsoluteGaloisGroup w.Completion) (KalethaGroup w.Completion)) :=
  subsingleton_H1_of_forall_smul_eq_neg fun _ _ _ hg =>
    ClassFieldTheory.smul_kummerCoeff_completion_eq_neg w hg

end TauCeti.KalethaGroup
