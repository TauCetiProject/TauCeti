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
  (hG : Nat.card (AbsoluteGaloisGroup F) = 2 ∨ Subsingleton (AbsoluteGaloisGroup F))
  (hneg : ∀ (n : ℕ) [NeZero n] (g : AbsoluteGaloisGroup F), g ≠ 1 →
    ∀ ζ : KummerCoeff F n, g • ζ = -ζ)

include hG hneg

/-- **If the absolute Galois group has order at most two and its nontrivial element inverts the
roots of unity, then it acts trivially on `u`.** -/
theorem smul_eq_self_of_forall_smul_eq_neg (g : AbsoluteGaloisGroup F) (x : KalethaGroup F) :
    g • x = x := by
  obtain h2 | _ := hG
  · exact KalethaGroup.ext fun i => by
      rw [map_smul, CoindQuotient.smul_eq_self_of_natCard_eq_two h2 (hneg i.exponent)]
  · rw [Subsingleton.elim g 1, one_smul]

/-- **If the absolute Galois group has order at most two and its nontrivial element inverts the
roots of unity, then `H¹(Γ, u) = 0`**: a cocycle is a homomorphism from a group killed by two to
`u`, which is torsion-free. -/
theorem subsingleton_H1_of_forall_smul_eq_neg :
    Subsingleton (H1 (AbsoluteGaloisGroup F) (KalethaGroup F)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    have hc : (c : AbsoluteGaloisGroup F → KalethaGroup F) = 0 := funext fun g => by
      have h := map_pow_of_smul_eq_self_of_mem_Z1 c.property
        (smul_eq_self_of_forall_smul_eq_neg hG hneg g) 2
      have hg : g ^ 2 = 1 :=
        hG.elim (fun h2 => h2 ▸ pow_card_eq_one') fun _ => Subsingleton.elim _ _
      rw [hg, map_one_of_mem_Z1 c.property] at h
      exact (nsmul_eq_zero_iff_right two_ne_zero).1 h.symm
    rw [H1pi_eq_zero_iff, hc]
    exact zero_mem _

end Inverting

/-- **The first cohomology of `u` vanishes over `ℝ`** (Kaletha, Theorem 3.1). -/
theorem subsingleton_H1_real : Subsingleton (H1 (AbsoluteGaloisGroup ℝ) (KalethaGroup ℝ)) :=
  subsingleton_H1_of_forall_smul_eq_neg (.inl natCard_absoluteGaloisGroup_real) fun _ _ _ hg =>
    ClassFieldTheory.smul_kummerCoeff_real_eq_neg hg

/-- **The first cohomology of `u` vanishes over the completion at an infinite place**, real or
complex. -/
theorem subsingleton_H1_completion {K : Type*} [Field K] (w : InfinitePlace K) :
    Subsingleton (H1 (AbsoluteGaloisGroup w.Completion) (KalethaGroup w.Completion)) :=
  subsingleton_H1_of_forall_smul_eq_neg
    (ClassFieldTheory.natCard_eq_two_or_subsingleton_absoluteGaloisGroup w) fun _ _ _ hg =>
      ClassFieldTheory.smul_kummerCoeff_completion_eq_neg w hg

end TauCeti.KalethaGroup
