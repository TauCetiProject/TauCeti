/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Grade
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Finset
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.SignTwist
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.ZetaPolynomial
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Algebra.Ring.Parity
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Inversion

/-!
# Eulerian posets and reciprocity of the zeta polynomial

A locally finite partial order `P` graded by `ρ = grade ℕ` is **Eulerian** when its Möbius
function is `μ(s, t) = (-1)^(ρ(t) - ρ(s))` for all `s ≤ t`. Boolean algebras
(`TauCeti.isEulerian_finset`) and the face lattices of convex polytopes are Eulerian.

In terms of the sign twist `f ↦ ((s, t) ↦ (-1)^(ρ(s) + ρ(t)) f(s, t))` of the incidence algebra,
which is a ring automorphism (`TauCeti.incidenceSignTwist`), a poset is Eulerian exactly when the
Möbius function is the twist of the zeta function
(`TauCeti.isEulerian_iff_mu_eq_incidenceSignTwist_zeta`). Hence `μ^m` is the twist of `ζ^m` for
every `m`, and since the zeta polynomial `Z(s, t; x)` takes the
values `ζ^m(s, t)` at `x = m` and `μ^m(s, t)` at `x = -m`, it satisfies the reciprocity
`Z(s, t; -x) = (-1)^(ρ(t) - ρ(s)) Z(s, t; x)`. Conversely, reciprocity on every interval
evaluated at `x = 1` gives back the Eulerian condition.

In Möbius inversion on an Eulerian poset, the Möbius function can be absorbed into weights that are
powers of a ring element `a`: the lower sums weighted by powers of `a` are inverted by the lower
sums weighted by powers of `-a`.

## Main definitions

* `TauCeti.IsEulerian P`: the Möbius function of `P` is `μ(s, t) = (-1)^(ρ(t) - ρ(s))` for all
  `s ≤ t`.

## Main results

* `TauCeti.isEulerian_iff_mu_eq_incidenceSignTwist_zeta`: `P` is Eulerian if and only if `μ` is
  the sign twist of `ζ`.
* `TauCeti.sum_Icc_neg_one_pow_grade_smul_sum_Icc`: *Möbius inversion in an Eulerian interval*
  `[a, x]`, `∑_{y ∈ [a, x]} (-1)^ρ(y) ∑_{z ∈ [a, y]} f(z) = (-1)^ρ(x) f(x)`; and
  `TauCeti.IsEulerian.sum_Icc_neg_one_pow_grade_smul_sum_Icc`, its case for an Eulerian poset.
* `TauCeti.sum_Iic_sum_Iic_mul_neg_pow`: *Möbius inversion with weights*, for lower sums weighted by
  powers of a ring element.
* `TauCeti.IsEulerian.mu_pow_eq_incidenceSignTwist_zeta_pow`: in an Eulerian poset `μ^m` is the
  sign twist of `ζ^m`, and `TauCeti.IsEulerian.mu_pow_apply`: in entries,
  `μ^m(s, t) = (-1)^(ρ(t) - ρ(s)) ζ^m(s, t)`.
* `TauCeti.IsEulerian.zetaPoly_comp_neg_X`: *reciprocity of the zeta polynomial*, for every pair
  `s, t` of an Eulerian poset, `Z(s, t; -x) = (-1)^(ρ(t) - ρ(s)) Z(s, t; x)`; and
  `TauCeti.IsEulerian.zetaPoly_bot_top_comp_neg_X`, its case `Z(P, -x) = (-1)^n Z(P, x)` for a
  bounded Eulerian poset of rank `n`.
* `TauCeti.isEulerian_iff_forall_zetaPoly_comp_neg_X`: conversely, reciprocity of the zeta
  polynomial of every interval characterizes Eulerian posets.
* `TauCeti.isEulerian_finset`: the boolean algebra `Finset α` is Eulerian.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.16,
  Proposition 3.16.1.
* `TauCeti.sum_Iic_sum_Iic_mul_neg_pow` is adapted from the file
  `EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, by Colin Defant).
-/

public section

open Finset Polynomial IncidenceAlgebra

namespace TauCeti

section Defs

variable (P : Type*) [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [GradeOrder ℕ P]

/-- A locally finite partial order graded by `ρ = grade ℕ` is **Eulerian** when its Möbius function
is `μ(s, t) = (-1)^(ρ(t) - ρ(s))` for all `s ≤ t`. -/
def IsEulerian : Prop :=
  ∀ ⦃s t : P⦄, s ≤ t → mu ℤ s t = (-1) ^ (grade ℕ t - grade ℕ s)

variable {P}

/-- `P` is Eulerian when `μ(s, t) = (-1)^(ρ(t) - ρ(s))` for all `s ≤ t`. -/
theorem isEulerian_def :
    IsEulerian P ↔ ∀ ⦃s t : P⦄, s ≤ t → mu ℤ s t = (-1) ^ (grade ℕ t - grade ℕ s) := Iff.rfl

/-- In an Eulerian poset `μ(s, t) = (-1)^(ρ(t) - ρ(s))` for `s ≤ t`, with coefficients in any
ring. -/
theorem IsEulerian.mu_eq (R : Type*) [Ring R] (hP : IsEulerian P) {s t : P} (hst : s ≤ t) :
    mu R s t = (-1) ^ (grade ℕ t - grade ℕ s) := by
  rw [← map_mu (Int.castRingHom R) (map_one _), hP hst]
  simp

/-- **Möbius inversion in an Eulerian interval**: if `μ(y, x) = (-1)^(ρ(x) - ρ(y))` for all
`y ∈ [a, x]`, then twisting the partial sums of `f` over the intervals `[a, y]` by the signs
`(-1)^ρ(y)` and summing again over `[a, x]` returns `(-1)^ρ(x) f(x)`. The poset need not be Eulerian
outside `[a, x]`; `TauCeti.IsEulerian.sum_Icc_neg_one_pow_grade_smul_sum_Icc` is the case of an
Eulerian poset. -/
theorem sum_Icc_neg_one_pow_grade_smul_sum_Icc {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {a x : P} (hax : a ≤ x)
    (hμ : ∀ y, a ≤ y → y ≤ x → mu R y x = (-1) ^ (grade ℕ x - grade ℕ y)) (f : P → M) :
    ∑ y ∈ Icc a x, (-1 : R) ^ grade ℕ y • ∑ z ∈ Icc a y, f z = (-1 : R) ^ grade ℕ x • f x := by
  have hsign : ∀ y ∈ Icc a x, (-1 : R) ^ grade ℕ y • ∑ z ∈ Icc a y, f z =
      (-1 : R) ^ grade ℕ x • ∑ z ∈ Icc a y, mu R y x • f z := by
    intro y hy
    obtain ⟨hay, hyx⟩ := mem_Icc.1 hy
    rw [← smul_sum, hμ y hay hyx, ← neg_one_pow_add_eq_sub (grade_mono hyx), add_comm, pow_add,
      smul_smul, neg_one_pow_mul_neg_one_pow_mul]
  rw [sum_congr rfl hsign, ← smul_sum,
    sum_comm' (t' := Icc a x) (s' := fun z => Icc z x) (by grind [le_trans])]
  simp [← sum_smul, sum_Icc_mu_left, hax]

/-- **Möbius inversion in an Eulerian poset**: for `a ≤ x`,
`∑_{y ∈ [a, x]} (-1)^ρ(y) ∑_{z ∈ [a, y]} f(z) = (-1)^ρ(x) f(x)`, for `f` with values in a module
over any ring `R`. -/
theorem IsEulerian.sum_Icc_neg_one_pow_grade_smul_sum_Icc (R : Type*) {M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (hP : IsEulerian P) {a x : P} (hax : a ≤ x) (f : P → M) :
    ∑ y ∈ Icc a x, (-1 : R) ^ grade ℕ y • ∑ z ∈ Icc a y, f z = (-1 : R) ^ grade ℕ x • f x :=
  TauCeti.sum_Icc_neg_one_pow_grade_smul_sum_Icc hax (fun _ _ hyx => hP.mu_eq R hyx) f

/-- **Möbius inversion with weights** in an Eulerian poset with grade `ρ`: the sums
`g u = ∑_{s ≤ u} G s * a ^ (ρ(u) - ρ(s))` satisfy `∑_{u ≤ t} g u * (-a) ^ (ρ(t) - ρ(u)) = G t`.
The Eulerian condition `μ(u, t) = (-1) ^ (ρ(t) - ρ(u))` is only needed for the given `t`. -/
theorem sum_Iic_sum_Iic_mul_neg_pow {A : Type*} [Ring A] [LocallyFiniteOrderBot P] {t : P}
    (ht : ∀ u ≤ t, mu ℤ u t = (-1) ^ (grade ℕ t - grade ℕ u)) (a : A) (G : P → A) :
    ∑ u ∈ Iic t, (∑ s ∈ Iic u, G s * a ^ (grade ℕ u - grade ℕ s)) *
      (-a) ^ (grade ℕ t - grade ℕ u) = G t := by
  have h := (sum_Iic_eq_iff (fun s => G s * a ^ (grade ℕ t - grade ℕ s)) _).1 (fun _ => rfl) t
  rw [Nat.sub_self, pow_zero, mul_one] at h
  rw [h]
  refine sum_congr rfl fun u hu => ?_
  have hut : grade ℕ u ≤ grade ℕ t := grade_mono (mem_Iic.1 hu)
  rw [← map_mu (Int.castRingHom A) (map_one _), ht u (mem_Iic.1 hu), sum_mul, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hsu : grade ℕ s ≤ grade ℕ u := grade_mono (mem_Iic.1 hs)
  rw [neg_pow a, show grade ℕ t - grade ℕ s =
    (grade ℕ u - grade ℕ s) + (grade ℕ t - grade ℕ u) by omega, pow_add, map_pow, map_neg, map_one,
    ← mul_assoc (G s)]
  -- The sign `(-1) ^ (ρ(t) - ρ(u))` is central.
  exact ((Commute.neg_one_left _).pow_left _).symm.left_comm _

/-- In an Eulerian poset the Möbius function is the sign twist
`(s, t) ↦ (-1)^(ρ(s) + ρ(t)) ζ(s, t)` of the zeta function, with coefficients in any ring. -/
theorem IsEulerian.mu_eq_incidenceSignTwist_zeta (R : Type*) [Ring R] [DecidableLE P]
    (hP : IsEulerian P) : mu R = incidenceSignTwist (grade ℕ) (zeta R : IncidenceAlgebra R P) := by
  ext s t hst
  rw [hP.mu_eq R hst, incidenceSignTwist_apply_of_le _ _ (grade_mono hst), zeta_of_le hst,
    mul_one]

/-- A locally finite graded poset is Eulerian if and only if its Möbius function is the sign twist
`(s, t) ↦ (-1)^(ρ(s) + ρ(t)) ζ(s, t)` of its zeta function. -/
theorem isEulerian_iff_mu_eq_incidenceSignTwist_zeta [DecidableLE P] :
    IsEulerian P ↔ mu ℤ = incidenceSignTwist (grade ℕ) (zeta ℤ : IncidenceAlgebra ℤ P) := by
  refine ⟨fun hP => hP.mu_eq_incidenceSignTwist_zeta ℤ, fun h s t hst => ?_⟩
  rw [h, incidenceSignTwist_apply_of_le _ _ (grade_mono hst), zeta_of_le hst, mul_one]

/-- In an Eulerian poset `μ^m` is the sign twist of `ζ^m`. -/
theorem IsEulerian.mu_pow_eq_incidenceSignTwist_zeta_pow (R : Type*) [Ring R] [DecidableLE P]
    (hP : IsEulerian P) (m : ℕ) :
    (mu R ^ m : IncidenceAlgebra R P) = incidenceSignTwist (grade ℕ) (zeta R ^ m) := by
  rw [map_pow, hP.mu_eq_incidenceSignTwist_zeta R]

/-- In an Eulerian poset `μ^m(s, t) = (-1)^(ρ(t) - ρ(s)) ζ^m(s, t)`: each `m`-step multichain
from `s` to `t` contributes the sign `(-1)^(ρ(t) - ρ(s))` to `μ^m(s, t)`. -/
theorem IsEulerian.mu_pow_apply (R : Type*) [Ring R] [DecidableLE P] (hP : IsEulerian P)
    (m : ℕ) (s t : P) :
    (mu R ^ m : IncidenceAlgebra R P) s t =
      (-1) ^ (grade ℕ t - grade ℕ s) * (zeta R ^ m : IncidenceAlgebra R P) s t := by
  by_cases hst : s ≤ t
  · rw [hP.mu_pow_eq_incidenceSignTwist_zeta_pow R,
      incidenceSignTwist_apply_of_le _ _ (grade_mono hst)]
  · rw [apply_eq_zero_of_not_le hst, apply_eq_zero_of_not_le hst, mul_zero]

/-- *Reciprocity of the zeta polynomial*: for all `s, t` in an Eulerian poset,
`Z(s, t; -x) = (-1)^(ρ(t) - ρ(s)) Z(s, t; x)`. -/
theorem IsEulerian.zetaPoly_comp_neg_X (hP : IsEulerian P) (s t : P) :
    (zetaPoly s t).comp (-X) = (-1) ^ (grade ℕ t - grade ℕ s) * zetaPoly s t := by
  classical
  -- Both sides agree at every natural number `m`.
  refine eq_of_infinite_eval_eq _ _ <|
    (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro _ ⟨m, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_comp, eval_neg, eval_X, eval_mul, eval_pow, eval_one]
  rw [eval_neg_natCast_zetaPoly, hP.mu_pow_apply ℚ, eval_natCast_zetaPoly]

/-- *Reciprocity characterizes Eulerian posets*: a locally finite graded poset is Eulerian if and
only if `Z(s, t; -x) = (-1)^(ρ(t) - ρ(s)) Z(s, t; x)` for all `s ≤ t`. At `x = 1` this identity
reads `μ(s, t) = (-1)^(ρ(t) - ρ(s)) ζ(s, t)`. -/
theorem isEulerian_iff_forall_zetaPoly_comp_neg_X :
    IsEulerian P ↔ ∀ ⦃s t : P⦄, s ≤ t →
      (zetaPoly s t).comp (-X) = (-1) ^ (grade ℕ t - grade ℕ s) * zetaPoly s t := by
  classical
  refine ⟨fun hP s t _ => hP.zetaPoly_comp_neg_X s t, fun h s t hst => ?_⟩
  -- Evaluating at `x = 1` gives `μ(s, t) = (-1)^(ρ(t) - ρ(s)) ζ(s, t)` over `ℚ`.
  have h1 := congrArg (eval ((1 : ℕ) : ℚ)) (h hst)
  simp only [eval_comp, eval_neg, eval_X, eval_mul, eval_pow, eval_one, eval_natCast_zetaPoly,
    eval_neg_natCast_zetaPoly, pow_one, zeta_of_le hst, mul_one] at h1
  rw [← map_mu (Int.castRingHom ℚ) (map_one _), eq_intCast] at h1
  exact_mod_cast h1

end Defs

section Bounded

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [OrderBot P]
  [OrderTop P] [GradeMinOrder ℕ P]

/-- *Reciprocity of the zeta polynomial of a bounded Eulerian poset*: if `P` has rank
`n = ρ(⊤)`, then its zeta polynomial `Z(P, x) = Z(⊥, ⊤; x)` satisfies
`Z(P, -x) = (-1)^n Z(P, x)`. -/
theorem IsEulerian.zetaPoly_bot_top_comp_neg_X (hP : IsEulerian P) :
    (zetaPoly (⊥ : P) ⊤).comp (-X) = (-1) ^ grade ℕ (⊤ : P) * zetaPoly (⊥ : P) ⊤ := by
  rw [hP.zetaPoly_comp_neg_X, grade_bot, Nat.bot_eq_zero, Nat.sub_zero]

end Bounded

/-- The boolean algebra `Finset α` of finite subsets of `α`, graded by cardinality, is Eulerian:
`μ(s, t) = (-1)^(#t - #s)` for `s ⊆ t`. -/
theorem isEulerian_finset (α : Type*) [DecidableEq α] : IsEulerian (Finset α) := fun s t hst => by
  rw [Finset.mu_eq_neg_one_pow_card_sdiff hst, card_sdiff_of_subset hst, Finset.grade_eq,
    Finset.grade_eq]

end TauCeti
