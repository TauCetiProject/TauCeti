/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Grade
import Mathlib.Algebra.Module.BigOperators
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Möbius inversion with finite principal order ideals

Let `α` be a locally finite partial order in which every principal order ideal `Iic x` is finite.
No bottom element is assumed. Then lower sums are inverted by the Möbius function of `α`, and the
inversion is an equivalence. Mathlib's `IncidenceAlgebra.moebius_inversion_bot` is the forward
implication for orders with a bottom element.

In an Eulerian poset, a graded poset with `μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for `s ≤ t`, the
Möbius function can be absorbed into weights that are powers of a ring element `a`: the lower sums
weighted by powers of `a` are inverted by the lower sums weighted by powers of `-a`.

## Main results

* `IncidenceAlgebra.sum_Iic_eq_iff`: `g x = ∑_{y ≤ x} f y` for all `x` if and only if
  `f x = ∑_{y ≤ x} μ(y, x) g y` for all `x`.
* `IncidenceAlgebra.sum_Ici_eq_iff`: the dual form, for finite principal order filters `Ici x`.
* `IncidenceAlgebra.sum_Ico_mu_smul_sum_Icc`: Möbius inversion on an interval `[a, b]` with the term
  of the greatest element `b` removed:
  `∑_{a ≤ t < b} μ(t, b) • ∑_{a ≤ s ≤ t} f s = -∑_{a ≤ s < b} f s`.
* `IncidenceAlgebra.sum_Iic_sum_Iic_mul_neg_pow`: the inversion for lower sums weighted by powers
  of a ring element, in an Eulerian poset.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Propositions 3.7.1 and 3.7.2,
  pp. 264–265.
* B. Braams, `lean-COMB`, file `COMB/GeneratingFunctions/Mobius.lean`,
  <https://github.com/bjbraams/lean-COMB>.
* `IncidenceAlgebra.sum_Iic_sum_Iic_mul_neg_pow` is adapted from the file
  `EnumerativeCombinatorics/Poset/Eulerian/EulerianPoset.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, by Colin Defant).
-/

public section

open Finset

namespace IncidenceAlgebra

variable {𝕜 α : Type*} [NonAssocRing 𝕜] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- **Möbius inversion** in a locally finite partial order whose principal order ideals `Iic x` are
finite, with no bottom element assumed: `g x = ∑_{y ≤ x} f y` for all `x` if and only if
`f x = ∑_{y ≤ x} μ(y, x) g y` for all `x`. -/
theorem sum_Iic_eq_iff [LocallyFiniteOrderBot α] (f g : α → 𝕜) :
    (∀ x, g x = ∑ y ∈ Iic x, f y) ↔ ∀ x, f x = ∑ y ∈ Iic x, mu 𝕜 y x * g y := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · simp_rw [h, mul_sum]
    rw [sum_comm' (t' := Iic x) (s' := fun z ↦ Icc z x) (by grind [le_trans])]
    have hsum (z : α) : ∑ y ∈ Icc z x, mu 𝕜 y x = if z = x then 1 else 0 := by
      simp_rw [← map_mu (Int.castAddHom 𝕜) (by simp), ← map_sum, sum_Icc_mu_left]
      split <;> simp
    simp [← sum_mul, hsum]
  · simp_rw [h, sum_Iic_sum_Iic_mu_mul]

/-- **Möbius inversion**, dual form, in a locally finite partial order whose principal order filters
`Ici x` are finite: `g x = ∑_{y ≥ x} f y` for all `x` if and only if
`f x = ∑_{y ≥ x} μ(x, y) g y` for all `x`. -/
theorem sum_Ici_eq_iff [LocallyFiniteOrderTop α] (f g : α → 𝕜) :
    (∀ x, g x = ∑ y ∈ Ici x, f y) ↔ ∀ x, f x = ∑ y ∈ Ici x, mu 𝕜 x y * g y := by
  simpa [OrderDual.forall, Iic_toDual] using
    sum_Iic_eq_iff (f ∘ OrderDual.ofDual) (g ∘ OrderDual.ofDual)

/-- **Möbius inversion** on an interval of a locally finite partial order, with the term of the
greatest element `b` removed: the sums `∑_{a ≤ s ≤ t} f s` for `t ∈ [a, b)`, weighted by `μ(t, b)`,
add up to `-∑_{a ≤ s < b} f s`. -/
theorem sum_Ico_mu_smul_sum_Icc {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : α → M) (a b : α) :
    ∑ t ∈ Ico a b, mu R t b • ∑ s ∈ Icc a t, f s = -∑ s ∈ Ico a b, f s := by
  simp_rw [smul_sum]
  rw [sum_comm' (t' := Ico a b) (s' := fun s ↦ Ico s b) (by grind [le_trans, lt_of_le_of_lt]),
    ← sum_neg_distrib]
  refine sum_congr rfl fun s hs ↦ ?_
  have hsb : s < b := (mem_Ico.1 hs).2
  have h := sum_Icc_mu_left (𝕜 := R) s b
  rw [← insert_right_Ico hsb.le, sum_insert right_notMem_Ico, mu_self, ite_eq_right hsb.ne] at h
  rw [← sum_smul, eq_neg_of_add_eq_zero_right h, neg_one_smul]

/-- **Möbius inversion with weights** in an Eulerian poset with grade `ρ`: the sums
`g u = ∑_{s ≤ u} G s * a ^ (ρ(u) - ρ(s))` satisfy `∑_{u ≤ t} g u * (-a) ^ (ρ(t) - ρ(u)) = G t`.
The Eulerian condition `μ(u, t) = (-1) ^ (ρ(t) - ρ(u))` is only needed for the given `t`. -/
theorem sum_Iic_sum_Iic_mul_neg_pow {A : Type*} [Ring A] [LocallyFiniteOrderBot α]
    [GradeOrder ℕ α] {t : α}
    (ht : ∀ u ≤ t, mu ℤ u t = (-1) ^ (grade ℕ t - grade ℕ u)) (a : A) (G : α → A) :
    ∑ u ∈ Iic t, (∑ s ∈ Iic u, G s * a ^ (grade ℕ u - grade ℕ s)) *
      (-a) ^ (grade ℕ t - grade ℕ u) = G t := by
  have h := (sum_Iic_eq_iff (fun s ↦ G s * a ^ (grade ℕ t - grade ℕ s)) _).1 (fun _ ↦ rfl) t
  rw [Nat.sub_self, pow_zero, mul_one] at h
  rw [h]
  refine sum_congr rfl fun u hu ↦ ?_
  have hut : grade ℕ u ≤ grade ℕ t := grade_mono (mem_Iic.1 hu)
  rw [← map_mu (Int.castRingHom A) (map_one _), ht u (mem_Iic.1 hu), sum_mul, mul_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  have hsu : grade ℕ s ≤ grade ℕ u := grade_mono (mem_Iic.1 hs)
  rw [neg_pow a, show grade ℕ t - grade ℕ s =
    (grade ℕ u - grade ℕ s) + (grade ℕ t - grade ℕ u) by omega, pow_add, map_pow, map_neg, map_one,
    ← mul_assoc (G s)]
  -- The sign `(-1) ^ (ρ(t) - ρ(u))` is central.
  exact ((Commute.neg_one_left _).pow_left _).symm.left_comm _

end IncidenceAlgebra
