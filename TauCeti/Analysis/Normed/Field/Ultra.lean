/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Algebra.Algebra.Equiv

import Mathlib.NumberTheory.Ostrowski
import TauCeti.Analysis.Normed.Field.NatCast
import TauCeti.Analysis.Normed.Group.Ultra

/-!
# Ultrametric normed fields

A normed field is ultrametric as soon as the image of some algebra's scalars lies in its
closed unit ball, since the natural numbers then lie there too. This is the algebra-map form
of Mathlib's `IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one`. A single natural
number `m > 1` in the closed unit ball already suffices
(`IsUltrametricDist.isUltrametricDist_of_norm_natCast_le_one`).

In an ultrametric normed field, relative closeness passes to quotients: if `a'` and `b'` are
relatively `ε`-close to `a` and `b ≠ 0`, and `‖b'‖ = ‖b‖`, then `a' / b'` is relatively `ε`-close
to `a / b` (`IsUltrametricDist.norm_div_sub_div_le`).

A zero sum of iterates of a nonexpanding additive map yields a bound on the norm of an
element by its displacement
(`AddMonoidHom.norm_le_inv_norm_natCast_mul_norm_apply_sub_of_sum_iterate_eq_zero`).
The corresponding power displacement of an algebra automorphism is bounded by its first-step
displacement (`AlgEquiv.norm_pow_apply_sub_le`).

For an additive endomorphism of an ultrametric normed division ring,
`AddMonoidHomClass.isometry_of_norm_div_sub_one_lt` gives an isometry when the ratio of
the image of each nonzero element to that element differs from one by norm less than one.

## Main results

* `TauCeti.wildAutomorphisms`: the subgroup preserving all leading terms in an ultrametric
  normed ring. For a normed division ring, membership is equivalent to the strict bound on
  `‖b y / y - 1‖` for every `y ≠ 0`.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Lemma 21.17, p. 127.
-/

public section

namespace IsUltrametricDist

/-- A normed field is ultrametric if an algebra's scalars lie in its closed unit ball. -/
theorem isUltrametricDist_of_forall_norm_algebraMap_le_one {R C : Type*}
    [CommSemiring R] [NormedField C] [Algebra R C]
    (hR : ∀ r : R, ‖algebraMap R C r‖ ≤ 1) : IsUltrametricDist C :=
  isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦ by
    simpa using hR (n : R)

/-- A normed division ring is ultrametric if some natural number `m > 1` has norm at most one in
it. -/
theorem isUltrametricDist_of_norm_natCast_le_one {R : Type*} [NormedDivisionRing R] {m : ℕ}
    (hm : 1 < m) (hmR : ‖(m : R)‖ ≤ 1) : IsUltrametricDist R := by
  refine isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦ not_lt.1 fun hn ↦ ?_
  have : CharZero R := NormedField.charZero_of_norm_natCast_ne_one hn.ne'
    (norm_pos_iff.1 (one_pos.trans hn))
  let v : AbsoluteValue ℚ ℝ :=
    (IsAbsoluteValue.toAbsoluteValue (norm : R → ℝ)).comp (f := Rat.castHom R) Rat.cast_injective
  have hv (k : ℕ) : v k = ‖(k : R)‖ := by simp [v]
  have hlt := Rat.AbsoluteValue.one_lt_of_not_bounded (f := v)
    (fun hb ↦ (hb n).not_gt (by rwa [hv])) hm
  exact hlt.not_ge (by rwa [hv])

/-- In an ultrametric normed field, if `a'` and `b'` are relatively `ε`-close to `a` and `b ≠ 0`,
and `‖b'‖ = ‖b‖`, then `a' / b'` is relatively `ε`-close to `a / b`. -/
theorem norm_div_sub_div_le {M : Type*} [NormedField M] [IsUltrametricDist M] {a b a' b' : M}
    {ε : ℝ} (hb : b ≠ 0) (ha : ‖a' - a‖ ≤ ε * ‖a‖) (hb' : ‖b' - b‖ ≤ ε * ‖b‖)
    (hbb : ‖b'‖ = ‖b‖) : ‖a' / b' - a / b‖ ≤ ε * ‖a / b‖ := by
  have hb'0 : b' ≠ 0 := norm_ne_zero_iff.mp (hbb ▸ norm_ne_zero_iff.mpr hb)
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hsplit : a' / b' - a / b = ((a' - a) * b + a * (b - b')) / (b' * b) := by
    field_simp
    ring
  have hnum : ‖(a' - a) * b + a * (b - b')‖ ≤ ε * ‖a‖ * ‖b‖ := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ha hnb.le
    · rw [norm_mul, norm_sub_rev]
      calc ‖a‖ * ‖b' - b‖ ≤ ‖a‖ * (ε * ‖b‖) := mul_le_mul_of_nonneg_left hb' (norm_nonneg _)
        _ = ε * ‖a‖ * ‖b‖ := by ring
  rw [hsplit, norm_div, norm_mul, hbb, norm_div, div_le_iff₀ (mul_pos hnb hnb)]
  calc ‖(a' - a) * b + a * (b - b')‖ ≤ ε * ‖a‖ * ‖b‖ := hnum
    _ = ε * (‖a‖ / ‖b‖) * (‖b‖ * ‖b‖) := by field_simp

end IsUltrametricDist

namespace AddMonoidHom

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

/-- If the sum of the first d iterates of a nonexpanding additive map applied to x vanishes,
then the norm of x is bounded by the inverse norm of d times the norm of its displacement. -/
theorem norm_le_inv_norm_natCast_mul_norm_apply_sub_of_sum_iterate_eq_zero
    (f : L →+ L) (hf : ∀ y, ‖f y‖ ≤ ‖y‖) {d : ℕ} (hd : (d : L) ≠ 0) {x : L}
    (hsum : ∑ i ∈ Finset.range d, f^[i] x = 0) :
    ‖x‖ ≤ ‖(d : L)‖⁻¹ * ‖f x - x‖ := by
  have h : (d : L) * x = -∑ i ∈ Finset.range d, (f^[i] x - x) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hle : ‖(d : L) * x‖ ≤ ‖f x - x‖ := by
    rw [h, norm_neg]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ ↦
      IsUltrametricDist.norm_iterate_sub_le f hf i x
  rw [norm_mul] at hle
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hd)).mpr hle

end AddMonoidHom

/-- An additive endomorphism of an ultrametric normed division ring is an isometry if
`‖f x / x - 1‖ < 1` for every nonzero `x`. -/
theorem AddMonoidHomClass.isometry_of_norm_div_sub_one_lt {K : Type*} [NormedDivisionRing K]
    [IsUltrametricDist K] {F : Type*} [FunLike F K K] [AddMonoidHomClass F K K]
    (f : F) (h : ∀ x, x ≠ 0 → ‖f x / x - 1‖ < 1) :
    Isometry f := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have hlt : ‖f x - x‖ < ‖x‖ := by
    have hr := h x hx
    rw [div_sub_one hx, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hx), one_mul] at hr
    exact hr
  rw [norm_sub_rev] at hlt
  exact (IsUltrametricDist.norm_eq_of_norm_sub_lt_left hlt).symm

namespace TauCeti

/-- Ring automorphisms that preserve the leading term of every nonzero element. -/
def wildAutomorphisms (C : Type*) [NormedRing C] [IsUltrametricDist C] :
    Subgroup (C ≃+* C) where
  carrier := {b | ∀ y : C, y ≠ 0 → ‖b y - y‖ < ‖y‖}
  one_mem' := by
    intro y hy
    rw [RingAut.one_apply, sub_self, norm_zero]
    exact norm_pos_iff.mpr hy
  mul_mem' := by
    intro b c hb hc y hy
    rw [RingAut.mul_apply, ← dist_eq_norm]
    have hcy := hc y hy
    have he := IsUltrametricDist.norm_eq_of_norm_sub_lt_left
      ((norm_sub_rev y (c y)).trans_lt hcy)
    refine (dist_triangle_max (b (c y)) (c y) y).trans_lt ?_
    rw [max_lt_iff, dist_eq_norm, dist_eq_norm]
    refine ⟨?_, hcy⟩
    rw [he]
    exact hb _ (c.map_ne_zero_iff.mpr hy)
  inv_mem' := by
    intro b hb y hy
    rw [RingAut.inv_apply]
    have hby := hb (b.symm y) (b.symm.map_ne_zero_iff.mpr hy)
    rw [RingEquiv.apply_symm_apply] at hby
    have he := IsUltrametricDist.norm_eq_of_norm_sub_lt_left
      ((norm_sub_rev _ _).trans_lt hby)
    rw [norm_sub_rev, ← he]
    exact hby

/-- The leading-term criterion for membership in the wild subgroup. -/
@[simp]
theorem mem_wildAutomorphisms_iff {C : Type*} [NormedRing C] [IsUltrametricDist C]
    {b : C ≃+* C} : b ∈ wildAutomorphisms C ↔ ∀ y : C, y ≠ 0 → ‖b y - y‖ < ‖y‖ :=
  Iff.rfl

/-- The ratio criterion for membership in the wild subgroup. -/
theorem mem_wildAutomorphisms_iff_norm_div_sub_one_lt_one {C : Type*} [NormedDivisionRing C]
    [IsUltrametricDist C] {b : C ≃+* C} :
    b ∈ wildAutomorphisms C ↔ ∀ y : C, y ≠ 0 → ‖b y / y - 1‖ < 1 := by
  rw [mem_wildAutomorphisms_iff]
  refine forall_congr' fun y ↦ imp_congr_right fun hy ↦ ?_
  rw [div_sub_one hy, norm_div, div_lt_one (norm_pos_iff.mpr hy)]

end TauCeti

namespace AlgEquiv

variable {K L : Type*} [CommSemiring K] [NormedField L] [Algebra K L] [IsUltrametricDist L]

/-- A power of a nonexpanding algebra automorphism moves a point by at most as much as the
original automorphism. -/
theorem norm_pow_apply_sub_le (σ : L ≃ₐ[K] L) (hσ : ∀ y, ‖σ y‖ ≤ ‖y‖) (N : ℕ) (x : L) :
    ‖(σ ^ N) x - x‖ ≤ ‖σ x - x‖ := by
  rw [AlgEquiv.coe_pow]
  exact IsUltrametricDist.norm_iterate_sub_le σ.toAddEquiv.toAddMonoidHom hσ N x

end AlgEquiv
