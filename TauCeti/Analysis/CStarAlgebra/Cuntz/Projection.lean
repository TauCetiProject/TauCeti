/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Projection
public import TauCeti.Algebra.Star.PartialIsometry
public import TauCeti.Analysis.CStarAlgebra.Cuntz.Subequivalence
import TauCeti.Analysis.CStarAlgebra.Projection.Approximate

/-!
# Cuntz subequivalence of projections

For projections `p` and `q` of a C⋆-algebra, Cuntz subequivalence `p ≼ q` is Murray–von Neumann
subequivalence: `p ≼ q` iff some `v` has `v⋆v = p` and `vv⋆ ≤ q`
(`TauCeti.cuntzLE_iff_exists_star_mul_self_eq_and_mul_star_self_le`, Rørdam, §4.1).

* If `v⋆v = p` and `vv⋆ ≤ q`, then `v` is a partial isometry with `q v = v`, so
  `v⋆ q v = v⋆v = p` (`TauCeti.star_mul_mul_eq_of_star_mul_self_eq_of_mul_star_self_le`) exhibits
  `p` as an element `x⋆ q x` (`TauCeti.cuntzLE_of_star_mul_self_eq_of_mul_star_self_le`).
* Conversely, a single `x` with `‖x⋆ q x - p‖ < 1` already gives such a `v`
  (`TauCeti.exists_star_mul_self_eq_and_mul_star_self_le_of_norm_star_mul_mul_sub_lt_one`): the
  compression `w = q x p` has `w⋆w = p (x⋆ q x) p` within distance `1` of `p`, and the polar part
  `v` of `w` has `v⋆v = p` and `q v = v`.

So for projections the closure in the definition of `≼` is not needed: `p ≼ q` iff `p = x⋆ q x`
for some `x` (`TauCeti.cuntzLE_iff_exists_star_mul_mul_eq`), iff `‖x⋆ q x - p‖ < 1` for some `x`
(`TauCeti.cuntzLE_iff_exists_norm_star_mul_mul_sub_lt_one`). Murray–von Neumann equivalent
projections are mutually Cuntz subequivalent
(`TauCeti.antisymmRel_cuntzLE_of_star_mul_self_eq_of_mul_star_self_eq`).

## References

* Rørdam, Part I of Rørdam–Størmer, *Classification of Nuclear C*-Algebras. Entropy in Operator
  Algebras*, Encyclopaedia of Mathematical Sciences 126, Springer, 2002, §4.1.
-/

public section

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- For projections `p` and `q`, if `v⋆v = p` and `vv⋆ ≤ q`, then `v⋆ q v = p`. -/
theorem star_mul_mul_eq_of_star_mul_self_eq_of_mul_star_self_le {p q v : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hv : star v * v = p)
    (hvq : v * star v ≤ q) : star v * q * v = p := by
  rw [mul_assoc,
    (IsPartialIsometry.of_star_mul_self_eq hp hv).mul_eq_self_of_mul_star_self_le hq hvq, hv]

/-- **Murray–von Neumann subequivalence implies Cuntz subequivalence.** For projections `p` and
`q`, if some `v` has `v⋆v = p` and `vv⋆ ≤ q`, then `p ≼ q`, realized exactly as `p = v⋆ q v`. -/
theorem cuntzLE_of_star_mul_self_eq_of_mul_star_self_le {p q v : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hv : star v * v = p) (hvq : v * star v ≤ q) :
    CuntzLE ⟨p, hp.nonneg⟩ ⟨q, hq.nonneg⟩ := by
  convert cuntzLE_star_mul_mul v ⟨q, hq.nonneg⟩ using 2
  exact (star_mul_mul_eq_of_star_mul_self_eq_of_mul_star_self_le hp hq hv hvq).symm

/-- **Murray–von Neumann equivalent projections are mutually Cuntz subequivalent.** -/
theorem antisymmRel_cuntzLE_of_star_mul_self_eq_of_mul_star_self_eq {p q v : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hv : star v * v = p)
    (hv' : v * star v = q) : AntisymmRel CuntzLE (⟨p, hp.nonneg⟩ : {a : A // 0 ≤ a})
      ⟨q, hq.nonneg⟩ :=
  ⟨cuntzLE_of_star_mul_self_eq_of_mul_star_self_le hp hq hv hv'.le,
    cuntzLE_of_star_mul_self_eq_of_mul_star_self_le hq hp (by rwa [star_star]) (by
      rw [star_star, hv])⟩

/-- **A compression close to a projection gives a subequivalence.** For projections `p` and `q`,
if `‖x⋆ q x - p‖ < 1` for some `x`, then some `v` has `v⋆v = p` and `vv⋆ ≤ q`. -/
theorem exists_star_mul_self_eq_and_mul_star_self_le_of_norm_star_mul_mul_sub_lt_one {p q x : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hx : ‖star x * q * x - p‖ < 1) :
    ∃ v : A, star v * v = p ∧ v * star v ≤ q := by
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have hqq : q * q = q := hq.isIdempotentElem.eq
  -- the compression `w = q x p` has `w⋆w - p = p (x⋆ q x - p) p`
  set w := q * x * p with hw
  have hwp : w * p = w := by rw [hw, mul_assoc, hpp]
  have hqw : q * w = w := by rw [hw, ← mul_assoc, ← mul_assoc, hqq]
  have hww : star w * w - p = p * (star x * q * x - p) * p := by
    have : star w * w = p * (star x * q * x) * p := by
      simp only [hw, star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, mul_assoc]
      rw [← mul_assoc q q, hqq]
    rw [this, mul_sub, sub_mul, hpp, hpp]
  have h₁ : ‖star w * w - p‖ < 1 := by
    rw [hww]
    calc ‖p * (star x * q * x - p) * p‖ ≤ ‖p‖ * ‖star x * q * x - p‖ * ‖p‖ := norm_mul₃_le
      _ ≤ 1 * ‖star x * q * x - p‖ * 1 := by
          gcongr
          · exact hp.norm_le
          · exact hp.norm_le
      _ < 1 := by rwa [one_mul, mul_one]
  obtain ⟨v, hv₁, hqv, -⟩ :=
    hp.exists_star_mul_self_eq_and_mul_eq_of_norm_star_mul_self_sub_lt_one hwp hqw h₁
  refine ⟨v, hv₁, ?_⟩
  have hvv := (IsPartialIsometry.of_star_mul_self_eq hp hv₁).isStarProjection_mul_star_self
  rw [hvv.le_iff_mul_eq_right hq, ← mul_assoc, hqv]

/-- **Cuntz subequivalence of projections is Murray–von Neumann subequivalence.** For
projections `p` and `q`, `p ≼ q` iff some `v` has `v⋆v = p` and `vv⋆ ≤ q`. -/
theorem cuntzLE_iff_exists_star_mul_self_eq_and_mul_star_self_le {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    CuntzLE ⟨p, hp.nonneg⟩ ⟨q, hq.nonneg⟩ ↔ ∃ v : A, star v * v = p ∧ v * star v ≤ q := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv, hvq⟩ ↦ cuntzLE_of_star_mul_self_eq_of_mul_star_self_le hp hq hv
    hvq⟩
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 (cuntzLE_def.1 h) 1 one_pos
  rw [dist_comm, dist_eq_norm] at hx
  exact exists_star_mul_self_eq_and_mul_star_self_le_of_norm_star_mul_mul_sub_lt_one hp hq hx

/-- For projections, Cuntz subequivalence is attained: `p ≼ q` iff `p = x⋆ q x` for some `x`. -/
theorem cuntzLE_iff_exists_star_mul_mul_eq {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) :
    CuntzLE ⟨p, hp.nonneg⟩ ⟨q, hq.nonneg⟩ ↔ ∃ x : A, star x * q * x = p := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨v, hv, hvq⟩ := (cuntzLE_iff_exists_star_mul_self_eq_and_mul_star_self_le hp hq).1 h
    exact ⟨v, star_mul_mul_eq_of_star_mul_self_eq_of_mul_star_self_le hp hq hv hvq⟩
  · convert cuntzLE_star_mul_mul x ⟨q, hq.nonneg⟩ using 2
    exact hx.symm

/-- For projections, `p ≼ q` iff some compression `x⋆ q x` lies within distance `1` of `p`. -/
theorem cuntzLE_iff_exists_norm_star_mul_mul_sub_lt_one {p q : A} (hp : IsStarProjection p)
    (hq : IsStarProjection q) :
    CuntzLE ⟨p, hp.nonneg⟩ ⟨q, hq.nonneg⟩ ↔ ∃ x : A, ‖star x * q * x - p‖ < 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (cuntzLE_iff_exists_star_mul_mul_eq hp hq).1 h
    exact ⟨x, by simp [hx]⟩
  · obtain ⟨v, hv, hvq⟩ :=
      exists_star_mul_self_eq_and_mul_star_self_le_of_norm_star_mul_mul_sub_lt_one hp hq hx
    exact cuntzLE_of_star_mul_self_eq_of_mul_star_self_le hp hq hv hvq

end TauCeti
