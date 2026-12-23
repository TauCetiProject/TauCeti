/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import TauCeti.Algebra.Star.Rosati

/-!
# Isometries of a real algebra with a positive involution

Let `E` be a real algebra with an `ℝ`-linear involution `star` and a linear functional
`t : E →ₗ[ℝ] ℝ` which is cyclic, `t (x * y) = t (y * x)`, and positive,
`t (x * star x) > 0` for `x ≠ 0`. This is the shape of `ℝ ⊗_ℚ End⁰(A)` for a polarized abelian
variety `A`, with the Rosati involution and the trace, and of every real matrix algebra with its
transpose and trace. The isometries of `E` are its unitary elements, `star u * u = 1`.

Every unit `f` of `E` with `star f * f` integral over `ℝ`, for instance every unit when `E` is
finite-dimensional, is the product `f = u * r` of a unitary element `u` and a Rosati-positive
unit `r`, namely the Rosati-positive square root of `star f * f`. This decomposition is unique
among factorizations with `r` integral over `ℝ`. The correction `u = f * r⁻¹` preserves
intertwining relations: if `f * a = b * f` and `f * star a = star b * f`, then also
`u * a = b * u`.

In finite dimension the unitary group of `E` is compact, and the positive similitudes (the units
`f` with `star f * f` a positive real scalar) are compact modulo the nonzero real scalars; these
topological results are in `TauCeti/Topology/Algebra/Star/Unitary/Compact.lean`.

## Main results

* `TauCeti.exists_mem_unitary_isRosatiPositive_mul_eq`: every unit `f` with `star f * f` integral
  over `ℝ` is `u * r` with `u` unitary and `r` a Rosati-positive unit squaring to `star f * f`,
  and `u` intertwines every pair `a`, `b` intertwined by `f` together with their adjoints.
* `TauCeti.IsRosatiPositive.eq_and_eq_of_unitary_mul_eq_unitary_mul`: uniqueness of this
  decomposition.

## References

* M. Kisin, K. Madapusi Pera and S. W. Shin, *Honda–Tate theory for Shimura varieties*,
  Duke Math. J. 171 (2022), §2.1.3 and the proof of Lemma 2.3.13.
* J. S. Milne, *Abelian Varieties* (2008), §14, for the positivity of the Rosati involution.
-/

public section

variable {E : Type*} [Ring E] [Algebra ℝ E] [StarRing E] {t : E →ₗ[ℝ] ℝ}

namespace TauCeti

section Polar

variable [StarModule ℝ E]

/-- **Polar decomposition.** For a cyclic positive functional on a real algebra with involution,
every unit `f` with `star f * f` integral over `ℝ` is `u * r` with `u` unitary and `r` a
Rosati-positive unit with `r * r = star f * f`. Moreover `u` intertwines `a` and `b` whenever `f`
intertwines both `a` with `b` and `star a` with `star b`. -/
theorem exists_mem_unitary_isRosatiPositive_mul_eq (hcyc : ∀ x y : E, t (x * y) = t (y * x))
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) (f : Eˣ) (hi : IsIntegral ℝ (star (f : E) * f)) :
    ∃ u ∈ unitary E, ∃ r : Eˣ, IsRosatiPositive t (r : E) ∧ (r : E) * r = star (f : E) * f ∧
      (f : E) = u * r ∧ ∀ a b : E, (f : E) * a = b * f → (f : E) * star a = star b * f →
        u * a = b * u := by
  set s := star (f : E) * f with hs_def
  have hs : IsRosatiPositive t s := f.isUnit.isRegular.left.isRosatiPositive_star_mul_self hcyc hpos
  obtain ⟨r, hr, hrr, -, -, hcomm, -⟩ := hs.exists_sqrt hcyc hpos hi
  have hrinv : IsSelfAdjoint ((r⁻¹ : Eˣ) : E) := Ring.inverse_unit r ▸ hr.isSelfAdjoint.ringInverse
  refine ⟨(f : E) * ↑r⁻¹, ?_, r, hr, hrr, by simp, fun a b hab hab' ↦ ?_⟩
  · -- `star (f r⁻¹) (f r⁻¹) = r⁻¹ s r⁻¹ = r⁻¹ r r r⁻¹ = 1`.
    refine ((f * r⁻¹).isUnit.mem_unitary_iff_star_mul_self).mpr ?_
    rw [Units.val_mul, star_mul, hrinv.star_eq, mul_assoc, ← mul_assoc (star (f : E)), ← hs_def,
      ← hrr]
    simp [mul_assoc]
  · -- `s` commutes with `a`, hence so does `r⁻¹`.
    have hsa : Commute a s := by
      have h := congrArg star hab'
      simp only [star_mul, star_star] at h
      rw [Commute, SemiconjBy, hs_def, ← mul_assoc, h, mul_assoc, ← hab, mul_assoc]
    rw [mul_assoc, ← (hcomm a hsa).2.eq, ← mul_assoc, hab, mul_assoc]

/-- **Uniqueness of the polar decomposition.** If `u * r = u' * r'` with `u`, `u'` unitary and
`r`, `r'` Rosati-positive, with `r` integral over `ℝ`, then `u = u'` and `r = r'`. -/
theorem IsRosatiPositive.eq_and_eq_of_unitary_mul_eq_unitary_mul
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {u u' r r' : E} (hu : u ∈ unitary E)
    (hu' : u' ∈ unitary E) (hr : IsRosatiPositive t r) (hr' : IsRosatiPositive t r')
    (hi : IsIntegral ℝ r) (h : u * r = u' * r') : u = u' ∧ r = r' := by
  -- Both `r * r` and `r' * r'` equal `star (u r) (u r)`.
  have hsq (v w : E) (hv : v ∈ unitary E) (hw : IsSelfAdjoint w) :
      star (v * w) * (v * w) = w * w := by
    rw [star_mul, hw.star_eq, mul_assoc, ← mul_assoc (star v), Unitary.star_mul_self_of_mem hv,
      one_mul]
  have hrr : r = r' := hr.eq_of_mul_self_eq_mul_self hpos hr' (by simpa [sq] using hi.pow 2)
    (by rw [← hsq u r hu hr.isSelfAdjoint, h, hsq u' r' hu' hr'.isSelfAdjoint])
  subst hrr
  exact ⟨(hr.isUnit hi).mul_left_injective h, rfl⟩

end Polar

end TauCeti
