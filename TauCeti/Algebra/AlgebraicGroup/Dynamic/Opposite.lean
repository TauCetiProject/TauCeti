/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic

/-!
# Opposite dynamic parabolics

The cocharacter opposite to `λ` is `t ↦ λ(t⁻¹)`. The intersection of the dynamic parabolics
of these two cocharacters is their common Levi subgroup. This holds over every commutative
value semiring: a Laurent-valued conjugation family that extends over both ends has only
its constant coefficient, so it centralizes the cocharacter. In particular, the dynamic
unipotent subgroup meets the opposite dynamic parabolic trivially, and a product of points of
`U(-λ)`, `Z(λ)` and `U(λ)`, in that order, determines its factors
(`TauCeti.Cocharacter.eq_of_unipotent_mul_levi_mul_unipotent_eq`).

This identifies the Levi as an intersection of closed subgroups, without reductivity or
smoothness assumptions. The negative-coefficient criterion is
`TauCeti.Cocharacter.mem_parabolic_iff_forall_coeff_conjugate_eq_zero`. Passing to the opposite
cocharacter reverses the coefficients of the conjugation family
(`TauCeti.Cocharacter.coeff_conjugate_oppositeCocharacter`).

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open WithConv

namespace TauCeti.Cocharacter

variable {R H A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable [CommSemiring A] [Algebra R A]

/-- Reversing the cocharacter inverts the variable of the conjugation family. -/
theorem conjugate_oppositeCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] A)) :
    conjugate A l.oppositeCocharacter g =
      AlgHom.mapValue (LaurentPolynomial.invert.toAlgHom.restrictScalars R)
        (conjugate A l g) := by
  rw [mapValue_conjugate]
  have hu : Units.map (LaurentPolynomial.invert.toAlgHom.restrictScalars R).toMonoidHom
      (LaurentPolynomial.genericUnit A) = (LaurentPolynomial.genericUnit A)⁻¹ := by
    ext
    simp [LaurentPolynomial.genericUnit_val, LaurentPolynomial.genericUnit_inv]
  have hc : (LaurentPolynomial.invert.toAlgHom.restrictScalars R).comp
      (IsScalarTower.toAlgHom R A (LaurentPolynomial A)) =
      IsScalarTower.toAlgHom R A (LaurentPolynomial A) := by
    ext a : 1
    exact LaurentPolynomial.invert_C a
  rw [hu, hc, map_inv, conjugate_apply, genericPoint_oppositeCocharacter,
    genericPoint_eq_pointsHom, inv_inv]
  rw [constPoint_apply, AlgHom.mapValue_apply]

-- `simp↓`, because `conjugate_apply` would otherwise unfold the conjugation family first.
/-- The `n`-th coefficient of the conjugation family of the opposite cocharacter is the `(-n)`-th
coefficient of the conjugation family. -/
@[simp↓]
theorem coeff_conjugate_oppositeCocharacter (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] A)) (h : H) (n : ℤ) :
    ((conjugate A l.oppositeCocharacter g).ofConv h).coeff n =
      ((conjugate A l g).ofConv h).coeff (-n) := by
  rw [conjugate_oppositeCocharacter]
  simp [AlgHom.mapValue_apply]

/-- Opposite cocharacters have the same Levi subgroup. -/
@[simp]
theorem levi_oppositeCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    levi A l.oppositeCocharacter = levi A l := by
  ext g
  simp only [mem_levi_iff, conjugate_apply, genericPoint_oppositeCocharacter,
    mul_inv_eq_iff_eq_mul]
  exact Commute.inv_left_iff

/-- The two opposite dynamic parabolics meet exactly in their common Levi subgroup. -/
@[simp]
theorem parabolic_inf_oppositeCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    parabolic A l ⊓ parabolic A l.oppositeCocharacter = levi A l := by
  ext g
  rw [Subgroup.mem_inf, mem_parabolic_iff_forall_coeff_conjugate_eq_zero,
    mem_parabolic_iff_forall_coeff_conjugate_eq_zero, mem_levi_iff_forall_coeff_conjugate_eq_zero]
  simp only [coeff_conjugate_oppositeCocharacter]
  refine ⟨fun ⟨hneg, hpos⟩ h n hn ↦ ?_,
    fun hg ↦ ⟨fun h n hn ↦ hg h n hn.ne, fun h n hn ↦ hg h (-n) (neg_ne_zero.mpr hn.ne)⟩⟩
  rcases hn.lt_or_gt with hn | hn
  · exact hneg h n hn
  · simpa only [neg_neg] using hpos h (-n) (neg_neg_of_pos hn)

/-- The dynamic unipotent subgroup and the opposite dynamic parabolic have trivial
intersection. -/
theorem disjoint_unipotent_parabolic_oppositeCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    Disjoint (unipotent A l) (parabolic A l.oppositeCocharacter) := by
  rw [disjoint_iff, ← unipotent_inf_levi (A := A) (l := l),
    ← parabolic_inf_oppositeCocharacter (A := A) l, ← inf_assoc,
    inf_eq_left.mpr unipotent_le_parabolic]

/-- **The three factors of a product in `U(-λ) Z(λ) U(λ)` are unique**: a product of a point of the
opposite dynamic unipotent subgroup, a point of the dynamic Levi subgroup and a point of the dynamic
unipotent subgroup determines the three points. -/
theorem eq_of_unipotent_mul_levi_mul_unipotent_eq {l : H →ₐc[R] LaurentPolynomial R}
    {v₁ v₂ z₁ z₂ u₁ u₂ : WithConv (H →ₐ[R] A)}
    (hv₁ : v₁ ∈ unipotent A l.oppositeCocharacter) (hv₂ : v₂ ∈ unipotent A l.oppositeCocharacter)
    (hz₁ : z₁ ∈ levi A l) (hz₂ : z₂ ∈ levi A l) (hu₁ : u₁ ∈ unipotent A l)
    (hu₂ : u₂ ∈ unipotent A l) (h : v₁ * z₁ * u₁ = v₂ * z₂ * u₂) :
    v₁ = v₂ ∧ z₁ = z₂ ∧ u₁ = u₂ := by
  rw [← levi_oppositeCocharacter] at hz₁ hz₂
  have hp := Subgroup.mul_injective_of_disjoint
    (disjoint_unipotent_parabolic_oppositeCocharacter (A := A) l).symm
    (a₁ := (⟨v₁ * z₁, mul_mem (unipotent_le_parabolic hv₁) (levi_le_parabolic hz₁)⟩, ⟨u₁, hu₁⟩))
    (a₂ := (⟨v₂ * z₂, mul_mem (unipotent_le_parabolic hv₂) (levi_le_parabolic hz₂)⟩, ⟨u₂, hu₂⟩)) h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hp
  obtain ⟨hv, hz⟩ := eq_of_unipotent_mul_levi_eq hv₁ hv₂ hz₁ hz₂ hp.1
  exact ⟨hv, hz, hp.2⟩

end TauCeti.Cocharacter
