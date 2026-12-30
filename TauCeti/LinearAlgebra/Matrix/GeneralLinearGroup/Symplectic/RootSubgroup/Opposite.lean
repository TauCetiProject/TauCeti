/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Index
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection.Opposite

/-!
# Opposite root subgroups of `Sp₂ₘ`

The root subgroups `x_α` and `x_{-α}` of `Sp₂ₘ` satisfy the relation of `SL₂`: if `c = 1 + ab` is a
unit, then

```text
x_α(a) x_{-α}(b) = x_{-α}(b / c) α^∨(c) x_α(a / c),
```

where `α^∨(c)` is the diagonal matrix with entries `c ^ ⟨eᵢ, α^∨⟩` and `c ^ -⟨eᵢ, α^∨⟩` at the two
vectors of the `i`-th hyperbolic pair. The relation holds with the signs of the standard root
subgroups, for the long and for the short roots, over every commutative ring.

## Main declarations

* `TauCeti.GLSymplecticFin.RootSubgroupIndex.opposite`: the index of the opposite root.
* `TauCeti.GLSymplecticFin.RootSubgroupIndex.corootVector` and
  `TauCeti.GLSymplecticFin.RootSubgroupIndex.corootExponent`: the coordinates of the coroot of a
  root, and its exponents on the standard representation.
* `TauCeti.GLSymplecticFin.RootSubgroupIndex.hom_mul_hom_opposite`: the relation between opposite
  root subgroups.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1 and
  Notations 1.3, for the relation between opposite root groups.
* J. S. Milne, *Algebraic Groups* (2017), §24.6, for the root subgroups of `Sp₂ₘ`.
-/

public section

open Matrix

namespace TauCeti

namespace GLSymplecticFin.RootSubgroupIndex

variable {m : ℕ}

/-- The index of the opposite root: `±2eᵢ ↦ ∓2eᵢ`, `eᵢ - eⱼ ↦ eⱼ - eᵢ` and
`±(eᵢ + eⱼ) ↦ ∓(eᵢ + eⱼ)`. -/
def opposite : RootSubgroupIndex m → RootSubgroupIndex m
  | .positiveLong i => .negativeLong i
  | .negativeLong i => .positiveLong i
  | .difference i j hij => .difference j i hij.symm
  | .positiveSum i j hij => .negativeSum i j hij
  | .negativeSum i j hij => .positiveSum i j hij

/-- The opposite of `2eᵢ` is `-2eᵢ`. -/
@[simp]
theorem opposite_positiveLong (i : Fin m) :
    (positiveLong i).opposite = .negativeLong i :=
  (rfl)

/-- The opposite of `-2eᵢ` is `2eᵢ`. -/
@[simp]
theorem opposite_negativeLong (i : Fin m) :
    (negativeLong i).opposite = .positiveLong i :=
  (rfl)

/-- The opposite of `eᵢ - eⱼ` is `eⱼ - eᵢ`. -/
@[simp]
theorem opposite_difference {i j : Fin m} (hij : i ≠ j) :
    (difference i j hij).opposite = .difference j i hij.symm :=
  (rfl)

/-- The opposite of `eᵢ + eⱼ` is `-(eᵢ + eⱼ)`. -/
@[simp]
theorem opposite_positiveSum {i j : Fin m} (hij : i < j) :
    (positiveSum i j hij).opposite = .negativeSum i j hij :=
  (rfl)

/-- The opposite of `-(eᵢ + eⱼ)` is `eᵢ + eⱼ`. -/
@[simp]
theorem opposite_negativeSum {i j : Fin m} (hij : i < j) :
    (negativeSum i j hij).opposite = .positiveSum i j hij :=
  (rfl)

/-- Taking the opposite root is an involution. -/
@[simp]
theorem opposite_opposite (root : RootSubgroupIndex m) : root.opposite.opposite = root := by
  cases root <;> rfl

/-- The coordinates `⟨eᵢ, α^∨⟩` of the coroot of a root of `Sp₂ₘ`. They are the coordinates
of the coroots of its root datum, by `TauCeti.Symplectic.diagonalRootDatum_coroot_apply`. -/
def corootVector : RootSubgroupIndex m → Fin m → ℤ
  | .positiveLong i => Pi.single i 1
  | .negativeLong i => -Pi.single i 1
  | .difference i j _ => Pi.single i 1 - Pi.single j 1
  | .positiveSum i j _ => Pi.single i 1 + Pi.single j 1
  | .negativeSum i j _ => -(Pi.single i 1 + Pi.single j 1)

/-- The coroot of `2eᵢ` is `eᵢ`. -/
@[simp]
theorem corootVector_positiveLong (i : Fin m) : (positiveLong i).corootVector = Pi.single i 1 :=
  (rfl)

/-- The coroot of `-2eᵢ` is `-eᵢ`. -/
@[simp]
theorem corootVector_negativeLong (i : Fin m) : (negativeLong i).corootVector = -Pi.single i 1 :=
  (rfl)

/-- The coroot of `eᵢ - eⱼ` is `eᵢ - eⱼ`. -/
@[simp]
theorem corootVector_difference {i j : Fin m} (hij : i ≠ j) :
    (difference i j hij).corootVector = Pi.single i 1 - Pi.single j 1 :=
  (rfl)

/-- The coroot of `eᵢ + eⱼ` is `eᵢ + eⱼ`. -/
@[simp]
theorem corootVector_positiveSum {i j : Fin m} (hij : i < j) :
    (positiveSum i j hij).corootVector = Pi.single i 1 + Pi.single j 1 :=
  (rfl)

/-- The coroot of `-(eᵢ + eⱼ)` is `-(eᵢ + eⱼ)`. -/
@[simp]
theorem corootVector_negativeSum {i j : Fin m} (hij : i < j) :
    (negativeSum i j hij).corootVector = -(Pi.single i 1 + Pi.single j 1) :=
  (rfl)

/-- The coroot of the opposite root is the negative of the coroot. -/
@[simp]
theorem corootVector_opposite (root : RootSubgroupIndex m) :
    root.opposite.corootVector = -root.corootVector := by
  cases root <;> simp

/-- The exponents of the coroot of a root on the standard representation: `⟨eᵢ, α^∨⟩` at the first
vector of the `i`-th hyperbolic pair, and `-⟨eᵢ, α^∨⟩` at the second. -/
def corootExponent (root : RootSubgroupIndex m) : Fin m ⊕ Fin m → ℤ :=
  Sum.elim root.corootVector (-root.corootVector)

/-- The exponent of the coroot at the first vector of a hyperbolic pair. -/
@[simp]
theorem corootExponent_inl (root : RootSubgroupIndex m) (i : Fin m) :
    root.corootExponent (.inl i) = root.corootVector i :=
  (rfl)

/-- The exponent of the coroot at the second vector of a hyperbolic pair. -/
@[simp]
theorem corootExponent_inr (root : RootSubgroupIndex m) (i : Fin m) :
    root.corootExponent (.inr i) = -root.corootVector i :=
  (rfl)

/-- The exponents of the coroot of the opposite root are the negatives of those of the coroot. -/
@[simp]
theorem corootExponent_opposite (root : RootSubgroupIndex m) :
    root.opposite.corootExponent = -root.corootExponent := by
  ext (i | i) <;> simp

variable {A : Type*} [CommRing A]

/-- **The relation between opposite root subgroups of `Sp₂ₘ`.** If `c = 1 + ab` is a unit, then
`x_α(a) x_{-α}(b) = x_{-α}(b / c) α^∨(c) x_α(a / c)`. -/
theorem hom_mul_hom_opposite (root : RootSubgroupIndex m) (a b : A) (c : Aˣ)
    (hc : (c : A) = 1 + a * b) :
    ((root.hom (R := A) (.ofAdd a) : GLSymplecticFin m A) : GL (Fin (m + m)) A) *
        (root.opposite.hom (R := A) (.ofAdd b) : GLSymplecticFin m A) =
      (root.opposite.hom (R := A) (.ofAdd (↑c⁻¹ * b)) : GLSymplecticFin m A) *
        GeneralLinearGroup.diagonal (fun k ↦ c ^ root.corootExponent (finSumFinEquiv.symm k)) *
          (root.hom (R := A) (.ofAdd (↑c⁻¹ * a)) : GLSymplecticFin m A) := by
  have hneg : (c : A) = 1 + -a * -b := by rw [hc, neg_mul_neg]
  cases root with
  | positiveLong i | negativeLong i =>
    simp only [opposite_positiveLong, opposite_negativeLong, hom_positiveLong, hom_negativeLong,
      positiveLongRootTransvectionHom_apply, negativeLongRootTransvectionHom_apply, toAdd_ofAdd,
      coe_positiveLongRootTransvectionUnit, coe_negativeLongRootTransvectionUnit]
    refine transvectionUnit_mul_opposite _ a b c hc _ ?_ ?_ ?_
    · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    · intro k h₁ h₂
      obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective k <;>
        simp_all [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
  | difference i j hij =>
    simp only [opposite_difference, hom_difference, differenceShortRootHom_apply, toAdd_ofAdd,
      coe_differenceShortRootUnit, ← mul_neg]
    refine transvectionUnit_pair_mul_opposite _ _ ?_ ?_ ?_ ?_ a b (-a) (-b) c hc hneg _
      ?_ ?_ ?_ ?_ ?_
    on_goal 9 =>
      intro k h₁ h₂ h₃ h₄
      obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective k <;>
        simp_all [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    all_goals simp [hij, hij.symm, -finSumFinEquiv_apply_left,
      -finSumFinEquiv_apply_right]
  | positiveSum i j hij | negativeSum i j hij =>
    simp only [opposite_positiveSum, opposite_negativeSum, hom_positiveSum, hom_negativeSum,
      positiveSumShortRootHom_apply, negativeSumShortRootHom_apply, toAdd_ofAdd,
      coe_positiveSumShortRootUnit, coe_negativeSumShortRootUnit]
    refine transvectionUnit_pair_mul_opposite_swap _ _ ?_ ?_ ?_ ?_ a b c hc _
      ?_ ?_ ?_ ?_ ?_
    on_goal 9 =>
      intro k h₁ h₂ h₃ h₄
      obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective k <;>
        simp_all [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    all_goals simp [hij.ne, hij.ne', -finSumFinEquiv_apply_left,
      -finSumFinEquiv_apply_right]

end GLSymplecticFin.RootSubgroupIndex

end TauCeti
