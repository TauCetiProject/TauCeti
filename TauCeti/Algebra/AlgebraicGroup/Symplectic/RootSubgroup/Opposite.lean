/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.RootDatum
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.Transvection.Opposite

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

universe u w

section Pair

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Type w} [CommRing A]

/-- The relation between opposite elementary matrices, in the general linear group. -/
private theorem transvectionUnit_mul_opposite {i j : n} (hij : i ≠ j) (a b : A) (c : Aˣ)
    (hc : (c : A) = 1 + a * b) (d : n → Aˣ) (hi : d i = c) (hj : d j = c⁻¹)
    (hd : ∀ k, k ≠ i → k ≠ j → d k = 1) :
    transvectionUnit hij a * transvectionUnit hij.symm b =
      transvectionUnit hij.symm (↑c⁻¹ * b) * GeneralLinearGroup.diagonal d *
        transvectionUnit hij (↑c⁻¹ * a) := by
  ext1
  simp only [Units.val_mul, coe_transvectionUnit, GeneralLinearGroup.coe_diagonal_apply]
  exact transvection_mul_transvection_eq_mul_diagonal_mul hij a b c ↑c⁻¹ hc c.mul_inv _
    (congrArg Units.val hi) (congrArg Units.val hj) fun k hki hkj ↦ by simp [hd k hki hkj]

/-- The relation between opposite elementary matrices for two disjoint pairs of indices at once. -/
private theorem transvectionUnit_pair_mul_opposite {i j k l : n} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (a b a' b' : A) (c : Aˣ)
    (hc : (c : A) = 1 + a * b) (hc' : (c : A) = 1 + a' * b') (d : n → Aˣ) (hi : d i = c)
    (hj : d j = c⁻¹) (hk : d k = c) (hl : d l = c⁻¹)
    (hd : ∀ p, p ≠ i → p ≠ j → p ≠ k → p ≠ l → d p = 1) :
    transvectionUnit hij a * transvectionUnit hkl a' *
        (transvectionUnit hij.symm b * transvectionUnit hkl.symm b') =
      transvectionUnit hij.symm (↑c⁻¹ * b) * transvectionUnit hkl.symm (↑c⁻¹ * b') *
        GeneralLinearGroup.diagonal d *
          (transvectionUnit hij (↑c⁻¹ * a) * transvectionUnit hkl (↑c⁻¹ * a')) := by
  -- Split the diagonal matrix into its parts at `{i, j}` and at `{k, l}`.
  let d₁ : n → Aˣ := fun p ↦ if p = k ∨ p = l then 1 else d p
  let d₂ : n → Aˣ := fun p ↦ if p = k ∨ p = l then d p else 1
  have hd₁₂ : d = d₁ * d₂ := by
    funext p
    simp only [d₁, d₂, Pi.mul_apply]
    split_ifs <;> simp
  have h₁ := transvectionUnit_mul_opposite hij a b c hc d₁ (by simp [d₁, hik, hil, hi])
    (by simp [d₁, hjk, hjl, hj]) fun p hpi hpj ↦ by
      by_cases hp : p = k ∨ p = l
      · simp [d₁, hp]
      · obtain ⟨hpk, hpl⟩ := not_or.mp hp
        simp [d₁, hp, hd p hpi hpj hpk hpl]
  have h₂ := transvectionUnit_mul_opposite hkl a' b' c hc' d₂ (by simp [d₂, hk])
    (by simp [d₂, hl]) fun p hpk hpl ↦ by simp [d₂, hpk, hpl]
  -- Everything attached to `{i, j}` commutes with everything attached to `{k, l}`.
  have hcomm₁ : Commute (transvectionUnit hkl a') (transvectionUnit hij.symm b) :=
    commute_transvectionUnit hkl hij.symm hjl.symm hik _ _
  have hcomm₂ : Commute (transvectionUnit hij (↑c⁻¹ * a)) (transvectionUnit hkl.symm (↑c⁻¹ * b')) :=
    commute_transvectionUnit hij hkl.symm hjl hik.symm _ _
  have hdk : d₁ k = 1 := by simp [d₁]
  have hdl : d₁ l = 1 := by simp [d₁]
  have hdi : d₂ i = 1 := by simp [d₂, hik, hil]
  have hdj : d₂ j = 1 := by simp [d₂, hjk, hjl]
  have hcomm₃ :
      Commute (GeneralLinearGroup.diagonal d₁) (transvectionUnit hkl.symm (↑c⁻¹ * b')) := by
    refine (commute_iff_eq _ _).mpr (mul_inv_eq_iff_eq_mul.mp ?_)
    rw [diagGL_mul_transvectionUnit_mul_inv, hdk, hdl]
    simp
  have hcomm₄ : Commute (transvectionUnit hij (↑c⁻¹ * a)) (GeneralLinearGroup.diagonal d₂) := by
    refine ((commute_iff_eq _ _).mpr (mul_inv_eq_iff_eq_mul.mp ?_)).symm
    rw [diagGL_mul_transvectionUnit_mul_inv, hdi, hdj]
    simp
  rw [hd₁₂, map_mul]
  calc _ = transvectionUnit hij a * (transvectionUnit hkl a' * transvectionUnit hij.symm b) *
        transvectionUnit hkl.symm b' := by simp only [mul_assoc]
    _ = (transvectionUnit hij a * transvectionUnit hij.symm b) *
        (transvectionUnit hkl a' * transvectionUnit hkl.symm b') := by
      rw [hcomm₁.eq]; simp only [mul_assoc]
    _ = transvectionUnit hij.symm (↑c⁻¹ * b) * GeneralLinearGroup.diagonal d₁ *
        (transvectionUnit hij (↑c⁻¹ * a) * transvectionUnit hkl.symm (↑c⁻¹ * b')) *
          GeneralLinearGroup.diagonal d₂ * transvectionUnit hkl (↑c⁻¹ * a') := by
      rw [h₁, h₂]; simp only [mul_assoc]
    _ = transvectionUnit hij.symm (↑c⁻¹ * b) *
        (GeneralLinearGroup.diagonal d₁ * transvectionUnit hkl.symm (↑c⁻¹ * b')) *
          (transvectionUnit hij (↑c⁻¹ * a) * GeneralLinearGroup.diagonal d₂) *
            transvectionUnit hkl (↑c⁻¹ * a') := by
      rw [hcomm₂.eq]; simp only [mul_assoc]
    _ = _ := by
      rw [hcomm₃.eq, hcomm₄.eq]; simp only [mul_assoc]

/-- `transvectionUnit_pair_mul_opposite` with the two opposite factors in the other order. -/
private theorem transvectionUnit_pair_mul_opposite_swap {i j k l : n} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (a b : A) (c : Aˣ)
    (hc : (c : A) = 1 + a * b) (d : n → Aˣ) (hi : d i = c)
    (hj : d j = c⁻¹) (hk : d k = c) (hl : d l = c⁻¹)
    (hd : ∀ p, p ≠ i → p ≠ j → p ≠ k → p ≠ l → d p = 1) :
    transvectionUnit hij a * transvectionUnit hkl a *
        (transvectionUnit hkl.symm b * transvectionUnit hij.symm b) =
      transvectionUnit hkl.symm (↑c⁻¹ * b) * transvectionUnit hij.symm (↑c⁻¹ * b) *
        GeneralLinearGroup.diagonal d *
          (transvectionUnit hij (↑c⁻¹ * a) * transvectionUnit hkl (↑c⁻¹ * a)) := by
  have h (x y : A) : Commute (transvectionUnit hkl.symm x) (transvectionUnit hij.symm y) :=
    commute_transvectionUnit hkl.symm hij.symm hjk.symm hil _ _
  rw [(h b b).eq, (h _ _).eq]
  exact transvectionUnit_pair_mul_opposite hij hkl hik hil hjk hjl a b a b c hc hc d hi hj hk hl hd

end Pair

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

/-- The coordinates `⟨eᵢ, α^∨⟩` of the coroot of a root of `Sp₂ₘ`. -/
def corootVector : RootSubgroupIndex m → Fin m → ℤ
  | .positiveLong i => Pi.single i 1
  | .negativeLong i => -Pi.single i 1
  | .difference i j _ => Pi.single i 1 - Pi.single j 1
  | .positiveSum i j _ => Pi.single i 1 + Pi.single j 1
  | .negativeSum i j _ => -(Pi.single i 1 + Pi.single j 1)

/-- The coroots of the root datum of `Sp₂ₘ` have the coordinates `corootVector`. -/
theorem _root_.TauCeti.Symplectic.diagonalRootDatum_coroot_apply (root : RootSubgroupIndex m)
    (i : ULift.{u} (Fin m)) :
    (Symplectic.diagonalRootDatum.{u} m).coroot root i = root.corootVector i.down := by
  cases root <;> simp [corootVector, Pi.single_apply, ULift.ext_iff]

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

variable {A : Type w} [CommRing A]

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
    · simp [corootVector, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    · simp [corootVector, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    · intro k h₁ h₂
      obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective k <;>
        simp_all [corootVector, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
  | difference i j hij =>
    simp only [opposite_difference, hom_difference, differenceShortRootHom_apply, toAdd_ofAdd,
      coe_differenceShortRootUnit, ← mul_neg]
    refine transvectionUnit_pair_mul_opposite _ _ ?_ ?_ ?_ ?_ a b (-a) (-b) c hc hneg _
      ?_ ?_ ?_ ?_ ?_
    on_goal 9 =>
      intro k h₁ h₂ h₃ h₄
      obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective k <;>
        simp_all [corootVector, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    all_goals simp [corootVector, hij, hij.symm, -finSumFinEquiv_apply_left,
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
        simp_all [corootVector, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    all_goals simp [corootVector, hij.ne, hij.ne', -finSumFinEquiv_apply_left,
      -finSumFinEquiv_apply_right]

end GLSymplecticFin.RootSubgroupIndex

end TauCeti
