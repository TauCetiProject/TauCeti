/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Cocycle
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Pivotal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Duality for the F-symbols of a 3-cocycle on a group

Let `G` be a finite group and `ω` a normalized `3`-cocycle on `G` with values in the units of a
commutative semiring `R`, for the trivial action (`TauCeti.GradedObject.TwistingCocycle`, indexed by
`Additive G`). For the F-symbols `F^{ghl}_{ghl} = ω(g, h, l)⁻¹` of the group fusion rules
(`TauCeti.FSymbols.ofTwistingCocycle`), the inverse gives duals of the labels. The zigzag scalars
are `s_g = ω(g⁻¹, g, g⁻¹)⁻¹`, and the only entry of the matrix `Ρ^{ghl}` of the rotation, where
`l = g * h`, is `ω(g, g⁻¹, g) ω(g⁻¹, g, h) ω(g⁻¹, l, l⁻¹)`. The matrix of the double dual is
`D^{ghl} = s_l / (s_g s_h)`. So units `t_g` give a pivotal structure if and only if `g ↦ t_g / s_g`
is multiplicative.

## Main results

* `TauCeti.FSymbols.isDuality_ofTwistingCocycle`: the inverse gives duals.
* `TauCeti.FSymbols.scalar_ofTwistingCocycle`: the zigzag scalars.
* `TauCeti.FSymbols.scalar_inv_ofTwistingCocycle`: the zigzag scalars of `g` and `g⁻¹` are inverse
  to each other.
* `TauCeti.FSymbols.rotation_ofTwistingCocycle`: the entries of the rotation matrices.
* `TauCeti.FSymbols.doubleDual_ofTwistingCocycle`: the matrices of the double dual.
* `TauCeti.FSymbols.isPivotalScalar_ofTwistingCocycle_iff`: the equations for a pivotal structure.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.2, eq. (186), p. 74, for the scalar `s_a`, and §E.2.3, eq. (197), p. 77, for the
  maps that raise or lower one index of a fusion space, both over `ℂ`.
-/

public section

namespace TauCeti.FSymbols

open GradedObject

universe u v

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {R : Type v} [CommSemiring R]
  (c : TwistingCocycle (Additive G) R)

/-- For the F-symbols of a `3`-cocycle on a group, the inverse gives duals of the labels. -/
theorem isDuality_ofTwistingCocycle : (ofTwistingCocycle c).IsDuality fun g : G ↦ g⁻¹ where
  involutive := inv_inv
  N_bar_self_unit _ := by simp
  isUnit _ _ _ := by
    rw [ofTwistingCocycle_F]
    exact Units.isUnit _

/-- The zigzag scalar of `g` for the F-symbols of a `3`-cocycle `ω` is `ω(g⁻¹, g, g⁻¹)⁻¹`. -/
@[simp]
theorem scalar_ofTwistingCocycle (g : G) :
    (isDuality_ofTwistingCocycle c).scalar g =
      (c.ω (.ofMul g⁻¹) (.ofMul g) (.ofMul g⁻¹))⁻¹ := by
  let h := isDuality_ofTwistingCocycle c
  exact Units.ext <| (h.F_unit_eq_scalar (a' := g⁻¹) rfl ⟨0, h.N_bar_self_unit_pos rfl⟩
    ⟨0, h.N_self_bar_unit_pos rfl⟩).symm.trans (ofTwistingCocycle_F ..)

/-- The zigzag scalar of `g` is also `ω(g, g⁻¹, g)`. -/
private theorem ω_eq_scalar (g : G) :
    c.ω (.ofMul g) (.ofMul g⁻¹) (.ofMul g) = (isDuality_ofTwistingCocycle c).scalar g :=
  (eq_inv_of_mul_eq_one_left (c.ω_mul_ω_neg_eq_one (.ofMul g))).trans
    (scalar_ofTwistingCocycle c g).symm

/-- The zigzag scalars of `g` and `g⁻¹` for the F-symbols of a `3`-cocycle are inverse to each
other. -/
theorem scalar_inv_ofTwistingCocycle (g : G) :
    (isDuality_ofTwistingCocycle c).scalar g⁻¹ =
      ((isDuality_ofTwistingCocycle c).scalar g)⁻¹ := by
  rw [scalar_ofTwistingCocycle c g⁻¹, inv_inv, ω_eq_scalar]

/-- The entry of the matrix `Ρ^{ghl}` of the rotation for the F-symbols of a `3`-cocycle `ω` is
`ω(g, g⁻¹, g) ω(g⁻¹, g, h) ω(g⁻¹, l, l⁻¹)`. The labels `g'` and `l'` are the inverses of `g` and
`l`; they are variables, so that the lemma also applies to `g⁻¹` and its inverse `g`. -/
@[simp]
theorem rotation_ofTwistingCocycle {g g' l l' : G} (hg : g⁻¹ = g') (hl : l⁻¹ = l') (b : G)
    (i : Fin ((FusionRules.ofMul G).N g b l)) (m : Fin ((FusionRules.ofMul G).N b l' g')) :
    (isDuality_ofTwistingCocycle c).rotation hg hl b i m =
      ↑(c.ω (.ofMul g) (.ofMul g') (.ofMul g) * c.ω (.ofMul g') (.ofMul g) (.ofMul b) *
        c.ω (.ofMul g') (.ofMul l) (.ofMul l')) := by
  let h := isDuality_ofTwistingCocycle c
  subst hg hl
  obtain rfl := FusionRules.mul_eq_of_ofMul i
  -- The fusion space of the sum has rank one.
  have hN : (FusionRules.ofMul G).N g⁻¹ (g * b) b = 1 := by simp
  rw [h.rotation_apply rfl rfl b ⟨0, h.N_bar_self_unit_pos rfl⟩ ⟨0, h.N_self_bar_unit_pos rfl⟩]
  simp only [ofTwistingCocycle_Finv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hN,
    one_smul, scalar_ofTwistingCocycle, inv_inv, Units.val_mul, mul_assoc]

/-- The product of the six values of a `3`-cocycle which the rotation matrices `Ρ^{ghl}`,
`Ρ^{hl⁻¹g⁻¹}` and `Ρ^{l⁻¹gh⁻¹}` contain besides the zigzag scalars is `1`. -/
private theorem ω_rotation_mul_eq_one {I : Type*} [AddGroup I] {R : Type*} [CommMonoid R]
    (c : TwistingCocycle I R) (x y : I) :
    c.ω (-x) x y * c.ω (-x) (x + y) (-(x + y)) *
      (c.ω (-y) y (-(x + y)) * c.ω (-y) (-x) x) *
        (c.ω (x + y) (-(x + y)) x * c.ω (x + y) (-y) y) = 1 := by
  have h₁ := c.cocycle (-x) x y (-y + -x)
  have h₂ := c.cocycle (-y) y (-y + -x) x
  have h₃ := c.cocycle (x + y) (-y + -x) x y
  have h₄ := c.cocycle x y (-y + -x) (x + y)
  have h₅ := c.cocycle y (-y + -x) x y
  have h₆ := c.cocycle x (-x) x y
  have h₇ := c.ω_mul_ω_neg_eq_one x
  have h₈ := c.ω_mul_ω_neg_eq_one y
  simp only [add_assoc, neg_add_rev, add_neg_cancel, neg_add_cancel, add_neg_cancel_left,
    neg_add_cancel_left, add_zero, c.ω_zero_left, c.ω_zero_right, c.ω_zero, one_mul, mul_one]
    at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  replace h₁ := congrArg Additive.ofMul h₁
  replace h₂ := congrArg Additive.ofMul h₂
  replace h₃ := congrArg Additive.ofMul h₃
  replace h₄ := congrArg Additive.ofMul h₄
  replace h₅ := congrArg Additive.ofMul h₅
  replace h₆ := congrArg Additive.ofMul h₆
  replace h₇ := congrArg Additive.ofMul h₇
  replace h₈ := congrArg Additive.ofMul h₈
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_one] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ⊢
  linear_combination (norm := abel) -h₁ - h₂ - h₃ + h₄ + h₅ + h₆ + h₇ + h₈

/-- **The matrix of the double dual** for the F-symbols of a `3`-cocycle on a group is
`D^{gh}_l = s_l / (s_g s_h)`, with the zigzag scalars `s`. If `l ≠ g * h`, both sides are matrices
of size zero. -/
@[simp]
theorem doubleDual_ofTwistingCocycle (g h l : G) :
    (isDuality_ofTwistingCocycle c).doubleDual g h l =
      (↑((isDuality_ofTwistingCocycle c).scalar l / ((isDuality_ofTwistingCocycle c).scalar g *
        (isDuality_ofTwistingCocycle c).scalar h)) : R) • 1 := by
  ext i k
  obtain rfl := Subsingleton.elim i k
  obtain rfl := FusionRules.mul_eq_of_ofMul i
  -- The two intermediate fusion spaces have rank one.
  have h₁ : (FusionRules.ofMul G).N h (g * h)⁻¹ g⁻¹ = 1 := by
    rw [FusionRules.ofMul_N, ite_eq_left (by group)]
  have h₂ : (FusionRules.ofMul G).N (g * h)⁻¹ g h⁻¹ = 1 := by
    rw [FusionRules.ofMul_N, ite_eq_left (by group)]
  have hs : c.ω (.ofMul (g * h)⁻¹) (.ofMul (g * h)) (.ofMul (g * h)⁻¹) =
      ((isDuality_ofTwistingCocycle c).scalar (g * h))⁻¹ := by
    rw [scalar_ofTwistingCocycle, inv_inv]
  rw [IsDuality.doubleDual_eq, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq]
  simp only [Matrix.mul_apply, rotation_ofTwistingCocycle, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, h₁, h₂, one_smul, smul_eq_mul, mul_one, ← Units.val_mul]
  refine congrArg Units.val (Additive.ofMul.injective ?_)
  rw [ω_eq_scalar c g, ω_eq_scalar c h, hs, scalar_inv_ofTwistingCocycle c g,
    scalar_inv_ofTwistingCocycle c h, scalar_inv_ofTwistingCocycle c (g * h)]
  have key : c.ω (.ofMul g⁻¹) (.ofMul g) (.ofMul h) *
      c.ω (.ofMul g⁻¹) (.ofMul (g * h)) (.ofMul (g * h)⁻¹) *
        (c.ω (.ofMul h⁻¹) (.ofMul h) (.ofMul (g * h)⁻¹) *
          c.ω (.ofMul h⁻¹) (.ofMul g⁻¹) (.ofMul g)) *
        (c.ω (.ofMul (g * h)) (.ofMul (g * h)⁻¹) (.ofMul g) *
          c.ω (.ofMul (g * h)) (.ofMul h⁻¹) (.ofMul h)) = 1 :=
    ω_rotation_mul_eq_one c (.ofMul g) (.ofMul h)
  replace key := congrArg Additive.ofMul key
  simp only [ofMul_mul, ofMul_inv, ofMul_div, ofMul_one] at key ⊢
  linear_combination (norm := abel) key

/-- **Pivotal structures for a `3`-cocycle on a group.** Units `t_g` satisfy the equations for a
pivotal structure if and only if `g ↦ t_g / s_g` is multiplicative, where `s` are the zigzag
scalars. -/
theorem isPivotalScalar_ofTwistingCocycle_iff {t : G → Rˣ} :
    (isDuality_ofTwistingCocycle c).IsPivotalScalar t ↔
      (fun g ↦ t g / (isDuality_ofTwistingCocycle c).scalar g) ∈
        (FusionRules.ofMul G).characterGroup R := by
  rw [IsDuality.isPivotalScalar_iff, FusionRules.mem_characterGroup]
  refine forall₃_congr fun a b l ↦ forall_congr' fun hN ↦ ?_
  let i : Fin ((FusionRules.ofMul G).N a b l) := ⟨0, Nat.pos_of_ne_zero hN⟩
  -- Scalar matrices of size one are equal if and only if the scalars are.
  have hi (x y : Rˣ) : (x : R) • (1 : Matrix (Fin ((FusionRules.ofMul G).N a b l))
      (Fin ((FusionRules.ofMul G).N a b l)) R) = (y : R) • 1 ↔ x = y := by
    refine ⟨fun h ↦ Units.ext ?_, fun h ↦ by rw [h]⟩
    simpa using congrFun₂ h i i
  rw [doubleDual_ofTwistingCocycle, smul_smul, ← Units.val_mul, hi, div_mul_div_comm,
    div_eq_div_iff_mul_eq_mul, mul_div_assoc', div_eq_iff_eq_mul]
  exact eq_comm

end TauCeti.FSymbols
