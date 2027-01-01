/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Reflect
public import TauCeti.Algebra.TemperleyLieb.Category.MiddleCap

/-!
# Cups and caps between two Jones–Wenzl projections

Write `f_n` for the Jones–Wenzl projection. This file studies the two morphisms

* `P = (f_(a+1) ⊗ f_(b+1)) ≫ (1_a ⊗ cap ⊗ 1_b)`, from `(a + 1) + (b + 1)` points to `a + b` points,
* `I = (1_a ⊗ cup ⊗ 1_b) ≫ (f_(a+1) ⊗ f_(b+1))`, from `a + b` points to `(a + 1) + (b + 1)` points,

which peel the tensor product `f_a ⊗ f_b` off `f_(a+1) ⊗ f_(b+1)`. For `b = 0` they are the
morphisms `TauCeti.TLCat.fusionCap` and `TauCeti.TLCat.fusionCup` of the rule for one strand.

The composite `I ≫ P` is an endomorphism of `a + b` points. Expanding `f_(a+1)` and `f_(b+1)` by
Wenzl's recursion, on the right for the first and on the left for the second, gives a recursion for
it in `a` and `b`: with `P'` and `I'` the morphisms for `a - 1` and `b - 1`, and when
`[1], …, [a + 1]` and `[1], …, [b + 1]` are units,

`[a + 1] [b + 1] (I ≫ P) = [a + b + 2] (f_a ⊗ f_b) + [a] [b] (P' ≫ I')`,

where the last term is absent if `a = 0` or `b = 0`. Division is `Ring.inverse`, as in the
definition of `f_n`.

The objects `of a ⊗ of b` and `of (a + b)` agree by definition (`TauCeti.TLCat.tensorObj_of`), but
rewriting does not identify them. Where a composite passes through both forms, the associativity
and unit laws are therefore applied as terms, not by rewriting.

## Main definitions

* `TauCeti.TLCat.fusionCapMid δ a b`, `TauCeti.TLCat.fusionCupMid δ a b`: the morphisms `P` and `I`.

## Main results

* `TauCeti.TLCat.fusionCupMid_comp_fusionCapMid_zero_left`,
  `TauCeti.TLCat.fusionCupMid_comp_fusionCapMid_zero_right`,
  `TauCeti.TLCat.fusionCupMid_comp_fusionCapMid_succ_succ`: the recursion for `I ≫ P`, when
  `[1], …, [a + 1]` and `[1], …, [b + 1]` are units.
* `TauCeti.TLCat.exists_tensorHom_jonesWenzlHom_comp_asHom_e_eq`: `f_(a+1) ⊗ f_(b+1)` followed by a
  generator factors through `P`, under the same hypotheses.
  `TauCeti.TLCat.comp_asHom_e_eq_zero_of_comp_fusionCapMid_eq_zero`: so a morphism that absorbs
  `f_(a+1) ⊗ f_(b+1)` and is killed by `P` is killed by every generator.
* `TauCeti.TLCat.exists_comp_tensorHom_jonesWenzlHom_eq`: a morphism from fewer than `a + b + 2`
  points followed by `f_(a+1) ⊗ f_(b+1)` factors through `I`, under the same hypotheses.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing

namespace TauCeti.TLCat

open TemperleyLieb

universe u

variable {R : Type u} [CommRing R] {δ : R} {a b : ℕ}

/-! ### The two morphisms -/

variable (δ) in
/-- The morphism `(f_(a+1) ⊗ f_(b+1)) ≫ (1_a ⊗ cap ⊗ 1_b)` from `(a + 1) + (b + 1)` points to
`a + b` points. The transport writes `b + 1` as `1 + b`, so that the first strand of the second
factor is a tensor factor. -/
noncomputable def fusionCapMid (a b : ℕ) :
    (of (a + 1) ⊗ of (b + 1) : TLCat R δ) ⟶ of a ⊗ of b :=
  (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (b + 1)) ≫
    of (a + 1) ◁ eqToHom (congrArg of (Nat.add_comm b 1)) ≫ capMid (of 1) (of 1) (of a) (of b)

variable (δ) in
/-- The morphism `(1_a ⊗ cup ⊗ 1_b) ≫ (f_(a+1) ⊗ f_(b+1))` from `a + b` points to
`(a + 1) + (b + 1)` points. The transport writes `b + 1` as `1 + b`, as in `fusionCapMid`. -/
noncomputable def fusionCupMid (a b : ℕ) :
    (of a ⊗ of b : TLCat R δ) ⟶ of (a + 1) ⊗ of (b + 1) :=
  cupMid (of 1) (of 1) (of a) (of b) ≫
    of (a + 1) ◁ eqToHom (congrArg of (Nat.add_comm 1 b)) ≫
      (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (b + 1))

theorem fusionCapMid_def (a b : ℕ) :
    fusionCapMid δ a b = (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (b + 1)) ≫
      of (a + 1) ◁ eqToHom (congrArg of (Nat.add_comm b 1)) ≫
        capMid (of 1) (of 1) (of a) (of b) :=
  (rfl)

theorem fusionCupMid_def (a b : ℕ) :
    fusionCupMid δ a b = cupMid (of 1) (of 1) (of a) (of b) ≫
      of (a + 1) ◁ eqToHom (congrArg of (Nat.add_comm 1 b)) ≫
        (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (b + 1)) :=
  (rfl)

/-! ### No strand beyond the cap on the right -/

/-- `f_a ⊗ f_1` is `f_a ⊗ 1`. -/
private theorem tensorHom_jonesWenzlHom_one (a : ℕ) :
    (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ (0 + 1)) = jonesWenzlHom δ a ▷ of 1 :=
  -- `0 + 1` is `1` by evaluation. It occurs in the type of the second factor, so it cannot be
  -- rewritten there.
  (congrArg (_ ⊗ₘ ·) jonesWenzlHom_one).trans (tensorHom_id _ _)

/-- For `b = 0` the morphism `P` is the projection of the rule for one strand. -/
@[simp]
theorem fusionCapMid_zero_right (a : ℕ) : fusionCapMid δ a 0 = fusionCap δ a := by
  rw [fusionCapMid_def, capMid_of_zero, tensorHom_jonesWenzlHom_one, fusionCap_def]
  simp only [Nat.add_zero, eqToHom_refl, MonoidalCategory.whiskerLeft_id]
  exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- For `b = 0` the morphism `I` is the inclusion of the rule for one strand. -/
@[simp]
theorem fusionCupMid_zero_right (a : ℕ) : fusionCupMid δ a 0 = fusionCup δ a := by
  rw [fusionCupMid_def, cupMid_of_zero, tensorHom_jonesWenzlHom_one, fusionCup_def]
  simp only [Nat.add_zero, eqToHom_refl, MonoidalCategory.whiskerLeft_id]
  exact congrArg (_ ≫ ·) (Category.id_comp _)

/-! ### Absorption of the projections -/

/-- `f_a ⊗ f_b` is compatible with a transport of the second factor. -/
private theorem tensorHom_jonesWenzlHom_comp_eqToHom (a : ℕ) {b c : ℕ} (h : b = c) :
    (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b) ≫ of a ◁ eqToHom (congrArg of h) =
      of a ◁ eqToHom (congrArg of h) ≫ (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ c) := by
  subst h
  simp

/-- `P` with the transport in front of the projections. -/
private theorem fusionCapMid_eq_eqToHom_comp (a b : ℕ) :
    fusionCapMid δ a b = of (a + 1) ◁ eqToHom (congrArg of (Nat.add_comm b 1)) ≫
      (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (1 + b)) ≫
        capMid (of 1) (of 1) (of a) (of b) := by
  rw [fusionCapMid_def, ← Category.assoc,
    tensorHom_jonesWenzlHom_comp_eqToHom _ (Nat.add_comm b 1), Category.assoc]

/-- `P` absorbs `f_(a+1) ⊗ f_(b+1)`, when `[1], …, [a]` and `[1], …, [b]` are units. -/
@[reassoc]
theorem tensorHom_jonesWenzlHom_comp_fusionCapMid
    (ha : ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k)) :
    (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (b + 1)) ≫ fusionCapMid δ a b =
      fusionCapMid δ a b := by
  rw [fusionCapMid_def,
    tensorHom_jonesWenzlHom_comp_self_assoc (a := a + 1) (b := b + 1) ha hb]

/-- `I` absorbs `f_(a+1) ⊗ f_(b+1)`, when `[1], …, [a]` and `[1], …, [b]` are units. -/
@[reassoc]
theorem fusionCupMid_comp_tensorHom_jonesWenzlHom
    (ha : ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k)) :
    fusionCupMid δ a b ≫ (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (b + 1)) =
      fusionCupMid δ a b := by
  rw [fusionCupMid_def, Category.assoc, Category.assoc,
    tensorHom_jonesWenzlHom_comp_self (a := a + 1) (b := b + 1) ha hb]

/-- `f_(a+b+2)` followed by `P` is zero, when `[1], …, [a + b + 2]` are units, because `P` has fewer
points in its target. -/
@[reassoc]
theorem jonesWenzlHom_comp_fusionCapMid_eq_zero
    (h : ∀ k ∈ Finset.Icc 1 (a + 1 + (b + 1)), IsUnit (qInt R δ k)) :
    jonesWenzlHom δ (a + 1 + (b + 1)) ≫ fusionCapMid δ a b = 0 :=
  jonesWenzlHom_comp_eq_zero (b := a + b) h (by omega) _

/-- `I` followed by `f_(a+b+2)` is zero, when `[1], …, [a + b + 2]` are units, because `I` has fewer
points in its source. -/
@[reassoc]
theorem fusionCupMid_comp_jonesWenzlHom_eq_zero
    (h : ∀ k ∈ Finset.Icc 1 (a + 1 + (b + 1)), IsUnit (qInt R δ k)) :
    fusionCupMid δ a b ≫ jonesWenzlHom δ (a + 1 + (b + 1)) = 0 :=
  comp_jonesWenzlHom_eq_zero (a := a + b) h (by omega) _

/-- `P` absorbs `f_a ⊗ f_b`, when `[1], …, [a - 1]` and `[1], …, [b + 1]` are units. -/
@[reassoc]
theorem fusionCapMid_comp_tensorHom_jonesWenzlHom
    (ha : ∀ k ∈ Finset.Icc 1 (a - 1), IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b + 1), IsUnit (qInt R δ k)) :
    fusionCapMid δ a b ≫ (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b) = fusionCapMid δ a b := by
  have hb' : ∀ k ∈ Finset.Icc 1 (1 + b), IsUnit (qInt R δ k) := Nat.add_comm b 1 ▸ hb
  have hn : (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (1 + b) :
        (of a ⊗ of 1) ⊗ (of 1 ⊗ of b) ⟶ (of a ⊗ of 1) ⊗ (of 1 ⊗ of b)) ≫
      (jonesWenzlHom δ a ▷ of 1 ⊗ₘ of 1 ◁ jonesWenzlHom δ b) =
        (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (1 + b)) := by
    rw [tensorHom_comp_tensorHom]
    exact congrArg₂ (· ⊗ₘ ·) (jonesWenzlHom_comp_jonesWenzlHom_whiskerRight (b := 1) ha)
      (jonesWenzlHom_comp_whiskerLeft_jonesWenzlHom hb')
  rw [fusionCapMid_eq_eqToHom_comp, Category.assoc, Category.assoc, ← capMid_naturality]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hn))

/-- `I` absorbs `f_a ⊗ f_b`, when `[1], …, [a - 1]` and `[1], …, [b + 1]` are units. -/
@[reassoc]
theorem tensorHom_jonesWenzlHom_comp_fusionCupMid
    (ha : ∀ k ∈ Finset.Icc 1 (a - 1), IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b + 1), IsUnit (qInt R δ k)) :
    (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b) ≫ fusionCupMid δ a b = fusionCupMid δ a b := by
  have hb' : ∀ k ∈ Finset.Icc 1 (1 + b), IsUnit (qInt R δ k) := Nat.add_comm b 1 ▸ hb
  have hn : (jonesWenzlHom δ a ▷ of 1 ⊗ₘ of 1 ◁ jonesWenzlHom δ b) ≫
      (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (1 + b) :
        (of a ⊗ of 1) ⊗ (of 1 ⊗ of b) ⟶ (of a ⊗ of 1) ⊗ (of 1 ⊗ of b)) =
        (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (1 + b)) := by
    rw [tensorHom_comp_tensorHom]
    exact congrArg₂ (· ⊗ₘ ·) (jonesWenzlHom_whiskerRight_comp_jonesWenzlHom (b := 1) ha)
      (whiskerLeft_jonesWenzlHom_comp_jonesWenzlHom hb')
  rw [fusionCupMid_def, ← tensorHom_jonesWenzlHom_comp_eqToHom _ (Nat.add_comm 1 b),
    ← cupMid_naturality_assoc]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hn))

/-! ### The composite through `(a + 1) + (b + 1)` points -/

/-- The composite `I ≫ P` without transports, when `[1], …, [a]` and `[1], …, [b]` are units. -/
private theorem fusionCupMid_comp_fusionCapMid_eq
    (ha : ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k)) :
    fusionCupMid δ a b ≫ fusionCapMid δ a b = cupMid (of 1) (of 1) (of a) (of b) ≫
      (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (1 + b)) ≫
        capMid (of 1) (of 1) (of a) (of b) := by
  -- Absorption: only one copy of the projections remains.
  have habs : fusionCupMid δ a b ≫ fusionCapMid δ a b = cupMid (of 1) (of 1) (of a) (of b) ≫
      of (a + 1) ◁ eqToHom (congrArg of (Nat.add_comm 1 b)) ≫ fusionCapMid δ a b := by
    rw [fusionCupMid_def, Category.assoc, Category.assoc,
      tensorHom_jonesWenzlHom_comp_fusionCapMid ha hb]
  -- Transport: the two transports are inverse to each other.
  rw [habs, fusionCapMid_eq_eqToHom_comp]
  simp only [whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- For `a = 0`, `I ≫ P = ([b + 2] / [b + 1]) (f_0 ⊗ f_b)`, when `[1], …, [b + 1]` are units. -/
@[reassoc]
theorem fusionCupMid_comp_fusionCapMid_zero_left
    (hb : ∀ k ∈ Finset.Icc 1 (b + 1), IsUnit (qInt R δ k)) :
    fusionCupMid δ 0 b ≫ fusionCapMid δ 0 b =
      (qInt R δ (b + 2) * Ring.inverse (qInt R δ (b + 1))) •
        (jonesWenzlHom δ 0 ⊗ₘ jonesWenzlHom δ b) := by
  have hk := cupMid_comp_whiskerRight_tensorHom_comp_capMid (X := of 1) (Y := of 1) (B := of b)
    (𝟙 (of 0 : TLCat R δ)) (jonesWenzlHom δ (1 + b))
  rw [coevaluation_comp_whiskerLeft_jonesWenzlHom_comp_evaluation hb, tensorHom_smul,
    id_whiskerRight] at hk
  rw [fusionCupMid_comp_fusionCapMid_eq (by simp)
    (isUnit_qInt_of_le b.le_succ hb), jonesWenzlHom_zero, ← hk]
  -- The first factor is `f_1` on the left and `𝟙 (of 0 ⊗ of 1)` on the right, and `of 0 ⊗ of 1` is
  -- `of 1` by definition (`TLCat.tensorObj_of`).
  congr 3
  exact jonesWenzlHom_one

/-- For `b = 0`, `I ≫ P = ([a + 2] / [a + 1]) (f_a ⊗ f_0)`, when `[1], …, [a + 1]` are units. -/
@[reassoc]
theorem fusionCupMid_comp_fusionCapMid_zero_right
    (ha : ∀ k ∈ Finset.Icc 1 (a + 1), IsUnit (qInt R δ k)) :
    fusionCupMid δ a 0 ≫ fusionCapMid δ a 0 =
      (qInt R δ (a + 2) * Ring.inverse (qInt R δ (a + 1))) •
        (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ 0) := by
  have h : (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ 0) = jonesWenzlHom δ a := by
    rw [jonesWenzlHom_zero, tensorHom_id]
    -- `of a ⊗ of 0` is `of a` by definition (`TLCat.tensorObj_of`).
    exact whiskerRight_of_zero _
  rw [h, fusionCapMid_zero_right, fusionCupMid_zero_right]
  exact fusionCup_comp_fusionCap ha

/-- Wenzl's recursion for `f_(a+2)`, with associators, as an endomorphism of
`(of a ⊗ of 1) ⊗ of 1`. -/
private theorem jonesWenzlHom_add_two_tensor (a : ℕ) :
    (jonesWenzlHom δ (a + 2) :
        (of a ⊗ of 1 : TLCat R δ) ⊗ of 1 ⟶ (of a ⊗ of 1) ⊗ of 1) =
      jonesWenzlHom δ (a + 1) ▷ of 1 - (qInt R δ (a + 1) * Ring.inverse (qInt R δ (a + 2))) •
        (jonesWenzlHom δ (a + 1) ▷ of 1 ≫ ((α_ (of a) (of 1) (of 1)).hom ≫
          of a ◁ (ε_ (of 1) (of 1) ≫ η_ (of 1) (of 1)) ≫ (α_ (of a) (of 1) (of 1)).inv) ≫
            jonesWenzlHom δ (a + 1) ▷ of 1) := by
  rw [eq_sub_iff_add_eq']
  refine .trans ?_ (jonesWenzlHom_whiskerRight_eq_add a).symm
  simp only [fusionCap_def, fusionCup_def, associator_hom, associator_inv, tensorObj_of,
    eqToHom_refl, Category.id_comp, Category.comp_id, coevaluation_one, evaluation_one,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The composite of `f_(a+2) ⊗ f_(1+(1+b))` with a middle cup and a middle cap, by Wenzl's
recursion on both factors, when `[1], …, [a]` and `[1], …, [b + 2]` are units. -/
private theorem cupMid_comp_tensorHom_jonesWenzlHom_comp_capMid
    (ha : ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b + 2), IsUnit (qInt R δ k)) :
    cupMid (of 1) (of 1) (of a ⊗ of 1) (of 1 ⊗ of b) ≫
      (jonesWenzlHom δ (a + 2) ⊗ₘ jonesWenzlHom δ (1 + (1 + b))) ≫
        capMid (of 1) (of 1) (of a ⊗ of 1) (of 1 ⊗ of b) =
      (qInt R δ (b + 3) * Ring.inverse (qInt R δ (b + 2))) •
          (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (1 + b)) -
        (qInt R δ (a + 1) * Ring.inverse (qInt R δ (a + 2))) •
          ((jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (1 + b)) -
            (qInt R δ (b + 1) * Ring.inverse (qInt R δ (b + 2))) •
              ((jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (1 + b)) ≫
                (capMid (of 1) (of 1) (of a) (of b) ≫ cupMid (of 1) (of 1) (of a) (of b)) ≫
                  (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (1 + b)))) := by
  have hr := coevaluation_comp_whiskerLeft_jonesWenzlHom_comp_evaluation (n := 1 + b)
    (δ := δ) (isUnit_qInt_of_le (by omega) hb)
  rw [show 1 + b + 2 = b + 3 by omega, show 1 + b + 1 = b + 2 by omega] at hr
  exact cupMid_comp_tensorHom_comp_capMid_of_recursion (A := of a) (B := of b) (V := of 1)
    (p := jonesWenzlHom δ (a + 1)) (q := jonesWenzlHom δ (1 + b))
    (jonesWenzlHom_comp_self (n := a + 1) ha)
    (jonesWenzlHom_add_two_tensor a) (jonesWenzlHom_one_add_one_add hb) hr

/-- `cupMid_comp_tensorHom_jonesWenzlHom_comp_capMid` with `c` strands in place of `1 + b`. -/
private theorem cupMid_comp_tensorHom_jonesWenzlHom_comp_capMid_of_eq
    (ha : ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b + 2), IsUnit (qInt R δ k)) {c : ℕ} (hc : c = 1 + b) :
    cupMid (of 1) (of 1) (of (a + 1)) (of c) ≫
      (jonesWenzlHom δ (a + 2) ⊗ₘ jonesWenzlHom δ (1 + c)) ≫
        capMid (of 1) (of 1) (of (a + 1)) (of c) =
      (qInt R δ (b + 3) * Ring.inverse (qInt R δ (b + 2))) •
          (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ c) -
        (qInt R δ (a + 1) * Ring.inverse (qInt R δ (a + 2))) •
          ((jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ c) -
            (qInt R δ (b + 1) * Ring.inverse (qInt R δ (b + 2))) •
              (((jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ c) ≫
                of (a + 1) ◁ eqToHom (congrArg of hc) ≫ capMid (of 1) (of 1) (of a) (of b)) ≫
              cupMid (of 1) (of 1) (of a) (of b) ≫ of (a + 1) ◁ eqToHom (congrArg of hc.symm) ≫
                (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ c))) := by
  subst hc
  refine (cupMid_comp_tensorHom_jonesWenzlHom_comp_capMid ha hb).trans ?_
  simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.assoc]
  -- What remains are two identities of `of (a + 1) ⊗ of (1 + b)`, which is
  -- `(of a ⊗ of 1) ⊗ (of 1 ⊗ of b)` by definition (`TLCat.tensorObj_of`).
  congr 5
  exact (congrArg (capMid (of 1) (of 1) (of a) (of b) ≫ cupMid (of 1) (of 1) (of a) (of b) ≫ ·)
    (Category.id_comp (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (1 + b)))).symm.trans
      (Category.id_comp _).symm

/-- **The recursion for `I ≫ P`**: writing `P'` and `I'` for the morphisms `fusionCapMid δ a b` and
`fusionCupMid δ a b`, the composite for `a + 1` and `b + 1` is
`([a + b + 4] (f_(a+1) ⊗ f_(b+1)) + [a + 1] [b + 1] (P' ≫ I')) / ([a + 2] [b + 2])`, when
`[1], …, [a + 2]` and `[1], …, [b + 2]` are units. -/
@[reassoc]
theorem fusionCupMid_comp_fusionCapMid_succ_succ
    (ha : ∀ k ∈ Finset.Icc 1 (a + 2), IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b + 2), IsUnit (qInt R δ k)) :
    fusionCupMid δ (a + 1) (b + 1) ≫ fusionCapMid δ (a + 1) (b + 1) =
      (qInt R δ (a + b + 4) * Ring.inverse (qInt R δ (a + 2)) *
          Ring.inverse (qInt R δ (b + 2))) •
          (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (b + 1)) +
        (qInt R δ (a + 1) * qInt R δ (b + 1) * Ring.inverse (qInt R δ (a + 2)) *
            Ring.inverse (qInt R δ (b + 2))) • (fusionCapMid δ a b ≫ fusionCupMid δ a b) := by
  have hA := Ring.inverse_mul_cancel _ (ha (a + 2) (by simp))
  have hB := Ring.inverse_mul_cancel _ (hb (b + 2) (by simp))
  have hq := qInt_add_add_one δ (a + 1) (b + 2)
  rw [show a + 1 + (b + 2) + 1 = a + b + 4 by omega] at hq
  refine (fusionCupMid_comp_fusionCapMid_eq (isUnit_qInt_of_le (Nat.le_succ _) ha)
    (isUnit_qInt_of_le (Nat.le_succ _) hb)).trans
    ((cupMid_comp_tensorHom_jonesWenzlHom_comp_capMid_of_eq
      (isUnit_qInt_of_le (Nat.le_add_right a 2) ha) hb (Nat.add_comm b 1)).trans ?_)
  rw [← fusionCapMid_def, ← fusionCupMid_def]
  match_scalars
  · linear_combination
      (-(Ring.inverse (qInt R δ (a + 2)) * Ring.inverse (qInt R δ (b + 2)))) * hq -
        qInt R δ (b + 3) * Ring.inverse (qInt R δ (b + 2)) * hA +
          qInt R δ (a + 1) * Ring.inverse (qInt R δ (a + 2)) * hB
  · ring

/-! ### Generators -/

/-- `f_(a+1) ⊗ f_(b+1)` followed by a generator factors through `P`, when `[1], …, [a + 1]` and
`[1], …, [b + 1]` are units. It is zero unless the generator joins the two factors. -/
theorem exists_tensorHom_jonesWenzlHom_comp_asHom_e_eq
    (ha : ∀ k ∈ Finset.Icc 1 (a + 1), IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b + 1), IsUnit (qInt R δ k)) (i : Fin (a + 1 + (b + 1) - 1)) :
    ∃ y : (of a ⊗ of b : TLCat R δ) ⟶ of (a + 1 + (b + 1)),
      (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (b + 1)) ≫ (TLAlg.e R δ i).asHom =
        fusionCapMid δ a b ≫ y := by
  obtain ⟨i, hi⟩ := i
  obtain hlt | rfl | hgt := lt_trichotomy i a
  · refine ⟨0, ?_⟩
    have he := TLAlg.asHom_e_whiskerRight (R := R) (δ := δ) (n := a + 1) (b + 1) ⟨i, by omega⟩
    rw [Limits.comp_zero, ← he]
    refine (tensorHom_comp_whiskerRight _ _ _).trans ?_
    rw [jonesWenzlHom_comp_asHom_e ha, MonoidalPreadditive.zero_tensor]
  · refine ⟨cupMid (of 1) (of 1) (of i) (of b) ≫
      of (i + 1) ◁ eqToHom (congrArg of (Nat.add_comm 1 b)), ?_⟩
    have hc : i + 1 + (b + 1) = i + 1 + (1 + b) := by omega
    rw [fusionCapMid_def]
    simp only [Category.assoc, reassoc_of% (capMid_comp_cupMid (R := R) (δ := δ) i b),
      whiskerLeft_eqToHom]
    refine congrArg (_ ≫ ·) ?_
    have hcast := TLAlg.asHom_e_comp_eqToHom R δ _ hc ⟨i, by omega⟩
    refine .trans ?_ ((congrArg (· ≫ _) hcast).trans (Category.assoc _ _ _))
    rw [Category.assoc, eqToHom_trans, eqToHom_refl]
    exact (Category.comp_id _).symm
  · refine ⟨0, ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have he := TLAlg.whiskerLeft_asHom_e (R := R) (δ := δ) (a + 1) (k := b + 1) ⟨j, by omega⟩
    simp only [show a + j + 1 = a + 1 + j by omega]
    rw [Limits.comp_zero, ← he]
    refine (tensorHom_comp_whiskerLeft _ _ _).trans ?_
    rw [jonesWenzlHom_comp_asHom_e hb, MonoidalPreadditive.tensor_zero]

/-- A morphism that absorbs `f_(a+1) ⊗ f_(b+1)` and is killed by `P` is killed by every generator,
when `[1], …, [a + 1]` and `[1], …, [b + 1]` are units. -/
theorem comp_asHom_e_eq_zero_of_comp_fusionCapMid_eq_zero
    (ha : ∀ k ∈ Finset.Icc 1 (a + 1), IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b + 1), IsUnit (qInt R δ k))
    {X : TLCat R δ} {g : X ⟶ of (a + 1) ⊗ of (b + 1)}
    (hg : g ≫ (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (b + 1)) = g)
    (hP : g ≫ fusionCapMid δ a b = 0) (i : Fin (a + 1 + (b + 1) - 1)) :
    g ≫ (TLAlg.e R δ i).asHom = 0 := by
  obtain ⟨y, hy⟩ := exists_tensorHom_jonesWenzlHom_comp_asHom_e_eq ha hb i
  rw [← hg, Category.assoc, hy, ← Category.assoc, hP, Limits.zero_comp]

/-! ### Morphisms to `f_(a+1) ⊗ f_(b+1)` from fewer points -/

/-- A cup on two adjacent points among the first `A` of `A + B` is killed by `f_A ⊗ z`, when
`[1], …, [A]` are units. -/
private theorem cup_left_comp_tensorHom_jonesWenzlHom {A B i j : ℕ} (h : i + 2 + j = A + B)
    (hi : i + 2 ≤ A) (hA : ∀ k ∈ Finset.Icc 1 A, IsUnit (qInt R δ k))
    (z : (of B : TLCat R δ) ⟶ of B) :
    ((of i ◁ cup : (of i : TLCat R δ) ⟶ of (i + 2)) ▷ of j :
        (of (i + j) : TLCat R δ) ⟶ of (i + 2 + j)) ≫ eqToHom (congrArg of h) ≫
      (jonesWenzlHom δ A ⊗ₘ z : (of (A + B) : TLCat R δ) ⟶ of A ⊗ of B) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain rfl : j = k + B := by omega
  have hw := whiskerRight_tensor (of i ◁ cup : (of i : TLCat R δ) ⟶ of (i + 2)) (of k) (of B)
  have h0 : ((of i ◁ cup : (of i : TLCat R δ) ⟶ of (i + 2)) ▷ of k) ▷ of B ≫
      (jonesWenzlHom δ (i + 2 + k) ⊗ₘ z) = 0 := by
    have hz := comp_jonesWenzlHom_eq_zero (a := i + k) hA (by omega)
      ((of i ◁ cup : (of i : TLCat R δ) ⟶ of (i + 2)) ▷ of k)
    exact (whiskerRight_comp_tensorHom _ _ _).trans
      ((congrArg (· ⊗ₘ _) hz).trans (MonoidalPreadditive.zero_tensor _))
  rw [associator_hom, associator_inv] at hw
  refine (congrArg (· ≫ _) hw).trans ?_
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact (congrArg (_ ≫ ·) h0).trans Limits.comp_zero

/-- A cup on two adjacent points among the last `B` of `A + B` is killed by `z ⊗ f_B`, when
`[1], …, [B]` are units. -/
private theorem cup_right_comp_tensorHom_jonesWenzlHom {A B i j : ℕ} (h : i + 2 + j = A + B)
    (hi : A ≤ i) (hB : ∀ k ∈ Finset.Icc 1 B, IsUnit (qInt R δ k))
    (z : (of A : TLCat R δ) ⟶ of A) :
    ((of i ◁ cup : (of i : TLCat R δ) ⟶ of (i + 2)) ▷ of j :
        (of (i + j) : TLCat R δ) ⟶ of (i + 2 + j)) ≫ eqToHom (congrArg of h) ≫
      (z ⊗ₘ jonesWenzlHom δ B : (of (A + B) : TLCat R δ) ⟶ of A ⊗ of B) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain rfl : B = k + 2 + j := by omega
  have hw : (of (A + k) ◁ (cup : (of 0 : TLCat R δ) ⟶ of 2)) ▷ of j = ((α_ _ _ _).hom ▷ _ ≫
      (α_ _ _ _).hom) ≫ of A ◁ ((of k ◁ cup) ▷ of j) ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ _ := by
    rw [whiskerLeft_of_add]
    monoidal
  have h0 : of A ◁ ((of k ◁ cup : (of k : TLCat R δ) ⟶ of (k + 2)) ▷ of j) ≫
      (z ⊗ₘ jonesWenzlHom δ (k + 2 + j)) = 0 := by
    have hz := comp_jonesWenzlHom_eq_zero (a := k + j) hB (by omega)
      ((of k ◁ cup : (of k : TLCat R δ) ⟶ of (k + 2)) ▷ of j)
    exact (whiskerLeft_comp_tensorHom _ _ _).trans
      ((congrArg (_ ⊗ₘ ·) hz).trans (MonoidalPreadditive.tensor_zero _))
  simp only [associator_hom, associator_inv, eqToHom_whiskerRight, eqToHom_trans] at hw
  refine (congrArg (· ≫ _) hw).trans ?_
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact (congrArg (_ ≫ ·) h0).trans Limits.comp_zero

/-- A cup joining the last of `a + 1` points to the first of `b + 1`, followed by
`f_(a+1) ⊗ f_(b+1)`, is `I` up to transport. -/
private theorem cup_mid_comp_tensorHom_jonesWenzlHom (h : a + 2 + b = a + 1 + (b + 1)) :
    ((of a ◁ cup : (of a : TLCat R δ) ⟶ of (a + 2)) ▷ of b :
        (of (a + b) : TLCat R δ) ⟶ of (a + 2 + b)) ≫ eqToHom (congrArg of h) ≫
      (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (b + 1) :
        (of (a + 1 + (b + 1)) : TLCat R δ) ⟶ of (a + 1) ⊗ of (b + 1)) = fusionCupMid δ a b := by
  rw [fusionCupMid_def, cupMid_eq]
  simp only [whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc]

/-- **A morphism from fewer points followed by `f_(a+1) ⊗ f_(b+1)` factors through `I`**, when
`[1], …, [a + 1]` and `[1], …, [b + 1]` are units: such a morphism is a combination of morphisms
that end with a cup, and only the cups joining the two factors are not killed. -/
theorem exists_comp_tensorHom_jonesWenzlHom_eq {c : ℕ} (hc : c < a + 1 + (b + 1))
    (ha : ∀ k ∈ Finset.Icc 1 (a + 1), IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b + 1), IsUnit (qInt R δ k))
    (g : (of c : TLCat R δ) ⟶ of (a + 1 + (b + 1))) :
    ∃ y : (of c : TLCat R δ) ⟶ of a ⊗ of b,
      g ≫ (jonesWenzlHom δ (a + 1) ⊗ₘ jonesWenzlHom δ (b + 1)) = y ≫ fusionCupMid δ a b := by
  induction g using hom_cup_induction hc with
  | zero => exact ⟨0, by rw [Limits.zero_comp, Limits.zero_comp]⟩
  | add g g' hg hg' =>
    obtain ⟨y, hy⟩ := hg
    obtain ⟨y', hy'⟩ := hg'
    exact ⟨y + y', by rw [Preadditive.add_comp, Preadditive.add_comp, hy, hy']⟩
  | smul r g hg =>
    obtain ⟨y, hy⟩ := hg
    exact ⟨r • y, by rw [Linear.smul_comp, Linear.smul_comp, hy]⟩
  | cup i j h g =>
    simp only [Category.assoc]
    obtain hlt | rfl | hgt := lt_trichotomy i a
    · exact ⟨0, by rw [cup_left_comp_tensorHom_jonesWenzlHom h (by omega) ha, Limits.comp_zero,
        Limits.zero_comp]⟩
    · obtain rfl : j = b := by omega
      exact ⟨g, by rw [cup_mid_comp_tensorHom_jonesWenzlHom h]⟩
    · exact ⟨0, by rw [cup_right_comp_tensorHom_jonesWenzlHom h hgt hb, Limits.comp_zero,
        Limits.zero_comp]⟩

end TauCeti.TLCat
