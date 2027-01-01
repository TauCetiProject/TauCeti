/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.ClebschGordan
public import TauCeti.Algebra.TemperleyLieb.Category.Reflect

/-!
# Horizontal reflection of the Jones–Wenzl projections

Horizontal reflection reverses the order of the generators of the Temperley–Lieb algebra, so it
fixes the Jones–Wenzl projection `f_n` by uniqueness, when `[1], …, [n]` are units. Reflecting
Wenzl's recursion and the partial trace of `f_(n+1)`, in which the new strand is on the right,
gives their mirror images, in which it is on the left. The strands of the mirror images are
numbered `1 + n`, so that `of (1 + n) = of 1 ⊗ of n` holds by definition.

The number of points `(of n).as` is `n`, and `of a ⊗ of b` is `of (a + b)`, both by definition
(`TauCeti.TLCat.tensorObj_of`). The general lemmas on reflection are stated for the left-hand forms
and are used here for the right-hand ones. Rewriting cannot pass from one to the other, because
these objects occur in the types of the morphisms, so such lemmas are applied as terms to a
statement that is written out.

## Main results

* `TauCeti.TLCat.reflectHom_jonesWenzlHom`: horizontal reflection fixes `f_n`, when `[1], …, [n]`
  are units.
* `TauCeti.TLCat.jonesWenzlHom_one_add_one_add`: Wenzl's recursion for `f_(n+2)` with the new strand
  on the left, when `[1], …, [n + 2]` are units.
* `TauCeti.TLCat.coevaluation_comp_whiskerLeft_jonesWenzlHom_comp_evaluation`: closing the first
  strand of `f_(1+n)` gives `([n + 2] / [n + 1]) f_n`, when `[1], …, [n + 1]` are units.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

open TemperleyLieb

universe u

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

/-- **Horizontal reflection fixes `f_n`**, when `[1], …, [n]` are units. -/
theorem reflectHom_jonesWenzlHom (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    reflectHom n n (jonesWenzlHom δ n) = jonesWenzlHom δ n := by
  have hg (i : Fin (n - 1)) :
      reflectHom n n (jonesWenzlHom δ n) ≫ (TLAlg.e R δ i).asHom = 0 := by
    rw [← Fin.rev_rev i, ← TLAlg.reflectHom_asHom_e, ← reflectHom_comp,
      jonesWenzlHom_comp_asHom_e h, map_zero]
  -- `(𝟭 _).map` is the identity by definition (`Functor.id_map`).
  have hg' : reflectHom n n (jonesWenzlHom δ n) ≫ jonesWenzlHom δ n =
      reflectHom n n (jonesWenzlHom δ n) := comp_map_jonesWenzlHom (𝟭 _) _ hg
  refine eq_jonesWenzlHom_of_comp_asHom_e_eq_zero hg ?_
  rw [← (reflectHom n n).injective.eq_iff, reflectHom_comp, reflectHom_reflectHom,
    hg']

/-! ### Reflection of whiskered morphisms -/

/-- Reflection of a composite of three morphisms with known reflections. The numbers of points are
explicit variables, which rewriting with `reflectHom_comp` would replace by sums such as
`(of n ⊗ of 2).as`. -/
private theorem reflectHom_comp_comp {n m p q : ℕ} {x : (of n : TLCat R δ) ⟶ of m}
    {y : (of m : TLCat R δ) ⟶ of p} {z : (of p : TLCat R δ) ⟶ of q} {x' y' z'}
    (hx : reflectHom n m x = x') (hy : reflectHom m p y = y') (hz : reflectHom p q z = z') :
    reflectHom n q (x ≫ y ≫ z) = x' ≫ y' ≫ z' := by
  rw [reflectHom_comp, reflectHom_comp, hx, hy, hz]

/-- `reflectHom_whiskerLeft` between objects written as `of (b + k)`. -/
private theorem reflectHom_of_whiskerLeft (b : ℕ) {k l : ℕ} (x : (of k : TLCat R δ) ⟶ of l) :
    reflectHom (b + k) (b + l) (of b ◁ x : (of (b + k) : TLCat R δ) ⟶ of (b + l)) =
      eqToHom (congrArg of (Nat.add_comm b k)) ≫
        (reflectHom k l x ▷ of b : (of (k + b) : TLCat R δ) ⟶ of (l + b)) ≫
          eqToHom (congrArg of (Nat.add_comm l b)) :=
  -- `(of b ⊗ of k).as` is `b + k` and `(of k).as` is `k` by definition (`TLCat.tensorObj_of`).
  -- They type the morphisms, so they cannot be rewritten in the statement of the lemma.
  reflectHom_whiskerLeft (of b) x

/-- The reflection of `f_(n+1) ⊗ 1` is `1 ⊗ f_(1+n)`, up to transport, when `[1], …, [n + 1]` are
units. -/
private theorem reflectHom_jonesWenzlHom_whiskerRight
    (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k)) :
    reflectHom (n + 2) (n + 2) (jonesWenzlHom δ (n + 1) ▷ of 1) =
      eqToHom (congrArg of (by omega : n + 2 = 1 + (1 + n))) ≫
        (of 1 ◁ jonesWenzlHom δ (1 + n) : (of (1 + (1 + n)) : TLCat R δ) ⟶ of (1 + (1 + n))) ≫
          eqToHom (congrArg of (by omega : 1 + (1 + n) = n + 2)) := by
  have hc : jonesWenzlHom δ (1 + n) = eqToHom (congrArg of (Nat.add_comm 1 n)) ≫
      jonesWenzlHom δ (n + 1) ≫ eqToHom (congrArg of (Nat.add_comm n 1)) := by
    rw [eqToHom_naturality (jonesWenzlHom δ) (Nat.add_comm n 1), eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  -- `(of (n + 1) ⊗ of 1).as` is `n + 2` and `of 1 ⊗ of (n + 1)` is `of (1 + (n + 1))` by definition
  -- (`TLCat.tensorObj_of`). They type the morphisms, so they cannot be rewritten in the lemma.
  have hr : reflectHom (n + 2) (n + 2) (jonesWenzlHom δ (n + 1) ▷ of 1) =
      eqToHom (congrArg of (Nat.add_comm (n + 1) 1)) ≫
        (of 1 ◁ reflectHom (n + 1) (n + 1) (jonesWenzlHom δ (n + 1)) :
          (of (1 + (n + 1)) : TLCat R δ) ⟶ of (1 + (n + 1))) ≫
            eqToHom (congrArg of (Nat.add_comm 1 (n + 1))) :=
    reflectHom_whiskerRight (jonesWenzlHom δ (n + 1)) (of 1)
  rw [hr, reflectHom_jonesWenzlHom h, hc]
  simp only [MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

/-! ### The mirror images of the recursion and of the partial trace -/

/-- **Wenzl's recursion with the new strand on the left**, when `[1], …, [n + 2]` are units. -/
theorem jonesWenzlHom_one_add_one_add (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) :
    (jonesWenzlHom δ (1 + (1 + n)) : (of 1 ⊗ (of 1 ⊗ of n) : TLCat R δ) ⟶ _) =
      of 1 ◁ jonesWenzlHom δ (1 + n) -
        (qInt R δ (n + 1) * Ring.inverse (qInt R δ (n + 2))) •
          (of 1 ◁ jonesWenzlHom δ (1 + n) ≫
            ((α_ (of 1) (of 1) (of n)).inv ≫ (ε_ (of 1) (of 1) ≫ η_ (of 1) (of 1)) ▷ of n ≫
              (α_ (of 1) (of 1) (of n)).hom) ≫ of 1 ◁ jonesWenzlHom δ (1 + n)) := by
  have h₀ : 1 + (1 + n) = n + 2 := by omega
  have hf := reflectHom_jonesWenzlHom_whiskerRight (isUnit_qInt_of_le (Nat.le_succ (n + 1)) h)
  have hc : reflectHom 2 2 (cap ≫ cup : (of 2 : TLCat R δ) ⟶ of 2) = cap ≫ cup := by simp
  have hp : fusionCap δ n ≫ fusionCup δ n = jonesWenzlHom δ (n + 1) ▷ of 1 ≫
      (of n ◁ (cap ≫ cup) : (of (n + 2) : TLCat R δ) ⟶ of (n + 2)) ≫
        jonesWenzlHom δ (n + 1) ▷ of 1 := by
    simp only [fusionCap_def, fusionCup_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hr := congrArg (reflectHom (n + 2) (n + 2))
    (eq_sub_of_add_eq' (jonesWenzlHom_whiskerRight_eq_add (δ := δ) n).symm)
  rw [hp, map_sub, map_smul, reflectHom_jonesWenzlHom h] at hr
  have hr' := congrArg (eqToHom (congrArg of h₀) ≫ · ≫ eqToHom (congrArg of h₀.symm)) <|
    hr.trans <| congrArg₂ (· - ·) hf <| congrArg (_ • ·) <|
      reflectHom_comp_comp hf (reflectHom_of_whiskerLeft n (cap ≫ cup)) hf
  rw [hc, eqToHom_naturality (jonesWenzlHom δ) h₀.symm] at hr'
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id] at hr'
  simp only [coevaluation_one, evaluation_one, associator_hom, associator_inv, Category.assoc]
  -- The goal is over `of 1 ⊗ (of 1 ⊗ of n)` and `hr'` over `of (1 + (1 + n))`, which agree by
  -- definition (`TLCat.tensorObj_of`).
  exact hr'

/-- **Closing the first strand** of `f_(1+n)` gives `([n + 2] / [n + 1]) f_n`, when
`[1], …, [n + 1]` are units. This is the mirror image of `fusionCup_comp_fusionCap`. -/
theorem coevaluation_comp_whiskerLeft_jonesWenzlHom_comp_evaluation
    (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k)) :
    (λ_ (of n)).inv ≫ η_ (of 1) (of 1) ▷ of n ≫ (α_ (of 1) (of 1) (of n)).hom ≫
      of 1 ◁ jonesWenzlHom δ (1 + n) ≫ (α_ (of 1) (of 1) (of n)).inv ≫
        ε_ (of 1) (of 1) ▷ of n ≫ (λ_ (of n)).hom =
      (qInt R δ (n + 2) * Ring.inverse (qInt R δ (n + 1))) • jonesWenzlHom δ n := by
  have hn := isUnit_qInt_of_le n.le_succ h
  have hr : (of n ◁ cup : (of n : TLCat R δ) ⟶ of (n + 2)) ≫ jonesWenzlHom δ (n + 1) ▷ of 1 ≫
      (of n ◁ cap : (of (n + 2) : TLCat R δ) ⟶ of n) =
        (qInt R δ (n + 2) * Ring.inverse (qInt R δ (n + 1))) • jonesWenzlHom δ n := by
    rw [← fusionCup_comp_fusionCap h, fusionCup_def, Category.assoc,
      jonesWenzlHom_whiskerRight_comp_fusionCap hn, fusionCap_def]
  have hr' := congrArg (reflectHom n n) hr
  rw [map_smul, reflectHom_jonesWenzlHom hn] at hr'
  rw [← hr']
  -- The goal is over tensor products of the objects `of _` and the reflected composite over `of` of
  -- the sums, which agree by definition (`TLCat.tensorObj_of`).
  refine .trans ?_ (reflectHom_comp_comp (reflectHom_of_whiskerLeft n cup)
    (reflectHom_jonesWenzlHom_whiskerRight h) (reflectHom_of_whiskerLeft n cap)).symm
  simp only [reflectHom_cap, reflectHom_cup, coevaluation_one, evaluation_one, associator_hom,
    associator_inv, leftUnitor_hom, leftUnitor_inv, Category.assoc, eqToHom_trans_assoc]

end TauCeti.TLCat
