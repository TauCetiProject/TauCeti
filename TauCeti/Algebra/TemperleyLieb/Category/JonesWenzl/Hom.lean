/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Dagger
public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl
public import TauCeti.CategoryTheory.Linear.Endomorphism
public import TauCeti.CategoryTheory.Linear.Karoubi
public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Basic
import TauCeti.Algebra.TemperleyLieb.Category.Adjoint
import TauCeti.Algebra.TemperleyLieb.EndomorphismAction

/-!
# The Jones–Wenzl objects and the morphisms between them

The Jones–Wenzl projection `f_n` is read here as an endomorphism `TauCeti.TLCat.jonesWenzlHom δ n`
of the object `of n` of the linear Temperley–Lieb category. When `[1], …, [n]` are units it is
idempotent, so it cuts out an object `X_n` of the idempotent completion
(`TauCeti.TLCat.jonesWenzlObj`). This file computes all morphisms between these objects:
`Hom(X_a, X_b) = 0` for `a ≠ b`, and `End(X_n)` consists of the scalars.

Both follow from one vanishing statement: `f_a` followed by any morphism to fewer than `a` points
is zero, and so is any morphism from fewer than `b` points followed by `f_b`. For a morphism to
`a - 2` points, adding a cup gives an endomorphism of `of a`, which `f_a` multiplies as a scalar;
closing the added strand gives the morphism multiplied by `δ`, and gives zero because `f_a` is
killed by the last cap. Here `a ≥ 2`, so `δ = [2]` is a unit.

## Main definitions

* `TauCeti.TLCat.jonesWenzlHom δ n`: the projection `f_n` as an endomorphism of `of n`.
* `TauCeti.TLCat.jonesWenzlObj n h`: the object `X_n` of the idempotent completion.
* `TauCeti.TLCat.endJonesWenzlObjEquiv n h`: the algebra isomorphism `R ≃ End(X_n)`.

## Main results

* `TauCeti.TLCat.verticalReflectHom_jonesWenzlHom`: vertical reflection fixes `f_n`. No unit
  hypothesis is needed.
* `TauCeti.TLCat.jonesWenzlHom_comp_tensorHom_jonesWenzlHom`,
  `TauCeti.TLCat.tensorHom_jonesWenzlHom_comp_jonesWenzlHom`: `f_(a+b)` absorbs `f_a ⊗ f_b` when
  `[1], …, [a + b]` are units.
* `TauCeti.TLCat.eq_jonesWenzlHom_of_comp_asHom_e_eq_zero`,
  `TauCeti.TLCat.eq_jonesWenzlHom_of_asHom_e_comp_eq_zero`: an endomorphism `g` of `of n` with
  `f_n ≫ g = f_n` which is killed by every generator placed after it is `f_n`, and so is one with
  `g ≫ f_n = f_n` which is killed by every generator placed before it. No unit hypothesis is needed.
* `TauCeti.TLCat.jonesWenzlHom_comp_eq_zero`, `TauCeti.TLCat.comp_jonesWenzlHom_eq_zero`: the
  vanishing of `f_a` followed by a morphism to fewer points when `[1], …, [a]` are units, and its
  mirror image.
* `TauCeti.TLCat.cup_comp_jonesWenzlHom_tensorHom_eq_zero`,
  `TauCeti.TLCat.cup_comp_tensorHom_jonesWenzlHom_eq_zero`: a cup on two adjacent points of one
  tensor factor is killed by the projection `f_n` on that factor, when `[1], …, [n]` are units,
  whatever the morphism on the other factor is. The mirror images, for caps, are
  `TauCeti.TLCat.jonesWenzlHom_tensorHom_comp_cap_eq_zero` and
  `TauCeti.TLCat.tensorHom_jonesWenzlHom_comp_cap_eq_zero`.
* `TauCeti.TLCat.comp_map_jonesWenzlHom`, `TauCeti.TLCat.map_jonesWenzlHom_comp`: a morphism killed
  by the generators is fixed by `f_n`, also after a linear functor.
* `TauCeti.TLCat.jonesWenzlObj_hom_eq_zero`: `Hom(X_a, X_b) = 0` for `a ≠ b`.
* `TauCeti.TLCat.endJonesWenzlObjEquiv_apply_asHom_f`,
  `TauCeti.TLCat.endJonesWenzlObjEquiv_symm_smul`: the scalar `r` acts on `X_n` as `r • f_n`, and
  every endomorphism of `X_n` is its scalar times `f_n`.
* `TauCeti.TLCat.isEmpty_jonesWenzlObj_iso`: over a nontrivial ring `X_a` and `X_b` are not
  isomorphic for `a ≠ b`.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, Corollary 2.4.7,
  p. 19, over the rational function field.
-/

public section

open CategoryTheory MonoidalCategory Idempotents

namespace TauCeti.TLCat

open TemperleyLieb

universe u

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

/-! ### The projection as a morphism -/

variable (δ) in
/-- The Jones–Wenzl projection `f_n`, as an endomorphism of the object `of n` of the linear
Temperley–Lieb category. -/
noncomputable def jonesWenzlHom (n : ℕ) : (of n : TLCat R δ) ⟶ of n :=
  (toTLAlg R δ n (jonesWenzl δ n)).asHom

/-- The morphism underlying the image of `f_n` in the diagram algebra is `jonesWenzlHom δ n`. -/
@[simp]
theorem asHom_toTLAlg_jonesWenzl (n : ℕ) :
    (toTLAlg R δ n (jonesWenzl δ n)).asHom = jonesWenzlHom δ n :=
  (rfl)

@[simp]
theorem jonesWenzlHom_zero : jonesWenzlHom δ 0 = 𝟙 (of 0) := by
  simp [← asHom_toTLAlg_jonesWenzl]

@[simp]
theorem jonesWenzlHom_one : jonesWenzlHom δ 1 = 𝟙 (of 1) := by
  simp [← asHom_toTLAlg_jonesWenzl]

/-- **Vertical reflection fixes `f_n`**. No unit hypothesis is needed. -/
@[simp]
theorem verticalReflectHom_jonesWenzlHom (n : ℕ) :
    verticalReflectHom n n (jonesWenzlHom δ n) = jonesWenzlHom δ n := by
  suffices h : star (toTLAlg R δ n (jonesWenzl δ n)) = toTLAlg R δ n (jonesWenzl δ n) by
    simpa using congrArg End.asHom h
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n => simp [jonesWenzl_add_two, ← TLAlg.incl_star, ih, mul_assoc]

/-- The dagger of `f_n` is `f_n`. No unit hypothesis is needed. -/
theorem dagger_jonesWenzlHom (n : ℕ) : dagger (jonesWenzlHom δ n) = jonesWenzlHom δ n := by
  rw [dagger_eq_verticalReflectHom, verticalReflectHom_jonesWenzlHom]

/-- Vertical reflection fixes `f_a ⊗ f_b`. No unit hypothesis is needed. -/
theorem dagger_tensorHom_jonesWenzlHom (a b : ℕ) :
    dagger (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b) = jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b := by
  rw [dagger_tensorHom, dagger_jonesWenzlHom, dagger_jonesWenzlHom]

/-- `f_n` followed by an endomorphism `g` is `f_n` multiplied by the augmentation of `g`, when
`[1], …, [n]` are units. -/
theorem jonesWenzlHom_comp (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (g : (of n : TLCat R δ) ⟶ of n) :
    jonesWenzlHom δ n ≫ g = aug ((presentedTLEquiv R δ n).symm (End.of g)) • jonesWenzlHom δ n := by
  simpa using congrArg End.asHom (mul_toTLAlg_jonesWenzl h (End.of g))

/-- An endomorphism `g` followed by `f_n` is `f_n` multiplied by the augmentation of `g`, when
`[1], …, [n]` are units. -/
theorem comp_jonesWenzlHom (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (g : (of n : TLCat R δ) ⟶ of n) :
    g ≫ jonesWenzlHom δ n = aug ((presentedTLEquiv R δ n).symm (End.of g)) • jonesWenzlHom δ n := by
  simpa using congrArg End.asHom (toTLAlg_jonesWenzl_mul h (End.of g))

/-- `f_n` is idempotent when `[1], …, [n - 1]` are units. -/
@[reassoc]
theorem jonesWenzlHom_comp_self (h : ∀ k ∈ Finset.Icc 1 (n - 1), IsUnit (qInt R δ k)) :
    jonesWenzlHom δ n ≫ jonesWenzlHom δ n = jonesWenzlHom δ n := by
  simpa using congrArg (fun x ↦ (toTLAlg R δ n x).asHom) (isIdempotentElem_jonesWenzl h).eq

/-- `f_a ⊗ f_b` is idempotent when `[1], …, [a - 1]` and `[1], …, [b - 1]` are units. -/
@[reassoc]
theorem tensorHom_jonesWenzlHom_comp_self {a b : ℕ}
    (ha : ∀ k ∈ Finset.Icc 1 (a - 1), IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 (b - 1), IsUnit (qInt R δ k)) :
    (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b) ≫ (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b) =
      (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b) := by
  rw [tensorHom_comp_tensorHom, jonesWenzlHom_comp_self ha, jonesWenzlHom_comp_self hb]

/-- The multiples of `f_n` by distinct scalars are distinct, at every loop value. -/
theorem smul_jonesWenzlHom_injective (n : ℕ) :
    Function.Injective fun r : R ↦ r • jonesWenzlHom δ n := fun r s hrs ↦ by
  have hA : r • toTLAlg R δ n (jonesWenzl δ n) = s • toTLAlg R δ n (jonesWenzl δ n) :=
    End.ext (by simpa using hrs)
  rw [← map_smul, ← map_smul] at hA
  simpa using congrArg aug ((toTLAlg_bijective R δ n).1 hA)

/-- Over a nontrivial ring every Jones–Wenzl projection is nonzero, since its augmentation is `1`.
No quantum integer needs to be a unit. -/
theorem jonesWenzlHom_ne_zero [Nontrivial R] (n : ℕ) : jonesWenzlHom δ n ≠ 0 := fun h ↦
  one_ne_zero (smul_jonesWenzlHom_injective (δ := δ) n (by simp only [h, smul_zero]))

/-! ### Absorption of the tensor product of two projections

The objects `of a ⊗ of b` and `of (a + b)` agree by definition (`TauCeti.TLCat.tensorObj_of`), but
rewriting does not identify them, so the associativity and unit laws are applied as terms where a
composite passes through both forms. -/

section Absorption

variable {a b : ℕ}

/-- `f_(a+b)` followed by `1 ⊗ f_b` is `f_(a+b)`, when `[1], …, [a + b]` are units. -/
@[reassoc]
theorem jonesWenzlHom_comp_whiskerLeft_jonesWenzlHom
    (h : ∀ k ∈ Finset.Icc 1 (a + b), IsUnit (qInt R δ k)) :
    jonesWenzlHom δ (a + b) ≫ (of a ◁ jonesWenzlHom δ b : (of (a + b) : TLCat R δ) ⟶ _) =
      jonesWenzlHom δ (a + b) := by
  have ha := congrArg End.asHom
    (inclMid_toTLAlg_jonesWenzl_mul_toTLAlg_jonesWenzl (a := a) (k := b) (b := 0) h)
  rw [End.mul_asHom, TLAlg.asHom_inclMid, asHom_toTLAlg_jonesWenzl,
    asHom_toTLAlg_jonesWenzl] at ha
  rw [← whiskerRight_of_zero (of a ◁ jonesWenzlHom δ b : (of (a + b) : TLCat R δ) ⟶ of (a + b))]
  exact ha

/-- `1 ⊗ f_b` followed by `f_(a+b)` is `f_(a+b)`, when `[1], …, [a + b]` are units. -/
@[reassoc]
theorem whiskerLeft_jonesWenzlHom_comp_jonesWenzlHom
    (h : ∀ k ∈ Finset.Icc 1 (a + b), IsUnit (qInt R δ k)) :
    (of a ◁ jonesWenzlHom δ b : _ ⟶ (of (a + b) : TLCat R δ)) ≫ jonesWenzlHom δ (a + b) =
      jonesWenzlHom δ (a + b) := by
  have ha := congrArg End.asHom
    (toTLAlg_jonesWenzl_mul_inclMid_toTLAlg_jonesWenzl (a := a) (k := b) (b := 0) h)
  rw [End.mul_asHom, TLAlg.asHom_inclMid, asHom_toTLAlg_jonesWenzl,
    asHom_toTLAlg_jonesWenzl] at ha
  rw [← whiskerRight_of_zero (of a ◁ jonesWenzlHom δ b : (of (a + b) : TLCat R δ) ⟶ of (a + b))]
  exact ha

/-- `f_(a+b)` absorbs `f_a ⊗ 1` on both sides, when `[1], …, [a + b - 2]` are units, or
`[1], …, [a - 1]` for `b = 0`. -/
private theorem jonesWenzlHom_whiskerRight_absorption
    (h : ∀ k ∈ Finset.Icc 1 (a + (b - 1) - 1), IsUnit (qInt R δ k)) :
    jonesWenzlHom δ (a + b) ≫ (jonesWenzlHom δ a ▷ of b : (of (a + b) : TLCat R δ) ⟶ _) =
        jonesWenzlHom δ (a + b) ∧
      (jonesWenzlHom δ a ▷ of b : _ ⟶ (of (a + b) : TLCat R δ)) ≫ jonesWenzlHom δ (a + b) =
        jonesWenzlHom δ (a + b) := by
  induction b with
  | zero =>
    rw [whiskerRight_of_zero]
    have h' := isUnit_qInt_of_le (show a - 1 ≤ a + (0 - 1) - 1 by omega) h
    exact ⟨jonesWenzlHom_comp_self h', jonesWenzlHom_comp_self h'⟩
  | succ b ih =>
    -- The case of one added strand, with `n = a + b`.
    have one (n : ℕ) (hn : ∀ k ∈ Finset.Icc 1 (n - 1), IsUnit (qInt R δ k)) :
        jonesWenzlHom δ (n + 1) ≫ (jonesWenzlHom δ n ▷ of 1 : (of (n + 1) : TLCat R δ) ⟶ _) =
            jonesWenzlHom δ (n + 1) ∧
          (jonesWenzlHom δ n ▷ of 1 : _ ⟶ (of (n + 1) : TLCat R δ)) ≫ jonesWenzlHom δ (n + 1) =
            jonesWenzlHom δ (n + 1) := by
      cases n with
      | zero =>
        rw [jonesWenzlHom_zero, id_whiskerRight]
        exact ⟨Category.comp_id _, Category.id_comp _⟩
      | succ m =>
        have e := congrArg (fun x ↦ (toTLAlg R δ (m + 2) x).asHom)
          (strandIncl_jonesWenzl_mul_jonesWenzl hn)
        have e' := congrArg (fun x ↦ (toTLAlg R δ (m + 2) x).asHom)
          (jonesWenzl_mul_strandIncl_jonesWenzl hn)
        exact ⟨by simpa using e, by simpa using e'⟩
    obtain ⟨hl, hr⟩ := one (a + b) (isUnit_qInt_of_le (by omega) h)
    obtain ⟨il, ir⟩ := ih (isUnit_qInt_of_le (by omega) h)
    have wl := (comp_whiskerRight _ _ (of 1)).symm.trans (congrArg (· ▷ of 1) il)
    have wr := (comp_whiskerRight _ _ (of 1)).symm.trans (congrArg (· ▷ of 1) ir)
    rw [whiskerRight_of_whiskerRight_of_one] at wl wr
    exact ⟨(congrArg (· ≫ _) hl).symm.trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) wl).trans hl)),
      (congrArg (_ ≫ ·) hr).symm.trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) wr).trans hr))⟩

/-- `f_(a+b)` followed by `f_a ⊗ 1` is `f_(a+b)`, when `[1], …, [a + b - 2]` are units, or
`[1], …, [a - 1]` for `b = 0`. -/
@[reassoc]
theorem jonesWenzlHom_comp_jonesWenzlHom_whiskerRight
    (h : ∀ k ∈ Finset.Icc 1 (a + (b - 1) - 1), IsUnit (qInt R δ k)) :
    jonesWenzlHom δ (a + b) ≫ (jonesWenzlHom δ a ▷ of b : (of (a + b) : TLCat R δ) ⟶ _) =
      jonesWenzlHom δ (a + b) :=
  (jonesWenzlHom_whiskerRight_absorption h).1

/-- `f_a ⊗ 1` followed by `f_(a+b)` is `f_(a+b)`, when `[1], …, [a + b - 2]` are units, or
`[1], …, [a - 1]` for `b = 0`. -/
@[reassoc]
theorem jonesWenzlHom_whiskerRight_comp_jonesWenzlHom
    (h : ∀ k ∈ Finset.Icc 1 (a + (b - 1) - 1), IsUnit (qInt R δ k)) :
    (jonesWenzlHom δ a ▷ of b : _ ⟶ (of (a + b) : TLCat R δ)) ≫ jonesWenzlHom δ (a + b) =
      jonesWenzlHom δ (a + b) :=
  (jonesWenzlHom_whiskerRight_absorption h).2

/-- `f_(a+b)` followed by `f_a ⊗ f_b` is `f_(a+b)`, when `[1], …, [a + b]` are units. -/
@[reassoc]
theorem jonesWenzlHom_comp_tensorHom_jonesWenzlHom
    (h : ∀ k ∈ Finset.Icc 1 (a + b), IsUnit (qInt R δ k)) :
    jonesWenzlHom δ (a + b) ≫
        (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b : (of (a + b) : TLCat R δ) ⟶ _) =
      jonesWenzlHom δ (a + b) := by
  rw [tensorHom_def]
  exact (jonesWenzlHom_comp_jonesWenzlHom_whiskerRight_assoc
    (isUnit_qInt_of_le (by omega) h) _).trans
    (jonesWenzlHom_comp_whiskerLeft_jonesWenzlHom h)

/-- `f_a ⊗ f_b` followed by `f_(a+b)` is `f_(a+b)`, when `[1], …, [a + b]` are units. -/
@[reassoc]
theorem tensorHom_jonesWenzlHom_comp_jonesWenzlHom
    (h : ∀ k ∈ Finset.Icc 1 (a + b), IsUnit (qInt R δ k)) :
    (jonesWenzlHom δ a ⊗ₘ jonesWenzlHom δ b : _ ⟶ (of (a + b) : TLCat R δ)) ≫
        jonesWenzlHom δ (a + b) =
      jonesWenzlHom δ (a + b) := by
  rw [tensorHom_def, Category.assoc]
  exact (congrArg (_ ≫ ·) (whiskerLeft_jonesWenzlHom_comp_jonesWenzlHom h)).trans
    (jonesWenzlHom_whiskerRight_comp_jonesWenzlHom (isUnit_qInt_of_le (by omega) h))

end Absorption

/-! ### The projection and the generators -/

/-- `f_n` is killed by every generator placed after it, when `[1], …, [n]` are units. -/
@[reassoc]
theorem jonesWenzlHom_comp_asHom_e (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (i : Fin (n - 1)) : jonesWenzlHom δ n ≫ (TLAlg.e R δ i).asHom = 0 := by
  simpa using congrArg (fun x ↦ (toTLAlg R δ n x).asHom) (e_mul_jonesWenzl h i)

/-- `f_n` is killed by every generator placed before it, when `[1], …, [n]` are units. -/
@[reassoc]
theorem asHom_e_comp_jonesWenzlHom (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (i : Fin (n - 1)) : (TLAlg.e R δ i).asHom ≫ jonesWenzlHom δ n = 0 := by
  simpa using congrArg (fun x ↦ (toTLAlg R δ n x).asHom) (jonesWenzl_mul_e h i)

section Absorb

variable {D : Type*} [Category* D] [Preadditive D] [Linear R D]
  (G : TLCat R δ ⥤ D) [G.Additive] [G.Linear R]

/-- A morphism to the image of `of n` under a linear functor which the generators kill on the
target is fixed by the image of `f_n` there. No unit hypothesis is needed. -/
@[reassoc]
theorem comp_map_jonesWenzlHom {X : D} (y : X ⟶ G.obj (of n))
    (hy : ∀ i, y ≫ G.map (TLAlg.e R δ i).asHom = 0) : y ≫ G.map (jonesWenzlHom δ n) = y := by
  have h := comp_asHom_eq_aug_smul ((G.mapEndAlgHom R (of n)).comp (toTLAlg R δ n)) (r := y)
    (fun i ↦ by simpa [-TLAlg.asHom_e] using hy i) (jonesWenzl δ n)
  simpa using h

/-- A morphism from the image of `of n` under a linear functor which the generators kill on the
source is fixed by the image of `f_n` there. No unit hypothesis is needed. -/
@[reassoc]
theorem map_jonesWenzlHom_comp {X : D} (y : G.obj (of n) ⟶ X)
    (hy : ∀ i, G.map (TLAlg.e R δ i).asHom ≫ y = 0) : G.map (jonesWenzlHom δ n) ≫ y = y := by
  have h := asHom_comp_eq_aug_smul ((G.mapEndAlgHom R (of n)).comp (toTLAlg R δ n)) (r := y)
    (fun i ↦ by simpa [-TLAlg.asHom_e] using hy i) (jonesWenzl δ n)
  simpa using h

end Absorb

/-- **Uniqueness of `f_n`**: an endomorphism `g` killed by every generator placed after it, and with
`f_n ≫ g = f_n`, is `f_n`. No unit hypothesis is needed. -/
theorem eq_jonesWenzlHom_of_comp_asHom_e_eq_zero {g : (of n : TLCat R δ) ⟶ of n}
    (hg : ∀ i : Fin (n - 1), g ≫ (TLAlg.e R δ i).asHom = 0)
    (hfg : jonesWenzlHom δ n ≫ g = jonesWenzlHom δ n) : g = jonesWenzlHom δ n := by
  obtain ⟨x, hx⟩ := (toTLAlg_bijective R δ n).2 (End.of g)
  obtain rfl : (toTLAlg R δ n x).asHom = g := by simpa using congrArg End.asHom hx
  have hx' : x = jonesWenzl δ n := by
    refine eq_jonesWenzl_of_e_mul_eq_zero_of_mul_jonesWenzl_eq (fun i ↦ ?_) ?_
    · exact (toTLAlg_bijective R δ n).1 (End.ext (by simpa using hg i))
    · exact (toTLAlg_bijective R δ n).1 (End.ext (by simpa using hfg))
  rw [hx', asHom_toTLAlg_jonesWenzl]

/-- **Uniqueness of `f_n`**: an endomorphism `g` killed by every generator placed before it, and
with `g ≫ f_n = f_n`, is `f_n`. No unit hypothesis is needed. -/
theorem eq_jonesWenzlHom_of_asHom_e_comp_eq_zero {g : (of n : TLCat R δ) ⟶ of n}
    (hg : ∀ i : Fin (n - 1), (TLAlg.e R δ i).asHom ≫ g = 0)
    (hgf : g ≫ jonesWenzlHom δ n = jonesWenzlHom δ n) : g = jonesWenzlHom δ n := by
  obtain ⟨x, hx⟩ := (toTLAlg_bijective R δ n).2 (End.of g)
  obtain rfl : (toTLAlg R δ n x).asHom = g := by simpa using congrArg End.asHom hx
  have hx' : x = jonesWenzl δ n := by
    refine eq_jonesWenzl_of_mul_e_eq_zero_of_jonesWenzl_mul_eq (fun i ↦ ?_) ?_
    · exact (toTLAlg_bijective R δ n).1 (End.ext (by simpa using hg i))
    · exact (toTLAlg_bijective R δ n).1 (End.ext (by simpa using hgf))
  rw [hx', asHom_toTLAlg_jonesWenzl]

/-! ### Vanishing -/

/-- `f_(n+2)` is killed by a cap on its last two strands, when `[1], …, [n + 2]` are units. -/
@[reassoc]
theorem jonesWenzlHom_comp_whiskerLeft_cap
    (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) :
    jonesWenzlHom δ (n + 2) ≫ (of n ◁ cap : (of (n + 2) : TLCat R δ) ⟶ of n) = 0 := by
  have hδ : IsUnit δ := by simpa using h 2 (by simp)
  have he : jonesWenzlHom δ (n + 2) ≫ (of n ◁ (cap ≫ cup) : (of (n + 2) : TLCat R δ) ⟶ _) = 0 := by
    have := congrArg (fun x ↦ (toTLAlg R δ (n + 2) x).asHom) (e_mul_jonesWenzl h (Fin.last n))
    simpa [-TLAlg.asHom_e, TLAlg.asHom_e_last] using this
  have hc : (of n ◁ (cap ≫ cup) ≫ of n ◁ cap : (of (n + 2) : TLCat R δ) ⟶ of n) =
      δ • of n ◁ cap := by
    rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, cap_comp_cup_comp_cap,
      MonoidalLinear.whiskerLeft_smul]
  rw [← hδ.smul_eq_zero, ← Linear.comp_smul, ← hc, ← Category.assoc, he, Limits.zero_comp]

/-- `f_(n+2)` is killed by a cup on its last two strands, when `[1], …, [n + 2]` are units. -/
@[reassoc]
theorem whiskerLeft_cup_comp_jonesWenzlHom
    (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) :
    (of n ◁ cup : (of n : TLCat R δ) ⟶ of (n + 2)) ≫ jonesWenzlHom δ (n + 2) = 0 := by
  have hδ : IsUnit δ := by simpa using h 2 (by simp)
  have he : (of n ◁ (cap ≫ cup) : _ ⟶ (of (n + 2) : TLCat R δ)) ≫ jonesWenzlHom δ (n + 2) = 0 := by
    have := congrArg (fun x ↦ (toTLAlg R δ (n + 2) x).asHom) (jonesWenzl_mul_e h (Fin.last n))
    simpa [-TLAlg.asHom_e, TLAlg.asHom_e_last] using this
  have hc : (of n ◁ cup ≫ of n ◁ (cap ≫ cup) : (of n : TLCat R δ) ⟶ of (n + 2)) =
      δ • of n ◁ cup := by
    rw [← MonoidalCategory.whiskerLeft_comp, cup_comp_cap_comp_cup,
      MonoidalLinear.whiskerLeft_smul]
  rw [← hδ.smul_eq_zero, ← Linear.smul_comp, ← hc, Category.assoc, he, Limits.comp_zero]

/-- **Vanishing below**: `f_a` followed by any morphism to fewer than `a` points is zero, when
`[1], …, [a]` are units. -/
theorem jonesWenzlHom_comp_eq_zero {a b : ℕ} (h : ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (hab : b < a) (g : (of a : TLCat R δ) ⟶ of b) : jonesWenzlHom δ a ≫ g = 0 := by
  by_cases hp : Even (a + b)
  swap
  · rw [hom_eq_zero_of_not_even (X := of a) (Y := of b) hp g, Limits.comp_zero]
  have hba : b + 2 ≤ a := by grind
  have hδ : IsUnit δ := by simpa using h 2 (by simp; omega)
  suffices jonesWenzlHom δ a ≫ (g ≫ of b ◁ cup) ≫ (of b ◁ cap : (of (b + 2) : TLCat R δ) ⟶ of b) =
      0 by
    rwa [Category.assoc, whiskerLeft_cup_comp_whiskerLeft_cap, Linear.comp_smul, Category.comp_id,
      Linear.comp_smul, hδ.smul_eq_zero] at this
  obtain rfl | hlt := hba.eq_or_lt
  · rw [← Category.assoc, jonesWenzlHom_comp h, Linear.smul_comp,
      jonesWenzlHom_comp_whiskerLeft_cap h, smul_zero]
  · rw [← Category.assoc, jonesWenzlHom_comp_eq_zero h hlt, Limits.zero_comp]
termination_by a - b

/-- **Vanishing above**: any morphism from fewer than `b` points followed by `f_b` is zero, when
`[1], …, [b]` are units. -/
theorem comp_jonesWenzlHom_eq_zero {a b : ℕ} (h : ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k))
    (hab : a < b) (g : (of a : TLCat R δ) ⟶ of b) : g ≫ jonesWenzlHom δ b = 0 := by
  by_cases hp : Even (a + b)
  swap
  · rw [hom_eq_zero_of_not_even (X := of a) (Y := of b) hp g, Limits.zero_comp]
  have hab' : a + 2 ≤ b := by grind
  have hδ : IsUnit δ := by simpa using h 2 (by simp; omega)
  suffices (of a ◁ cup : (of a : TLCat R δ) ⟶ of (a + 2)) ≫
      ((of a ◁ cap : _ ⟶ (of a : TLCat R δ)) ≫ g) ≫ jonesWenzlHom δ b = 0 by
    rw [Category.assoc, ← Category.assoc, whiskerLeft_cup_comp_whiskerLeft_cap,
      Linear.smul_comp] at this
    -- The identity passes through `of a ⊗ of 0`, which is `of a` by definition.
    exact hδ.smul_eq_zero.mp ((congrArg (δ • ·) (Category.id_comp _)).symm.trans this)
  obtain rfl | hlt := hab'.eq_or_lt
  · rw [comp_jonesWenzlHom h, Linear.comp_smul, whiskerLeft_cup_comp_jonesWenzlHom h, smul_zero]
  · rw [comp_jonesWenzlHom_eq_zero h hlt, Limits.comp_zero]
termination_by b - a

/-! ### Cups and caps on one factor of a tensor product

The cup or cap is on two adjacent points, with `i` straight strands on its left and `j` on its
right. The transport is along the equality of `i + 2 + j` and `A + B`. As in the section on
absorption, `of A ⊗ of B` and `of (A + B)` agree by definition (`TauCeti.TLCat.tensorObj_of`), so
the laws are applied as terms where a composite passes through both forms. -/

/-- A cup on two adjacent points among the first `A` of `A + B` is killed by `f_A ⊗ z`, when
`[1], …, [A]` are units. -/
@[reassoc]
theorem cup_comp_jonesWenzlHom_tensorHom_eq_zero {A B C i j : ℕ} (h : i + 2 + j = A + B)
    (hi : i + 2 ≤ A) (hA : ∀ k ∈ Finset.Icc 1 A, IsUnit (qInt R δ k))
    (z : (of B : TLCat R δ) ⟶ of C) :
    ((of i ◁ cup : (of i : TLCat R δ) ⟶ of (i + 2)) ▷ of j :
        (of (i + j) : TLCat R δ) ⟶ of (i + 2 + j)) ≫ eqToHom (congrArg of h) ≫
      (jonesWenzlHom δ A ⊗ₘ z : (of (A + B) : TLCat R δ) ⟶ of A ⊗ of C) = 0 := by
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
@[reassoc]
theorem cup_comp_tensorHom_jonesWenzlHom_eq_zero {A B C i j : ℕ} (h : i + 2 + j = A + B)
    (hi : A ≤ i) (hB : ∀ k ∈ Finset.Icc 1 B, IsUnit (qInt R δ k))
    (z : (of A : TLCat R δ) ⟶ of C) :
    ((of i ◁ cup : (of i : TLCat R δ) ⟶ of (i + 2)) ▷ of j :
        (of (i + j) : TLCat R δ) ⟶ of (i + 2 + j)) ≫ eqToHom (congrArg of h) ≫
      (z ⊗ₘ jonesWenzlHom δ B : (of (A + B) : TLCat R δ) ⟶ of C ⊗ of B) = 0 := by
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

/-- `f_A ⊗ z` followed by a cap on two adjacent points among the first `A` of `A + B` is zero, when
`[1], …, [A]` are units. -/
@[reassoc]
theorem jonesWenzlHom_tensorHom_comp_cap_eq_zero {A B C i j : ℕ} (h : A + B = i + 2 + j)
    (hi : i + 2 ≤ A) (hA : ∀ k ∈ Finset.Icc 1 A, IsUnit (qInt R δ k))
    (z : (of C : TLCat R δ) ⟶ of B) :
    (jonesWenzlHom δ A ⊗ₘ z : of A ⊗ of C ⟶ (of (A + B) : TLCat R δ)) ≫ eqToHom (congrArg of h) ≫
      ((of i ◁ cap : (of (i + 2) : TLCat R δ) ⟶ of i) ▷ of j :
        (of (i + 2 + j) : TLCat R δ) ⟶ of (i + j)) = 0 := by
  have h0 := congrArg dagger (cup_comp_jonesWenzlHom_tensorHom_eq_zero h.symm hi hA (dagger z))
  rw [dagger_zero, dagger_comp, dagger_comp, dagger_eqToHom, dagger_whiskerLeft_cup_whiskerRight,
    Category.assoc] at h0
  refine .trans (congrArg (· ≫ _) ?_) h0
  exact .trans (by simp) (dagger_tensorHom _ _).symm

/-- `z ⊗ f_B` followed by a cap on two adjacent points among the last `B` of `A + B` is zero, when
`[1], …, [B]` are units. -/
@[reassoc]
theorem tensorHom_jonesWenzlHom_comp_cap_eq_zero {A B C i j : ℕ} (h : A + B = i + 2 + j)
    (hi : A ≤ i) (hB : ∀ k ∈ Finset.Icc 1 B, IsUnit (qInt R δ k))
    (z : (of C : TLCat R δ) ⟶ of A) :
    (z ⊗ₘ jonesWenzlHom δ B : of C ⊗ of B ⟶ (of (A + B) : TLCat R δ)) ≫ eqToHom (congrArg of h) ≫
      ((of i ◁ cap : (of (i + 2) : TLCat R δ) ⟶ of i) ▷ of j :
        (of (i + 2 + j) : TLCat R δ) ⟶ of (i + j)) = 0 := by
  have h0 := congrArg dagger (cup_comp_tensorHom_jonesWenzlHom_eq_zero h.symm hi hB (dagger z))
  rw [dagger_zero, dagger_comp, dagger_comp, dagger_eqToHom, dagger_whiskerLeft_cup_whiskerRight,
    Category.assoc] at h0
  refine .trans (congrArg (· ≫ _) ?_) h0
  exact .trans (by simp) (dagger_tensorHom _ _).symm

/-! ### The objects of the idempotent completion -/

/-- The **Jones–Wenzl object** `X_n` of the idempotent completion of the linear Temperley–Lieb
category: the direct factor of `of n` cut out by `f_n`, when `[1], …, [n]` are units. -/
@[expose]
noncomputable def jonesWenzlObj (n : ℕ) (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    Karoubi (TLCat R δ) where
  X := of n
  p := jonesWenzlHom δ n
  idem := jonesWenzlHom_comp_self (isUnit_qInt_of_le (Nat.sub_le _ _) h)

@[simp]
theorem jonesWenzlObj_X (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    (jonesWenzlObj n h).X = of n := rfl

@[simp]
theorem jonesWenzlObj_p (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    (jonesWenzlObj n h).p = jonesWenzlHom δ n := rfl

/-- `X_0` is the tensor unit. -/
@[simp]
theorem jonesWenzlObj_zero (h : ∀ k ∈ Finset.Icc 1 0, IsUnit (qInt R δ k)) :
    jonesWenzlObj 0 h = 𝟙_ (Karoubi (TLCat R δ)) :=
  Karoubi.ext rfl <| by
    rw [jonesWenzlObj_p, jonesWenzlHom_zero, Karoubi.tensorUnit_p]
    -- Both sides are composites of identities of `of 0`, which is the tensor unit by definition
    -- (`TLCat.tensorUnit_eq`).
    rfl

/-- `X_1` is the generating object. -/
@[simp]
theorem jonesWenzlObj_one (h : ∀ k ∈ Finset.Icc 1 1, IsUnit (qInt R δ k)) :
    jonesWenzlObj 1 h = (toKaroubi (TLCat R δ)).obj (of 1) :=
  Karoubi.ext rfl <| by
    rw [jonesWenzlObj_p, jonesWenzlHom_one, toKaroubi_obj_p]
    -- Both sides are composites of identities of `of 1`.
    rfl

/-- **Off-diagonal vanishing**: `Hom(X_a, X_b) = 0` for `a ≠ b`. -/
theorem jonesWenzlObj_hom_eq_zero {a b : ℕ} (hab : a ≠ b)
    {ha : ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k)}
    {hb : ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k)}
    (g : jonesWenzlObj a ha ⟶ jonesWenzlObj b hb) : g = 0 := by
  apply Karoubi.hom_ext
  obtain hlt | hlt := hab.lt_or_gt
  · exact (Karoubi.comp_p g).symm.trans (comp_jonesWenzlHom_eq_zero hb hlt g.f)
  · exact (Karoubi.p_comp g).symm.trans (jonesWenzlHom_comp_eq_zero ha hlt g.f)

/-- The morphism underlying the scalar `r` in `End(X_n)` is `r • f_n`. -/
theorem algebraMap_end_jonesWenzlObj_f (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (r : R) :
    (algebraMap R (End (jonesWenzlObj n h)) r).asHom.f = r • jonesWenzlHom δ n := by
  rw [End.algebraMap_asHom, Karoubi.smul_f, Karoubi.id_f]
  exact congrArg (r • ·) (jonesWenzlObj_p h)

/-- **The endomorphisms of `X_n` are the scalars.** -/
noncomputable def endJonesWenzlObjEquiv (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) : R ≃ₐ[R] End (jonesWenzlObj n h) :=
  AlgEquiv.ofBijective (Algebra.ofId R _) <| by
    refine ⟨fun r s hrs ↦ smul_jonesWenzlHom_injective (δ := δ) n ?_, fun g ↦ ?_⟩
    · exact (algebraMap_end_jonesWenzlObj_f h r).symm.trans
        ((congrArg (fun x ↦ x.asHom.f) hrs).trans (algebraMap_end_jonesWenzlObj_f h s))
    · refine ⟨aug ((presentedTLEquiv R δ n).symm (End.of g.asHom.f)),
        End.ext (Karoubi.hom_ext _ _ ((algebraMap_end_jonesWenzlObj_f h _).trans ?_))⟩
      exact (jonesWenzlHom_comp h g.asHom.f).symm.trans (Karoubi.p_comp g.asHom)

theorem endJonesWenzlObjEquiv_apply (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (r : R) :
    endJonesWenzlObjEquiv n h r = algebraMap R _ r :=
  (rfl)

/-- The endomorphism of `X_n` with scalar `r` has underlying morphism `r • f_n`. -/
@[simp]
theorem endJonesWenzlObjEquiv_apply_asHom_f (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (r : R) : (endJonesWenzlObjEquiv n h r).asHom.f = r • jonesWenzlHom δ n := by
  rw [endJonesWenzlObjEquiv_apply, algebraMap_end_jonesWenzlObj_f]

/-- An endomorphism of `X_n` is its scalar times `f_n`. -/
@[simp]
theorem endJonesWenzlObjEquiv_symm_smul (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (g : End (jonesWenzlObj n h)) :
    (endJonesWenzlObjEquiv n h).symm g • jonesWenzlHom δ n = g.asHom.f := by
  rw [← endJonesWenzlObjEquiv_apply_asHom_f h, AlgEquiv.apply_symm_apply]

/-- The scalar of an endomorphism of `X_n` is the augmentation of its underlying morphism. -/
theorem endJonesWenzlObjEquiv_symm_apply (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (g : End (jonesWenzlObj n h)) :
    (endJonesWenzlObjEquiv n h).symm g =
      aug ((presentedTLEquiv R δ n).symm (End.of g.asHom.f)) :=
  smul_jonesWenzlHom_injective (δ := δ) n <| (endJonesWenzlObjEquiv_symm_smul h g).trans <|
    (Karoubi.p_comp g.asHom).symm.trans (jonesWenzlHom_comp h g.asHom.f)

/-- Over a nontrivial ring, `X_a` and `X_b` are not isomorphic for `a ≠ b`. -/
theorem isEmpty_jonesWenzlObj_iso [Nontrivial R] {a b : ℕ} (hab : a ≠ b)
    (ha : ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k))
    (hb : ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k)) :
    IsEmpty (jonesWenzlObj a ha ≅ jonesWenzlObj b hb) := by
  refine ⟨fun e ↦ one_ne_zero (α := R) ((endJonesWenzlObjEquiv a ha).injective ?_)⟩
  rw [map_one, map_zero]
  apply End.ext
  rw [End.one_asHom, End.zero_asHom, ← e.hom_inv_id, jonesWenzlObj_hom_eq_zero hab e.hom,
    Limits.zero_comp]

end TauCeti.TLCat
