/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl
public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Hom
public import TauCeti.CategoryTheory.Monoidal.Envelope.Basic
import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Coefficients

/-!
# The Clebsch–Gordan rule for tensoring with one strand

Write `f_n` for the Jones–Wenzl projection and `X_n` for the object it cuts out of `of n` in the
idempotent completion of the linear Temperley–Lieb category. When `[1], …, [n + 2]` are units,

`X_(n+1) ⊗ X_1 ≅ X_n ⊞ X_(n+2)`.

The idempotent of the left side is `f_(n+1) ⊗ 1`. It is the sum of `f_(n+2)` and of an idempotent
that factors through `f_n`: with the morphisms

* `p = (f_(n+1) ⊗ 1) ≫ (1_n ⊗ cap)`, from `n + 2` points to `n` points,
* `i = (1_n ⊗ cup) ≫ (f_(n+1) ⊗ 1)`, from `n` points to `n + 2` points,

the partial trace of `f_(n+1)` reads `i ≫ p = ([n + 2] / [n + 1]) f_n`, and Wenzl's recursion reads
`f_(n+2) = f_(n+1) ⊗ 1 - ([n + 1] / [n + 2]) p ≫ i`. So `([n + 1] / [n + 2]) i` and `p` are the
inclusion and the projection of the summand `X_n`, and `f_(n+2)` is both the inclusion and the
projection of the summand `X_(n+2)`. The two summands are orthogonal because `f_(n+2)` followed by
a morphism to `n` points is zero. Division is `Ring.inverse`, as in the definition of `f_n`.

The idempotent completion need not have all biproducts, so the decomposition is first stated there
as a bilimit bicone, `TauCeti.TLCat.clebschGordanIsBilimit`. In the additive and idempotent
envelope `Karoubi (Mat_ (TLCat R δ))` it becomes the isomorphism
`TauCeti.TLCat.clebschGordanIso`.

The objects `of a ⊗ of b` and `of (a + b)` agree by definition (`TauCeti.TLCat.tensorObj_of`), but
they occur in the types of the morphisms, so rewriting does not identify them. Where a composite
passes through both forms, lemmas are therefore applied as terms.

## Main definitions

* `TauCeti.TLCat.fusionCap δ n`, `TauCeti.TLCat.fusionCup δ n`: the morphisms `p` and `i`.
* `TauCeti.TLCat.clebschGordanBicone`: the bicone on `X_n` and `X_(n+2)` with point
  `X_(n+1) ⊗ X_1`, with the structure morphisms `TauCeti.TLCat.clebschGordanFst`,
  `clebschGordanSnd`, `clebschGordanInl` and `clebschGordanInr`.
* `TauCeti.TLCat.clebschGordanIso`: `X_(n+1) ⊗ X_1 ≅ X_n ⊞ X_(n+2)` in the envelope.
* `TauCeti.TLCat.jonesWenzlObjZeroTensorIso`: `X_0 ⊗ Y ≅ Y` for every `Y`, in particular
  `X_0 ⊗ X_1 ≅ X_1`.

## Main results

* `TauCeti.TLCat.fusionCup_comp_fusionCap`: `i ≫ p = ([n + 2] / [n + 1]) f_n`, when
  `[1], …, [n + 1]` are units.
* `TauCeti.TLCat.jonesWenzlHom_whiskerRight_eq_add`:
  `f_(n+1) ⊗ 1 = ([n + 1] / [n + 2]) p ≫ i + f_(n+2)`.
* `TauCeti.TLCat.verticalReflectHom_fusionCap`, `TauCeti.TLCat.verticalReflectHom_fusionCup`:
  vertical reflection exchanges `p` and `i`.
* `TauCeti.TLCat.whiskerRight_comp_fusionCap`, `TauCeti.TLCat.fusionCup_comp_whiskerRight`: `p` and
  `i` absorb an endomorphism of `of (n + 1)` up to its coefficient at the identity diagram, when
  `[1], …, [n + 1]` are units.
* `TauCeti.TLCat.clebschGordanIsBilimit`: the bicone is a bilimit.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, Lemma 4.0.7,
  p. 33, for `X_a ⊗ X_b` over the rational function field; the case `b = 1` is proved here by the
  recursion.
-/

public section

open CategoryTheory MonoidalCategory Idempotents Limits

namespace TauCeti.TLCat

open TemperleyLieb

universe u

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

/-! ### The splitting of `f_(n+1) ⊗ 1` -/

variable (δ) in
/-- The morphism `(f_(n+1) ⊗ 1) ≫ (1_n ⊗ cap)` from `n + 2` points to `n` points, the projection
of `f_(n+1) ⊗ 1` onto its summand `f_n`. -/
noncomputable def fusionCap (n : ℕ) : (of (n + 1) ⊗ of 1 : TLCat R δ) ⟶ of n :=
  jonesWenzlHom δ (n + 1) ▷ of 1 ≫ (of n ◁ cap : (of (n + 2) : TLCat R δ) ⟶ of n)

variable (δ) in
/-- The morphism `(1_n ⊗ cup) ≫ (f_(n+1) ⊗ 1)` from `n` points to `n + 2` points. Multiplied by
`[n + 1] / [n + 2]` it is the inclusion of the summand `f_n` of `f_(n+1) ⊗ 1`. -/
noncomputable def fusionCup (n : ℕ) : (of n : TLCat R δ) ⟶ of (n + 1) ⊗ of 1 :=
  (of n ◁ cup : (of n : TLCat R δ) ⟶ of (n + 2)) ≫ jonesWenzlHom δ (n + 1) ▷ of 1

theorem fusionCap_def (n : ℕ) :
    fusionCap δ n =
      jonesWenzlHom δ (n + 1) ▷ of 1 ≫ (of n ◁ cap : (of (n + 2) : TLCat R δ) ⟶ of n) :=
  (rfl)

theorem fusionCup_def (n : ℕ) :
    fusionCup δ n =
      (of n ◁ cup : (of n : TLCat R δ) ⟶ of (n + 2)) ≫ jonesWenzlHom δ (n + 1) ▷ of 1 :=
  (rfl)

/-- The vertical reflection of `p` is `i`, at every loop value. -/
@[simp]
theorem verticalReflectHom_fusionCap (n : ℕ) :
    verticalReflectHom (n + 2) n (fusionCap δ n) = fusionCup δ n := by
  have h : dagger (fusionCap δ n) = fusionCup δ n := by
    rw [fusionCap_def, fusionCup_def, dagger_comp, DaggerMonoidalCategory.dagger_whiskerRight,
      dagger_eq_verticalReflectHom (jonesWenzlHom δ (n + 1)), verticalReflectHom_jonesWenzlHom]
    exact congrArg (· ≫ jonesWenzlHom δ (n + 1) ▷ of 1) (dagger_whiskerLeft_cap n)
  exact (dagger_eq_verticalReflectHom (n := n + 2) (fusionCap δ n)).symm.trans h

/-- The vertical reflection of `i` is `p`, at every loop value. -/
@[simp]
theorem verticalReflectHom_fusionCup (n : ℕ) :
    verticalReflectHom n (n + 2) (fusionCup δ n) = fusionCap δ n := by
  rw [← verticalReflectHom_fusionCap]
  exact verticalReflectHom_verticalReflectHom _ _ _

/-- The dagger of `p` is `i`; see `verticalReflectHom_fusionCap`. -/
theorem dagger_fusionCap (n : ℕ) : dagger (fusionCap δ n) = fusionCup δ n :=
  (dagger_eq_verticalReflectHom (n := n + 2) _).trans (verticalReflectHom_fusionCap n)

/-- The dagger of `i` is `p`; see `verticalReflectHom_fusionCup`. -/
theorem dagger_fusionCup (n : ℕ) : dagger (fusionCup δ n) = fusionCap δ n :=
  (dagger_eq_verticalReflectHom (m := n + 2) _).trans (verticalReflectHom_fusionCup n)

/-- **Wenzl's recursion as a splitting**: `f_(n+1) ⊗ 1 = ([n + 1] / [n + 2]) p ≫ i + f_(n+2)`,
over every commutative ring. -/
theorem jonesWenzlHom_whiskerRight_eq_add (n : ℕ) :
    jonesWenzlHom δ (n + 1) ▷ of 1 =
      (qInt R δ (n + 1) * Ring.inverse (qInt R δ (n + 2))) • (fusionCap δ n ≫ fusionCup δ n) +
        jonesWenzlHom δ (n + 2) := by
  have hr := congrArg (fun x ↦ (toTLAlg R δ (n + 2) x).asHom) (jonesWenzl_add_two (δ := δ) n)
  simp only [map_sub, map_smul, map_mul, toTLAlg_strandIncl, toTLAlg_e, End.sub_asHom,
    End.smul_asHom, End.mul_asHom, TLAlg.asHom_incl, TLAlg.asHom_e_last,
    asHom_toTLAlg_jonesWenzl, MonoidalCategory.whiskerLeft_comp] at hr
  have hr' : jonesWenzlHom δ (n + 2) = jonesWenzlHom δ (n + 1) ▷ of 1 -
      (qInt R δ (n + 1) * Ring.inverse (qInt R δ (n + 2))) • (fusionCap δ n ≫ fusionCup δ n) := by
    rw [fusionCap_def, fusionCup_def, Category.assoc]
    simpa only [Category.assoc] using hr
  rw [hr', add_sub_cancel]

/-- `f_(n+1) ⊗ 1` is idempotent when `[1], …, [n]` are units. -/
private theorem whiskerRight_comp_self (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    jonesWenzlHom δ (n + 1) ▷ of 1 ≫ jonesWenzlHom δ (n + 1) ▷ of 1 =
      jonesWenzlHom δ (n + 1) ▷ of 1 := by
  rw [← comp_whiskerRight, jonesWenzlHom_comp_self (n := n + 1) h]

/-- `p` absorbs `f_(n+1) ⊗ 1`, when `[1], …, [n]` are units. -/
@[reassoc]
theorem jonesWenzlHom_whiskerRight_comp_fusionCap
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    jonesWenzlHom δ (n + 1) ▷ of 1 ≫ fusionCap δ n = fusionCap δ n := by
  rw [fusionCap_def, ← Category.assoc, whiskerRight_comp_self h]

/-- `i` absorbs `f_(n+1) ⊗ 1`, when `[1], …, [n]` are units. -/
@[reassoc]
theorem fusionCup_comp_jonesWenzlHom_whiskerRight
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    fusionCup δ n ≫ jonesWenzlHom δ (n + 1) ▷ of 1 = fusionCup δ n := by
  rw [fusionCup_def, Category.assoc, whiskerRight_comp_self h]

/-- An endomorphism `g` of `of (n + 1)` next to a straight strand, followed by `p`, is `p`
multiplied by the coefficient of the identity diagram in `g`, when `[1], …, [n + 1]` are units. -/
theorem whiskerRight_comp_fusionCap (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k))
    (g : (of (n + 1) : TLCat R δ) ⟶ of (n + 1)) :
    g ▷ of 1 ≫ fusionCap δ n = g.coeff (PlanarMatching.nested (n + 1)) • fusionCap δ n := by
  rw [fusionCap_def, ← Category.assoc, ← comp_whiskerRight, comp_jonesWenzlHom_eq_coeff_smul h,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

/-- `i` followed by an endomorphism `g` of `of (n + 1)` next to a straight strand is `i` multiplied
by the coefficient of the identity diagram in `g`, when `[1], …, [n + 1]` are units. -/
theorem fusionCup_comp_whiskerRight (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k))
    (g : (of (n + 1) : TLCat R δ) ⟶ of (n + 1)) :
    fusionCup δ n ≫ g ▷ of 1 = g.coeff (PlanarMatching.nested (n + 1)) • fusionCup δ n := by
  rw [fusionCup_def, Category.assoc, ← comp_whiskerRight, jonesWenzlHom_comp_eq_coeff_smul h,
    MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

/-- **The composite through `n + 2` points**: `i ≫ p = ([n + 2] / [n + 1]) f_n`, when
`[1], …, [n + 1]` are units. This is the partial trace of `f_(n+1)`. -/
theorem fusionCup_comp_fusionCap (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k)) :
    fusionCup δ n ≫ fusionCap δ n =
      (qInt R δ (n + 2) * Ring.inverse (qInt R δ (n + 1))) • jonesWenzlHom δ n := by
  have ht := congrArg End.asHom (condExp_toTLAlg_jonesWenzl h)
  rw [TLAlg.asHom_condExp] at ht
  simp only [associator_hom, associator_inv, rightUnitor_hom, rightUnitor_inv, tensorObj_of,
    tensorUnit_eq, Nat.add_zero, eqToHom_refl, Category.id_comp, Category.comp_id,
    coevaluation_one, evaluation_one, asHom_toTLAlg_jonesWenzl, End.smul_asHom] at ht
  rw [← ht, fusionCup_def, Category.assoc,
    jonesWenzlHom_whiskerRight_comp_fusionCap (isUnit_qInt_of_le n.le_succ h), fusionCap_def]

/-- `p` absorbs `f_n`, when `[1], …, [n - 1]` are units. -/
@[reassoc]
theorem fusionCap_comp_jonesWenzlHom (h : ∀ k ∈ Finset.Icc 1 (n - 1), IsUnit (qInt R δ k)) :
    fusionCap δ n ≫ jonesWenzlHom δ n = fusionCap δ n := by
  rw [fusionCap_def, Category.assoc, whiskerLeft_cap_comp, ← Category.assoc]
  congr 1
  exact (comp_whiskerRight _ _ _).symm.trans
    (congrArg (· ▷ of 1) (jonesWenzlHom_comp_jonesWenzlHom_whiskerRight (b := 1) h))

/-- `i` absorbs `f_n`, when `[1], …, [n - 1]` are units. -/
@[reassoc]
theorem jonesWenzlHom_comp_fusionCup (h : ∀ k ∈ Finset.Icc 1 (n - 1), IsUnit (qInt R δ k)) :
    jonesWenzlHom δ n ≫ fusionCup δ n = fusionCup δ n := by
  rw [fusionCup_def, ← Category.assoc, comp_whiskerLeft_cup, Category.assoc]
  congr 1
  exact (comp_whiskerRight _ _ _).symm.trans
    (congrArg (· ▷ of 1) (jonesWenzlHom_whiskerRight_comp_jonesWenzlHom (b := 1) h))

/-- The normalized inclusion `([n + 1] / [n + 2]) i` is a section of `p` onto `f_n`, when
`[1], …, [n + 2]` are units. -/
theorem smul_fusionCup_comp_fusionCap (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) :
    ((qInt R δ (n + 1) * Ring.inverse (qInt R δ (n + 2))) • fusionCup δ n) ≫ fusionCap δ n =
      jonesWenzlHom δ n := by
  have h₁ := Ring.inverse_mul_cancel _ (h (n + 1) (by simp))
  have h₂ := Ring.inverse_mul_cancel _ (h (n + 2) (by simp))
  rw [Linear.smul_comp, fusionCup_comp_fusionCap (isUnit_qInt_of_le (by omega) h), smul_smul]
  convert one_smul R _
  linear_combination qInt R δ (n + 1) * Ring.inverse (qInt R δ (n + 1)) * h₂ + h₁

/-! ### The decomposition in the idempotent completion -/

/-- Every multiple of `i` absorbs the idempotents of its source and target, when `[1], …, [n]` are
units. -/
private theorem smul_fusionCup_comm (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) (r : R) :
    jonesWenzlHom δ n ≫ (r • fusionCup δ n) ≫ jonesWenzlHom δ (n + 1) ▷ of 1 =
      r • fusionCup δ n := by
  rw [Linear.smul_comp, Linear.comp_smul, fusionCup_comp_jonesWenzlHom_whiskerRight h,
    jonesWenzlHom_comp_fusionCup (isUnit_qInt_of_le (Nat.sub_le _ _) h)]

/-- The idempotent of `X_n ⊗ X_1` is `f_n ⊗ 1`. -/
theorem jonesWenzlObj_tensorObj_one_p (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (h₁ : ∀ k ∈ Finset.Icc 1 1, IsUnit (qInt R δ k)) :
    (jonesWenzlObj n h ⊗ jonesWenzlObj 1 h₁).p = jonesWenzlHom δ n ▷ of 1 := by
  rw [Karoubi.tensorObj_p, jonesWenzlObj_p, jonesWenzlObj_p, jonesWenzlHom_one]
  exact tensorHom_id _ _

/-- The projection of `X_(n+1) ⊗ X_1` onto `X_n`, with underlying morphism `fusionCap δ n`. -/
noncomputable def clebschGordanFst (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k)) :
    jonesWenzlObj (n + 1) h ⊗ jonesWenzlObj 1 (isUnit_qInt_of_le (by omega) h) ⟶
      jonesWenzlObj n (isUnit_qInt_of_le (by omega) h) where
  f := fusionCap δ n
  comm := by
    rw [jonesWenzlObj_tensorObj_one_p, jonesWenzlObj_p]
    exact (congrArg (_ ≫ ·) (fusionCap_comp_jonesWenzlHom (isUnit_qInt_of_le (by omega) h))).trans
      (jonesWenzlHom_whiskerRight_comp_fusionCap (isUnit_qInt_of_le (by omega) h))

@[simp]
theorem clebschGordanFst_f (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k)) :
    (clebschGordanFst n h).f = fusionCap δ n :=
  (rfl)

/-- The projection of `X_(n+1) ⊗ X_1` onto `X_(n+2)`, with underlying morphism `f_(n+2)`. -/
noncomputable def clebschGordanSnd (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) :
    jonesWenzlObj (n + 1) (isUnit_qInt_of_le (by omega) h) ⊗
        jonesWenzlObj 1 (isUnit_qInt_of_le (by omega) h) ⟶
      jonesWenzlObj (n + 2) h where
  f := jonesWenzlHom δ (n + 2)
  comm := by
    rw [jonesWenzlObj_tensorObj_one_p, jonesWenzlObj_p]
    -- `of (n + 1) ⊗ of 1` is `of (n + 2)` by definition (`TLCat.tensorObj_of`). It types the
    -- morphisms, so rewriting does not identify the two.
    exact (congrArg (_ ≫ ·) (jonesWenzlHom_comp_self (isUnit_qInt_of_le (Nat.sub_le _ _) h))).trans
      (jonesWenzlHom_whiskerRight_comp_jonesWenzlHom (b := 1) (isUnit_qInt_of_le (by omega) h))

@[simp]
theorem clebschGordanSnd_f (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) :
    (clebschGordanSnd n h).f = jonesWenzlHom δ (n + 2) :=
  (rfl)

/-- The inclusion of `X_n` into `X_(n+1) ⊗ X_1`, with underlying morphism
`([n + 1] / [n + 2]) fusionCup δ n`. -/
noncomputable def clebschGordanInl (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k)) :
    jonesWenzlObj n (isUnit_qInt_of_le (by omega) h) ⟶
      jonesWenzlObj (n + 1) h ⊗ jonesWenzlObj 1 (isUnit_qInt_of_le (by omega) h) where
  f := (qInt R δ (n + 1) * Ring.inverse (qInt R δ (n + 2))) • fusionCup δ n
  comm := by
    rw [jonesWenzlObj_tensorObj_one_p, jonesWenzlObj_p]
    exact smul_fusionCup_comm (isUnit_qInt_of_le n.le_succ h) _

@[simp]
theorem clebschGordanInl_f (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k)) :
    (clebschGordanInl n h).f =
      (qInt R δ (n + 1) * Ring.inverse (qInt R δ (n + 2))) • fusionCup δ n :=
  (rfl)

/-- The inclusion of `X_(n+2)` into `X_(n+1) ⊗ X_1`, with underlying morphism `f_(n+2)`. -/
noncomputable def clebschGordanInr (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) :
    jonesWenzlObj (n + 2) h ⟶
      jonesWenzlObj (n + 1) (isUnit_qInt_of_le (by omega) h) ⊗
        jonesWenzlObj 1 (isUnit_qInt_of_le (by omega) h) where
  f := jonesWenzlHom δ (n + 2)
  comm := by
    rw [jonesWenzlObj_tensorObj_one_p, jonesWenzlObj_p]
    -- `of (n + 1) ⊗ of 1` is `of (n + 2)` by definition, as in `clebschGordanSnd`.
    exact (congrArg (_ ≫ ·) (jonesWenzlHom_comp_jonesWenzlHom_whiskerRight (b := 1)
      (isUnit_qInt_of_le (by omega) h))).trans
        (jonesWenzlHom_comp_self (isUnit_qInt_of_le (Nat.sub_le _ _) h))

@[simp]
theorem clebschGordanInr_f (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) :
    (clebschGordanInr n h).f = jonesWenzlHom δ (n + 2) :=
  (rfl)

/-- `X_n` is a retract of `X_(n+1) ⊗ X_1`. -/
@[reassoc (attr := simp)]
theorem clebschGordanInl_comp_clebschGordanFst
    (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) :
    clebschGordanInl n (isUnit_qInt_of_le (by omega) h) ≫
      clebschGordanFst n (isUnit_qInt_of_le (by omega) h) = 𝟙 _ := by
  rw [Karoubi.hom_ext_iff, Karoubi.comp_f, clebschGordanInl_f, clebschGordanFst_f, Karoubi.id_f,
    jonesWenzlObj_p]
  dsimp only [jonesWenzlObj_X, Karoubi.tensorObj_X]
  -- `of (n + 1) ⊗ of 1` is `of (n + 2)` by definition (`TLCat.tensorObj_of`).
  exact smul_fusionCup_comp_fusionCap h

/-- `X_(n+2)` is a retract of `X_(n+1) ⊗ X_1`. -/
@[reassoc (attr := simp)]
theorem clebschGordanInr_comp_clebschGordanSnd
    (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) :
    clebschGordanInr n h ≫ clebschGordanSnd n h = 𝟙 _ := by
  rw [Karoubi.hom_ext_iff, Karoubi.comp_f, clebschGordanInr_f, clebschGordanSnd_f, Karoubi.id_f,
    jonesWenzlObj_p]
  dsimp only [jonesWenzlObj_X, Karoubi.tensorObj_X]
  -- `of (n + 1) ⊗ of 1` is `of (n + 2)` by definition (`TLCat.tensorObj_of`).
  exact jonesWenzlHom_comp_self (isUnit_qInt_of_le (Nat.sub_le _ _) h)

/-- The two retracts `X_n` and `X_(n+2)` add up to `X_(n+1) ⊗ X_1`. -/
theorem clebschGordanFst_comp_inl_add_snd_comp_inr
    (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) :
    clebschGordanFst n (isUnit_qInt_of_le (by omega) h) ≫
          clebschGordanInl n (isUnit_qInt_of_le (by omega) h) +
        clebschGordanSnd n h ≫ clebschGordanInr n h =
      𝟙 _ := by
  rw [Karoubi.hom_ext_iff, ← Karoubi.inclusionHom_apply, map_add, Karoubi.inclusionHom_apply,
    Karoubi.inclusionHom_apply, Karoubi.comp_f, Karoubi.comp_f, clebschGordanFst_f,
    clebschGordanInl_f, clebschGordanSnd_f, clebschGordanInr_f, Karoubi.id_f,
    jonesWenzlObj_tensorObj_one_p]
  dsimp only [jonesWenzlObj_X, Karoubi.tensorObj_X]
  rw [Linear.comp_smul, jonesWenzlHom_comp_self (isUnit_qInt_of_le (Nat.sub_le _ _) h)]
  -- `of (n + 1) ⊗ of 1` is `of (n + 2)` by definition (`TLCat.tensorObj_of`).
  exact (jonesWenzlHom_whiskerRight_eq_add n).symm

/-- The bicone on `X_n` and `X_(n+2)` with point `X_(n+1) ⊗ X_1`, when `[1], …, [n + 2]` are units.
It is exposed because the types of its structure morphisms mention its point. -/
@[expose, simps]
noncomputable def clebschGordanBicone (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) :
    BinaryBicone (jonesWenzlObj n (isUnit_qInt_of_le (by omega) h)) (jonesWenzlObj (n + 2) h) where
  pt := jonesWenzlObj (n + 1) (isUnit_qInt_of_le (by omega) h) ⊗
    jonesWenzlObj 1 (isUnit_qInt_of_le (by omega) h)
  fst := clebschGordanFst n (isUnit_qInt_of_le (by omega) h)
  snd := clebschGordanSnd n h
  inl := clebschGordanInl n (isUnit_qInt_of_le (by omega) h)
  inr := clebschGordanInr n h
  inl_fst := clebschGordanInl_comp_clebschGordanFst h
  inl_snd := jonesWenzlObj_hom_eq_zero (by omega) _
  inr_fst := jonesWenzlObj_hom_eq_zero (by omega) _
  inr_snd := clebschGordanInr_comp_clebschGordanSnd h

/-- **The Clebsch–Gordan rule in the idempotent completion**: `X_(n+1) ⊗ X_1` is a biproduct of
`X_n` and `X_(n+2)`, when `[1], …, [n + 2]` are units. -/
noncomputable def clebschGordanIsBilimit (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) : (clebschGordanBicone n h).IsBilimit :=
  isBinaryBilimitOfTotal _ (clebschGordanFst_comp_inl_add_snd_comp_inr h)

/-- `X_0` is a left unit for the tensor product, over every commutative ring. At `Y = X_1` this is
the remaining case `X_0 ⊗ X_1 ≅ X_1` of tensoring with one strand. -/
noncomputable def jonesWenzlObjZeroTensorIso (h₀ : ∀ k ∈ Finset.Icc 1 0, IsUnit (qInt R δ k))
    (Y : Karoubi (TLCat R δ)) : jonesWenzlObj 0 h₀ ⊗ Y ≅ Y :=
  whiskerRightIso (eqToIso (jonesWenzlObj_zero h₀)) Y ≪≫ λ_ Y

@[simp]
theorem jonesWenzlObjZeroTensorIso_hom_f (h₀ : ∀ k ∈ Finset.Icc 1 0, IsUnit (qInt R δ k))
    (Y : Karoubi (TLCat R δ)) :
    (jonesWenzlObjZeroTensorIso h₀ Y).hom.f = (λ_ Y.X).hom ≫ Y.p := by
  have h : (eqToHom (jonesWenzlObj_zero h₀)).f = 𝟙 (𝟙_ (TLCat R δ)) := by
    rw [Karoubi.eqToHom_f, jonesWenzlObj_p, jonesWenzlHom_zero]
    -- `of 0` is the tensor unit by definition, so the transport is along `rfl`.
    exact Category.comp_id _
  have key : (𝟙 (𝟙_ (TLCat R δ)) ⊗ₘ Y.p) ≫ (λ_ Y.X).hom ≫ Y.p = (λ_ Y.X).hom ≫ Y.p := by
    rw [id_tensorHom, leftUnitor_naturality_assoc, Karoubi.idem]
  exact (congrArg (fun x ↦ (x ⊗ₘ Y.p) ≫ (λ_ Y.X).hom ≫ Y.p) h).trans key

@[simp]
theorem jonesWenzlObjZeroTensorIso_inv_f (h₀ : ∀ k ∈ Finset.Icc 1 0, IsUnit (qInt R δ k))
    (Y : Karoubi (TLCat R δ)) :
    (jonesWenzlObjZeroTensorIso h₀ Y).inv.f = Y.p ≫ (λ_ Y.X).inv := by
  have h : (eqToHom (jonesWenzlObj_zero h₀).symm).f = 𝟙 (𝟙_ (TLCat R δ)) := by
    rw [Karoubi.eqToHom_f, Karoubi.tensorUnit_p]
    -- `of 0` is the tensor unit by definition, so the transport is along `rfl`.
    exact Category.comp_id _
  have key : (Y.p ≫ (λ_ Y.X).inv) ≫ (𝟙 (𝟙_ (TLCat R δ)) ⊗ₘ Y.p) = Y.p ≫ (λ_ Y.X).inv := by
    rw [id_tensorHom, Category.assoc, ← leftUnitor_inv_naturality, Karoubi.idem_assoc]
  exact (congrArg (fun x ↦ (Y.p ≫ (λ_ Y.X).inv) ≫ (x ⊗ₘ Y.p)) h).trans key

/-! ### The decomposition in the additive and idempotent envelope -/

open Karoubi (toEnvelope)

/-- **The Clebsch–Gordan rule for tensoring with one strand**: in the additive and idempotent
envelope, `X_(n+1) ⊗ X_1 ≅ X_n ⊞ X_(n+2)` when `[1], …, [n + 2]` are units. -/
noncomputable def clebschGordanIso (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) :
    (toEnvelope (TLCat R δ)).obj (jonesWenzlObj (n + 1) (isUnit_qInt_of_le (by omega) h)) ⊗
      (toEnvelope (TLCat R δ)).obj (jonesWenzlObj 1 (isUnit_qInt_of_le (by omega) h)) ≅
    (toEnvelope (TLCat R δ)).obj (jonesWenzlObj n (isUnit_qInt_of_le (by omega) h)) ⊞
      (toEnvelope (TLCat R δ)).obj (jonesWenzlObj (n + 2) h) :=
  Functor.Monoidal.μIso (toEnvelope (TLCat R δ)) _ _ ≪≫
    biprod.uniqueUpToIso _ _
      (isBinaryBilimitOfPreserves (toEnvelope (TLCat R δ)) (clebschGordanIsBilimit n h))

section

variable (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k))

/-- The component of `clebschGordanIso` at `X_n` is the image of `fusionCap δ n`. -/
@[reassoc (attr := simp)]
theorem clebschGordanIso_hom_comp_fst :
    (clebschGordanIso n h).hom ≫ biprod.fst =
      Functor.LaxMonoidal.μ (toEnvelope (TLCat R δ)) _ _ ≫
        (toEnvelope (TLCat R δ)).map (clebschGordanFst n (isUnit_qInt_of_le (by omega) h)) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (biprod.lift_fst _ _))

/-- The component of `clebschGordanIso` at `X_(n+2)` is the image of `f_(n+2)`. -/
@[reassoc (attr := simp)]
theorem clebschGordanIso_hom_comp_snd :
    (clebschGordanIso n h).hom ≫ biprod.snd =
      Functor.LaxMonoidal.μ (toEnvelope (TLCat R δ)) _ _ ≫
        (toEnvelope (TLCat R δ)).map (clebschGordanSnd n h) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (biprod.lift_snd _ _))

/-- The inverse of `clebschGordanIso` on `X_n` is the image of the normalized `fusionCup δ n`. -/
@[reassoc (attr := simp)]
theorem inl_comp_clebschGordanIso_inv :
    biprod.inl ≫ (clebschGordanIso n h).inv =
      (toEnvelope (TLCat R δ)).map (clebschGordanInl n (isUnit_qInt_of_le (by omega) h)) ≫
        Functor.OplaxMonoidal.δ (toEnvelope (TLCat R δ)) _ _ :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (biprod.inl_desc _ _))

/-- The inverse of `clebschGordanIso` on `X_(n+2)` is the image of `f_(n+2)`. -/
@[reassoc (attr := simp)]
theorem inr_comp_clebschGordanIso_inv :
    biprod.inr ≫ (clebschGordanIso n h).inv =
      (toEnvelope (TLCat R δ)).map (clebschGordanInr n h) ≫
        Functor.OplaxMonoidal.δ (toEnvelope (TLCat R δ)) _ _ :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (biprod.inr_desc _ _))

end

end TauCeti.TLCat
