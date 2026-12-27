/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.DownNatDownInt
public import TauCeti.Algebra.Homology.MixedComplex.Basic

/-!
# Mixed complexes graded by `ℕ`, extended by zero

A mixed complex graded by the natural numbers, such as the normalized Hochschild complex of an
algebra with Connes' operator, is a chain complex `K` indexed by `ℕ` with maps
`B a b : K_a ⟶ K_b`, zero unless `b = a + 1`, such that `B ∘ B = 0`, `b B + B b = 0` in positive
degrees and `b B = 0` from degree `0` to degree `0`. Extending `K` by zero into negative degrees
(`HomologicalComplex.extend` along `ComplexShape.embeddingDownNatDownInt`, the inclusion
`ℕ → ℤ`) and `B` by zero gives a mixed complex graded by `ℤ`, `TauCeti.MixedComplex.extendNat`.
In degree `0` the relation `b B + B b = 0` becomes `b B = 0`, because the outgoing `b` lands in
the zero object in degree `-1`.

## Main definitions

* `TauCeti.MixedComplex.extendNat`: the extension by zero of an `ℕ`-graded mixed complex.
* `TauCeti.MixedComplex.extendNatMap`: the extension by zero of a chain map commuting with `B`.

## Main results

* `TauCeti.MixedComplex.extendNat_complex`: its underlying `b`-complex is `K.extend`.
* `TauCeti.MixedComplex.extendNat_B_natCast`: its operator `B` in natural degrees.
* `TauCeti.MixedComplex.extendNat_B_of_neg_left`, `TauCeti.MixedComplex.extendNat_B_of_neg_right`:
  its operator `B` vanishes on and into negative degrees.

## References

* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, p. 5.
-/

@[expose] public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

local notation "e" => ComplexShape.embeddingDownNatDownInt

open ComplexShape (embeddingDownNatDownInt_f)

namespace extendNatAux

variable (K : ChainComplex C ℕ) (BK : ∀ a b : ℕ, K.X a ⟶ K.X b)

/-- Auxiliary definition for `TauCeti.MixedComplex.extendNat`: the extension of `B` by zero, on the
degrees `Option ℕ` of `HomologicalComplex.extend`. -/
noncomputable def B : ∀ i j : Option ℕ, HomologicalComplex.extend.X K i ⟶
    HomologicalComplex.extend.X K j
  | some a, some b => BK a b
  | none, _ => 0
  | some _, none => 0

private lemma B_eq {i j : Option ℕ} {a b : ℕ} (hi : i = some a) (hj : j = some b) :
    B K BK i j = (HomologicalComplex.extend.XIso K hi).hom ≫ BK a b ≫
      (HomologicalComplex.extend.XIso K hj).inv := by
  subst hi hj
  simp only [HomologicalComplex.extend.XIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp]
  exact (Category.comp_id _).symm

private lemma B_none_left (i j : Option ℕ) (hi : i = none) : B K BK i j = 0 := by
  subst hi
  rfl

private lemma B_none_right (i j : Option ℕ) (hj : j = none) : B K BK i j = 0 := by
  subst hj
  cases i <;> rfl

/-- Auxiliary definition for `TauCeti.MixedComplex.extendNat`: the extension of `B` by zero, on the
extended complex. -/
noncomputable def extendB (i j : ℤ) : (K.extend e).X i ⟶ (K.extend e).X j :=
  B K BK ((e).r i) ((e).r j)

private lemma extendB_natCast (a b : ℕ) :
    extendB K BK a b = (K.extendXIso e (embeddingDownNatDownInt_f a)).hom ≫ BK a b ≫
      (K.extendXIso e (embeddingDownNatDownInt_f b)).inv :=
  B_eq K BK ((e).r_eq_some rfl) ((e).r_eq_some rfl)

private lemma extendB_of_neg_left (i j : ℤ) (hi : i < 0) : extendB K BK i j = 0 :=
  B_none_left K BK _ _ (ComplexShape.embeddingDownNatDownInt_r_eq_none_of_neg hi)

private lemma extendB_of_neg_right (i j : ℤ) (hj : j < 0) : extendB K BK i j = 0 :=
  B_none_right K BK _ _ (ComplexShape.embeddingDownNatDownInt_r_eq_none_of_neg hj)

private lemma natCast_succ_sub_one (n : ℕ) : ((n + 1 : ℕ) : ℤ) - 1 = n := by
  omega

private lemma neg_or_natCast (i : ℤ) : i < 0 ∨ ∃ n : ℕ, (n : ℤ) = i := by
  rcases lt_or_ge i 0 with hi | hi
  · exact .inl hi
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    exact .inr ⟨n, rfl⟩

end extendNatAux

section extendNat

variable (K : ChainComplex C ℕ) (BK : ∀ a b : ℕ, K.X a ⟶ K.X b)

open HomologicalComplex extendNatAux in
/-- **Extension by zero of an `ℕ`-graded mixed complex.** A chain complex `K` indexed by `ℕ` with
maps `B a b : K_a ⟶ K_b`, zero unless `b = a + 1`, such that `B ∘ B = 0`, `b B + B b = 0` in
positive degrees and `b ∘ B = 0` from degree `0`, extends by zero to a mixed complex graded by
`ℤ` whose underlying `b`-complex is `K.extend`. -/
noncomputable def extendNat (shape_BK : ∀ a b, a + 1 ≠ b → BK a b = 0)
    (BK_BK : ∀ a b c, BK a b ≫ BK b c = 0)
    (d_BK_add_BK_d :
      ∀ a, K.d (a + 1) a ≫ BK a (a + 1) + BK (a + 1) (a + 1 + 1) ≫ K.d (a + 1 + 1) (a + 1) = 0)
    (BK_d_zero : BK 0 1 ≫ K.d 1 0 = 0) : MixedComplex C where
  complex := K.extend e
  B := extendB K BK
  shape_B i j h := by
    obtain hi | ⟨a, rfl⟩ := neg_or_natCast i
    · exact extendB_of_neg_left K BK i j hi
    obtain hj | ⟨b, rfl⟩ := neg_or_natCast j
    · exact extendB_of_neg_right K BK _ j hj
    simp [extendB_natCast, shape_BK a b (by omega)]
  B_B i j l := by
    obtain hi | ⟨a, rfl⟩ := neg_or_natCast i
    · rw [extendB_of_neg_left K BK i j hi, zero_comp]
    obtain hj | ⟨b, rfl⟩ := neg_or_natCast j
    · rw [extendB_of_neg_right K BK _ j hj, zero_comp]
    obtain hl | ⟨c, rfl⟩ := neg_or_natCast l
    · rw [extendB_of_neg_right K BK _ l hl, comp_zero]
    simp [extendB_natCast, reassoc_of% (BK_BK a b c)]
  d_B_add_B_d i := by
    obtain hi | ⟨n, rfl⟩ := neg_or_natCast i
    · rw [(K.isZero_extend_embeddingDownNatDownInt_X hi).eq_of_src
        ((K.extend e).d i (i - 1)) 0,
        extendB_of_neg_left K BK i _ hi, zero_comp, zero_comp, add_zero]
    rw [← Nat.cast_succ, extendB_natCast,
      K.extend_d_eq e (embeddingDownNatDownInt_f _) (embeddingDownNatDownInt_f _)]
    rcases n with _ | m
    · rw [extendB_of_neg_left K BK _ _ (by simp)]
      simp [reassoc_of% BK_d_zero]
    · rw [natCast_succ_sub_one, extendB_natCast,
        K.extend_d_eq e (embeddingDownNatDownInt_f _) (embeddingDownNatDownInt_f _)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Preadditive.comp_add]
      simp only [← Category.assoc, ← Preadditive.add_comp, d_BK_add_BK_d m, zero_comp, comp_zero]

variable (shape_BK : ∀ a b, a + 1 ≠ b → BK a b = 0) (BK_BK : ∀ a b c, BK a b ≫ BK b c = 0)
  (d_BK_add_BK_d :
    ∀ a, K.d (a + 1) a ≫ BK a (a + 1) + BK (a + 1) (a + 1 + 1) ≫ K.d (a + 1 + 1) (a + 1) = 0)
  (BK_d_zero : BK 0 1 ≫ K.d 1 0 = 0)

@[simp]
lemma extendNat_complex :
    (extendNat K BK shape_BK BK_BK d_BK_add_BK_d BK_d_zero).complex = K.extend e :=
  rfl

/-- In natural degrees, `B` of `extendNat` is the given `B`. -/
lemma extendNat_B_natCast (a b : ℕ) :
    (extendNat K BK shape_BK BK_BK d_BK_add_BK_d BK_d_zero).B a b =
      (K.extendXIso e (embeddingDownNatDownInt_f a)).hom ≫ BK a b ≫
      (K.extendXIso e (embeddingDownNatDownInt_f b)).inv :=
  extendNatAux.extendB_natCast K BK a b

lemma extendNat_B_of_neg_left (i j : ℤ) (hi : i < 0) :
    (extendNat K BK shape_BK BK_BK d_BK_add_BK_d BK_d_zero).B i j = 0 :=
  extendNatAux.extendB_of_neg_left K BK i j hi

lemma extendNat_B_of_neg_right (i j : ℤ) (hj : j < 0) :
    (extendNat K BK shape_BK BK_BK d_BK_add_BK_d BK_d_zero).B i j = 0 :=
  extendNatAux.extendB_of_neg_right K BK i j hj

section Map

variable {K} {L : ChainComplex C ℕ} {BK} {BL : ∀ a b : ℕ, L.X a ⟶ L.X b}
  (shape_BL : ∀ a b, a + 1 ≠ b → BL a b = 0) (BL_BL : ∀ a b c, BL a b ≫ BL b c = 0)
  (d_BL_add_BL_d :
    ∀ a, L.d (a + 1) a ≫ BL a (a + 1) + BL (a + 1) (a + 1 + 1) ≫ L.d (a + 1 + 1) (a + 1) = 0)
  (BL_d_zero : BL 0 1 ≫ L.d 1 0 = 0)

/-- A chain map between chain complexes indexed by `ℕ` which commutes with the operators `B`
extends by zero to a morphism of mixed complexes. -/
@[no_expose]
noncomputable def extendNatMap (φ : K ⟶ L) (comm : ∀ a b, φ.f a ≫ BL a b = BK a b ≫ φ.f b) :
    extendNat K BK shape_BK BK_BK d_BK_add_BK_d BK_d_zero ⟶
      extendNat L BL shape_BL BL_BL d_BL_add_BL_d BL_d_zero where
  hom := HomologicalComplex.extendMap φ e
  comm_B i j := by
    obtain hi | ⟨a, rfl⟩ := extendNatAux.neg_or_natCast i
    · exact (K.isZero_extend_embeddingDownNatDownInt_X hi).eq_of_src _ _
    obtain hj | ⟨b, rfl⟩ := extendNatAux.neg_or_natCast j
    · exact (L.isZero_extend_embeddingDownNatDownInt_X hj).eq_of_tgt _ _
    rw [extendNat_B_natCast, extendNat_B_natCast,
      HomologicalComplex.extendMap_f φ e (embeddingDownNatDownInt_f a),
      HomologicalComplex.extendMap_f φ e (embeddingDownNatDownInt_f b)]
    simp [reassoc_of% comm]

/-- The chain map underlying `extendNatMap` is the extension by zero of the given one. -/
@[simp]
lemma extendNatMap_hom (φ : K ⟶ L) (comm : ∀ a b, φ.f a ≫ BL a b = BK a b ≫ φ.f b) :
    (extendNatMap shape_BK BK_BK d_BK_add_BK_d BK_d_zero shape_BL BL_BL d_BL_add_BL_d BL_d_zero
      φ comm).hom = HomologicalComplex.extendMap φ e :=
  (rfl)

end Map

end extendNat

end MixedComplex

end TauCeti
