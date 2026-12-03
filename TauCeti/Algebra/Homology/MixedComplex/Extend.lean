/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import TauCeti.Algebra.Homology.MixedComplex.Basic
import Mathlib.Tactic.Ring

/-!
# Mixed complexes graded by `ℕ`, extended by zero

A mixed complex graded by the natural numbers, such as the normalized Hochschild complex of an
algebra with Connes' operator, is a chain complex `K` indexed by `ℕ` with maps
`B a b : K_a ⟶ K_b`, zero unless `b = a + 1`, such that `B ∘ B = 0`, `b B + B b = 0` in positive
degrees and `b B = 0` from degree `0` to degree `0`. Extending `K` by zero into negative degrees
(`HomologicalComplex.extend` along `TauCeti.ComplexShape.embeddingDownNatDownInt`, the inclusion
`ℕ → ℤ`) and `B` by zero gives a mixed complex graded by `ℤ`, `TauCeti.MixedComplex.ofNat`.
In degree `0` the relation `b B + B b = 0` becomes `b B = 0`, because the outgoing `b` lands in
the zero object in degree `-1`.

## Main definitions

* `TauCeti.ComplexShape.embeddingDownNatDownInt`: the embedding of `ComplexShape.down ℕ` into
  `ComplexShape.down ℤ` given by `n ↦ n`.
* `TauCeti.MixedComplex.ofNat`: the extension by zero of an `ℕ`-graded mixed complex.
-/

@[expose] public section

open CategoryTheory Limits

namespace TauCeti

/-- The embedding of complex shapes `down ℕ → down ℤ` sending `n` to `n`. -/
@[simps!]
def ComplexShape.embeddingDownNatDownInt :
    (ComplexShape.down ℕ).Embedding (ComplexShape.down ℤ) :=
  .mk' _ _ (fun n ↦ (n : ℤ)) (fun _ _ h ↦ by simpa using h) (by intro i j; simp; omega)

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

local notation "e" => ComplexShape.embeddingDownNatDownInt

namespace ofNatAux

variable (K : ChainComplex C ℕ) (BK : ∀ a b : ℕ, K.X a ⟶ K.X b)

/-- Auxiliary definition for `TauCeti.MixedComplex.ofNat`: the extension of `B` by zero, on the
degrees `Option ℕ` of `HomologicalComplex.extend`. -/
noncomputable def B : ∀ i j : Option ℕ, HomologicalComplex.extend.X K i ⟶
    HomologicalComplex.extend.X K j
  | some a, some b => BK a b
  | none, _ => 0
  | some _, none => 0

lemma B_eq {i j : Option ℕ} {a b : ℕ} (hi : i = some a) (hj : j = some b) :
    B K BK i j = (HomologicalComplex.extend.XIso K hi).hom ≫ BK a b ≫
      (HomologicalComplex.extend.XIso K hj).inv := by
  subst hi hj
  simp only [HomologicalComplex.extend.XIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp]
  exact (Category.comp_id _).symm

lemma B_none_left (i j : Option ℕ) (hi : i = none) : B K BK i j = 0 := by
  subst hi
  rfl

lemma B_none_right (i j : Option ℕ) (hj : j = none) : B K BK i j = 0 := by
  subst hj
  cases i <;> rfl

lemma r_natCast (a : ℕ) : (e).r (a : ℤ) = some a :=
  (e).r_eq_some (by simp)

lemma r_of_neg (i : ℤ) (hi : i < 0) : (e).r i = none :=
  (e).r_eq_none i fun a ha ↦ by simp at ha; omega

end ofNatAux

namespace ofNatAux

variable (K : ChainComplex C ℕ) (BK : ∀ a b : ℕ, K.X a ⟶ K.X b)

/-- Auxiliary definition for `TauCeti.MixedComplex.ofNat`: the extension of `B` by zero, on the
extended complex. -/
noncomputable def extendB (i j : ℤ) : (K.extend e).X i ⟶ (K.extend e).X j :=
  B K BK ((e).r i) ((e).r j)

lemma extendB_eq {i j : ℤ} {a b : ℕ} (ha : (e).f a = i) (hb : (e).f b = j) :
    extendB K BK i j = (K.extendXIso e ha).hom ≫ BK a b ≫ (K.extendXIso e hb).inv :=
  B_eq K BK ((e).r_eq_some ha) ((e).r_eq_some hb)

lemma extendB_of_neg_left (i j : ℤ) (hi : i < 0) : extendB K BK i j = 0 :=
  B_none_left K BK _ _ (r_of_neg i hi)

lemma extendB_of_neg_right (i j : ℤ) (hj : j < 0) : extendB K BK i j = 0 :=
  B_none_right K BK _ _ (r_of_neg j hj)

lemma isZero_extend_X_of_neg (i : ℤ) (hi : i < 0) : IsZero ((K.extend e).X i) :=
  K.isZero_extend_X' e i (r_of_neg i hi)

end ofNatAux

open HomologicalComplex ofNatAux in
/-- **Extension by zero of an `ℕ`-graded mixed complex.** A chain complex `K` indexed by `ℕ` with
maps `B a b : K_a ⟶ K_b`, zero unless `b = a + 1`, such that `B ∘ B = 0`, `b B + B b = 0` in
positive degrees and `b ∘ B = 0` from degree `0`, extends by zero to a mixed complex graded by
`ℤ` whose underlying `b`-complex is `K.extend`. -/
noncomputable def ofNat (K : ChainComplex C ℕ) (BK : ∀ a b : ℕ, K.X a ⟶ K.X b)
    (shape_BK : ∀ a b, a + 1 ≠ b → BK a b = 0) (BK_BK : ∀ a b c, BK a b ≫ BK b c = 0)
    (d_BK_add_BK_d :
      ∀ a, K.d (a + 1) a ≫ BK a (a + 1) + BK (a + 1) (a + 2) ≫ K.d (a + 2) (a + 1) = 0)
    (BK_d_zero : BK 0 1 ≫ K.d 1 0 = 0) : MixedComplex C where
  complex := K.extend e
  B := extendB K BK
  shape_B i j h := by
    rcases lt_or_ge i 0 with hi | hi
    · exact extendB_of_neg_left K BK i j hi
    rcases lt_or_ge j 0 with hj | hj
    · exact extendB_of_neg_right K BK i j hj
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [extendB_eq K BK (a := a) (b := b) (by simp) (by simp), shape_BK a b (by omega)]
    simp
  B_B i j l := by
    rcases lt_or_ge i 0 with hi | hi
    · rw [extendB_of_neg_left K BK i j hi, zero_comp]
    rcases lt_or_ge j 0 with hj | hj
    · rw [extendB_of_neg_right K BK i j hj, zero_comp]
    rcases lt_or_ge l 0 with hl | hl
    · rw [extendB_of_neg_right K BK j l hl, comp_zero]
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le hl
    rw [extendB_eq K BK (a := a) (b := b) (by simp) (by simp),
      extendB_eq K BK (a := b) (b := c) (by simp) (by simp)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% (BK_BK a b c)]
    simp
  d_B_add_B_d i := by
    rcases lt_or_ge i 0 with hi | hi
    · rw [(isZero_extend_X_of_neg K i hi).eq_of_src ((K.extend e).d i (i - 1)) 0,
        extendB_of_neg_left K BK i _ hi, zero_comp, zero_comp, add_zero]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [extendB_eq K BK (i := n) (j := n + 1) (a := n) (b := n + 1) (by simp) (by simp),
      K.extend_d_eq e (i' := (n : ℤ) + 1) (j' := n) (i := n + 1) (j := n) (by simp) (by simp)]
    rcases n with _ | m
    · rw [(isZero_extend_X_of_neg K _ (by simp)).eq_of_tgt ((K.extend e).d _ _) 0]
      simp [reassoc_of% BK_d_zero]
    · rw [extendB_eq K BK (i := ((m + 1 : ℕ) : ℤ) - 1) (j := ((m + 1 : ℕ) : ℤ)) (a := m)
          (b := m + 1) (by simp) (by simp),
        K.extend_d_eq e (i' := ((m + 1 : ℕ) : ℤ)) (j' := ((m + 1 : ℕ) : ℤ) - 1) (i := m + 1)
          (j := m) (by simp) (by simp)]
      have h := d_BK_add_BK_d m
      rw [show m + 2 = m + 1 + 1 from rfl] at h
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Preadditive.comp_add]
      simp only [← Category.assoc, ← Preadditive.add_comp, h, zero_comp, comp_zero]

end MixedComplex

end TauCeti
