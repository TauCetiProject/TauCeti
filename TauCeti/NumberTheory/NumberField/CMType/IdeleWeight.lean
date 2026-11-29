/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Archimedean

/-!
# Weights on norm-one ideles relative to a CM type

The CM type chooses a complex embedding above each infinite place. Changing the embedding
conjugates the circle coordinate, or equivalently negates its exponent. Ideles with trivial
finite part detect all exponents, so finite residue factors cannot hide a change in weight.
-/

public section

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion

namespace TauCeti.CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- The weight character using the embeddings of `Φ` rather than the default representatives
of the infinite places. Conjugation on a circle coordinate negates its exponent. -/
noncomputable def normOneWeightCharacter (Φ : CMType E) (e : InfinitePlace E → ℤ) : U →ₜ* Circle :=
  open scoped Classical in
  GlobalNumberFields.normOneWeightCharacter (fun w ↦ if w.embedding ∈ Φ then e w else -e w)

/-- Weight zero gives the trivial character for any CM type. -/
@[simp] theorem normOneWeightCharacter_zero (Φ : CMType E) : Φ.normOneWeightCharacter 0 = 1 := by
  unfold normOneWeightCharacter
  convert GlobalNumberFields.normOneWeightCharacter_zero (E := E) using 2
  funext w
  simp

/-- Addition of weights multiplies the corresponding characters for a fixed CM type. -/
@[simp] theorem normOneWeightCharacter_add (Φ : CMType E) (e f : InfinitePlace E → ℤ) :
    Φ.normOneWeightCharacter (e + f) = Φ.normOneWeightCharacter e * Φ.normOneWeightCharacter f := by
  unfold normOneWeightCharacter
  rw [← GlobalNumberFields.normOneWeightCharacter_add]
  congr 1
  funext w
  by_cases hw : w.embedding ∈ Φ <;> simp [hw, add_comm]

/-- The complex value of the weight character is the product of the powers of the coordinates
read through the completion embeddings of the CM type. -/
theorem coe_normOneWeightCharacter_apply (Φ : CMType E) (e : InfinitePlace E → ℤ) (x : U) :
    (Φ.normOneWeightCharacter e x : ℂ) =
      ∏ w, Φ.completionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ e w := by
  classical
  unfold normOneWeightCharacter
  rw [GlobalNumberFields.normOneWeightCharacter_apply]
  calc
    _ = ∏ w, (↑(w.normOneCircleCoord x ^ (if w.embedding ∈ Φ then e w else -e w)) : ℂ) := by
      exact map_prod Circle.coeHom _ _
    _ = _ := by
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [Φ.completionEmbedding_def]
      by_cases hw : w.embedding ∈ Φ
      · rw [ite_eq_left hw, ite_eq_left hw, Circle.coe_zpow, coe_normOneCircleCoord]
      · rw [ite_eq_right hw, ite_eq_right hw, RingHom.comp_apply, zpow_neg, ← inv_zpow,
          Circle.coe_zpow]
        have hcoord : (↑(w.normOneCircleCoord x)⁻¹ : ℂ) =
            (starRingEnd ℂ) (extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion)) := by
          rw [Circle.coe_inv_eq_conj, coe_normOneCircleCoord]
        rw [hcoord]

/-- For a fixed CM type, equality on the ideles with trivial finite part implies equality of
weights. -/
theorem eq_of_normOneWeightCharacter_eq_on_trivialFinite (Φ : CMType E)
    {e f : InfinitePlace E → ℤ} (h : ∀ x : U,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
        Φ.normOneWeightCharacter e x = Φ.normOneWeightCharacter f x) : e = f := by
  unfold normOneWeightCharacter at h
  have hw := GlobalNumberFields.eq_of_normOneWeightCharacter_eq_on_trivialFinite h
  funext w
  by_cases hm : w.embedding ∈ Φ <;> simpa [hm] using congrFun hw w

end TauCeti.CMType
