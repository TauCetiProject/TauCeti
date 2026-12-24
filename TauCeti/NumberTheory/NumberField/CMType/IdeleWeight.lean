/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Archimedean
import TauCeti.Analysis.RCLike.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# Weights on norm-one ideles relative to a CM type

The CM type chooses a complex embedding above each infinite place. Changing the embedding
conjugates the circle coordinate, or equivalently negates its exponent. Ideles with trivial
finite part detect all exponents, so finite residue factors cannot hide a change in weight.

For a CM field, the angular factor of `x ∈ Eˣ` at `w` with exponent `2 e'(w)`,
`e' = Φ.weightToDefault e`, is `Φ_w(x / star x) ^ e w`
(`TauCeti.CMType.angular_zpow_weightToDefault`).
-/

public section

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion

namespace TauCeti.CMType

open GlobalNumberFields

variable {E : Type*} [Field E]

/-- Convert weights from the CM type `Φ` to the default infinite-place embeddings, negating
exactly the coordinates for which `Φ` chooses the conjugate embedding. -/
noncomputable def weightToDefault (Φ : CMType E) :
    (InfinitePlace E → ℤ) ≃+ (InfinitePlace E → ℤ) :=
  open scoped Classical in
  AddEquiv.piCongrRight fun w ↦ if w.embedding ∈ Φ then AddEquiv.refl ℤ else AddEquiv.neg ℤ

open scoped Classical in
/-- In a coordinate read through the conjugate embedding, the default exponent is negated. -/
theorem weightToDefault_apply (Φ : CMType E) (e : InfinitePlace E → ℤ) (w : InfinitePlace E) :
    Φ.weightToDefault e w = if w.embedding ∈ Φ then e w else -e w := by
  by_cases hw : w.embedding ∈ Φ <;> simp [weightToDefault, hw]

variable [NumberField E] [IsCMField E]

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- The weight character using the embeddings of `Φ` rather than the default representatives
of the infinite places. Conjugation on a circle coordinate negates its exponent. -/
noncomputable def normOneWeightCharacter (Φ : CMType E) (e : InfinitePlace E → ℤ) : U →ₜ* Circle :=
  GlobalNumberFields.normOneWeightCharacter (Φ.weightToDefault e)

/-- A CM-type weight character is the default weight character with signs adjusted by
`Φ.weightToDefault`. -/
theorem normOneWeightCharacter_def (Φ : CMType E) (e : InfinitePlace E → ℤ) :
    Φ.normOneWeightCharacter e = GlobalNumberFields.normOneWeightCharacter (Φ.weightToDefault e) :=
  (rfl)

/-- Weight zero gives the trivial character for any CM type. -/
@[simp] theorem normOneWeightCharacter_zero (Φ : CMType E) : Φ.normOneWeightCharacter 0 = 1 := by
  simp only [normOneWeightCharacter_def, map_zero, GlobalNumberFields.normOneWeightCharacter_zero]

/-- Addition of weights multiplies the corresponding characters for a fixed CM type. -/
@[simp] theorem normOneWeightCharacter_add (Φ : CMType E) (e f : InfinitePlace E → ℤ) :
    Φ.normOneWeightCharacter (e + f) = Φ.normOneWeightCharacter e * Φ.normOneWeightCharacter f := by
  simp only [normOneWeightCharacter_def, map_add, GlobalNumberFields.normOneWeightCharacter_add]

/-- Negating a weight inverts its character for a fixed CM type. -/
@[simp] theorem normOneWeightCharacter_neg (Φ : CMType E) (e : InfinitePlace E → ℤ) :
    Φ.normOneWeightCharacter (-e) = (Φ.normOneWeightCharacter e)⁻¹ := by
  simp only [normOneWeightCharacter_def, map_neg, GlobalNumberFields.normOneWeightCharacter_neg]

/-- Subtracting weights divides their characters for a fixed CM type. -/
@[simp] theorem normOneWeightCharacter_sub (Φ : CMType E) (e f : InfinitePlace E → ℤ) :
    Φ.normOneWeightCharacter (e - f) = Φ.normOneWeightCharacter e / Φ.normOneWeightCharacter f := by
  simp only [normOneWeightCharacter_def, map_sub, GlobalNumberFields.normOneWeightCharacter_sub]

/-- Scaling a weight by `n` raises its character to the `n`-th power for a fixed CM type. -/
@[simp↓] theorem normOneWeightCharacter_zsmul (Φ : CMType E) (n : ℤ) (e : InfinitePlace E → ℤ) :
    Φ.normOneWeightCharacter (n • e) = Φ.normOneWeightCharacter e ^ n := by
  simp only [normOneWeightCharacter_def, map_zsmul, GlobalNumberFields.normOneWeightCharacter_zsmul]

/-- The complex value of the weight character is the product of the powers of the coordinates
read through the completion embeddings of the CM type. -/
theorem coe_normOneWeightCharacter_apply (Φ : CMType E) (e : InfinitePlace E → ℤ) (x : U) :
    (Φ.normOneWeightCharacter e x : ℂ) =
      ∏ w, Φ.completionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ e w := by
  classical
  rw [normOneWeightCharacter_def, GlobalNumberFields.normOneWeightCharacter_apply]
  calc
    _ = ∏ w, (↑(w.normOneCircleCoord x ^ Φ.weightToDefault e w) : ℂ) :=
      map_prod Circle.coeHom _ _
    _ = _ := by
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      by_cases hw : w.embedding ∈ Φ
      · simp only [weightToDefault_apply, Φ.completionEmbedding_def, ite_eq_left hw,
          Circle.coe_zpow, coe_normOneCircleCoord]
      · have hcoord : (w.normOneCircleCoord x : ℂ)⁻¹ =
            (starRingEnd ℂ) (extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion)) := by
          rw [← Circle.coe_inv, Circle.coe_inv_eq_conj, coe_normOneCircleCoord]
        simp only [weightToDefault_apply, Φ.completionEmbedding_def, ite_eq_right hw,
          RingHom.comp_apply, Circle.coe_zpow, ← inv_zpow']
        exact congrArg (· ^ e w) hcoord

/-- The weight character is trivial on a norm-one idele with trivial infinite coordinates. -/
theorem normOneWeightCharacter_apply_of_ideleInfiniteCoord_eq_one (Φ : CMType E)
    (e : InfinitePlace E → ℤ) {x : U} (hx : ∀ w : InfinitePlace E, w.ideleInfiniteCoord x.val = 1) :
    Φ.normOneWeightCharacter e x = 1 := by
  rw [← Circle.coe_eq_one, coe_normOneWeightCharacter_apply]
  simp only [hx, Units.val_one, map_one, one_zpow, Finset.prod_const_one]

/-- At a principal norm-one idele, the weight character is the product of the powers of the
images of the global element under the embeddings of the CM type. -/
theorem coe_normOneWeightCharacter_unitEmbedding (Φ : CMType E) (e : InfinitePlace E → ℤ)
    (u : Eˣ) (hu : IdeleGroup.unitEmbedding (𝓞 E) E u ∈ U) :
    (Φ.normOneWeightCharacter e ⟨_, hu⟩ : ℂ) = ∏ w, Φ.embedding w u ^ e w := by
  rw [coe_normOneWeightCharacter_apply]
  simp only [ideleInfiniteCoord_unitEmbedding, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, completionEmbedding_algebraMap]

/-- For a fixed CM type, equality on the ideles with trivial finite part implies equality of
weights. -/
theorem eq_of_normOneWeightCharacter_eq_on_trivialFinite (Φ : CMType E)
    {e f : InfinitePlace E → ℤ} (h : ∀ x : U,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
        Φ.normOneWeightCharacter e x = Φ.normOneWeightCharacter f x) : e = f := by
  simp only [normOneWeightCharacter_def] at h
  exact Φ.weightToDefault.injective
    (GlobalNumberFields.eq_of_normOneWeightCharacter_eq_on_trivialFinite h)

/-- The angular factor of `x` at `w` with exponent `2 e'(w)`, `e' = Φ.weightToDefault e`, is
`Φ_w(x / star x) ^ e w`. -/
theorem angular_zpow_weightToDefault (Φ : CMType E) (e : InfinitePlace E → ℤ)
    (w : InfinitePlace E) (x : Eˣ) :
    (w.embedding (x : E) / (‖w.embedding (x : E)‖ : ℂ)) ^ (2 * Φ.weightToDefault e w) =
      Φ.embedding w ((x : E) / star (x : E)) ^ e w := by
  have hsq : (w.embedding (x : E) / (‖w.embedding (x : E)‖ : ℂ)) ^ (2 : ℤ) =
      w.embedding ((x : E) / star (x : E)) := by
    rw [zpow_ofNat]
    refine (RCLike.div_conj_eq_div_norm_sq _).symm.trans ?_
    rw [map_div₀, IsCMField.star_eq_complexConj, IsCMField.complexEmbedding_complexConj]
  rw [_root_.zpow_mul, hsq, weightToDefault_apply]
  by_cases h : w.embedding ∈ Φ
  · rw [ite_eq_left h, Φ.embedding_of_mem h]
  · have hy : star ((x : E) / star (x : E)) = ((x : E) / star (x : E))⁻¹ := by
      rw [star_div₀, star_star, inv_div]
    have hs : (star w.embedding) ((x : E) / star (x : E)) =
        w.embedding ((x : E) / star (x : E))⁻¹ := by
      refine (ComplexEmbedding.conjugate_coe_eq w.embedding _).trans ?_
      rw [← hy, IsCMField.star_eq_complexConj (_ / _),
        IsCMField.complexEmbedding_complexConj]
    rw [ite_eq_right h, Φ.embedding_of_notMem h, hs, map_inv₀, _root_.inv_zpow']

end TauCeti.CMType
