/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Angular
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

/-!
# Infinity type of a Hecke character pulled back from the norm-one torus

A circle weight `e` on the norm-one torus gives the angular frequency `2e` under the pullback
along `y ↦ y / conj y`. The modulus exponent is zero, so the embedding exponents are `e` and
`−e` at conjugate embeddings. A nonzero weight in particular rules out finite order.

The weight and pullback conventions are those of `New.AutChar.HasWeight` and
`New.AutChar.HasWeight.baseChange_mul_upsilon_zpow_inv_apply` in lsernau/grh-lean,
`grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean` at `72fead1`.
-/

public section

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.IsCMField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {χ : cmNormOneIdeles E →ₜ* ℂˣ}
variable (hχ : ∀ x : cmNormOneIdeles E, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1)
variable {e : InfinitePlace E → ℤ}
variable (he : ∀ x : cmNormOneIdeles E, IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
  (χ x : ℂ) = ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ e w)

include he in
/-- On ideles with trivial finite part, the pullback has angular frequency `2 * e w` at each
infinite place `w`. Only the archimedean restriction of the character is needed. -/
theorem ofNormOne_apply_mk_of_toFiniteIdele_eq_one (y : IdeleGroup (𝓞 E) E)
    (hy : IdeleGroup.toFiniteIdele (𝓞 E) E y = 1) :
    (ofNormOne χ hχ (QuotientGroup.mk y) : ℂ) = ∏ w,
      (extensionEmbedding w (w.ideleInfiniteCoord y : w.Completion) /
        ‖extensionEmbedding w (w.ideleInfiniteCoord y : w.Completion)‖) ^ (2 * e w) := by
  rw [ofNormOne_apply_mk, he _ (by simp [map_div, toFiniteIdele_smul, hy])]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [w.extensionEmbedding_ideleInfiniteCoord_ideleDivConj, ← zpow_natCast, ← zpow_mul]
  norm_num

include he in
/-- The complex local component of the pullback is purely angular, with frequency `2e`. -/
theorem complexComponent_ofNormOne (w : {w : InfinitePlace E // w.IsComplex}) :
    (ofNormOne χ hχ).complexComponent w = complexUnitsCharacter 0 (2 * e w.val) := by
  classical
  ext z
  let c := Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.property)
  let u := c.symm z
  let y := IdeleGroup.ofCompletion (𝓞 E) E w.val u
  have hu : extensionEmbedding w.val (u : w.val.Completion) = (z : ℂ) := by
    simpa only [c, u, Units.mapContinuousMulEquiv_apply, Units.coe_map, MonoidHom.coe_ofClass,
      ContinuousMulEquiv.coe_toMulEquiv, continuousMulEquivComplexOfIsComplex_apply] using
      congrArg (fun a : ℂˣ ↦ (a : ℂ)) (ContinuousMulEquiv.apply_symm_apply c z)
  rw [complexComponent_apply, infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply,
    ofNormOne_apply_mk_of_toFiniteIdele_eq_one hχ he y
      (IdeleGroup.toFiniteIdele_ofCompletion _ _ _ _), coe_complexUnitsCharacter_apply,
    Complex.cpow_zero, one_mul, Finset.prod_eq_single w.val]
  · rw [w.val.ideleInfiniteCoord_ofCompletion_self, hu]
  · intro v _ hv
    simp [y, v.ideleInfiniteCoord_ofCompletion_of_ne hv]
  · simp

include he in
/-- The modulus exponent of the pullback vanishes, and the complex frequencies are twice the
weights of the original character. -/
theorem infinityType_ofNormOne :
    (ofNormOne χ hχ).infinityType =
      { realExponent := 0
        realParity := 0
        complexExponent := 0
        complexAngularFrequency := fun w ↦ 2 * e w.val } := by
  refine infinityType_eq_iff.mpr ⟨fun w ↦ ?_, complexComponent_ofNormOne hχ he⟩
  exact ((not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.val)) w.property).elim

include he in
/-- A pullback with a nonzero weight has infinite order. In particular its square is nontrivial. -/
theorem not_isFiniteOrder_ofNormOne (hne : e ≠ 0) : ¬ (ofNormOne χ hχ).IsFiniteOrder := by
  intro hfinite
  apply hne
  funext w
  have ht := infinityType_eq_toContinuous_realParity hfinite
  have hfreq := congrArg (fun t : ContinuousInfinityType E ↦
    t.complexAngularFrequency ⟨w, IsTotallyComplex.isComplex w⟩) ht
  rw [infinityType_ofNormOne hχ he, FiniteOrderInfinityType.toContinuous_complexAngularFrequency]
    at hfreq
  simpa using hfreq

include he in
/-- The pullback is algebraic: at each chosen complex embedding and its conjugate, the
exponents are respectively `e` and `−e`. -/
theorem exists_algebraicInfinityType_ofNormOne :
    ∃ n : AlgebraicInfinityType E, (ofNormOne χ hχ).infinityType = n.toContinuous ∧
      (∀ w : InfinitePlace E, n w.embedding = e w) ∧
      (∀ w : InfinitePlace E, n (ComplexEmbedding.conjugate w.embedding) = -e w) := by
  classical
  let n : AlgebraicInfinityType E := fun τ ↦
    if τ = (InfinitePlace.mk τ).embedding then e (InfinitePlace.mk τ) else -e (InfinitePlace.mk τ)
  have h₁ (w : InfinitePlace E) : n w.embedding = e w := by simp [n]
  have h₂ (w : InfinitePlace E) : n (ComplexEmbedding.conjugate w.embedding) = -e w := by
    have hn : ComplexEmbedding.conjugate w.embedding ≠ w.embedding := by
      intro hc
      exact (isComplex_iff.mp (IsTotallyComplex.isComplex w))
        (ComplexEmbedding.isReal_iff.2 hc)
    simp [n, mk_conjugate_eq, hn]
  refine ⟨n, ?_, h₁, h₂⟩
  rw [infinityType_ofNormOne hχ he]
  ext w
  · exact ((not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.val)) w.property).elim
  · exact ((not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.val)) w.property).elim
  · simp [h₁, h₂]
  · simp [h₁, h₂, two_mul, sub_neg_eq_add]

end TauCeti.GlobalNumberFields.HeckeCharacter
