/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.NumberTheory.NumberField.TotallyPositive

/-!
# Infinity type of a Hecke character pulled back from the norm-one torus

A circle weight `e` on the norm-one torus gives the angular frequency `2e` under the pullback
along `y ↦ y / conj y`. The modulus exponent is zero, so the embedding exponents are `e` and
`−e` at conjugate embeddings: the infinity type is that of the algebraic infinity type
`normOneInfinityType e`. A nonzero weight in particular rules out finite order.

The weight and pullback conventions are those of `New.AutChar.HasWeight` and
`New.AutChar.HasWeight.baseChange_mul_upsilon_zpow_inv_apply` in lsernau/grh-lean,
`grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean` at `72fead1`.
`TauCeti.GlobalNumberFields.HeckeCharacter.prod_zpow_neg_normOneInfinityType_of_support` is
adapted from a step of the proof of `New.AutChar.exists_pair_heckeCoeff_ne` in
`grh/src/Lib/GaloisRep/Main/AllRanks.lean` of lsernau/grh-lean at
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.IsCMField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

open scoped Classical in
/-- The algebraic infinity type of the base change of a character of the norm-one torus of weight
`e`: the exponent at `τ` is `e(w)` if `τ` is the embedding `w.embedding` of its place `w`, and
`-e(w)` if it is the conjugate embedding. -/
noncomputable def normOneInfinityType (e : InfinitePlace E → ℤ) : AlgebraicInfinityType E :=
  fun τ ↦ if τ = (mk τ).embedding then e (mk τ) else -e (mk τ)

omit [NumberField E] [IsCMField E] in
/-- The exponent of `normOneInfinityType e` at `w.embedding` is `e(w)`. -/
@[simp]
theorem normOneInfinityType_embedding (e : InfinitePlace E → ℤ) (w : InfinitePlace E) :
    normOneInfinityType e w.embedding = e w := by
  simp [normOneInfinityType]

/-- The exponent of `normOneInfinityType e` at the conjugate of `w.embedding` is `-e(w)`. -/
@[simp]
theorem normOneInfinityType_conjugate (e : InfinitePlace E → ℤ) (w : InfinitePlace E) :
    normOneInfinityType e (ComplexEmbedding.conjugate w.embedding) = -e w := by
  have hn : ComplexEmbedding.conjugate w.embedding ≠ w.embedding := fun hc ↦
    (isComplex_iff.mp (IsTotallyComplex.isComplex w)) (ComplexEmbedding.isReal_iff.2 hc)
  simp [normOneInfinityType, mk_conjugate_eq, hn]

/-- The exponents of `normOneInfinityType e` at conjugate embeddings add up to `0`. -/
theorem normOneInfinityType_add_conjugate (e : InfinitePlace E → ℤ) (τ : E →+* ℂ) :
    normOneInfinityType e τ + normOneInfinityType e (ComplexEmbedding.conjugate τ) = 0 := by
  obtain ⟨w, rfl | rfl⟩ : ∃ w : InfinitePlace E,
      τ = w.embedding ∨ τ = ComplexEmbedding.conjugate w.embedding :=
    ⟨mk τ, (embedding_mk_eq τ).imp Eq.symm fun h ↦ by
      rw [h, ComplexEmbedding.involutive_conjugate E τ]⟩
  · rw [normOneInfinityType_embedding, normOneInfinityType_conjugate, add_neg_cancel]
  · rw [ComplexEmbedding.involutive_conjugate E w.embedding, normOneInfinityType_conjugate,
      normOneInfinityType_embedding, neg_add_cancel]

/-- For `γ ∈ Eˣ` and a weight `e` supported at one infinite place `v₀`, the value
`∏_τ τ(γ)^{-n_τ}` of the base change of a character of weight `e` at `γ` (with
`n = normOneInfinityType e`) is the power `e(v₀)` of `σ(conj γ / γ)` for `σ = v₀.embedding`. -/
theorem prod_zpow_neg_normOneInfinityType_of_support {e : InfinitePlace E → ℤ}
    {v₀ : InfinitePlace E} (he : ∀ v, v ≠ v₀ → e v = 0) (γ : Eˣ) :
    ∏ τ : E →+* ℂ, τ (γ : E) ^ (-normOneInfinityType e τ) =
      v₀.embedding ((complexConj E (γ : E)) / γ) ^ e v₀ := by
  have hne : ComplexEmbedding.conjugate v₀.embedding ≠ v₀.embedding := fun hc ↦
    (isComplex_iff.mp (IsTotallyComplex.isComplex v₀)) (ComplexEmbedding.isReal_iff.2 hc)
  rw [Fintype.prod_eq_mul v₀.embedding (ComplexEmbedding.conjugate v₀.embedding) hne.symm
    fun τ hτ ↦ ?_]
  · rw [normOneInfinityType_embedding, normOneInfinityType_conjugate, neg_neg,
      ComplexEmbedding.conjugate_coe_eq, ← complexEmbedding_complexConj, map_div₀, div_zpow,
      zpow_neg, div_eq_mul_inv, mul_comm]
  · have hmk : mk τ ≠ v₀ := by
      rintro rfl
      rcases embedding_mk_eq τ with h | h
      · exact hτ.1 h.symm
      · exact hτ.2 (by rw [h, ComplexEmbedding.conjugate, ComplexEmbedding.conjugate, star_star])
    obtain ⟨v, hv⟩ : ∃ v, mk τ = v := ⟨_, rfl⟩
    have hv₀ : v ≠ v₀ := hv ▸ hmk
    have h0 : normOneInfinityType e τ = 0 := by
      rcases hv ▸ embedding_mk_eq τ with h | h
      · rw [← h, normOneInfinityType_embedding, he v hv₀]
      · -- `h` reads `v.embedding = conj τ`; restate it as `τ = conj v.embedding` to rewrite `τ`.
        rw [show τ = ComplexEmbedding.conjugate v.embedding by
          rw [h, ComplexEmbedding.conjugate, ComplexEmbedding.conjugate, star_star],
          normOneInfinityType_conjugate, he v hv₀, neg_zero]
    simp [h0]

variable {χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ}
variable (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
  x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1)
variable {e : InfinitePlace E → ℤ}
variable (he : ∀ x : normOneIdeles (maximalRealSubfield E) E,
  IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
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
    rw [← continuousMulEquivComplexOfIsComplex_apply w.property]
    exact congrArg Units.val (c.apply_symm_apply z)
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
  exact (not_isReal_of_isTotallyComplex w.val w.property).elim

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
/-- The infinity type of the pullback is that of the algebraic infinity type
`normOneInfinityType e`. -/
theorem infinityType_ofNormOne_eq_toContinuous :
    (ofNormOne χ hχ).infinityType = (normOneInfinityType e).toContinuous := by
  rw [infinityType_ofNormOne hχ he]
  ext w
  · exact (not_isReal_of_isTotallyComplex w.val w.property).elim
  · exact (not_isReal_of_isTotallyComplex w.val w.property).elim
  · simp
  · simp [two_mul, sub_neg_eq_add]

end TauCeti.GlobalNumberFields.HeckeCharacter
