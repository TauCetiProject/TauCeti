/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Analysis.Normed.Field.WithAbs
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Embedding

/-!
# The real numbers inside an archimedean completion

Let `w` be an infinite place of a field `K`. The completion `w.Completion` is a copy of `ℝ` when
`w` is real and of `ℂ` when `w` is complex, and in either case it contains a canonical copy of
`ℝ`: the real numbers are the elements sent into `ℝ ⊆ ℂ` by the extension embedding
`w.Completion → ℂ`. At a complex place this does not depend on the embedding chosen to represent
`w`, since the two conjugate embeddings agree on `ℝ`.

This file defines the resulting ring homomorphism `Completion.ofReal w : ℝ →+* w.Completion`. It
is characterized by `Completion.extensionEmbedding_ofReal`, it is an isometry onto its image, and
its normalized absolute value is `|r| ^ w.mult`. It supplies the positive real scalars at an
infinite place, for instance an idele at one infinite place with any prescribed idele norm: the
unit `completionNormSection w t = t ^ (1 / m_w)` has normalized absolute value `t`.

## Main definitions

* `NumberField.InfinitePlace.Completion.ofReal`: the embedding `ℝ →+* w.Completion`.
* `NumberField.InfinitePlace.Completion.realContinuousAlgEquiv` identifies `ℝ` with the completion
  at a real place as topological algebras over the ground field.
* `NumberField.InfinitePlace.completionNormSection`: the positive real number `t ^ (1 / m_w)`
  as a unit of the completion `K_w`, a continuous homomorphism `ℝ>0 →ₜ* K_wˣ`.

## Main results

* `NumberField.InfinitePlace.Completion.extensionEmbedding_ofReal`: the extension embedding sends
  `ofReal w r` to `r`; `NumberField.InfinitePlace.Completion.eq_ofReal_iff` says that this
  determines `ofReal w r`.
* `NumberField.InfinitePlace.Completion.norm_ofReal` and
  `NumberField.InfinitePlace.Completion.isometry_ofReal`: the embedding preserves absolute values.
* `NumberField.InfinitePlace.Completion.eq_ofReal_of_continuous`: `ofReal w` is the only continuous
  ring homomorphism `ℝ →+* K_w`. So the maps of completions preserve the copies of `ℝ`
  (`NumberField.InfinitePlace.Completion.congr_ofReal`,
  `NumberField.InfinitePlace.Completion.map_ofReal`).
* `NumberField.InfinitePlace.completionNormalizedAbsValue_ofReal`: the normalized absolute value
  of `ofReal w r` is `|r| ^ w.mult`.
* `NumberField.InfinitePlace.exists_completionNormalizedAbsValue_eq`: every nonnegative real
  number is a normalized absolute value.
* `NumberField.InfinitePlace.completionNormalizedAbsValue_completionNormSection`: the normalized
  absolute value of `completionNormSection w t` is `t`.

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter II, §4.
-/

public section
noncomputable section

open scoped NNReal

namespace NumberField.InfinitePlace

variable {K : Type*} [Field K] (w : InfinitePlace K)

namespace Completion

open scoped Classical in
/-- The real numbers inside the completion at an infinite place `w`: the inverse of
`w.Completion ≃+* ℝ` at a real place, and the inverse of `w.Completion ≃+* ℂ` restricted to `ℝ`
at a complex place. It is characterized by `extensionEmbedding_ofReal`. -/
def ofReal : ℝ →+* w.Completion :=
  if hw : w.IsReal then (ringEquivRealOfIsReal hw).symm.toRingHom
  else (ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)).symm.toRingHom.comp
    Complex.ofRealHom

/-- **Characterization of `ofReal`**: the extension embedding `w.Completion → ℂ` sends
`ofReal w r` to the real number `r`. -/
@[simp]
theorem extensionEmbedding_ofReal (r : ℝ) : extensionEmbedding w (ofReal w r) = r := by
  rw [ofReal]
  split_ifs with hw
  · rw [← extensionEmbeddingOfIsReal_apply hw, ← ringEquivRealOfIsReal_apply hw]
    simp
  · rw [← ringEquivComplexOfIsComplex_apply (not_isReal_iff_isComplex.mp hw)]
    simp

/-- An element of the completion is `ofReal w r` exactly when the extension embedding sends it to
`r`. -/
theorem eq_ofReal_iff {x : w.Completion} {r : ℝ} :
    x = ofReal w r ↔ extensionEmbedding w x = r := by
  rw [← extensionEmbedding_ofReal w r]
  exact (extensionEmbedding w).injective.eq_iff.symm

/-- At a real place, the real extension embedding sends `ofReal w r` to `r`. -/
@[simp]
theorem extensionEmbeddingOfIsReal_ofReal {w : InfinitePlace K} (hw : w.IsReal) (r : ℝ) :
    extensionEmbeddingOfIsReal hw (ofReal w r) = r :=
  Complex.ofReal_injective <| by
    rw [extensionEmbeddingOfIsReal_apply, extensionEmbedding_ofReal]

/-- At a real place, the maps from the completion to ℝ and back cancel. -/
@[simp]
theorem ofReal_extensionEmbeddingOfIsReal {w : InfinitePlace K} (hw : w.IsReal)
    (x : w.Completion) : ofReal w (extensionEmbeddingOfIsReal hw x) = x := by
  rw [eq_comm, eq_ofReal_iff, extensionEmbeddingOfIsReal_apply]

/-- At a real place, embedding an element of the ground field in ℝ and then in the
completion gives its canonical image in the completion. -/
@[simp]
theorem ofReal_embedding_of_isReal {w : InfinitePlace K} (hw : w.IsReal) (x : K) :
    ofReal w (embedding_of_isReal hw x) = algebraMap K w.Completion x := by
  rw [← extensionEmbeddingOfIsReal_algebraMap, ofReal_extensionEmbeddingOfIsReal]

section RealPlace

variable {w : InfinitePlace K} [Algebra K ℝ] (hw : w.IsReal)
  (he : algebraMap K ℝ = embedding_of_isReal hw)

/-- The isomorphism of topological `K`-algebras from `ℝ` to the completion at a real
place `w` when the algebra map is the embedding attached to `w`. Its inverse is
`extensionEmbeddingOfIsReal hw`. -/
def realContinuousAlgEquiv : ℝ ≃A[K] w.Completion where
  __ := AlgEquiv.ofCommutes (R := K) (ringEquivRealOfIsReal hw).symm fun x ↦ by
    apply (ringEquivRealOfIsReal hw).injective
    rw [RingEquiv.apply_symm_apply, he, ringEquivRealOfIsReal_apply,
      extensionEmbeddingOfIsReal_algebraMap]
  continuous_toFun := (isometryEquivRealOfIsReal hw).symm.continuous
  continuous_invFun := (isometryEquivRealOfIsReal hw).continuous

@[simp]
theorem realContinuousAlgEquiv_apply (x : ℝ) :
    realContinuousAlgEquiv hw he x = ofReal w x := by
  -- Expose the underlying algebra equivalence through the completion's coercions.
  erw [realContinuousAlgEquiv, ContinuousAlgEquiv.coe_mk, AlgEquiv.ofCommutes_apply]
  rw [RingEquiv.symm_apply_eq, ringEquivRealOfIsReal_apply, extensionEmbeddingOfIsReal_ofReal]

@[simp]
theorem realContinuousAlgEquiv_symm_apply (x : w.Completion) :
    (realContinuousAlgEquiv hw he).symm x = extensionEmbeddingOfIsReal hw x := by
  rw [ContinuousAlgEquiv.symm_apply_eq, realContinuousAlgEquiv_apply,
    ofReal_extensionEmbeddingOfIsReal]

end RealPlace

/-- The embedding of `ℝ` into an archimedean completion preserves absolute values. -/
@[simp]
theorem norm_ofReal (r : ℝ) : ‖ofReal w r‖ = |r| := by
  rw [← (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _),
    extensionEmbedding_ofReal, Complex.norm_real, Real.norm_eq_abs]

/-- The embedding of `ℝ` into an archimedean completion is an isometry. -/
theorem isometry_ofReal : Isometry (ofReal w) :=
  AddMonoidHomClass.isometry_of_norm (ofReal w) fun r ↦ by rw [norm_ofReal, Real.norm_eq_abs]

/-- The embedding of `ℝ` into an archimedean completion is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofReal : Continuous (ofReal w) :=
  (isometry_ofReal w).continuous

variable {w}

/-- The extension to `K_w` of any complex embedding is the identity on the copy of `ℝ`. -/
@[simp]
theorem extensionEmbeddingOf_ofReal (σ : K →+* ℂ) (r : ℝ) :
    extensionEmbeddingOf w σ (ofReal w r) = r := by
  by_cases h : σ = w.embedding
  · rw [h, extensionEmbeddingOf_embedding, extensionEmbedding_ofReal]
  · rw [extensionEmbeddingOf_of_ne w h, RingHom.comp_apply, extensionEmbedding_ofReal,
      Complex.conj_ofReal]

/-- **Uniqueness of `ofReal`**: it is the only continuous ring homomorphism from `ℝ` to an
archimedean completion. -/
theorem eq_ofReal_of_continuous {f : ℝ →+* w.Completion} (hf : Continuous f) : f = ofReal w :=
  RingHom.ext fun r ↦ (eq_ofReal_iff w).2 <| by
    rw [← RingHom.comp_apply, Complex.ringHom_eq_ofReal_of_continuous
      (f := (extensionEmbedding w).comp f) ((isometry_extensionEmbedding w).continuous.comp hf),
      Complex.ofRealHom_eq_coe]

variable {L : Type*} [Field L] {w' : InfinitePlace L}

/-- The isomorphism of completions that extends a field isomorphism is the identity on the copies of
`ℝ`. -/
@[simp]
theorem congr_ofReal {e : K ≃+* L} (h : ∀ x, w' (e x) = w x) (r : ℝ) :
    AbsoluteValue.Completion.congr e h (ofReal w r) = ofReal w' r := by
  rw [← eq_ofReal_of_continuous
    (f := (AbsoluteValue.Completion.congr e h : w.Completion →+* w'.Completion).comp (ofReal w))
    ((AbsoluteValue.Completion.continuous_congr h).comp (continuous_ofReal w)),
    RingHom.comp_apply, RingHom.coe_coe]

/-- For a place `w'` of an extension above `w`, the map of completions is the identity on the copies
of `ℝ`. -/
@[simp]
theorem map_ofReal [Algebra K L] [w'.LiesOver w] (r : ℝ) :
    AbsoluteValue.Completion.map w.val w'.val (ofReal w r) = ofReal w' r := by
  rw [← eq_ofReal_of_continuous
    (f := (AbsoluteValue.Completion.map w.val w'.val).comp (ofReal w))
    ((AbsoluteValue.Completion.isometry_map _ _).continuous.comp (continuous_ofReal w)),
    RingHom.comp_apply]

end Completion

/-- The normalized absolute value of a real number in the completion at `w` is its absolute
value raised to the multiplicity of `w`. -/
theorem completionNormalizedAbsValue_ofReal (r : ℝ) :
    completionNormalizedAbsValue w (Completion.ofReal w r) = |r| ^ w.mult := by
  rw [completionNormalizedAbsValue_apply, Completion.norm_ofReal]

/-- Every nonnegative real number is the normalized absolute value of an element of the completion
at an infinite place, namely of the real number `t ^ (1 / m_w)`. -/
theorem exists_completionNormalizedAbsValue_eq {t : ℝ} (ht : 0 ≤ t) :
    ∃ x : w.Completion, completionNormalizedAbsValue w x = t :=
  ⟨Completion.ofReal w (t ^ (w.mult : ℝ)⁻¹), by
    rw [completionNormalizedAbsValue_ofReal, abs_of_nonneg (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul ht, inv_mul_cancel₀ (by exact_mod_cast w.mult_ne_zero), Real.rpow_one]⟩

/-! ### The positive real units of norm `t` -/

/-- The positive real number `t ^ (1 / m_w)` as a unit of the completion at the infinite place
`w`, where `m_w` is the multiplicity of `w`. Its normalized absolute value is `t`
(`completionNormalizedAbsValue_completionNormSection`). -/
def completionNormSection : ℝ≥0ˣ →ₜ* w.Completionˣ where
  toMonoidHom := Units.map <|
    ((Completion.ofReal w).toMonoidHom.comp NNReal.toRealHom.toMonoidHom).comp
      (NNReal.rpowMonoidHom (w.mult : ℝ)⁻¹)
  continuous_toFun := Continuous.units_map _ <|
    (Completion.continuous_ofReal w).comp <| NNReal.continuous_coe.comp <|
      NNReal.continuous_rpow_const (by positivity)

/-- The underlying element of `completionNormSection w t` is the real number `t ^ (1 / m_w)`. -/
@[simp]
theorem coe_completionNormSection (t : ℝ≥0ˣ) :
    (completionNormSection w t : w.Completion) =
      Completion.ofReal w ((t : ℝ≥0) ^ (w.mult : ℝ)⁻¹ : ℝ≥0) :=
  (rfl)

/-- The normalized absolute value of `completionNormSection w t` is `t`. -/
theorem completionNormalizedAbsValue_completionNormSection (t : ℝ≥0ˣ) :
    completionNormalizedAbsValue w (completionNormSection w t) = (t : ℝ≥0) := by
  rw [coe_completionNormSection, completionNormalizedAbsValue_ofReal, NNReal.abs_eq,
    ← NNReal.coe_pow, NNReal.rpow_inv_natCast_pow _ w.mult_ne_zero]

end NumberField.InfinitePlace
