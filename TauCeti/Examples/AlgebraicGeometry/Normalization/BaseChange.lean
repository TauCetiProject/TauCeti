/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Normalization.Normal

/-!
# Two limits of the universal property of relative normalization

* Relative normalization does not commute with arbitrary base change. For the open immersion
  `D(t) ⟶ Spec k[t]` it is `Spec k[t]`. After base change to `t = 0` the source is empty, and so is
  its normalization, but the base change of `Spec k[t]` is `Spec k`.
* A scheme which is integral over `J` and through which `f : Y ⟶ J` factors need not be the relative
  normalization of `J` in `Y`: a disjoint copy of `J` can be added.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Polynomial

universe u

namespace TauCeti.NormalizationExamples

section BaseChange

variable (k : Type u) [Field k]

/-- The open immersion `D(t) ⟶ Spec k[t]`. -/
noncomputable abbrev punctured :
    Spec (.of (Localization.Away (X : k[X]))) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away (X : k[X]))))

/-- The closed point `t = 0` of `Spec k[t]`. -/
noncomputable abbrev origin : Spec (.of k) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (evalRingHom (0 : k)))

/-- No point of `D(t)` lies over `t = 0`. -/
theorem isEmpty_pullback_punctured_origin :
    IsEmpty (pullback (punctured k) (origin k) : Scheme.{u}) := by
  refine ⟨fun x ↦ ?_⟩
  let y := pullback.fst (punctured k) (origin k) x
  let z := pullback.snd (punctured k) (origin k) x
  have h : punctured k y = origin k z := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  have hz : (X : k[X]) ∈ (origin k z).asIdeal := by
    change evalRingHom (0 : k) X ∈ z.asIdeal
    simp
  rw [← h] at hz
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (X : k[X])) (X : k[X])))

/-- The normalization of the affine line in the punctured line is the affine line. -/
theorem isIso_fromNormalization_punctured : IsIso (punctured k).fromNormalization :=
  have : Nonempty (Spec (.of (Localization.Away (X : k[X])))) :=
    have : Nontrivial (Localization.Away (X : k[X])) :=
      (IsLocalization.injective (Localization.Away (X : k[X]))
        (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (R := k)))).nontrivial
    inferInstanceAs (Nonempty (PrimeSpectrum _))
  have : IsDominant (punctured k) :=
    ⟨(punctured k).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsNormalScheme (Spec (.of k[X])) :=
    (isNormalScheme_Spec_iff (.of k[X])).mpr (inferInstanceAs (IsIntegrallyClosed k[X]))
  (punctured k).isIso_fromNormalization_of_isOpenImmersion fun _ _ ↦
    ⟨inferInstance, inferInstance⟩

/-- **Relative normalization does not commute with the base change to `t = 0`**: the comparison
morphism for `D(t) ⟶ Spec k[t]` is not an isomorphism. -/
theorem not_isIso_normalizationPullback_punctured_origin :
    ¬ IsIso ((punctured k).normalizationPullback (origin k)) := by
  intro h
  have := isIso_fromNormalization_punctured k
  -- the base change of the normalization `Spec k[t]` has a point
  obtain ⟨z⟩ : Nonempty (Spec (.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
  obtain ⟨y, hy⟩ := (punctured k).fromNormalization.surjective (origin k z)
  obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback y z hy
  -- but the normalization in the empty scheme is empty
  have : Nonempty (pullback.snd (punctured k) (origin k)).normalization :=
    ⟨inv ((punctured k).normalizationPullback (origin k)) w⟩
  exact (isEmpty_pullback_punctured_origin k).false
    (pullback.snd (punctured k) (origin k)).toNormalization.denseRange.nonempty.some

end BaseChange

section DisjointCopy

variable {Y J : Scheme.{u}} (f : Y ⟶ J) [QuasiCompact f] [QuasiSeparated f] [Nonempty J]

/-- The disjoint union of the normalization with a copy of `J` is integral over `J`, and `f` factors
through it, but the morphism from the normalization is not an isomorphism. -/
theorem not_isIso_normalizationDesc_coprod_inl :
    ¬ IsIso (f.normalizationDesc (f.toNormalization ≫ coprod.inl)
      (coprod.desc f.fromNormalization (𝟙 J)) (by simp)) := by
  have h : f.normalizationDesc (f.toNormalization ≫ coprod.inl)
      (coprod.desc f.fromNormalization (𝟙 J)) (by simp) = coprod.inl :=
    Scheme.Hom.normalization.hom_ext f _ _ (coprod.desc f.fromNormalization (𝟙 J))
      (by simp) (by simp) (by simp)
  rw [h]
  intro _
  obtain ⟨y⟩ := ‹Nonempty J›
  obtain ⟨x, hx⟩ := (coprod.inl : f.normalization ⟶ f.normalization ⨿ J).surjective
    ((coprod.inr : J ⟶ f.normalization ⨿ J) y)
  exact inl_ne_inr _ _ x y hx

end DisjointCopy

end TauCeti.NormalizationExamples
