/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Relative normalization does not commute with arbitrary base change

For the open immersion `D(t) ⟶ Spec k[t]` the relative normalization is `Spec k[t]`. After base
change to `t = 0` the source is empty, and so is its normalization, but the base change of
`Spec k[t]` is `Spec k`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Polynomial

universe u

namespace TauCeti.NormalizationExamples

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
  have : IsEmpty (pullback (origin k) (punctured k) : Scheme.{u}) :=
    (Scheme.isEmpty_pullback_SpecMap_localizationAway_iff X _ (origin k)).mpr fun z ↦
      -- the point `origin k z` is `PrimeSpectrum.comap (evalRingHom 0) z`, by `Spec.map_apply`
      (Ideal.mem_comap (f := evalRingHom (0 : k))).mpr (by simp)
  exact Function.isEmpty (pullbackSymmetry (punctured k) (origin k)).hom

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

end TauCeti.NormalizationExamples
