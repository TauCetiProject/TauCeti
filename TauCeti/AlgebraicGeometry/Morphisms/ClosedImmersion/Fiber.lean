/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Closed immersions detected on geometric fibres

A proper morphism is a closed immersion exactly when its base change along every geometric point
of the target is a closed immersion. No flatness is assumed, and the target is arbitrary. So a
proper morphism of schemes over a base, for instance a morphism between two families, can be
tested after base change to the algebraically closed fields over that base.

## References

* EGA IV₄, Proposition 17.2.6 and Corollary 18.12.6: a morphism locally of finite type is a
  monomorphism exactly when its fibres are, and a proper monomorphism is a closed immersion.
* The Stacks Project, [Tag 04XV](https://stacks.math.columbia.edu/tag/04XV) and
  [Tag 05VH](https://stacks.math.columbia.edu/tag/05VH).
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Closed immersions are detected on geometric fibres.** A proper morphism is a closed
immersion if and only if its base change along every point of the target with values in an
algebraically closed field is a closed immersion. -/
theorem isClosedImmersion_iff_forall_isAlgClosed [IsProper f] :
    IsClosedImmersion f ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y),
      IsClosedImmersion (pullback.snd f s) := by
  refine ⟨fun _ _ _ _ _ ↦ inferInstance, fun h ↦ ?_⟩
  -- The base change along any field-valued point descends from an algebraic closure.
  have h' (K : Type u) [Field K] (s : Spec (.of K) ⟶ Y) : IsClosedImmersion (pullback.snd f s) := by
    let q : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    have : Surjective q := inferInstanceAs (Surjective (Spec.map (CommRingCat.ofHom _)))
    have : Flat q := inferInstanceAs (Flat (Spec.map (CommRingCat.ofHom _)))
    exact MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsClosedImmersion)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := pullback.snd f s) (g := q)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
      (MorphismProperty.pullback_snd_pullback_snd (P := @IsClosedImmersion) f s q (q ≫ s) (𝟙 _)
        (by simp) (h _ (q ≫ s)))
  have : FormallyUnramified f :=
    f.formallyUnramified_of_formallyUnramified_baseChange_field fun K _ s ↦
      have := h' K s
      inferInstance
  have hinj (K : Type u) [Field K] :
      Function.Injective (fun x : Spec (.of K) ⟶ X ↦ x ≫ f) := fun x y hxy ↦ by
    replace hxy : x ≫ f = y ≫ f := hxy
    -- Both points are sections of the fibre over their common image.
    have := h' K (x ≫ f)
    have he : pullback.lift x (𝟙 _) (Category.id_comp (x ≫ f)).symm =
        pullback.lift y (𝟙 _) (hxy.symm.trans (Category.id_comp (x ≫ f)).symm) := by
      rw [← cancel_mono (pullback.snd f (x ≫ f)), pullback.lift_snd, pullback.lift_snd]
    simpa only [pullback.lift_fst] using congrArg (· ≫ pullback.fst f (x ≫ f)) he
  exact (IsClosedImmersion.iff_isProper_and_mono f).mpr
    ⟨inferInstance, (FormallyUnramified.mono_iff_universallyInjective f).mpr
      (((tfae_universallyInjective f).out 1 2).mpr @hinj)⟩

end AlgebraicGeometry
