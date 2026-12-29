/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Evaluation
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.GlobalGeneration
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.UniversalProperty
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection

/-!
# Relative projective maps from generated line bundles

For a relatively globally generated invertible sheaf `L` on `X` over `S`, evaluation
`f^* f_* L ⟶ L` is an invertible quotient. When `f_* L` is quasi-coherent, its classifying map
is the canonical morphism `X ⟶ P_S(f_* L)`. It lies over `S`, pulls the twisting sheaf `𝒪(1)`
back to `L`, and is characterized by recovering evaluation from the tautological quotient.
Quasi-coherence of the pushforward holds, in particular, for quasi-compact quasi-separated `f`.
The morphism `X ⟶ P_S(f_* L)` is quasi-compact, quasi-separated, universally closed or proper when
`f` is.

Over a quasi-compact base, sufficiently high relatively ample twists of any invertible sheaf
therefore come from morphisms to projective bundles. These are morphisms with a specified
pullback of `𝒪(1)`; no immersion property is asserted.

The construction uses `projectiveBundle.classifyingMap` and its universal property.

## References

* The Stacks Project, Section 27.21, *Projective bundles*.
* R. Hartshorne, *Algebraic Geometry*, Chapter II, Sections 5 and 7.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

section Generated

variable {X S : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S)
  [((pushforward f).obj L.obj).IsQuasicoherent]

/-- Relative evaluation with source given by quasi-coherent pullback of the direct image. -/
noncomputable def relativeEvaluation :
    ((QuasicoherentSheaf.pullback f).obj
      ⟨(pushforward f).obj L.obj, inferInstance⟩).obj ⟶ L.obj :=
  (QuasicoherentSheaf.pullbackCompιIso f).hom.app
    ⟨(pushforward f).obj L.obj, inferInstance⟩ ≫
      (pullbackPushforwardAdjunction f).counit.app L.obj

/-- Relative evaluation is the adjunction counit after the pullback comparison. -/
theorem relativeEvaluation_def :
    L.relativeEvaluation f =
      (QuasicoherentSheaf.pullbackCompιIso f).hom.app
        ⟨(pushforward f).obj L.obj, inferInstance⟩ ≫
          (pullbackPushforwardAdjunction f).counit.app L.obj :=
  (rfl)

/-- The inverse pullback comparison identifies relative evaluation with the adjunction counit. -/
@[simp]
theorem eqToHom_relativeEvaluation :
    eqToHom (QuasicoherentSheaf.pullback_obj_obj f
        ⟨(pushforward f).obj L.obj, inferInstance⟩).symm ≫ L.relativeEvaluation f =
      (pullbackPushforwardAdjunction f).counit.app L.obj := by
  rw [← QuasicoherentSheaf.pullbackCompιIso_inv_app, relativeEvaluation_def]
  exact Iso.inv_hom_id_app_assoc (QuasicoherentSheaf.pullbackCompιIso f)
    ⟨(pushforward f).obj L.obj, inferInstance⟩ _

/-- Relative global generation makes the quasi-coherent evaluation quotient an epimorphism. -/
theorem epi_relativeEvaluation
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) :
    Epi (L.relativeEvaluation f) := by
  -- Instance search does not identify the underlying sheaf category of the natural
  -- isomorphism with `X.Modules`. Supply the component instances in `X.Modules` explicitly.
  have hc : Epi (C := X.Modules) ((pullbackPushforwardAdjunction f).counit.app L.obj) :=
    hL.epi_counit
  have hi : IsIso (C := X.Modules) ((QuasicoherentSheaf.pullbackCompιIso f).hom.app
      ⟨(pushforward f).obj L.obj, inferInstance⟩) :=
    ((QuasicoherentSheaf.pullbackCompιIso f).app
      ⟨(pushforward f).obj L.obj, inferInstance⟩).isIso_hom
  have he := IsIso.epi_of_iso (C := X.Modules)
    ((QuasicoherentSheaf.pullbackCompιIso f).hom.app
      ⟨(pushforward f).obj L.obj, inferInstance⟩)
  rw [relativeEvaluation_def]
  exact epi_comp (C := X.Modules) _ _

/-- The morphism over `S` defined by the complete relative linear system of `L`, using the
invertible evaluation quotient `f^* f_* L ⟶ L`. -/
noncomputable def relativeProjectiveMap
    (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) :
    X ⟶ projectiveBundle S ((pushforward f).obj L.obj) := by
  letI := L.epi_relativeEvaluation f hL
  exact projectiveBundle.classifyingMap f ⟨(pushforward f).obj L.obj, inferInstance⟩ L
    (L.relativeEvaluation f)

variable (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f)

/-- The relative linear-system map classifies the relative evaluation quotient. -/
theorem relativeProjectiveMap_def :
    letI := L.epi_relativeEvaluation f hL
    L.relativeProjectiveMap f hL =
      projectiveBundle.classifyingMap f ⟨(pushforward f).obj L.obj, inferInstance⟩ L
        (L.relativeEvaluation f) :=
  (rfl)

/-- The morphism defined by a relative linear system lies over its original base. -/
@[reassoc (attr := simp)]
theorem relativeProjectiveMap_projection :
    L.relativeProjectiveMap f hL ≫
      projectiveBundle.projection S ((pushforward f).obj L.obj) = f := by
  have := L.epi_relativeEvaluation f hL
  exact projectiveBundle.classifyingMap_projection f ⟨(pushforward f).obj L.obj, inferInstance⟩ L
    (L.relativeEvaluation f)

/-- Pulling `𝒪(1)` back along the morphism of the relative linear system recovers `L`. -/
noncomputable def relativeProjectiveMapTwistIso :
    (Scheme.Modules.pullback (L.relativeProjectiveMap f hL)).obj
      (projectiveBundle.twistingSheaf S ((pushforward f).obj L.obj) 1).obj ≅ L.obj := by
  letI := L.epi_relativeEvaluation f hL
  exact projectiveBundle.classifyingMapTwistIso f ⟨(pushforward f).obj L.obj, inferInstance⟩ L
    (L.relativeEvaluation f)

/-- The morphism of the relative linear system pulls the tautological quotient back to evaluation,
under the canonical identification of its quotient line with `L`. -/
@[reassoc (attr := simp)]
theorem quotientOfMap_relativeProjectiveMap :
    projectiveBundle.quotientOfMap ⟨(pushforward f).obj L.obj, inferInstance⟩
        (L.relativeProjectiveMap_projection f hL) ≫
      (L.relativeProjectiveMapTwistIso f hL).hom =
        (pullbackPushforwardAdjunction f).counit.app L.obj := by
  have := L.epi_relativeEvaluation f hL
  simpa only [relativeProjectiveMapTwistIso, relativeProjectiveMap,
    QuasicoherentSheaf.pullbackCompιIso_inv_app, eqToHom_relativeEvaluation] using
    projectiveBundle.quotientOfMap_classifyingMap f
      ⟨(pushforward f).obj L.obj, inferInstance⟩ L (L.relativeEvaluation f)

/-- A morphism over `S` equals the morphism of the relative linear system exactly when its
invertible quotient identifies with the evaluation quotient of `L`. -/
theorem eq_relativeProjectiveMap_iff
    {a : X ⟶ projectiveBundle S ((pushforward f).obj L.obj)}
    (ha : a ≫ projectiveBundle.projection S ((pushforward f).obj L.obj) = f) :
    a = L.relativeProjectiveMap f hL ↔
      ∃ e : (projectiveBundle.quotientLine
        ⟨(pushforward f).obj L.obj, inferInstance⟩ a).obj ≅ L.obj,
        projectiveBundle.quotientOfMap ⟨(pushforward f).obj L.obj, inferInstance⟩ ha ≫ e.hom =
          (pullbackPushforwardAdjunction f).counit.app L.obj := by
  have := L.epi_relativeEvaluation f hL
  simpa only [relativeProjectiveMap_def,
    QuasicoherentSheaf.pullbackCompιIso_inv_app, eqToHom_relativeEvaluation] using
    projectiveBundle.eq_classifyingMap_iff
      ⟨(pushforward f).obj L.obj, inferInstance⟩ ha L (L.relativeEvaluation f)

/-- The morphism defined by a relative linear system is quasi-compact when `f` is. -/
instance quasiCompact_relativeProjectiveMap [QuasiCompact f] :
    QuasiCompact (L.relativeProjectiveMap f hL) :=
  have : QuasiCompact (L.relativeProjectiveMap f hL ≫
      projectiveBundle.projection S ((pushforward f).obj L.obj)) := by
    rwa [relativeProjectiveMap_projection]
  .of_comp _ (projectiveBundle.projection S ((pushforward f).obj L.obj))

/-- The morphism defined by a relative linear system is quasi-separated when `f` is. -/
instance quasiSeparated_relativeProjectiveMap [QuasiSeparated f] :
    QuasiSeparated (L.relativeProjectiveMap f hL) :=
  have : QuasiSeparated (L.relativeProjectiveMap f hL ≫
      projectiveBundle.projection S ((pushforward f).obj L.obj)) := by
    rwa [relativeProjectiveMap_projection]
  .of_comp _ (projectiveBundle.projection S ((pushforward f).obj L.obj))

/-- The morphism defined by a relative linear system is universally closed when `f` is, because
the projective bundle is separated over the base. -/
instance universallyClosed_relativeProjectiveMap [UniversallyClosed f] :
    UniversallyClosed (L.relativeProjectiveMap f hL) :=
  have : UniversallyClosed (L.relativeProjectiveMap f hL ≫
      projectiveBundle.projection S ((pushforward f).obj L.obj)) := by
    rwa [relativeProjectiveMap_projection]
  .of_comp_of_isSeparated _ (projectiveBundle.projection S ((pushforward f).obj L.obj))

end Generated

/-- The morphism defined by a relative linear system is proper when `f` is, because the
projective bundle is separated over the base. -/
instance isProper_relativeProjectiveMap {X S : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S)
    [IsProper f] (hL : (LineBundleClass.mk L).IsRelativelyGloballyGenerated f) :
    IsProper (L.relativeProjectiveMap f hL) :=
  have : IsProper (L.relativeProjectiveMap f hL ≫
      projectiveBundle.projection S ((pushforward f).obj L.obj)) := by
    rwa [relativeProjectiveMap_projection]
  .of_comp _ (projectiveBundle.projection S ((pushforward f).obj L.obj))

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- Over a quasi-compact base, sufficiently high relatively ample twists of any invertible
sheaf are pullbacks of `𝒪(1)` along morphisms to projective bundles over that base. -/
theorem eventually_exists_projectiveBundleMap_of_isRelativelyAmple [CompactSpace S]
    (L : InvertibleSheaf X)
    (hL : (LineBundleClass.mk L).IsRelativelyAmple f) (K : InvertibleSheaf X) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ (E : QuasicoherentSheaf S)
      (i : X ⟶ projectiveBundle S E.obj),
      i ≫ projectiveBundle.projection S E.obj = f ∧
        Nonempty ((Scheme.Modules.pullback i).obj
          (projectiveBundle.twistingSheaf S E.obj 1).obj ≅ (K ⊗ L.objTensorPow n).obj) := by
  have : QuasiCompact f := hL.quasiCompact
  have : QuasiSeparated f := hL.quasiSeparated
  filter_upwards [hL.eventually_isRelativelyGloballyGenerated_mul_pow (LineBundleClass.mk K)]
    with n hn
  let N := K ⊗ L.objTensorPow n
  have hN : (LineBundleClass.mk N).IsRelativelyGloballyGenerated f := by
    simpa only [N, LineBundleClass.mk_tensorObj, LineBundleClass.mk_objTensorPow] using hn
  exact ⟨⟨(pushforward f).obj N.obj, inferInstance⟩, N.relativeProjectiveMap f hN,
    N.relativeProjectiveMap_projection f hN, ⟨N.relativeProjectiveMapTwistIso f hN⟩⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
