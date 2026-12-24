/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Affine pushforward preserves colimits of quasicoherent modules

Pushforward along an affine morphism of schemes `f : X ⟶ Y` preserves the colimits of small
diagrams of quasicoherent `𝒪_X`-modules, computed in the category of all `𝒪_X`-modules
(`AlgebraicGeometry.Scheme.Hom.preservesColimit_pushforward_of_isAffineHom`). In particular it
commutes with direct sums of quasicoherent modules.

Over an affine open `V` of `Y`, the sections of `f_* M` are the sections of `M` over the affine
open `f ⁻¹ᵁ V`, and sections over an affine open preserve these colimits
(`TauCeti.AlgebraicGeometry.isColimitMapCoconeSectionsFunctor`). The pushforwards are again
quasicoherent, so the colimit of the pushforwards also has these sections, and the comparison
morphism is an isomorphism on a basis of opens of `Y`. This is used to compute total direct
images of direct sums of complexes with quasi-coherent cohomology, in
`TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Coproduct`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Scheme.Modules

universe w w' u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
  {J : Type w} [Category.{w'} J] [EssentiallySmall.{u} J]

/-- Pushforward along an affine morphism preserves the colimit, in the category of all
`𝒪_X`-modules, of a small diagram of quasicoherent `𝒪_X`-modules. -/
theorem preservesColimit_pushforward_of_isAffineHom {K : J ⥤ X.Modules}
    (hK : ∀ j, (K.obj j).IsQuasicoherent) : PreservesColimit K (pushforward f) := by
  refine ⟨fun {c} hc ↦ ⟨?_⟩⟩
  -- Replace the index category by a small model, so that the forgetful functor to abelian groups
  -- preserves the colimits in question.
  let e := (equivSmallModel.{u} J).symm
  let K' := e.functor ⋙ K
  let D := pushforward f
  refine IsColimit.ofWhiskerEquivalence e ?_
  let hc' := colimit.isColimit (K' ⋙ D)
  let t := (D.mapCocone c).whisker e.functor
  suffices IsIso (hc'.desc t) from IsColimit.ofPointIso hc'
  have hK' (j : SmallModel.{u} J) : ((K' ⋙ D).obj j).IsQuasicoherent :=
    have := hK (e.functor.obj j)
    isQuasicoherent_pushforward (K.obj (e.functor.obj j)) f
  refine Modules.Hom.isIso_of_isBasis _ (B := fun V : Y.affineOpens ↦ V.val)
    (by simpa using Y.isBasis_affineOpens) fun V ↦ ?_
  let E := sectionsFunctor V.val ⋙ forget₂ (ModuleCat Γ(Y, V.val)) AddCommGrpCat
  have h₁ : IsColimit (E.mapCocone (colimit.cocone (K' ⋙ D))) :=
    isColimitOfPreserves (forget₂ (ModuleCat Γ(Y, V.val)) AddCommGrpCat)
      (TauCeti.AlgebraicGeometry.isColimitMapCoconeSectionsFunctor hK' hc' V.property)
  -- The sections of a pushforward over `V` are the sections over the affine open `f ⁻¹ᵁ V`.
  have h₂ : IsColimit (E.mapCocone t) :=
    isColimitOfPreserves (forget₂ (ModuleCat Γ(X, f ⁻¹ᵁ V.val)) AddCommGrpCat)
      (TauCeti.AlgebraicGeometry.isColimitMapCoconeSectionsFunctor
        (fun j ↦ hK (e.functor.obj j)) (hc.whiskerEquivalence e) (V.property.preimage f))
  have : IsIso (E.map (hc'.desc t)) := by
    have : E.map (hc'.desc t) = (IsColimit.coconePointUniqueUpToIso h₁ h₂).hom :=
      h₁.hom_ext fun j ↦ by
        rw [IsColimit.comp_coconePointUniqueUpToIso_hom, Functor.mapCocone_ι_app,
          Functor.mapCocone_ι_app, ← E.map_comp, hc'.fac]
    rw [this]
    infer_instance
  rwa [Functor.comp_map, forget₂_map_sectionsFunctor_map] at this

end AlgebraicGeometry.Scheme.Hom
