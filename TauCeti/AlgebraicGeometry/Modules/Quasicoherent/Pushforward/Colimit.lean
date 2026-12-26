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
morphism is an isomorphism on a basis of opens of `Y`
(`TauCeti.AlgebraicGeometry.isColimitOfIsColimitMapCoconeSections`). This is used to compute
total direct images of direct sums of complexes with quasi-coherent cohomology, in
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
  refine ⟨fun {c} hc ↦ ⟨TauCeti.AlgebraicGeometry.isColimitOfIsColimitMapCoconeSections
    (fun j ↦ have := hK j; isQuasicoherent_pushforward (K.obj j) f) _ fun V hV ↦ ?_⟩⟩
  have := hasColimitsOfShape_of_essentiallySmall.{u} J AddCommGrpCat.{u}
  -- The sections of a pushforward over `V` are the sections over the affine open `f ⁻¹ᵁ V`.
  exact isColimitOfPreserves (forget₂ (ModuleCat Γ(X, f ⁻¹ᵁ V)) AddCommGrpCat)
    (TauCeti.AlgebraicGeometry.isColimitMapCoconeSectionsFunctor hK hc (hV.preimage f))

end AlgebraicGeometry.Scheme.Hom
