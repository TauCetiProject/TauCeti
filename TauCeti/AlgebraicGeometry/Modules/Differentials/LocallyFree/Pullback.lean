/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback

/-!
# Open pullback of finite locally free differential sheaves

For smooth schemes over an affine base, the canonical cotangent map along an open immersion
identifies the pullback of the ambient differential sheaf with the differential sheaf on the
open subscheme. This comparison packages that map as an isomorphism of finite locally free
sheaves, for use with ranks and other constructions on vector bundles.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [Smooth (X ↘ Spec (.of R))] [Smooth (Y ↘ Spec (.of R))]
  (f : X ⟶ Y) [IsOpenImmersion f] [f.IsOver (Spec (.of R))]

/-- Pullback along an open immersion identifies the finite locally free sheaves of smooth
relative differentials through the canonical cotangent map. -/
def relativeDifferentialsPullbackIso :
    (pullback f).obj (relativeDifferentials R Y) ≅ relativeDifferentials R X :=
  ObjectProperty.isoMk _ <|
    eqToIso (pullback_obj_obj f _) ≪≫
      (Scheme.Modules.pullback f).mapIso (eqToIso (relativeDifferentials_obj R Y)) ≪≫
      asIso (cotangentMap R f) ≪≫ eqToIso (relativeDifferentials_obj R X).symm

/-- On underlying sheaves, the differential pullback isomorphism is the canonical cotangent
map transported through the finite locally free packaging. -/
@[simp]
lemma relativeDifferentialsPullbackIso_hom_hom :
    (relativeDifferentialsPullbackIso R f).hom.hom =
      eqToHom (pullback_obj_obj f _) ≫
        (Scheme.Modules.pullback f).map (eqToHom (relativeDifferentials_obj R Y)) ≫
        cotangentMap R f ≫ eqToHom (relativeDifferentials_obj R X).symm :=
  (rfl)

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
