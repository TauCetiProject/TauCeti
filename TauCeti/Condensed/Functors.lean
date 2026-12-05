/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.Condensed.Functors

/-!
# Yoneda evaluation for condensed sets

Morphisms from the condensed set represented by a compact Hausdorff space `S` correspond to
sections over `S` (`CompHaus.toCondensedHomEquiv`). This is the sheaf Yoneda equivalence on the
coherent site of compact Hausdorff spaces, with naturality expressed using
`compHausToCondensed` (`CompHaus.toCondensedHomEquiv_comp` and
`CompHaus.toCondensedHomEquiv_naturality`).

`Profinite.toCondensedIso` identifies the condensed set of a profinite space with that of its
underlying compact Hausdorff space.
-/

public section

universe u

open CategoryTheory Opposite

namespace CompHaus

/-- Morphisms out of the condensed set of a compact Hausdorff space `S` are the sections over `S`.
By definition `S.toCondensed` is the sheaf represented by `S`, so this is the Yoneda equivalence of
the coherent site, restated with source `S.toCondensed`. -/
noncomputable def toCondensedHomEquiv (S : CompHaus.{u}) (X : CondensedSet.{u}) :
    (S.toCondensed ⟶ X) ≃ X.obj.obj (op S) :=
  (coherentTopology CompHaus).uliftYonedaEquiv.{u + 1}

/-- The condensed-set equivalence is the Yoneda equivalence of the coherent site. -/
theorem toCondensedHomEquiv_def (S : CompHaus.{u}) (X : CondensedSet.{u}) :
    S.toCondensedHomEquiv X = (coherentTopology CompHaus).uliftYonedaEquiv.{u + 1} :=
  (rfl)

/-- `toCondensedHomEquiv` sends a composite `f ≫ g` to the image under `g` of the section given by
`f`. -/
@[simp]
theorem toCondensedHomEquiv_comp {S : CompHaus.{u}} {X X' : CondensedSet.{u}}
    (f : S.toCondensed ⟶ X) (g : X ⟶ X') :
    toCondensedHomEquiv S X' (f ≫ g) = g.hom.app (op S) (toCondensedHomEquiv S X f) :=
  GrothendieckTopology.uliftYonedaEquiv_comp _ f g

/-- Precomposition by a map of compact Hausdorff spaces restricts the corresponding section. -/
@[simp↓] -- Prefer restriction to postcomposition on this composite.
theorem toCondensedHomEquiv_naturality {S S' : CompHaus.{u}} {X : CondensedSet.{u}}
    (p : S.toCondensed ⟶ X) (φ : S' ⟶ S) :
    toCondensedHomEquiv S' X (compHausToCondensed.map φ ≫ p) =
      X.obj.map φ.op (toCondensedHomEquiv S X p) :=
  -- `compHausToCondensed = yoneda ⋙ Condensed.ulift` is definitionally `uliftYoneda`,
  -- on morphisms as well as objects, so the site-level naturality lemma applies here.
  (GrothendieckTopology.uliftYonedaEquiv_naturality _ p φ).symm

end CompHaus

/-- By definition, the condensed set of a profinite set is that of its underlying compact Hausdorff
space. -/
def Profinite.toCondensedIso (S : Profinite.{u}) :
    S.toCondensed ≅ (profiniteToCompHaus.obj S).toCondensed :=
  Iso.refl _

/-- The forward map of the profinite comparison isomorphism is the identity. -/
@[simp]
theorem Profinite.toCondensedIso_hom (S : Profinite.{u}) :
    (S.toCondensedIso).hom = 𝟙 S.toCondensed :=
  (rfl)

/-- The inverse map of the profinite comparison isomorphism is the identity. -/
@[simp]
theorem Profinite.toCondensedIso_inv (S : Profinite.{u}) :
    (S.toCondensedIso).inv = 𝟙 S.toCondensed :=
  (rfl)

