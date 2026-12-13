/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.Condensed.Functors

/-!
# Morphisms out of the condensed set of a compact Hausdorff space

The condensed set `S.toCondensed` of a compact Hausdorff space `S` is by definition the lifted
representable sheaf of `S` on the coherent site, so Mathlib's sheaf Yoneda equivalence
`CategoryTheory.GrothendieckTopology.uliftYonedaEquiv` identifies morphisms out of it with sections
over `S`. Consequently a morphism `f : S.toCondensed ⟶ Y` factors through `p : X ⟶ Y` if and only
if the section of `Y` given by `f` lifts to a section of `X` along `p`
(`CompHaus.exists_comp_eq_iff_exists_app_eq`).

The identification of `S.toCondensed` with the lifted representable sheaf holds by definition but
not reducibly, so `rw` and `simp` cannot apply Mathlib's Yoneda lemmas to composites out of
`S.toCondensed`; the lemma here records the factorisation criterion once, so that its users need
not unfold the identification themselves.
-/

public section

universe u

open CategoryTheory Opposite

namespace CompHaus

/-- A morphism from the condensed set of a compact Hausdorff space `S` factors through `p` if and
only if the corresponding section over `S` lifts along `p`. -/
theorem exists_comp_eq_iff_exists_app_eq {S : CompHaus.{u}} {X Y : CondensedSet.{u}}
    (f : S.toCondensed ⟶ Y) (p : X ⟶ Y) :
    (∃ f' : S.toCondensed ⟶ X, f' ≫ p = f) ↔
      ∃ x, p.hom.app (op S) x = (coherentTopology CompHaus.{u}).uliftYonedaEquiv.{u + 1} f := by
  let K := coherentTopology CompHaus.{u}
  constructor
  · -- The section of a composite is the image of the section (Mathlib's `uliftYonedaEquiv_comp`).
    rintro ⟨f', rfl⟩
    exact ⟨K.uliftYonedaEquiv.{u + 1} f', rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨K.uliftYonedaEquiv.{u + 1}.symm x, (K.uliftYonedaEquiv_symm_naturality_right S p x).trans
      ((congrArg K.uliftYonedaEquiv.{u + 1}.symm hx).trans (Equiv.symm_apply_apply _ f))⟩

end CompHaus
