/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.OverPoints
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections

/-!
# Points over the base ring as sections

Let `X` be a scheme over `Spec k`. Its `k`-points (`TauCeti.SchemePointTopology.Points`) are its
sections over `Spec k`, that is the morphisms to `X` from the monoidal unit of the category of
schemes over `Spec k`.

## Main definitions

* `TauCeti.SchemePointTopology.unitHomEquiv`: the `k`-points of a scheme over `Spec k` are its
  sections.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.SchemePointTopology

variable {k : Type u} [CommRing k]

/-- The `k`-points of a scheme `X` over `Spec k` are its sections over `Spec k`. -/
noncomputable def unitHomEquiv (X : Over (Spec (.of k))) :
    (𝟙_ (Over (Spec (.of k))) ⟶ X) ≃ Points (R := k) X.hom :=
  -- `homCongr` ends in morphisms from `(Spec k).asOver (Spec k)`, which is by definition the source
  -- `Over.mk (Spec.algebraMap k k)` of the morphisms in `overHomEquiv`.
  ((eqToIso (Scheme.Spec_asOver_self_eq_tensorUnit k)).symm.homCongr (.refl X)).trans
    (overHomEquiv k X)

/-- The point of a section `P`, as the point of the morphism `P` from `Spec k` over itself. -/
theorem unitHomEquiv_apply {X : Over (Spec (.of k))} (P : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    unitHomEquiv X P = overHomEquiv k X (CartesianMonoidalCategory.toUnit _ ≫ P) :=
  (congrArg (overHomEquiv k X) ((Iso.homCongr_apply _ _ P).trans
    (congrArg (_ ≫ ·) (Category.comp_id P)))).trans
      (congrArg (fun t ↦ overHomEquiv k X (t ≫ P)) (CartesianMonoidalCategory.toUnit_unique _ _))

/-- The point of a section is its underlying morphism. -/
@[simp]
theorem unitHomEquiv_apply_val {X : Over (Spec (.of k))} (P : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    (unitHomEquiv X P).val = P.left := by
  rw [unitHomEquiv_apply, overHomEquiv_apply_val]
  simp [Spec.algebraMap]

/-- The section of a point has the point as underlying morphism. -/
@[simp]
theorem unitHomEquiv_symm_apply_left {X : Over (Spec (.of k))} (p : Points (R := k) X.hom) :
    ((unitHomEquiv X).symm p).left = p.val := by
  rw [← unitHomEquiv_apply_val, Equiv.apply_symm_apply]

end TauCeti.SchemePointTopology
