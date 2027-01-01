/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Lifting geometric points along representable surjections

Let `b : E ⟶ G` be a morphism of presheaves on schemes, for instance of algebraic spaces, which is
representable by surjective morphisms of schemes locally of finite type, as étale atlases and fppf
covers are. Then every point `Spec Ω ⟶ G` with values in an algebraically closed field lifts to `E`,
without extending `Ω`. In this way conditions on the geometric fibres of a morphism to `G` are
checked after base change along `b`.

## Main result

* `TauCeti.AlgebraicGeometry.Spaces.exists_comp_eq_of_presheaf_surjective_inf_locallyOfFiniteType`:
  the lift.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {E G : SchemePresheaf.{u}} {b : E ⟶ G} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

/-- Let `b` be representable by surjective morphisms of schemes locally of finite type, for instance
an étale atlas or an fppf cover. Every point of its target with values in an algebraically closed
field lifts along `b`, without extending the field. -/
theorem exists_comp_eq_of_presheaf_surjective_inf_locallyOfFiniteType
    (hb : MorphismProperty.presheaf (@Surjective ⊓ @LocallyOfFiniteType) b)
    (s : yoneda.obj (Spec (.of Ω)) ⟶ G) :
    ∃ s' : yoneda.obj (Spec (.of Ω)) ⟶ E, s' ≫ b = s := by
  obtain ⟨_, _⟩ := hb.property_snd s
  obtain ⟨y, hy⟩ := ((hb.rep.snd s).exists_comp_eq_iff_mem_range (𝟙 (Spec (.of Ω)))).mpr
    ((hb.rep.snd s).surjective _)
  exact ⟨yoneda.map y ≫ hb.rep.fst s, by
    rw [Category.assoc, hb.rep.w, ← Functor.map_comp_assoc, hy, CategoryTheory.Functor.map_id,
      Category.id_comp]⟩

end TauCeti.AlgebraicGeometry.Spaces
