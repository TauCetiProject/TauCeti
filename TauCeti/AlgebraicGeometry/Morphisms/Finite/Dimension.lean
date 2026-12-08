/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

/-!
# Finiteness of proper generalizing morphisms

A proper generalizing morphism to an irreducible scheme locally of finite type over a field is
finite if the source has Krull dimension at most that of the target. The source is locally of
finite type over the field via composition with the proper morphism.

For proper flat morphisms, the criterion gives finiteness from a dimension bound. In particular,
a surjective homomorphism between abelian varieties of equal dimension is an isogeny, since such
homomorphisms are proper and flat.

## References

* [Stacks Project, Tag 02LS](https://stacks.math.columbia.edu/tag/02LS).
-/

public section

open CategoryTheory Topology

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- A proper generalizing morphism to an irreducible scheme locally of finite type over a field
is finite if the source has Krull dimension at most that of the target. -/
theorem isFinite_of_generalizingMap_of_topologicalKrullDim_le (k : Type u) [Field k]
    {X Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IrreducibleSpace Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [IsProper f] (hf : GeneralizingMap f)
    (hdim : topologicalKrullDim X ≤ topologicalKrullDim Y) : IsFinite f := by
  let : X.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
  have : f.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hX : LocallyOfFiniteType (X ↘ Spec (.of k)) := by
    rw [← comp_over f (Spec (.of k))]
    infer_instance
  have : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f fun y ↦
    TauCeti.AlgebraicGeometry.finite_preimage_singleton_of_height_eq k f y fun x hx ↦
      hx ▸ (f.height_apply_eq_of_isClosedMap_of_generalizingMap k f.isClosedMap hf hdim x).symm
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end AlgebraicGeometry.Scheme.Hom
