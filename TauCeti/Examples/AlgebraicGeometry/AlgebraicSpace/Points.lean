/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Opens

/-!
# Points of the algebraic spaces of some schemes

* The space of the spectrum of a field has exactly one point.
* For a nontrivial automorphism `σ` of a field `L`, for instance the conjugation of a quadratic
  Galois extension, the morphisms `𝟙` and `Spec σ` from `Spec L` to `Spec L` are different but
  represent the same point: they agree after the extensions `σ` and `id` of `L`. Without the
  equivalence relation on field-valued points they would be two points.
* The space of the empty scheme has no points.
* The open subspace of `h_X` attached to an open subset `V` of `X` has as sections over `T` the
  morphisms `T ⟶ X` with image in `V`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace TauCeti.AlgebraicGeometry.Spaces

universe u

namespace TauCeti.AlgebraicSpacePointsExample

section Field

variable (k L : Type u) [Field k] [Field L]

/-- The space of the spectrum of a field has exactly one point. -/
theorem existsUnique_point : ∃! _ : pointSet (yoneda.obj (Spec (.of k))), True := by
  let e := pointSet.homeomorphOfScheme (Spec (.of k))
  obtain ⟨s⟩ : Nonempty (Spec (.of k)) := inferInstance
  refine ⟨e s, trivial, fun p _ ↦ ?_⟩
  obtain ⟨t, rfl⟩ := e.surjective p
  exact congrArg e (Subsingleton.elim t s)

variable {L}

/-- An automorphism `σ` of a field `L` gives an `L`-valued point `Spec σ` of `Spec L` representing
the same point as the identity. -/
theorem mk_id_eq_mk_specMap (σ : L ≃+* L) :
    pointSet.mk (F := yoneda.obj (Spec (.of L))) (𝟙 (Spec (.of L))) =
      pointSet.mk (F := yoneda.obj (Spec (.of L)))
        (Spec.map (CommRingCat.ofHom σ.toRingHom)) :=
  pointSet.mk_eq_mk_iff.2 ⟨L, inferInstance, σ.toRingHom, .id L, by simp⟩

/-- If `σ` is not the identity, the two representatives in `mk_id_eq_mk_specMap` differ. -/
theorem id_ne_specMap {σ : L ≃+* L} (hσ : σ ≠ .refl L) :
    𝟙 (Spec (.of L)) ≠ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
  rw [← Spec.map_id, Ne, Spec.map_inj]
  exact fun h ↦ hσ (RingEquiv.ext fun x ↦ (congrArg (fun f ↦ f.hom x) h).symm)

end Field

/-- The space of the empty scheme has no points. -/
theorem isEmpty_pointSet_empty : IsEmpty (pointSet (yoneda.obj (∅ : Scheme.{u}))) :=
  (pointSet.homeomorphOfScheme ∅).symm.toEquiv.isEmpty

/-- The open subspace of `h_X` attached to an open subset `V` of `X` consists of the morphisms with
image in `V`. -/
theorem mem_opensSubfunctor_iff {X : Scheme.{u}} (V : X.Opens) {T : Scheme.{u}} (g : T ⟶ X) :
    yonedaEquiv (yoneda.map g) ∈
        (opensSubfunctor
          (Opens.comap ⟨_, (pointSet.homeomorphOfScheme X).symm.continuous⟩ V)).obj (op T) ↔
      ∀ t, g t ∈ V := by
  rw [yonedaEquiv_mem_opensSubfunctor_iff]
  simp [← pointSet.homeomorphOfScheme_apply]

end TauCeti.AlgebraicSpacePointsExample
