/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.ConeComplex.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Basic

/-!
# The cone complex of a fan

Forgetting the ambient lattice of a fan leaves a cone complex. Its cells are the cones of the fan,
ordered by inclusion; the cell of a cone `σ` is `σ` in its own real span, with the lattice `N_σ`
of the lattice vectors in that span; and the face morphisms are the inclusions.

The cells of the complex of a fan form a meet-semilattice, because two cones of a fan meet in one
common face. This fails in a general cone complex, where two cells may share several faces.

## Main declarations

* `TauCeti.Toric.ConeComplex.ofFan`: the cone complex of a fan.
* `TauCeti.Toric.ConeComplex.map_cone_face_ofFan`: the image of a cone of the fan in a larger one
  is the cone itself.

## References

* R. Cavalieri, M. Chan, M. Ulirsch and J. Wise, *A moduli stack of tropical curves*, §2.1.
* W. Fulton, *Introduction to Toric Varieties*, §1.4.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti.Toric.ConeComplex

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- A subcone of `σ`, regarded in the real span of `σ`, is determined by its image in the ambient
space. -/
private theorem comap_span_subtype_eq_iff {σ τ : PointedCone ℝ V} (h : τ ≤ σ)
    {F : PointedCone ℝ (Submodule.span ℝ (σ : Set V))} :
    τ.comap (Submodule.span ℝ (σ : Set V)).subtype = F ↔
      τ = F.map (Submodule.span ℝ (σ : Set V)).subtype := by
  constructor
  · rintro rfl
    exact (PointedCone.map_comap_eq_of_le_range fun x hx ↦
      ⟨⟨x, Submodule.subset_span (h hx)⟩, rfl⟩).symm
  · rintro rfl
    ext x
    simp [PointedCone.mem_comap, PointedCone.mem_map]

/-- The cone complex of a fan: its cells are the cones of the fan ordered by inclusion, each in its
own real span and with its own lattice, and its face morphisms are the inclusions. -/
@[expose] def ofFan (Φ : Fan i) : ConeComplex.{u, v} Φ.cones where
  diagram :=
    { obj σ := .ofIsToricCone Φ.lattice (Φ.isToricCone σ.property)
      map f := IntegralCone.inclusion _ _ _ f.le
      map_id _ := IntegralCone.inclusion_refl _ _
      map_comp _ _ := (IntegralCone.inclusion_comp_inclusion _ _ _ _ _ _).symm }
  isFace_map {σ τ} f :=
    IntegralCone.isFace_inclusion _ _ _ (Φ.isFaceOf_of_le τ.property σ.property f.le)
  existsUnique_map_eq σ F hF := by
    have hface := hF.map _ (Submodule.span ℝ (σ.val : Set V)).injective_subtype
    rw [IntegralCone.map_subtype_cone_ofIsToricCone] at hface
    refine ⟨⟨_, Φ.mem_of_isFaceOf σ.property hface⟩, ⟨hface.le, ?_⟩, fun τ ⟨hτ, he⟩ ↦ ?_⟩
    · exact (IntegralCone.map_realMap_inclusion _ _ _ hface.le).trans
        ((comap_span_subtype_eq_iff hface.le).2 rfl)
    · exact Subtype.ext <| (comap_span_subtype_eq_iff hτ).1 <|
        (IntegralCone.map_realMap_inclusion _ _ _ hτ).symm.trans he

variable (Φ : Fan i) {σ τ : Φ.cones}

@[simp]
theorem cell_ofFan (σ : Φ.cones) :
    (ofFan Φ).cell σ = .ofIsToricCone Φ.lattice (Φ.isToricCone σ.property) := (rfl)

@[simp]
theorem face_ofFan (h : τ ≤ σ) : (ofFan Φ).face h =
    IntegralCone.inclusion Φ.lattice (Φ.isToricCone σ.property) (Φ.isToricCone τ.property) h :=
  (rfl)

/-- The image of a cone of a fan in a larger one is the cone itself, regarded in the span of the
larger one. -/
theorem map_cone_face_ofFan (h : τ ≤ σ) :
    ((ofFan Φ).cell τ).cone.map ((ofFan Φ).face h).realMap =
      τ.val.comap (Submodule.span ℝ (σ.val : Set V)).subtype :=
  IntegralCone.map_realMap_inclusion _ _ _ h

end TauCeti.Toric.ConeComplex
