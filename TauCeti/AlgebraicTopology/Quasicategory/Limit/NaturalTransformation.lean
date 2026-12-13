/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder

/-!
# Lifting a natural transformation to cones

For a natural transformation between two diagrams, a cone on the source, and a
limit cone on the target, there is a compatible natural transformation of cones.
In particular, a map of diagrams induces a map between any chosen limit cones.
Dually one may prescribe any cocone on the target and a colimit cocone on the source.

The geometric ingredient is that the cylinder on a join is the pushout of two
joins, one with the cylinder on the first factor and one with the cylinder on the
second. They meet along the graph of the canonical map from the join to the interval.

## References

* J. Lurie, *Kerodon*, Definition 7.1.3.4 and Variant 7.1.3.5 (limit and colimit diagrams).
  The lifting argument here applies these universal properties using the direct cylinder
  decomposition in `SSet.join.isPushout_cylinder`.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet

namespace join

variable {X Y C : SSet.{u}} [C.Quasicategory]

/-- A map from a join extends across the cylinder on its second factor given any
homotopy of the second factor starting at the restriction of the map. -/
theorem exists_extension_map_id_ι₀ (f : join X Y ⟶ C) (H : Y ⊗ Δ[1] ⟶ C)
    (h : inr X Y ≫ f = ι₀ ≫ H) :
    ∃ b : join X (Y ⊗ Δ[1]) ⟶ C, map (𝟙 X) ι₀ ≫ b = f ∧ inr _ _ ≫ b = H := by
  let s := inl X Y ≫ f
  let t : Y ⟶ coslice s := coslice.homEquiv.symm ⟨f, rfl⟩
  have sq : CommSq t ι₀ (coslice.π s) H :=
    ⟨by rw [coslice.comp_π, Equiv.apply_symm_apply, h]⟩
  have := (leftAnodyneExtensions_ι₀ Y).hasLiftingProperty (coslice.π s)
  refine ⟨(coslice.homEquiv sq.lift).val, ?_, ?_⟩
  · rw [← coslice.homEquiv_comp_coe, sq.fac_left, Equiv.apply_symm_apply]
  · rw [← coslice.comp_π, sq.fac_right]

/-- A map from a join extends across the cylinder on its first factor given any
homotopy of the first factor ending at the restriction of the map. -/
theorem exists_extension_map_ι₁_id (f : join X Y ⟶ C) (H : X ⊗ Δ[1] ⟶ C)
    (h : inl X Y ≫ f = ι₁ ≫ H) :
    ∃ a : join (X ⊗ Δ[1]) Y ⟶ C, map ι₁ (𝟙 Y) ≫ a = f ∧ inl _ _ ≫ a = H := by
  let s := inr X Y ≫ f
  let t : X ⟶ slice s := slice.homEquiv.symm ⟨f, rfl⟩
  have sq : CommSq t ι₁ (slice.π s) H :=
    ⟨by rw [slice.comp_π, Equiv.apply_symm_apply, h]⟩
  have := (rightAnodyneExtensions_ι₁ X).hasLiftingProperty (slice.π s)
  refine ⟨(slice.homEquiv sq.lift).val, ?_, ?_⟩
  · rw [← slice.homEquiv_comp_coe, sq.fac_left, Equiv.apply_symm_apply]
  · rw [← slice.comp_π, sq.fac_right]

end join

variable {C K : SSet.{u}}

namespace slice

variable [C.Quasicategory] {p q : K ⟶ C}

/-- Given a cone on the source diagram and a limit cone on the target diagram,
a natural transformation lifts to a natural transformation between the specified cones. -/
theorem IsLimit.exists_homotopy {d : (slice q) _⦋0⦌} (hd : IsLimit q d)
    (H : Homotopy p q) (c : (slice p) _⦋0⦌) :
    ∃ G : Homotopy (objEquiv c).val (objEquiv d).val, join.inr _ _ ▷ Δ[1] ≫ G.h = H.h := by
  obtain ⟨b, hb, hb'⟩ := join.exists_extension_map_id_ι₀ (objEquiv c).val H.h
    ((objEquiv c).property.trans H.h₀.symm)
  let f : Δ[0] ⟶ slice q := homEquiv.symm ⟨join.map (𝟙 _) ι₁ ≫ b, by
    rw [join.inr_map_assoc, hb', H.h₁]⟩
  obtain ⟨e⟩ := hd.nonempty_edge (yonedaEquiv f)
  let L := Homotopy.ofEdge (f := f) (g := yonedaEquiv.symm d) (by
    rw [Equiv.apply_symm_apply]; exact e)
  let a := (homEquiv L.h).val
  have h : join.map ι₀ (𝟙 _) ≫ a = join.map (𝟙 _) ι₁ ≫ b := by
    rw [← homEquiv_comp_coe, L.h₀, Equiv.apply_symm_apply]
  have ha : join.map ι₁ (𝟙 _) ≫ a = (objEquiv d).val := by
    have e' := objEquiv_app_coe L.h (yonedaEquiv (ι₁ : Δ[0] ⟶ Δ[0] ⊗ Δ[1]))
    rw [← yonedaEquiv_comp, L.h₁, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at e'
    exact e'.symm
  obtain ⟨G, -, hG⟩ := join.exists_homotopy_of_cylinders a b h
  exact ⟨.mk' G.h (G.h₀.trans hb) (G.h₁.trans ha), hG.trans hb'⟩

end slice

namespace coslice

variable [C.Quasicategory] {p q : K ⟶ C}

/-- Given a colimit cocone on the source diagram and a cocone on the target diagram,
a natural transformation lifts to a natural transformation between the specified cocones. -/
theorem IsColimit.exists_homotopy {c : (coslice p) _⦋0⦌} (hc : IsColimit p c)
    (H : Homotopy p q) (d : (coslice q) _⦋0⦌) :
    ∃ G : Homotopy (objEquiv c).val (objEquiv d).val, join.inl _ _ ▷ Δ[1] ≫ G.h = H.h := by
  obtain ⟨a, ha, ha'⟩ := join.exists_extension_map_ι₁_id (objEquiv d).val H.h
    ((objEquiv d).property.trans H.h₁.symm)
  let g : Δ[0] ⟶ coslice p := homEquiv.symm ⟨join.map ι₀ (𝟙 _) ≫ a, by
    rw [join.inl_map_assoc, ha', H.h₀]⟩
  obtain ⟨e⟩ := hc.nonempty_edge (yonedaEquiv g)
  let L := Homotopy.ofEdge (f := yonedaEquiv.symm c) (g := g) (by
    rw [Equiv.apply_symm_apply]; exact e)
  let b := (homEquiv L.h).val
  have h : join.map ι₀ (𝟙 _) ≫ a = join.map (𝟙 _) ι₁ ≫ b := by
    rw [← homEquiv_comp_coe, L.h₁, Equiv.apply_symm_apply]
  have hb : join.map (𝟙 _) ι₀ ≫ b = (objEquiv c).val := by
    rw [← homEquiv_comp_coe, L.h₀, objEquiv_apply]
  obtain ⟨G, hG, -⟩ := join.exists_homotopy_of_cylinders a b h
  exact ⟨.mk' G.h (G.h₀.trans hb) (G.h₁.trans ha), hG.trans ha'⟩

end coslice

end SSet
