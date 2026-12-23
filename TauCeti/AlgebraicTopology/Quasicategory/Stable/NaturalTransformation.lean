/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Pasting
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Square
import all TauCeti.AlgebraicTopology.Quasicategory.Stable.Suspension
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SquareHomotopy
import TauCeti.CategoryTheory.EqToHom

/-!
# Natural transformations of cofibre squares

This file studies natural transformations between squares in a quasicategory, that is, homotopies
`SSet.Homotopy τ τ'` of maps `Δ[1] ⊗ Δ[1] ⟶ C`, through the classes of their components in the
homotopy category.

The suspension of a stable quasicategory is defined on its homotopy category, with functoriality
given by compatible morphisms of cones and cocones. The main result compares it with natural
transformations: a natural transformation between pushout squares with zero corners has as its
component at `(1, 1)` the suspension of its component at `(0, 0)`. The proof replaces the given
transformation by one which comes from compatible morphisms and has the same component at `(1, 1)`.
Since the squares are also pullback squares, the two transformations have the same component at
`(0, 0)`.

## Main results

* `SSet.HomotopyCategory.suspension_map_comp_suspensionIsoOfIsPushoutSquare_hom`: the suspension
  is natural in pushout squares.
* `SSet.IsCofiberSquare.exists_homotopy`: a natural transformation of edges extends to cofibre
  squares.
* `SSet.IsCofiberSquare.suspension_map_comp_suspensionIsoOfAdjacentCofiberSquares_hom`: the
  identification of the second cofibre with the suspension is natural.

## References

* J. Lurie, *Higher Algebra*, §1.1.2, Lemma 1.1.2.9 and the proof of Theorem 1.1.2.14.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

open HomotopyCategory square

variable {C : SSet.{u}}

/-! ### Natural transformations and the suspension -/

private lemma vertex_eq_of_corners {τ : Δ[1] ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌}
    (h : corners τ = boundary.descOne a b) : vertex τ 1 0 = a ∧ vertex τ 0 1 = b := by
  rw [corners_def] at h
  have h₁ := congr(boundary.ι 1 ≫ $h)
  have h₀ := congr(boundary.ι 0 ≫ $h)
  rw [boundary.ι_one_comp_descOne, boundary.ι_one_comp_descOne] at h₁
  rw [boundary.ι_zero_comp_descOne, boundary.ι_zero_comp_descOne] at h₀
  exact ⟨yonedaEquiv.symm.injective h₁, yonedaEquiv.symm.injective h₀⟩

namespace HomotopyCategory

variable [Quasicategory C] [IsStable C] {o : C _⦋0⦌} (ho : C.IsZeroVertex o)

/-- **The suspension is natural in squares**: for a natural transformation `H` between pushout
squares with both corners `o`, the suspension of the class of its component at `(0, 0)` is the
class of its component at `(1, 1)`. The components of `H` at the two corners are arbitrary. -/
@[reassoc]
theorem suspension_map_comp_suspensionIsoOfIsPushoutSquare_hom {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C}
    (h : corners τ = boundary.descOne o o) (h' : corners τ' = boundary.descOne o o)
    (hτ : IsPushoutSquare τ) (hτ' : IsPushoutSquare τ') (H : Homotopy τ τ') :
    (suspension ho).map (homMk (H.vertexComponent 0 0)) ≫
        (suspensionIsoOfIsPushoutSquare ho h' hτ').hom =
      (suspensionIsoOfIsPushoutSquare ho h hτ).hom ≫ homMk (H.vertexComponent 1 1) := by
  have := isEquivalence_mapHomotopyCategory_coslice_π ho.isInitialVertex ho.isInitialVertex
  have hp' := (IsStable.isPullbackSquare_iff_isPushoutSquare τ').2 hτ'
  -- Lift the component at `(1, 1)` to the cocones under the pair `o`, `o`, and choose a compatible
  -- morphism of cones.
  obtain ⟨ψ, hψ⟩ := (mapHomotopyCategory (coslice.π (boundary.descOne o o))).map_surjective
    (X := mk ((slice.under.π _).app _ (toUnder h))) (Y := mk ((slice.under.π _).app _ (toUnder h')))
    (eqToHom (congrArg mk (π_toUnder h)) ≫ homMk (H.vertexComponent 1 1) ≫
      eqToHom (congrArg mk (π_toUnder h').symm))
  obtain ⟨φ, hφ⟩ := slice.under.exists_compatible_left
    (e := toUnder h) ((isTerminalVertex_toOver_toUnder_iff h').2 hp') ψ
  obtain ⟨H', -, h₀, h₁⟩ := exists_homotopy_of_compatible h h' hφ
  have h₁' : homMk (H'.vertexComponent 1 1) = homMk (H.vertexComponent 1 1) := by
    rw [h₁, hψ]
    exact TauCeti.eqToHom_conjugate_cancel _ _ _
  obtain ⟨hv₁, hv₀⟩ := vertex_eq_of_corners h
  have h₀' := hp'.homMk_vertexComponent_eq (hv₁ ▸ ho.isInitialVertex) (hv₀ ▸ ho.isInitialVertex)
    h₁' 0 0
  rw [← h₀', ← h₁', h₀, h₁]
  have key := suspension_map_comp_suspensionObjIso_hom ho ((isInitialVertex_toUnder_iff h).2 hτ)
    ((isInitialVertex_toUnder_iff h').2 hτ') hφ
  have e := (suspension ho).eqToHom_conjugate_map_conjugate (congrArg mk (π_toSlice h).symm)
    (congrArg mk (π_toSlice h').symm) rfl rfl ((mapHomotopyCategory (slice.π _)).map φ)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at e
  exact (congrArg (· ≫ _) e).trans ((TauCeti.eqToHom_conjugate_square _
    (congrArg (suspension ho).obj (congrArg mk (π_toSlice h').symm))
    (congrArg mk (π_toUnder h').symm) (congrArg mk (π_toUnder h).symm) _ _ _ _).2 key)

end HomotopyCategory

/-! ### Natural transformations of cofibre squares -/

namespace IsCofiberSquare

variable {x y x' y' o : C _⦋0⦌} {f : C.Edge x y} {f' : C.Edge x' y'} {σ σ' : Δ[1] ⊗ Δ[1] ⟶ C}

/-- **Natural transformations of edges extend to cofibre squares**: a natural transformation `K`
from `f` to `f'` extends to a natural transformation from a cofibre square of `f` to any square, for
instance a cofibre square, on `f'` with the same zero vertex `o`. The component of the extension at
`o` is the degenerate edge. -/
theorem exists_homotopy [Quasicategory C] (hs : IsCofiberSquare f σ)
    (hf' : (edgeFst σ' 0).edge = f'.edge) (h₀ : vertex σ 0 1 = o) (h₀' : vertex σ' 0 1 = o)
    (K : Homotopy (yonedaEquiv.symm f.edge) (yonedaEquiv.symm f'.edge)) :
    ∃ H : Homotopy σ σ', lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ▷ Δ[1] ≫ H.h = K.h ∧
      (H.vertexComponent 0 1).edge = (Edge.id o).edge :=
  hs.isPushoutSquare.exists_homotopy_of_isTerminalVertex
    (h₀ ▸ hs.isZeroVertex.isTerminalVertex) hs.edgeFst_zero_edge hf' h₀ h₀' K

variable [Quasicategory C] [IsStable C] {τ τ' : Δ[1] ⊗ Δ[1] ⟶ C}

/-- The three squares of a rectangle share their extreme points. -/
private lemma rectangle_face_app_point :
    (rectangle.face.{u} 1).app _ (point 0 0) = (rectangle.face 2).app _ (point 0 0) ∧
      (rectangle.face.{u} 1).app _ (point 1 1) = (rectangle.face 0).app _ (point 1 1) := by
  have h (a b : Fin 2) (i : Fin 3) : (rectangle.face.{u} i).app _ (point a b) =
      yonedaEquiv (lift (stdSimplex.δ a.rev ≫ stdSimplex.δ i) (stdSimplex.δ b.rev)) := by
    rw [← yonedaEquiv_lift_δ_rev, ← yonedaEquiv_comp, rectangle.face_def, lift_map,
      Category.comp_id]
  refine ⟨?_, ?_⟩ <;> rw [h, h] <;> congr 2
  exact (stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := 1) le_rfl).symm

omit [IsStable C] in
/-- Natural transformations `H` and `T` of the left squares and of the transposed right squares of
two rectangles, which agree on the common side, give a natural transformation of the outer
squares. -/
private lemma exists_homotopy_outer {p p' : Δ[2] ⊗ Δ[1] ⟶ C} (hp₁ : rectangle.face 2 ≫ p = σ)
    (hp₂ : rectangle.face 0 ≫ p = (β_ _ _).hom ≫ τ) (hp₁' : rectangle.face 2 ≫ p' = σ')
    (hp₂' : rectangle.face 0 ≫ p' = (β_ _ _).hom ≫ τ') (H : Homotopy σ σ') (T : Homotopy τ τ')
    (h : lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ▷ Δ[1] ≫ T.h =
      lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1]) ▷ Δ[1] ≫ H.h) :
    ∃ O : Homotopy (rectangle.face 1 ≫ p) (rectangle.face 1 ≫ p'),
      (O.vertexComponent 0 0).edge = (H.vertexComponent 0 0).edge ∧
        (O.vertexComponent 1 1).edge = (T.vertexComponent 1 1).edge := by
  let H₂ : Homotopy (rectangle.face 2 ≫ p) (rectangle.face 2 ≫ p') :=
    .mk' H.h (H.h₀.trans hp₁.symm) (H.h₁.trans hp₁'.symm)
  let H₀ : Homotopy (rectangle.face 0 ≫ p) (rectangle.face 0 ≫ p') :=
    .mk' (T.precomp (β_ _ _).hom).h ((T.precomp _).h₀.trans hp₂.symm)
      ((T.precomp _).h₁.trans hp₂'.symm)
  have hc : stdSimplex.δ 0 ▷ Δ[1] ▷ Δ[1] ≫ H₂.h = stdSimplex.δ 1 ▷ Δ[1] ▷ Δ[1] ≫ H₀.h := by
    have d₀ : stdSimplex.δ 0 ▷ Δ[1] =
        snd _ _ ≫ lift (const (stdSimplex.const.{u} 1 1 _)) (𝟙 Δ[1]) :=
      (tensorHom_id _ _).symm.trans (δ_rev_tensorHom_id 1)
    have d₁ : stdSimplex.δ 1 ▷ Δ[1] ≫ (β_ _ _).hom =
        snd _ _ ≫ lift (𝟙 Δ[1]) (const (stdSimplex.const.{u} 1 0 _)) := by
      rw [← lift_braiding_hom, ← Category.assoc]
      exact congrArg (· ≫ _) ((tensorHom_id _ _).symm.trans (δ_rev_tensorHom_id 0))
    rw [Homotopy.mk'_h, Homotopy.mk'_h, Homotopy.precomp_h, ← comp_whiskerRight_assoc, d₀, d₁,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc, h]
  obtain ⟨R, hR₂, hR₀⟩ := rectangle.exists_homotopy H₂ H₀ hc
  let O := R.precomp (rectangle.face 1)
  refine ⟨O, ?_, ?_⟩
  · rw [O.vertexComponent_edge, H.vertexComponent_edge,
      ← R.component_edge_eq_of_whiskerRight_comp O _ (R.precomp_h _).symm rfl,
      R.component_edge_eq_of_whiskerRight_comp H₂ _ hR₂ rectangle_face_app_point.1.symm,
      Homotopy.component_edge, Homotopy.component_edge, Homotopy.mk'_h]
  · rw [O.vertexComponent_edge, T.vertexComponent_edge,
      ← R.component_edge_eq_of_whiskerRight_comp O _ (R.precomp_h _).symm rfl,
      R.component_edge_eq_of_whiskerRight_comp H₀ _ hR₀ rectangle_face_app_point.2.symm]
    exact (T.component_edge_eq_of_whiskerRight_comp H₀ (β_ _ _).hom (T.precomp_h _).symm
      (w := point 1 1) (by rw [point_def]; rfl)).symm

/-- **The comparison of the second cofibre with the suspension is natural.** Let `H` be a natural
transformation between cofibre squares of `f` and `f'`, and `T` a natural transformation between
cofibre squares of `hs.toCofiber` and `hs'.toCofiber`, which agree on these edges. Then the
suspension of the class of the component of `H` at `(0, 0)` corresponds to the class of the
component of `T` at `(1, 1)`. -/
@[reassoc]
theorem suspension_map_comp_suspensionIsoOfAdjacentCofiberSquares_hom (hs : IsCofiberSquare f σ)
    (hs' : IsCofiberSquare f' σ') (ht : IsCofiberSquare hs.toCofiber τ)
    (ht' : IsCofiberSquare hs'.toCofiber τ') (ho : C.IsZeroVertex o)
    (h₀ : vertex σ 0 1 = o) (h₁ : vertex τ 0 1 = o)
    (h₀' : vertex σ' 0 1 = o) (h₁' : vertex τ' 0 1 = o)
    (p p' : Δ[2] ⊗ Δ[1] ⟶ C) (hp₁ : rectangle.face 2 ≫ p = σ)
    (hp₂ : rectangle.face 0 ≫ p = (β_ _ _).hom ≫ τ) (hp₁' : rectangle.face 2 ≫ p' = σ')
    (hp₂' : rectangle.face 0 ≫ p' = (β_ _ _).hom ≫ τ') (H : Homotopy σ σ') (T : Homotopy τ τ')
    (h : lift (𝟙 Δ[1]) (const (stdSimplex.const 1 0 _)) ▷ Δ[1] ≫ T.h =
      lift (const (stdSimplex.const 1 1 _)) (𝟙 Δ[1]) ▷ Δ[1] ≫ H.h) :
    (suspension ho).map (homMk ((H.vertexComponent 0 0).ofEq hs.vertex_zero_zero
          hs'.vertex_zero_zero)) ≫
        (hs'.suspensionIsoOfAdjacentCofiberSquares ht' ho h₀' h₁' p' hp₁' hp₂').hom =
      (hs.suspensionIsoOfAdjacentCofiberSquares ht ho h₀ h₁ p hp₁ hp₂).hom ≫
        homMk (T.vertexComponent 1 1) := by
  obtain ⟨O, hO₀, hO₁⟩ := exists_homotopy_outer hp₁ hp₂ hp₁' hp₂' H T h
  have key := suspension_map_comp_suspensionIsoOfIsPushoutSquare_hom ho
    (rectangle.corners_face_one hp₁ hp₂ h₀ h₁) (rectangle.corners_face_one hp₁' hp₂' h₀' h₁')
    (hs.isPushoutSquare_outer ht hp₁ hp₂) (hs'.isPushoutSquare_outer ht' hp₁' hp₂') O
  have hx := hs.vertex_outer_zero_zero hp₁
  have hx' := hs'.vertex_outer_zero_zero hp₁'
  have hz := rectangle.vertex_face_one_one_one hp₂
  have hz' := rectangle.vertex_face_one_one_one hp₂'
  have e₀ : homMk ((H.vertexComponent 0 0).ofEq hs.vertex_zero_zero hs'.vertex_zero_zero) =
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk (O.vertexComponent 0 0) ≫
        eqToHom (congrArg HomotopyCategory.mk hx') := by
    simpa using congr_eqToHom_comp_homMk_comp_eqToHom
      ((H.vertexComponent 0 0).ofEq hs.vertex_zero_zero hs'.vertex_zero_zero)
      (O.vertexComponent 0 0) hO₀.symm rfl rfl (congrArg HomotopyCategory.mk hx.symm)
      (congrArg HomotopyCategory.mk hx')
  have e₁ : homMk (T.vertexComponent 1 1) = eqToHom (congrArg HomotopyCategory.mk hz.symm) ≫
      homMk (O.vertexComponent 1 1) ≫ eqToHom (congrArg HomotopyCategory.mk hz') := by
    simpa using congr_eqToHom_comp_homMk_comp_eqToHom (T.vertexComponent 1 1)
      (O.vertexComponent 1 1) hO₁.symm rfl rfl (congrArg HomotopyCategory.mk hz.symm)
      (congrArg HomotopyCategory.mk hz')
  rw [e₀, e₁, suspensionIsoOfAdjacentCofiberSquares_def, suspensionIsoOfAdjacentCofiberSquares_def]
  have e := (suspension ho).eqToHom_conjugate_map_conjugate (congrArg HomotopyCategory.mk hx.symm)
    (congrArg HomotopyCategory.mk hx'.symm) rfl rfl (homMk (O.vertexComponent 0 0))
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at e
  exact (congrArg (· ≫ _) e).trans ((TauCeti.eqToHom_conjugate_square _
    (congrArg (suspension ho).obj (congrArg HomotopyCategory.mk hx'.symm))
    (congrArg HomotopyCategory.mk hz'.symm) (congrArg HomotopyCategory.mk hz.symm) _ _ _ _).2 key)

end IsCofiberSquare

end SSet
