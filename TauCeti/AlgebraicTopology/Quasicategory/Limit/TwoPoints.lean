/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.Quasicategory.ZeroVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout

/-!
# Cones over two points and cocones under two points

A pair of vertices `x` and `y` of a simplicial set `C` is a diagram
`SSet.boundary.descOne x y : ∂Δ[1] ⟶ C`. If `y` is terminal, then a cone over this pair is as good
as its leg to `x`: the projection from cones over the pair to cones over `x` is a trivial
fibration (`SSet.slice.rlp_map_ι_one_descOne`), so that cones over the pair with the same leg to
`x` are isomorphic in the homotopy category of cones (`SSet.slice.nonempty_iso_of_leg_edge_eq`).
If `x` is terminal as well, then also the projection from cones over the pair to their cone points
is a trivial fibration (`SSet.slice.rlp_π_descOne`). The dual statements hold for cocones and
initial vertices.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9 and §1.2.12.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}} {x y : C _⦋0⦌}

namespace slice

/-- If `y` is terminal, then the projection from cones over the pair `x`, `y` to cones over `x` is
a trivial fibration. -/
lemma rlp_map_ι_one_descOne (x : C _⦋0⦌) (hy : C.IsTerminalVertex y) :
    (monomorphisms SSet.{u}).rlp (slice.map (p := boundary.descOne x y) (q := yonedaEquiv.symm x)
      (boundary.ι 1) (𝟙 C)
      (by rw [Category.comp_id, boundary.ι_one_comp_descOne])) := by
  have hx' : boundary.ι 1 ≫ boundary.descOne x y ≫ 𝟙 C = yonedaEquiv.symm x := by
    rw [Category.comp_id, boundary.ι_one_comp_descOne]
  have hy' : boundary.ι 0 ≫ boundary.descOne x y ≫ 𝟙 C = yonedaEquiv.symm y := by
    rw [Category.comp_id, boundary.ι_zero_comp_descOne]
  let q := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm x
  have sq := slice.isPullback_map_of_isPushout boundary.isPushout_ι_one_ι_zero
    hx' hy' (pA := q) (by simp [q]) (Subcomplex.isInitialBot.hom_ext _ _)
  have := slice.isIso_π q Subcomplex.not_nonempty_bot
  refine (monomorphisms SSet.{u}).rlp.of_isPullback sq.flip ?_
  rw [← cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _ (slice.π q), slice.map_π,
    Category.comp_id]
  exact (isTerminalVertex_iff_rlp_monomorphisms_π y).1 hy

/-- If `x` and `y` are terminal, then the projection from cones over the pair `x`, `y` to their
cone points is a trivial fibration. -/
lemma rlp_π_descOne (hx : C.IsTerminalVertex x) (hy : C.IsTerminalVertex y) :
    (monomorphisms SSet.{u}).rlp (slice.π (boundary.descOne x y)) := by
  rw [← Category.comp_id (slice.π _), ← slice.map_π (q := yonedaEquiv.symm x) (boundary.ι 1) (𝟙 C)
    (by rw [Category.comp_id, boundary.ι_one_comp_descOne])]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_map_ι_one_descOne x hy)
    ((isTerminalVertex_iff_rlp_monomorphisms_π x).1 hx)

/-- Two cones over the pair `x`, `y` with the same leg at `x` restrict to the same cone over `x`. -/
lemma map_ι_one_app_eq_of_leg_edge_eq {a b : (slice (boundary.descOne x y)) _⦋0⦌}
    (h : (leg a (yonedaEquiv (boundary.ι 1))).edge = (leg b (yonedaEquiv (boundary.ι 1))).edge)
    (w : boundary.ι 1 ≫ boundary.descOne x y ≫ 𝟙 C = yonedaEquiv.symm x) :
    (slice.map (boundary.ι 1) (𝟙 C) w).app _ a = (slice.map (boundary.ι 1) (𝟙 C) w).app _ b := by
  have h₁ := map_id_comp_objEquiv a (yonedaEquiv (boundary.ι 1))
  have h₂ := map_id_comp_objEquiv b (yonedaEquiv (boundary.ι 1))
  rw [Equiv.symm_apply_apply] at h₁ h₂
  refine slice.objEquiv.injective (Subtype.ext ?_)
  rw [slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, Category.comp_id, Category.comp_id]
  exact h₁.trans ((by rw [h] : _ = _).trans h₂.symm)

/-- If `y` is terminal, then two cones over the pair `x`, `y` with the same leg at `x` are
isomorphic in the homotopy category of cones. -/
lemma nonempty_iso_of_leg_edge_eq (hy : C.IsTerminalVertex y)
    {a b : (slice (boundary.descOne x y)) _⦋0⦌}
    (h : (leg a (yonedaEquiv (boundary.ι 1))).edge = (leg b (yonedaEquiv (boundary.ι 1))).edge) :
    Nonempty (mk a ≅ mk b) :=
  nonempty_iso_mk_of_rlp_monomorphisms (rlp_map_ι_one_descOne x hy)
    (map_ι_one_app_eq_of_leg_edge_eq h _)

end slice

namespace coslice

/-- If `y` is initial, then the projection from cocones under the pair `x`, `y` to cocones under
`x` is a trivial fibration. -/
lemma rlp_map_ι_one_descOne (x : C _⦋0⦌) (hy : C.IsInitialVertex y) :
    (monomorphisms SSet.{u}).rlp (coslice.map (p := boundary.descOne x y) (q := yonedaEquiv.symm x)
      (boundary.ι 1) (𝟙 C)
      (by rw [Category.comp_id, boundary.ι_one_comp_descOne])) := by
  have hx' : boundary.ι 1 ≫ boundary.descOne x y ≫ 𝟙 C = yonedaEquiv.symm x := by
    rw [Category.comp_id, boundary.ι_one_comp_descOne]
  have hy' : boundary.ι 0 ≫ boundary.descOne x y ≫ 𝟙 C = yonedaEquiv.symm y := by
    rw [Category.comp_id, boundary.ι_zero_comp_descOne]
  let q := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm x
  have sq := coslice.isPullback_map_of_isPushout boundary.isPushout_ι_one_ι_zero
    hx' hy' (pA := q) (by simp [q]) (Subcomplex.isInitialBot.hom_ext _ _)
  have := coslice.isIso_π q Subcomplex.not_nonempty_bot
  refine (monomorphisms SSet.{u}).rlp.of_isPullback sq.flip ?_
  rw [← cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _ (coslice.π q), coslice.map_π,
    Category.comp_id]
  exact (isInitialVertex_iff_rlp_monomorphisms_π y).1 hy

/-- If `x` and `y` are initial, then the projection from cocones under the pair `x`, `y` to their
cone points is a trivial fibration. -/
lemma rlp_π_descOne (hx : C.IsInitialVertex x) (hy : C.IsInitialVertex y) :
    (monomorphisms SSet.{u}).rlp (coslice.π (boundary.descOne x y)) := by
  rw [← Category.comp_id (coslice.π _),
    ← coslice.map_π (q := yonedaEquiv.symm x) (boundary.ι 1) (𝟙 C)
    (by rw [Category.comp_id, boundary.ι_one_comp_descOne])]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_map_ι_one_descOne x hy)
    ((isInitialVertex_iff_rlp_monomorphisms_π x).1 hx)

/-- If `y` is initial, then two cocones under the pair `x`, `y` with the same leg at `x` are
isomorphic in the homotopy category of cocones. -/
lemma nonempty_iso_of_leg_edge_eq (hy : C.IsInitialVertex y)
    {a b : (coslice (boundary.descOne x y)) _⦋0⦌}
    (h : (leg a (yonedaEquiv (boundary.ι 1))).edge = (leg b (yonedaEquiv (boundary.ι 1))).edge) :
    Nonempty (mk a ≅ mk b) := by
  have h₁ := map_id_comp_objEquiv a (yonedaEquiv (boundary.ι 1))
  have h₂ := map_id_comp_objEquiv b (yonedaEquiv (boundary.ι 1))
  rw [Equiv.symm_apply_apply] at h₁ h₂
  have w : boundary.ι 1 ≫ boundary.descOne x y ≫ 𝟙 C = yonedaEquiv.symm x := by
    rw [Category.comp_id, boundary.ι_one_comp_descOne]
  have key : (coslice.map _ _ w).app _ a = (coslice.map _ _ w).app _ b := by
    refine coslice.objEquiv.injective (Subtype.ext ?_)
    rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, Category.comp_id,
      Category.comp_id]
    exact h₁.trans ((by rw [h] : _ = _).trans h₂.symm)
  exact nonempty_iso_mk_of_rlp_monomorphisms (rlp_map_ι_one_descOne x hy) key

end coslice

namespace HomotopyCategory

variable [Quasicategory C]

/-- The homotopy category of cones over two terminal vertices of a quasicategory is equivalent to
the homotopy category of the quasicategory. -/
lemma isEquivalence_mapHomotopyCategory_slice_π {x y : C _⦋0⦌} (hx : C.IsTerminalVertex x)
    (hy : C.IsTerminalVertex y) :
    (mapHomotopyCategory (slice.π (boundary.descOne x y))).IsEquivalence :=
  (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨slice (boundary.descOne x y), slice.quasicategory _⟩) (Y := ⟨C, ‹_›⟩)
    (p := ObjectProperty.homMk (slice.π _))
    (slice.rlp_π_descOne hx hy)).isEquivalence_mapHomotopyCategory

/-- The homotopy category of cocones under two initial vertices of a quasicategory is equivalent
to the homotopy category of the quasicategory. -/
lemma isEquivalence_mapHomotopyCategory_coslice_π {x y : C _⦋0⦌} (hx : C.IsInitialVertex x)
    (hy : C.IsInitialVertex y) :
    (mapHomotopyCategory (coslice.π (boundary.descOne x y))).IsEquivalence :=
  (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨coslice (boundary.descOne x y), coslice.quasicategory _⟩) (Y := ⟨C, ‹_›⟩)
    (p := ObjectProperty.homMk (coslice.π _))
    (coslice.rlp_π_descOne hx hy)).isEquivalence_mapHomotopyCategory

end HomotopyCategory

end SSet
