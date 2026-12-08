/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeCocone
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.Quasicategory.Stable

/-!
# Squares as cocones under cones over two points

The vertices of a square `τ : Δ[1] ⊗ Δ[1] ⟶ C` are `SSet.square.vertex τ a b`, and its edges are
`SSet.square.edgeFst τ b` from `(0, b)` to `(1, b)` and `SSet.square.edgeSnd τ a` from `(a, 0)` to
`(a, 1)`.

Fix the two corners `(1, 0)` and `(0, 1)` of the square, that is, a diagram `p : ∂Δ[1] ⟶ C`. The
span of `τ` is a cone over `p` with cone point `(0, 0)` (`SSet.square.toSlice`), the cospan of `τ`
is a cocone under `p` with cone point `(1, 1)`, and `τ` is a cocone under the cone
(`SSet.square.toUnder`), equivalently a cone over the cocone. It is a colimit cocone exactly when
`τ` is a pushout square (`SSet.square.isInitialVertex_toUnder_iff`), and a limit cone exactly when
`τ` is a pullback square (`SSet.square.isTerminalVertex_toOver_toUnder_iff`).

In a stable quasicategory every cone and every cocone over two points arises in this way from a
square which is both a pullback and a pushout square (`SSet.IsStable.exists_square_toSlice_eq`,
`SSet.IsStable.exists_square_π_toUnder_eq`). Hence the homotopy categories of cones over `p` and
of cocones under `p` are equivalent (`SSet.IsStable.sliceCosliceEquivalence`).

## References

* J. Lurie, *Higher Topos Theory*, §4.4.2.
* J. Lurie, *Higher Algebra*, §1.1.2.
-/

public section

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace SSet

variable {C : SSet.{u}}

namespace square

open slice

/-! ### Vertices and edges of a square -/

/-- The vertex `(a, b)` of a square. The face `δ i` of `Δ[1]` is the vertex opposite to `i`. -/
noncomputable def vertex (τ : Δ[1] ⊗ Δ[1] ⟶ C) (a b : Fin 2) : C _⦋0⦌ :=
  yonedaEquiv (CartesianMonoidalCategory.lift (stdSimplex.δ a.rev) (stdSimplex.δ b.rev) ≫ τ)

/-- The vertex `(a, b)` of a square, as the restriction of the square to a point. -/
lemma vertex_def (τ : Δ[1] ⊗ Δ[1] ⟶ C) (a b : Fin 2) : vertex τ a b =
    yonedaEquiv (CartesianMonoidalCategory.lift (stdSimplex.δ a.rev) (stdSimplex.δ b.rev) ≫ τ) :=
  (rfl)

private lemma δ_rev_comp_const (i a : Fin 2) :
    stdSimplex.δ i ≫ const (stdSimplex.const 1 a _) = (stdSimplex.δ a.rev : Δ[0] ⟶ Δ[1]) := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ ?_)
  fin_cases i <;> fin_cases a <;> fin_cases t <;> rfl

/-- The edge of a square from the vertex `(0, b)` to the vertex `(1, b)`. -/
noncomputable def edgeFst (τ : Δ[1] ⊗ Δ[1] ⟶ C) (b : Fin 2) :
    C.Edge (vertex τ 0 b) (vertex τ 1 b) :=
  Edge.mk (yonedaEquiv
      (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 b _)) ≫ τ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, CartesianMonoidalCategory.comp_lift_assoc,
        Category.comp_id, δ_rev_comp_const, vertex_def]
      -- Fin.rev exchanges the two vertices of Δ[1] by definition.
      rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, CartesianMonoidalCategory.comp_lift_assoc,
        Category.comp_id, δ_rev_comp_const, vertex_def]
      -- Fin.rev exchanges the two vertices of Δ[1] by definition.
      rfl)

/-- The simplex underlying `SSet.square.edgeFst`. -/
lemma edgeFst_edge (τ : Δ[1] ⊗ Δ[1] ⟶ C) (b : Fin 2) : (edgeFst τ b).edge = yonedaEquiv
    (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (const (stdSimplex.const 1 b _)) ≫ τ) :=
  (rfl)

/-- The edge of a square from the vertex `(a, 0)` to the vertex `(a, 1)`. -/
noncomputable def edgeSnd (τ : Δ[1] ⊗ Δ[1] ⟶ C) (a : Fin 2) :
    C.Edge (vertex τ a 0) (vertex τ a 1) :=
  Edge.mk (yonedaEquiv
      (CartesianMonoidalCategory.lift (const (stdSimplex.const 1 a _)) (𝟙 Δ[1]) ≫ τ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, CartesianMonoidalCategory.comp_lift_assoc,
        Category.comp_id, δ_rev_comp_const, vertex_def]
      -- Fin.rev exchanges the two vertices of Δ[1] by definition.
      rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, CartesianMonoidalCategory.comp_lift_assoc,
        Category.comp_id, δ_rev_comp_const, vertex_def]
      -- Fin.rev exchanges the two vertices of Δ[1] by definition.
      rfl)

/-- The simplex underlying `SSet.square.edgeSnd`. -/
lemma edgeSnd_edge (τ : Δ[1] ⊗ Δ[1] ⟶ C) (a : Fin 2) : (edgeSnd τ a).edge = yonedaEquiv
    (CartesianMonoidalCategory.lift (const (stdSimplex.const 1 a _)) (𝟙 Δ[1]) ≫ τ) :=
  (rfl)

/-! ### Squares with given corners -/

/-- The corners `(1, 0)` and `(0, 1)` of a square. -/
noncomputable def corners (τ : Δ[1] ⊗ Δ[1] ⟶ C) : (∂Δ[1] : SSet.{u}) ⟶ C :=
  boundary.descOne (vertex τ 1 0) (vertex τ 0 1)

/-- The corners of a square are its vertices `(1, 0)` and `(0, 1)`. -/
lemma corners_def (τ : Δ[1] ⊗ Δ[1] ⟶ C) :
    corners τ = boundary.descOne (vertex τ 1 0) (vertex τ 0 1) :=
  (rfl)

/-- The base of the span of a square, as a cone `Δ[0] ⋆ ∂Δ[1]`, consists of the corners. -/
lemma inr_comp_spanIso_hom_comp_span (τ : Δ[1] ⊗ Δ[1] ⟶ C) :
    join.inr _ _ ≫ spanIso.hom ≫ span τ = corners τ := by
  rw [span_def, inr_comp_spanIso_hom_comp_inl_comp_coconeIso_hom_assoc, corners]
  refine boundary.hom_ext fun j ↦ ?_
  rw [boundary.ι_descOne_assoc, boundary.ι_descOne]
  fin_cases j <;> simp [const_comp, vertex_def, yonedaEquiv_comp]

/-- The base of the cospan of a square, as a cocone `∂Δ[1] ⋆ Δ[0]`, consists of the corners. -/
lemma inl_comp_cospanIso_hom_comp_cospan (τ : Δ[1] ⊗ Δ[1] ⟶ C) :
    join.inl _ _ ≫ cospanIso.hom ≫ cospan τ = corners τ := by
  rw [← inr_comp_spanIso_hom_comp_span, span_def, cospan_def]
  have h := join.inr _ _ ≫= join.inl _ _ ≫= map_spanIso_hom_comp_coconeIso_hom.{u}
  simp only [join.inl_map_assoc, join.inr_inl_associator_hom_assoc, join.inr_map_assoc] at h
  simp only [← reassoc_of% h]

variable {p : (∂Δ[1] : SSet.{u}) ⟶ C} {τ : Δ[1] ⊗ Δ[1] ⟶ C} (h : corners τ = p)

/-- The span of a square `τ` with corners `p`, as a cone over `p` with cone point `τ(0, 0)`. -/
noncomputable def toSlice : (slice p) _⦋0⦌ :=
  slice.objEquiv.symm ⟨spanIso.hom ≫ span τ, (inr_comp_spanIso_hom_comp_span τ).trans h⟩

/-- The cone `SSet.square.toSlice` is the span, read on `Δ[0] ⋆ ∂Δ[1] ≅ Λ[2, 0]`. -/
lemma objEquiv_toSlice : (slice.objEquiv (toSlice h)).val = spanIso.hom ≫ span τ :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- The diagram `Δ[0] ⋆ ∂Δ[1] ⟶ C` given by the cone `SSet.square.toSlice` is the span. -/
lemma homEquiv_yonedaEquiv_symm_toSlice :
    (slice.homEquiv (yonedaEquiv.symm (toSlice h))).val = spanIso.hom ≫ span τ :=
  (congrArg Subtype.val (slice.objEquiv_apply _)).symm.trans (objEquiv_toSlice h)

/-- A square `τ` with corners `p`, as a cocone under the cone over `p` given by its span. -/
noncomputable def toUnder : (under (yonedaEquiv.symm (toSlice h))) _⦋0⦌ :=
  (coslice.map spanIso.hom (𝟙 C) (by
    rw [Category.comp_id, homEquiv_yonedaEquiv_symm_toSlice])).app _ (cocone τ)

/-- The cocone `SSet.square.toUnder` is the square, read on `(Δ[0] ⋆ ∂Δ[1]) ⋆ Δ[0]`. -/
lemma objEquiv_toUnder : (coslice.objEquiv (toUnder h)).val =
    join.map spanIso.hom (𝟙 _) ≫ coconeIso.hom ≫ τ := by
  rw [toUnder, coslice.objEquiv_map_app_coe, objEquiv_cocone, Category.comp_id]

/-- The cocone under `p` underlying a square is its cospan, read on `∂Δ[1] ⋆ Δ[0] ≅ Λ[2, 2]`. -/
lemma objEquiv_π_toUnder : (coslice.objEquiv ((under.π _).app _ (toUnder h))).val =
    cospanIso.hom ≫ cospan τ := by
  rw [coslice.objEquiv_apply, ← yonedaEquiv_symm_comp, under.homEquiv_comp_π_coe,
    ← coslice.objEquiv_apply, objEquiv_toUnder, map_spanIso_hom_comp_coconeIso_hom_assoc,
    ← join.inr_associator_inv_assoc, Iso.inv_hom_id_assoc, join.inr_map_assoc, cospan_def]

/-- The cocone `SSet.square.toUnder`, read as a cone over a cocone, is the square read on
`Δ[0] ⋆ (∂Δ[1] ⋆ Δ[0])`. -/
lemma objEquiv_toOver_toUnder : (slice.objEquiv (under.toOver (toUnder h))).val =
    join.map (𝟙 _) cospanIso.hom ≫ coneIso.hom ≫ τ := by
  rw [slice.objEquiv_apply, under.yonedaEquiv_symm_toOver, under.homEquiv_exchange_coe,
    ← coslice.objEquiv_apply, objEquiv_toUnder, map_spanIso_hom_comp_coconeIso_hom_assoc,
    Iso.inv_hom_id_assoc]

/-- A square is a pushout square exactly when it is a colimit cocone under its span, seen as a
cone over the corners. -/
theorem isInitialVertex_toUnder_iff : IsInitialVertex (toUnder h) ↔ IsPushoutSquare τ :=
  (coslice.isColimit_iff _).symm.trans
    ((coslice.isColimit_map_iff_of_isIso _ _ _ _).trans (isPushoutSquare_iff τ).symm)

/-- A square is a pullback square exactly when it is a limit cone over its cospan, seen as a
cocone under the corners. -/
theorem isTerminalVertex_toOver_toUnder_iff :
    IsTerminalVertex (under.toOver (toUnder h)) ↔ IsPullbackSquare τ := by
  have w : cospanIso.hom ≫ cospan τ ≫ 𝟙 C =
      (coslice.homEquiv (yonedaEquiv.symm ((under.π _).app _ (toUnder h)))).val := by
    rw [Category.comp_id, ← coslice.objEquiv_apply, objEquiv_π_toUnder]
  have key : under.toOver (toUnder h) = (slice.map cospanIso.hom (𝟙 C) w).app _ (cone τ) := by
    refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [objEquiv_toOver_toUnder, slice.objEquiv_map_app_coe, objEquiv_cone, Category.comp_id]
  rw [key]
  exact (slice.isLimit_iff _).symm.trans
    ((slice.isLimit_map_iff_of_isIso _ _ _ _).trans (isPullbackSquare_iff τ).symm)

/-- The cone point of the span of `τ` is `τ(0, 0)`. -/
lemma π_toSlice : (slice.π p).app _ (toSlice h) =
    vertex τ 0 0 := by
  have h₀ : vertex τ 0 0 = yonedaEquiv
      (CartesianMonoidalCategory.lift (stdSimplex.δ 1) (stdSimplex.δ 1) ≫ τ) := rfl
  rw [h₀, slice.π_app, objEquiv_toSlice, span_def, ← inl_comp_coneIso_hom, Category.assoc]
  have h' := join.inl _ _ ≫= join.inl _ _ ≫= map_spanIso_hom_comp_coconeIso_hom.{u}
  simp only [join.inl_map_assoc, join.inl_inl_associator_hom_assoc, Category.id_comp] at h'
  rw [← reassoc_of% h']

/-- The cone point of the cospan of `τ` is `τ(1, 1)`. -/
lemma π_toUnder : (coslice.π p).app _ ((under.π _).app _ (toUnder h)) =
    vertex τ 1 1 := by
  have h₁ : vertex τ 1 1 = yonedaEquiv
      (CartesianMonoidalCategory.lift (stdSimplex.δ 0) (stdSimplex.δ 0) ≫ τ) := rfl
  rw [h₁, coslice.π_app, objEquiv_π_toUnder, cospan_def, ← inr_comp_coconeIso_hom, Category.assoc]
  have h' := join.inr _ _ ≫= map_spanIso_hom_comp_coconeIso_hom.{u}
  simp only [join.inr_map_assoc, join.inr_associator_hom_assoc, Category.id_comp] at h'
  rw [reassoc_of% h']

/-- The leg of the span of `τ` at the corner `(1, 0)` is the edge from `(0, 0)` to `(1, 0)`. -/
lemma leg_toSlice_ι_one :
    (leg (toSlice h) (yonedaEquiv (boundary.ι 1))).edge = (edgeFst τ 0).edge := by
  rw [leg_edge, Equiv.symm_apply_apply, objEquiv_toSlice, edgeFst_edge, ← ι_two_comp_span]
  exact congrArg yonedaEquiv (stdSimplexIso_inv_comp_map_ι_comp_spanIso_hom_assoc 1 _)

/-- The leg of the span of `τ` at the corner `(0, 1)` is the edge from `(0, 0)` to `(0, 1)`. -/
lemma leg_toSlice_ι_zero :
    (leg (toSlice h) (yonedaEquiv (boundary.ι 0))).edge = (edgeSnd τ 0).edge := by
  rw [leg_edge, Equiv.symm_apply_apply, objEquiv_toSlice, edgeSnd_edge, ← ι_one_comp_span]
  exact congrArg yonedaEquiv (stdSimplexIso_inv_comp_map_ι_comp_spanIso_hom_assoc 0 _)

/-- The leg of the cospan of `τ` at the corner `(1, 0)` is the edge from `(1, 0)` to `(1, 1)`. -/
lemma leg_toUnder_ι_one : (coslice.leg ((under.π _).app _ (toUnder h))
    (yonedaEquiv (boundary.ι 1))).edge = (edgeSnd τ 1).edge := by
  rw [coslice.leg_edge, Equiv.symm_apply_apply, objEquiv_π_toUnder, edgeSnd_edge,
    ← ι_one_comp_cospan]
  exact congrArg yonedaEquiv (stdSimplexIso_inv_comp_map_ι_comp_cospanIso_hom_assoc 1 _)

/-- The leg of the cospan of `τ` at the corner `(0, 1)` is the edge from `(0, 1)` to `(1, 1)`. -/
lemma leg_toUnder_ι_zero : (coslice.leg ((under.π _).app _ (toUnder h))
    (yonedaEquiv (boundary.ι 0))).edge = (edgeFst τ 1).edge := by
  rw [coslice.leg_edge, Equiv.symm_apply_apply, objEquiv_π_toUnder, edgeFst_edge,
    ← ι_zero_comp_cospan]
  exact congrArg yonedaEquiv (stdSimplexIso_inv_comp_map_ι_comp_cospanIso_hom_assoc 0 _)

/-- A square whose span is a given cone `x` over `p` has corners `p` and gives back `x`. -/
lemma exists_toSlice_eq (x : (slice p) _⦋0⦌) (hτ : span τ = spanIso.inv ≫ (slice.objEquiv x).val) :
    ∃ h : corners τ = p, toSlice h = x := by
  have h₁ : spanIso.hom ≫ span τ = (slice.objEquiv x).val := by rw [hτ, Iso.hom_inv_id_assoc]
  have h : corners τ = p := by
    rw [← inr_comp_spanIso_hom_comp_span, h₁, (slice.objEquiv x).property]
  exact ⟨h, slice.objEquiv.injective (Subtype.ext ((objEquiv_toSlice h).trans h₁))⟩

/-- A square whose cospan is a given cocone `z` under `p` has corners `p` and gives back `z`. -/
lemma exists_π_toUnder_eq (z : (coslice p) _⦋0⦌)
    (hτ : cospan τ = cospanIso.inv ≫ (coslice.objEquiv z).val) :
    ∃ h : corners τ = p, (under.π _).app _ (toUnder h) = z := by
  have h₁ : cospanIso.hom ≫ cospan τ = (coslice.objEquiv z).val := by rw [hτ, Iso.hom_inv_id_assoc]
  have h : corners τ = p := by
    rw [← inl_comp_cospanIso_hom_comp_cospan, h₁, (coslice.objEquiv z).property]
  exact ⟨h, coslice.objEquiv.injective (Subtype.ext ((objEquiv_π_toUnder h).trans h₁))⟩

end square

namespace IsStable

open slice

variable [Quasicategory C] [IsStable C]

/-- In a stable quasicategory, every cone over two points is the span of a square which is both a
pullback and a pushout square. -/
lemma exists_square_toSlice_eq {p : (∂Δ[1] : SSet.{u}) ⟶ C} (x : (slice p) _⦋0⦌) :
    ∃ (τ : Δ[1] ⊗ Δ[1] ⟶ C) (h : square.corners τ = p), square.toSlice h = x ∧
      IsPullbackSquare τ ∧ IsPushoutSquare τ := by
  obtain ⟨τ, hτ, h⟩ := exists_isPushoutSquare (square.spanIso.inv ≫ (slice.objEquiv x).val)
  obtain ⟨h', hx⟩ := square.exists_toSlice_eq x hτ
  exact ⟨τ, h', hx, h⟩

/-- In a stable quasicategory, every cocone under two points is the cospan of a square which is
both a pullback and a pushout square. -/
lemma exists_square_π_toUnder_eq {p : (∂Δ[1] : SSet.{u}) ⟶ C} (z : (coslice p) _⦋0⦌) :
    ∃ (τ : Δ[1] ⊗ Δ[1] ⟶ C) (h : square.corners τ = p),
      (under.π _).app _ (square.toUnder h) = z ∧ IsPullbackSquare τ ∧ IsPushoutSquare τ := by
  obtain ⟨τ, hτ, h⟩ := exists_isPullbackSquare (square.cospanIso.inv ≫ (coslice.objEquiv z).val)
  obtain ⟨h', hx⟩ := square.exists_π_toUnder_eq z hτ
  exact ⟨τ, h', hx, h⟩

/-- In a stable quasicategory, every cone over two points has a colimit cocone which is also a
limit cone. -/
lemma exists_bicartesian {p : (∂Δ[1] : SSet.{u}) ⟶ C} (x : (slice p) _⦋0⦌) :
    ∃ e : (under (yonedaEquiv.symm x)) _⦋0⦌,
      IsInitialVertex e ∧ IsTerminalVertex (under.toOver e) := by
  obtain ⟨τ, h, rfl, h₁, h₂⟩ := exists_square_toSlice_eq x
  exact ⟨square.toUnder h, (square.isInitialVertex_toUnder_iff h).2 h₂,
    (square.isTerminalVertex_toOver_toUnder_iff h).2 h₁⟩

variable (p : (∂Δ[1] : SSet.{u}) ⟶ C)

/-- A chosen colimit cocone under a cone over two points in a stable quasicategory, which is also
a limit cone. -/
noncomputable def colimitCocone (x : (slice p) _⦋0⦌) : (under (yonedaEquiv.symm x)) _⦋0⦌ :=
  (exists_bicartesian x).choose

/-- The chosen cocone is a colimit cocone. -/
lemma isInitialVertex_colimitCocone (x : (slice p) _⦋0⦌) : IsInitialVertex (colimitCocone p x) :=
  (exists_bicartesian x).choose_spec.1

/-- The chosen cocone, read as a cone, is a limit cone. -/
lemma isTerminalVertex_toOver_colimitCocone (x : (slice p) _⦋0⦌) :
    IsTerminalVertex (under.toOver (colimitCocone p x)) :=
  (exists_bicartesian x).choose_spec.2

/-- In a stable quasicategory, the homotopy categories of cones over two points and of cocones
under them are equivalent: the equivalence completes a span to a pushout square, and its inverse
completes a cospan to a pullback square. -/
noncomputable def sliceCosliceEquivalence :
    (slice p).HomotopyCategory ≌ (coslice p).HomotopyCategory :=
  under.colimitEquivalence (colimitCocone p) (isInitialVertex_colimitCocone p)
    (isTerminalVertex_toOver_colimitCocone p) fun z ↦ by
      obtain ⟨τ, h, hz, _, h₂⟩ := exists_square_π_toUnder_eq z
      exact ⟨_, square.toUnder h, (square.isInitialVertex_toUnder_iff h).2 h₂, hz⟩

/-- The functor underlying `SSet.IsStable.sliceCosliceEquivalence` is given by the chosen colimit
cocones. -/
lemma sliceCosliceEquivalence_functor (p : (∂Δ[1] : SSet.{u}) ⟶ C) :
    (sliceCosliceEquivalence p).functor =
      under.colimitFunctor (colimitCocone p) (isInitialVertex_colimitCocone p) :=
  under.colimitEquivalence_functor _ _ _ _

end IsStable

end SSet

