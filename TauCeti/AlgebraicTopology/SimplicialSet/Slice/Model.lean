/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Contraction
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Cone models of slices and coslices over a vertex

For a vertex `y` of a simplicial set `X`, the slice `X_{/y}` has as `n`-simplices the maps
`Δ[n] ⋆ Δ[0] ⟶ X` ending at `y`. Through `Δ[n] ⋆ Δ[0] ≅ Δ[n + 1]` these are the
`(n + 1)`-simplices of `X` with last vertex `y`, so `X_{/y}` is isomorphic to the subcomplex
`SSet.sliceModel X y` of `SimplexCategory.joinVertex.op ⋙ X` of such simplices. Dually, the
coslice `X_{x/}` is isomorphic to the subcomplex `SSet.cosliceModel X x` of
`SimplexCategory.vertexJoin.op ⋙ X` of the simplices with initial vertex `x`. In these models the
contractions `SSet.joinVertexContraction` and `SSet.vertexJoinContraction` restrict to
contractions of the slice and coslice onto the identity edge of the cone point.

The right and left mapping spaces of
`TauCeti.AlgebraicTopology.Quasicategory.RightMappingSpace` and
`TauCeti.AlgebraicTopology.Quasicategory.LeftMappingSpace` are fibres of the projections of these
models to `X`. For a quasicategory `X` the projections are right and left fibrations
(`SSet.rightFibration_sliceModelπ` and `SSet.leftFibration_cosliceModelπ`, in
`TauCeti.AlgebraicTopology.Quasicategory.Slice`).

## Main definitions

* `SSet.sliceModel X y`: the slice cone model, the subcomplex of `joinVertex.op ⋙ X` of the
  simplices with last vertex `y`.
* `SSet.sliceModelπ X y`: its projection to `X`, restricting to the face opposite to the last
  vertex.
* `SSet.sliceModelIso y`: the isomorphism of the slice `X_{/y}` with `SSet.sliceModel X y`.
* `SSet.sliceModelVertex y`: the vertex of `SSet.sliceModel X y` given by the identity edge of `y`.
* `SSet.sliceModelContraction y`: the contraction of `SSet.sliceModel X y` onto that vertex.
* `SSet.sliceModelMap y f`: the map `X_{/y} ⟶ Y_{/f y}` of slice models induced by `f : X ⟶ Y`.
* `SSet.cosliceModel X x`, `SSet.cosliceModelπ X x`, `SSet.cosliceModelIso x`,
  `SSet.cosliceModelVertex x` and `SSet.cosliceModelContraction x`: the duals for the coslice
  `X_{x/}`, with `vertexJoin` in place of `joinVertex`.

## Main results

* `SSet.sliceModelIso_hom_sliceModelπ`: the slice isomorphism lies over `X`; dually
  `SSet.cosliceModelIso_hom_cosliceModelπ`.
* `SSet.ι₀_sliceModelContraction`, `SSet.ι₁_sliceModelContraction`: the slice model contraction
  starts at the identity and ends at the constant map at `SSet.sliceModelVertex y`.
* `SSet.ι₀_cosliceModelContraction`, `SSet.ι₁_cosliceModelContraction`: the coslice model
  contraction starts at the constant map at `SSet.cosliceModelVertex x` and ends at the identity.
* `SSet.lift_snd_sliceModelContraction`, `SSet.lift_snd_cosliceModelContraction`: contracting a
  family along a path depends only on the family at the start (respectively the end) of the path.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace SSet

open SimplexCategory

variable {X : SSet.{u}} {x y : X _⦋0⦌}

/-! ### The slice cone model -/

section sliceModel

open MonoidalCategory CartesianMonoidalCategory

variable (y)

variable (X) in
/-- The slice cone model: the simplices of `joinVertex.op ⋙ X` with last vertex `y`. It is
isomorphic to the slice `X_{/y}` (`SSet.sliceModelIso`). -/
def sliceModel (y : X _⦋0⦌) : Subcomplex (joinVertex.op ⋙ X) :=
  fiber (joinVertexEvaluation X) y

/-- Membership in the slice model says that its distinguished vertex is `y`. -/
@[simp]
lemma mem_sliceModel_obj_iff {m : SimplexCategoryᵒᵖ} (σ : (joinVertex.op ⋙ X).obj m) :
    σ ∈ (sliceModel X y).obj m ↔ X.map (joinVertexInr m.unop).op σ = y :=
by
  obtain ⟨⟨n⟩⟩ := m
  rw [sliceModel, mem_fiber_iff, Functor.const_obj_map]
  exact (congrArg (· = y) (joinVertexEvaluation_app_apply (X := X) (n := n) σ)).to_iff

variable (X) in
/-- The projection `(sliceModel X y) ⟶ X`: the restriction to the face opposite to the last
vertex. -/
noncomputable def sliceModelπ : (sliceModel X y : SSet.{u}) ⟶ X :=
  (sliceModel X y).ι ≫ joinVertexProjection X

/-- The projection from the slice model restricts the underlying simplex to its base face. -/
@[simp]
lemma sliceModelπ_app {m : SimplexCategoryᵒᵖ} (s : (sliceModel X y : SSet.{u}).obj m) :
    dsimp% (sliceModelπ X y).app m s = X.map (joinVertexInl m.unop).op s.val :=
by
  obtain ⟨⟨n⟩⟩ := m
  exact joinVertexProjection_app_apply (n := n) s.val

/-- The `m`-simplices of the slice `X_{/y}` are those of `sliceModel X y`, through
`Δ[m] ⋆ Δ[0] ≅ Δ[m + 1]`. -/
private noncomputable def sliceModelEquiv (m : SimplexCategory) :
    (slice (yonedaEquiv.symm y)).obj (op m) ≃ (sliceModel X y : SSet.{u}).obj (op m) where
  toFun s := ⟨(yonedaEquiv ((join.joinVertexIso m).inv ≫ (slice.objEquiv s).val) :
      X.obj (op (joinVertex.obj m))), by
    -- Simplices of `joinVertex.op ⋙ X` are simplices of `X`, on which the maps act by restriction.
    rw [mem_sliceModel_obj_iff]
    rw [yonedaEquiv_naturality, join.joinVertexInr_comp_joinVertexIso_inv_assoc,
      (slice.objEquiv s).property, Equiv.apply_symm_apply]⟩
  invFun t := slice.objEquiv.symm ⟨(join.joinVertexIso m).hom ≫ yonedaEquiv.symm t.val, by
    rw [join.inr_comp_joinVertexIso_hom_assoc, yonedaEquiv_symm_naturality_left]
    exact congrArg _ ((mem_sliceModel_obj_iff y _).1 t.property)⟩
  left_inv s := slice.objEquiv.injective (Subtype.ext (by
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]))
  right_inv t := Subtype.ext (by
    simp only [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc])

/-- The slice `X_{/y}` is isomorphic to `sliceModel X y`. -/
noncomputable def sliceModelIso : slice (yonedaEquiv.symm y) ≅ (sliceModel X y : SSet.{u}) :=
  NatIso.ofComponents (fun m ↦ (sliceModelEquiv y m.unop).toIso) (fun {m m'} f ↦ by
    ext s : 3
    refine Subtype.ext ?_
    have key : (yonedaEquiv ((join.joinVertexIso m'.unop).inv ≫
        (slice.objEquiv ((slice (yonedaEquiv.symm y)).map f s)).val) :
          X.obj (op (joinVertex.obj m'.unop))) =
        X.map (joinVertex.map f.unop).op
          (yonedaEquiv ((join.joinVertexIso m.unop).inv ≫ (slice.objEquiv s).val)) := by
      rw [slice.objEquiv_map_coe, yonedaEquiv_naturality,
        join.joinVertex_map_comp_joinVertexIso_inv_assoc]
    exact key)

/-- The slice isomorphism transports a simplex along `Δ[n + 1] ≅ Δ[n] ⋆ Δ[0]`. -/
@[simp]
lemma sliceModelIso_hom_app_val {m : SimplexCategory}
    (s : (slice (yonedaEquiv.symm y)).obj (op m)) :
    dsimp% ((sliceModelIso y).hom.app (op m) s).val =
      (yonedaEquiv ((join.joinVertexIso m).inv ≫ (slice.objEquiv s).val) :
        X.obj (op (joinVertex.obj m))) :=
  (rfl)

/-- The inverse slice isomorphism transports a cone simplex along `Δ[n] ⋆ Δ[0] ≅ Δ[n + 1]`. -/
@[simp]
lemma sliceModelIso_inv_app_val {m : SimplexCategory} (s : (sliceModel X y : SSet.{u}).obj (op m)) :
    dsimp% (slice.objEquiv ((sliceModelIso y).inv.app (op m) s)).val =
      (join.joinVertexIso m).hom ≫ yonedaEquiv.symm s.val :=
  congrArg Subtype.val (slice.objEquiv.apply_symm_apply _)

/-- The slice isomorphism commutes with the projections to `X`. -/
@[reassoc (attr := simp)]
lemma sliceModelIso_hom_sliceModelπ : (sliceModelIso y).hom ≫ sliceModelπ X y = slice.π _ := by
  ext ⟨⟨n⟩⟩ s
  -- State the evaluated composite in applied form.
  change (sliceModelπ X y).app _ ((sliceModelIso y).hom.app _ s) = (slice.π _).app _ s
  rw [sliceModelπ_app, sliceModelIso_hom_app_val, slice.π_app, yonedaEquiv_naturality,
    join.joinVertexInl_comp_joinVertexIso_inv_assoc]

/-- The contraction maps the simplices with last vertex `y` to simplices with last vertex `y`. -/
noncomputable def sliceModelContraction :
    (sliceModel X y : SSet.{u}) ⊗ Δ[1] ⟶ (sliceModel X y : SSet.{u}) :=
  Subcomplex.lift ((sliceModel X y).ι ▷ Δ[1] ≫ joinVertexContraction X) (by
    rintro ⟨⟨n⟩⟩ _ ⟨⟨⟨σ, hσ⟩, e⟩, rfl⟩
    rw [mem_sliceModel_obj_iff]
    -- Whiskering the inclusion applies it to the first coordinate; expose that pair so the
    -- contraction evaluation lemma applies without unfolding the contraction.
    change X.map (joinVertexInr ⦋n⦌).op ((joinVertexContraction X).app _ (σ, e)) = y
    calc
      _ = X.map (joinVertexInr ⦋n⦌).op
          (X.map (joinVertexCollapse (stdSimplex.objEquiv e)).op σ) :=
        congrArg _ (joinVertexContraction_app_apply (X := X) (n := n) (σ, e))
      _ = y := by
        rw [← Functor.map_comp_apply, ← op_comp, joinVertexInr_comp_joinVertexCollapse]
        exact (mem_sliceModel_obj_iff y σ).1 hσ)

/-- Evaluation of the pointed cone contraction. -/
@[simp]
lemma sliceModelContraction_app_val {n : ℕ}
    (z : ((sliceModel X y : SSet.{u}) ⊗ Δ[1]).obj (op ⦋n⦌)) :
    dsimp% ((sliceModelContraction y).app _ z).val =
      X.map (joinVertexCollapse (stdSimplex.objEquiv z.2)).op z.1.val :=
  joinVertexContraction_app_apply (X := X) (n := n) (z.1.val, z.2)

/-- The pointed cone contraction is the restriction of the join contraction. -/
@[reassoc]
lemma sliceModelContraction_ι :
    sliceModelContraction y ≫ (sliceModel X y).ι =
      (sliceModel X y).ι ▷ Δ[1] ≫ joinVertexContraction X :=
  (rfl)

/-- The initial endpoint of the pointed cone contraction. -/
@[reassoc (attr := simp)]
lemma ι₀_sliceModelContraction : ι₀ ≫ sliceModelContraction y = 𝟙 _ := by
  rw [← cancel_mono (sliceModel X y).ι, Category.assoc, sliceModelContraction_ι, ι₀_comp_assoc,
    ι₀_joinVertexContraction, Category.comp_id, Category.id_comp]

/-- The last vertex `y`, as the vertex of `joinVertex.op ⋙ X` given by the identity edge of `y`. -/
noncomputable def sliceModelVertex : (sliceModel X y : SSet.{u}) _⦋0⦌ :=
  ⟨X.map (SimplexCategory.const (joinVertex.obj ⦋0⦌) ⦋0⦌ 0).op y, by
    rw [mem_sliceModel_obj_iff, map_map_const_zero, SimplexCategory.const_eq_id,
      op_id, CategoryTheory.Functor.map_id, types_id_apply]⟩

/-- The distinguished cone vertex is the degenerate edge. -/
@[simp]
lemma sliceModelVertex_val :
    (sliceModelVertex y).val = X.map (SimplexCategory.const (joinVertex.obj ⦋0⦌) ⦋0⦌ 0).op y :=
  (rfl)

/-- A constant family at the distinguished cone vertex consists of degenerate simplices. -/
lemma const_sliceModelVertex_app_val {Z : SSet.{u}} {n : ℕ} (z : Z _⦋n⦌) :
    dsimp% ((SSet.const (sliceModelVertex y)).app _ z).val =
      X.map (SimplexCategory.const (joinVertex.obj ⦋n⦌) ⦋0⦌ 0).op y := by
  simp only [const_app, Subfunctor.toFunctor_map, Functor.comp_map, Functor.op_map,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, sliceModelVertex_val]
  exact map_map_const_zero X _ y

/-- The final endpoint of the pointed cone contraction. -/
@[reassoc (attr := simp)]
lemma ι₁_sliceModelContraction :
    ι₁ ≫ sliceModelContraction y = SSet.const (sliceModelVertex y) := by
  have he : (sliceModel X y).ι ≫ joinVertexEvaluation X =
      SSet.const (Y := (Functor.const _).obj (X _⦋0⦌)) y :=
    fiber.ι_comp (joinVertexEvaluation X) y
  rw [← cancel_mono (sliceModel X y).ι, Category.assoc, sliceModelContraction_ι,
    ι₁_comp_assoc, ι₁_joinVertexContraction, ← Category.assoc, he]
  ext ⟨⟨n⟩⟩ s
  exact (joinVertexDegeneracy_app_apply (X := X) (n := n) y).trans
    (const_sliceModelVertex_app_val y s).symm

/-- Contracting the constant family at the identity of `y` gives the constant family. -/
@[reassoc (attr := simp)]
lemma lift_const_sliceModelVertex_sliceModelContraction {Z : SSet.{u}} (f : Z ⟶ Δ[1]) :
    lift (SSet.const (sliceModelVertex y)) f ≫ sliceModelContraction y =
      SSet.const (sliceModelVertex y) := by
  ext ⟨⟨n⟩⟩ z : 5
  -- Evaluate the pairing before applying the component formula for the contraction.
  change ((sliceModelContraction y).app _
      ((SSet.const (sliceModelVertex y)).app _ z, f.app _ z)).val =
    ((SSet.const (sliceModelVertex y)).app _ z).val
  refine (sliceModelContraction_app_val y (n := n)
    ((SSet.const (sliceModelVertex y)).app _ z, f.app _ z)).trans ?_
  rw [const_sliceModelVertex_app_val, map_map_const_zero]

/-- **The contraction forgets the part of a family which is collapsed.** For a family `G` of
simplices of `sliceModel X y` parametrized by `Z ⊗ Δ[1]`, contracting `G (z, e)` along `e`, or the
value `G (z, 0)` at the start of the path, gives the same result. -/
@[reassoc]
lemma lift_snd_sliceModelContraction {Z : SSet.{u}} (G : Z ⊗ Δ[1] ⟶ (sliceModel X y : SSet.{u})) :
    lift G (snd _ _) ≫ sliceModelContraction y =
      lift (fst _ _ ≫ ι₀ ≫ G) (snd _ _) ≫ sliceModelContraction y := by
  ext ⟨⟨n⟩⟩ ⟨z, e⟩ : 5
  -- Evaluate the products and compositions; the contraction itself is rewritten by its API.
  change ((sliceModelContraction y).app _ (G.app _ (z, e), e)).val =
    ((sliceModelContraction y).app _ (G.app _ (ι₀.app _ z), e)).val
  obtain ⟨k, rfl⟩ := stdSimplex.objMk₁_surjective e
  induction k using Fin.cases with
  | zero =>
    have he (s : (sliceModel X y : SSet.{u}) _⦋n⦌) :
        (s, stdSimplex.objMk₁.{u} (0 : Fin (n + 2))) = ι₁.app _ s := by
      refine Prod.ext (α := (sliceModel X y : SSet.{u}) _⦋n⦌) (β := Δ[1] _⦋n⦌)
        (ι₁_app_fst s).symm ?_
      apply stdSimplex.objEquiv.injective
      refine (stdSimplex.objEquiv_objMk₁_zero n).trans ?_
      exact (objEquiv_ι₁_app_snd s).symm
    have hc (s : (sliceModel X y : SSet.{u}) _⦋n⦌) :
        ((sliceModelContraction y).app _ (s, stdSimplex.objMk₁.{u} (0 : Fin (n + 2)))).val =
          X.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op y := by
      have h := congrArg (fun f ↦ (f.app (op ⦋n⦌) s).val) (ι₁_sliceModelContraction y)
      exact (congrArg (fun t ↦ ((sliceModelContraction y).app _ t).val) (he s)).trans
        (h.trans (const_sliceModelVertex_app_val y s))
    exact (hc _).trans (hc _).symm
  | succ j =>
    refine (sliceModelContraction_app_val y (n := n)
      (G.app _ (z, stdSimplex.objMk₁ _), stdSimplex.objMk₁ _)).trans
        (Eq.trans ?_ (sliceModelContraction_app_val y (n := n)
          (G.app _ (ι₀.app _ z), stdSimplex.objMk₁ _)).symm)
    rw [← stdSimplex.joinVertexCollapse_comp_joinVertex_map_minRetraction j, op_comp,
      Functor.map_comp_apply,
      Functor.map_comp_apply]
    congr 1
    have h₁ := congrArg Subtype.val (NatTrans.naturality_apply G (minRetraction j).op
      (show (Z ⊗ Δ[1] : SSet.{u}) _⦋n⦌ from (z, stdSimplex.objMk₁ j.succ)))
    have h₂ := congrArg Subtype.val (NatTrans.naturality_apply G (minRetraction j).op (ι₀.app _ z))
    refine h₁.symm.trans (Eq.trans ?_ h₂)
    congr 2
    refine Prod.ext rfl (stdSimplex.objEquiv.injective
      ((stdSimplex.minRetraction_comp_objMk₁.{u} j).trans ?_))
    refine (congrArg stdSimplex.objEquiv
      (SSet.prod_map_snd Z Δ[1] (minRetraction j).op (ι₀.app _ z))).trans ?_ |>.symm
    rw [stdSimplex.map_apply, Equiv.apply_symm_apply]
    -- Precomposition of a constant interval simplex gives the same constant simplex.
    exact congrArg (fun e : ⦋n⦌ ⟶ ⦋1⦌ ↦ minRetraction j ≫ e) (objEquiv_ι₀_app_snd z)

variable {y}

/-- The distinguished cone point projects to its defining vertex. -/
@[reassoc]
lemma const_sliceModelVertex_sliceModelπ {Z : SSet.{u}} :
    SSet.const (sliceModelVertex y) ≫ sliceModelπ X y =
      (SSet.const y : Z ⟶ X) := by
  rw [const_comp, sliceModelπ_app, sliceModelVertex_val, map_map_const_zero,
    SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id, types_id_apply]

variable (y) in
/-- The distinguished cone vertex lies over `y`. -/
lemma sliceModelπ_app_sliceModelVertex : (sliceModelπ X y).app _ (sliceModelVertex y) = y := by
  rw [sliceModelπ_app, sliceModelVertex_val, map_map_const_zero, SimplexCategory.const_eq_id,
    op_id, CategoryTheory.Functor.map_id, types_id_apply]

section map

variable {Y : SSet.{u}} (f : X ⟶ Y)

variable (y) in
/-- The map of slice cone models `sliceModel X y ⟶ sliceModel Y (f y)` induced by a map
`f : X ⟶ Y`: it sends a simplex of `X` with last vertex `y` to its image under `f`. -/
noncomputable def sliceModelMap :
    (sliceModel X y : SSet.{u}) ⟶ (sliceModel Y (f.app _ y) : SSet.{u}) :=
  Subcomplex.lift ((sliceModel X y).ι ≫ Functor.whiskerLeft joinVertex.op f) (by
    rintro m _ ⟨s, rfl⟩
    rw [mem_sliceModel_obj_iff]
    -- The last vertex of `f σ` is the image under `f` of the last vertex of `σ`.
    exact (NatTrans.naturality_apply f _ s.val).symm.trans
      (congrArg (f.app _) ((mem_sliceModel_obj_iff y _).1 s.property)))

variable (y) in
/-- The map of slice cone models is the restriction of the map induced by `f` on
`joinVertex.op ⋙ X`. -/
@[reassoc (attr := simp)]
lemma sliceModelMap_ι :
    sliceModelMap y f ≫ (sliceModel Y (f.app _ y)).ι =
      (sliceModel X y).ι ≫ Functor.whiskerLeft joinVertex.op f :=
  (rfl)

/-- The map of slice cone models sends a simplex of `X` to its image under `f`. -/
@[simp]
lemma sliceModelMap_app_val {m : SimplexCategoryᵒᵖ} (s : (sliceModel X y : SSet.{u}).obj m) :
    dsimp% ((sliceModelMap y f).app m s).val = f.app (op (joinVertex.obj m.unop)) s.val :=
  (rfl)

variable (y) in
/-- The map of slice cone models lies over `f`. -/
@[reassoc (attr := simp)]
lemma sliceModelMap_sliceModelπ :
    sliceModelMap y f ≫ sliceModelπ Y (f.app _ y) = sliceModelπ X y ≫ f := by
  ext ⟨⟨n⟩⟩ s
  dsimp only [TypeCat.Fun.toFun_apply]
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, sliceModelπ_app, sliceModelπ_app,
    sliceModelMap_app_val]
  exact (NatTrans.naturality_apply f _ s.val).symm

variable (y) in
/-- The map of slice cone models sends the identity of `y` to the identity of `f y`. -/
lemma sliceModelMap_app_sliceModelVertex :
    (sliceModelMap y f).app _ (sliceModelVertex y) = sliceModelVertex (f.app _ y) :=
  Subtype.ext ((sliceModelMap_app_val f (sliceModelVertex y)).trans
    (NatTrans.naturality_apply f (SimplexCategory.const (joinVertex.obj ⦋0⦌) ⦋0⦌ 0).op y))

variable (y) in
/-- The identity induces the identity of slice cone models. -/
@[simp]
lemma sliceModelMap_id : sliceModelMap y (𝟙 X) = 𝟙 _ :=
  (rfl)

variable (y) in
/-- The maps of slice cone models are compatible with composition. -/
@[simp]
lemma sliceModelMap_comp {Z : SSet.{u}} (g : Y ⟶ Z) :
    sliceModelMap y (f ≫ g) = sliceModelMap y f ≫ sliceModelMap (f.app _ y) g :=
  (rfl)

end map

end sliceModel

/-! ### The coslice cone model -/

section cosliceModel

variable (x)

variable (X) in
/-- The coslice cone model: the simplices of `vertexJoin.op ⋙ X` with initial vertex `x`. It is
isomorphic to the coslice `X_{x/}` (`SSet.cosliceModelIso`). -/
def cosliceModel (x : X _⦋0⦌) : Subcomplex (vertexJoin.op ⋙ X) :=
  fiber (vertexJoinEvaluation X) x

/-- Membership in the coslice model says that its distinguished vertex is `x`. -/
@[simp]
lemma mem_cosliceModel_obj_iff {m : SimplexCategoryᵒᵖ} (σ : (vertexJoin.op ⋙ X).obj m) :
    σ ∈ (cosliceModel X x).obj m ↔
      X.map (SimplexCategory.const ⦋0⦌ (vertexJoin.obj m.unop) 0).op σ = x :=
by
  obtain ⟨⟨n⟩⟩ := m
  rw [cosliceModel, mem_fiber_iff, Functor.const_obj_map]
  exact (congrArg (· = x) (vertexJoinEvaluation_app_apply (X := X) (n := n) σ)).to_iff

variable (X) in
/-- The projection `(cosliceModel X x) ⟶ X`: the restriction to the face opposite to the initial
vertex. -/
noncomputable def cosliceModelπ : (cosliceModel X x : SSet.{u}) ⟶ X :=
  (cosliceModel X x).ι ≫ vertexJoinProjection X

/-- The projection from the coslice model restricts the underlying simplex to its base face. -/
@[simp]
lemma cosliceModelπ_app {m : SimplexCategoryᵒᵖ} (s : (cosliceModel X x : SSet.{u}).obj m) :
    dsimp% (cosliceModelπ X x).app m s = X.map (SimplexCategory.δ (n := m.unop.len) 0).op s.val :=
by
  obtain ⟨⟨n⟩⟩ := m
  exact vertexJoinProjection_app_apply (n := n) s.val

/-- The `n`-simplices of the coslice `X_{x/}` are those of `cosliceModel X x`, through
`Δ[0] ⋆ Δ[n] ≅ Δ[n + 1]`. -/
private noncomputable def cosliceModelEquiv (n : ℕ) :
    (coslice (yonedaEquiv.symm x)) _⦋n⦌ ≃ (cosliceModel X x : SSet.{u}) _⦋n⦌ where
  toFun s := ⟨(yonedaEquiv ((join.coneIso n).inv ≫ (coslice.objEquiv s).val) : X _⦋n + 1⦌), by
    apply (mem_cosliceModel_obj_iff x (m := op ⦋n⦌) _).2
    -- Normalize `vertexJoin.obj ⦋n⦌` to `⦋n + 1⦌`, the codomain used by `coneIso`,
    -- so the dependent simplex argument matches Yoneda naturality.
    change X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op _ = x
    rw [yonedaEquiv_naturality, join.const_zero_comp_coneIso_inv_assoc,
      (coslice.objEquiv s).property, Equiv.apply_symm_apply]⟩
  invFun t := coslice.objEquiv.symm
      ⟨(join.coneIso n).hom ≫ yonedaEquiv.symm (t.val : X _⦋n + 1⦌),
        (join.inl_comp_coneIso_hom_assoc _).trans
          ((yonedaEquiv_symm_naturality_left (X := X) (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)
            (t.val : X _⦋n + 1⦌)).trans
              (congrArg yonedaEquiv.symm ((mem_cosliceModel_obj_iff x _).1 t.property)))⟩
  left_inv s := coslice.objEquiv.injective (Subtype.ext (by
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]))
  right_inv t := Subtype.ext (by
    simp only [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
    exact yonedaEquiv.apply_symm_apply _)

/-- The coslice `X_{x/}` is isomorphic to `cosliceModel X x`. -/
noncomputable def cosliceModelIso : coslice (yonedaEquiv.symm x) ≅ (cosliceModel X x : SSet.{u}) :=
  NatIso.ofComponents (fun m ↦ (cosliceModelEquiv x m.unop.len).toIso) (fun {m m'} f ↦ by
    obtain ⟨⟨a⟩⟩ := m
    obtain ⟨⟨b⟩⟩ := m'
    ext s : 3
    refine Subtype.ext ?_
    have key : (yonedaEquiv ((join.coneIso b).inv ≫
        (coslice.objEquiv ((coslice (yonedaEquiv.symm x)).map f s)).val) : X _⦋b + 1⦌) =
        X.map (vertexJoin.map f.unop).op
          (yonedaEquiv ((join.coneIso a).inv ≫ (coslice.objEquiv s).val)) := by
      rw [coslice.objEquiv_map_coe, yonedaEquiv_naturality]
      exact congrArg yonedaEquiv (join.vertexJoin_map_comp_coneIso_inv_assoc f.unop _).symm
    -- The subcomplex map acts by the ambient restriction map.
    exact key)

/-- The coslice isomorphism transports a simplex along `Δ[n + 1] ≅ Δ[0] ⋆ Δ[n]`. -/
@[simp]
lemma cosliceModelIso_hom_app_val {n : ℕ} (s : (coslice (yonedaEquiv.symm x)) _⦋n⦌) :
    dsimp% ((cosliceModelIso x).hom.app _ s).val =
      (yonedaEquiv ((join.coneIso n).inv ≫ (coslice.objEquiv s).val) : X _⦋n + 1⦌) :=
  (rfl)

/-- The inverse coslice isomorphism transports a cone simplex along `Δ[0] ⋆ Δ[n] ≅ Δ[n + 1]`. -/
@[simp]
lemma cosliceModelIso_inv_app_val {n : ℕ} (s : (cosliceModel X x : SSet.{u}) _⦋n⦌) :
    dsimp% (coslice.objEquiv ((cosliceModelIso x).inv.app _ s)).val =
      (join.coneIso n).hom ≫ yonedaEquiv.symm (s.val : X _⦋n + 1⦌) :=
  congrArg Subtype.val (coslice.objEquiv.apply_symm_apply _)

/-- The coslice isomorphism commutes with the projections to `X`. -/
@[reassoc (attr := simp)]
lemma cosliceModelIso_hom_cosliceModelπ :
    (cosliceModelIso x).hom ≫ cosliceModelπ X x = coslice.π _ := by
  ext ⟨⟨n⟩⟩ s
  -- State the evaluated composite in applied form.
  change (cosliceModelπ X x).app _ ((cosliceModelIso x).hom.app _ s) = (coslice.π _).app _ s
  rw [cosliceModelπ_app, cosliceModelIso_hom_app_val, coslice.π_app, yonedaEquiv_naturality]
  exact congrArg yonedaEquiv (join.δ_zero_comp_coneIso_inv_assoc _)

/-- The contraction maps the simplices with initial vertex `x` to simplices with initial
vertex `x`. -/
noncomputable def cosliceModelContraction :
    (cosliceModel X x : SSet.{u}) ⊗ Δ[1] ⟶ (cosliceModel X x : SSet.{u}) :=
  Subcomplex.lift ((cosliceModel X x).ι ▷ Δ[1] ≫ vertexJoinContraction X) (by
    rintro ⟨⟨n⟩⟩ _ ⟨⟨⟨σ, hσ⟩, e⟩, rfl⟩
    rw [mem_cosliceModel_obj_iff]
    -- Whiskering the inclusion applies it to the first coordinate; expose that pair so the
    -- contraction evaluation lemma applies without unfolding the contraction.
    change X.map (SimplexCategory.const ⦋0⦌ (vertexJoin.obj ⦋n⦌) 0).op
      ((vertexJoinContraction X).app _ (σ, e)) = x
    calc
      _ = X.map (SimplexCategory.const ⦋0⦌ (vertexJoin.obj ⦋n⦌) 0).op
          (X.map (vertexJoinCollapse (stdSimplex.objEquiv e)).op σ) :=
        congrArg _ (vertexJoinContraction_app_apply (X := X) (n := n) (σ, e))
      _ = x := by
        have h₁ := congrArg (fun g ↦ X.map (Quiver.Hom.op g) σ)
          (const_zero_comp_vertexJoinCollapse (stdSimplex.objEquiv e))
        exact (Functor.map_comp_apply X _ _ σ).symm.trans
          (h₁.trans ((mem_cosliceModel_obj_iff x σ).1 hσ)))

/-- Evaluation of the pointed cone contraction. -/
@[simp]
lemma cosliceModelContraction_app_val {n : ℕ}
    (z : ((cosliceModel X x : SSet.{u}) ⊗ Δ[1]).obj (op ⦋n⦌)) :
    dsimp% ((cosliceModelContraction x).app _ z).val =
      X.map (vertexJoinCollapse (stdSimplex.objEquiv z.2)).op z.1.val :=
  vertexJoinContraction_app_apply (X := X) (n := n) (z.1.val, z.2)

/-- The pointed cone contraction is the restriction of the join contraction. -/
@[reassoc]
lemma cosliceModelContraction_ι :
    cosliceModelContraction x ≫ (cosliceModel X x).ι =
      (cosliceModel X x).ι ▷ Δ[1] ≫ vertexJoinContraction X :=
  (rfl)

/-- The final endpoint of the pointed cone contraction. -/
@[reassoc (attr := simp)]
lemma ι₁_cosliceModelContraction : ι₁ ≫ cosliceModelContraction x = 𝟙 _ := by
  rw [← cancel_mono (cosliceModel X x).ι, Category.assoc, cosliceModelContraction_ι, ι₁_comp_assoc,
    ι₁_vertexJoinContraction, Category.comp_id, Category.id_comp]

/-- The initial vertex `x`, as the vertex of `vertexJoin.op ⋙ X` given by the identity edge of
`x`. -/
noncomputable def cosliceModelVertex : (cosliceModel X x : SSet.{u}) _⦋0⦌ :=
  ⟨X.map (SimplexCategory.const (vertexJoin.obj ⦋0⦌) ⦋0⦌ 0).op x, by
    rw [mem_cosliceModel_obj_iff, map_map_const_zero, SimplexCategory.const_eq_id,
      op_id, CategoryTheory.Functor.map_id, types_id_apply]⟩

/-- The distinguished cone vertex is the degenerate edge. -/
@[simp]
lemma cosliceModelVertex_val :
    (cosliceModelVertex x).val = X.map (SimplexCategory.const (vertexJoin.obj ⦋0⦌) ⦋0⦌ 0).op x :=
  (rfl)

/-- A constant family at the distinguished cone vertex consists of degenerate simplices. -/
lemma const_cosliceModelVertex_app_val {Z : SSet.{u}} {n : ℕ} (z : Z _⦋n⦌) :
    dsimp% ((SSet.const (cosliceModelVertex x)).app _ z).val =
      X.map (SimplexCategory.const (vertexJoin.obj ⦋n⦌) ⦋0⦌ 0).op x := by
  simp only [const_app, Subfunctor.toFunctor_map, Functor.comp_map, Functor.op_map,
    TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, cosliceModelVertex_val]
  exact map_map_const_zero X _ x

/-- The initial endpoint of the pointed cone contraction. -/
@[reassoc (attr := simp)]
lemma ι₀_cosliceModelContraction :
    ι₀ ≫ cosliceModelContraction x = SSet.const (cosliceModelVertex x) := by
  have he : (cosliceModel X x).ι ≫ vertexJoinEvaluation X =
      SSet.const (Y := (Functor.const _).obj (X _⦋0⦌)) x :=
    fiber.ι_comp (vertexJoinEvaluation X) x
  rw [← cancel_mono (cosliceModel X x).ι, Category.assoc, cosliceModelContraction_ι,
    ι₀_comp_assoc, ι₀_vertexJoinContraction, ← Category.assoc, he]
  ext ⟨⟨n⟩⟩ s
  exact (vertexJoinDegeneracy_app_apply (X := X) (n := n) x).trans
    (const_cosliceModelVertex_app_val x s).symm

/-- Contracting the constant family at the identity of `x` gives the constant family. -/
@[reassoc (attr := simp)]
lemma lift_const_cosliceModelVertex_cosliceModelContraction {Z : SSet.{u}} (f : Z ⟶ Δ[1]) :
    lift (SSet.const (cosliceModelVertex x)) f ≫ cosliceModelContraction x =
      SSet.const (cosliceModelVertex x) := by
  ext ⟨⟨n⟩⟩ z : 5
  -- Evaluate the pairing before applying the component formula for the contraction.
  change ((cosliceModelContraction x).app _
      ((SSet.const (cosliceModelVertex x)).app _ z, f.app _ z)).val =
    ((SSet.const (cosliceModelVertex x)).app _ z).val
  refine (cosliceModelContraction_app_val x (n := n)
    ((SSet.const (cosliceModelVertex x)).app _ z, f.app _ z)).trans ?_
  rw [const_cosliceModelVertex_app_val, map_map_const_zero]

/-- **The contraction forgets the part of a family which is collapsed.** For a family `G` of
simplices of `cosliceModel X x` parametrized by `Z ⊗ Δ[1]`, contracting `G (z, e)` along `e`, or the
value `G (z, 1)` at the end of the path, gives the same result. -/
@[reassoc]
lemma lift_snd_cosliceModelContraction {Z : SSet.{u}}
    (G : Z ⊗ Δ[1] ⟶ (cosliceModel X x : SSet.{u})) :
    lift G (snd _ _) ≫ cosliceModelContraction x =
      lift (fst _ _ ≫ ι₁ ≫ G) (snd _ _) ≫ cosliceModelContraction x := by
  ext ⟨⟨n⟩⟩ ⟨z, e⟩ : 5
  -- Evaluate the products and compositions; the contraction itself is rewritten by its API.
  change ((cosliceModelContraction x).app _ (G.app _ (z, e), e)).val =
    ((cosliceModelContraction x).app _ (G.app _ (ι₁.app _ z), e)).val
  obtain ⟨k, rfl⟩ := stdSimplex.objMk₁_surjective e
  induction k using Fin.lastCases with
  | last =>
    have he (s : (cosliceModel X x : SSet.{u}) _⦋n⦌) :
        (s, stdSimplex.objMk₁.{u} (Fin.last (n + 1))) = ι₀.app _ s := by
      refine Prod.ext (α := (cosliceModel X x : SSet.{u}) _⦋n⦌) (β := Δ[1] _⦋n⦌)
        (ι₀_app_fst s).symm ?_
      apply stdSimplex.objEquiv.injective
      refine (stdSimplex.objEquiv_objMk₁_last n).trans ?_
      exact (objEquiv_ι₀_app_snd s).symm
    have hc (s : (cosliceModel X x : SSet.{u}) _⦋n⦌) :
        ((cosliceModelContraction x).app _ (s, stdSimplex.objMk₁.{u} (Fin.last (n + 1)))).val =
          X.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op x := by
      have h := congrArg (fun f ↦ (f.app (op ⦋n⦌) s).val) (ι₀_cosliceModelContraction x)
      exact (congrArg (fun t ↦ ((cosliceModelContraction x).app _ t).val) (he s)).trans
        (h.trans (const_cosliceModelVertex_app_val x s))
    exact (hc _).trans (hc _).symm
  | cast j =>
    refine (cosliceModelContraction_app_val x (n := n)
      (G.app _ (z, stdSimplex.objMk₁ _), stdSimplex.objMk₁ _)).trans
        (Eq.trans ?_ (cosliceModelContraction_app_val x (n := n)
          (G.app _ (ι₁.app _ z), stdSimplex.objMk₁ _)).symm)
    rw [← stdSimplex.vertexJoinCollapse_comp_vertexJoin_map_maxRetraction j, op_comp,
      Functor.map_comp_apply,
      Functor.map_comp_apply]
    congr 1
    have h₁ := congrArg Subtype.val (NatTrans.naturality_apply G (maxRetraction j).op
      (show (Z ⊗ Δ[1] : SSet.{u}) _⦋n⦌ from (z, stdSimplex.objMk₁ j.castSucc)))
    have h₂ := congrArg Subtype.val (NatTrans.naturality_apply G (maxRetraction j).op (ι₁.app _ z))
    refine h₁.symm.trans (Eq.trans ?_ h₂)
    congr 2
    refine Prod.ext rfl (stdSimplex.objEquiv.injective
      ((stdSimplex.maxRetraction_comp_objMk₁.{u} j).trans ?_))
    refine (congrArg stdSimplex.objEquiv
      (SSet.prod_map_snd Z Δ[1] (maxRetraction j).op (ι₁.app _ z))).trans ?_ |>.symm
    rw [stdSimplex.map_apply, Equiv.apply_symm_apply]
    -- Precomposition of a constant interval simplex gives the same constant simplex.
    exact congrArg (fun e : ⦋n⦌ ⟶ ⦋1⦌ ↦ maxRetraction j ≫ e) (objEquiv_ι₁_app_snd z)

variable {x}

/-- The distinguished cone point projects to its defining vertex. -/
@[reassoc]
lemma const_cosliceModelVertex_cosliceModelπ {Z : SSet.{u}} :
    SSet.const (cosliceModelVertex x) ≫ cosliceModelπ X x =
      (SSet.const x : Z ⟶ X) := by
  rw [const_comp, cosliceModelπ_app, cosliceModelVertex_val]
  congr 1
  exact (map_map_const_zero X (SimplexCategory.δ (n := 0) 0) x).trans (by simp)

/-- The vertex in the cone model of the coslice corresponding to the identity of `s`
lies over `s`. -/
@[simp]
lemma cosliceModelπ_app_cosliceModelVertex (s : X _⦋0⦌) :
    dsimp% (cosliceModelπ X s).app _ (cosliceModelVertex s) = s := by
  rw [← yonedaEquiv_const (cosliceModelVertex s), ← yonedaEquiv_comp,
    const_cosliceModelVertex_cosliceModelπ, yonedaEquiv_const]

end cosliceModel

end SSet
