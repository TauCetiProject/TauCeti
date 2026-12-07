/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
public import TauCeti.AlgebraicTopology.SimplexCategory.JoinVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Discrete
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Contraction
public import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Right mapping spaces of simplicial sets

For vertices `x` and `y` of a simplicial set `X`, the right mapping space `Hom^R_X(x, y)` is the
simplicial set whose `n`-simplices are the `(n + 1)`-simplices of `X` with last vertex `y` whose
face spanned by the first `n + 1` vertices is the constant simplex at `x`. Its vertices are the
edges from `x` to `y`. It is the fibre over `x` of the projection `X_{/y} ⟶ X` from the slice over
`y` (`SSet.rightMappingSpace.sliceFiberIso`, through `Δ[n] ⋆ Δ[0] ≅ Δ[n + 1]`), and it models the
space of maps from `x` to `y` when `X` is a quasicategory.

We realise it as a subcomplex of `SimplexCategory.joinVertex.op ⋙ X`, the simplicial set whose
`n`-simplices are the `(n + 1)`-simplices of `X`, with simplicial operators acting on the first
`n + 1` vertices and fixing the last one. Here `SimplexCategory.joinVertex` is the join
`- ⋆ ⦋0⦌` with a final vertex, the restriction to `SimplexCategory` of the join of
`AugmentedSimplexCategory` (see `TauCeti.AlgebraicTopology.SimplexCategory.JoinVertex`).

If `X` is a quasicategory, every horn `Λ[n + 1, i]` in `Hom^R_X(x, y)` has a filler: for `0 < i`
it becomes an inner horn `Λ[n + 2, i]` in `X` whose last face is the constant simplex at `x`, and
for `i = 0` (`n ≥ 1`) its initial edge `0 ⟶ 1` in `X` lies in that constant face and is therefore
degenerate, hence an equivalence, so Joyal's special outer horn theorem fills it. Thus
`Hom^R_X(x, y)` is a Kan complex (`SSet.rightMappingSpace.kanComplex`, HTT Proposition 1.2.2.3).

If `X` is strict Segal, for instance the nerve of a category, then every simplex of
`Hom^R_X(x, y)` is totally degenerate: its spine consists of degenerate edges at `x` followed by
a single edge to `y`. Hence `Hom^R_X(x, y)` is the discrete simplicial set on the edges from `x`
to `y`.

An edge of `Hom^R_X(x, y)` from `s₀` to `s₁` is a `2`-simplex of `X` exhibiting `s₀` as a
composite of the identity of `x` and `s₁`. When `X` is a quasicategory, such a `2`-simplex exists
exactly when `s₀` and `s₁` have the same class in the homotopy category of `X`, so the connected
components of `Hom^R_X(x, y)` are the morphisms from `x` to `y` in the homotopy category.

A map of simplicial sets `f : X ⟶ Y` induces maps `Hom^R_X(x, y) ⟶ Hom^R_Y(f x, f y)`, which are
the maps on mapping spaces whose invertibility up to weak equivalence makes `f` fully faithful.
On connected components they are the action of `f` on the homotopy categories. The projections
of a product identify the right mapping spaces of `X ⊗ Y` with the products of those of `X` and
`Y`, and right mapping spaces commute with universe lifts (`SSet.rightMappingSpace.uliftIso`).

For a map `p : X ⟶ S` and an edge `e : p x ⟶ p y` of `S`, the fiber over `e` of
`Hom^R_X(x, y) ⟶ Hom^R_S(p x, p y)` is the space `Hom^R_X(x, y)_e` of maps lying over `e`
(`SSet.rightMappingSpaceOver`). When `S` is strict Segal, `Hom^R_S(p x, p y)` is discrete, so a
map into `Hom^R_X(x, y)` lands in `Hom^R_X(x, y)_e` as soon as its vertices do.

## Main definitions

* `SSet.rightMappingSpace X x y`: the right mapping space `Hom^R_X(x, y)`.
* `SSet.rightMappingSpace.obj₀Equiv`: its vertices are the edges from `x` to `y`.
* `SSet.rightMappingSpace.constEdgeIso`: for a strict Segal simplicial set, `Hom^R_X(x, y)` is
  the discrete simplicial set on the edges from `x` to `y`.
* `SSet.rightMappingSpace.map x y f`: the map `Hom^R_X(x, y) ⟶ Hom^R_Y(f x, f y)` induced by
  `f : X ⟶ Y`.
* `SSet.rightMappingSpace.edgeEquiv`: the edges of `Hom^R_X(x, y)` from `s₀` to `s₁` are the
  `2`-simplices of `X` exhibiting `s₀` as a composite of the identity of `x` and `s₁`.
* `SSet.rightMappingSpace.π₀Equiv x y`: for a quasicategory `X`, the connected components of
  `Hom^R_X(x, y)` are the morphisms from `x` to `y` in the homotopy category of `X`.
* `SSet.rightMappingSpace.prodIso`: the isomorphism
  `Hom^R_{X ⊗ Y}((x₀, y₀), (x₁, y₁)) ≅ Hom^R_X(x₀, x₁) ⊗ Hom^R_Y(y₀, y₁)`.
* `SSet.sliceModel X y`: the slice cone model, the subcomplex of `joinVertex.op ⋙ X` of the
  simplices with last vertex `y`.
* `SSet.sliceModelπ X y`: its projection to `X`, restricting to the face opposite to the last
  vertex.
* `SSet.sliceModelIso y`: the isomorphism of the slice `X_{/y}` with `SSet.sliceModel X y`.
* `SSet.sliceModelVertex y`: the vertex of `SSet.sliceModel X y` given by the identity edge of `y`.
* `SSet.sliceModelContraction y`: the contraction of `SSet.sliceModel X y` onto that vertex.
* `SSet.rightMappingSpace.toSliceModel x y`: the inclusion of `Hom^R_X(x, y)` into the slice model.
* `SSet.rightMappingSpace.sliceModelFiberIso x y`: `Hom^R_X(x, y)` is the fibre over `x` of
  `SSet.sliceModelπ X y`.
* `SSet.rightMappingSpace.sliceFiberIso x y`: `Hom^R_X(x, y)` is the fibre over `x` of the
  projection `X_{/y} ⟶ X` from the slice over `y`.
* `SSet.rightMappingSpace.uliftIso`: the isomorphism
  `Hom^R_{ulift X}(↑x, ↑y) ≅ ulift Hom^R_X(x, y)`.
* `SSet.rightMappingSpaceOver p e`: the space `Hom^R_X(x, y)_e` of maps lying over the edge `e`
  of the base of `p`, and `SSet.rightMappingSpaceOver.map`, the map of these spaces induced by a
  map over the base.

## Main results

* `SSet.mem_rightMappingSpace_iff`: the description of the simplices of `Hom^R_X(x, y)` (at an
  arbitrary object of the simplex category, `SSet.mem_rightMappingSpace_obj_iff`), and
  `SSet.rightMappingSpace.coe_δ`, `SSet.rightMappingSpace.coe_σ`: their faces and degeneracies
  are those in `X` avoiding, respectively fixing, the last vertex.
* `SSet.rightMappingSpace.π₀_mk_eq_of_compStruct`: a `2`-simplex exhibiting `g` as `id x ≫ f`
  joins the vertices `f` and `g` of `Hom^R_X(x, y)` by an edge.
* `SSet.rightMappingSpace.hornFilling`: if `X` is a quasicategory, all horns `Λ[n + 1, i]` in
  `Hom^R_X(x, y)` have fillers.
* `SSet.rightMappingSpace.kanComplex`: the right mapping spaces of a quasicategory are Kan
  complexes.
* `SSet.rightMappingSpace.hom_ext_of_isStrictSegal`: maps into a right mapping space of a strict
  Segal simplicial set are determined by their values on vertices.
* `SSet.rightMappingSpaceOver.range_le_iff`: over a strict Segal base, a map lands in
  `Hom^R_X(x, y)_e` exactly when its vertices do.
* `SSet.rightMappingSpace.isIso_map_iff_bijective`: for strict Segal simplicial sets, `f` induces
  an isomorphism of right mapping spaces exactly when it is bijective on edges.
* `SSet.rightMappingSpace.isIso_map_ι`: a subcomplex containing all simplices of a right mapping
  space has the same right mapping space.
* `SSet.rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι`: the inclusion of a full enhanced
  subcategory induces isomorphisms on right mapping spaces.
* `SSet.rightMappingSpace.π₀Equiv_mapπ₀_map`: under `π₀Equiv`, the map induced by `f` on
  connected components of right mapping spaces is the action of `mapHomotopyCategory f` on
  morphisms.
* `SSet.sliceModelIso_hom_sliceModelπ`: the slice isomorphism lies over `X`.
* `SSet.ι₀_sliceModelContraction`, `SSet.ι₁_sliceModelContraction`: the slice model contraction
  starts at the identity and ends at the constant map at `SSet.sliceModelVertex y`.
* `SSet.rightFibration_sliceModelπ`: for a quasicategory `X`, the projection of the slice model is
  a right fibration.
* `SSet.rightMappingSpace.sliceFiberIso_inv_comp_map`: under `sliceFiberIso`, the map induced by
  `f` on right mapping spaces is the pushforward of cones along `f`.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.2 (the right mapping space `Hom^R_S(x, y)`) and
  Proposition 1.2.2.3.
-/

public section

open CategoryTheory Opposite Simplicial

universe u v

namespace SSet

open SimplexCategory

variable (X : SSet.{u})

/-- The right mapping space `Hom^R_X(x, y)` between vertices `x` and `y` of a simplicial set `X`.
It is the subcomplex of `joinVertex.op ⋙ X` whose `n`-simplices are the `(n + 1)`-simplices of
`X` with last vertex `y` whose face opposite to the last vertex is the constant simplex at `x`.
Equivalently, it is the fibre over `x` of the projection to `X` of the slice `X_{/y}`. -/
def rightMappingSpace (x y : X _⦋0⦌) : Subcomplex (joinVertex.op ⋙ X) where
  obj m := {σ | X.map (joinVertexInl m.unop).op σ =
      X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op x ∧ X.map (joinVertexInr m.unop).op σ = y}
  map {m m'} f σ hσ := by
    -- `f` acts on `joinVertex.op ⋙ X` as `joinVertex.map f.unop` acts on `X`.
    refine ⟨?_, ?_⟩
    · have h := congrArg (fun g ↦ X.map g.op σ) (joinVertexInl_comp_joinVertex_map f.unop)
      simp only [op_comp, Functor.map_comp_apply, hσ.1, map_map_const_zero] at h
      exact h
    · have h := congrArg (fun g ↦ X.map g.op σ) (joinVertexInr_comp_joinVertex_map f.unop)
      simp only [op_comp, Functor.map_comp_apply, hσ.2] at h
      exact h

variable {X} {x y : X _⦋0⦌}

/-- An `(n + 1)`-simplex of `X` is an `n`-simplex of `Hom^R_X(x, y)` exactly when its face
opposite to the last vertex is the constant simplex at `x` and its last vertex is `y`. -/
theorem mem_rightMappingSpace_iff {n : ℕ} (σ : X _⦋n + 1⦌) :
    σ ∈ (X.rightMappingSpace x y).obj (op ⦋n⦌) ↔
      X.δ (Fin.last (n + 1)) σ = X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x ∧
        X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op σ = y := by
  simp only [rightMappingSpace, unop_op, joinVertexInl_mk, joinVertexInr_mk, SimplicialObject.δ]
  -- `σ` is an element of `(joinVertex.op ⋙ X) _⦋n⦌` only through the definitional equality of
  -- this type with `X _⦋n + 1⦌`, so `Set.mem_ofPred_eq` cannot be rewritten across the membership
  -- (its `Membership` instance does not typecheck at `X _⦋n + 1⦌`); membership in the unfolded
  -- set-builder set is the defining predicate, closed by `Iff.rfl`.
  exact Iff.rfl

/-- A simplex of `X` at `joinVertex.obj m` is an `m`-simplex of `Hom^R_X(x, y)` exactly when its
restriction along `m ⟶ m ⋆ ⦋0⦌` is the constant simplex at `x` and its final vertex is `y`. This
is the defining condition, for an arbitrary object `m` of the simplex category. -/
theorem mem_rightMappingSpace_obj_iff {m : SimplexCategory} (σ : X.obj (op (joinVertex.obj m))) :
    σ ∈ (X.rightMappingSpace x y).obj (op m) ↔
      X.map (joinVertexInl m).op σ = X.map (SimplexCategory.const m ⦋0⦌ 0).op x ∧
        X.map (joinVertexInr m).op σ = y :=
  Iff.rfl

namespace rightMappingSpace

/-- The vertices of the right mapping space `Hom^R_X(x, y)` are the edges from `x` to `y`. -/
def obj₀Equiv : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌ ≃ Edge x y where
  toFun σ := Edge.mk (σ.val : X _⦋1⦌)
    (by simpa [const_eq_id] using ((mem_rightMappingSpace_iff (n := 0) _).1 σ.property).1)
    (by
      simpa [SimplicialObject.δ, SimplexCategory.δ_zero_eq_const] using
        ((mem_rightMappingSpace_iff (n := 0) _).1 σ.property).2)
  invFun e := ⟨e.edge, (mem_rightMappingSpace_iff (n := 0) _).2
    ⟨by simp [const_eq_id],
      by simpa [SimplicialObject.δ, SimplexCategory.δ_zero_eq_const] using e.tgt_eq⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The edge attached to a vertex of `Hom^R_X(x, y)` is that vertex, as a `1`-simplex of `X`. -/
theorem obj₀Equiv_apply_edge (σ : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌) :
    (obj₀Equiv σ).edge = σ.val :=
  (rfl)

/-- The vertex of `Hom^R_X(x, y)` attached to an edge is that edge, as a `1`-simplex of `X`. -/
theorem obj₀Equiv_symm_apply_coe (e : Edge x y) :
    (obj₀Equiv.symm e).val = e.edge :=
  (rfl)

/-- The `j`-th face of an `(n + 1)`-simplex of `Hom^R_X(x, y)` is the `j`-th face of the
corresponding `(n + 2)`-simplex of `X`. -/
theorem coe_δ {n : ℕ} (j : Fin (n + 2)) (s : (X.rightMappingSpace x y : SSet.{u}) _⦋n + 1⦌) :
    (SimplicialObject.δ (X.rightMappingSpace x y : SSet.{u}) j s).val =
      X.δ j.castSucc (s.val : X _⦋n + 2⦌) :=
  (ConcreteCategory.congr_hom (X.joinVertex_op_comp_δ j) s.val :)

/-- The `j`-th degeneracy of an `n`-simplex of `Hom^R_X(x, y)` is the `j`-th degeneracy of the
corresponding `(n + 1)`-simplex of `X`. -/
theorem coe_σ {n : ℕ} (j : Fin (n + 1)) (s : (X.rightMappingSpace x y : SSet.{u}) _⦋n⦌) :
    (SimplicialObject.σ (X.rightMappingSpace x y : SSet.{u}) j s).val =
      X.σ j.castSucc (s.val : X _⦋n + 1⦌) :=
  (ConcreteCategory.congr_hom (X.joinVertex_op_comp_σ j) s.val :)

/-- The first `n + 1` vertices of an `n`-simplex of `Hom^R_X(x, y)`, an `(n + 1)`-simplex of `X`,
are `x`. -/
theorem map_const_castSucc {n : ℕ} (s : (X.rightMappingSpace x y : SSet.{u}) _⦋n⦌)
    (j : Fin (n + 1)) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ j.castSucc).op (s.val : X _⦋n + 1⦌) = x :=
  map_const_castSucc_of_δ_last ((mem_rightMappingSpace_iff _).1 s.property).1 j

/-- The last vertex of an `n`-simplex of `Hom^R_X(x, y)`, an `(n + 1)`-simplex of `X`, is `y`. -/
theorem map_const_last {n : ℕ} (s : (X.rightMappingSpace x y : SSet.{u}) _⦋n⦌) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op (s.val : X _⦋n + 1⦌) = y :=
  ((mem_rightMappingSpace_iff _).1 s.property).2

/-- A `2`-simplex `CompStruct (id x) f g` of `X` is an edge of `Hom^R_X(x, y)` from `g` to `f`,
so that `f` and `g` lie in the same connected component of `Hom^R_X(x, y)`. -/
theorem π₀_mk_eq_of_compStruct {f g : Edge x y} (h : Edge.CompStruct (.id x) f g) :
    π₀.mk (obj₀Equiv.symm g) = π₀.mk (obj₀Equiv.symm f) := by
  have hmem : h.simplex ∈ (X.rightMappingSpace x y).obj (op ⦋1⦌) := by
    refine (mem_rightMappingSpace_iff _).2 ⟨?_, ?_⟩
    · exact h.d₂.trans (by
        rw [Edge.id_edge, SimplicialObject.σ,
          SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)])
    · exact h.map_const_two_simplex
  let s : (X.rightMappingSpace x y : SSet.{u}) _⦋1⦌ := ⟨h.simplex, hmem⟩
  have h₁ : obj₀Equiv.symm g = (X.rightMappingSpace x y : SSet.{u}).δ 1 s :=
    obj₀Equiv.symm_apply_eq.2 (Edge.ext
      (((obj₀Equiv_apply_edge _).trans ((coe_δ 1 s).trans h.d₁)).symm))
  have h₀ : obj₀Equiv.symm f = (X.rightMappingSpace x y : SSet.{u}).δ 0 s :=
    obj₀Equiv.symm_apply_eq.2 (Edge.ext
      (((obj₀Equiv_apply_edge _).trans ((coe_δ 0 s).trans h.d₀)).symm))
  rw [h₁, h₀]
  exact π₀.sound (Edge.mk' s)

/-! ### Horn filling -/

variable {n : ℕ} {i : Fin (n + 2)}

/-- The `j`-th face of a horn in `Hom^R_X(x, y)`, as a simplex of `joinVertex.op ⋙ X`. -/
private def hornFace
    (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ (X.rightMappingSpace x y : SSet.{u}))
    (j : Fin (n + 2)) (hj : j ≠ i) : (joinVertex.op ⋙ X) _⦋n⦌ :=
  (σ₀.app _ (horn.face i j hj)).val

private theorem hornFace_mem
    (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ (X.rightMappingSpace x y : SSet.{u}))
    (j : Fin (n + 2)) (hj : j ≠ i) :
    hornFace σ₀ j hj ∈ (X.rightMappingSpace x y).obj (op ⦋n⦌) :=
  (σ₀.app _ (horn.face i j hj)).property

/-- The faces of a horn in `Hom^R_X(x, y)` satisfy the compatibility of faces of a horn. -/
private theorem hornFace_δ {m : ℕ} {i : Fin (m + 3)}
    (σ₀ : (Λ[m + 2, i] : SSet.{u}) ⟶ (X.rightMappingSpace x y : SSet.{u}))
    (j k : Fin (m + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) :
    SimplicialObject.δ (joinVertex.op ⋙ X) (k.pred (Fin.ne_zero_of_lt hjk))
        (hornFace σ₀ j hj) =
      SimplicialObject.δ (joinVertex.op ⋙ X) (j.castPred (Fin.ne_last_of_lt hjk))
        (hornFace σ₀ k hk) := by
  have h := congrArg yonedaEquiv
    ((horn.IsCompatible.of_hom (σ₀ ≫ Subcomplex.ι _)).δ_pred_comp j k hj hk hjk)
  -- Evaluate each side at the faces of `Δ[m + 1]`, then restrict `σ₀` along `horn.ι` by evaluating
  -- it at the corresponding face of the horn.
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp,
    yonedaEquiv_comp, horn.yonedaEquiv_ι, horn.yonedaEquiv_ι] at h
  exact h

/-- The faces of the horn in `X` attached to a horn in `Hom^R_X(x, y)`: the faces of the given
horn, and the constant simplex at `x` as the face opposite to the last vertex. -/
private def liftFace
    (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ (X.rightMappingSpace x y : SSet.{u}))
    (k : Fin (n + 3)) (hk : k ≠ i.castSucc) : X _⦋n + 1⦌ :=
  if h : k = Fin.last _ then X.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op x
  else hornFace σ₀ (k.castPred h) (fun h' ↦ hk (by rw [← h', Fin.castSucc_castPred]))

private theorem liftFace_last
    (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ (X.rightMappingSpace x y : SSet.{u}))
    (hk : Fin.last (n + 2) ≠ i.castSucc) :
    liftFace σ₀ (Fin.last _) hk = X.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op x := by
  simp [liftFace]

private theorem liftFace_castSucc
    (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ (X.rightMappingSpace x y : SSet.{u}))
    (j : Fin (n + 2)) (hj : j ≠ i) (hk : j.castSucc ≠ i.castSucc) :
    liftFace σ₀ j.castSucc hk = hornFace σ₀ j hj := by
  simp only [liftFace, Fin.castSucc_ne_last, ↓reduceDIte]
  rfl

/-- The faces `liftFace σ₀` glue to an inner horn `Λ[n + 2, i.castSucc]` in `X`. -/
private theorem isCompatible_liftFace
    (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ (X.rightMappingSpace x y : SSet.{u})) :
    horn.IsCompatible (i := i.castSucc) (fun k hk ↦ yonedaEquiv.symm (liftFace σ₀ k hk)) := by
  rw [horn.isCompatible_iff]
  intro j k hj hk hjk
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
  congr 1
  obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
  have hj' : j ≠ i := fun h ↦ hj (h ▸ rfl)
  rw [liftFace_castSucc σ₀ j hj']
  cases k using Fin.lastCases with
  | last =>
    -- The face of `σ₀` opposite to its last vertex is constant at `x`, as is any face of the
    -- constant simplex.
    rw [liftFace_last, Fin.pred_last,
      ((mem_rightMappingSpace_iff _).1 (hornFace_mem σ₀ j hj')).1, SimplicialObject.δ,
      map_map_const_zero]
  | cast k =>
    have hk' : k ≠ i := fun h ↦ hk (h ▸ rfl)
    rw [liftFace_castSucc σ₀ k hk']
    obtain _ | m := n
    · exfalso
      rw [Fin.castSucc_lt_castSucc_iff] at hjk
      omega
    · have h := (ConcreteCategory.congr_hom (X.joinVertex_op_comp_δ _) _).symm.trans
        ((hornFace_δ σ₀ j k hj' hk' (Fin.castSucc_lt_castSucc_iff.1 hjk)).trans
          (ConcreteCategory.congr_hom (X.joinVertex_op_comp_δ _) _))
      -- The indices agree definitionally: `(k.pred _).castSucc = k.castSucc.pred _` and
      -- `(j.castSucc.castPred _).castSucc = j.castSucc`.
      exact h

/-- Any filler in `X` of the horn `(isCompatible_liftFace σ₀).desc` attached to `σ₀` lies in
`Hom^R_X(x, y)` and extends `σ₀`. -/
private theorem exists_hornFiller_of_desc_eq
    (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ (X.rightMappingSpace x y : SSet.{u}))
    {τ : Δ[n + 2] ⟶ X} (hτ : (isCompatible_liftFace σ₀).desc = Λ[n + 2, i.castSucc].ι ≫ τ) :
    ∃ σ : Δ[n + 1] ⟶ (X.rightMappingSpace x y : SSet.{u}), σ₀ = Λ[n + 1, i].ι ≫ σ := by
  set t : X _⦋n + 2⦌ := yonedaEquiv τ
  have hface (k : Fin (n + 3)) (hk : k ≠ i.castSucc) :
      X.δ k t = liftFace σ₀ k hk :=
    ((isCompatible_liftFace σ₀).δ_yonedaEquiv_of_desc_eq hτ k hk).trans
      (yonedaEquiv.apply_symm_apply _)
  -- Pick any vertex `j₀ ≠ i` of `Δ[n + 1]`; the last vertex of `t` agrees with that of `δ j₀ t`.
  let j₀ : Fin (n + 2) := if i = 0 then 1 else 0
  have hj₀ : j₀ ≠ i := by
    dsimp [j₀]
    split_ifs with h
    · exact h ▸ one_ne_zero
    · exact Ne.symm h
  have hmem : t ∈ (X.rightMappingSpace x y).obj (op ⦋n + 1⦌) := by
    refine (mem_rightMappingSpace_iff _).2 ⟨?_, ?_⟩
    · rw [hface _ (Fin.castSucc_lt_last i).ne', liftFace_last]
    · have hj₀' : j₀.castSucc ≠ i.castSucc := fun h ↦ hj₀ (Fin.castSucc_injective _ h)
      have h := ((mem_rightMappingSpace_iff _).1 (hornFace_mem σ₀ j₀ hj₀)).2
      rw [← liftFace_castSucc σ₀ j₀ hj₀ hj₀', ← hface _ hj₀', SimplicialObject.δ,
        ← Functor.map_comp_apply, ← op_comp] at h
      rw [← joinVertexInr_mk] at h ⊢
      exact (congrArg (fun g ↦ X.map g.op t) (joinVertexInr_comp_δ_castSucc j₀)).symm.trans h
  let s : (X.rightMappingSpace x y : SSet.{u}) _⦋n + 1⦌ := ⟨t, hmem⟩
  refine ⟨yonedaEquiv.symm s, horn.hom_ext _ _ fun j hj ↦ Subtype.ext ?_⟩
  have hR : (Λ[n + 1, i].ι ≫ yonedaEquiv.symm s).app _ (horn.face i j hj) =
      SimplicialObject.δ (X.rightMappingSpace x y : SSet.{u}) j s := by
    -- Evaluating at the `j`-th face is restricting along `horn.ι`, i.e. along `stdSimplex.δ j`.
    rw [← horn.yonedaEquiv_ι, ← yonedaEquiv_comp, horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
  rw [hR, coe_δ, hface _ fun h ↦ hj (Fin.castSucc_injective _ h), liftFace_castSucc σ₀ j hj]
  rfl

/-- If `X` is a quasicategory, every outer horn `Λ[m + 2, 0]` in `Hom^R_X(x, y)` can be filled:
the attached outer horn `Λ[m + 3, 0]` in `X` has degenerate initial edge `0 ⟶ 1` at `x`, hence an
equivalence, so Joyal's special outer horn theorem fills it. -/
private theorem hornFilling_zero [X.Quasicategory] {m : ℕ}
    (σ₀ : (Λ[m + 2, 0] : SSet.{u}) ⟶ (X.rightMappingSpace x y : SSet.{u})) :
    ∃ σ : Δ[m + 2] ⟶ (X.rightMappingSpace x y : SSet.{u}), σ₀ = Λ[m + 2, 0].ι ≫ σ := by
  have hlast : Fin.last (m + 3) ≠ (0 : Fin (m + 3)).castSucc :=
    (Fin.castSucc_lt_last (0 : Fin (m + 3))).ne'
  have he : (Edge.mk' ((isCompatible_liftFace σ₀).desc.app _
      (horn.edge (m + 3) ((0 : Fin (m + 3)).castSucc) 0 1 (Fin.zero_le _)
        (by simp)))).IsEquivalence := by
    have hedge : horn.edge.{u} (m + 3) ((0 : Fin (m + 3)).castSucc) 0 1 (Fin.zero_le _) (by simp) =
        (horn.ι ((0 : Fin (m + 3)).castSucc) (Fin.last (m + 3)) hlast).app _
          (stdSimplex.edge (m + 2) 0 1 (Fin.zero_le _)) := by
      refine (horn.ι_app_edge ((0 : Fin (m + 3)).castSucc) (Fin.last (m + 3)) hlast 0 1
        (Fin.zero_le _)).symm.trans ?_
      apply Subtype.ext
      refine stdSimplex.ext _ _ fun r ↦ Fin.ext ?_
      fin_cases r <;> simp [stdSimplex.edge]
    rw [hedge, (isCompatible_liftFace σ₀).desc_app_ι_app, liftFace_last,
      ← stdSimplex.objEquiv.symm_apply_apply (stdSimplex.edge (m + 2) 0 1 (Fin.zero_le _)),
      yonedaEquiv_symm_app_objEquiv_symm, map_map_const_zero]
    exact Edge.isEquivalence_mk'_map_of_eq _ _ rfl
  obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling_zero (isCompatible_liftFace σ₀).desc he
  exact exists_hornFiller_of_desc_eq σ₀ hτ

/-- If `X` is a quasicategory, every horn `Λ[n + 1, i]` in the right mapping space `Hom^R_X(x, y)`
can be filled. -/
theorem hornFilling [X.Quasicategory]
    (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ (X.rightMappingSpace x y : SSet.{u})) :
    ∃ σ : Δ[n + 1] ⟶ (X.rightMappingSpace x y : SSet.{u}), σ₀ = Λ[n + 1, i].ι ≫ σ := by
  by_cases hi : i = 0
  · subst hi
    obtain _ | m := n
    · exact horn.exists_extension_one 0 σ₀
    · exact hornFilling_zero σ₀
  -- Fill the inner horn of `X` whose faces are those of `σ₀` and the constant simplex at `x`.
  obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling
    (Fin.castSucc_pos_iff.2 (Fin.pos_iff_ne_zero.2 hi)) (Fin.castSucc_lt_last i)
    (isCompatible_liftFace σ₀).desc
  exact exists_hornFiller_of_desc_eq σ₀ hτ

/-- **The right mapping spaces of a quasicategory are Kan complexes**
(HTT Proposition 1.2.2.3). -/
instance kanComplex [X.Quasicategory] :
    (X.rightMappingSpace x y : SSet.{u}).KanComplex :=
  kanComplex_of_hornFilling _ fun _ _ ↦ hornFilling

/-! ### Strict Segal simplicial sets -/

section IsStrictSegal

/-- In the right mapping space of a strict Segal simplicial set, every simplex is the totally
degenerate simplex at its last vertex. -/
private theorem eq_map_const_of_isStrictSegal [X.IsStrictSegal] {n : ℕ}
    (s : (X.rightMappingSpace x y : SSet.{u}) _⦋n⦌) :
    s = (X.rightMappingSpace x y : SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
      ((X.rightMappingSpace x y : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op s) := by
  refine Subtype.ext ((map_eq_of_isStrictSegal (joinVertex.map
    (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)))
    mkOfSucc_last_comp_joinVertex_map (s.val : X _⦋n + 1⦌)
    ((mem_rightMappingSpace_iff _).1 s.property).1).symm.trans ?_)
  -- The simplicial operators of `Hom^R_X(x, y)` act on `X` through `joinVertex`.
  rw [Functor.map_comp]
  exact Functor.map_comp_apply X (joinVertex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).op
    (joinVertex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).op _

/-- Every simplex of a right mapping space of a strict Segal simplicial set, such as the nerve of a
category, is the totally degenerate simplex at a vertex. -/
theorem surjective_map_const_of_isStrictSegal [X.IsStrictSegal] (n : ℕ) :
    Function.Surjective ((X.rightMappingSpace x y : SSet.{u}).map
      (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) :=
  fun s ↦ ⟨_, (eq_map_const_of_isStrictSegal s).symm⟩

/-- The right mapping spaces of a strict Segal simplicial set, such as the nerve of a category,
are discrete: sending an edge from `x` to `y` to the totally degenerate simplices at the
corresponding vertex is an isomorphism from the discrete simplicial set on these edges. -/
instance isIso_constHomEquiv_symm [X.IsStrictSegal] :
    IsIso ((constHomEquiv (X.Edge x y)).symm (obj₀Equiv (x := x) (y := y)).symm) :=
  SSet.isIso_constHomEquiv_symm obj₀Equiv.symm.bijective surjective_map_const_of_isStrictSegal

variable (x y) in
/-- The right mapping space `Hom^R_X(x, y)` of a strict Segal simplicial set, such as the nerve of
a category, is the discrete simplicial set on the edges from `x` to `y`. -/
noncomputable def constEdgeIso [X.IsStrictSegal] :
    (Functor.const SimplexCategoryᵒᵖ).obj (X.Edge x y) ≅ (X.rightMappingSpace x y : SSet.{u}) :=
  asIso ((constHomEquiv (X.Edge x y)).symm obj₀Equiv.symm)

/-- On vertices, the discreteness isomorphism sends an edge to the corresponding vertex of
`Hom^R_X(x, y)`. -/
@[simp]
theorem constEdgeIso_hom_app_zero [X.IsStrictSegal] (e : X.Edge x y) :
    dsimp% (constEdgeIso x y).hom.app (op ⦋0⦌) e = obj₀Equiv.symm e :=
  constHomEquiv_symm_app_zero (X.Edge x y) obj₀Equiv.symm e

/-- On vertices, the inverse of the discreteness isomorphism sends a vertex of `Hom^R_X(x, y)` to
the corresponding edge. -/
@[simp]
theorem constEdgeIso_inv_app_zero [X.IsStrictSegal]
    (s : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌) :
    dsimp% (constEdgeIso x y).inv.app (op ⦋0⦌) s = obj₀Equiv s := by
  apply obj₀Equiv.symm.injective
  rw [Equiv.symm_apply_apply, ← constEdgeIso_hom_app_zero]
  simp

/-- Maps into a right mapping space `Hom^R_X(x, y)` of a strict Segal simplicial set `X`, such as
the nerve of a category, are determined by their values on vertices, since that mapping space is
discrete (`SSet.rightMappingSpace.constEdgeIso`). -/
theorem hom_ext_of_isStrictSegal [X.IsStrictSegal] {K : SSet.{u}}
    {φ ψ : K ⟶ (X.rightMappingSpace x y : SSet.{u})}
    (h : ∀ k : K _⦋0⦌, φ.app _ k = ψ.app _ k) : φ = ψ := by
  rw [← cancel_mono (rightMappingSpace.constEdgeIso x y).inv]
  refine (homConstEquiv _ K).injective (funext (π₀.rec fun k ↦ ?_))
  simp [h k]

end IsStrictSegal

/-! ### Functoriality -/

section map

variable {Y Z : SSet.{u}}

/-- A map of simplicial sets `f : X ⟶ Y` sends the simplices of `Hom^R_X(x, y)` to simplices of
`Hom^R_Y(f x, f y)`. -/
private theorem range_le_rightMappingSpace (f : X ⟶ Y) (x y : X _⦋0⦌) :
    Subcomplex.range ((X.rightMappingSpace x y).ι ≫ Functor.whiskerLeft joinVertex.op f) ≤
      Y.rightMappingSpace (f.app _ x) (f.app _ y) := by
  rintro m _ ⟨s, rfl⟩
  -- The faces of `f σ` are the images under `f` of the faces of `σ`, by naturality of `f`.
  exact ⟨(NatTrans.naturality_apply f _ s.val).symm.trans
      ((congrArg (f.app _) s.property.1).trans (NatTrans.naturality_apply f _ x)),
    (NatTrans.naturality_apply f _ s.val).symm.trans (congrArg (f.app _) s.property.2)⟩

variable (x y) in
/-- The map `Hom^R_X(x, y) ⟶ Hom^R_Y(f x, f y)` induced by a map of simplicial sets
`f : X ⟶ Y`: it sends an `n`-simplex of `Hom^R_X(x, y)`, an `(n + 1)`-simplex of `X`, to its image
under `f`. -/
def map (f : X ⟶ Y) :
    (X.rightMappingSpace x y : SSet.{u}) ⟶
      (Y.rightMappingSpace (f.app _ x) (f.app _ y) : SSet.{u}) :=
  Subcomplex.lift _ (range_le_rightMappingSpace f x y)

variable (x y) in
/-- The map induced on right mapping spaces is the restriction of the map induced by `f` on
`joinVertex.op ⋙ X`. -/
@[reassoc (attr := simp)]
theorem map_ι (f : X ⟶ Y) :
    map x y f ≫ (Y.rightMappingSpace (f.app _ x) (f.app _ y)).ι =
      (X.rightMappingSpace x y).ι ≫ Functor.whiskerLeft joinVertex.op f :=
  (rfl)

/-- The map induced on right mapping spaces sends a simplex of `X` to its image under `f`. -/
@[simp]
theorem map_app_coe (f : X ⟶ Y) {m : SimplexCategoryᵒᵖ}
    (s : (X.rightMappingSpace x y : SSet.{u}).obj m) :
    dsimp% ((map x y f).app m s).val = f.app (op (joinVertex.obj m.unop)) s.val :=
  (rfl)

variable (x y) in
/-- The identity induces the identity of right mapping spaces. -/
@[simp]
theorem map_id : map x y (𝟙 X) = 𝟙 _ :=
  (rfl)

variable (x y) in
/-- The maps induced on right mapping spaces are compatible with composition. -/
@[simp]
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map x y (f ≫ g) = map x y f ≫ map (f.app _ x) (f.app _ y) g :=
  (rfl)

/-- On vertices, the map induced on right mapping spaces is the map of edges induced by `f`. -/
@[simp]
theorem obj₀Equiv_map_app (f : X ⟶ Y) (s : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌) :
    dsimp% obj₀Equiv ((map x y f).app _ s) = (obj₀Equiv s).map f :=
  Edge.ext (rfl)

/-- Under the discreteness isomorphisms `constEdgeIso` of strict Segal simplicial sets, the map
induced by `f` on right mapping spaces is the map of discrete simplicial sets induced by the map of
edges. -/
@[reassoc]
theorem constEdgeIso_hom_comp_map [X.IsStrictSegal] [Y.IsStrictSegal] (f : X ⟶ Y) :
    (constEdgeIso x y).hom ≫ map x y f =
      (Functor.const SimplexCategoryᵒᵖ).map (↾fun e ↦ e.map f) ≫
        (constEdgeIso (f.app _ x) (f.app _ y)).hom := by
  refine (constHomEquiv _).injective (funext fun e ↦ obj₀Equiv.injective ?_)
  -- Both sides are computed on vertices by `constEdgeIso_hom_app_zero`.
  simp

/-- For strict Segal simplicial sets, such as nerves of categories, the map induced by `f` on right
mapping spaces is an isomorphism exactly when `f` induces a bijection on edges from `x` to `y`. -/
theorem isIso_map_iff_bijective [X.IsStrictSegal] [Y.IsStrictSegal] (f : X ⟶ Y) :
    IsIso (map x y f) ↔ Function.Bijective fun e : X.Edge x y ↦ e.map f := by
  rw [← isIso_comp_left_iff (constEdgeIso x y).hom, constEdgeIso_hom_comp_map,
    isIso_comp_right_iff]
  -- A map of discrete simplicial sets is an isomorphism exactly when its map of vertices is.
  refine ⟨fun _ ↦ (isIso_iff_bijective (↾fun e : X.Edge x y ↦ e.map f)).1
    (inferInstanceAs (IsIso (((Functor.const _).map _).app (op ⦋0⦌)))), fun h ↦ ?_⟩
  have := (isIso_iff_bijective (↾fun e : X.Edge x y ↦ e.map f)).2 h
  infer_instance

/-- A monomorphism induces monomorphisms of right mapping spaces. -/
instance mono_map (f : X ⟶ Y) [Mono f] : Mono (map x y f) := by
  have : Mono (Functor.whiskerLeft joinVertex.op f) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    exact (NatTrans.mono_iff_mono_app f).1 inferInstance _
  exact mono_of_mono_fac (map_ι x y f)

/-- The map induced on right mapping spaces by an isomorphism is an isomorphism. -/
instance isIso_map (f : X ⟶ Y) [IsIso f] : IsIso (map x y f) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨n⟩⟩
  rw [isIso_iff_bijective]
  refine ⟨(mono_iff_injective _).1 inferInstance, fun s ↦ ?_⟩
  -- The preimage of `s` is its image under the inverse of `f`, which lies in `Hom^R_X(x, y)`
  -- because the inverse of `f` sends `f x` and `f y` back to `x` and `y`.
  have hs : (inv f).app _ (s.val : Y _⦋n + 1⦌) ∈ (X.rightMappingSpace ((inv f).app _ (f.app _ x))
      ((inv f).app _ (f.app _ y))).obj (op ⦋n⦌) :=
    ((map (f.app _ x) (f.app _ y) (inv f)).app _ s).property
  have hx (z : X _⦋0⦌) : (inv f).app _ (f.app _ z) = z := by simp
  rw [hx, hx] at hs
  exact ⟨⟨_, hs⟩, Subtype.ext ((map_app_coe f _).trans (by simp))⟩

/-- If a subcomplex `A` of `X` contains every simplex of `Hom^R_X(x, y)`, for vertices `x` and `y`
of `A`, then the inclusion of `A` induces an isomorphism `Hom^R_A(x, y) ≅ Hom^R_X(x, y)`. -/
theorem isIso_map_ι {A : X.Subcomplex} (x y : (A : SSet.{u}) _⦋0⦌)
    (h : ∀ (n : ℕ) (s : (X.rightMappingSpace x.val y.val : SSet.{u}) _⦋n⦌),
      (s.val : X _⦋n + 1⦌) ∈ A.obj (op ⦋n + 1⦌)) :
    IsIso (map x y A.ι) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨n⟩⟩
  rw [isIso_iff_bijective]
  refine ⟨(mono_iff_injective _).1 inferInstance, fun s ↦ ?_⟩
  -- The simplex `s` of `Hom^R_X(x, y)` lies in `A`, and its faces in `A` are those in `X`.
  obtain ⟨h₁, h₂⟩ := (mem_rightMappingSpace_iff _).1 s.property
  refine ⟨⟨⟨s.val, h n s⟩, (mem_rightMappingSpace_iff _).2 ⟨Subtype.ext h₁, Subtype.ext h₂⟩⟩, ?_⟩
  exact Subtype.ext (map_app_coe A.ι _)

/-- The inclusion of a full enhanced subcategory induces an isomorphism on right mapping spaces:
every vertex of a simplex of `Hom^R_X(x, y)` is either `x` or `y`, so the whole simplex already
lies in the full enhanced subcategory. -/
instance isIso_map_fullEnhancedSubcategory_ι (P : X _⦋0⦌ → Prop)
    (x y : (X.fullEnhancedSubcategory P : SSet.{u}) _⦋0⦌) :
    IsIso (map x y (X.fullEnhancedSubcategory P).ι) :=
  isIso_map_ι x y fun n s ↦
    (mem_fullEnhancedSubcategory_obj_iff_forall_fin P (s.val : X _⦋n + 1⦌)).2 fun i ↦ by
      cases i using Fin.lastCases with
      | last =>
        rw [map_const_last s]
        exact (mem_fullEnhancedSubcategory_obj_zero_iff P y.val).1 y.property
      | cast j =>
        rw [map_const_castSucc s j]
        exact (mem_fullEnhancedSubcategory_obj_zero_iff P x.val).1 x.property

end map

/-! ### Edges and connected components -/

section π₀

/-- An edge of `Hom^R_X(x, y)` from `s₀` to `s₁`, a `2`-simplex of `X`, is the same as a
`2`-simplex exhibiting the edge `s₀` as a composite of the identity of `x` and the edge `s₁`. -/
def edgeEquiv (s₀ s₁ : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌) :
    Edge s₀ s₁ ≃ Edge.CompStruct (Edge.id x) (obj₀Equiv s₁) (obj₀Equiv s₀) where
  toFun e := Edge.CompStruct.mk (e.edge.val : X _⦋2⦌)
    (by
      -- The degeneracy `⦋1⦌ ⟶ ⦋0⦌` is the constant map.
      rw [Edge.id_edge, SimplicialObject.σ,
        Subsingleton.elim (SimplexCategory.σ 0) (SimplexCategory.const _ _ 0)]
      exact ((mem_rightMappingSpace_iff (n := 1) _).1 e.edge.property).1)
    ((coe_δ 0 e.edge).symm.trans (congrArg Subtype.val e.tgt_eq))
    ((coe_δ 1 e.edge).symm.trans (congrArg Subtype.val e.src_eq))
  invFun h := Edge.mk ⟨h.simplex, (mem_rightMappingSpace_iff (n := 1) _).2
      ⟨by
        rw [← Subsingleton.elim (SimplexCategory.σ 0) (SimplexCategory.const _ _ 0),
          ← SimplicialObject.σ, ← Edge.id_edge]
        exact h.d₂,
        h.map_const_two_simplex⟩⟩
    (Subtype.ext ((coe_δ 1 _).trans h.d₁)) (Subtype.ext ((coe_δ 0 _).trans h.d₀))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `2`-simplex attached to an edge of `Hom^R_X(x, y)` is that edge. -/
@[simp]
theorem edgeEquiv_apply_simplex {s₀ s₁ : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌}
    (e : Edge s₀ s₁) : dsimp% (edgeEquiv s₀ s₁ e).simplex = e.edge.val :=
  (rfl)

/-- The edge of `Hom^R_X(x, y)` attached to a `2`-simplex is that `2`-simplex. -/
@[simp]
theorem coe_edgeEquiv_symm_apply_edge {s₀ s₁ : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌}
    (h : Edge.CompStruct (Edge.id x) (obj₀Equiv s₁) (obj₀Equiv s₀)) :
    dsimp% ((edgeEquiv s₀ s₁).symm h).edge.val = h.simplex :=
  (rfl)

variable [X.Quasicategory]

variable (x y) in
/-- For a quasicategory `X`, the connected components of the right mapping space `Hom^R_X(x, y)`
are the morphisms from `x` to `y` in the homotopy category of `X`: a vertex of `Hom^R_X(x, y)`,
an edge from `x` to `y`, is sent to its class. -/
noncomputable def π₀Equiv :
    π₀ (X.rightMappingSpace x y : SSet.{u}) ≃ (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :=
  Equiv.ofBijective (π₀.lift (fun s ↦ HomotopyCategory.homMk (obj₀Equiv s))
      fun s₀ s₁ e ↦ ((HomotopyCategory.homMk_eq_homMk_iff _ _).2 ⟨edgeEquiv s₀ s₁ e⟩).symm)
    ⟨fun c₀ c₁ h ↦ by
      induction c₀ with | mk s₀ => ?_
      induction c₁ with | mk s₁ => ?_
      obtain ⟨h⟩ := (HomotopyCategory.homMk_eq_homMk_iff _ _).1 h
      exact (π₀.sound ((edgeEquiv s₁ s₀).symm h)).symm,
    fun φ ↦ by
      obtain ⟨e, rfl⟩ := HomotopyCategory.homMk_surjective φ
      exact ⟨π₀.mk (obj₀Equiv.symm e), by simp⟩⟩

/-- The connected component of a vertex of `Hom^R_X(x, y)` corresponds to the class of the edge
it is. -/
@[simp]
theorem π₀Equiv_mk (s : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌) :
    π₀Equiv x y (π₀.mk s) = HomotopyCategory.homMk (obj₀Equiv s) :=
  (rfl)

/-- The class of an edge corresponds to the connected component of the corresponding vertex of
`Hom^R_X(x, y)`. -/
@[simp]
theorem π₀Equiv_symm_homMk (e : Edge x y) :
    (π₀Equiv x y).symm (HomotopyCategory.homMk e) = π₀.mk (obj₀Equiv.symm e) :=
  (Equiv.symm_apply_eq _).2 (by simp)

variable {Y : SSet.{u}} [Y.Quasicategory]

/-- Under `π₀Equiv`, the map induced by `f : X ⟶ Y` on connected components of right mapping
spaces is the action of the functor of homotopy categories induced by `f`. -/
@[simp]
theorem π₀Equiv_mapπ₀_map (f : X ⟶ Y) (c : π₀ (X.rightMappingSpace x y : SSet.{u})) :
    π₀Equiv (f.app _ x) (f.app _ y) (mapπ₀ (map x y f) c) =
      (mapHomotopyCategory f).map (π₀Equiv x y c) := by
  induction c with | mk s => simp

end π₀

/-! ### Products -/

section prod

open MonoidalCategory CartesianMonoidalCategory

variable {Y : SSet.{u}} {x₀ x₁ : X _⦋0⦌} {y₀ y₁ : Y _⦋0⦌}

/-- A simplex of `joinVertex.op ⋙ (X ⊗ Y)` lies in `Hom^R_{X ⊗ Y}((x₀, y₀), (x₁, y₁))` exactly
when its two components lie in `Hom^R_X(x₀, x₁)` and `Hom^R_Y(y₀, y₁)`. -/
theorem mem_tensor_iff {m : SimplexCategoryᵒᵖ} (σ : (joinVertex.op ⋙ (X ⊗ Y)).obj m) :
    σ ∈ ((X ⊗ Y).rightMappingSpace (x₀, y₀) (x₁, y₁)).obj m ↔
      σ.1 ∈ (X.rightMappingSpace x₀ x₁).obj m ∧ σ.2 ∈ (Y.rightMappingSpace y₀ y₁).obj m :=
  -- The simplicial operators of `X ⊗ Y` act componentwise.
  (and_congr Prod.ext_iff Prod.ext_iff).trans and_and_and_comm

variable (x₀ x₁ y₀ y₁) in
/-- **Right mapping spaces of products are products**: the maps induced by the two projections
identify `Hom^R_{X ⊗ Y}((x₀, y₀), (x₁, y₁))` with `Hom^R_X(x₀, x₁) ⊗ Hom^R_Y(y₀, y₁)`. -/
noncomputable def prodIso :
    ((X ⊗ Y).rightMappingSpace (x₀, y₀) (x₁, y₁) : SSet.{u}) ≅
      (X.rightMappingSpace x₀ x₁ : SSet.{u}) ⊗ (Y.rightMappingSpace y₀ y₁ : SSet.{u}) where
  hom := lift (map (x₀, y₀) (x₁, y₁) (fst X Y)) (map (x₀, y₀) (x₁, y₁) (snd X Y))
  inv := Subcomplex.lift ((X.rightMappingSpace x₀ x₁).ι ⊗ₘ (Y.rightMappingSpace y₀ y₁).ι) (by
    rintro m _ ⟨s, rfl⟩
    exact (mem_tensor_iff _).2 ⟨s.1.property, s.2.property⟩)
  hom_inv_id := by
    ext m s
    rfl
  inv_hom_id := by
    ext m s <;> rfl

variable (x₀ x₁ y₀ y₁) in
/-- The first component of `prodIso` is the map induced by the first projection. -/
@[reassoc (attr := simp)]
theorem prodIso_hom_fst :
    (prodIso x₀ x₁ y₀ y₁).hom ≫ fst _ _ = map (x₀, y₀) (x₁, y₁) (fst X Y) :=
  lift_fst _ _

variable (x₀ x₁ y₀ y₁) in
/-- The second component of `prodIso` is the map induced by the second projection. -/
@[reassoc (attr := simp)]
theorem prodIso_hom_snd :
    (prodIso x₀ x₁ y₀ y₁).hom ≫ snd _ _ = map (x₀, y₀) (x₁, y₁) (snd X Y) :=
  lift_snd _ _

variable (x₀ x₁ y₀ y₁) in
/-- The inverse of `prodIso` pairs a simplex of `Hom^R_X(x₀, x₁)` with a simplex of
`Hom^R_Y(y₀, y₁)`. -/
@[reassoc (attr := simp)]
theorem prodIso_inv_ι :
    (prodIso x₀ x₁ y₀ y₁).inv ≫ ((X ⊗ Y).rightMappingSpace (x₀, y₀) (x₁, y₁)).ι =
      (X.rightMappingSpace x₀ x₁).ι ⊗ₘ (Y.rightMappingSpace y₀ y₁).ι :=
  (rfl)

end prod

end rightMappingSpace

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

/-- The cone projection inherits the right fibration structure of the slice. -/
instance rightFibration_sliceModelπ [X.Quasicategory] : RightFibration (sliceModelπ X y) := by
  rw [← Iso.inv_hom_id_assoc (sliceModelIso y) (sliceModelπ X y), sliceModelIso_hom_sliceModelπ]
  infer_instance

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

end sliceModel

namespace rightMappingSpace

/-! ### Right mapping spaces as fibres of slices -/

section sliceFiber

variable (x y) in
private lemma rightMappingSpace_le_sliceModel : X.rightMappingSpace x y ≤ sliceModel X y :=
  fun _ σ hσ ↦ (mem_sliceModel_obj_iff y σ).2 ((mem_rightMappingSpace_obj_iff _).1 hσ).2

variable (x y) in
/-- The inclusion of `Hom^R_X(x, y)` into `sliceModel X y`. -/
noncomputable def toSliceModel :
    (X.rightMappingSpace x y : SSet.{u}) ⟶ (sliceModel X y : SSet.{u}) :=
  Subcomplex.homOfLE (rightMappingSpace_le_sliceModel x y)

/-- Inclusion into the slice model preserves the underlying simplex. -/
@[simp]
lemma toSliceModel_app_val {m : SimplexCategoryᵒᵖ}
    (s : (X.rightMappingSpace x y : SSet.{u}).obj m) :
    dsimp% ((toSliceModel x y).app m s).val = s.val :=
  (rfl)

/-- The inclusion of a mapping space into its slice model is a monomorphism. -/
instance mono_toSliceModel : Mono (toSliceModel x y) :=
  inferInstanceAs (Mono (Subcomplex.homOfLE (rightMappingSpace_le_sliceModel x y)))

/-- The mapping space inclusion lies over its fixed endpoint. -/
@[reassoc (attr := simp)]
lemma toSliceModel_sliceModelπ : toSliceModel x y ≫ sliceModelπ X y = SSet.const x := by
  ext ⟨⟨n⟩⟩ s
  dsimp only [TypeCat.Fun.toFun_apply]
  rw [NatTrans.comp_app_apply, sliceModelπ_app]
  exact ((mem_rightMappingSpace_obj_iff _).1 s.property).1

variable (x y)

private lemma sliceModelFiber_range :
    Subcomplex.range ((fiber (sliceModelπ X y) x).ι ≫ (sliceModel X y).ι) =
      Subcomplex.range (X.rightMappingSpace x y).ι := by
  refine Eq.trans ?_ (Subfunctor.range_ι (X.rightMappingSpace x y)).symm
  ext ⟨⟨n⟩⟩ σ
  constructor
  · rintro ⟨s, rfl⟩
    have hs := (mem_fiber_iff _ _ _).1 s.property
    rw [sliceModelπ_app] at hs
    exact (mem_rightMappingSpace_obj_iff _).2 ⟨hs, (mem_sliceModel_obj_iff y _).1 s.val.property⟩
  · intro hσ
    have hσ := (mem_rightMappingSpace_obj_iff _).1 hσ
    let s : (sliceModel X y : SSet.{u}) _⦋n⦌ :=
      ⟨σ, (mem_sliceModel_obj_iff y σ).2 hσ.2⟩
    refine ⟨⟨s, (mem_fiber_iff _ _ _).2 ?_⟩, rfl⟩
    exact (sliceModelπ_app y s).trans hσ.1

/-- The fibre of the cone projection is the right mapping space. -/
noncomputable def sliceModelFiberIso :
    (fiber (sliceModelπ X y) x : SSet.{u}) ≅ (X.rightMappingSpace x y : SSet.{u}) :=
  Subcomplex.isoOfRangeEq ((fiber (sliceModelπ X y) x).ι ≫ (sliceModel X y).ι)
    (X.rightMappingSpace x y).ι (sliceModelFiber_range x y)

/-- The slice model fibre isomorphism commutes with the inclusions into the slice model. -/
@[reassoc (attr := simp)]
lemma sliceModelFiberIso_hom_toSliceModel :
    (sliceModelFiberIso x y).hom ≫ toSliceModel x y = (fiber (sliceModelπ X y) x).ι := by
  rw [← cancel_mono (sliceModel X y).ι, Category.assoc, toSliceModel,
    Subcomplex.homOfLE_ι]
  exact Subcomplex.isoOfRangeEq_hom_comp _ _ _

/-- The inverse slice model fibre isomorphism commutes with the inclusions. -/
@[reassoc (attr := simp)]
lemma sliceModelFiberIso_inv_ι :
    (sliceModelFiberIso x y).inv ≫ (fiber (sliceModelπ X y) x).ι = toSliceModel x y := by
  rw [← cancel_mono (sliceModel X y).ι, Category.assoc, toSliceModel,
    Subcomplex.homOfLE_ι]
  exact Subcomplex.isoOfRangeEq_inv_comp _ _ _

/-- **The right mapping space `Hom^R_X(x, y)` is the fibre over `x` of the projection
`X_{/y} ⟶ X`** of the slice over `y`. Through `Δ[n] ⋆ Δ[0] ≅ Δ[n + 1]`, an `n`-simplex
`Δ[n] ⋆ Δ[0] ⟶ X` of the slice is an `(n + 1)`-simplex of `X` with last vertex `y`, and it lies
over `x` exactly when its face opposite to the last vertex is constant at `x`. -/
noncomputable def sliceFiberIso :
    (fiber (slice.π (yonedaEquiv.symm y)) x : SSet.{u}) ≅ (X.rightMappingSpace x y : SSet.{u}) :=
  fiber.mapIso (sliceModelIso y) (sliceModelIso_hom_sliceModelπ _) x ≪≫ sliceModelFiberIso x y

/-- The simplex of `Hom^R_X(x, y)` attached to a simplex `Δ[n] ⋆ Δ[0] ⟶ X` of the fibre of
`X_{/y} ⟶ X` is its composite with `Δ[n + 1] ≅ Δ[n] ⋆ Δ[0]`. -/
theorem sliceFiberIso_hom_app_coe {m : SimplexCategory}
    (s : (fiber (slice.π (yonedaEquiv.symm y)) x : SSet.{u}).obj (op m)) :
    ((sliceFiberIso x y).hom.app (op m) s).val =
      (yonedaEquiv ((join.joinVertexIso m).inv ≫ (slice.objEquiv s.val).val) :
        X.obj (op (joinVertex.obj m))) :=
by
  have h : (sliceFiberIso x y).hom ≫ toSliceModel x y =
      (fiber (slice.π (yonedaEquiv.symm y)) x).ι ≫ (sliceModelIso y).hom := by
    simp only [sliceFiberIso, Iso.trans_hom, Category.assoc,
      sliceModelFiberIso_hom_toSliceModel, fiber.mapIso_hom, fiber.map_ι]
  exact (congrArg (fun f ↦ (f.app _ s).val) h).trans (sliceModelIso_hom_app_val y s.val)

/-- The simplex `Δ[n] ⋆ Δ[0] ⟶ X` of the fibre of `X_{/y} ⟶ X` attached to a simplex of
`Hom^R_X(x, y)` is its composite with `Δ[n] ⋆ Δ[0] ≅ Δ[n + 1]`. -/
theorem sliceFiberIso_inv_app_coe {m : SimplexCategory}
    (t : (X.rightMappingSpace x y : SSet.{u}).obj (op m)) :
    (slice.objEquiv ((sliceFiberIso x y).inv.app (op m) t).val).val =
      (join.joinVertexIso m).hom ≫ yonedaEquiv.symm t.val :=
by
  have h : (sliceFiberIso x y).inv ≫ (fiber (slice.π (yonedaEquiv.symm y)) x).ι =
      toSliceModel x y ≫ (sliceModelIso y).inv := by
    simp only [sliceFiberIso, Iso.trans_inv, Category.assoc,
      fiber.mapIso_inv, fiber.map_ι, sliceModelFiberIso_inv_ι_assoc]
  exact (congrArg (fun f ↦ (slice.objEquiv (f.app _ t)).val) h).trans
    (sliceModelIso_inv_app_val y ((toSliceModel x y).app _ t))

/-- Under `SSet.rightMappingSpace.sliceFiberIso`, the map `Hom^R_X(x, y) ⟶ Hom^R_Y(f x, f y)`
induced by `f : X ⟶ Y` is the pushforward of cones `X_{/y} ⟶ Y_{/f y}` along `f`. -/
theorem sliceFiberIso_inv_comp_map {Y : SSet.{u}} (f : X ⟶ Y) :
    (sliceFiberIso x y).inv ≫ (fiber (slice.π (yonedaEquiv.symm y)) x).ι ≫
        slice.map (𝟙 Δ[0]) f (by rw [Category.id_comp, yonedaEquiv_symm_comp]) =
      map x y f ≫ (sliceFiberIso (f.app _ x) (f.app _ y)).inv ≫
        (fiber (slice.π (yonedaEquiv.symm (f.app _ y))) (f.app _ x)).ι := by
  ext m s
  induction m using Opposite.rec with | op m
  apply slice.objEquiv.injective
  apply Subtype.ext
  -- Reduce componentwise composition and the fiber inclusions (subtype projections) so the
  -- cone maps are explicit arguments of `slice.objEquiv`; its computation lemmas then apply.
  change (slice.objEquiv ((slice.map (𝟙 Δ[0]) f
      (by rw [Category.id_comp, yonedaEquiv_symm_comp])).app _
        ((sliceFiberIso x y).inv.app _ s).val)).val =
    (slice.objEquiv ((sliceFiberIso _ _).inv.app _ ((map x y f).app _ s)).val).val
  rw [slice.objEquiv_map_app_coe, sliceFiberIso_inv_app_coe, sliceFiberIso_inv_app_coe,
    map_app_coe, join.map_id, Category.id_comp, Category.assoc, yonedaEquiv_symm_comp]

end sliceFiber

/-! ### Universe lifts -/

section ulift

/-- A simplex of `joinVertex.op ⋙ uliftFunctor.obj X` lies in the right mapping space between
`ULift.up x` and `ULift.up y` if and only if its lowered simplex lies in `Hom^R_X(x, y)`. -/
@[simp]
theorem mem_uliftFunctor_obj_iff {m : SimplexCategoryᵒᵖ}
    (σ : (joinVertex.op ⋙ uliftFunctor.{v, u}.obj X).obj m) :
    σ ∈ ((uliftFunctor.{v, u}.obj X).rightMappingSpace (ULift.up x) (ULift.up y)).obj m ↔
      σ.down ∈ (X.rightMappingSpace x y).obj m :=
  and_congr ULift.ext_iff ULift.ext_iff

variable (x y) in
/-- **Right mapping spaces commute with universe lifts**: the right mapping space between lifted
vertices in `uliftFunctor.obj X` is the universe lift of `Hom^R_X(x, y)`. -/
def uliftIso :
    ((uliftFunctor.{v, u}.obj X).rightMappingSpace (ULift.up x) (ULift.up y) : SSet.{max u v}) ≅
      uliftFunctor.{v, u}.obj (X.rightMappingSpace x y : SSet.{u}) where
  hom :=
    { app _ := ↾fun s ↦ ULift.up ⟨s.val.down, (mem_uliftFunctor_obj_iff s.val).1 s.property⟩
      naturality _ _ _ := rfl }
  inv :=
    { app _ := ↾fun s ↦ ⟨ULift.up s.down.val, (mem_uliftFunctor_obj_iff _).2 s.down.property⟩
      naturality _ _ _ := rfl }

/-- Lowering the image of a simplex under `uliftIso.hom` lowers the underlying simplex of `X`. -/
@[simp]
theorem uliftIso_hom_app_down_coe {m : SimplexCategoryᵒᵖ}
    (s : ((uliftFunctor.{v, u}.obj X).rightMappingSpace (ULift.up x) (ULift.up y) :
      SSet.{max u v}).obj m) :
    dsimp% (((uliftIso.{u, v} x y).hom.app m s).down :
      (X.rightMappingSpace x y : SSet.{u}).obj m).val = s.val.down :=
  (rfl)

/-- The inverse of `uliftIso` lifts the underlying simplex of `X` via `ULift.up`. -/
@[simp]
theorem uliftIso_inv_app_coe {m : SimplexCategoryᵒᵖ}
    (s : (uliftFunctor.{v, u}.obj (X.rightMappingSpace x y : SSet.{u})).obj m) :
    dsimp% (((uliftIso.{u, v} x y).inv.app m s).val :
      (joinVertex.op ⋙ uliftFunctor.{v, u}.obj X).obj m) = ULift.up s.down.val :=
  (rfl)

private theorem map_uliftFunctor_map_app_down_coe {Y : SSet.{u}} (f : X ⟶ Y)
    {m : SimplexCategoryᵒᵖ}
    (s : ((uliftFunctor.{v, u}.obj X).rightMappingSpace (ULift.up x) (ULift.up y) :
      SSet.{max u v}).obj m) :
    (((map (ULift.up x) (ULift.up y) (uliftFunctor.{v, u}.map f)).app m s).val :
      (joinVertex.op ⋙ uliftFunctor.{v, u}.obj Y).obj m).down =
      f.app (op (joinVertex.obj m.unop)) s.val.down :=
  (congrArg ULift.down (map_app_coe (uliftFunctor.{v, u}.map f) s)).trans
    (uliftFunctor_map_app_down f s.val)

variable (x y) in
/-- `uliftIso.hom` is natural in the ambient simplicial set. -/
@[reassoc]
theorem map_comp_uliftIso_hom {Y : SSet.{u}} (f : X ⟶ Y) :
    map (ULift.up x) (ULift.up y) (uliftFunctor.{v, u}.map f) ≫
        (uliftIso.{u, v} (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom =
      (uliftIso.{u, v} x y).hom ≫ uliftFunctor.{v, u}.map (map x y f) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine ULift.ext (Subtype.ext ?_)
  -- Unfold `(map ... ≫ (uliftIso ...).hom).app m` and `((uliftIso ...).hom.app m _).down.val`
  -- by defeq: `NatTrans.comp_app` does not match the LHS directly because the target vertex
  -- `(uliftFunctor.map f).app _ (ULift.up x)` only reduces to `ULift.up (f.app _ x)` at default
  -- transparency.
  change (((map (ULift.up x) (ULift.up y) (uliftFunctor.{v, u}.map f)).app m s).val).down =
    (((uliftIso.{u, v} x y).hom ≫ uliftFunctor.{v, u}.map (map x y f)).app m s).down.val
  rw [map_uliftFunctor_map_app_down_coe]
  simp only [NatTrans.comp_app, types_comp_apply, uliftFunctor_map_app_down]
  rw [map_app_coe, uliftIso_hom_app_down_coe]

variable (x y) in
/-- `uliftIso.inv` is natural in the ambient simplicial set. -/
@[reassoc]
theorem uliftIso_inv_comp_map {Y : SSet.{u}} (f : X ⟶ Y) :
    (uliftIso.{u, v} x y).inv ≫ map (ULift.up x) (ULift.up y) (uliftFunctor.{v, u}.map f) =
      uliftFunctor.{v, u}.map (map x y f) ≫
        (uliftIso.{u, v} (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).inv := by
  exact (Iso.inv_comp_eq _).2
    (((Iso.eq_comp_inv _).2 (map_comp_uliftIso_hom x y f)).trans (Category.assoc _ _ _))

end ulift

end rightMappingSpace

/-! ### Mapping spaces over an edge of the base -/

section over

variable {Y S : SSet.{u}}

/-- For a map `p : X ⟶ S`, vertices `x` and `y` of `X` and an edge `e : p x ⟶ p y` of `S`, the
space `Hom^R_X(x, y)_e` of maps from `x` to `y` lying over `e`: the fiber over `e` of the map of
right mapping spaces `Hom^R_X(x, y) ⟶ Hom^R_S(p x, p y)` induced by `p`. -/
def rightMappingSpaceOver (p : X ⟶ S) {x y : X _⦋0⦌} (e : Edge (p.app _ x) (p.app _ y)) :
    (X.rightMappingSpace x y : SSet.{u}).Subcomplex :=
  fiber (rightMappingSpace.map x y p) (rightMappingSpace.obj₀Equiv.symm e)

/-- `Hom^R_X(x, y)_e` is the fiber over `e` of the map of right mapping spaces induced by `p`. -/
theorem rightMappingSpaceOver_eq_fiber (p : X ⟶ S) {x y : X _⦋0⦌}
    (e : Edge (p.app _ x) (p.app _ y)) :
    rightMappingSpaceOver p e =
      fiber (rightMappingSpace.map x y p) (rightMappingSpace.obj₀Equiv.symm e) :=
  (rfl)

namespace rightMappingSpaceOver

variable {p : X ⟶ S}

/-- Along an isomorphism `p`, the spaces of maps lying over an edge are points. -/
noncomputable def isTerminalOfIsIso (p : X ⟶ S) [IsIso p] {x y : X _⦋0⦌}
    (e : Edge (p.app _ x) (p.app _ y)) :
    Limits.IsTerminal (rightMappingSpaceOver p e : SSet.{u}) :=
  fiber.isTerminalOfIsIso _ _

/-- A vertex of `Hom^R_X(x, y)` lies over `e` exactly when `p` sends the corresponding edge
to `e`. -/
lemma mem_obj₀_iff (e : Edge (p.app _ x) (p.app _ y))
    (s : (X.rightMappingSpace x y : SSet.{u}) _⦋0⦌) :
    s ∈ (rightMappingSpaceOver p e).obj (op ⦋0⦌) ↔ (rightMappingSpace.obj₀Equiv s).map p = e := by
  rw [rightMappingSpaceOver, mem_fiber_iff, ← Equiv.apply_eq_iff_eq rightMappingSpace.obj₀Equiv]
  simp [SimplexCategory.const_eq_id]

/-- Over a strict Segal simplicial set, such as the nerve of a category, a map to `Hom^R_X(x, y)`
lands in `Hom^R_X(x, y)_e` as soon as its vertices do. -/
lemma range_le_iff [S.IsStrictSegal] {K : SSet.{u}} (g : K ⟶ (X.rightMappingSpace x y : SSet.{u}))
    (e : Edge (p.app _ x) (p.app _ y)) :
    Subcomplex.range g ≤ rightMappingSpaceOver p e ↔
      ∀ k : K _⦋0⦌, (rightMappingSpace.obj₀Equiv (g.app _ k)).map p = e := by
  refine ⟨fun h k ↦ (mem_obj₀_iff e _).1 (h _ ⟨k, rfl⟩), fun h ↦ ?_⟩
  refine (range_le_fiber_iff _ _ _).2 (rightMappingSpace.hom_ext_of_isStrictSegal fun k ↦ ?_)
  have hk := (mem_obj₀_iff e (g.app _ k)).2 (h k)
  rw [rightMappingSpaceOver, mem_fiber_iff] at hk
  simpa using hk

/-- A map `F : X ⟶ Y` over `S` sends maps lying over an edge `e` of `S` to maps lying over `e`:
it restricts the map of right mapping spaces `SSet.rightMappingSpace.map`. The edge `e'` is `e`
with its endpoints written as images under `q` of vertices of `Y`. -/
def map {q : Y ⟶ S} (F : X ⟶ Y) (hF : F ≫ q = p) {e : Edge (p.app _ x) (p.app _ y)}
    {e' : Edge (q.app _ (F.app _ x)) (q.app _ (F.app _ y))} (he : e'.edge = e.edge) :
    (rightMappingSpaceOver p e : SSet.{u}) ⟶ (rightMappingSpaceOver q e' : SSet.{u}) :=
  by
    subst hF
    obtain rfl : e' = e := Edge.ext he
    exact fiber.map (rightMappingSpace.map x y F) (rightMappingSpace.map_comp x y F q).symm _

@[reassoc (attr := simp)]
lemma map_ι {q : Y ⟶ S} (F : X ⟶ Y) (hF : F ≫ q = p) {e : Edge (p.app _ x) (p.app _ y)}
    {e' : Edge (q.app _ (F.app _ x)) (q.app _ (F.app _ y))} (he : e'.edge = e.edge) :
    map F hF he ≫ (rightMappingSpaceOver q e').ι =
      (rightMappingSpaceOver p e).ι ≫ rightMappingSpace.map x y F := by
  subst hF
  obtain rfl : e' = e := Edge.ext he
  exact fiber.map_ι (rightMappingSpace.map x y F) (rightMappingSpace.map_comp x y F q).symm _

end rightMappingSpaceOver

end over

end SSet
