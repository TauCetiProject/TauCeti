/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import TauCeti.AlgebraicGeometry.AffineSpace.Cubical
import TauCeti.Algebra.Order.BigOperators.Group.LocallyFinite
import TauCeti.AlgebraicGeometry.AffineSpace.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Data.Fin.SuccAbove

/-!
# Algebraic simplices

The algebraic `n`-simplex over a scheme `S` is the hyperplane `t_0 + ⋯ + t_n = 1` in the affine
`(n + 1)`-space over `S`. We use the affine `n`-space with coordinates `x_1, …, x_n` as a model for
it, with the barycentric coordinates
`t_0 = 1 - x_1`, `t_i = x_i - x_{i+1}` for `0 < i < n`, and `t_n = x_n`, so that
`x_i = t_i + ⋯ + t_n`. A map `φ` from the vertices of the `m`-simplex to those of the `n`-simplex
induces the morphism `AlgebraicGeometry.AffineSpace.simplexMap S φ` of simplices with
`t_i ↦ ∑_{φ l = i} t_l`. For order-preserving maps these are the structure maps of a cosimplicial
scheme over `S`, `AlgebraicGeometry.AffineSpace.algebraicSimplex`.

The advantage of the coordinates `x_i` is that the codegeneracies are the coordinate projections
`AlgebraicGeometry.AffineSpace.cubeForget` of affine spaces
(`AlgebraicGeometry.AffineSpace.simplexMap_predAbove`), which are relative affine lines. The `i`-th
face of the simplex is a section of such a projection, and is the closed subscheme with equation
`t_i` (`AlgebraicGeometry.AffineSpace.ker_simplexMap_succAbove`).

## Main declarations

* `AlgebraicGeometry.AffineSpace.simplexCoord`: the barycentric coordinates;
* `AlgebraicGeometry.AffineSpace.simplex_hom_ext`: a morphism to a simplex is determined by the
  morphism to the base and the barycentric coordinates;
* `AlgebraicGeometry.AffineSpace.simplexLift`: the morphism to a simplex with given barycentric
  coordinates of sum `1`;
* `AlgebraicGeometry.AffineSpace.simplexMap`: the morphism of simplices induced by a map of
  vertices, a closed immersion if the map is injective;
* `AlgebraicGeometry.AffineSpace.algebraicSimplex`: the cosimplicial scheme of simplices;
* `AlgebraicGeometry.AffineSpace.ker_simplexMap_succAbove`: the ideal sheaf of a face;
* `AlgebraicGeometry.AffineSpace.mixedSimplexCoord`: the barycentric coordinates on an affine space
  over a simplex;
* `AlgebraicGeometry.AffineSpace.ker_map_simplexMap_succAbove`: the ideal sheaf of the affine space
  over a face, in the affine space over the simplex;
* `AlgebraicGeometry.AffineSpace.isPullback_simplexMap_succAbove`: a face whose vertex has only one
  preimage under a map of vertices pulls back to a face. In particular two different faces intersect
  in a common face of both
  (`AlgebraicGeometry.AffineSpace.isPullback_simplexMap_succAbove_succAbove`);
* `AlgebraicGeometry.AffineSpace.simplexVertex`: the vertices, as sections of the simplex;
* `AlgebraicGeometry.AffineSpace.topologicalKrullDim_simplex`: the `n`-simplex over a field has
  dimension `n`;
* `AlgebraicGeometry.AffineSpace.exists_appTop_simplexMap_succAbove_zero_eq`: a function vanishing
  on all faces is the restriction to the first face of a function on a simplex of one dimension
  more, which vanishes on its other faces.

## References

* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304.
* C. Mazza, V. Voevodsky and C. Weibel, *Lecture notes on motivic cohomology*, Definition 2.14 and
  Definition 17.1.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace AlgebraicGeometry.AffineSpace

universe u

variable {S T X : Scheme.{u}} {l m n : ℕ}

/-- The barycentric coordinates `t_0, …, t_n` on the algebraic `n`-simplex over `S`, whose
underlying scheme is the affine `n`-space over `S` with coordinates `x_i = t_i + ⋯ + t_n` for
`1 ≤ i ≤ n`. The coordinate `x_i` is `coord S (ULift.up k)` for the index `k = i - 1`. -/
def simplexCoord (S : Scheme.{u}) (n : ℕ) (i : Fin (n + 1)) : Γ(𝔸(ULift.{u} (Fin n); S), ⊤) :=
  (Fin.cons 1 (fun k ↦ coord S (ULift.up k)) : Fin (n + 1) → _) i -
    (Fin.snoc (fun k ↦ coord S (ULift.up k)) 0 : Fin (n + 1) → _) i

/-- The defining formula of the barycentric coordinates: `t_i = x_i - x_{i+1}`, where `x_0` is read
as `1` and `x_{n+1}` as `0`. -/
lemma simplexCoord_def (S : Scheme.{u}) (n : ℕ) (i : Fin (n + 1)) :
    simplexCoord S n i = (Fin.cons 1 (fun k ↦ coord S (ULift.up k)) : Fin (n + 1) → _) i -
      (Fin.snoc (fun k ↦ coord S (ULift.up k)) 0 : Fin (n + 1) → _) i :=
  (rfl)

/-- The first barycentric coordinate is `t_0 = 1 - x_1`. -/
lemma simplexCoord_zero (S : Scheme.{u}) (n : ℕ) :
    simplexCoord S (n + 1) 0 = 1 - coord S (ULift.up 0) := by
  rw [simplexCoord_def, Fin.cons_zero, ← Fin.castSucc_zero, Fin.snoc_castSucc]

/-- The last barycentric coordinate is `t_{n+1} = x_{n+1}`. -/
lemma simplexCoord_last (S : Scheme.{u}) (n : ℕ) :
    simplexCoord S (n + 1) (Fin.last (n + 1)) = coord S (ULift.up (Fin.last n)) := by
  rw [simplexCoord_def, Fin.snoc_last, ← Fin.succ_last, Fin.cons_succ, sub_zero]

/-- The barycentric coordinates other than the first and the last are the differences
`t_i = x_i - x_{i+1}` of consecutive affine coordinates. -/
lemma simplexCoord_castSucc_succ (S : Scheme.{u}) (k : Fin n) :
    simplexCoord S (n + 1) k.castSucc.succ =
      coord S (ULift.up k.castSucc) - coord S (ULift.up k.succ) := by
  rw [simplexCoord_def, Fin.cons_succ, Fin.succ_castSucc, Fin.snoc_castSucc]

/-- The sum of the barycentric coordinates from the index `i` on is `1` for `i = 0`, and the affine
coordinate `x_i` for `i > 0`. -/
lemma sum_Ici_simplexCoord (i : Fin (n + 1)) :
    ∑ j ∈ Finset.Ici i, simplexCoord S n j =
      (Fin.cons 1 (fun k ↦ coord S (ULift.up k)) : Fin (n + 1) → _) i := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [← Fin.top_eq_last, Finset.Ici_top, Finset.sum_singleton, Fin.top_eq_last, simplexCoord,
      Fin.snoc_last, sub_zero]
  | cast k ih =>
    have : Finset.Ici k.castSucc = insert k.castSucc (Finset.Ici k.succ) := by
      ext l
      simp only [Finset.mem_Ici, Finset.mem_insert, ← Fin.castSucc_lt_iff_succ_le]
      exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
    rw [this, Finset.sum_insert (by simp), ih, simplexCoord, Fin.snoc_castSucc, Fin.cons_succ,
      sub_add_cancel]

/-- The barycentric coordinates have sum `1`. -/
@[simp]
lemma sum_simplexCoord (S : Scheme.{u}) (n : ℕ) : ∑ i, simplexCoord S n i = 1 := by
  rw [← Finset.Ici_zero_eq_univ, sum_Ici_simplexCoord, Fin.cons_zero]

/-- The affine coordinates in terms of the barycentric ones. -/
lemma coord_eq_sum_simplexCoord (k : Fin n) :
    coord S (ULift.up k) = ∑ i ∈ Finset.Ici k.succ, simplexCoord S n i := by
  rw [sum_Ici_simplexCoord, Fin.cons_succ]

/-- A morphism to an algebraic simplex is determined by the morphism to the base and the pullbacks
of the barycentric coordinates. -/
lemma simplex_hom_ext {f g : X ⟶ 𝔸(ULift.{u} (Fin n); S)}
    (h : f ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = g ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S)
    (h' : ∀ i, f.appTop (simplexCoord S n i) = g.appTop (simplexCoord S n i)) : f = g :=
  hom_ext h fun ⟨k⟩ ↦ by simp only [coord_eq_sum_simplexCoord, map_sum, h']

/-- Barycentric coordinates are compatible with change of base. -/
@[simp]
lemma map_appTop_simplexCoord (f : S ⟶ T) (i : Fin (n + 1)) :
    (map (ULift.{u} (Fin n)) f).appTop (simplexCoord T n i) = simplexCoord S n i := by
  refine congrFun (TauCeti.eq_of_forall_sum_Ici_eq
    (f := fun i ↦ (map _ f).appTop (simplexCoord T n i)) fun j ↦ ?_) i
  rw [← map_sum, sum_Ici_simplexCoord, sum_Ici_simplexCoord]
  cases j using Fin.cases <;> simp

/-- The morphism to the algebraic `n`-simplex over `S` with barycentric coordinates `t_0, …, t_n`,
for functions `t_i` with sum `1`. If the sum is not `1`, only `t_1, …, t_n` are the barycentric
coordinates. -/
def simplexLift (f : X ⟶ S) (t : Fin (n + 1) → Γ(X, ⊤)) : X ⟶ 𝔸(ULift.{u} (Fin n); S) :=
  homOfVector f fun k ↦ ∑ i ∈ Finset.Ici k.down.succ, t i

/-- The morphism given by barycentric coordinates lies over the given morphism to the base. -/
@[reassoc (attr := simp)]
lemma simplexLift_over (f : X ⟶ S) (t : Fin (n + 1) → Γ(X, ⊤)) :
    simplexLift f t ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = f :=
  homOfVector_over _ _

/-- The affine coordinates pull back to the tail sums of the given functions. -/
lemma simplexLift_appTop_coord (f : X ⟶ S) (t : Fin (n + 1) → Γ(X, ⊤)) (k : Fin n) :
    (simplexLift f t).appTop (coord S (ULift.up k)) = ∑ i ∈ Finset.Ici k.succ, t i :=
  homOfVector_appTop_coord _ _ _

/-- **The universal property of the simplex.** Functions `t_0, …, t_n` with sum `1` are the
barycentric coordinates of the morphism they define. -/
@[simp]
lemma simplexLift_appTop_simplexCoord (f : X ⟶ S) {t : Fin (n + 1) → Γ(X, ⊤)} (ht : ∑ i, t i = 1)
    (i : Fin (n + 1)) : (simplexLift f t).appTop (simplexCoord S n i) = t i := by
  refine congrFun (TauCeti.eq_of_forall_sum_Ici_eq
    (f := fun i ↦ (simplexLift f t).appTop (simplexCoord S n i)) fun j ↦ ?_) i
  rw [← map_sum, sum_Ici_simplexCoord]
  cases j using Fin.cases with
  | zero => rw [Fin.cons_zero, map_one, Finset.Ici_zero_eq_univ, ht]
  | succ k => rw [Fin.cons_succ, simplexLift_appTop_coord]

/-- Composing with a morphism to the source pulls back the given functions. -/
@[reassoc]
lemma comp_simplexLift (g : T ⟶ X) (f : X ⟶ S) (t : Fin (n + 1) → Γ(X, ⊤)) :
    g ≫ simplexLift f t = simplexLift (g ≫ f) (g.appTop ∘ t) :=
  hom_ext (by simp) fun ⟨k⟩ ↦ by
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, simplexLift_appTop_coord, map_sum,
      Function.comp_apply]

/-! ### Maps of simplices -/

/-- The morphism of algebraic simplices over `S` induced by a map `φ` of their vertices. It pulls
back the barycentric coordinate `t_i` to `∑_{φ l = i} t_l`
(`AlgebraicGeometry.AffineSpace.simplexMap_appTop_simplexCoord`). -/
def simplexMap (S : Scheme.{u}) (φ : Fin (m + 1) → Fin (n + 1)) :
    𝔸(ULift.{u} (Fin m); S) ⟶ 𝔸(ULift.{u} (Fin n); S) :=
  simplexLift (𝔸(ULift.{u} (Fin m); S) ↘ S) fun i ↦ ∑ l with φ l = i, simplexCoord S m l

instance (φ : Fin (m + 1) → Fin (n + 1)) : (simplexMap S φ).IsOver S where
  comp_over := simplexLift_over _ _

/-- The affine coordinates pull back along the morphism induced by `φ` to sums of barycentric
coordinates. -/
lemma simplexMap_appTop_coord (φ : Fin (m + 1) → Fin (n + 1)) (k : Fin n) :
    (simplexMap S φ).appTop (coord S (ULift.up k)) = ∑ l with k.succ ≤ φ l, simplexCoord S m l := by
  rw [simplexMap, simplexLift_appTop_coord]
  simp only [Finset.sum_fiberwise_eq_sum_filter, Finset.mem_Ici]

/-- The barycentric coordinate `t_i` pulls back along the morphism induced by `φ` to the sum of the
coordinates of the vertices over `i`. -/
@[simp]
lemma simplexMap_appTop_simplexCoord (φ : Fin (m + 1) → Fin (n + 1)) (i : Fin (n + 1)) :
    (simplexMap S φ).appTop (simplexCoord S n i) = ∑ l with φ l = i, simplexCoord S m l :=
  simplexLift_appTop_simplexCoord _ ((Finset.sum_fiberwise _ _ _).trans (sum_simplexCoord S m)) i

/-- A vertex `i` with a single preimage `j` under `φ`: the coordinate `t_i` pulls back to `t_j`. -/
lemma simplexMap_appTop_simplexCoord_of_iff {φ : Fin (m + 1) → Fin (n + 1)} {i : Fin (n + 1)}
    {j : Fin (m + 1)} (h : ∀ l, φ l = i ↔ l = j) :
    (simplexMap S φ).appTop (simplexCoord S n i) = simplexCoord S m j := by
  simp [h, Finset.sum_filter]

/-- The identity of the vertices induces the identity. -/
@[simp]
lemma simplexMap_id : simplexMap S (id : Fin (n + 1) → Fin (n + 1)) = 𝟙 _ :=
  simplex_hom_ext (by simp) (by simp [Finset.sum_filter])

/-- The morphisms of simplices induced by maps of vertices compose. -/
@[reassoc (attr := simp)]
lemma simplexMap_comp (φ : Fin (l + 1) → Fin (m + 1)) (ψ : Fin (m + 1) → Fin (n + 1)) :
    simplexMap S φ ≫ simplexMap S ψ = simplexMap S (ψ ∘ φ) := by
  refine simplex_hom_ext (by simp) fun i ↦ ?_
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, simplexMap_appTop_simplexCoord,
    map_sum, Function.comp_apply]
  simp only [Finset.sum_fiberwise_eq_sum_filter, Finset.mem_filter_univ]

/-- Functions pull back along composites of maps of simplices. -/
lemma simplexMap_appTop_simplexMap_appTop (φ : Fin (l + 1) → Fin (m + 1))
    (ψ : Fin (m + 1) → Fin (n + 1)) (f : Γ(𝔸(ULift.{u} (Fin n); S), ⊤)) :
    (simplexMap S φ).appTop ((simplexMap S ψ).appTop f) = (simplexMap S (ψ ∘ φ)).appTop f := by
  rw [← simplexMap_comp, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- For affine spaces over simplices, inverse images under the maps induced by maps of vertices
compose. -/
lemma preimage_map_simplexMap_comp (σ : Type u) (φ : Fin (l + 1) → Fin (m + 1))
    (ψ : Fin (m + 1) → Fin (n + 1)) (Z : Set 𝔸(σ; 𝔸(ULift.{u} (Fin n); S))) :
    map σ (simplexMap S (ψ ∘ φ)) ⁻¹' Z =
      map σ (simplexMap S φ) ⁻¹' (map σ (simplexMap S ψ) ⁻¹' Z) := by
  ext y
  simp only [← simplexMap_comp, map_comp, Set.mem_preimage, Scheme.Hom.comp_apply]

/-- The morphisms of simplices induced by maps of vertices commute with change of base. -/
@[reassoc]
lemma map_simplexMap (φ : Fin (m + 1) → Fin (n + 1)) (f : S ⟶ T) :
    map (ULift.{u} (Fin m)) f ≫ simplexMap T φ = simplexMap S φ ≫ map (ULift.{u} (Fin n)) f :=
  simplex_hom_ext (by simp) fun i ↦ by
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, simplexMap_appTop_simplexCoord,
      map_sum, map_appTop_simplexCoord]

/-- The square of a map of simplices under a change of base is cartesian. -/
lemma isPullback_map_simplexMap (φ : Fin (m + 1) → Fin (n + 1)) (f : S ⟶ T) :
    IsPullback (map (ULift.{u} (Fin m)) f) (simplexMap S φ)
      (simplexMap T φ) (map (ULift.{u} (Fin n)) f) :=
  .of_bot (by simpa only [comp_over] using isPullback_map (n := ULift.{u} (Fin m)) f)
    (map_simplexMap φ f) (isPullback_map f)

/-- The morphism of simplices induced by an injective map of vertices is a closed immersion. For
order-preserving maps these are the inclusions of the iterated faces. -/
lemma isClosedImmersion_simplexMap {φ : Fin (m + 1) → Fin (n + 1)} (hφ : Function.Injective φ) :
    IsClosedImmersion (simplexMap S φ) := by
  obtain ⟨ψ, hψ⟩ := hφ.hasLeftInverse
  exact (simplexMap S φ).isClosedImmersion_of_comp_eq_id
    ((simplexMap_comp φ ψ).trans (by rw [hψ.comp_eq_id, simplexMap_id]))

instance (i : Fin (n + 2)) : IsClosedImmersion (simplexMap S i.succAbove) :=
  isClosedImmersion_simplexMap Fin.succAbove_right_injective

/-- The **cosimplicial scheme of algebraic simplices** over `S`. -/
-- The body is exposed because the statements about the maps below, such as
-- `algebraicSimplex_map_left`, only typecheck if the objects unfold to affine spaces.
@[expose] def algebraicSimplex (S : Scheme.{u}) : CosimplicialObject (Over S) where
  obj n := Over.mk (𝔸(ULift.{u} (Fin n.len); S) ↘ S)
  map φ := Over.homMk (simplexMap S φ.toOrderHom)
  map_id _ := by
    ext1
    exact simplexMap_id
  map_comp φ ψ := by
    ext1
    exact (simplexMap_comp φ.toOrderHom ψ.toOrderHom).symm

/-- The underlying scheme of the algebraic `n`-simplex is the affine `n`-space over `S`. -/
@[simp]
lemma algebraicSimplex_obj_left (n : SimplexCategory) :
    ((algebraicSimplex S).obj n).left = 𝔸(ULift.{u} (Fin n.len); S) :=
  (rfl)

/-- The structure morphism of the algebraic `n`-simplex is that of the affine `n`-space. -/
@[simp]
lemma algebraicSimplex_obj_hom (n : SimplexCategory) :
    ((algebraicSimplex S).obj n).hom = 𝔸(ULift.{u} (Fin n.len); S) ↘ S :=
  (rfl)

/-- The structure maps of the cosimplicial scheme are the morphisms induced by the maps of
vertices. -/
@[simp]
lemma algebraicSimplex_map_left {a b : SimplexCategory} (φ : a ⟶ b) :
    ((algebraicSimplex S).map φ).left = simplexMap S φ.toOrderHom :=
  (rfl)

/-- The cofaces of the cosimplicial scheme are the inclusions of the faces. -/
@[simp]
lemma algebraicSimplex_δ_left (i : Fin (n + 2)) :
    ((algebraicSimplex S).δ i).left = simplexMap S i.succAbove :=
  -- The map of vertices underlying the coface `δ i` is `i.succAbove`, by definition.
  algebraicSimplex_map_left (SimplexCategory.δ i)

/-! ### Vertices -/

/-- The vertex `i` of the algebraic `n`-simplex over `S`, as a section of the simplex: the
barycentric coordinate `t_i` is `1` on it and the others are `0`. -/
def simplexVertex (S : Scheme.{u}) (i : Fin (n + 1)) : S ⟶ 𝔸(ULift.{u} (Fin n); S) :=
  simplexLift (𝟙 S) (Pi.single i 1)

/-- A vertex is a section of the simplex over the base. -/
@[reassoc, simp]
lemma simplexVertex_over (i : Fin (n + 1)) :
    simplexVertex S i ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = 𝟙 S :=
  simplexLift_over _ _

/-- The barycentric coordinates of the vertex `i` are `1` at `i` and `0` elsewhere. -/
@[simp]
lemma simplexVertex_appTop_simplexCoord (i j : Fin (n + 1)) :
    (simplexVertex S i).appTop (simplexCoord S n j) = (Pi.single i 1 : Fin (n + 1) → Γ(S, ⊤)) j :=
  simplexLift_appTop_simplexCoord _ (by simp) j

/-- The morphism of simplices induced by a map `φ` of vertices maps the vertex `i` to `φ i`. -/
@[reassoc (attr := simp)]
lemma simplexVertex_comp_simplexMap (i : Fin (m + 1)) (φ : Fin (m + 1) → Fin (n + 1)) :
    simplexVertex S i ≫ simplexMap S φ = simplexVertex S (φ i) := by
  refine simplex_hom_ext (by simp) fun j ↦ ?_
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  simp [Pi.single_apply, eq_comm]

/-! ### Codegeneracies and faces -/

/-- The codegeneracy merging the vertices `i` and `i + 1` is the projection forgetting the affine
coordinate `x_{i+1}`. -/
lemma simplexMap_predAbove (i : Fin (n + 1)) : simplexMap S i.predAbove = cubeForget S i := by
  refine hom_ext (by simp) fun ⟨k⟩ ↦ ?_
  rw [simplexMap_appTop_coord, cubeForget_appTop_coord, coord_eq_sum_simplexCoord]
  refine Finset.sum_congr (Finset.ext fun l ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter_univ, Finset.mem_Ici, Fin.le_def, Fin.val_succ, Fin.val_predAbove,
    Fin.val_succAbove]
  split_ifs <;> omega

/-- The codegeneracies of the cosimplicial scheme, which merge two adjacent vertices, are the
coordinate projections. -/
@[simp]
lemma algebraicSimplex_σ_left (i : Fin (n + 1)) :
    ((algebraicSimplex S).σ i).left = cubeForget S i :=
  -- The map of vertices underlying the codegeneracy `σ i` is `i.predAbove`, by definition.
  (algebraicSimplex_map_left (SimplexCategory.σ i)).trans (simplexMap_predAbove i)

/-- The face opposite to the first vertex is the face `x_1 = 1` of the cube. -/
lemma simplexMap_succAbove_zero :
    simplexMap S (0 : Fin (n + 2)).succAbove = cubeFace S 0 1 := by
  refine hom_ext (by simp) fun ⟨k⟩ ↦ ?_
  rw [simplexMap_appTop_coord]
  cases k using Fin.cases with
  | zero =>
    rw [cubeFace_appTop_coord_self, map_one, ← sum_simplexCoord S n]
    exact Finset.sum_congr (by ext; simp [Fin.le_def]) fun _ _ ↦ rfl
  | succ k =>
    have := cubeFace_appTop_coord_succAbove (S := S) (0 : Fin (n + 1)) 1 k
    rw [Fin.succAbove_zero] at this
    rw [this, coord_eq_sum_simplexCoord]
    exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- The face opposite to the last vertex is the face `x_{n+1} = 0` of the cube. -/
lemma simplexMap_succAbove_last :
    simplexMap S (Fin.last (n + 1)).succAbove = cubeFace S (Fin.last n) 0 := by
  refine hom_ext (by simp) fun ⟨k⟩ ↦ ?_
  rw [simplexMap_appTop_coord]
  cases k using Fin.lastCases with
  | last =>
    rw [cubeFace_appTop_coord_self, map_zero]
    refine Finset.sum_eq_zero fun l hl ↦ absurd (Finset.mem_filter.mp hl).2 ?_
    simp [Fin.succ_last]
  | cast k =>
    have := cubeFace_appTop_coord_succAbove (S := S) (Fin.last n) 0 k
    rw [Fin.succAbove_last] at this
    rw [this, coord_eq_sum_simplexCoord]
    refine Finset.sum_congr (Finset.ext fun l ↦ ?_) fun _ _ ↦ rfl
    simp [Fin.le_def]

/-- The face opposite to the vertex `i` is a section of the codegeneracy merging `i` and `i + 1`. -/
@[reassoc (attr := simp)]
lemma simplexMap_succAbove_castSucc_cubeForget (i : Fin (n + 1)) :
    simplexMap S i.castSucc.succAbove ≫ cubeForget S i = 𝟙 _ := by
  rw [← simplexMap_predAbove, simplexMap_comp, ← simplexMap_id]
  exact congrArg _ (funext fun l ↦ Fin.predAbove_succAbove i l)

/-- The face opposite to the vertex `i + 1` is a section of the codegeneracy merging `i` and
`i + 1`. -/
@[reassoc (attr := simp)]
lemma simplexMap_succAbove_succ_cubeForget (i : Fin (n + 1)) :
    simplexMap S i.succ.succAbove ≫ cubeForget S i = 𝟙 _ := by
  rw [← simplexMap_predAbove, simplexMap_comp, ← simplexMap_id]
  exact congrArg _ (funext fun l ↦ Fin.predAbove_succ_succAbove i l)

/-- Functions pulled back along the codegeneracy merging `i` and `i + 1` restrict to themselves on
the faces opposite to these two vertices. -/
lemma simplexMap_succAbove_appTop_cubeForget_appTop (i : Fin (n + 1)) {j : Fin (n + 2)}
    (hj : j = i.castSucc ∨ j = i.succ) (f : Γ(𝔸(ULift.{u} (Fin n); S), ⊤)) :
    (simplexMap S j.succAbove).appTop ((cubeForget S i).appTop f) = f := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  obtain rfl | rfl := hj
  · rw [simplexMap_succAbove_castSucc_cubeForget, Scheme.Hom.id_appTop, CommRingCat.id_apply]
  · rw [simplexMap_succAbove_succ_cubeForget, Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- The function on the simplex to which the coordinate `x_{i+1}` restricts on a face. -/
private lemma cubeForget_appTop_simplexMap_appTop_coord (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (cubeForget S i).appTop ((simplexMap S j.succAbove).appTop (coord S (ULift.up i))) =
      ∑ l with i.succ ≤ j.succAbove (i.predAbove l), simplexCoord S (n + 1) l := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← simplexMap_predAbove, simplexMap_comp,
    simplexMap_appTop_coord]
  simp only [Function.comp_apply]

/-- **The equation of a face.** The ideal sheaf of the face of the simplex opposite to the vertex
`i` is generated by the barycentric coordinate `t_i`. -/
lemma ker_simplexMap_succAbove (i : Fin (n + 2)) :
    (simplexMap S i.succAbove).ker =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {simplexCoord S (n + 1) i}) := by
  cases i using Fin.lastCases with
  | last =>
    rw [← Fin.succ_last,
      ker_of_comp_cubeForget_eq_id (simplexMap_succAbove_succ_cubeForget (Fin.last n)),
      cubeForget_appTop_simplexMap_appTop_coord, coord_eq_sum_simplexCoord]
    have : ({l | (Fin.last n).succ ≤ (Fin.last n).succ.succAbove ((Fin.last n).predAbove l)} :
        Finset (Fin (n + 2))) = ∅ := by
      ext l
      simp [Fin.succ_last]
    rw [this, Fin.succ_last, ← Fin.top_eq_last, Finset.Ici_top, Finset.sum_empty,
      Finset.sum_singleton, sub_zero]
  | cast j =>
    rw [ker_of_comp_cubeForget_eq_id (simplexMap_succAbove_castSucc_cubeForget j),
      cubeForget_appTop_simplexMap_appTop_coord, coord_eq_sum_simplexCoord]
    have : ({l | j.succ ≤ j.castSucc.succAbove (j.predAbove l)} : Finset (Fin (n + 2))) =
        insert j.castSucc (Finset.Ici j.succ) := by
      ext l
      simp only [Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_Ici, Fin.le_def, Fin.ext_iff,
        Fin.val_succAbove, Fin.val_predAbove, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    rw [this, Finset.sum_insert (by simp), sub_add_cancel_right, Ideal.span_singleton_neg]

/-- The points of a face are the zeros of its equation. -/
lemma mem_range_simplexMap_succAbove_iff {i : Fin (n + 2)}
    {y : 𝔸(ULift.{u} (Fin (n + 1)); S)} :
    y ∈ Set.range (simplexMap S i.succAbove) ↔
      y ∉ 𝔸(ULift.{u} (Fin (n + 1)); S).basicOpen (simplexCoord S (n + 1) i) :=
  (simplexMap S i.succAbove).mem_range_iff_of_ker_eq_ofIdealTop_span_singleton
    (ker_simplexMap_succAbove i)

/-- The pullback of the barycentric coordinate `t_i` to the affine space over the algebraic
`n`-simplex with coordinates indexed by `σ`. For `σ` with `m` elements this is a function on the
product of the `m`-cube and the `n`-simplex, compatible with the faces and the projections of the
cube by `cubeFace_appTop_mixedSimplexCoord` and `cubeForget_appTop_mixedSimplexCoord`. -/
def mixedSimplexCoord (σ : Type u) (S : Scheme.{u}) (n : ℕ) (i : Fin (n + 1)) :
    Γ(𝔸(σ; 𝔸(ULift.{u} (Fin n); S)), ⊤) :=
  (𝔸(σ; 𝔸(ULift.{u} (Fin n); S)) ↘ 𝔸(ULift.{u} (Fin n); S)).appTop (simplexCoord S n i)

/-- The barycentric coordinates on an affine space over a simplex are pulled back from the
simplex. -/
lemma mixedSimplexCoord_def (σ : Type u) (i : Fin (n + 1)) : mixedSimplexCoord σ S n i =
    (𝔸(σ; 𝔸(ULift.{u} (Fin n); S)) ↘ 𝔸(ULift.{u} (Fin n); S)).appTop (simplexCoord S n i) :=
  (rfl)

/-- The barycentric coordinates of the simplex restrict to those on every face of the cube. -/
@[simp]
lemma cubeFace_appTop_mixedSimplexCoord (l : Fin (m + 1)) (a : Γ(𝔸(ULift.{u} (Fin n); S), ⊤))
    (i : Fin (n + 1)) :
    (cubeFace _ l a).appTop (mixedSimplexCoord (ULift.{u} (Fin (m + 1))) S n i) =
      mixedSimplexCoord (ULift.{u} (Fin m)) S n i :=
  cubeFace_appTop_over_appTop l a _

/-- The barycentric coordinates of the simplex pull back to themselves along the coordinate
projections of the cube. -/
@[simp]
lemma cubeForget_appTop_mixedSimplexCoord (l : Fin (m + 1)) (i : Fin (n + 1)) :
    (cubeForget _ l).appTop (mixedSimplexCoord (ULift.{u} (Fin m)) S n i) =
      mixedSimplexCoord (ULift.{u} (Fin (m + 1))) S n i :=
  cubeForget_appTop_over_appTop l _

/-- The barycentric coordinates on affine spaces over simplices are compatible with change of
base. -/
@[simp]
lemma map_map_appTop_mixedSimplexCoord (σ : Type u) (f : S ⟶ T) (i : Fin (n + 1)) :
    (map σ (map (ULift.{u} (Fin n)) f)).appTop (mixedSimplexCoord σ T n i) =
      mixedSimplexCoord σ S n i := by
  rw [mixedSimplexCoord_def, mixedSimplexCoord_def, ← map_appTop_simplexCoord f i,
    ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, map_over]

/-- For affine spaces over simplices, the coordinate `t_i` pulls back to `t_j` if the vertex `i` has
the single preimage `j` under the map of vertices. -/
lemma map_simplexMap_appTop_mixedSimplexCoord_of_iff (σ : Type u) {φ : Fin (m + 1) → Fin (n + 1)}
    {i : Fin (n + 1)} {j : Fin (m + 1)} (h : ∀ l, φ l = i ↔ l = j) :
    (map σ (simplexMap S φ)).appTop (mixedSimplexCoord σ S n i) = mixedSimplexCoord σ S m j := by
  rw [mixedSimplexCoord_def, mixedSimplexCoord_def,
    ← simplexMap_appTop_simplexCoord_of_iff (S := S) h, ← CommRingCat.comp_apply,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, map_over]

/-- For affine spaces over the simplex, the face opposite to the vertex `i` is cut out by the
pullback of the barycentric coordinate `t_i`. -/
lemma ker_map_simplexMap_succAbove (ι : Type u) (i : Fin (n + 2)) :
    (map ι (simplexMap S i.succAbove)).ker =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {mixedSimplexCoord ι S (n + 1) i}) := by
  rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ (isPullback_map _),
    ker_simplexMap_succAbove, Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_span,
    Set.image_singleton, mixedSimplexCoord_def]

/-- **Inverse images of faces.** If the vertex `j` has only the preimage `i` under a map `φ` of
vertices, then the face opposite to `i` is the inverse image of the face opposite to `j`, as a
scheme pullback. -/
lemma isPullback_simplexMap_succAbove {φ : Fin (m + 2) → Fin (n + 2)} {i : Fin (m + 2)}
    {j : Fin (n + 2)} (h : ∀ l, φ l = j ↔ l = i) {ψ : Fin (m + 1) → Fin (n + 1)}
    (w : φ ∘ i.succAbove = j.succAbove ∘ ψ) :
    IsPullback (simplexMap S i.succAbove) (simplexMap S ψ) (simplexMap S φ)
      (simplexMap S j.succAbove) := by
  refine isPullback_of_isClosedImmersion _ _ _ _ (by rw [simplexMap_comp, simplexMap_comp, w]) ?_
  rw [ker_simplexMap_succAbove, ker_simplexMap_succAbove, Scheme.IdealSheafData.comap_ofIdealTop,
    Ideal.map_span, Set.image_singleton]
  exact congrArg (fun t ↦ Scheme.IdealSheafData.ofIdealTop (Ideal.span {t}))
    (simplexMap_appTop_simplexCoord_of_iff h)

/-- **Intersections of two faces.** For `i ≤ l`, the faces of the simplex opposite to the vertices
`l + 1` and `i` intersect in the face of the first opposite to `i`, which is the face of the second
opposite to `l`. -/
lemma isPullback_simplexMap_succAbove_succAbove {i l : Fin (n + 2)} (h : i ≤ l) :
    IsPullback (simplexMap S i.succAbove) (simplexMap S l.succAbove)
      (simplexMap S l.succ.succAbove) (simplexMap S i.castSucc.succAbove) :=
  isPullback_simplexMap_succAbove (by simp [← Fin.succAbove_succ_of_le _ _ h])
    -- The underlying maps of the cofaces are `succAbove`.
    congr(⇑($(SimplexCategory.δ_comp_δ h)).toOrderHom)

/-! ### Dimension -/

section Dimension

variable (k : Type u) [Field k]

/-- The algebraic `n`-simplex over a field has dimension `n`. -/
lemma topologicalKrullDim_simplex :
    topologicalKrullDim 𝔸(ULift.{u} (Fin n); Spec (.of k)) = n := by
  rw [(SpecIso (ULift.{u} (Fin n)) (.of k)).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec_mvPolynomial, ringKrullDim_eq_zero_of_field]
  simp

/-- The generic point of the algebraic `n`-simplex over a field has dimension `n`. -/
lemma height_genericPoint_simplex :
    Order.height (genericPoint 𝔸(ULift.{u} (Fin n); Spec (.of k))) = n := by
  have h := (genericPoint_spec 𝔸(ULift.{u} (Fin n); Spec (.of k))).height_eq_topologicalKrullDim
  rw [topologicalKrullDim_simplex] at h
  exact_mod_cast h

end Dimension

/-! ### Functions vanishing on the faces -/

/-- A function vanishing on all faces pulls back along a codegeneracy to a function vanishing on all
faces except the two which are sections of the codegeneracy. -/
private lemma simplexMap_succAbove_appTop_cubeForget_appTop_eq_zero {i : Fin (n + 2)}
    {j : Fin (n + 3)} (h : j ≠ i.castSucc) (h' : j ≠ i.succ)
    {f : Γ(𝔸(ULift.{u} (Fin (n + 1)); S), ⊤)}
    (hf : ∀ i : Fin (n + 2), (simplexMap S i.succAbove).appTop f = 0) :
    (simplexMap S j.succAbove).appTop ((cubeForget S i).appTop f) = 0 := by
  obtain ⟨r, s, hrs⟩ : ∃ (r : Fin (n + 2)) (s : Fin (n + 1)),
      i.predAbove ∘ j.succAbove = r.succAbove ∘ s.predAbove := by
    -- The underlying maps of the cofaces and codegeneracies are `succAbove` and `predAbove`.
    rcases h.lt_or_gt with hj | hj
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x := i) (by rintro rfl; simp at hj)
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (hj.trans_le (Fin.le_last _)).ne
      exact ⟨j, i, congr(⇑($(SimplexCategory.δ_comp_σ_of_le
        (Fin.le_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp hj))).toOrderHom))⟩
    · have hij : i.succ < j := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.mp hj) h'.symm
      exact ⟨_, _, congr(⇑($(SimplexCategory.δ_comp_σ_of_gt' hij)).toOrderHom)⟩
  rw [← simplexMap_predAbove, simplexMap_appTop_simplexMap_appTop, hrs,
    ← simplexMap_appTop_simplexMap_appTop, hf, map_zero]

/-- The affine coordinates `x_{i+1}` and `x_{i+2}` have the same restriction to the face
`t_{i+1} = 0`, since `t_{i+1} = x_{i+1} - x_{i+2}`. -/
private lemma simplexMap_succAbove_appTop_coord_eq (i : Fin (n + 1)) :
    (simplexMap S i.succ.castSucc.succAbove).appTop (coord S (ULift.up i.castSucc)) =
      (simplexMap S i.succ.castSucc.succAbove).appTop (coord S (ULift.up i.succ)) := by
  simp only [simplexMap_appTop_coord]
  refine Finset.sum_congr (Finset.filter_congr fun l _ ↦ ?_) fun _ _ ↦ rfl
  simp only [Fin.le_def, Fin.val_succAbove, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

/-- **Functions vanishing on all faces extend.** If a function `f` on the algebraic
`(n + 1)`-simplex over `S` vanishes on all faces, there is a function `F` on the `(n + 2)`-simplex
with restriction `f` to the first face and `0` to all other faces. -/
theorem exists_appTop_simplexMap_succAbove_zero_eq {f : Γ(𝔸(ULift.{u} (Fin (n + 1)); S), ⊤)}
    (hf : ∀ i : Fin (n + 2), (simplexMap S i.succAbove).appTop f = 0) :
    ∃ F : Γ(𝔸(ULift.{u} (Fin (n + 2)); S), ⊤),
      (simplexMap S (0 : Fin (n + 3)).succAbove).appTop F = f ∧
        ∀ i : Fin (n + 2), (simplexMap S i.succ.succAbove).appTop F = 0 := by
  -- Take `F = ∑ i, (-1) ^ i * x_{i+1} * σ_i^* f`, for the affine coordinates `x_1, …, x_{n+2}` and
  -- the codegeneracies `σ_i`.
  refine ⟨∑ i : Fin (n + 2), (-1) ^ (i : ℕ) *
    (coord S (ULift.up i) * (cubeForget S i).appTop f), ?_, fun j ↦ ?_⟩
  · rw [map_sum, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ ↦ ?_]
    · rw [map_mul, map_mul,
        simplexMap_succAbove_appTop_cubeForget_appTop 0 (.inl Fin.castSucc_zero.symm),
        simplexMap_succAbove_zero, cubeFace_appTop_coord_self]
      simp
    · rw [map_mul, map_mul, simplexMap_succAbove_appTop_cubeForget_appTop_eq_zero
        (fun h ↦ by simpa using congrArg Fin.val h) (Fin.succ_ne_zero _).symm hf, mul_zero,
        mul_zero]
  · cases j using Fin.lastCases with
    | last =>
      rw [map_sum, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ ↦ ?_]
      · rw [map_mul, map_mul, Fin.succ_last, simplexMap_succAbove_last, cubeFace_appTop_coord_self]
        simp
      · rw [map_mul, map_mul, simplexMap_succAbove_appTop_cubeForget_appTop_eq_zero
          (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) hf, mul_zero, mul_zero]
    | cast j =>
      rw [map_sum, Finset.sum_eq_add_of_mem j.castSucc j.succ (Finset.mem_univ _)
        (Finset.mem_univ _) (by simp [Fin.ext_iff]) fun i _ hi ↦ ?_]
      · simp only [map_mul, map_pow, map_neg, map_one]
        rw [simplexMap_succAbove_appTop_cubeForget_appTop _ (.inr rfl),
          simplexMap_succAbove_appTop_cubeForget_appTop _ (.inl (Fin.succ_castSucc j)),
          Fin.succ_castSucc,
          simplexMap_succAbove_appTop_coord_eq, Fin.val_castSucc, Fin.val_succ]
        ring
      · rw [map_mul, map_mul, simplexMap_succAbove_appTop_cubeForget_appTop_eq_zero
          (fun h ↦ hi.2 ?_) (fun h ↦ hi.1 ?_) hf, mul_zero, mul_zero]
        · simp [Fin.ext_iff] at h ⊢; omega
        · simp [Fin.ext_iff] at h ⊢; omega

end AlgebraicGeometry.AffineSpace
