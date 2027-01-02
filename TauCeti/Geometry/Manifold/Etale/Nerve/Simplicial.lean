/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Geometry.Manifold.Category.MfldCat.OfModel
public import TauCeti.Geometry.Manifold.Etale.Nerve.Basic
public import TauCeti.Topology.CategoryTheory.Nerve
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The nerve of an étale groupoid as a simplicial manifold

Let `C` be a topological groupoid whose objects form a `C^r` manifold and whose source and target
are `C^r` local diffeomorphisms. Each level of its nerve is a `C^r` manifold with the model of the
objects (`CategoryTheory.ComposableArrows.etaleChartedSpace`). Taking any vertex of a string, taking
the composite arrow between two vertices, and every simplicial operator are then `C^r` local
diffeomorphisms: a continuous map into a level of the nerve is a local diffeomorphism as soon as its
composite with the first vertex is one.

So the nerve is a simplicial object in the category of `C^r` manifolds with a fixed model,
`TauCeti.etaleNerve`. Its underlying simplicial space is the topological nerve
(`TauCeti.etaleNerve.comp_forget₂`).

## Main definitions and results

* `CategoryTheory.ComposableArrows.isLocalDiffeomorph_obj`,
  `CategoryTheory.ComposableArrows.isLocalDiffeomorph_totalArrow`,
  `CategoryTheory.ComposableArrows.isLocalDiffeomorph_whiskerLeft`: vertices, composite arrows and
  reindexings are local diffeomorphisms.
* `TauCeti.etaleNerve`: the nerve as a simplicial manifold.
* `TauCeti.etaleNerve.zeroDiffeomorph`: the manifold of strings of no arrows is the manifold of
  objects.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 4 (the nerve of an étale
  groupoid).
-/

public noncomputable section

open CategoryTheory Opposite Simplicial Topology
open scoped Manifold ContDiff

namespace CategoryTheory.ComposableArrows

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [TauCeti.IsTopologicalGroupoid C] {r : ℕ∞ω}
  (hs : IsLocalDiffeomorph J I r (Quiver.Total.left : Quiver.Total C → C))
  (ht : IsLocalDiffeomorph J I r (Quiver.Total.right : Quiver.Total C → C))

include hs ht

/-- For a `C^r` étale groupoid, taking any vertex of a string of composable arrows is a `C^r`
local diffeomorphism on each nerve level. -/
theorem isLocalDiffeomorph_obj (n : ℕ) (i : Fin (n + 1)) :
    letI := etaleChartedSpace (H := H) ht.isLocalHomeomorph n
    IsLocalDiffeomorph I I r (fun F : ComposableArrows C n ↦ F.obj i) := by
  induction n with
  | zero =>
    obtain rfl := Fin.fin_one_eq_zero i
    exact isLocalDiffeomorph_left hs ht 0
  | succ n ih =>
    induction i using Fin.cases with
    | zero => exact isLocalDiffeomorph_left hs ht (n + 1)
    | succ i =>
      let := etaleChartedSpace (H := H) ht.isLocalHomeomorph n
      let := etaleChartedSpace (H := H) ht.isLocalHomeomorph (n + 1)
      -- Vertex `i + 1` of a string is vertex `i` of its tail.
      exact fun F ↦ (isLocalDiffeomorph_δ₀ (I := I) (r := r) ht.isLocalHomeomorph n F).comp
        (hg := ih i F.δ₀)

/-- For a `C^r` étale groupoid, taking the composite arrow between two vertices of a string is a
`C^r` local diffeomorphism from each nerve level to the total arrows. -/
theorem isLocalDiffeomorph_totalArrow (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) :
    letI := etaleChartedSpace (H := H) ht.isLocalHomeomorph n
    IsLocalDiffeomorph I J r (fun F : ComposableArrows C n ↦ F.totalArrow i j hij) := by
  let := etaleChartedSpace (H := H) ht.isLocalHomeomorph n
  have he : Quiver.Total.left ∘ (fun F : ComposableArrows C n ↦ F.totalArrow i j hij) =
      fun F ↦ F.obj i := funext fun F ↦ totalArrow_left F i j hij
  exact fun F ↦ IsLocalDiffeomorphAt.of_comp_left (f := Quiver.Total.left)
    (he ▸ isLocalDiffeomorph_obj hs ht n i F) (hs _) (continuous_totalArrow i j hij).continuousAt

/-- For a `C^r` étale groupoid, reindexing strings of composable arrows along a functor of the
indexing posets is a `C^r` local diffeomorphism. In particular every simplicial operator of the
nerve is one. -/
theorem isLocalDiffeomorph_whiskerLeft {m n : ℕ} (Φ : Fin (n + 1) ⥤ Fin (m + 1)) :
    letI := etaleChartedSpace (H := H) ht.isLocalHomeomorph m
    letI := etaleChartedSpace (H := H) ht.isLocalHomeomorph n
    IsLocalDiffeomorph I I r (fun F : ComposableArrows C m ↦ F.whiskerLeft Φ) := by
  let := etaleChartedSpace (H := H) ht.isLocalHomeomorph m
  let := etaleChartedSpace (H := H) ht.isLocalHomeomorph n
  -- The first vertex of `F.whiskerLeft Φ` is the vertex `Φ.obj 0` of `F`.
  exact fun F ↦ IsLocalDiffeomorphAt.of_comp_left (f := fun G : ComposableArrows C n ↦ G.left)
    (isLocalDiffeomorph_obj hs ht m (Φ.obj 0) F) (isLocalDiffeomorph_left hs ht n _)
    (continuous_whiskerLeft Φ).continuousAt

end CategoryTheory.ComposableArrows

namespace TauCeti

open CategoryTheory.ComposableArrows

universe v u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  (C : Type u) [Category.{v} C] [IsGroupoid C] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsTopologicalGroupoid C] {r : ℕ∞ω} [IsManifold I r C]

/-- **The nerve of an étale groupoid as a simplicial manifold.** For a topological groupoid whose
objects form a `C^r` manifold and whose source and target are `C^r` local diffeomorphisms, its
`n`-simplices are the strings of `n` composable arrows with the charts `etaleChartedSpace`, and its
simplicial operators are those of `CategoryTheory.nerve C`. All levels are modelled on the model of
the manifold of objects. -/
@[expose] def etaleNerve
    (hs : IsLocalDiffeomorph J I r (Quiver.Total.left : Quiver.Total C → C))
    (ht : IsLocalDiffeomorph J I r (Quiver.Total.right : Quiver.Total C → C)) :
    SimplicialObject (ModelWithCorners.MfldCat.{max u v} I r) where
  obj Δ :=
    letI := etaleChartedSpace (H := H) ht.isLocalHomeomorph Δ.unop.len
    haveI := isManifold_etaleChartedSpace (I := I) (r := r) ht.isLocalHomeomorph Δ.unop.len
    .of (ComposableArrows C Δ.unop.len)
  map {Δ Δ'} f :=
    letI := etaleChartedSpace (H := H) ht.isLocalHomeomorph Δ.unop.len
    letI := etaleChartedSpace (H := H) ht.isLocalHomeomorph Δ'.unop.len
    haveI := isManifold_etaleChartedSpace (I := I) (r := r) ht.isLocalHomeomorph Δ.unop.len
    haveI := isManifold_etaleChartedSpace (I := I) (r := r) ht.isLocalHomeomorph Δ'.unop.len
    ModelWithCorners.MfldCat.ofHom
      ⟨fun F ↦ F.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor,
        (isLocalDiffeomorph_whiskerLeft hs ht _).contMDiff⟩
  map_id _ := rfl
  map_comp _ _ := rfl

namespace etaleNerve

variable {C} (hs : IsLocalDiffeomorph J I r (Quiver.Total.left : Quiver.Total C → C))
  (ht : IsLocalDiffeomorph J I r (Quiver.Total.right : Quiver.Total C → C))

/-- The underlying type of each level of the étale nerve is the type of strings of composable
arrows. -/
theorem coe_obj (Δ : SimplexCategoryᵒᵖ) :
    ((etaleNerve I C hs ht).obj Δ : Type _) = ComposableArrows C Δ.unop.len := rfl

/-- The simplicial operators of the étale nerve are those of the nerve. -/
theorem map_apply {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') (F : ComposableArrows C Δ.unop.len) :
    (etaleNerve I C hs ht).map f F = (nerve C).map f F := rfl

/-- The faces of the étale nerve are those of the nerve. -/
theorem δ_apply {n : ℕ} (i : Fin (n + 2)) (F : ComposableArrows C (n + 1)) :
    (etaleNerve I C hs ht).δ i F = (nerve C).δ i F := rfl

/-- The face of the étale nerve deleting the first vertex deletes the first arrow. -/
theorem δ_zero_apply {n : ℕ} (F : ComposableArrows C (n + 1)) :
    (etaleNerve I C hs ht).δ 0 F = F.δ₀ := by
  rw [δ_apply, nerve.δ₀_eq]

/-- The face of the étale nerve deleting the first vertex, as a function, deletes the first arrow.
-/
theorem coe_δ_zero {n : ℕ} :
    ⇑((etaleNerve I C hs ht).δ (0 : Fin (n + 2))) = fun F : ComposableArrows C (n + 1) ↦ F.δ₀ :=
  funext (δ_zero_apply I hs ht)

/-- The faces of the étale nerve, as functions, are those of the nerve. -/
theorem coe_δ {n : ℕ} (i : Fin (n + 2)) :
    ⇑((etaleNerve I C hs ht).δ i) = fun F : ComposableArrows C (n + 1) ↦ (nerve C).δ i F :=
  funext (δ_apply I hs ht i)

/-- The simplicial space underlying the étale nerve is the topological nerve. -/
theorem comp_forget₂ :
    etaleNerve I C hs ht ⋙ forget₂ (ModelWithCorners.MfldCat I r) TopCat = topologicalNerve C :=
  rfl

/-- Every simplicial operator of the étale nerve is a local diffeomorphism. -/
theorem isLocalDiffeomorph_map {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') :
    IsLocalDiffeomorph I I r ((etaleNerve I C hs ht).map f) :=
  isLocalDiffeomorph_whiskerLeft hs ht _

/-- Taking a vertex is a local diffeomorphism from each level of the étale nerve to the objects. -/
theorem isLocalDiffeomorph_obj (Δ : SimplexCategoryᵒᵖ) (i : Fin (Δ.unop.len + 1)) :
    IsLocalDiffeomorph I I r
      (fun F : (etaleNerve I C hs ht).obj Δ ↦ (F : ComposableArrows C Δ.unop.len).obj i) :=
  ComposableArrows.isLocalDiffeomorph_obj hs ht _ i

/-- Taking the composite arrow between two vertices is a local diffeomorphism from each level of the
étale nerve to the total arrows. -/
theorem isLocalDiffeomorph_totalArrow (Δ : SimplexCategoryᵒᵖ) (i j : Fin (Δ.unop.len + 1))
    (hij : i ≤ j) :
    IsLocalDiffeomorph I J r
      (fun F : (etaleNerve I C hs ht).obj Δ ↦
        (F : ComposableArrows C Δ.unop.len).totalArrow i j hij) :=
  ComposableArrows.isLocalDiffeomorph_totalArrow hs ht _ i j hij

variable {I} in
/-- The manifold of strings of no arrows is diffeomorphic to the manifold of objects, by taking the
only vertex. -/
def zeroDiffeomorph : (etaleNerve I C hs ht) _⦋0⦌ ≃ₘ^r⟮I, I⟯ C where
  toFun σ := (σ : ComposableArrows C 0).left
  invFun := ComposableArrows.mk₀
  left_inv _ := ComposableArrows.ext₀ rfl
  right_inv _ := rfl
  contMDiff_toFun := (isLocalDiffeomorph_obj I hs ht (op ⦋0⦌) 0).contMDiff
  contMDiff_invFun := by
    let e := ComposableArrows.zeroHomeomorph hs.contMDiff.continuous
      IsTopologicalGroupoid.continuous_unit
    have he : (e.symm : C → ComposableArrows C 0) = ComposableArrows.mk₀ :=
      funext (ComposableArrows.zeroHomeomorph_symm_apply hs.contMDiff.continuous
        IsTopologicalGroupoid.continuous_unit)
    have hcont : Continuous (ComposableArrows.mk₀ : C → ComposableArrows C 0) :=
      he ▸ e.continuous_symm
    -- Taking the vertex is a local diffeomorphism with section `mk₀`.
    exact fun x ↦ (IsLocalDiffeomorphAt.of_comp_left
      (M := C) (N := (etaleNerve I C hs ht) _⦋0⦌) (e := ComposableArrows.mk₀)
      ((Diffeomorph.refl I C r).isLocalDiffeomorph x)
      (isLocalDiffeomorph_obj I hs ht (op ⦋0⦌) 0 (ComposableArrows.mk₀ x))
      hcont.continuousAt).contMDiffAt

variable {I} in
/-- The diffeomorphism from strings of no arrows to the objects takes the only vertex. -/
@[simp]
theorem zeroDiffeomorph_apply (σ : ComposableArrows C 0) : zeroDiffeomorph hs ht σ = σ.left :=
  (rfl)

variable {I} in
/-- The inverse of the diffeomorphism from strings of no arrows to the objects sends an object to
the string of no arrows at it. -/
@[simp]
theorem zeroDiffeomorph_symm_apply (x : C) :
    (zeroDiffeomorph hs ht).symm x = ComposableArrows.mk₀ x :=
  (rfl)

instance [T2Space (Quiver.Total C)] (Δ : SimplexCategoryᵒᵖ) :
    T2Space ((etaleNerve I C hs ht).obj Δ) :=
  inferInstanceAs (T2Space (ComposableArrows C Δ.unop.len))

end etaleNerve

end TauCeti
