/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import TauCeti.Geometry.Convex.ConvexSpace.Topology
public import TauCeti.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Naturality of singular simplices

`TopCat.toSSetObjEquiv_μ_apply` evaluates the native product of singular simplices, and
`TopCat.toSSetObjEquiv_yonedaEquiv_symm_app` evaluates a classified simplex in every universe.

The identification of singular simplices with continuous maps from standard simplices commutes
with continuous maps, which act by postcomposition; in particular, so does the identification of
points with singular zero-simplices. A face of the singular simplex of a map is the singular
simplex of any map agreeing with it on the facet (`TauCeti.TopCat.δ_toSSetObjEquiv_symm_eq`), and
faces of singular simplices obtained by precomposition with affine simplices are expressed in
terms of their vertex maps.
This transfers naturality of simplicial vertex classes to singular homology, giving naturality
of the basepoint section of the augmentation in `TauCeti.singularHomology₀Section_naturality`.
Along an inducing map, a singular simplex of the target is induced from the source exactly when
its image lies in the range (`Topology.IsInducing.mem_range_toSSet_map_app_iff`).

A homeomorphism `X ≃ₜ Y` between spaces in possibly different universes identifies the singular
simplices of `X` and `Y` (`Homeomorph.toSSetObjEquiv`), compatibly with faces and degeneracies
(`Homeomorph.toSSetObjEquiv_map`) and with continuous maps
(`Homeomorph.toSSetObjEquiv_naturality`). In one universe this is the induced map
(`Homeomorph.toSSetObjEquiv_eq_map`).

Singular `1`-simplices are paths: a map from the unit interval gives a singular `1`-simplex
(`TauCeti.TopCat.simplex₁`) along the parametrization `Convexity.StdSimplex.homeomorphI` of the
standard `1`-simplex, with faces its endpoints, and conversely a singular `1`-simplex is a path
from its first to its last vertex (`TauCeti.TopCat.path₁`).

A morphism `Δ[m] ⟶ Sing X` is determined by its underlying continuous map
(`TauCeti.TopCat.hom_ext_stdSimplex`), its faces are its restrictions to the facets
(`TauCeti.TopCat.toSSetObjEquiv_yonedaEquiv_δ_comp_apply`), and the constant morphism at a point
is the constant map (`TauCeti.TopCat.toSSetObjEquiv_yonedaEquiv_const_apply`).

Dually, the unit of the adjunction `sSetTopAdj` gives every `n`-simplex `x` of a simplicial set `X`
a continuous map from the standard simplex to the realization `|X|`; its value at the barycentric
coordinates `w` is the point `SSet.toTopObjMk x w`. These points are natural in `X` and in the
simplex, and continuous maps out of `|X|` are determined by their values on them
(`SSet.toTop_hom_ext`). In particular, the singular simplices of the unit interval given by the
simplices `⦋n⦌ ⟶ ⦋1⦌` of `Δ[1]` through `SSet.stdSimplex.toSSetObjI` are affine in barycentric
coordinates (`SSet.stdSimplex.coe_homeomorph_toSSetObjEquiv_toSSetObjI_app`). On a standard simplex,
the classifying map of a simplex acts via `SSet.toTopObjMk`
(`SSet.toTop_map_yonedaEquiv_symm_toTopHomeo_symm`), face inclusions act on barycentric coordinates
(`SSet.toTopHomeo_toTop_map_δ`), `|Δ[n]|` is compact and Hausdorff, and the realization of the
empty subcomplex `⊥` is initial (`SSet.isInitialToTopBot`).
-/

public section

open CategoryTheory Simplicial Convexity

universe u

namespace TauCeti.TopCat

/-- Mapping the singular vertex of a point gives the singular vertex of its image. -/
@[simp]
lemma toSSet_map_app_toSSetObj₀Equiv_symm {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    (TopCat.toSSet.map f).app (Opposite.op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm x) =
      TopCat.toSSetObj₀Equiv.symm (f x) := rfl

/-- The point of the image of a singular vertex is the image of its point. -/
@[simp]
lemma toSSetObj₀Equiv_toSSet_map_app {X Y : TopCat.{u}} (f : X ⟶ Y)
    (p : (TopCat.toSSet.obj X) _⦋0⦌) :
    TopCat.toSSetObj₀Equiv ((TopCat.toSSet.map f).app (Opposite.op ⦋0⦌) p) =
      f (TopCat.toSSetObj₀Equiv p) := rfl

/-- The image of the barycenter of the standard simplex under a singular simplex. -/
noncomputable def singularBarycenter {X : TopCat.{u}} {n : SimplexCategory}
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op n)) : X :=
  X.toSSetObjEquiv _ σ (StdSimplex.barycenter (K := ℝ) (M := Fin (n.len + 1)))

/-- Evaluation of the underlying continuous map at the standard barycenter. -/
theorem singularBarycenter_def {X : TopCat.{u}} {n : SimplexCategory}
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op n)) :
    singularBarycenter σ =
      X.toSSetObjEquiv _ σ (StdSimplex.barycenter (K := ℝ) (M := Fin (n.len + 1))) :=
  by rw [singularBarycenter]

/-- The map of singular simplicial sets induced by a continuous map acts on singular simplices
by postcomposition. -/
@[simp]
lemma toSSetObjEquiv_toSSet_map_app {X Y : TopCat.{u}} (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) :
    Y.toSSetObjEquiv n ((TopCat.toSSet.map f).app n σ) =
      (ConcreteCategory.hom f).comp (X.toSSetObjEquiv n σ) := rfl

/-- Barycenters commute with continuous maps of spaces. -/
@[simp]
theorem singularBarycenter_toSSet_map_app {X Y : TopCat.{u}} (f : X ⟶ Y)
    {n : SimplexCategory} (σ : (TopCat.toSSet.obj X).obj (Opposite.op n)) :
    singularBarycenter ((TopCat.toSSet.map f).app _ σ) = f (singularBarycenter σ) := by
  simp only [singularBarycenter_def, toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply]

/-- The map of singular simplicial sets induced by a continuous map sends the singular simplex
of a continuous map `g` from a standard simplex to that of its composite with the map. -/
@[simp]
lemma toSSet_map_app_toSSetObjEquiv_symm {X Y : TopCat.{u}} (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (g : C(StdSimplex ℝ (Fin (n.unop.len + 1)), X)) :
    (TopCat.toSSet.map f).app n ((X.toSSetObjEquiv n).symm g) =
      (Y.toSSetObjEquiv n).symm ((ConcreteCategory.hom f).comp g) := rfl

/-- Evaluating the continuous map `X.toSSetObjEquiv n σ` at `w` applies the underlying morphism
`σ.down : SimplexCategory.toTop.obj n.unop ⟶ X` to
`SSet.toTopSimplex.hom.app n.unop (n.unop.toTopHomeo.symm w)`. -/
lemma toSSetObjEquiv_apply {X : TopCat.{u}} {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) (w : StdSimplex ℝ (Fin (n.unop.len + 1))) :
    X.toSSetObjEquiv n σ w =
      ConcreteCategory.hom (X := SimplexCategory.toTop.{u}.obj n.unop) (Y := X) σ.down
        (SSet.toTopSimplex.{u}.hom.app n.unop (n.unop.toTopHomeo.{u}.symm w)) :=
  congrArg (ConcreteCategory.hom (X := SimplexCategory.toTop.{u}.obj n.unop) (Y := X) σ.down)
    (ULift.ext (n.unop.toTopHomeo.{u}.apply_symm_apply w).symm)

/-- The `i`-th face of the singular simplex of a map `f` out of a standard simplex is the singular
simplex of any map `g` agreeing with `f` on the `i`-th facet. -/
lemma δ_toSSetObjEquiv_symm_eq {X : TopCat.{u}} {n : ℕ} (f : C(StdSimplex ℝ (Fin (n + 2)), X))
    (i : Fin (n + 2)) (g : C(StdSimplex ℝ (Fin (n + 1)), X))
    (h : ∀ z, f (StdSimplex.map i.succAbove z) = g z) :
    (TopCat.toSSet.obj X).δ i ((X.toSSetObjEquiv (.op ⦋n + 1⦌)).symm f) =
      (X.toSSetObjEquiv (.op ⦋n⦌)).symm g := by
  apply (X.toSSetObjEquiv _).injective
  ext z
  rw [TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h z

/-- Precomposing a singular simplex with the affine simplex with vertices `v`, and then with
the inclusion of a facet, is precomposing it with the affine simplex with the restricted vertices.
-/
@[simp]
lemma δ_toSSetObjEquiv_symm_comp_affineMapMk {X : TopCat.{u}} {m n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (m + 1)), X)) (v : Fin (n + 2) → StdSimplex ℝ (Fin (m + 1)))
    (k : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ k ((X.toSSetObjEquiv _).symm
        (σ.comp (StdSimplex.continuousAffineMapMk v))) =
      (X.toSSetObjEquiv _).symm (σ.comp
        (StdSimplex.continuousAffineMapMk (v ∘ k.succAbove))) := by
  apply (X.toSSetObjEquiv _).injective
  ext z
  simp [StdSimplex.affineMapMk_apply]

/-- Precomposing a facet of a singular simplex with the affine simplex with vertices `v` is
precomposing the singular simplex with the affine simplex with the pushed-forward vertices. -/
@[simp]
lemma toSSetObjEquiv_symm_comp_affineMapMk_δ {X : TopCat.{u}} {m n : ℕ}
    (σ : TopCat.toSSet.obj X _⦋m + 1⦌)
    (v : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))) (j : Fin (m + 2)) :
    (X.toSSetObjEquiv (.op ⦋n⦌)).symm ((X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ j σ)).comp
        (StdSimplex.continuousAffineMapMk v)) =
      (X.toSSetObjEquiv (.op ⦋n⦌)).symm ((X.toSSetObjEquiv _ σ).comp
        (StdSimplex.continuousAffineMapMk (StdSimplex.map j.succAbove ∘ v))) := by
  apply (X.toSSetObjEquiv _).injective
  ext z
  have h := congr($(StdSimplex.comp_affineMapMk (R := ℝ) (StdSimplex.affineMap j.succAbove) v) z)
  simp only [ConvexSpace.AffineMap.coe_comp, Function.comp_apply,
    StdSimplex.coe_affineMap] at h
  simp [h]

section OneSimplex

open unitInterval

noncomputable section

variable {X : TopCat.{u}}

/-- The singular `1`-simplex of a map from the unit interval, along the parametrization
`Convexity.StdSimplex.homeomorphI` of the standard `1`-simplex. -/
def simplex₁ (g : C(I, X)) : (TopCat.toSSet.obj X) _⦋1⦌ :=
  (X.toSSetObjEquiv _).symm (g.comp StdSimplex.homeomorphI.toContinuousMap)

@[simp]
lemma toSSetObjEquiv_simplex₁ (g : C(I, X)) :
    X.toSSetObjEquiv _ (simplex₁ g) =
      g.comp StdSimplex.homeomorphI.toContinuousMap :=
  Equiv.apply_symm_apply _ _

/-- The `i`-th face of the singular `1`-simplex of a map `g` from the unit interval is the
singular vertex at `g t` for the parameter `t` of the face. -/
private lemma δ_zero_simplex₁_eq_δ_one_simplex₁ (g : C(I, X)) (i : Fin 2) (t : I)
    (ht : ∀ w : StdSimplex ℝ (Fin 1), StdSimplex.homeomorphI (StdSimplex.map i.succAbove w) = t) :
    (TopCat.toSSet.obj X).δ i (simplex₁ g) = TopCat.toSSetObj₀Equiv.symm (g t) := by
  apply (X.toSSetObjEquiv _).injective
  ext w
  rw [TopCat.toSSetObjEquiv_δ_apply, toSSetObjEquiv_simplex₁, ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap, ht, TopCat.toSSetObj₀Equiv_symm_apply, Equiv.apply_symm_apply]
  -- The right-hand side is the constant map at `g t`, written as a structure.
  rfl

/-- The `0`-th face of the singular `1`-simplex of a map from the unit interval is its value
at `1`. -/
@[simp]
lemma δ_zero_simplex₁ (g : C(I, X)) :
    (TopCat.toSSet.obj X).δ 0 (simplex₁ g) = TopCat.toSSetObj₀Equiv.symm (g 1) :=
  δ_zero_simplex₁_eq_δ_one_simplex₁ g 0 1 StdSimplex.homeomorphI_map_succAbove_zero

/-- The `1`-st face of the singular `1`-simplex of a map from the unit interval is its value
at `0`. -/
@[simp]
lemma δ_one_simplex₁ (g : C(I, X)) :
    (TopCat.toSSet.obj X).δ 1 (simplex₁ g) = TopCat.toSSetObj₀Equiv.symm (g 0) :=
  δ_zero_simplex₁_eq_δ_one_simplex₁ g 1 0 StdSimplex.homeomorphI_map_succAbove_one

/-- The map of singular simplicial sets induced by a continuous map sends the singular
`1`-simplex of a map from the unit interval to that of its composite. -/
@[simp]
lemma toSSet_map_app_simplex₁ {Y : TopCat.{u}} (f : X ⟶ Y) (g : C(I, X)) :
    (TopCat.toSSet.map f).app _ (simplex₁ g) = simplex₁ ((ConcreteCategory.hom f).comp g) := by
  apply (Y.toSSetObjEquiv _).injective
  rw [toSSetObjEquiv_toSSet_map_app, toSSetObjEquiv_simplex₁, toSSetObjEquiv_simplex₁,
    ContinuousMap.comp_assoc]

/-- The first vertex of a singular `1`-simplex. -/
abbrev source₁ (s : (TopCat.toSSet.obj X) _⦋1⦌) : X := X.toSSetObjEquiv _ s (StdSimplex.single 0)

/-- The last vertex of a singular `1`-simplex. -/
abbrev target₁ (s : (TopCat.toSSet.obj X) _⦋1⦌) : X := X.toSSetObjEquiv _ s (StdSimplex.single 1)

/-- A singular `1`-simplex as a path from its first to its last vertex. -/
def path₁ (s : (TopCat.toSSet.obj X) _⦋1⦌) : Path (source₁ s) (target₁ s) where
  toContinuousMap := (X.toSSetObjEquiv _ s).comp
    StdSimplex.homeomorphI.symm.toContinuousMap
  source' := by simp [source₁]
  target' := by simp [target₁]

lemma path₁_apply (s : (TopCat.toSSet.obj X) _⦋1⦌) (t : I) :
    path₁ s t = X.toSSetObjEquiv _ s (StdSimplex.homeomorphI.symm t) := by
  rw [path₁, ← Path.coe_toContinuousMap, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap]

/-- The first vertex of the singular `1`-simplex of a map from the unit interval is its value
at `0`. -/
@[simp]
lemma source₁_simplex₁ (g : C(I, X)) : source₁ (simplex₁ g) = g 0 := by
  rw [source₁, toSSetObjEquiv_simplex₁, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
    StdSimplex.homeomorphI_single_zero]

/-- The last vertex of the singular `1`-simplex of a map from the unit interval is its value
at `1`. -/
@[simp]
lemma target₁_simplex₁ (g : C(I, X)) : target₁ (simplex₁ g) = g 1 := by
  rw [target₁, toSSetObjEquiv_simplex₁, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
    StdSimplex.homeomorphI_single_one]

@[simp]
lemma simplex₁_path₁ (s : (TopCat.toSSet.obj X) _⦋1⦌) :
    simplex₁ (path₁ s).toContinuousMap = s := by
  apply (X.toSSetObjEquiv _).injective
  ext w
  simp [simplex₁, path₁]

@[simp]
lemma path₁_simplex₁_apply (g : C(I, X)) (t : I) : path₁ (simplex₁ g) t = g t := by
  have : (X.toSSetObjEquiv _ (simplex₁ g)).comp
      StdSimplex.homeomorphI.symm.toContinuousMap = g := by
    ext t
    simp
  exact congr($this t)

/-- The singular vertex of the `i`-th face of a singular `1`-simplex is its vertex
`i.succAbove 0`. -/
private lemma toSSetObj₀Equiv_δ (s : (TopCat.toSSet.obj X) _⦋1⦌) (i : Fin 2) :
    TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ i s) =
      X.toSSetObjEquiv _ s (StdSimplex.single (i.succAbove 0)) := by
  rw [TopCat.toSSetObj₀Equiv_apply, TopCat.toSSetObjEquiv_δ_apply,
    Subsingleton.elim default (StdSimplex.single 0), StdSimplex.map_single]

/-- The vertex of the `0`-th face of a singular `1`-simplex is its last vertex. -/
@[simp]
lemma toSSetObj₀Equiv_δ_zero (s : (TopCat.toSSet.obj X) _⦋1⦌) :
    TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ 0 s) = target₁ s :=
  toSSetObj₀Equiv_δ s 0

/-- The vertex of the `1`-st face of a singular `1`-simplex is its first vertex. -/
@[simp]
lemma toSSetObj₀Equiv_δ_one (s : (TopCat.toSSet.obj X) _⦋1⦌) :
    TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ 1 s) = source₁ s :=
  toSSetObj₀Equiv_δ s 1

end

end OneSimplex

/-- The simplicial map classifying a continuous map from the topological simplex. -/
noncomputable def singularSimplex {X : TopCat.{u}} {m : ℕ}
    (f : C(StdSimplex ℝ (Fin (m + 1)), X)) : Δ[m] ⟶ TopCat.toSSet.obj X :=
  SSet.yonedaEquiv.symm ((X.toSSetObjEquiv _).symm f)

/-- The continuous map underlying the classifying simplex of `f` is `f`. -/
@[simp]
lemma toSSetObjEquiv_yonedaEquiv_singularSimplex {X : TopCat.{u}} {m : ℕ}
    (f : C(StdSimplex ℝ (Fin (m + 1)), X)) :
    X.toSSetObjEquiv _ (SSet.yonedaEquiv (singularSimplex f)) = f := by
  simp [singularSimplex]

/-- Postcomposition of a classified simplex acts on the underlying continuous map. -/
@[simp]
lemma toSSetObjEquiv_yonedaEquiv_comp_toSSet_map {X Y : TopCat.{u}} {m : ℕ}
    (σ : Δ[m] ⟶ TopCat.toSSet.obj X) (p : X ⟶ Y) :
    Y.toSSetObjEquiv _ (SSet.yonedaEquiv (σ ≫ TopCat.toSSet.map p)) =
      (ConcreteCategory.hom p).comp (X.toSSetObjEquiv _ (SSet.yonedaEquiv σ)) := by
  rw [SSet.yonedaEquiv_comp, toSSetObjEquiv_toSSet_map_app]

/-- A morphism from a standard simplex to the singular simplicial set of a space is determined by
the continuous map underlying the corresponding singular simplex. -/
lemma hom_ext_stdSimplex {X : TopCat.{u}} {m : ℕ} {f g : Δ[m] ⟶ TopCat.toSSet.obj X}
    (h : ∀ z, X.toSSetObjEquiv _ (SSet.yonedaEquiv f) z =
      X.toSSetObjEquiv _ (SSet.yonedaEquiv g) z) : f = g :=
  SSet.yonedaEquiv.injective ((X.toSSetObjEquiv _).injective (ContinuousMap.ext h))

/-- Classifying the continuous map underlying a singular simplex returns that simplex. -/
@[simp]
lemma singularSimplex_toSSetObjEquiv_yonedaEquiv {X : TopCat.{u}} {m : ℕ}
    (σ : Δ[m] ⟶ TopCat.toSSet.obj X) :
    singularSimplex (X.toSSetObjEquiv _ (SSet.yonedaEquiv σ)) = σ := by
  refine hom_ext_stdSimplex fun x ↦ ?_
  rw [toSSetObjEquiv_yonedaEquiv_singularSimplex]

/-- The continuous map underlying the face `δ i ≫ g` of a morphism `g : Δ[m + 1] ⟶ Sing X` is the
restriction of the continuous map underlying `g` to the facet opposite `i`. -/
@[simp]
lemma toSSetObjEquiv_yonedaEquiv_δ_comp_apply {X : TopCat.{u}} {m : ℕ}
    (g : Δ[m + 1] ⟶ TopCat.toSSet.obj X) (i : Fin (m + 2)) (z : StdSimplex ℝ (Fin (m + 1))) :
    X.toSSetObjEquiv _ (SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ g)) z =
      X.toSSetObjEquiv _ (SSet.yonedaEquiv g) (z.map i.succAbove) := by
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, TopCat.toSSetObjEquiv_δ_apply]

/-- The constant morphism `Δ[m] ⟶ Sing X` at the singular vertex of a point `x` is the constant
map to `x`. -/
@[simp]
lemma toSSetObjEquiv_yonedaEquiv_const_apply {X : TopCat.{u}} {m : ℕ} (x : X)
    (z : StdSimplex ℝ (Fin (m + 1))) :
    X.toSSetObjEquiv _ (SSet.yonedaEquiv
      (SSet.const (TopCat.toSSetObj₀Equiv.symm x) : Δ[m] ⟶ TopCat.toSSet.obj X)) z = x :=
  (rfl)

end TauCeti.TopCat

namespace SSet

variable {X Y : SSet.{u}}

/-- The point of the geometric realization `|X|` with barycentric coordinates `w` in the
realization of the `n`-simplex `x` of `X`: the value at `w` of the singular simplex
`(sSetTopAdj.unit.app X).app _ x` of `|X|`. -/
noncomputable def toTopObjMk {n : ℕ} (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    |X| :=
  TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app X).app _ x) w

/-- The point `toTopObjMk x w` is the value at `w` of the singular simplex of `|X|` given by `x`
under the unit of the adjunction. -/
lemma toTopObjMk_def {n : ℕ} (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopObjMk x w = TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app X).app _ x) w :=
  (rfl)

/-- The point of `|X|` given by an `n`-simplex depends continuously on its coordinates. -/
@[fun_prop]
lemma continuous_toTopObjMk {n : ℕ} (x : X _⦋n⦌) : Continuous (toTopObjMk x) :=
  (TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app X).app _ x)).continuous

/-- The realization of a map sends the point of a simplex to the point of its image. -/
@[simp]
lemma toTop_map_toTopObjMk (f : X ⟶ Y) {n : ℕ} (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    toTop.map f (toTopObjMk x w) = toTopObjMk (f.app _ x) w := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (sSetTopAdj.unit.naturality f) _) x
  dsimp at h
  rw [toTopObjMk, toTopObjMk, h, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
    ContinuousMap.comp_apply]

/-- The point of a face or degeneracy of a simplex is the point of the simplex with the
transported coordinates. -/
lemma toTopObjMk_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (m + 1))) :
    toTopObjMk (X.map θ.op x) w = toTopObjMk x (StdSimplex.map θ w) := by
  have h := ConcreteCategory.congr_hom ((sSetTopAdj.unit.app X).naturality θ.op) x
  dsimp at h
  rw [toTopObjMk, toTopObjMk, h, TopCat.toSSetObjEquiv_naturality_apply]

/-- The point of a face of a simplex is the point of the simplex with the transported
coordinates. -/
lemma toTopObjMk_δ {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopObjMk (X.δ i x) w = toTopObjMk x (StdSimplex.map (SimplexCategory.δ i) w) :=
  toTopObjMk_map (SimplexCategory.δ i) x w

/-- The value of a continuous map out of `|X|` at the point of a simplex is the value of the
corresponding singular simplex. -/
lemma apply_toTopObjMk {T : TopCat.{u}} (F : |X| ⟶ T) {n : ℕ} (x : X _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    F (toTopObjMk x w) = TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.homEquiv X T F).app _ x) w := by
  rw [Adjunction.homEquiv_unit, NatTrans.comp_app, ConcreteCategory.comp_apply,
    TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply, toTopObjMk]

/-- Two continuous maps out of `|X|` agree once they agree on the points of all simplices. -/
lemma toTop_hom_ext {T : TopCat.{u}} {g₁ g₂ : |X| ⟶ T}
    (h : ∀ (n : ℕ) (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))),
      g₁ (toTopObjMk x w) = g₂ (toTopObjMk x w)) : g₁ = g₂ := by
  apply (sSetTopAdj.homEquiv X T).injective
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with | _ n => ?_
  apply (T.toSSetObjEquiv _).injective
  ext w
  simp only [TypeCat.Fun.toFun_apply]
  rw [← apply_toTopObjMk, ← apply_toTopObjMk]
  exact h n x w

open Opposite in
/-- The singular simplex of the unit interval given by an `n`-simplex `α : ⦋n⦌ ⟶ ⦋1⦌` of `Δ[1]`
under `SSet.stdSimplex.toSSetObjI` is affine in barycentric coordinates: at `w` its value is the
total weight of the vertices that `α` sends to `1`. -/
lemma stdSimplex.coe_homeomorph_toSSetObjEquiv_toSSetObjI_app {n : ℕ}
    (α : (Δ[1] : SSet.{u}) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    (TopCat.I.homeomorph
        (TopCat.I.toSSetObjEquiv _ (stdSimplex.toSSetObjI.app (op ⦋n⦌) α) w) : ℝ) =
      (w.map (stdSimplex.objEquiv α)).weights 1 := by
  rw [stdSimplex.toSSetObjI, ← apply_toTopObjMk, toTopObjMk_def]
  have hunit := sSetTopAdj_unit_app_app_down Δ[1] (op ⦋n⦌) α
  rw [yonedaEquiv.symm_apply_eq.2
    (by rw [yonedaEquiv_map, Equiv.symm_apply_apply])] at hunit
  have hnat := SimplexCategory.toTopHomeo_naturality_apply.{u} (stdSimplex.objEquiv α)
    ((SimplexCategory.toTopHomeo ⦋n⦌).symm w)
  rw [Homeomorph.apply_symm_apply] at hnat
  -- Evaluate `hunit` at the point `ULift.up w` of `SimplexCategory.toTop.obj ⦋n⦌`; on the left
  -- this is the singular simplex at `w`, and `toTopSimplex.inv` sends it to `toTopHomeo.symm w`.
  rw [show TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app Δ[1]).app (op ⦋n⦌) α) w =
      toTop.map (stdSimplex.map (stdSimplex.objEquiv α)) ((SimplexCategory.toTopHomeo ⦋n⦌).symm w)
    from ConcreteCategory.congr_hom hunit (ULift.up w)]
  -- `toTopObjIsoI` is by definition `toTopHomeo ⦋1⦌` followed by `StdSimplex.homeomorphI` and the
  -- `ULift` of the unit interval, which `TopCat.I.homeomorph` removes.
  change ((StdSimplex.homeomorphI ((SimplexCategory.toTopHomeo ⦋1⦌) _)) : ℝ) = _
  rw [hnat]
  exact StdSimplex.homeomorphI_apply_coe _

/-- Realizing the classifying map `yonedaEquiv.symm σ : Δ[n] ⟶ X` of an `n`-simplex `σ` sends
the point with barycentric coordinates `w` to `SSet.toTopObjMk σ w`. -/
@[simp]
lemma toTop_map_yonedaEquiv_symm_toTopHomeo_symm {n : ℕ} (σ : X _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    toTop.map (yonedaEquiv.symm σ) (⦋n⦌.toTopHomeo.symm w) = toTopObjMk σ w := by
  rw [toTopObjMk_def]
  have hunit := sSetTopAdj_unit_app_app_down X (Opposite.op ⦋n⦌) σ
  exact (ConcreteCategory.congr_hom hunit (ULift.up w)).symm

/-- Realizing a simplicial face map `stdSimplex.δ j` acts on barycentric coordinates via
`StdSimplex.map j.succAbove`. -/
@[simp]
lemma toTopHomeo_toTop_map_δ {m : ℕ} (j : Fin (m + 2)) (z : |(Δ[m] : SSet.{u})|) :
    ⦋m + 1⦌.toTopHomeo (toTop.map (stdSimplex.δ j) z) =
      (⦋m⦌.toTopHomeo z).map j.succAbove :=
  SimplexCategory.toTopHomeo_naturality_apply (SimplexCategory.δ j) z

/-- The geometric realization of a standard simplex is compact. -/
instance compactSpace_toTop_stdSimplex (n : ℕ) : CompactSpace |(Δ[n] : SSet.{u})| :=
  (SimplexCategory.toTopHomeo.{u} ⦋n⦌).symm.compactSpace

/-- The geometric realization of a standard simplex is Hausdorff. -/
instance t2Space_toTop_stdSimplex (n : ℕ) : T2Space |(Δ[n] : SSet.{u})| :=
  (SimplexCategory.toTopHomeo.{u} ⦋n⦌).isEmbedding.t2Space

/-- The geometric realization of the empty subcomplex `⊥` of any simplicial set is initial in
`TopCat`. -/
noncomputable def isInitialToTopBot (X : SSet.{u}) :
    Limits.IsInitial |((⊥ : X.Subcomplex) : SSet.{u})| :=
  Limits.IsInitial.isInitialObj toTop _ Subcomplex.isInitialBot

end SSet

namespace Topology.IsInducing

open TauCeti.TopCat in
/-- A singular simplex of `X` is induced from `Y` along an inducing map `f : Y ⟶ X` exactly when
its image lies in the range of `f`. -/
lemma mem_range_toSSet_map_app_iff {X Y : TopCat.{u}} {f : Y ⟶ X} (hf : IsInducing f)
    (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj X).obj n) :
    σ ∈ Set.range ((TopCat.toSSet.map f).app n) ↔
      Set.range (X.toSSetObjEquiv n σ) ⊆ Set.range f := by
  constructor
  · rintro ⟨τ, rfl⟩
    rw [toSSetObjEquiv_toSSet_map_app, ContinuousMap.coe_comp, Set.range_comp]
    exact Set.image_subset_range _ _
  · intro h
    choose g hg using fun t ↦ h (Set.mem_range_self t)
    have hgc : Continuous g := hf.continuous_iff.mpr (by
      convert (X.toSSetObjEquiv n σ).continuous using 1
      exact funext hg)
    refine ⟨(Y.toSSetObjEquiv n).symm ⟨g, hgc⟩, ?_⟩
    rw [toSSet_map_app_toSSetObjEquiv_symm, Equiv.symm_apply_eq]
    ext t
    exact hg t

end Topology.IsInducing

namespace TopCat

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Convexity
open scoped Simplicial

/-- The singular functor's monoidal map evaluates to the actual pair of simplex values. -/
@[simp]
lemma toSSetObjEquiv_μ_apply {X Y : TopCat.{u}} {n : ℕ}
    (x : (TopCat.toSSet.obj X) _⦋n⦌) (y : (TopCat.toSSet.obj Y) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (dsimp% only [Monoidal.tensorObj_obj] (X ⊗ Y).toSSetObjEquiv _
      ((Functor.LaxMonoidal.μ TopCat.toSSet X Y).app _ (x, y)) w) =
        (X.toSSetObjEquiv _ x w, Y.toSSetObjEquiv _ y w) := by
  refine Prod.ext ?_ ?_
  · exact congrArg (fun f ↦ X.toSSetObjEquiv _ (f.app _ (x, y)) w)
      (Functor.Monoidal.μ_fst TopCat.toSSet X Y)
  · exact congrArg (fun f ↦ Y.toSSetObjEquiv _ (f.app _ (x, y)) w)
      (Functor.Monoidal.μ_snd TopCat.toSSet X Y)

/-- A classified singular simplex evaluates by precomposition with its vertex map. -/
@[simp]
lemma toSSetObjEquiv_yonedaEquiv_symm_app {X : TopCat.{u}} {p n : ℕ}
    (x : (TopCat.toSSet.obj X) _⦋p⦌) (f : (Δ[p] : SSet.{u}) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    X.toSSetObjEquiv _ ((SSet.yonedaEquiv.symm x).app _ f) w =
      X.toSSetObjEquiv _ x (w.map (SSet.stdSimplex.objEquiv f)) := by
  exact (congrArg (fun z : (TopCat.toSSet.obj X) _⦋n⦌ ↦ X.toSSetObjEquiv _ z w)
    (SSet.yonedaEquiv_symm_app x f)).trans
      (TopCat.toSSetObjEquiv_naturality_apply (SSet.stdSimplex.objEquiv f) x w)

end TopCat

namespace Homeomorph

/-! ### Singular simplices of homeomorphic spaces in different universes -/

open TopCat (toSSet ofHom)

universe w w' w''

variable {X : Type w} {Y : Type w'} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism `e : X ≃ₜ Y`, possibly between spaces in different universes, identifies the
singular simplices of `X` and `Y`: it sends `x` to `e ∘ x`
(`Homeomorph.toSSetObjEquiv_toSSetObjEquiv`). -/
noncomputable def toSSetObjEquiv (e : X ≃ₜ Y) (n : SimplexCategoryᵒᵖ) :
    (toSSet.obj (.of X)).obj n ≃ (toSSet.obj (.of Y)).obj n :=
  ((TopCat.of X).toSSetObjEquiv n).trans
    ((Homeomorph.continuousMapCongr (.refl _) e).trans ((TopCat.of Y).toSSetObjEquiv n).symm)

/-- The singular simplex of `Y` that corresponds to a singular simplex `x` of `X` under a
homeomorphism `e : X ≃ₜ Y` is `e ∘ x`. -/
@[simp]
theorem toSSetObjEquiv_toSSetObjEquiv (e : X ≃ₜ Y) (n : SimplexCategoryᵒᵖ)
    (x : (toSSet.obj (.of X)).obj n) :
    (TopCat.of Y).toSSetObjEquiv n (e.toSSetObjEquiv n x) =
      (ContinuousMap.mk e e.continuous).comp ((TopCat.of X).toSSetObjEquiv n x) := by
  rw [toSSetObjEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    Homeomorph.continuousMapCongr_apply]
  exact ContinuousMap.ext fun _ ↦ by simp

/-- The singular simplex of `X` that corresponds to a singular simplex `y` of `Y` under a
homeomorphism `e : X ≃ₜ Y` is `e⁻¹ ∘ y`. -/
@[simp]
theorem toSSetObjEquiv_toSSetObjEquiv_symm (e : X ≃ₜ Y) (n : SimplexCategoryᵒᵖ)
    (y : (toSSet.obj (.of Y)).obj n) :
    (TopCat.of X).toSSetObjEquiv n ((e.toSSetObjEquiv n).symm y) =
      (ContinuousMap.mk e.symm e.symm.continuous).comp ((TopCat.of Y).toSSetObjEquiv n y) := by
  obtain ⟨x, rfl⟩ := (e.toSSetObjEquiv n).surjective y
  rw [Equiv.symm_apply_apply, toSSetObjEquiv_toSSetObjEquiv]
  exact ContinuousMap.ext fun _ ↦ (e.symm_apply_apply _).symm

/-- The correspondence of singular simplices is compatible with faces and degeneracies. -/
theorem toSSetObjEquiv_map (e : X ≃ₜ Y) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (x : (toSSet.obj (.of X)).obj m) :
    e.toSSetObjEquiv n ((toSSet.obj (.of X)).map f x) =
      (toSSet.obj (.of Y)).map f (e.toSSetObjEquiv m x) := by
  refine ((TopCat.of Y).toSSetObjEquiv n).injective (ContinuousMap.ext fun t ↦ ?_)
  have hX := TopCat.toSSetObjEquiv_naturality_apply f.unop x t
  have hY := TopCat.toSSetObjEquiv_naturality_apply f.unop (e.toSSetObjEquiv m x) t
  rw [Quiver.Hom.op_unop] at hX hY
  rw [toSSetObjEquiv_toSSetObjEquiv, ContinuousMap.comp_apply, hX, hY,
    toSSetObjEquiv_toSSetObjEquiv, ContinuousMap.comp_apply]

/-- **Naturality of the correspondence of singular simplices.** If the homeomorphisms `e : X ≃ₜ Y`
and `e' : X' ≃ₜ Y'` carry the continuous map `f : X → X'` to `g : Y → Y'`, then the correspondences
of singular simplices carry the map of `f` to that of `g`. -/
theorem toSSetObjEquiv_naturality {X' : Type w} {Y' : Type w'} [TopologicalSpace X']
    [TopologicalSpace Y'] (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : C(X, X')) (g : C(Y, Y'))
    (h : ∀ x, e' (f x) = g (e x)) (n : SimplexCategoryᵒᵖ) (x : (toSSet.obj (.of X)).obj n) :
    e'.toSSetObjEquiv n ((toSSet.map (ofHom f)).app n x) =
      (toSSet.map (ofHom g)).app n (e.toSSetObjEquiv n x) := by
  refine ((TopCat.of Y').toSSetObjEquiv _).injective ?_
  rw [toSSetObjEquiv_toSSetObjEquiv, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
    TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, toSSetObjEquiv_toSSetObjEquiv]
  exact ContinuousMap.ext fun t ↦ h _

/-- For spaces in one universe, the correspondence of singular simplices is the map induced by the
homeomorphism. -/
theorem toSSetObjEquiv_eq_map {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (n : SimplexCategoryᵒᵖ) (x : (toSSet.obj (.of X)).obj n) :
    e.toSSetObjEquiv n x = (toSSet.map (ofHom ⟨e, e.continuous⟩)).app n x := by
  refine ((TopCat.of Y).toSSetObjEquiv _).injective ?_
  rw [toSSetObjEquiv_toSSetObjEquiv, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
    ConcreteCategory.hom_ofHom]

/-- The correspondence of singular simplices for the identity homeomorphism is the identity. -/
@[simp]
theorem toSSetObjEquiv_refl (n : SimplexCategoryᵒᵖ) :
    (Homeomorph.refl X).toSSetObjEquiv n = .refl _ := by
  refine Equiv.ext fun x ↦ ((TopCat.of X).toSSetObjEquiv n).injective ?_
  rw [toSSetObjEquiv_toSSetObjEquiv]
  exact ContinuousMap.ext fun _ ↦ by simp

/-- The correspondence of singular simplices for a composite of homeomorphisms is the composite of
the correspondences. -/
@[simp]
theorem toSSetObjEquiv_trans {Z : Type w''} [TopologicalSpace Z] (e : X ≃ₜ Y) (e' : Y ≃ₜ Z)
    (n : SimplexCategoryᵒᵖ) :
    (e.trans e').toSSetObjEquiv n = (e.toSSetObjEquiv n).trans (e'.toSSetObjEquiv n) := by
  refine Equiv.ext fun x ↦ ((TopCat.of Z).toSSetObjEquiv n).injective ?_
  rw [Equiv.trans_apply, toSSetObjEquiv_toSSetObjEquiv, toSSetObjEquiv_toSSetObjEquiv,
    toSSetObjEquiv_toSSetObjEquiv]
  exact ContinuousMap.ext fun _ ↦ e.trans_apply e' _

/-- The correspondence of singular simplices for the inverse of a homeomorphism is the inverse of
the correspondence. -/
@[simp]
theorem toSSetObjEquiv_symm (e : X ≃ₜ Y) (n : SimplexCategoryᵒᵖ) :
    e.symm.toSSetObjEquiv n = (e.toSSetObjEquiv n).symm := by
  refine Equiv.ext fun y ↦ ((TopCat.of X).toSSetObjEquiv n).injective ?_
  rw [toSSetObjEquiv_toSSetObjEquiv, toSSetObjEquiv_toSSetObjEquiv_symm]

end Homeomorph
