/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Analysis.Convex.Combination

/-!
# Linear extension of vertex data over a realization

A family `p : ι → E` of points of a real vector space, indexed by the vertices of an abstract
simplicial complex `K`, extends to the map `K.linearExtension p : |K| → E` sending a point with
barycentric coordinates `x` to the combination `∑ v, x v • p v`. It takes the value `p v` at the
vertex `v`, is linear in barycentric coordinates on every closed simplex, and is continuous as soon
as addition and real scalar multiplication on `E` are.

This is the common construction behind secant maps of maps out of a realization, where
`p = f ∘ vertex K`, and behind the comparison map from the realization of the vertex scheme of a
geometric complex to its ambient space, where `p` is the inclusion of the vertices.

An injective linear extension is affinely independent on every face: it is injective on the
closed simplex of the face, so it carries the affinely independent vertices of that simplex to
affinely independent points. When the values are points of another realization `|L|`, they are
then linearly independent, since they lie on the hyperplane of coordinate sum `1`, and the
extension does not lower dimensions: its value at `x` has at least as many nonzero barycentric
coordinates as `x`. This applies to homeomorphisms of realizations which are linear on simplices,
such as the canonical homeomorphism of a subdivision.

## Main definitions

* `AbstractSimplicialComplex.linearExtension K p`: the extension of `p` linear in barycentric
  coordinates on every closed simplex.
* `AbstractSimplicialComplex.StandardSimplex.linearExtension`: the map between closed simplices
  which is linear in barycentric coordinates with prescribed values at the vertices.
* `AbstractSimplicialComplex.secantMap K f`: the secant map of `f : Realization K → E`, the
  linear extension of its values at the vertices.

## Main results

* `AbstractSimplicialComplex.linearExtension_eq_fintype_linearCombination`: on a finite vertex
  type the extension is the restriction of a linear map of the coordinate space.
* `AbstractSimplicialComplex.linearExtension_vertex`: the extension takes the value `p v` at the
  vertex `v`.
* `AbstractSimplicialComplex.injOn_linearCombination_space`,
  `AbstractSimplicialComplex.injective_of_injective_linearExtension`: injectivity of the extension
  passes to the linear combination of `p` on the standard geometric complex and to `p` itself.
* `AbstractSimplicialComplex.linearExtension_eq_sum`: on a finite vertex type the extension is
  the combination `∑ v, x v • p v` over all vertices.
* `AffineBasis.coord_linearExtension`: the linear extension of an affine basis preserves
  barycentric coordinates.
* `AbstractSimplicialComplex.linearExtension_faceInclusion`: on a closed simplex the extension is
  the combination of the values of `p` at its vertices.
* `AbstractSimplicialComplex.range_linearExtension_comp_faceInclusion`: the image of a closed
  simplex is the convex hull of the vertex data on that face.
* `Convex.linearExtension_mem`: the extension stays in every
  convex set containing the vertex data on the support of the point.
* `AbstractSimplicialComplex.eq_linearExtension`: uniqueness from the formula on each closed face.
* `AbstractSimplicialComplex.eq_linearExtension_of_support_subset`: the formula on one closed face
  gives agreement with the linear extension on all of its faces.
* `AbstractSimplicialComplex.comp_realizationMap_eq_linearExtension`: a map agreeing with the
  linear extension on the polyhedron of a subcomplex is, read on that subcomplex, its linear
  extension there.
* `AbstractSimplicialComplex.continuous_linearExtension`: the extension is continuous.
* `AbstractSimplicialComplex.secantMap_linearExtension`: taking the secant map fixes linear
  extensions.
* `AbstractSimplicialComplex.eq_secantMap`: a map that is linear in barycentric coordinates on
  every closed simplex, with the same vertex values as `f`, is the secant map of `f`.
* `AbstractSimplicialComplex.secantMap_eq_self_iff`: a map is its own secant map exactly when it is
  linear in barycentric coordinates on every closed simplex.
* `Convex.secantMap_mem`: the secant map at a point stays in
  every convex set containing the values at the vertices of its carrier.
* `AbstractSimplicialComplex.lineMap_secantMap_faceInclusion_eq_sum`: interpolating a map with its
  secant map by a cut-off gives a map linear on every closed simplex on which the cut-off is one.
* `AbstractSimplicialComplex.affineIndependent_of_injective_linearExtension`: an injective linear
  extension is affinely independent on every face.
* `AbstractSimplicialComplex.linearIndependent_of_injective_linearExtension`: with values in a
  realization, it is linearly independent on every face.
* `AbstractSimplicialComplex.support_linearExtension`: with values in a realization, the support
  of the extension at a point is the union of the supports of the values at its carrier vertices.
* `AbstractSimplicialComplex.iff_forall_mem_support_of_val_eq_linearExtension`: a property of
  points of `|L|` decided by the vertices of their carriers stays so after pulling back along a map
  `|K| → |L|` linear on every closed simplex.
* `AbstractSimplicialComplex.card_support_le_card_support_linearExtension`: an injective linear
  extension into a realization does not lower the number of barycentric coordinates.

Naturality under simplicial maps is proved in
`TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map`.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2 (simplicial maps and their linear extensions).
-/

public section

noncomputable section

open Set Function TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*} {E : Type*} [AddCommMonoid E] [Module ℝ E] (K : AbstractSimplicialComplex ι)

/-- The extension of vertex data `p : ι → E` over the realization of `K`, sending a point with
barycentric coordinates `x` to the combination `∑ v, x v • p v`. -/
def linearExtension (p : ι → E) (x : Realization K) : E :=
  Finsupp.linearCombination ℝ p x.val

variable {K}

/-- The linear extension evaluates the barycentric coordinates as a linear combination of the
vertex data. -/
theorem linearExtension_apply (p : ι → E) (x : Realization K) :
    K.linearExtension p x = Finsupp.linearCombination ℝ p x.val :=
  (rfl)

/-- On a finite vertex type, the linear extension is the restriction of the linear map
`y ↦ ∑ v, y v • p v` of the coordinate space `ι → ℝ`. -/
theorem linearExtension_eq_fintype_linearCombination [Fintype ι] (p : ι → E)
    (x : Realization K) :
    K.linearExtension p x = Fintype.linearCombination ℝ p (x.val : ι → ℝ) := by
  rw [linearExtension_apply, ← Finsupp.linearCombination_eq_fintype_linearCombination_apply]
  congr 1
  ext
  simp

/-- The linear extension takes the value `p v` at the vertex `v`. -/
@[simp]
theorem linearExtension_vertex (p : ι → E) (v : ι) : K.linearExtension p (vertex K v) = p v := by
  simp [linearExtension_apply]

/-- If the linear extension of `p` over `|K|` is injective, then so is the linear combination
of `p` on the underlying space of the standard geometric complex of `K`. -/
theorem injOn_linearCombination_space {p : ι → E} (hp : Injective (K.linearExtension p)) :
    InjOn (Finsupp.linearCombination ℝ p) K.standardGeometricComplex.space :=
  fun x hx y hy hxy => congrArg Subtype.val (hp (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) <| by
    rwa [linearExtension_apply, linearExtension_apply])

/-- If the linear extension of `p` over `|K|` is injective, then so is `p`. -/
theorem injective_of_injective_linearExtension {p : ι → E}
    (hp : Injective (K.linearExtension p)) : Injective p := fun v w hvw =>
  K.vertex_injective <| hp <| by rw [linearExtension_vertex, linearExtension_vertex, hvw]

/-- If the barycentric support of a point lies in a finite vertex set `σ`, the linear extension
at that point is the combination of the values of `p` at the vertices of `σ`. -/
theorem linearExtension_eq_sum_of_support_subset (p : ι → E) {σ : Finset ι} {x : Realization K}
    (hx : x.val.support ⊆ σ) : K.linearExtension p x = ∑ a : σ, x.val a • p a := by
  rw [linearExtension_apply, Finsupp.linearCombination_apply_of_mem_supported ℝ hx]
  exact (Finset.sum_coe_sort σ fun a => x.val a • p a).symm

/-- On a finite vertex type, the linear extension is the combination of the values of `p` at all
vertices, weighted by the barycentric coordinates. -/
theorem linearExtension_eq_sum [Fintype ι] (p : ι → E) (x : Realization K) :
    K.linearExtension p x = ∑ j, x.val j • p j := by
  rw [linearExtension_apply, Finsupp.linearCombination_apply_of_mem_supported ℝ (s := .univ)
    (by simp)]

/-- The linear extension of an affine basis `b` sends a point to the point whose barycentric
coordinates with respect to `b` are those of the point. -/
@[simp]
theorem _root_.AffineBasis.coord_linearExtension {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : AffineBasis ι ℝ V) (x : Realization K) (i : ι) :
    b.coord i (K.linearExtension b x) = x.val i := by
  classical
  have hsum := Realization.sum_eq_one_of_support_subset K x subset_rfl
  rw [linearExtension_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    ← Finset.affineCombination_eq_linear_combination _ _ _ hsum]
  by_cases hi : i ∈ x.val.support
  · exact b.coord_apply_combination_of_mem hi hsum
  · rw [b.coord_apply_combination_of_notMem hi hsum, Finsupp.notMem_support_iff.mp hi]

/-- On a closed simplex `σ`, the linear extension is the combination of the values of `p` at the
vertices of `σ`, weighted by the barycentric coordinates. -/
theorem linearExtension_faceInclusion (p : ι → E) (σ : Face K) (x : StandardSimplex σ.val) :
    K.linearExtension p (faceInclusion K σ x) = ∑ a : σ.val, x.val a • p a := by
  have hx := (mem_range_faceInclusion_iff K σ _).mp (Set.mem_range_self x)
  rw [linearExtension_eq_sum_of_support_subset p hx, faceInclusion_val]

/-- The image of a closed simplex under the linear extension is the convex hull of the
vertex data on that face. -/
theorem range_linearExtension_comp_faceInclusion (p : ι → E) (σ : Face K) :
    range (K.linearExtension p ∘ faceInclusion K σ) =
      convexHull ℝ (range fun a : σ.val => p a) := by
  rw [← Finset.range_linearCombination_standardSimplex]
  exact congrArg range (funext fun x => by
    rw [comp_apply, linearExtension_faceInclusion, Fintype.linearCombination_apply])

/-- The linear extension takes values in every convex set containing the vertex data on the
support of the point: its value is a convex combination of these data. -/
theorem _root_.Convex.linearExtension_mem {S : Set E}
    (hS : Convex ℝ S) {p : ι → E} {x : Realization K}
    (hp : ∀ v ∈ x.val.support, p v ∈ S) : K.linearExtension p x ∈ S := by
  -- `Convex.sum_mem` is stated for additive groups; a real module is one, with `-y = (-1) • y`.
  let : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  rw [linearExtension_apply, Finsupp.linearCombination_apply, Finsupp.sum]
  exact hS.sum_mem (fun v _ => Realization.nonneg K x v)
    (Realization.sum_eq_one_of_support_subset K x subset_rfl) hp

/-- The linear extension of vertex data into a space with continuous addition and continuous real
scalar multiplication is continuous for the weak topology on the realization. -/
theorem continuous_linearExtension [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (p : ι → E) : Continuous (K.linearExtension p) := by
  refine continuous_iff_faceInclusion.mpr fun σ => ?_
  have hcoord (a : ι) : Continuous fun x : StandardSimplex σ.val => x.val a :=
    (continuous_apply a).comp continuous_induced_dom
  simp_rw [comp_def, linearExtension_faceInclusion]
  exact continuous_finsetSum _ fun a _ => (hcoord a).smul continuous_const

/-- The map from the closed simplex on `σ` to the closed simplex on `τ` which is linear in
barycentric coordinates and takes the value `p a` at the vertex `a ∈ σ`. -/
def StandardSimplex.linearExtension {κ : Type*} {σ : Finset ι} {τ : Finset κ} (p : ι → κ →₀ ℝ)
    (hp : ∀ a ∈ σ, p a ∈ convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (τ : Set κ))) :
    C(StandardSimplex σ, StandardSimplex τ) where
  toFun x := ⟨Finsupp.linearCombination ℝ p x.val, by
    simp only [Finsupp.linearCombination_apply, Finset.coe_image]
    exact (convex_convexHull ℝ _).sum_mem (fun a _ ↦ x.nonneg a) x.sum_eq_one
      fun a ha ↦ hp a (x.support_subset ha)⟩
  continuous_toFun := by
    refine continuous_induced_rng.2 (continuous_pi fun v ↦ ?_)
    have (x : StandardSimplex σ) : Finsupp.linearCombination ℝ p x.val v =
        ∑ a ∈ σ, x.val a * p a v := by
      rw [Finsupp.linearCombination_apply_of_mem_supported ℝ x.support_subset]
      simp
    simp only [comp_def, this]
    exact continuous_finsetSum _ fun a _ ↦
      ((continuous_apply a).comp (f := fun x : StandardSimplex σ ↦ (x.val : ι → ℝ))
        continuous_induced_dom).mul continuous_const

/-- In barycentric coordinates, `StandardSimplex.linearExtension p` is the linear combination of the
values `p a`. -/
@[simp]
theorem StandardSimplex.coe_linearExtension_apply {κ : Type*} {σ : Finset ι} {τ : Finset κ}
    (p : ι → κ →₀ ℝ)
    (hp : ∀ a ∈ σ, p a ∈ convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (τ : Set κ)))
    (x : StandardSimplex σ) :
    (StandardSimplex.linearExtension p hp x : κ →₀ ℝ) = Finsupp.linearCombination ℝ p x.val :=
  (rfl)

/-- A map with the barycentric formula on one closed face `σ` agrees with the linear extension of
the vertex data at every point whose barycentric support lies in `σ`, so in particular on the
closed simplices of all faces of `σ`. -/
theorem eq_linearExtension_of_support_subset {p : ι → E} {g : Realization K → E} {σ : Face K}
    (hg : ∀ x : StandardSimplex σ.val, g (faceInclusion K σ x) = ∑ a : σ.val, x.val a • p a)
    {y : Realization K} (hy : y.val.support ⊆ σ.val) : g y = K.linearExtension p y := by
  obtain ⟨x, rfl⟩ := (mem_range_faceInclusion_iff K σ y).2 hy
  rw [hg, linearExtension_faceInclusion]

/-- A map with the prescribed barycentric formula on each closed face is the linear extension
of its vertex data. -/
theorem eq_linearExtension {p : ι → E} {g : Realization K → E}
    (hg : ∀ (σ : Face K) (x : StandardSimplex σ.val),
      g (faceInclusion K σ x) = ∑ a : σ.val, x.val a • p a) :
    g = K.linearExtension p :=
  funext fun x => eq_linearExtension_of_support_subset (hg (carrier K x)) (carrier_val K x).ge

/-- If `g : |K| → E` agrees with the linear extension of `p` at every point carried by a face of a
subcomplex `L`, then `g`, read on `|L|` through the inclusion, is the linear extension of `p` over
`|L|`. -/
theorem comp_realizationMap_eq_linearExtension {L : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ι → E} {g : Realization K → E}
    (hg : ∀ y : Realization K, y.val.support ∈ L → g y = K.linearExtension p y) :
    g ∘ realizationMap hLK = L.linearExtension p := by
  funext x
  rw [comp_apply, hg _ (by simpa only [realizationMap_val] using support_mem L x),
    linearExtension_apply, linearExtension_apply, realizationMap_val]

variable (K)

/-- The secant map of `f : |K| → E`: the map which agrees with `f` at the vertices of `K` and is
linear in barycentric coordinates on every closed simplex, the linear extension of the values of
`f` at the vertices. -/
def secantMap (f : Realization K → E) (x : Realization K) : E :=
  K.linearExtension (fun v => f (vertex K v)) x

variable {K}

/-- The secant map evaluates a point of the realization as the combination, with its
barycentric coordinates as weights, of the values of `f` at the vertices. -/
theorem secantMap_apply (f : Realization K → E) (x : Realization K) :
    K.secantMap f x = x.val.sum fun v t => t • f (vertex K v) :=
  (linearExtension_apply _ x).trans (Finsupp.linearCombination_apply ℝ x.val)

/-- The secant map agrees with `f` at every vertex. -/
@[simp]
theorem secantMap_vertex (f : Realization K → E) (v : ι) :
    K.secantMap f (vertex K v) = f (vertex K v) :=
  linearExtension_vertex _ v

/-- On a closed simplex `σ`, the secant map is the combination of the values of `f` at the
vertices of `σ`, weighted by the barycentric coordinates. -/
theorem secantMap_faceInclusion (f : Realization K → E) (σ : Face K) (x : StandardSimplex σ.val) :
    K.secantMap f (faceInclusion K σ x) = ∑ a : σ.val, x.val a • f (vertex K a) :=
  linearExtension_faceInclusion _ σ x

/-- The secant map is continuous. -/
theorem continuous_secantMap [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (f : Realization K → E) : Continuous (K.secantMap f) :=
  continuous_linearExtension _

/-- The secant map of a linear extension is that extension. -/
@[simp]
theorem secantMap_linearExtension (p : ι → E) :
    K.secantMap (K.linearExtension p) = K.linearExtension p := by
  funext x
  simp only [secantMap, linearExtension_vertex]

/-- Taking secant maps is idempotent. -/
@[simp]
theorem secantMap_secantMap (f : Realization K → E) :
    K.secantMap (K.secantMap f) = K.secantMap f :=
  secantMap_linearExtension _

/-- **Uniqueness of secant maps.** A map that is linear in barycentric coordinates on every closed
simplex, and agrees with `f` at the vertices, is the secant map of `f`. -/
theorem eq_secantMap {f g : Realization K → E}
    (hg : ∀ (σ : Face K) (x : StandardSimplex σ.val),
      g (faceInclusion K σ x) = ∑ a : σ.val, x.val a • g (vertex K a))
    (hfg : ∀ v : ι, g (vertex K v) = f (vertex K v)) :
    g = K.secantMap f :=
  eq_linearExtension fun σ x => by simp only [hg, hfg]

/-- A map is its own secant map exactly when it is linear in barycentric coordinates on every
closed simplex. -/
theorem secantMap_eq_self_iff {g : Realization K → E} :
    K.secantMap g = g ↔ ∀ (σ : Face K) (x : StandardSimplex σ.val),
      g (faceInclusion K σ x) = ∑ a : σ.val, x.val a • g (vertex K a) :=
  ⟨fun h σ x => by
    conv_lhs => rw [← h]
    exact secantMap_faceInclusion g σ x,
   fun hg => (eq_secantMap hg fun _ => rfl).symm⟩

/-- The secant map of `f` at `x` lies in every convex set containing the values of `f` at the
vertices of the carrier of `x`. -/
theorem _root_.Convex.secantMap_mem {S : Set E}
    (hS : Convex ℝ S) {f : Realization K → E} {x : Realization K}
    (hf : ∀ v ∈ x.val.support, f (vertex K v) ∈ S) : K.secantMap f x ∈ S :=
  hS.linearExtension_mem hf

/-- Interpolating a map `f` with its secant map by a function `φ`, as
`AffineMap.lineMap (f x) (K.secantMap f x) (φ x)`, gives a map which is linear in barycentric
coordinates on every closed simplex on which `φ = 1`: there it is the secant map. -/
theorem lineMap_secantMap_faceInclusion_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : Realization K → E} {φ : Realization K → ℝ} (σ : Face K)
    (hφ : ∀ y ∈ range (faceInclusion K σ), φ y = 1) (x : StandardSimplex σ.val) :
    AffineMap.lineMap (f (faceInclusion K σ x)) (K.secantMap f (faceInclusion K σ x))
        (φ (faceInclusion K σ x)) =
      ∑ a : σ.val, x.val a •
        AffineMap.lineMap (f (vertex K a)) (K.secantMap f (vertex K a)) (φ (vertex K a)) := by
  have hv (a : σ.val) : φ (vertex K a) = 1 :=
    hφ _ ((mem_range_faceInclusion_iff K σ _).mpr (by simp))
  simp [hφ _ (mem_range_self x), hv, secantMap_faceInclusion]

/-! ### Injective linear extensions -/

section Injective

/-- **An injective linear extension is affinely independent on faces.** If the linear extension
of `p` over `|K|` is injective, the values of `p` at the vertices of each face of `K` are affinely
independent: the linear combination of `p` is injective on the closed simplex of the face, so it
carries the affinely independent coordinate vectors of the face to affinely independent points. -/
theorem affineIndependent_of_injective_linearExtension {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : ι → E} (hp : Injective (K.linearExtension p)) {σ : Finset ι} (hσ : σ ∈ K) :
    AffineIndependent ℝ fun v : σ => p v := by
  classical
  have hind : AffineIndependent ℝ fun v : σ => Finsupp.single (v : ι) (1 : ℝ) :=
    ((Finsupp.basisSingleOne (R := ℝ) (ι := ι)).linearIndependent.comp _
      Subtype.val_injective).affineIndependent
  have hsub : convexHull ℝ (Set.range fun v : σ => Finsupp.single (v : ι) (1 : ℝ)) ⊆
      (standardGeometricComplex K).space := by
    refine (convexHull_mono ?_).trans (Geometry.SimplicialComplex.convexHull_subset_space
      (image_single_mem_standardGeometricComplex_faces hσ))
    rintro _ ⟨v, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ v.property)
  have h := hind.map_of_injOn_convexHull (Finsupp.linearCombination ℝ p).toAffineMap
    ((injOn_linearCombination_space hp).mono hsub)
  convert h using 1
  ext v
  simp

variable {κ : Type*} {L : AbstractSimplicialComplex κ}

/-- **An injective linear extension into a realization is linearly independent on faces.** If the
linear extension over `|K|` of points `p v` of `|L|` is injective, the points `p v` at the vertices
of each face of `K` are linearly independent in `κ →₀ ℝ`: they are affinely independent, and they
lie on the affine hyperplane of coordinate sum `1`, which does not pass through `0`. -/
theorem linearIndependent_of_injective_linearExtension {p : ι → Realization L}
    (hp : Injective (K.linearExtension fun v => (p v : κ →₀ ℝ))) {σ : Finset ι} (hσ : σ ∈ K) :
    LinearIndependent ℝ fun v : σ => (p v : κ →₀ ℝ) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- The coordinate sum is linear and equal to `1` at every point of `|L|`, so `∑ g = 0`.
  have hsum : ∑ v, g v = 0 := by
    have h := congrArg (Finsupp.linearCombination ℝ fun _ : κ => (1 : ℝ)) hg
    simpa [map_sum, Finsupp.linearCombination_apply, Realization.sum_eq_one] using h
  have h := (affineIndependent_iff_of_fintype ℝ _).1
    (affineIndependent_of_injective_linearExtension hp hσ) g hsum
  rw [Finset.weightedVSub_eq_linear_combination _ hsum] at h
  exact h hg

/-- If the linear extension over `|K|` of points `p v` of `|L|` takes the value `y` at `x`, the
support of `y` contains the support of each `p v` with `v` in the support of `x`: the barycentric
coordinates are nonnegative. -/
theorem support_subset_support_linearExtension (p : ι → Realization L) {x : Realization K} {v : ι}
    (hv : v ∈ x.val.support) :
    (p v : κ →₀ ℝ).support ⊆ (K.linearExtension (fun v => (p v : κ →₀ ℝ)) x).support := by
  intro u hu
  rw [Finsupp.mem_support_iff] at hu ⊢
  have hle : x.val v * (p v : κ →₀ ℝ) u ≤
      ∑ w ∈ x.val.support, x.val w * (p w : κ →₀ ℝ) u :=
    Finset.single_le_sum (f := fun w => x.val w * (p w : κ →₀ ℝ) u)
      (fun w _ => mul_nonneg (Realization.nonneg K x w) (Realization.nonneg L (p w) u)) hv
  have hpos : 0 < x.val v * (p v : κ →₀ ℝ) u :=
    mul_pos (Realization.pos_of_mem_support K x hv)
      ((Realization.nonneg L (p v) u).lt_of_ne' hu)
  rw [linearExtension_apply, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  exact (hpos.trans_le hle).ne'

/-- The support of a barycentric linear extension of realization points is the union of the
supports of the points at vertices of positive weight. There is no cancellation, since all
barycentric coordinates are nonnegative. -/
theorem support_linearExtension (p : ι → Realization L) (x : Realization K) [DecidableEq κ] :
    (K.linearExtension (fun v => (p v).val) x).support =
      x.val.support.biUnion (fun v => (p v).val.support) := by
  refine Finset.Subset.antisymm ?_ fun v hv => ?_
  · rw [linearExtension_apply, Finsupp.linearCombination_apply]
    exact Finsupp.support_sum.trans (Finset.biUnion_mono fun _ _ => Finsupp.support_smul)
  · obtain ⟨u, hu, hv⟩ := Finset.mem_biUnion.mp hv
    exact support_subset_support_linearExtension p hu hv

/-- **Vertex-determined properties pull back along simplexwise linear maps.** Let `P` be a
property of the points of `|L|` which holds at a point exactly when it holds at every vertex of its
carrier, such as membership in the realization of a full subcomplex. If `φ : |K| → |L|` is linear
in barycentric coordinates on every closed simplex, its value at `x` being the linear extension of
its values at the vertices, then `P ∘ φ` holds at a point of `|K|` exactly when it holds at every
vertex of its carrier. -/
theorem iff_forall_mem_support_of_val_eq_linearExtension
    {P : Realization L → Prop} (hP : ∀ y, P y ↔ ∀ u ∈ y.val.support, P (vertex L u))
    {φ : Realization K → Realization L}
    (hφ : ∀ x, (φ x).val = K.linearExtension (fun v => (φ (vertex K v)).val) x)
    (x : Realization K) :
    P (φ x) ↔ ∀ v ∈ x.val.support, P (φ (vertex K v)) := by
  classical
  rw [hP, hφ, support_linearExtension]
  constructor
  · exact fun h v hv => (hP _).mpr fun u hu => h u (Finset.mem_biUnion.mpr ⟨v, hv, hu⟩)
  · intro h u hu
    obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp hu
    exact (hP _).mp (h v hv) u hu

/-- **An injective linear extension does not lower dimensions.** If the linear extension over
`|K|` of points of `|L|` is injective, the support of its value at `x` has at least as many
elements as the support of `x`: the images of the vertices of the carrier of `x` are linearly
independent vectors supported on the support of the value. -/
theorem card_support_le_card_support_linearExtension {p : ι → Realization L}
    (hp : Injective (K.linearExtension fun v => (p v : κ →₀ ℝ))) (x : Realization K) :
    x.val.support.card ≤ (K.linearExtension (fun v => (p v : κ →₀ ℝ)) x).support.card := by
  classical
  set T := (K.linearExtension (fun v => (p v : κ →₀ ℝ)) x).support
  -- Restricting the images of the vertices of the carrier to coordinates in `T` keeps them
  -- linearly independent, since they are supported in `T`.
  let r : (κ →₀ ℝ) →ₗ[ℝ] (T → ℝ) := (LinearMap.funLeft ℝ ℝ ((↑) : T → κ)).comp Finsupp.lcoeFun
  have hli : LinearIndependent ℝ (r ∘ fun v : x.val.support => (p v : κ →₀ ℝ)) :=
    (linearIndependent_of_injective_linearExtension hp (support_mem K x)).map (by
      rw [Submodule.disjoint_def]
      intro f hf hrf
      have hfT : (f.support : Set κ) ⊆ T := by
        refine (Finsupp.mem_supported ℝ f).1 ((Submodule.span_le.2 ?_) hf)
        rintro _ ⟨v, rfl⟩
        exact (Finsupp.mem_supported ℝ _).2
          (Finset.coe_subset.2 (support_subset_support_linearExtension p v.property))
      ext u
      by_cases hu : u ∈ T
      · exact congrFun (LinearMap.mem_ker.1 hrf) ⟨u, hu⟩
      · exact Finsupp.notMem_support_iff.1 fun h => hu (hfT h))
  simpa using LinearIndependent.fintype_card_le_finrank hli

end Injective

end AbstractSimplicialComplex
