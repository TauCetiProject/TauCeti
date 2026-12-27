/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import Mathlib.SetTheory.Cardinal.Embedding
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.OrderComplex.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Iterated.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.NDRPair
import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.Topology.Homotopy.Extension.Collapse

/-!
# Polyhedral models of spaces

Every space `Y` receives a weak homotopy equivalence from a polyhedron, the realization of an
abstract simplicial complex with the weak topology. Consequently a space has CW type if and only if
it is homotopy equivalent to a polyhedron.

The complex is the order complex of the poset `P` of singular simplices `σ : Δ^A → Y` whose vertices
are labelled by a finite nonempty set `A` of natural numbers, ordered by restriction to faces. Its
simplices are the chains `σ₀ < ⋯ < σₖ`. The map `|P| → Y` sends the vertex `σᵢ` of this simplex to
the barycentre of the face `Aᵢ` of `Δ^Aₖ`, extends linearly, and applies `σₖ`.

A map `ψ : |L| → Y` from a polyhedron with vertices labelled by natural numbers lifts strictly to
`|P|`, by the restrictions of `ψ` to the faces of `L` and barycentric subdivision. This gives
surjectivity on homotopy groups. For injectivity, a map from a finite polyhedron to `|P|` is
simplicial up to subdivision and homotopy, and a simplicial map `f : L → P` is homotopic to the lift
of its composite with `|P| → Y` when the labels are chosen away from those of the simplices `f w`:
both are below a third map, defined on the disjoint unions of the labels.

## Main results

* `TauCeti.exists_isWeakHomotopyEquivalence_realization_orderComplex`: every space is the target of
  a weak homotopy equivalence from the realization of an order complex.
* `TauCeti.cwType_iff_exists_homotopyEquiv_realization`: a space has CW type if and only if it is
  homotopy equivalent to the realization of an abstract simplicial complex.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 2C.5, for the comparison of CW complexes with simplicial complexes.
* J. Milnor, *On spaces having the homotopy type of a CW-complex*, Trans. Amer. Math. Soc. 90
  (1959), 272–280, Theorem 2.
-/

open Set AbstractSimplicialComplex AbstractSimplicialComplex.Realization Topology
open scoped ContinuousMap
open PreAbstractSimplicialComplex (SimplicialMap)
open TauCeti.AbstractSimplicialComplex (orderComplex orderComplexMap)
open TauCeti.SetLike (Face)

universe u v

noncomputable section

namespace TauCeti

attribute [local instance] Classical.decEq

/-! ### The poset of labelled simplices -/

-- The labels are natural numbers in the end. They are kept in a general type `N` so that all
-- decidability instances in closed simplices are the classical ones of `StandardSimplex`.
variable {N : Type} {Y : Type u} [TopologicalSpace Y]

variable (N Y) in
/-- A singular simplex of `Y` of any dimension, with vertices labelled by a finite nonempty set of
elements of `N`: a map to `Y` from the closed simplex on that set. -/
structure LabelledSimplex where
  /-- The set of labels. -/
  verts : Finset N
  nonempty : verts.Nonempty
  /-- The singular simplex. -/
  map : C(StandardSimplex verts, Y)

namespace LabelledSimplex

/-- The closed simplex on `s`, as a set of vectors of barycentric coordinates. -/
abbrev hull (s : Finset N) : Set (N →₀ ℝ) :=
  convexHull ℝ (s.image (fun v => Finsupp.single v (1 : ℝ)) : Set (N →₀ ℝ))

theorem hull_mono {s t : Finset N} (h : s ⊆ t) : hull s ⊆ hull t :=
  convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image h))

/-- Labelled simplices are ordered by restriction to faces. -/
instance : PartialOrder (LabelledSimplex N Y) where
  le A B := ∃ h : A.verts ⊆ B.verts, ∀ x : StandardSimplex A.verts,
    B.map ⟨x.val, hull_mono h x.property⟩ = A.map x
  le_refl A := ⟨subset_rfl, fun _ ↦ rfl⟩
  le_trans A B C h₁ h₂ := ⟨h₁.1.trans h₂.1, fun x ↦ (h₂.2 _).trans (h₁.2 x)⟩
  le_antisymm A B h₁ h₂ := by
    obtain ⟨s, hs, f⟩ := A
    obtain ⟨t, ht, g⟩ := B
    obtain rfl : s = t := h₁.1.antisymm h₂.1
    congr
    exact ContinuousMap.ext fun x ↦ (h₁.2 x).symm

theorem le_def {A B : LabelledSimplex N Y} : A ≤ B ↔ ∃ h : A.verts ⊆ B.verts,
    ∀ x : StandardSimplex A.verts, B.map ⟨x.val, hull_mono h x.property⟩ = A.map x := Iff.rfl

/-- The set of labels, as a face of the full simplex on `N`. -/
def face (A : LabelledSimplex N Y) : Face (⊤ : AbstractSimplicialComplex N) :=
  ⟨A.verts, AbstractSimplicialComplex.mem_top_iff.2 A.nonempty⟩

/-- The barycentre of the closed simplex on which `A` is defined. -/
def bary (A : LabelledSimplex N Y) : N →₀ ℝ :=
  faceBarycenter (⊤ : AbstractSimplicialComplex N) A.face

theorem bary_mem (A : LabelledSimplex N Y) : A.bary ∈ hull A.verts :=
  faceBarycenter_mem ⊤ A.face

/-- The polyhedron of the poset of labelled simplices of `Y`. Its points are convex combinations of
chains of labelled simplices. -/
abbrev Model (N : Type) (Y : Type u) [TopologicalSpace Y] : Type u :=
  Realization (orderComplex (LabelledSimplex N Y))

/-- A point of `Model N Y`, a convex combination of labelled simplices `A`, gives the same
convex combination of the barycentres of the `A`. -/
abbrev point (x : Model N Y) : N →₀ ℝ :=
  (orderComplex (LabelledSimplex N Y)).linearExtension bary x

theorem point_mem {x : Model N Y} {B : LabelledSimplex N Y}
    (h : ∀ A ∈ x.val.support, A ≤ B) : point x ∈ hull B.verts :=
  (convex_convexHull ℝ _).linearExtension_mem fun A hA ↦ hull_mono (h A hA).1 A.bary_mem

theorem exists_isGreatest_support (x : Model N Y) :
    ∃ A, IsGreatest (x.val.support : Set (LabelledSimplex N Y)) A :=
  AbstractSimplicialComplex.exists_isGreatest_of_mem_orderComplex (support_mem _ x)

/-- The value at `point x` of the largest labelled simplex in the support of `x`. -/
def evalFun (x : Model N Y) : Y :=
  (exists_isGreatest_support x).choose.map
    ⟨point x, point_mem fun _ hA ↦ (exists_isGreatest_support x).choose_spec.2 hA⟩

theorem evalFun_eq {x : Model N Y} {B : LabelledSimplex N Y}
    (h : ∀ A ∈ x.val.support, A ≤ B) : evalFun x = B.map ⟨point x, point_mem h⟩ :=
  ((h _ (exists_isGreatest_support x).choose_spec.1).2 _).symm

theorem continuous_evalFun : Continuous (evalFun (N := N) (Y := Y)) := by
  refine continuous_iff_faceInclusion.2 fun σ ↦ ?_
  obtain ⟨B, hB⟩ :=
    AbstractSimplicialComplex.exists_isGreatest_of_mem_orderComplex σ.property
  have hσ (A) (hA : A ∈ σ.val) : A ≤ B := hB.2 hA
  refine (B.map.comp (StandardSimplex.linearMap (σ := σ.val) bary
    fun A hA ↦ ⟨⟨_, hull_mono (hσ A hA).1 A.bary_mem⟩, rfl⟩)).continuous.congr fun x ↦ ?_
  have hx : ∀ A ∈ (faceInclusion _ σ x).val.support, A ≤ B := fun A hA ↦
    hσ A (x.support_subset (by simpa using hA))
  rw [Function.comp_apply, evalFun_eq hx]
  refine congrArg B.map (Subtype.ext ?_)
  exact (StandardSimplex.coe_linearMap_apply _ _ x).trans (by simp [linearExtension_apply])

/-- The map from the polyhedron of labelled simplices of `Y` to `Y`: on the simplex of a chain with
largest element `B` it is the affine map onto barycentres of faces, followed by `B`. -/
def eval : C(Model N Y, Y) := ⟨evalFun, continuous_evalFun⟩

theorem eval_eq {x : Model N Y} {B : LabelledSimplex N Y}
    (h : ∀ A ∈ x.val.support, A ≤ B) : eval x = B.map ⟨point x, point_mem h⟩ :=
  evalFun_eq h

/-! ### Lifting maps of polyhedra -/

section Lift

variable {κ : Type v} {L : AbstractSimplicialComplex κ}

/-- A map `ψ : |L| → Y` restricts to a singular simplex on every face of `L`, with vertices labelled
through `j`. -/
def faceSimplex (j : κ ↪ N) (ψ : C(Realization L, Y)) :
    Face L.toPreAbstractSimplicialComplex →o LabelledSimplex N Y where
  toFun s :=
    { verts := s.val.image j
      nonempty := (L.isRelLowerSet_faces.prop_of_mem s.property).image j
      map := ψ.comp ⟨fun x ↦ faceInclusion L s (StandardSimplex.comap (f := j) x),
        (continuous_faceInclusion L s).comp (StandardSimplex.continuous_comap j)⟩ }
  monotone' s _ hst := ⟨Finset.image_subset_image hst, fun x ↦ congrArg ψ (Subtype.ext (by
    simp [StandardSimplex.comap_val]))⟩

/-- The polyhedron of the barycentric subdivision of `L`. -/
abbrev Sd (L : AbstractSimplicialComplex κ) : Type v :=
  Realization (orderComplex (Face L.toPreAbstractSimplicialComplex))

/-- The canonical homeomorphism from the polyhedron of the barycentric subdivision. -/
def sdHomeo (L : AbstractSimplicialComplex κ) : Sd L ≃ₜ Realization L :=
  -- The barycentric subdivision is by definition the order complex of the poset of faces.
  barycentricSubdivisionRealizationHomeomorph L

theorem sdHomeo_apply (L : AbstractSimplicialComplex κ) (x : Sd L) :
    sdHomeo L x = barycentricSubdivisionRealizationMap L x :=
  barycentricSubdivisionRealizationHomeomorph_apply L x

/-- The map of polyhedra induced by `faceSimplex j ψ`. -/
def sdLift (j : κ ↪ N) (ψ : C(Realization L, Y)) : C(Sd L, Model N Y) :=
  (orderComplexMap (faceSimplex j ψ)).realizationMap

/-- The lift of a map `ψ : |L| → Y` through `eval`, for a labelling `j` of the vertices of `L`. -/
def lift (j : κ ↪ N) (ψ : C(Realization L, Y)) : C(Realization L, Model N Y) :=
  (sdLift j ψ).comp (sdHomeo L).symm.toContinuousMap

theorem lift_apply (j : κ ↪ N) (ψ : C(Realization L, Y)) (x : Realization L) :
    lift j ψ x = sdLift j ψ ((sdHomeo L).symm x) := rfl

theorem bary_faceSimplex (j : κ ↪ N) (ψ : C(Realization L, Y))
    (s : Face L.toPreAbstractSimplicialComplex) :
    (faceSimplex j ψ s).bary = Finsupp.mapDomain j (faceBarycenter L s) :=
  (mapDomain_faceBarycenter L s _ j.injective.injOn rfl).symm

theorem point_sdLift (j : κ ↪ N) (ψ : C(Realization L, Y)) (x : Sd L) :
    point (sdLift j ψ x) = Finsupp.mapDomain j (sdHomeo L x).val := by
  have h (a : Face L.toPreAbstractSimplicialComplex →₀ ℝ) :
      Finsupp.linearCombination ℝ (bary ∘ faceSimplex j ψ) a =
        Finsupp.mapDomain j (Finsupp.linearCombination ℝ (faceBarycenter L) a) := by
    rw [← Finsupp.lmapDomain_apply ℝ ℝ, Finsupp.apply_linearCombination]
    exact congrArg (Finsupp.linearCombination ℝ · a) (funext (bary_faceSimplex j ψ))
  rw [point, sdLift, linearExtension_realizationMap, linearExtension_apply]
  rw [AbstractSimplicialComplex.coe_orderComplexMap, h,
    ← barycentricSubdivisionLinearMap_eq_linearCombination]
  rw [sdHomeo_apply]
  exact congrArg (Finsupp.mapDomain j) (barycentricSubdivisionRealizationMap_val L x).symm

theorem eval_sdLift (j : κ ↪ N) (ψ : C(Realization L, Y)) (x : Sd L) :
    eval (sdLift j ψ x) = ψ (sdHomeo L x) := by
  obtain ⟨s, hs⟩ := AbstractSimplicialComplex.exists_isGreatest_of_mem_orderComplex
    (support_mem _ x)
  have h : ∀ A ∈ (sdLift j ψ x).val.support, A ≤ faceSimplex j ψ s := fun A hA ↦ by
    rw [sdLift, PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap] at hA
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hA
    rw [AbstractSimplicialComplex.orderComplexMap_apply]
    exact (faceSimplex j ψ).monotone (hs.2 ht)
  rw [eval_eq h]
  refine congrArg ψ (Subtype.ext ?_)
  refine (faceInclusion_val ..).trans ((StandardSimplex.comap_val _).trans ?_)
  simp only [point_sdLift]
  exact Finsupp.comapDomain_mapDomain j j.injective _

/-- `lift j ψ` is a strict lift of `ψ`. -/
theorem eval_lift (j : κ ↪ N) (ψ : C(Realization L, Y)) (x : Realization L) :
    eval (lift j ψ x) = ψ x := by
  simp [lift, eval_sdLift]

section Compare

variable (f : SimplicialMap L.toPreAbstractSimplicialComplex
  (orderComplex (LabelledSimplex N Y)).toPreAbstractSimplicialComplex)

theorem exists_isGreatest_image (s : Face L.toPreAbstractSimplicialComplex) :
    ∃ A, IsGreatest (s.val.image f : Set (LabelledSimplex N Y)) A :=
  AbstractSimplicialComplex.exists_isGreatest_of_mem_orderComplex (f.map_face s.property)

/-- The largest labelled simplex in the image of a face under `f`. -/
def topVertex : Face L.toPreAbstractSimplicialComplex →o LabelledSimplex N Y where
  toFun s := (exists_isGreatest_image f s).choose
  monotone' s t hst := (exists_isGreatest_image f t).choose_spec.2 <| Finset.mem_coe.2 <|
    Finset.image_subset_image hst (exists_isGreatest_image f s).choose_spec.1

theorem le_topVertex {s : Face L.toPreAbstractSimplicialComplex} {v : κ}
    (hv : v ∈ s.val) : f v ≤ topVertex f s :=
  (exists_isGreatest_image f s).choose_spec.2 (Finset.mem_coe.2 (Finset.mem_image_of_mem f hv))

theorem topVertex_mem (s : Face L.toPreAbstractSimplicialComplex) :
    topVertex f s ∈ s.val.image f :=
  (exists_isGreatest_image f s).choose_spec.1

theorem homotopic_topVertex :
    (f.realizationMap.comp (sdHomeo L).toContinuousMap).Homotopic
      (orderComplexMap (topVertex f)).realizationMap := by
  refine ⟨affineHomotopy _ _ fun x ↦ ?_⟩
  obtain ⟨s, hs⟩ := AbstractSimplicialComplex.exists_isGreatest_of_mem_orderComplex
    (support_mem _ x)
  refine (orderComplex (LabelledSimplex N Y)).isRelLowerSet_faces.mem_of_le
    (f.map_face s.property) (Finset.union_subset ?_ ?_)
    ((support_nonempty _ _).mono Finset.subset_union_left)
  · have hx : (sdHomeo L).toContinuousMap x = barycentricSubdivisionRealizationMap L x :=
      sdHomeo_apply L x
    rw [ContinuousMap.comp_apply, hx,
      PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    exact Finset.image_subset_image (support_barycentricSubdivisionRealizationMap_subset L
      (fun t ht ↦ hs.2 ht) subset_rfl)
  · rw [PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    refine Finset.image_subset_iff.2 fun t ht ↦ ?_
    rw [AbstractSimplicialComplex.orderComplexMap_apply]
    exact Finset.image_subset_image (hs.2 ht) (topVertex_mem f t)

variable (j : κ ↪ N)

open scoped Classical in
/-- The affine map which retracts the simplex on the labels of `f w` and the `j v` onto the simplex
on the labels of `f w`, given on vertices: `j v` goes to the barycentre of `f v`. -/
def joinVertex (b : N) : N →₀ ℝ :=
  if h : ∃ v, j v = b then (f h.choose).bary else Finsupp.single b 1

theorem joinVertex_apply (v : κ) : joinVertex f j (j v) = (f v).bary := by
  have h : ∃ w, j w = j v := ⟨v, rfl⟩
  rw [joinVertex, dite_eq_left h, j.injective h.choose_spec]

variable {f j}

theorem joinVertex_of_mem (hj : ∀ v w, j v ∉ (f w).verts)
    {s : Face L.toPreAbstractSimplicialComplex} {b : N} (hb : b ∈ (topVertex f s).verts) :
    joinVertex f j b = Finsupp.single b 1 := by
  obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (topVertex_mem f s)
  exact dite_eq_right fun ⟨v, hv⟩ ↦ hj v w (by rwa [hv, hw])

theorem joinVertex_mem (hj : ∀ v w, j v ∉ (f w).verts)
    (s : Face L.toPreAbstractSimplicialComplex) (b : N)
    (hb : b ∈ (topVertex f s).verts ∪ s.val.image j) :
    joinVertex f j b ∈ range (Subtype.val : StandardSimplex (topVertex f s).verts → N →₀ ℝ) := by
  rw [Subtype.range_val]
  rcases Finset.mem_union.1 hb with hb | hb
  · rw [joinVertex_of_mem hj hb]
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hb))
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
    rw [joinVertex_apply]
    exact hull_mono (le_topVertex f hv).1 (f v).bary_mem

/-- A common upper bound of `topVertex f s` and of the face `s` of `eval ∘ |f|`, on the disjoint
union of their labels. -/
def joinSimplex (hj : ∀ v w, j v ∉ (f w).verts) :
    Face L.toPreAbstractSimplicialComplex →o LabelledSimplex N Y where
  toFun s :=
    { verts := (topVertex f s).verts ∪ s.val.image j
      nonempty := (topVertex f s).nonempty.mono Finset.subset_union_left
      map := (topVertex f s).map.comp
        (StandardSimplex.linearMap (joinVertex f j) (joinVertex_mem hj s)) }
  monotone' s t hst :=
    ⟨Finset.union_subset_union ((topVertex f).monotone hst).1 (Finset.image_subset_image hst),
      fun x ↦ (congrArg (topVertex f t).map (Subtype.ext
        ((StandardSimplex.coe_linearMap_apply ..).trans
          (StandardSimplex.coe_linearMap_apply _ (joinVertex_mem hj s) x).symm))).trans
        (((topVertex f).monotone hst).2 _)⟩

theorem topVertex_le_joinSimplex (hj : ∀ v w, j v ∉ (f w).verts) :
    topVertex f ≤ joinSimplex hj := fun s ↦
  ⟨Finset.subset_union_left, fun x ↦ congrArg (topVertex f s).map (Subtype.ext (by
    refine (StandardSimplex.coe_linearMap_apply ..).trans <|
      (Finsupp.linearCombination_apply ..).trans <|
        (Finsupp.sum_congr fun b hb ↦ ?_).trans x.val.sum_single
    rw [joinVertex_of_mem hj (x.support_subset hb), Finsupp.smul_single_one]))⟩

theorem faceSimplex_le_joinSimplex (hj : ∀ v w, j v ∉ (f w).verts) :
    faceSimplex j (eval.comp f.realizationMap) ≤ joinSimplex hj := fun s ↦
  ⟨Finset.subset_union_right, fun x ↦ by
    let x' : StandardSimplex (s.val.image j) := x
    let y := faceInclusion L s (StandardSimplex.comap (f := j) x')
    have hle : ∀ A ∈ (f.realizationMap y).val.support, A ≤ topVertex f s := fun A hA ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap] at hA
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
      rw [faceInclusion_val] at hv
      exact le_topVertex f (StandardSimplex.support_subset _ hv)
    have hx : x'.val = Finsupp.mapDomain j y.val := by
      rw [faceInclusion_val, ← StandardSimplex.map_val, StandardSimplex.map_comap]
    refine Eq.trans (congrArg (topVertex f s).map (Subtype.ext ?_)) (eval_eq hle).symm
    refine Eq.trans ?_ (linearExtension_realizationMap f bary y).symm
    refine (StandardSimplex.coe_linearMap_apply ..).trans <|
      (congrArg (Finsupp.linearCombination ℝ (joinVertex f j)) hx).trans ?_
    rw [Finsupp.linearCombination_mapDomain, linearExtension_apply]
    exact congrArg (Finsupp.linearCombination ℝ · y.val) (funext (joinVertex_apply f j))⟩

/-- The realization of a simplicial map `f` to the poset of labelled simplices is homotopic to the
lift of `eval ∘ |f|`, if the labels used for the lift do not occur in the simplices `f w`. -/
theorem homotopic_lift (hj : ∀ v w, j v ∉ (f w).verts) :
    f.realizationMap.Homotopic (lift j (eval.comp f.realizationMap)) := by
  have h := ((homotopic_topVertex f).trans <|
    (AbstractSimplicialComplex.homotopic_realizationMap_orderComplexMap_of_le
      (topVertex_le_joinSimplex hj)).trans
    (AbstractSimplicialComplex.homotopic_realizationMap_orderComplexMap_of_le
      (faceSimplex_le_joinSimplex hj)).symm).comp (.refl (sdHomeo L).symm.toContinuousMap)
  rwa [ContinuousMap.comp_assoc, Homeomorph.toContinuousMap_comp_symm, ContinuousMap.comp_id] at h

end Compare

/-- A null-homotopic map from the polyhedron of `L` extends to the full simplex. -/
theorem exists_extension_top {ψ : C(Realization L, Y)} (hψ : ψ.Nullhomotopic) :
    ∃ ψ' : C(Realization (⊤ : AbstractSimplicialComplex κ), Y),
      ∀ x, ψ' (AbstractSimplicialComplex.realizationMap le_top x) = ψ x := by
  have hL : L ≤ ⊤ := le_top
  let A := {y : Realization (⊤ : AbstractSimplicialComplex κ) |
    y.val.support ∈ L.toPreAbstractSimplicialComplex}
  let e : Realization L ≃ₜ A := (isClosedEmbedding_realizationMap hL).toHomeomorph.trans
    (Homeomorph.setCongr (ext (mem_range_realizationMap hL)))
  obtain ⟨ψ', hψ'⟩ := (hasHomotopyExtensionProperty_setOf_support_mem
    (⊤ : AbstractSimplicialComplex κ)
      L.toPreAbstractSimplicialComplex).exists_extension_of_nullhomotopic
        (hψ.comp_left e.symm.toContinuousMap)
  exact ⟨ψ', fun x ↦ (DFunLike.congr_fun hψ' (e x)).trans (congrArg ψ (e.symm_apply_apply x))⟩

/-- The lift of a null-homotopic map is null-homotopic. -/
theorem nullhomotopic_lift [Nonempty κ] (j : κ ↪ N) {ψ : C(Realization L, Y)}
    (hψ : ψ.Nullhomotopic) : (lift j ψ).Nullhomotopic := by
  obtain ⟨ψ', hψ'⟩ := exists_extension_top hψ
  let F : Face L.toPreAbstractSimplicialComplex →o
      Face (⊤ : AbstractSimplicialComplex κ).toPreAbstractSimplicialComplex :=
    ⟨fun s ↦ ⟨s.val, (le_top : L ≤ ⊤) s.property⟩, fun _ _ h ↦ h⟩
  have hF : faceSimplex j ψ = (faceSimplex j ψ').comp F :=
    -- Both simplices are labelled by `s.val.image j`, so only the maps are to be compared.
    OrderHom.ext _ _ (funext fun s ↦ congrArg (LabelledSimplex.mk (s.val.image j) _)
      (ContinuousMap.ext fun x ↦ (hψ' _).symm.trans (congrArg ψ' (Subtype.ext (by
        rw [AbstractSimplicialComplex.realizationMap_val]
        exact (faceInclusion_val L s _).trans
          (faceInclusion_val ⊤ (F s) (StandardSimplex.comap (f := j) x)).symm)))))
  have : ContractibleSpace (Sd (⊤ : AbstractSimplicialComplex κ)) := by
    have v : κ := Classical.arbitrary κ
    have := contractibleSpace_realization_of_isCone
      (K := (⊤ : AbstractSimplicialComplex κ)) (v := v)
      ⟨Finset.singleton_nonempty v, fun σ _ ↦ Finset.insert_nonempty v σ⟩
    exact (sdHomeo ⊤).contractibleSpace
  have h : sdLift j ψ = (sdLift j ψ').comp (orderComplexMap F).realizationMap := by
    rw [sdLift, hF, AbstractSimplicialComplex.orderComplexMap_comp]
    exact PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp _ _
  have hc : (sdLift j ψ').Nullhomotopic :=
    (id_nullhomotopic (Sd (⊤ : AbstractSimplicialComplex κ))).comp_right (sdLift j ψ')
  rw [lift, h, ContinuousMap.comp_assoc]
  exact hc.comp_left _

end Lift

theorem exists_embedding_forall_notMem (κ : Type*) [Finite κ] {S : Set ℕ} (hS : S.Finite) :
    ∃ j : κ ↪ ℕ, ∀ v, j v ∉ S := by
  have := hS.to_subtype
  obtain ⟨y, hy⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
    (s := S) (n := Nat.card κ) (α := ℕ) (by simp)
  exact ⟨(Finite.equivFin κ).toEmbedding.trans y,
    fun v h ↦ disjoint_left.1 hy h (mem_range_self _)⟩

/-- If `L` is finite, a map `g` from `|L|` to the polyhedron of labelled simplices is null-homotopic
as soon as `eval ∘ g` is. -/
theorem nullhomotopic_of_eval_comp {κ : Type v} [Finite κ] [Nonempty κ]
    {L : AbstractSimplicialComplex κ} {g : C(Realization L, Model ℕ Y)}
    (hg : (eval.comp g).Nullhomotopic) : g.Nullhomotopic := by
  obtain ⟨n, f, hf⟩ := (eventually_exists_isSimplicialApproximation (K := L) (toFinite _)
    g.continuous).exists
  let L' := (L.iteratedBarycentricSubdivision n).2
  let θ : Realization L' ≃ₜ Realization L := L.iteratedBarycentricSubdivisionRealizationHomeomorph n
  have hfin : L'.faces.Finite := L.finite_faces_iteratedBarycentricSubdivision (toFinite _) n
  -- The subdivision has finitely many vertices, since every vertex is a face.
  have : Finite (L.iteratedBarycentricSubdivision n).1 :=
    have := hfin.to_subtype
    .of_injective (fun v ↦ (⟨{v}, L'.singleton_mem v⟩ : L'.faces)) fun v w h ↦
      Finset.singleton_injective (congrArg Subtype.val h)
  have : Nonempty (L.iteratedBarycentricSubdivision n).1 :=
    let ⟨v, _⟩ := support_nonempty L' (θ.symm (vertex L (Classical.arbitrary κ))); ⟨v⟩
  -- Label its vertices by natural numbers which do not label any vertex of the simplices `f w`.
  obtain ⟨j, hj'⟩ := exists_embedding_forall_notMem (L.iteratedBarycentricSubdivision n).1
    (finite_iUnion fun w ↦ (f w).verts.finite_toSet)
  have hj (v w) : j v ∉ (f w).verts := fun h ↦ hj' v (mem_iUnion.2 ⟨w, h⟩)
  have hfg : f.realizationMap.Homotopic (g.comp θ.toContinuousMap) := hf.homotopic
  have h₁ : (eval.comp f.realizationMap).Nullhomotopic := by
    obtain ⟨y, hy⟩ := hg
    exact ⟨y, ((ContinuousMap.Homotopic.refl eval).comp hfg).trans
      (hy.comp (.refl θ.toContinuousMap))⟩
  obtain ⟨m, hm⟩ := nullhomotopic_lift j h₁
  have h₂ := (hfg.symm.trans ((homotopic_lift hj).trans hm)).comp (.refl θ.symm.toContinuousMap)
  rw [ContinuousMap.comp_assoc, Homeomorph.toContinuousMap_comp_symm, ContinuousMap.comp_id] at h₂
  exact ⟨m, h₂⟩

/-! ### Basepoints -/

/-- The point `y` as a singular `0`-simplex with label `v`. -/
def pointSimplex (v : N) (y : Y) : LabelledSimplex N Y :=
  ⟨{v}, Finset.singleton_nonempty v, .const _ y⟩

/-- The vertex of the polyhedron of labelled simplices given by `y` and the label `v`. -/
def basePoint (v : N) (y : Y) : Model N Y := vertex _ (pointSimplex v y)

theorem eval_vertex (A : LabelledSimplex N Y) :
    ∃ x, eval (vertex (orderComplex (LabelledSimplex N Y)) A) = A.map x :=
  ⟨_, eval_eq (B := A) fun B hB ↦ by
    rw [support_vertex, Finset.mem_singleton] at hB
    exact hB.le⟩

@[simp]
theorem eval_basePoint (v : N) (y : Y) : eval (basePoint v y) = y :=
  (eval_vertex (pointSimplex v y)).choose_spec

theorem lift_vertex {κ : Type v} {L : AbstractSimplicialComplex κ} (j : κ ↪ N)
    (ψ : C(Realization L, Y)) (v : κ) :
    lift j ψ (vertex L v) =
      basePoint (j v) (ψ (vertex L v)) := by
  let s : Face L.toPreAbstractSimplicialComplex := ⟨{v}, L.singleton_mem v⟩
  have hs : (sdHomeo L).symm (vertex L v) = vertex _ s := by
    rw [Homeomorph.symm_apply_eq, sdHomeo_apply]
    refine Subtype.ext (Eq.symm ((barycentricSubdivisionRealizationMap_vertex L s).trans ?_))
    ext w
    simp [s, Finsupp.single_apply, eq_comm]
  have hx (x : StandardSimplex (s.val.image j)) :
      faceInclusion L s (StandardSimplex.comap (f := j) x) = vertex L v := by
    refine Realization.eq_vertex_of_support_eq L _ (Finset.Nonempty.subset_singleton_iff
      (support_nonempty L _) |>.1 ?_)
    rw [faceInclusion_val]
    exact StandardSimplex.support_subset _
  have hv : (faceSimplex j ψ s).verts = {j v} := Finset.image_singleton j v
  have hA : faceSimplex j ψ s = pointSimplex (j v) (ψ (vertex L v)) := le_antisymm
    (le_def.2 ⟨hv.subset, fun x ↦ congrArg ψ (hx x).symm⟩)
    (le_def.2 ⟨hv.superset, fun x ↦ congrArg ψ (hx _)⟩)
  rw [lift_apply, hs, basePoint, ← hA]
  refine (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex _ s).trans ?_
  rw [AbstractSimplicialComplex.orderComplexMap_apply]

theorem joined_vertex_top {ι : Type*} (a b : ι) :
    Joined (vertex (⊤ : AbstractSimplicialComplex ι) a) (vertex _ b) :=
  joined_of_support_union_mem ((support_nonempty _ _).mono Finset.subset_union_left)

/-- Every point is joined by a path to a vertex given by a point of `Y`, for almost every label. -/
theorem joined_basePoint (x : Model N Y) :
    ∃ (S : Finset N) (y : Y), ∀ v ∉ S, Joined x (basePoint v y) := by
  obtain ⟨A, hA⟩ := exists_isGreatest_support x
  have h₁ : Joined x (vertex _ A) := joined_of_support_union_mem <| by
    rw [support_vertex, Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hA.1)]
    exact support_mem _ x
  let L : AbstractSimplicialComplex Unit := ⊤
  let f : SimplicialMap L.toPreAbstractSimplicialComplex
      (orderComplex (LabelledSimplex N Y)).toPreAbstractSimplicialComplex :=
    ⟨fun _ ↦ A, fun s hs ↦ by
      rw [Finset.image_const (L.isRelLowerSet_faces.prop_of_mem hs)]
      exact (orderComplex (LabelledSimplex N Y)).singleton_mem A⟩
  refine ⟨A.verts, eval.comp f.realizationMap (vertex L ()), fun v hv ↦ ?_⟩
  let j : Unit ↪ N := ⟨fun _ ↦ v, fun _ _ _ ↦ rfl⟩
  obtain ⟨H⟩ := homotopic_lift (f := f) (j := j) fun _ _ ↦ hv
  have h₂ : Joined _ _ := ⟨H.evalAt (vertex L ())⟩
  rw [lift_vertex,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex] at h₂
  exact h₁.trans h₂

theorem joined_of_joined_eval {x x' : Model ℕ Y} (h : Joined (eval x) (eval x')) :
    Joined x x' := by
  obtain ⟨S, y, hS⟩ := joined_basePoint x
  obtain ⟨S', y', hS'⟩ := joined_basePoint x'
  obtain ⟨j, hj⟩ := exists_embedding_forall_notMem (Fin 2) (S ∪ S').finite_toSet
  have h₀ := hS (j 0) fun h ↦ hj 0 (Finset.mem_union_left _ h)
  have h₁ := hS' (j 1) fun h ↦ hj 1 (Finset.mem_union_right _ h)
  have hy := h₀.map eval.continuous
  have hy' := h₁.map eval.continuous
  rw [eval_basePoint] at hy hy'
  obtain ⟨γ⟩ := (hy.symm.trans h).trans hy'
  -- Lift the path `γ`, read on the `1`-simplex.
  let L : AbstractSimplicialComplex (Fin 2) := ⊤
  let ψ : C(Realization L, Y) := ⟨fun x ↦ γ.extend (L.linearExtension ![(0 : ℝ), 1] x),
    γ.continuous_extend.comp (continuous_linearExtension _)⟩
  have h₃ := (joined_vertex_top (0 : Fin 2) 1).map (lift j ψ).continuous
  rw [lift_vertex, lift_vertex] at h₃
  have e₀ : ψ (vertex L 0) = y := by simp [ψ]
  have e₁ : ψ (vertex L 1) = y' := by simp [ψ]
  rw [e₀, e₁] at h₃
  exact (h₀.trans h₃).trans h₁.symm

/-! ### The weak homotopy equivalence -/

theorem injective_homotopyGroupMap_eval (n : ℕ) (x : Model ℕ Y) :
    Function.Injective (HomotopyGroup.map (N := Fin (n + 1)) eval (rfl : eval x = eval x)) := by
  rw [← HomotopyGroup.coe_mapHom, injective_iff_map_eq_one]
  intro a ha
  obtain ⟨q, rfl⟩ := Quotient.exists_rep a
  refine (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere q).2 ?_
  have ha := (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere _).1
    ((HomotopyGroup.map_mk eval rfl q).symm.trans ha)
  rw [GenLoop.toSphere_map] at ha
  let θ := realizationStandardSuccSimplexBoundaryHomeomorphSphere (n + 1)
  have h := (nullhomotopic_of_eval_comp (g := (GenLoop.toSphere q).comp θ.toContinuousMap)
    (ha.comp_left θ.toContinuousMap)).comp_left θ.symm.toContinuousMap
  rwa [ContinuousMap.comp_assoc, Homeomorph.toContinuousMap_comp_symm,
    ContinuousMap.comp_id] at h

theorem surjective_homotopyGroupMap_eval (n : ℕ) (v : ℕ) (y : Y) :
    Function.Surjective (HomotopyGroup.map (N := Fin (n + 1)) eval
      (rfl : eval (basePoint v y) = _)) := by
  intro a
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  let θ₀ := realizationStandardSuccSimplexBoundaryHomeomorphSphere (n + 1)
  obtain ⟨r, hr⟩ := Sphere.exists_homeomorph_apply_eq
    (θ₀ (vertex _ 0)) (sphereNorthPole (n + 1))
  let θ := θ₀.trans r
  have hθ : θ (vertex _ 0) = sphereNorthPole (n + 1) := hr
  let j : Fin (n + 1 + 2) ↪ ℕ := Fin.valEmbedding.trans (addRightEmbedding v)
  have hj : j 0 = v := by simp [j]
  let α : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1, Model ℕ Y) :=
    (lift j ((GenLoop.toSphere p).comp θ.toContinuousMap)).comp θ.symm.toContinuousMap
  have hα : α (sphereNorthPole (n + 1)) = basePoint v y := by
    have h := lift_vertex j ((GenLoop.toSphere p).comp θ.toContinuousMap) 0
    have hp : (GenLoop.toSphere p).comp θ.toContinuousMap (vertex _ 0) = y :=
      (congrArg (GenLoop.toSphere p) hθ).trans
        ((GenLoop.toSphere_sphereNorthPole p).trans (eval_basePoint v y))
    rw [hp, hj] at h
    refine Eq.trans (congrArg (lift j _) ?_) h
    exact θ.symm_apply_eq.2 hθ.symm
  refine ⟨⟦GenLoop.map α hα (sphereGenLoop (n + 1))⟧, ?_⟩
  rw [HomotopyGroup.map_mk]
  refine congrArg _ (GenLoop.ext _ _ fun z ↦ ?_)
  rw [GenLoop.map_apply, GenLoop.map_apply, sphereGenLoop_apply]
  refine (eval_lift ..).trans ?_
  exact (congrArg (GenLoop.toSphere p) (θ.apply_symm_apply _)).trans
    (GenLoop.toSphere_cubeToSphere p z)

end LabelledSimplex

open LabelledSimplex

/-- **Every space is weakly equivalent to a polyhedron.** For every space `Y` there is a weak
homotopy equivalence to `Y` from the realization of the order complex of a partial order. -/
public theorem exists_isWeakHomotopyEquivalence_realization_orderComplex (Y : Type u)
    [TopologicalSpace Y] :
    ∃ (P : Type u) (_ : PartialOrder P) (e : C(Realization (orderComplex P), Y)),
      e.IsWeakHomotopyEquivalence := by
  refine ⟨LabelledSimplex ℕ Y, _, eval, ContinuousMap.isWeakHomotopyEquivalence_iff_joined.2
    ⟨fun y ↦ ⟨basePoint 0 y, by rw [eval_basePoint]⟩, fun _ _ ↦ joined_of_joined_eval,
      fun n x ↦ ⟨injective_homotopyGroupMap_eval n x, ?_⟩⟩⟩
  obtain ⟨S, y, hS⟩ := joined_basePoint x
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset S
  obtain ⟨γ⟩ := hS v hv
  exact ((eval.bijective_map_iff_of_path γ).2
    ⟨injective_homotopyGroupMap_eval n _, surjective_homotopyGroupMap_eval n v y⟩).surjective

/-- **A space has CW type if and only if it is homotopy equivalent to a polyhedron**, the
realization of an abstract simplicial complex with the weak topology. -/
public theorem cwType_iff_exists_homotopyEquiv_realization {Y : Type u} [TopologicalSpace Y] :
    CWType Y ↔ ∃ (ι : Type u) (K : AbstractSimplicialComplex ι),
      Nonempty (Y ≃ₕ Realization K) := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _, ⟨e⟩⟩ ↦ e.cwType⟩
  obtain ⟨P, _, e, he⟩ := exists_isWeakHomotopyEquivalence_realization_orderComplex Y
  exact ⟨P, orderComplex P, ⟨he.homotopyEquiv.symm⟩⟩

end TauCeti
