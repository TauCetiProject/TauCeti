/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import TauCeti.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Finsupp.Pi
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The full-dimensional standard simplex

The simplex with nonnegative coordinates whose sum is at most one is an integration domain in
Euclidean space. Its homeomorphism with Mathlib's barycentric `Convexity.StdSimplex` adds the
zeroth weight, equal to one minus the sum of the coordinates. The face inclusions are transported
from Mathlib's maps of barycentric simplices. The bridge reuses
`AbstractSimplicialComplex.realizationTopHomeomorphCoordinateSimplex` and
`AbstractSimplicialComplex.realizationTopHomeomorphStdSimplex`; `finRotate` moves the omitted
last coordinate to the zeroth position. Every map of barycentric simplices induced by a map of
vertices, read on full-dimensional simplices, is the restriction of the continuous affine map
`simplexMapAmbient` of the ambient Euclidean spaces; the face inclusions are the case of the
coface vertex maps `Fin.succAbove`, and `simplexMapAmbient` is functorial
(`TauCeti.simplexMapAmbient_id`, `TauCeti.simplexMapAmbient_comp`). More generally, every affine
map of barycentric simplices with arbitrary vertices is the restriction of a continuous affine map
of the ambient spaces (`TauCeti.exists_continuousAffineMap_eq_affineMapMk`). In coordinates, the
face map omitting the vertex `e_j` inserts a zero `j`-th coordinate, and the face map omitting the
origin puts the missing barycentric weight in front; a permutation of the vertices induces an affine
symmetry of the simplex. On `Δ²` the two degeneracies onto `Δ¹`, read in the unit interval through
Mathlib's `StdSimplex.homeomorphI`, are the coordinates `y₀ + y₁` and `y₁`. Cycling the vertices
relates the two readings of the face opposite the origin:
through the coordinates other than the `j`-th one, and through the last coordinates as the face
map does. The simplex is a compact convex set with nonempty interior, so derivatives within it are
unique at every point (`TauCeti.uniqueDiffOn_fullSimplex`); this is what makes it a domain for
derivatives and integrals of forms. The face maps are injective, hence closed embeddings of the
ambient Euclidean spaces (`TauCeti.isClosedEmbedding_simplexMapAmbient_succAbove`), so pulling back
along them preserves compact supports. The simplex affinely spans its ambient space
(`TauCeti.affineSpan_fullSimplex`), so a continuous affine map is determined by its values on it.
In particular the continuous affine representative `TauCeti.coordinateAffineMap` of a vertex tuple
is unique, and it is compatible with faces, composition and the standard vertex tuple.

This is the full-dimensional simplex convention used in Lee, *Introduction to Smooth Manifolds*,
Chapter 18. The barycentric simplex, its topology, and its maps are those of Mathlib.
-/

public section

open scoped BigOperators
open WithLp
open Convexity

namespace TauCeti

/-- The full-dimensional standard simplex in Euclidean `p`-space. -/
noncomputable def fullSimplex (p : ℕ) : Set (EuclideanSpace ℝ (Fin p)) :=
  (EuclideanSpace.equiv (Fin p) ℝ) ⁻¹' coordinateSimplex (Fin p)

/-- Membership in the full-dimensional simplex is coordinate nonnegativity and a sum bound. -/
@[simp]
theorem mem_fullSimplex_iff {p : ℕ} {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ fullSimplex p ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by
  exact mem_coordinateSimplex _ _

/-- The origin is the zeroth vertex of the full-dimensional simplex. -/
theorem zero_mem_fullSimplex (p : ℕ) : 0 ∈ fullSimplex p := by
  simp

/-- Each standard basis vector is a vertex of the full-dimensional simplex. -/
theorem single_one_mem_fullSimplex {p : ℕ} (i : Fin p) :
    EuclideanSpace.single i 1 ∈ fullSimplex p := by
  simp only [mem_fullSimplex_iff, PiLp.single_apply]
  refine ⟨fun j ↦ by split_ifs <;> norm_num, by simp⟩

/-- The full-dimensional simplex is convex. -/
theorem convex_fullSimplex (p : ℕ) : Convex ℝ (fullSimplex p) :=
  (convex_coordinateSimplex (Fin p)).linear_preimage (EuclideanSpace.equiv (Fin p) ℝ).toLinearMap

/-- The full-dimensional simplex is closed. -/
theorem isClosed_fullSimplex (p : ℕ) : IsClosed (fullSimplex p) :=
  (isClosed_coordinateSimplex (Fin p)).preimage (EuclideanSpace.equiv (Fin p) ℝ).continuous

/-- The full-dimensional simplex is compact. -/
theorem isCompact_fullSimplex (p : ℕ) : IsCompact (fullSimplex p) :=
  (EuclideanSpace.equiv (Fin p) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_coordinateSimplex (Fin p))

/-- The full-dimensional simplex of positive dimension has positive diameter: it contains the
origin and the standard basis vectors, at distance one from it. -/
theorem diam_fullSimplex_pos (p : ℕ) [NeZero p] : 0 < Metric.diam (fullSimplex p) := by
  have h := Metric.dist_le_diam_of_mem (isCompact_fullSimplex p).isBounded
    (zero_mem_fullSimplex p) (single_one_mem_fullSimplex (0 : Fin p))
  rw [dist_zero_left, PiLp.norm_single, norm_one] at h
  exact one_pos.trans_le h

/-- The full-dimensional simplex has nonempty interior in its Euclidean space. -/
theorem nonempty_interior_fullSimplex (p : ℕ) : (interior (fullSimplex p)).Nonempty := by
  have h :=
    (EuclideanSpace.equiv (Fin p) ℝ).toHomeomorph.preimage_interior (coordinateSimplex (Fin p))
  rw [ContinuousLinearEquiv.coe_toHomeomorph] at h
  rw [fullSimplex, ← h]
  exact (nonempty_interior_coordinateSimplex (Fin p)).preimage
    (EuclideanSpace.equiv (Fin p) ℝ).surjective

/-- The full-dimensional simplex is the closure of its interior. -/
theorem closure_interior_fullSimplex (p : ℕ) :
    closure (interior (fullSimplex p)) = fullSimplex p := by
  rw [(convex_fullSimplex p).closure_interior_eq_closure_of_nonempty_interior
    (nonempty_interior_fullSimplex p), (isClosed_fullSimplex p).closure_eq]

/-- Derivatives within the full-dimensional simplex are unique at each of its points, including
the points of its faces and corners. -/
theorem uniqueDiffOn_fullSimplex (p : ℕ) : UniqueDiffOn ℝ (fullSimplex p) :=
  uniqueDiffOn_convex (convex_fullSimplex p) (nonempty_interior_fullSimplex p)

/-- In dimension zero, the full-dimensional simplex is the whole single-point ambient space. -/
theorem fullSimplex_zero_eq_univ : fullSimplex 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ by simp

/-- In dimension one, the full-dimensional simplex is the unit interval read through the unique
coordinate. -/
theorem fullSimplex_one_eq_preimage_proj_zero_Icc :
    fullSimplex 1 = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) ⁻¹' Set.Icc 0 1 := by
  ext x
  simp

/-- The point of `ℝᵖ⁺¹` obtained by inserting `t` as the `j`-th coordinate of `y` lies in the
full-dimensional simplex exactly when `y` lies in the coordinate simplex and `t` lies between `0`
and the unused part `1 - ∑ k, y k` of the coordinate sum. -/
theorem toLp_insertNth_mem_fullSimplex_iff {p : ℕ} (j : Fin (p + 1)) (t : ℝ) (y : Fin p → ℝ) :
    WithLp.toLp 2 (j.insertNth t y) ∈ fullSimplex (p + 1) ↔
      y ∈ coordinateSimplex (Fin p) ∧ t ∈ Set.Icc 0 (1 - ∑ k, y k) := by
  simp only [mem_fullSimplex_iff, mem_coordinateSimplex, Set.mem_Icc, j.forall_iff_succAbove,
    Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨ht, hy⟩, hs⟩; exact ⟨⟨hy, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨hy, -⟩, ht, hs⟩; exact ⟨⟨ht, hy⟩, by linarith⟩

/-- Adding the missing zeroth weight identifies the full-dimensional and barycentric simplices. -/
noncomputable def fullSimplexEquivStdSimplex (p : ℕ) :
    fullSimplex p ≃ₜ StdSimplex ℝ (Fin (p + 1)) := by
  exact ((EuclideanSpace.equiv (Fin p) ℝ).toHomeomorph.subtype
    (p := fun x ↦ x ∈ fullSimplex p) (q := fun x ↦ x ∈ coordinateSimplex (Fin p))
    (fun _ ↦ Iff.rfl)).trans
    ((AbstractSimplicialComplex.realizationTopHomeomorphCoordinateSimplex p).symm.trans
      (AbstractSimplicialComplex.realizationTopHomeomorphStdSimplex.trans
        ((finRotate (p + 1)).stdSimplexHomeomorph (R := ℝ))))

/-- The positive-index weights are precisely the original Euclidean coordinates. -/
@[simp]
theorem fullSimplexEquivStdSimplex_weights_succ {p : ℕ} (x : fullSimplex p) (i : Fin p) :
    (fullSimplexEquivStdSimplex p x).weights i.succ = x.val i := by
  have hrot : finRotate (p + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  rw [fullSimplexEquivStdSimplex, Homeomorph.trans_apply, Homeomorph.trans_apply,
    Homeomorph.trans_apply, ← hrot]
  simp only [Equiv.coe_stdSimplexHomeomorph, StdSimplex.weights_map,
    Finsupp.mapDomain_apply_of_injective (finRotate (p + 1)).injective,
    AbstractSimplicialComplex.realizationTopHomeomorphStdSimplex_apply,
    AbstractSimplicialComplex.realizationTopHomeomorphCoordinateSimplex_symm_castSucc]
  rfl

/-- The zeroth weight is the unused part of the coordinate sum. -/
@[simp]
theorem fullSimplexEquivStdSimplex_weights_zero {p : ℕ} (x : fullSimplex p) :
    (fullSimplexEquivStdSimplex p x).weights 0 = 1 - ∑ i, x.val i := by
  rw [fullSimplexEquivStdSimplex, Homeomorph.trans_apply, Homeomorph.trans_apply,
    Homeomorph.trans_apply, ← finRotate_last (n := p)]
  simp only [Equiv.coe_stdSimplexHomeomorph, StdSimplex.weights_map,
    Finsupp.mapDomain_apply_of_injective (finRotate (p + 1)).injective,
    AbstractSimplicialComplex.realizationTopHomeomorphStdSimplex_apply,
    AbstractSimplicialComplex.realizationTopHomeomorphCoordinateSimplex_symm_last]
  rfl

/-- Inserting the first barycentric weight `1 - ∑ i, t i` into a vector of full simplex
coordinates gives an affine Lipschitz map of Euclidean spaces. -/
theorem exists_lipschitzWith_coordinateWeights (p : ℕ) :
    ∃ K, LipschitzWith K (fun t : EuclideanSpace ℝ (Fin p) ↦
      toLp 2 (Fin.cases (motive := fun _ : Fin (p + 1) ↦ ℝ) (1 - ∑ i, t i) (fun i ↦ t i))) := by
  let l : EuclideanSpace ℝ (Fin p) →L[ℝ] (Fin (p + 1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.cases (motive := fun _ : Fin (p + 1) ↦ _)
      (-∑ i, EuclideanSpace.proj i) (fun i ↦ EuclideanSpace.proj i))
  let L :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (p + 1) ↦ ℝ)).symm.toContinuousLinearMap ∘L l
  refine ⟨‖L‖₊, ?_⟩
  have heq (t : EuclideanSpace ℝ (Fin p)) :
      toLp 2 (Fin.cases (motive := fun _ : Fin (p + 1) ↦ ℝ) (1 - ∑ i, t i) (fun i ↦ t i)) =
        EuclideanSpace.single 0 1 + L t := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [L, l, EuclideanSpace.single, sub_eq_add_neg]
    · simp [L, l, EuclideanSpace.single]
  simp_rw [heq]
  simpa only [zero_add] using (LipschitzWith.const (EuclideanSpace.single 0 1)).add L.lipschitzWith


/-- The inverse bridge forgets the zeroth barycentric coordinate. -/
@[simp]
theorem fullSimplexEquivStdSimplex_symm_apply {p : ℕ}
    (w : StdSimplex ℝ (Fin (p + 1))) (i : Fin p) :
    ((fullSimplexEquivStdSimplex p).symm w).val i = w.weights i.succ := by
  rw [← fullSimplexEquivStdSimplex_weights_succ]
  simp

/-- The `i`-th face inclusion, obtained by inserting a zero barycentric weight at `i`. -/
noncomputable def simplexFace (p : ℕ) (i : Fin (p + 2)) :
    fullSimplex p → fullSimplex (p + 1) :=
  (fullSimplexEquivStdSimplex (p + 1)).symm ∘ StdSimplex.map i.succAbove ∘
    fullSimplexEquivStdSimplex p

/-- The bridge intertwines a face inclusion with the barycentric coface map. -/
theorem fullSimplexEquivStdSimplex_simplexFace {p : ℕ} (i : Fin (p + 2))
    (x : fullSimplex p) :
    fullSimplexEquivStdSimplex (p + 1) (simplexFace p i x) =
      (fullSimplexEquivStdSimplex p x).map i.succAbove := by
  exact (fullSimplexEquivStdSimplex (p + 1)).apply_symm_apply _

/-- The face inclusion preserves the weights away from its missing vertex. -/
@[simp]
theorem fullSimplexEquivStdSimplex_simplexFace_succAbove {p : ℕ} (i : Fin (p + 2))
    (x : fullSimplex p) (j : Fin (p + 1)) :
    (fullSimplexEquivStdSimplex (p + 1) (simplexFace p i x)).weights (i.succAbove j) =
      (fullSimplexEquivStdSimplex p x).weights j := by
  rw [fullSimplexEquivStdSimplex_simplexFace, StdSimplex.weights_map]
  exact Finsupp.mapDomain_apply_of_injective i.succAbove_right_injective _ _

/-- The weight at the missing vertex of a face is zero. -/
@[simp]
theorem fullSimplexEquivStdSimplex_simplexFace_self {p : ℕ} (i : Fin (p + 2))
    (x : fullSimplex p) :
    (fullSimplexEquivStdSimplex (p + 1) (simplexFace p i x)).weights i = 0 := by
  rw [fullSimplexEquivStdSimplex_simplexFace, StdSimplex.weights_map]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

/-- On `Δ²`, the degeneracy `s₁ : Δ² → Δ¹` is the coordinate `y₀ + y₁` of the unit interval. -/
theorem homeomorphI_map_predAbove_one_fullSimplexEquivStdSimplex_coe (y : fullSimplex 2) :
    (StdSimplex.homeomorphI (StdSimplex.map (Fin.predAbove 1) (fullSimplexEquivStdSimplex 2 y)) :
      ℝ) = y.val 0 + y.val 1 := by
  have h₁ : (fullSimplexEquivStdSimplex 2 y).weights 1 = y.val 0 :=
    fullSimplexEquivStdSimplex_weights_succ y 0
  have h₂ : (fullSimplexEquivStdSimplex 2 y).weights 2 = y.val 1 :=
    fullSimplexEquivStdSimplex_weights_succ y 1
  rw [StdSimplex.homeomorphI_apply_coe, StdSimplex.weights_map]
  simp [Finsupp.mapDomain, Finsupp.sum_fintype, Fin.sum_univ_three, h₁, h₂,
    show Fin.predAbove (1 : Fin 2) (1 : Fin 3) = 1 from rfl,
    show Fin.predAbove (1 : Fin 2) (2 : Fin 3) = 1 from rfl]

/-- On `Δ²`, the degeneracy `s₀ : Δ² → Δ¹` is the coordinate `y₁` of the unit interval. -/
theorem homeomorphI_map_predAbove_zero_fullSimplexEquivStdSimplex_coe (y : fullSimplex 2) :
    (StdSimplex.homeomorphI (StdSimplex.map (Fin.predAbove 0) (fullSimplexEquivStdSimplex 2 y)) :
      ℝ) = y.val 1 := by
  have h₂ : (fullSimplexEquivStdSimplex 2 y).weights 2 = y.val 1 :=
    fullSimplexEquivStdSimplex_weights_succ y 1
  rw [StdSimplex.homeomorphI_apply_coe, StdSimplex.weights_map]
  simp [Finsupp.mapDomain, Finsupp.sum_fintype, Fin.sum_univ_three, h₂]

/-- Every face inclusion is continuous in the full-dimensional topology. -/
@[fun_prop]
theorem continuous_simplexFace (p : ℕ) (i : Fin (p + 2)) : Continuous (simplexFace p i) :=
  (fullSimplexEquivStdSimplex (p + 1)).symm.continuous.comp
    ((StdSimplex.continuous_map ℝ i.succAbove).comp
      (fullSimplexEquivStdSimplex p).continuous)

/-- The affine extension to the whole Euclidean ambient space of the map of full-dimensional
simplices induced by a map of vertices `f`. It extends the barycentric weights affinely, pushes them
forward along `f` with `FunOnFinite.linearMap`, and then drops the zeroth coordinate. -/
noncomputable def simplexMapAmbient {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    EuclideanSpace ℝ (Fin m) →ᴬ[ℝ] EuclideanSpace ℝ (Fin n) := by
  let weights : Fin (m + 1) → EuclideanSpace ℝ (Fin m) →ᴬ[ℝ] ℝ :=
    Fin.cons (ContinuousAffineMap.const ℝ _ 1 -
      (∑ k, (EuclideanSpace.proj k :
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)).toContinuousAffineMap)
      fun k ↦ (EuclideanSpace.proj k).toContinuousAffineMap
  let barycentric : EuclideanSpace ℝ (Fin m) →ᴬ[ℝ] (Fin (m + 1) → ℝ) := {
    toAffineMap := AffineMap.pi fun i ↦ (weights i).toAffineMap
    cont := continuous_pi fun i ↦ (weights i).continuous }
  let push : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ f)
  let drop : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj j.succ)
  exact (drop.comp push).toContinuousAffineMap.comp barycentric

/-- Each coordinate of the ambient extension is the sum of the affinely extended barycentric
weights over the vertices sent to the corresponding vertex. -/
theorem simplexMapAmbient_apply {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    simplexMapAmbient f x j =
      ∑ i with f i = j.succ, Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ k, x k) (fun k ↦ x k) i := by
  -- The ambient construction conjugates this coordinate map by the Euclidean/Pi equivalence.
  change FunOnFinite.linearMap ℝ ℝ f _ j.succ = _
  rw [FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases i using Fin.cases <;> simp

/-- The affine ambient extension restricts to the map of full-dimensional simplices induced by
`f`. -/
theorem simplexMapAmbient_coe {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (x : fullSimplex m) :
    simplexMapAmbient f x.val =
      ((fullSimplexEquivStdSimplex n).symm ((fullSimplexEquivStdSimplex m x).map f)).val := by
  ext j
  rw [simplexMapAmbient_apply, fullSimplexEquivStdSimplex_symm_apply,
    StdSimplex.weights_map_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases i using Fin.cases <;> simp

/-- At a point of the full-dimensional simplex, the `j`-th coordinate of the affine ambient
extension of `f` is the barycentric weight at the vertex `j + 1` of the image point. -/
theorem simplexMapAmbient_coe_apply {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (x : fullSimplex m) (j : Fin n) :
    simplexMapAmbient f x.val j = ((fullSimplexEquivStdSimplex m x).map f).weights j.succ := by
  rw [simplexMapAmbient_coe, fullSimplexEquivStdSimplex_symm_apply]

/-- The ambient extension of the `i`-th coface vertex map restricts to the face inclusion. -/
theorem simplexMapAmbient_succAbove_coe {p : ℕ} (i : Fin (p + 2)) (x : fullSimplex p) :
    simplexMapAmbient i.succAbove x.val = (simplexFace p i x).val :=
  simplexMapAmbient_coe _ x

/-- The ambient extension of a vertex map carries the full-dimensional simplex into the
full-dimensional simplex. -/
theorem mapsTo_simplexMapAmbient {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    Set.MapsTo (simplexMapAmbient f) (fullSimplex m) (fullSimplex n) := fun x hx ↦
  simplexMapAmbient_coe f ⟨x, hx⟩ ▸ Subtype.prop _

/-- For an injective vertex map `f`, a coordinate of the ambient extension is the affinely extended
barycentric weight of the unique vertex sent to the corresponding vertex. -/
theorem simplexMapAmbient_apply_of_injective {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (hf : Function.Injective f) (x : EuclideanSpace ℝ (Fin m)) {i : Fin (m + 1)} {j : Fin n}
    (h : f i = j.succ) :
    simplexMapAmbient f x j = Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ k, x k) (fun k ↦ x k) i := by
  rw [simplexMapAmbient_apply, ← h]
  simp [hf.eq_iff, Finset.filter_eq']

/-- A coordinate of the ambient extension whose vertex is not in the range of the vertex map
vanishes. -/
theorem simplexMapAmbient_apply_of_forall_ne {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (x : EuclideanSpace ℝ (Fin m)) {j : Fin n} (h : ∀ i, f i ≠ j.succ) :
    simplexMapAmbient f x j = 0 := by
  rw [simplexMapAmbient_apply]
  simp [h]

/-- The ambient extension of a permutation of the vertices maps the full-dimensional simplex onto
itself. -/
theorem image_simplexMapAmbient_perm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    simplexMapAmbient σ '' fullSimplex m = fullSimplex m := by
  refine Set.Subset.antisymm (mapsTo_simplexMapAmbient σ).image_subset fun z hz ↦ ?_
  let w := (fullSimplexEquivStdSimplex m ⟨z, hz⟩).map σ.symm
  refine ⟨((fullSimplexEquivStdSimplex m).symm w).val, Subtype.prop _, ?_⟩
  simp only [w, simplexMapAmbient_coe, Homeomorph.apply_symm_apply, StdSimplex.map_map,
    Equiv.apply_symm_apply]
  exact congrArg Subtype.val ((congrArg _ (StdSimplex.map_id _)).trans
    ((fullSimplexEquivStdSimplex m).symm_apply_apply _))

/-- Every affine map of barycentric simplices, given by its vertices `v`, read on full-dimensional
simplices, is the restriction of a continuous affine map of the ambient Euclidean spaces. This
extends `simplexMapAmbient_coe` from vertex maps to arbitrary vertices, such as the barycenters
used in barycentric subdivision. -/
theorem exists_continuousAffineMap_eq_affineMapMk {k m : ℕ}
    (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) :
    ∃ A : EuclideanSpace ℝ (Fin k) →ᴬ[ℝ] EuclideanSpace ℝ (Fin m), ∀ x : fullSimplex k,
      A x = ((fullSimplexEquivStdSimplex m).symm
        (StdSimplex.affineMapMk v (fullSimplexEquivStdSimplex k x))).val := by
  -- In coordinates, `x ↦ c₀ + ∑ⱼ xⱼ • (cⱼ₊₁ - c₀)` with `cᵢ` the vertex `v i`.
  let c (i : Fin (k + 1)) := ((fullSimplexEquivStdSimplex m).symm (v i)).val
  refine ⟨(∑ j, (EuclideanSpace.proj j).smulRight (c j.succ - c 0)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ _ (c 0), fun x ↦ ?_⟩
  ext j
  simp [c, Fin.sum_univ_succ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- The full-dimensional simplex affinely spans its Euclidean space. -/
theorem affineSpan_fullSimplex (p : ℕ) : affineSpan ℝ (fullSimplex p) = ⊤ :=
  affineSpan_eq_top_of_nonempty_interior <| by
    rw [(convex_fullSimplex p).convexHull_eq]
    exact nonempty_interior_fullSimplex p

/-- Two continuous affine maps that agree on the full-dimensional simplex are equal. -/
theorem continuousAffineMap_ext_on_fullSimplex {p : ℕ} {W Q : Type*} [AddCommGroup W]
    [Module ℝ W] [TopologicalSpace Q] [AddTorsor W Q]
    {f g : EuclideanSpace ℝ (Fin p) →ᴬ[ℝ] Q} (h : Set.EqOn f g (fullSimplex p)) : f = g :=
  ContinuousAffineMap.toAffineMap_injective (AffineMap.ext_on (affineSpan_fullSimplex p) h)

/-- The ambient extension of the identity vertex map is the identity. -/
@[simp]
theorem simplexMapAmbient_id (n : ℕ) :
    simplexMapAmbient (id : Fin (n + 1) → Fin (n + 1)) = ContinuousAffineMap.id ℝ _ :=
  continuousAffineMap_ext_on_fullSimplex fun x hx ↦ by
    rw [simplexMapAmbient_coe _ ⟨x, hx⟩, StdSimplex.map_id, Homeomorph.symm_apply_apply]
    rfl

/-- The ambient extension of a composite of vertex maps is the composite of their ambient
extensions. -/
theorem simplexMapAmbient_comp {l m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (g : Fin (l + 1) → Fin (m + 1)) :
    simplexMapAmbient (f ∘ g) = (simplexMapAmbient f).comp (simplexMapAmbient g) :=
  continuousAffineMap_ext_on_fullSimplex fun x hx ↦ by
    rw [ContinuousAffineMap.comp_apply, simplexMapAmbient_coe g ⟨x, hx⟩, simplexMapAmbient_coe,
      simplexMapAmbient_coe _ ⟨x, hx⟩, Homeomorph.apply_symm_apply, StdSimplex.map_map,
      Function.comp_def]

/-- The affine coordinate map associated with a vertex tuple in the barycentric simplex. -/
noncomputable def coordinateAffineMap {k m : ℕ} (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin k) →ᴬ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (exists_continuousAffineMap_eq_affineMapMk v).choose

/-- The affine coordinate map restricts to the map of the barycentric simplices given by
the vertex tuple. -/
theorem coordinateAffineMap_apply {k m : ℕ} (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1)))
    (t : fullSimplex k) :
    coordinateAffineMap v t =
      ((fullSimplexEquivStdSimplex m).symm
        (StdSimplex.affineMapMk v (fullSimplexEquivStdSimplex k t))).val := by
  unfold coordinateAffineMap
  exact (exists_continuousAffineMap_eq_affineMapMk v).choose_spec t

/-- A continuous affine map restricting on the full-dimensional simplex to the map of barycentric
simplices given by a vertex tuple is the coordinate affine map of that tuple. -/
theorem eq_coordinateAffineMap {k m : ℕ} {v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))}
    {f : EuclideanSpace ℝ (Fin k) →ᴬ[ℝ] EuclideanSpace ℝ (Fin m)}
    (hf : ∀ t : fullSimplex k, f t =
      ((fullSimplexEquivStdSimplex m).symm
        (StdSimplex.affineMapMk v (fullSimplexEquivStdSimplex k t))).val) :
    f = coordinateAffineMap v :=
  continuousAffineMap_ext_on_fullSimplex fun t ht ↦
    (hf ⟨t, ht⟩).trans (coordinateAffineMap_apply v ⟨t, ht⟩).symm

/-- The coordinate affine map sends the source simplex into the target simplex. -/
theorem mapsTo_coordinateAffineMap {k m : ℕ} (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) :
    Set.MapsTo (coordinateAffineMap v) (fullSimplex k) (fullSimplex m) := by
  intro t ht
  rw [coordinateAffineMap_apply v ⟨t, ht⟩]
  exact Subtype.prop _

/-- The coordinate affine map of a vertex tuple is globally Lipschitz. -/
theorem exists_lipschitzWith_coordinateAffineMap {k m : ℕ}
    (v : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) :
    ∃ L, LipschitzWith L (coordinateAffineMap v) :=
  (coordinateAffineMap v).toAffineMap.lipschitzWith_of_finiteDimensional

/-- The coordinate affine map of a face of a vertex tuple is the coordinate affine map of the
tuple precomposed with the ambient face inclusion. -/
theorem coordinateAffineMap_face {k m : ℕ} (v : Fin (k + 2) → StdSimplex ℝ (Fin (m + 1)))
    (i : Fin (k + 2)) :
    coordinateAffineMap (v ∘ i.succAbove) =
      (coordinateAffineMap v).comp (simplexMapAmbient i.succAbove) := by
  refine continuousAffineMap_ext_on_fullSimplex fun t ht ↦ ?_
  let s : fullSimplex k := ⟨t, ht⟩
  have h := mapsTo_simplexMapAmbient i.succAbove ht
  rw [coordinateAffineMap_apply (v ∘ i.succAbove) s, ContinuousAffineMap.comp_apply,
    coordinateAffineMap_apply v ⟨_, h⟩]
  have heq : (⟨(simplexMapAmbient i.succAbove) t, h⟩ : fullSimplex (k + 1)) =
      simplexFace k i s := Subtype.ext (simplexMapAmbient_succAbove_coe i s)
  rw [heq, fullSimplexEquivStdSimplex_simplexFace]
  congr 2
  simp [StdSimplex.affineMapMk_apply]

/-- The coordinate affine map of a composite vertex tuple is the composite of the coordinate
affine maps. -/
theorem coordinateAffineMap_comp {k m l : ℕ} (v : Fin (m + 1) → StdSimplex ℝ (Fin (l + 1)))
    (w : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) :
    coordinateAffineMap (StdSimplex.affineMapMk v ∘ w) =
      (coordinateAffineMap v).comp (coordinateAffineMap w) := by
  refine continuousAffineMap_ext_on_fullSimplex fun t ht ↦ ?_
  rw [coordinateAffineMap_apply _ ⟨t, ht⟩, ContinuousAffineMap.comp_apply,
    coordinateAffineMap_apply v ⟨coordinateAffineMap w t, mapsTo_coordinateAffineMap w ht⟩]
  have hinner : (⟨coordinateAffineMap w t, mapsTo_coordinateAffineMap w ht⟩ : fullSimplex m) =
      (fullSimplexEquivStdSimplex m).symm
        (StdSimplex.affineMapMk w (fullSimplexEquivStdSimplex k ⟨t, ht⟩)) :=
    Subtype.ext (coordinateAffineMap_apply w ⟨t, ht⟩)
  rw [hinner, Homeomorph.apply_symm_apply, ← StdSimplex.comp_affineMapMk,
    ConvexSpace.AffineMap.coe_comp, Function.comp_apply]

/-- The coordinate affine map of the standard vertex tuple is the identity. -/
@[simp]
theorem coordinateAffineMap_single {k : ℕ} :
    coordinateAffineMap (StdSimplex.single : Fin (k + 1) → StdSimplex ℝ (Fin (k + 1))) =
      ContinuousAffineMap.id ℝ (EuclideanSpace ℝ (Fin k)) :=
  (eq_coordinateAffineMap fun t ↦ by
    rw [ContinuousAffineMap.coe_id, id_eq, StdSimplex.affineMapMk_apply,
      StdSimplex.iConvexComb_single, Homeomorph.symm_apply_apply]).symm

/-! ### The faces in coordinates -/

section Faces

variable {p : ℕ}

/-- The face map of `Δᵖ⁺¹` omitting the vertex `e_j` inserts a zero `j`-th coordinate. -/
theorem simplexMapAmbient_succAbove_succ (j : Fin (p + 1))
    (y : EuclideanSpace ℝ (Fin p)) :
    simplexMapAmbient j.succ.succAbove y = WithLp.toLp 2 (j.insertNth 0 y.ofLp) := by
  ext m
  refine j.succAboveCases ?_ (fun k ↦ ?_) m
  · rw [simplexMapAmbient_apply_of_forall_ne _ fun i ↦ Fin.succAbove_ne j.succ i]
    simp
  · rw [simplexMapAmbient_apply_of_injective (Fin.succAbove_right_injective) _
      (Fin.succ_succAbove_succ j k)]
    simp

/-- The face map of `Δᵖ⁺¹` omitting the origin keeps the coordinates of `y` as the last `p`
coordinates and puts the missing barycentric weight `1 - ∑ k, y k` in front. -/
theorem simplexMapAmbient_succAbove_zero (y : EuclideanSpace ℝ (Fin p)) :
    simplexMapAmbient (Fin.succAbove 0) y =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ k, y k) y.ofLp) := by
  ext m
  rw [simplexMapAmbient_apply_of_injective (Fin.succAbove_right_injective) _
    (Fin.succAbove_zero_apply m)]

/-- The `0`-th face inclusion of `Δ¹` omits the origin and sends `Δ⁰` to the vertex `e₀`. -/
@[simp]
theorem simplexFace_zero_zero (x : fullSimplex 0) :
    simplexFace 0 0 x = ⟨EuclideanSpace.single 0 1, single_one_mem_fullSimplex 0⟩ := by
  apply Subtype.ext
  rw [← simplexMapAmbient_succAbove_coe, simplexMapAmbient_succAbove_zero]
  ext i
  cases i using Fin.cases with
  | zero => simp
  | succ j => exact j.elim0

/-- The `1`-st face inclusion of `Δ¹` omits `e₀` and sends `Δ⁰` to the origin. -/
@[simp]
theorem simplexFace_zero_one (x : fullSimplex 0) :
    simplexFace 0 1 x = ⟨0, zero_mem_fullSimplex 1⟩ := by
  apply Subtype.ext
  rw [← simplexMapAmbient_succAbove_coe]
  have h := simplexMapAmbient_succAbove_succ (0 : Fin 1) x.val
  simpa only [Fin.succ_zero_eq_one] using h.trans (by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => exact j.elim0)

/-- The affine symmetry of `Δᵖ` cycling the vertices `0, …, j` reads the face of `Δᵖ⁺¹` opposite
the origin in the coordinates obtained by deleting the `j`-th one. -/
theorem simplexMapAmbient_cycleRange_symm (j : Fin (p + 1)) (y : EuclideanSpace ℝ (Fin p)) :
    simplexMapAmbient j.cycleRange.symm y =
      WithLp.toLp 2 fun k ↦ (j.insertNth (1 - ∑ k, y k) y.ofLp : Fin (p + 1) → ℝ) k.succ := by
  ext m
  rw [simplexMapAmbient_apply_of_injective j.cycleRange.symm.injective _
    (j.cycleRange.symm_apply_apply m.succ)]
  simp

/-- The point of the face of `Δᵖ⁺¹` opposite the origin whose coordinates other than the `j`-th are
those of `y` is the image under the face map of the cycled point of `Δᵖ`. -/
theorem toLp_insertNth_eq_simplexMapAmbient (j : Fin (p + 1)) (y : EuclideanSpace ℝ (Fin p)) :
    WithLp.toLp 2 (j.insertNth (1 - ∑ k, y k) y.ofLp) =
      simplexMapAmbient (Fin.succAbove 0) (simplexMapAmbient j.cycleRange.symm y) := by
  rw [simplexMapAmbient_succAbove_zero, simplexMapAmbient_cycleRange_symm]
  set x : Fin (p + 1) → ℝ := j.insertNth (1 - ∑ k, y k) y.ofLp
  have hx : ∑ i, x i = 1 := by
    simp [x, Fin.sum_univ_succAbove _ j]
  rw [Fin.sum_univ_succ] at hx
  ext m
  cases m using Fin.cases <;> simp [← hx]

/-- The linear part of the face map omitting the vertex `e_j` sends `e_k` to `e_{j.succAbove k}`.
-/
theorem contLinear_simplexMapAmbient_succAbove_succ (j : Fin (p + 1)) (k : Fin p) :
    (simplexMapAmbient j.succ.succAbove).contLinear (EuclideanSpace.single k 1) =
      EuclideanSpace.single (j.succAbove k) 1 := by
  have h := (simplexMapAmbient j.succ.succAbove).contLinear_apply_vsub
    (EuclideanSpace.single k (1 : ℝ)) 0
  rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
  rw [h, simplexMapAmbient_succAbove_succ, simplexMapAmbient_succAbove_succ]
  ext m
  refine j.succAboveCases ?_ (fun l ↦ ?_) m
  · simp
  · simp [Pi.single_apply]

/-- The linear part of the face map omitting the origin sends `e_k` to the edge vector
`e_{k+1} - e_0`. -/
theorem contLinear_simplexMapAmbient_succAbove_zero (k : Fin p) :
    (simplexMapAmbient (Fin.succAbove 0)).contLinear (EuclideanSpace.single k 1) =
      EuclideanSpace.single k.succ 1 - EuclideanSpace.single 0 1 := by
  have h := (simplexMapAmbient (Fin.succAbove (0 : Fin (p + 2)))).contLinear_apply_vsub
    (EuclideanSpace.single k (1 : ℝ)) 0
  rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
  rw [h, simplexMapAmbient_succAbove_zero, simplexMapAmbient_succAbove_zero]
  ext m
  cases m using Fin.cases <;> simp [Pi.single_apply]

/-- The face maps of `Δᵖ⁺¹` are injective. -/
theorem simplexMapAmbient_succAbove_injective (i : Fin (p + 2)) :
    Function.Injective (simplexMapAmbient (m := p) i.succAbove) := by
  intro y z h
  cases i using Fin.cases with
  | zero =>
    rw [simplexMapAmbient_succAbove_zero, simplexMapAmbient_succAbove_zero] at h
    ext k
    simpa using congrArg (· k.succ) h
  | succ j =>
    rw [simplexMapAmbient_succAbove_succ, simplexMapAmbient_succAbove_succ] at h
    ext k
    simpa using congrArg (· (j.succAbove k)) h

/-- The face maps of `Δᵖ⁺¹` are closed embeddings, so preimages of compact sets under them are
compact. -/
theorem isClosedEmbedding_simplexMapAmbient_succAbove (i : Fin (p + 2)) :
    Topology.IsClosedEmbedding (simplexMapAmbient (m := p) i.succAbove) :=
  ContinuousAffineMap.isClosedEmbedding_of_injective (simplexMapAmbient_succAbove_injective i)

/-- Preimages of compact sets under the face maps of `Δᵖ⁺¹` are compact, so the face maps are
proper from all of `ℝᵖ` and pull test forms back to test forms. -/
theorem isCompact_inter_preimage_simplexMapAmbient_succAbove (i : Fin (p + 2))
    {K : Set (EuclideanSpace ℝ (Fin (p + 1)))} (hK : IsCompact K) :
    IsCompact (((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin p))) :
      Set (EuclideanSpace ℝ (Fin p))) ∩ simplexMapAmbient i.succAbove ⁻¹' K) := by
  simpa using (isClosedEmbedding_simplexMapAmbient_succAbove i).isCompact_preimage hK

end Faces

end TauCeti
