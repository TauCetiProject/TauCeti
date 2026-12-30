/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.Combinatorics.Matroid.Graphic
public import TauCeti.Combinatorics.Matroid.Linear.Basic
public import TauCeti.Combinatorics.SimpleGraph.Rigidity.Matrix
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Combinatorics.Matroid.Linear.CompleteGraph
import TauCeti.Combinatorics.Matroid.Linear.Matrix
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.Matrix.Rank.AlgebraicIndependent
import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicIndependent

/-!
# The generic rigidity matroid of a graph

Let `G` be a simple graph on `V` and `p : V → ℝᵈ` a placement of its vertices. Whether a set of
rows of the rigidity matrix `R(G, p)` is linearly independent depends on `p`, but only through
degenerate positions: a minor of `R(G, p)` is a polynomial with rational coefficients in the
coordinates of `p`, so if it is nonzero at some placement then it is nonzero at every generic
placement, one whose coordinates are algebraically independent over `ℚ`. So the linearly
independent sets of rows are the same at all generic placements. They are the independent sets of
the `d`-dimensional *generic rigidity matroid* `R_d(G)`, whose ground set is the edge set of `G`,
and whose rank function takes the largest rank of the rows over all placements.

The rigidity matroid of a subgraph is a restriction of that of the graph, and in dimension one the
rigidity matroid is the cycle matroid: on the line, the row of an edge `uv` is `p u - p v` times its
signed incidence vector.

The matroid is defined for graphs on countably many vertices, for which generic placements exist.

## Main definitions

* `TauCeti.IsGenericPlacement`: the coordinates of a placement are algebraically independent.
* `SimpleGraph.rigidityMatroid G d`: the `d`-dimensional generic rigidity matroid of `G`.

## Main results

* `TauCeti.exists_isGenericPlacement`: generic placements exist.
* `SimpleGraph.linearIndepOn_rigidityMatrix_iff`: a set of rows is linearly independent at a given
  generic placement exactly when it is at some placement.
* `SimpleGraph.linearIndepOn_rigidityMatrix_one_iff`: at a placement on the line with distinct
  points, the independent sets of rows are the forests.
* `SimpleGraph.rigidityMatroid_indep_iff` and
  `TauCeti.IsGenericPlacement.rigidityMatroid_indep_iff`: the independent sets of the rigidity
  matroid, in terms of some placement and of a given generic one.
* `TauCeti.IsGenericPlacement.eRk_rigidityMatroid_image` and
  `SimpleGraph.isGreatest_eRk_rigidityMatroid_image`: the rank function.
* `TauCeti.IsGenericPlacement.eRank_rigidityMatroid`: the rank of the matroid is the rank of the
  rigidity matrix at a generic placement.
* `SimpleGraph.Hom.rigidityMatroid_map`, `SimpleGraph.rigidityMatroid_eq_restrict_of_le` and
  `SimpleGraph.Iso.rigidityMatroid_map`: injective homomorphisms, subgraphs and isomorphisms.
* `SimpleGraph.rigidityMatroid_one`: the one-dimensional rigidity matroid is the cycle matroid.

## References

* D. Garamvölgyi, T. Jordán, Cs. Király, S. Villányi, *Highly connected orientations from
  edge-disjoint rigid subgraphs*, Forum of Mathematics, Pi 13 (2025), §2.1.
-/

public section

open Matrix Matroid MvPolynomial Set

namespace TauCeti

variable {V W : Type*} {d : ℕ}

/-- A placement `p : V → ℝᵈ` is generic if its coordinates are algebraically independent over
`ℚ`. -/
def IsGenericPlacement (p : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  AlgebraicIndependent ℚ fun vk : V × Fin d ↦ p vk.1 vk.2

/-- A placement is generic exactly when its coordinates are algebraically independent over `ℚ`. -/
theorem isGenericPlacement_iff {p : V → EuclideanSpace ℝ (Fin d)} :
    IsGenericPlacement p ↔ AlgebraicIndependent ℚ fun vk : V × Fin d ↦ p vk.1 vk.2 :=
  Iff.rfl

/-- Countably many points have a generic placement in `ℝᵈ`. -/
theorem exists_isGenericPlacement (V : Type*) [Countable V] (d : ℕ) :
    ∃ p : V → EuclideanSpace ℝ (Fin d), IsGenericPlacement p := by
  obtain ⟨x, hx⟩ := (dense_setOf_algebraicIndependent (ι := V × Fin d) (R := ℚ) (E := ℝ)).nonempty
  exact ⟨fun v ↦ WithLp.toLp 2 fun k ↦ x (v, k), by simpa [isGenericPlacement_iff] using hx⟩

namespace IsGenericPlacement

variable {p : V → EuclideanSpace ℝ (Fin d)}

/-- The same coordinate of two distinct points of a generic placement takes different values. -/
theorem apply_ne_apply (hp : IsGenericPlacement p) {u v : V} (huv : u ≠ v) (k : Fin d) :
    p u k ≠ p v k := fun h ↦
  huv (congrArg Prod.fst (AlgebraicIndependent.injective hp (a₁ := (u, k)) (a₂ := (v, k)) h))

/-- In positive dimension the points of a generic placement are distinct. -/
theorem injective [NeZero d] (hp : IsGenericPlacement p) : Function.Injective p := fun _ _ h ↦
  by_contra fun huv ↦ hp.apply_ne_apply huv 0 (by rw [h])

/-- A subfamily of a generic placement is generic. -/
theorem comp {q : W → EuclideanSpace ℝ (Fin d)} (hq : IsGenericPlacement q) {f : V → W}
    (hf : Function.Injective f) : IsGenericPlacement (q ∘ f) :=
  AlgebraicIndependent.comp hq (Prod.map f id) (hf.prodMap Function.injective_id)

end IsGenericPlacement

end TauCeti

open TauCeti

namespace SimpleGraph

section Matrix

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {d : ℕ}

variable (G d) in
/-- The rigidity matrix of the placement whose coordinates are the variables. -/
private noncomputable def polynomialRigidityMatrix :
    Matrix G.edgeSet (V × Fin d) (MvPolynomial (V × Fin d) ℚ) :=
  Matrix.of fun e wk ↦
    if h : wk.1 ∈ (e : Sym2 V) then X wk - X (Sym2.Mem.other h, wk.2) else 0

/-- The rigidity matrix of a placement is the value of the polynomial matrix. -/
private theorem polynomialRigidityMatrix_map (p : V → EuclideanSpace ℝ (Fin d)) :
    (G.polynomialRigidityMatrix d).map (aeval fun vk : V × Fin d ↦ p vk.1 vk.2) =
      G.rigidityMatrix p := by
  ext e ⟨w, k⟩
  by_cases h : w ∈ (e : Sym2 V)
  · simp [polynomialRigidityMatrix, rigidityMatrix_apply_of_mem h, h]
  · simp [polynomialRigidityMatrix, rigidityMatrix_apply_of_notMem h, h]

variable {p : V → EuclideanSpace ℝ (Fin d)} {F : Set G.edgeSet}

/-- **Independence of rows is generic.** A set of rows of the rigidity matrix is linearly
independent at a generic placement exactly when it is at some placement. -/
theorem linearIndepOn_rigidityMatrix_iff (hp : IsGenericPlacement p) :
    LinearIndepOn ℝ (G.rigidityMatrix p).row F ↔
      ∃ q : V → EuclideanSpace ℝ (Fin d), LinearIndepOn ℝ (G.rigidityMatrix q).row F := by
  refine ⟨fun h ↦ ⟨p, h⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  rw [← polynomialRigidityMatrix_map] at hq ⊢
  exact AlgebraicIndependent.linearIndepOn_row_map_aeval hp hq

/-- The rank of a set of rows of the rigidity matrix is largest at a generic placement. -/
theorem rank_rigidityMatrix_submatrix_le [Finite V] (hp : IsGenericPlacement p)
    (q : V → EuclideanSpace ℝ (Fin d)) (F : Set G.edgeSet) :
    ((G.rigidityMatrix q).submatrix ((↑) : F → G.edgeSet) id).rank ≤
      ((G.rigidityMatrix p).submatrix ((↑) : F → G.edgeSet) id).rank := by
  rw [← polynomialRigidityMatrix_map, ← polynomialRigidityMatrix_map]
  exact AlgebraicIndependent.rank_map_aeval_le hp
    ((G.polynomialRigidityMatrix d).submatrix ((↑) : F → G.edgeSet) id) _

/-- **Dimension one.** At a placement on the line with distinct points, in particular at a generic
one, a set of rows of the rigidity matrix is linearly independent exactly when its edges form a
forest. -/
theorem linearIndepOn_rigidityMatrix_one_iff {p : V → EuclideanSpace ℝ (Fin 1)}
    (hp : Function.Injective p) :
    LinearIndepOn ℝ (G.rigidityMatrix p).row F ↔
      (fromEdgeSet ((↑) '' F : Set (Sym2 V))).IsAcyclic := by
  let : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  -- Orient each edge from its smaller end.
  have hs : G.edgeSet ⊆ range (completeGraphEdge (α := V)) :=
    (edgeSet_mono le_top).trans_eq range_completeGraphEdge.symm
  obtain ⟨t, ht, htinj⟩ : ∃ t : G.edgeSet → {t : V × V // t.1 < t.2},
      (∀ e, completeGraphEdge (t e) = (e : Sym2 V)) ∧ Function.Injective t :=
    ⟨rangeSplitting completeGraphEdge ∘ inclusion hs,
      fun e ↦ (apply_rangeSplitting completeGraphEdge _).trans (coe_inclusion hs e),
      (rangeSplitting_injective _).comp (inclusion_injective hs)⟩
  have hc (e : G.edgeSet) : p (t e).val.1 0 - p (t e).val.2 0 ≠ 0 := fun h ↦
    (t e).property.ne (hp (PiLp.ext fun k ↦ by rw [Subsingleton.elim k 0, sub_eq_zero.1 h]))
  -- On the line, the row of an edge is a nonzero multiple of its signed incidence vector.
  have hrow : LinearMap.funLeft ℝ ℝ (Equiv.prodUnique V (Fin 1)).symm ∘ (G.rigidityMatrix p).row =
      fun e ↦ Units.mk0 _ (hc e) • completeGraphVector ℝ V (t e) := by
    ext e w
    have hadj : G.Adj (t e).val.1 (t e).val.2 := by
      rw [← mem_edgeSet, ← completeGraphEdge_def, ht]
      exact e.property
    have he : e = ⟨s((t e).val.1, (t e).val.2), hadj⟩ := Subtype.ext
      ((ht e).symm.trans (completeGraphEdge_def _))
    have hw := rigidityMatrix_apply_mk (p := p) hadj w 0
    rw [← he] at hw
    simp only [Function.comp_apply, LinearMap.funLeft_apply, Equiv.prodUnique_symm_apply,
      Fin.default_eq_zero, row_apply, hw, completeGraphVector_def, Pi.smul_apply, Units.smul_def,
      Units.val_mk0, smul_eq_mul]
    rw [mul_comm]
    -- The two sides now differ only in the instance of `DecidableEq V` used by `Pi.single`.
    congr!
  have hinj : Function.Injective (LinearMap.funLeft ℝ ℝ (Equiv.prodUnique V (Fin 1)).symm) :=
    LinearMap.funLeft_injective_of_surjective _ _ _ (Equiv.surjective _)
  have himg : completeGraphEdge '' (t '' F) = (↑) '' F := by simp [image_image, ht]
  rw [← LinearMap.linearIndepOn_iff_of_injOn _ hinj.injOn, hrow, ← himg,
    ← linearIndepOn_completeGraphVector_iff (K := ℝ)]
  exact (LinearIndependent.units_smul_iff (fun e : F ↦ completeGraphVector ℝ V (t e))
    fun e : F ↦ Units.mk0 _ (hc e)).trans (linearIndepOn_image_iff _ htinj.injOn).symm

end Matrix

/-! ### The matroid -/

variable {V : Type*} [Countable V] {G : SimpleGraph V} {d : ℕ}

open Classical in
/-- The `d`-dimensional generic rigidity matroid `R_d(G)` of a graph `G`: the matroid with ground
set the edge set of `G` whose independent sets are the sets of edges for which the rows of the
rigidity matrix are linearly independent at a generic placement. It does not depend on the generic
placement (`TauCeti.IsGenericPlacement.rigidityMatroid_indep_iff`). -/
noncomputable def rigidityMatroid (G : SimpleGraph V) (d : ℕ) : Matroid (Sym2 V) :=
  (linearMatroid ℝ (G.rigidityMatrix (exists_isGenericPlacement V d).choose).row).mapEmbedding
    (Function.Embedding.subtype _)

/-- The ground set of the rigidity matroid is the edge set of the graph. -/
@[simp]
theorem rigidityMatroid_ground : (G.rigidityMatroid d).E = G.edgeSet := by
  simp [rigidityMatroid]

/-- A set of edges is independent in the rigidity matroid exactly when the corresponding rows of
the rigidity matrix are linearly independent at some placement. -/
@[simp]
theorem rigidityMatroid_indep_iff [DecidableEq V] {I : Set (Sym2 V)} :
    (G.rigidityMatroid d).Indep I ↔ I ⊆ G.edgeSet ∧
      ∃ q : V → EuclideanSpace ℝ (Fin d),
        LinearIndepOn ℝ (G.rigidityMatrix q).row ((↑) ⁻¹' I) := by
  rw [← linearIndepOn_rigidityMatrix_iff (exists_isGenericPlacement V d).choose_spec, and_comm,
    rigidityMatroid, mapEmbedding_indep_iff, linearMatroid_indep_iff]
  -- The definition uses the classical decidability of equality on `V`.
  congr! 2
  · congr!
  · exact Subtype.range_coe

/-- The rigidity matroid of a graph with finitely many edges is finite. -/
instance [Finite G.edgeSet] : (G.rigidityMatroid d).Finite := by
  rw [rigidityMatroid]
  infer_instance

/-- The rigidity matroid is finitary. -/
instance : (G.rigidityMatroid d).Finitary := by
  rw [rigidityMatroid]
  infer_instance

end SimpleGraph

/-! ### The rigidity matroid at a generic placement -/

namespace TauCeti.IsGenericPlacement

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {d : ℕ}
  {p : V → EuclideanSpace ℝ (Fin d)}

/-- **The rigidity matroid is the row matroid at every generic placement**: a set of edges is
independent exactly when the corresponding rows of the rigidity matrix are linearly independent. -/
theorem rigidityMatroid_indep_iff [Countable V] (hp : IsGenericPlacement p) {I : Set (Sym2 V)} :
    (G.rigidityMatroid d).Indep I ↔
      I ⊆ G.edgeSet ∧ LinearIndepOn ℝ (G.rigidityMatrix p).row ((↑) ⁻¹' I) := by
  rw [SimpleGraph.rigidityMatroid_indep_iff, SimpleGraph.linearIndepOn_rigidityMatrix_iff hp]

/-- As a matroid on the type of edges, the rigidity matroid is the linear matroid of the rows of
the rigidity matrix at any generic placement. -/
theorem isLinearMatroid_comap_rigidityMatroid [Countable V] (hp : IsGenericPlacement p) :
    ((G.rigidityMatroid d).comap ((↑) : G.edgeSet → Sym2 V)).IsLinearMatroid ℝ
      (G.rigidityMatrix p).row where
  ground_eq := by simp
  indep_iff {I} := by
    rw [comap_indep_iff_of_injOn Subtype.val_injective.injOn, hp.rigidityMatroid_indep_iff,
      preimage_image_eq _ Subtype.val_injective, and_iff_right (Subtype.coe_image_subset _ _)]

/-- The rank of a set of edges in the rigidity matroid is the rank of the corresponding rows of the
rigidity matrix at any generic placement. -/
theorem eRk_rigidityMatroid_image [Finite V] (hp : IsGenericPlacement p) (F : Set G.edgeSet) :
    (G.rigidityMatroid d).eRk ((↑) '' F) =
      ((G.rigidityMatrix p).submatrix ((↑) : F → G.edgeSet) id).rank := by
  rw [← eRk_comap, hp.isLinearMatroid_comap_rigidityMatroid.eRk_eq_rank_submatrix]

/-- The rank of the rigidity matroid is the rank of the rigidity matrix at any generic placement. -/
theorem eRank_rigidityMatroid [Finite V] (hp : IsGenericPlacement p) :
    (G.rigidityMatroid d).eRank = (G.rigidityMatrix p).rank := by
  rw [← hp.isLinearMatroid_comap_rigidityMatroid.eRank_eq_rank, ← eRk_univ_eq (comap _ _),
    eRk_comap, image_univ, Subtype.range_coe,
    eRk_eq_eRank SimpleGraph.rigidityMatroid_ground.subset]

end TauCeti.IsGenericPlacement

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}

/-- The rank of a set of edges in the rigidity matroid is the largest rank of the corresponding
rows of the rigidity matrix, over all placements. -/
theorem isGreatest_eRk_rigidityMatroid_image [Finite V] [DecidableEq V] (F : Set G.edgeSet) :
    IsGreatest (range fun q : V → EuclideanSpace ℝ (Fin d) ↦
      (((G.rigidityMatrix q).submatrix ((↑) : F → G.edgeSet) id).rank : ℕ∞))
      ((G.rigidityMatroid d).eRk ((↑) '' F)) := by
  obtain ⟨p, hp⟩ := exists_isGenericPlacement V d
  rw [hp.eRk_rigidityMatroid_image]
  refine ⟨mem_range_self p, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact Nat.cast_le.2 (rank_rigidityMatrix_submatrix_le hp q F)

/-! ### Subgraphs and isomorphisms -/

section Hom

variable [Countable V] [Countable W]

/-- An injective homomorphism of graphs preserves and reflects independence in the rigidity
matroids. -/
theorem Hom.rigidityMatroid_indep_image_iff (f : G →g H) (hf : Function.Injective f)
    {I : Set (Sym2 V)} (hI : I ⊆ G.edgeSet) :
    (H.rigidityMatroid d).Indep (Sym2.map f '' I) ↔ (G.rigidityMatroid d).Indep I := by
  classical
  obtain ⟨F, rfl⟩ := subset_range_iff_exists_image_eq.1 (hI.trans_eq Subtype.range_coe.symm)
  rw [image_comm (g' := Subtype.val) (f' := f.mapEdgeSet) fun e ↦ (f.mapEdgeSet_coe e).symm]
  simp only [rigidityMatroid_indep_iff, Subtype.coe_image_subset, true_and,
    preimage_image_eq _ Subtype.val_injective, f.linearIndepOn_rigidityMatrix_image_iff hf]
  -- Every placement of `G` extends along `f` to a placement of `H`.
  exact (hf.surjective_comp_right.exists (p := fun q : V → EuclideanSpace ℝ (Fin d) ↦
    LinearIndepOn ℝ (G.rigidityMatrix q).row F)).symm

/-- Along an injective homomorphism of graphs, the rigidity matroid of the source is carried to the
restriction of the rigidity matroid of the target to the image. -/
theorem Hom.rigidityMatroid_map (f : G →g H) (hf : Function.Injective f) :
    (G.rigidityMatroid d).map (Sym2.map f) (Sym2.map.injective hf).injOn =
      H.rigidityMatroid d ↾ (Sym2.map f '' G.edgeSet) := by
  refine ext_indep (by simp) fun I hI ↦ ?_
  rw [map_ground, rigidityMatroid_ground] at hI
  obtain ⟨J, hJ, rfl⟩ := subset_image_iff.1 hI
  rw [map_image_indep_iff (by simpa using hJ), restrict_indep_iff,
    f.rigidityMatroid_indep_image_iff hf hJ, and_iff_left hI]

/-- The rigidity matroid of a spanning subgraph is the restriction to its edges. -/
theorem rigidityMatroid_eq_restrict_of_le {G' : SimpleGraph V} (h : G' ≤ G) :
    G'.rigidityMatroid d = G.rigidityMatroid d ↾ G'.edgeSet := by
  simpa using (Hom.ofLE h).rigidityMatroid_map (d := d) Function.injective_id

/-- Isomorphic graphs have isomorphic rigidity matroids. -/
theorem Iso.rigidityMatroid_map (φ : G ≃g H) :
    (G.rigidityMatroid d).map (Sym2.map φ) (Sym2.map.injective φ.injective).injOn =
      H.rigidityMatroid d := by
  refine (Hom.rigidityMatroid_map (φ : G →g H) φ.injective).trans ?_
  exact restrict_eq_self_iff.2 (φ.bijOn_edgeSet.image_eq.trans rigidityMatroid_ground.symm)

end Hom

/-! ### Dimensions zero and one -/

/-- In dimension zero every edge is a loop of the rigidity matroid. -/
@[simp]
theorem rigidityMatroid_zero [Countable V] : G.rigidityMatroid 0 = loopyOn G.edgeSet := by
  classical
  obtain ⟨p, hp⟩ := exists_isGenericPlacement V 0
  refine eq_loopyOn_iff_loops.2 ⟨(loops_subset_ground _).trans_eq rigidityMatroid_ground
    |>.antisymm fun e he ↦ ?_, rigidityMatroid_ground⟩
  exact comap_isLoop_iff.1 <| (hp.isLinearMatroid_comap_rigidityMatroid.isLoop_iff (i := ⟨e, he⟩)).2
    (Subsingleton.elim _ _)

/-- In positive dimension the rigidity matroid has no loops: a single edge is independent. -/
instance [Countable V] [NeZero d] : (G.rigidityMatroid d).Loopless := by
  classical
  obtain ⟨p, hp⟩ := exists_isGenericPlacement V d
  refine loopless_iff_forall_not_isLoop.2 fun e he hl ↦ ?_
  rw [rigidityMatroid_ground] at he
  -- The row of a loop vanishes.
  have h := (hp.isLinearMatroid_comap_rigidityMatroid.isLoop_iff (i := ⟨e, he⟩)).1
    (comap_isLoop_iff.2 hl)
  clear hl
  induction e with
  | _ u v =>
    have h0 := (rigidityMatrix_apply_mk (p := p) he u 0).symm.trans (congrFun h (u, 0))
    simp [(G.ne_of_adj he), sub_eq_zero, hp.apply_ne_apply (G.ne_of_adj he)] at h0

/-- **The rigidity matroid in dimension one is the cycle matroid**: a set of edges is independent
exactly when it is the edge set of a forest. -/
@[simp]
theorem rigidityMatroid_one [Countable V] : G.rigidityMatroid 1 = G.cycleMatroid := by
  classical
  obtain ⟨p, hp⟩ := exists_isGenericPlacement V 1
  refine G.isGraphicMatroid_iff_eq_cycleMatroid.1 ⟨rigidityMatroid_ground, fun {I} ↦ ?_⟩
  rw [hp.rigidityMatroid_indep_iff]
  refine and_congr_right fun hI ↦ ?_
  rw [linearIndepOn_rigidityMatrix_one_iff hp.injective, Subtype.image_preimage_coe,
    inter_eq_right.2 hI]

end SimpleGraph
