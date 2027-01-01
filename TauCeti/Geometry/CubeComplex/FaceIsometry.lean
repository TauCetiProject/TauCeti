/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.CubeComplex.Basic
import TauCeti.Combinatorics.SimpleGraph.Hamming
import TauCeti.InformationTheory.Hamming

/-!
# Isometries between faces of cubes

Every isometry between two faces of unit cubes is a cube isometry: a bijection between the free
coordinates of the faces followed by reflections `t ↦ 1 - t` of some of them. So the gluing maps of
a cube complex, which are only assumed to be isometries of the Euclidean distance, carry vertices to
vertices and edges to edges, and preserve every distance that permutations and reflections of the
coordinates preserve.

The proof recovers the coordinates of a point from distances. Two points of a face with `k` free
coordinates are at distance at most `√k`, with equality only for opposite vertices, so an isometry
carries vertices to vertices. It then carries the edges at a vertex to the edges at its image, and
the coordinate of a point along an edge is determined by its distances to the two ends.

## Main statements

* `TauCeti.CubeComplex.exists_equiv_of_isometryEquiv`: an isometry between faces of cubes is a
  bijection of the free coordinates followed by reflections.
* `TauCeti.CubeComplex.exists_cubeVertex_eq_of_isometryEquiv`: an isometry between faces carries
  vertices to vertices.

## References

* M. R. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer (1999),
  Chapter I.7.
-/

public section

namespace TauCeti.CubeComplex

variable {k m : ℕ} {f : Fin k → Option Bool} {g : Fin m → Option Bool}

/-- On a face, each coordinate contributes at most `1` to the square of a distance, and only the
free coordinates contribute. -/
private theorem dist_coord_sq_le {a b : unitCube k} (ha : a ∈ cubeFace f) (hb : b ∈ cubeFace f)
    (l : Fin k) : dist (a.val l) (b.val l) ^ 2 ≤ if f l = none then 1 else 0 := by
  rcases hl : f l with - | c
  · have h := Real.dist_le_of_mem_Icc_01 (coord_mem_Icc a l) (coord_mem_Icc b l)
    rw [ite_eq_left rfl]
    exact pow_le_one₀ dist_nonneg h
  · simp [mem_cubeFace.1 ha l c hl, mem_cubeFace.1 hb l c hl]

/-- Two points of a face are at distance at most the square root of its dimension. -/
private theorem dist_sq_le_card {a b : unitCube k} (ha : a ∈ cubeFace f) (hb : b ∈ cubeFace f) :
    dist a b ^ 2 ≤ Fintype.card {l // f l = none} := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fintype.card_subtype, ← Finset.sum_boole]
  exact Finset.sum_le_sum fun l _ ↦ dist_coord_sq_le ha hb l

/-- Points of a face whose distance is the square root of its dimension are vertices. -/
private theorem exists_cubeVertex_eq_of_dist_sq_eq {a b : unitCube k} (ha : a ∈ cubeFace f)
    (hb : b ∈ cubeFace f) (hab : dist a b ^ 2 = Fintype.card {l // f l = none}) :
    ∃ v, cubeVertex v = a := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fintype.card_subtype, ← Finset.sum_boole,
    Finset.sum_eq_sum_iff_of_le fun l _ ↦ dist_coord_sq_le ha hb l] at hab
  refine exists_cubeVertex_eq_iff.2 fun l ↦ ?_
  rcases hl : f l with - | c
  · have h := hab l (Finset.mem_univ l)
    have ha := coord_mem_Icc a l
    have hb := coord_mem_Icc b l
    rw [ite_eq_left hl, pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero, Real.dist_eq] at h
    obtain ⟨ha₀, ha₁⟩ := ha
    obtain ⟨hb₀, hb₁⟩ := hb
    rcases abs_cases (a.val l - b.val l) with h' | h'
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  · cases c <;> simp [mem_cubeFace.1 ha l _ hl]

/-- Opposite vertices of a face are at distance the square root of its dimension. -/
private theorem exists_dist_sq_eq_card {v : Fin k → Bool} (hv : cubeVertex v ∈ cubeFace f) :
    ∃ w, cubeVertex w ∈ cubeFace f ∧
      dist (cubeVertex v) (cubeVertex w) ^ 2 = Fintype.card {l // f l = none} := by
  refine ⟨fun l ↦ (f l).getD !v l, cubeVertex_getD_mem_cubeFace f _, ?_⟩
  rw [dist_sq_cubeVertex, hammingDist, Fintype.card_subtype]
  congr 2
  ext l
  rcases hl : f l with - | c
  · simp [hl]
  · simp [hl, cubeVertex_mem_cubeFace.1 hv l c hl]

/-- An isometry between faces preserves the distances of the cubes. -/
private theorem dist_val_isometryEquiv (h : cubeFace f ≃ᵢ cubeFace g) (a b : cubeFace f) :
    dist (h a).val (h b).val = dist a.val b.val := by
  rw [← Subtype.dist_eq, h.dist_eq, Subtype.dist_eq]

/-- A face isometric to another has at most as many free coordinates. -/
private theorem card_le_of_isometryEquiv (h : cubeFace f ≃ᵢ cubeFace g) :
    Fintype.card {l // f l = none} ≤ Fintype.card {l // g l = none} := by
  have hv := cubeVertex_getD_mem_cubeFace f fun _ ↦ false
  obtain ⟨w, hw, hvw⟩ := exists_dist_sq_eq_card hv
  have := dist_sq_le_card (h ⟨_, hv⟩).property (h ⟨_, hw⟩).property
  rw [dist_val_isometryEquiv, hvw] at this
  exact_mod_cast this

/-- Isometric faces of cubes have the same number of free coordinates. -/
theorem card_eq_of_isometryEquiv (h : cubeFace f ≃ᵢ cubeFace g) :
    Fintype.card {l // f l = none} = Fintype.card {l // g l = none} :=
  (card_le_of_isometryEquiv h).antisymm (card_le_of_isometryEquiv h.symm)

/-- An isometry between faces of cubes carries vertices to vertices. -/
theorem exists_cubeVertex_eq_of_isometryEquiv (h : cubeFace f ≃ᵢ cubeFace g) {v : Fin k → Bool}
    (hv : cubeVertex v ∈ cubeFace f) : ∃ w, cubeVertex w = (h ⟨cubeVertex v, hv⟩).val := by
  obtain ⟨w, hw, hvw⟩ := exists_dist_sq_eq_card hv
  refine exists_cubeVertex_eq_of_dist_sq_eq (h ⟨_, hv⟩).property (h ⟨_, hw⟩).property ?_
  rw [dist_val_isometryEquiv, hvw, card_eq_of_isometryEquiv h]

/-- The distances from a point `z` to the two ends of an edge determine the coordinate of `z` along
the edge. -/
private theorem dist_sq_cubeVertex_update (z : unitCube k) (v : Fin k → Bool) (l : Fin k) :
    dist z (cubeVertex (Function.update v l !v l)) ^ 2 =
      dist z (cubeVertex v) ^ 2 + 1 - 2 * if v l then 1 - z.val l else z.val l := by
  simp only [Subtype.dist_eq, EuclideanSpace.dist_sq_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
    ← Finset.add_sum_erase (a := l) _ (fun i ↦ dist (z.val i) ((cubeVertex v).val i) ^ 2)
      (Finset.mem_univ l),
    Finset.sum_congr rfl fun i hi ↦ by
      rw [cubeVertex_apply, Function.update_of_ne (Finset.ne_of_mem_erase hi), ← cubeVertex_apply]]
  cases hv : v l <;> simp [hv, Real.dist_eq, sq_abs] <;> ring

/-- Flipping a free coordinate of a vertex of a face gives a vertex of the face. -/
private theorem cubeVertex_update_mem_cubeFace {v : Fin k → Bool} (hv : cubeVertex v ∈ cubeFace f)
    {l : Fin k} (hl : f l = none) (b : Bool) :
    cubeVertex (Function.update v l b) ∈ cubeFace f :=
  cubeVertex_mem_cubeFace.2 fun i c hi ↦ by
    rw [Function.update_of_ne (by rintro rfl; simp [hl] at hi)]
    exact cubeVertex_mem_cubeFace.1 hv i c hi

/-- Let an isometry between faces carry the vertex `v` to the vertex `w`. It carries the edge at `v`
in a free direction `l` to an edge at `w`, in a free direction `i`, and the distance of a point
to `v` along `l` is the distance of its image to `w` along `i`. -/
private theorem exists_coord_eq_of_isometryEquiv (h : cubeFace f ≃ᵢ cubeFace g) {v : Fin k → Bool}
    (hv : cubeVertex v ∈ cubeFace f) {w : Fin m → Bool}
    (hw : cubeVertex w = (h ⟨cubeVertex v, hv⟩).val) {l : Fin k} (hl : f l = none) :
    ∃ i, g i = none ∧ ∀ z : cubeFace f,
      (if w i then 1 - (h z).val.val i else (h z).val.val i) =
        if v l then 1 - z.val.val l else z.val.val l := by
  have hu := cubeVertex_update_mem_cubeFace hv hl (!v l)
  obtain ⟨u, hu'⟩ := exists_cubeVertex_eq_of_isometryEquiv h hu
  -- The image of the other end of the edge differs from `w` in exactly one coordinate.
  have hwu : hammingDist w u = 1 := by
    have h1 := dist_sq_cubeVertex w u
    rw [hw, hu', dist_val_isometryEquiv, dist_sq_cubeVertex,
      hammingDist_update_eq_one v l (Bool.not_ne_self _).symm] at h1
    exact_mod_cast h1.symm
  obtain ⟨i, hi, rfl⟩ := SimpleGraph.hypercube_adj_iff_exists_update_not.1
    (SimpleGraph.hammingGraph_adj.2 hwu)
  refine ⟨i, ?_, fun z ↦ ?_⟩
  · by_contra hne
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
    have h₁ := cubeVertex_mem_cubeFace.1 (hw ▸ (h _).property) i c hc
    have h₂ := cubeVertex_mem_cubeFace.1 (hu' ▸ (h _).property) i c hc
    simp [h₁] at h₂
  · have h₁ := dist_sq_cubeVertex_update (h z).val w i
    rw [hu', hw, dist_val_isometryEquiv, dist_val_isometryEquiv, dist_sq_cubeVertex_update] at h₁
    linarith

/-- **Isometries between faces of cubes are cube isometries.** An isometry between two faces is a
bijection `σ` of their free coordinates followed by the reflections `t ↦ 1 - t` of the coordinates
with `s l = true`. The fixed coordinates of the two faces are constant. -/
theorem exists_equiv_of_isometryEquiv (h : cubeFace f ≃ᵢ cubeFace g) :
    ∃ (σ : {l // f l = none} ≃ {i // g i = none}) (s : {l // f l = none} → Bool),
      ∀ (z : cubeFace f) (l : {l // f l = none}),
        (h z).val.val (σ l) = if s l then 1 - z.val.val l else z.val.val l := by
  let v : Fin k → Bool := fun l ↦ (f l).getD false
  have hv : cubeVertex v ∈ cubeFace f := cubeVertex_getD_mem_cubeFace f _
  obtain ⟨w, hw⟩ := exists_cubeVertex_eq_of_isometryEquiv h hv
  choose i hi hcoord using fun l : {l // f l = none} ↦
    exists_coord_eq_of_isometryEquiv h hv hw l.property
  have hinj : Function.Injective fun l ↦ (⟨i l, hi l⟩ : {i // g i = none}) := fun l l' hll' ↦ by
    -- The other end of the edge at `v` in the direction `l` has distance `1` to `v` along `l` and
    -- `0` along every other direction.
    by_contra hne
    have hu := cubeVertex_update_mem_cubeFace hv l.property (!v l)
    have h₁ := hcoord l ⟨_, hu⟩
    have h₂ := hcoord l' ⟨_, hu⟩
    rw [Subtype.mk.injEq] at hll'
    rw [← hll', h₁] at h₂
    have hne' : l'.val ≠ l.val := fun h ↦ hne (Subtype.ext h.symm)
    cases hvl : v l <;> cases hvl' : v l' <;>
      simp [hvl, hvl', Function.update_of_ne hne'] at h₂
  refine ⟨.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, card_eq_of_isometryEquiv h⟩), fun l ↦ v l ^^ w (i l), fun z l ↦ ?_⟩
  have hz := hcoord l z
  rw [Equiv.ofBijective_apply]
  cases hvl : v l <;> cases hwl : w (i l) <;> simp [hvl, hwl] at hz ⊢ <;> linarith

end TauCeti.CubeComplex
