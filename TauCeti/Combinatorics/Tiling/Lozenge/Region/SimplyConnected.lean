/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Cochain
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.Combinatorics.Tiling.Lozenge.Region.Topology
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Tactic.LinearCombination

/-!
# Topological simple connectivity of a region implies combinatorial simple connectivity

If the union `F(R) ⊆ ℝ²` of the closed triangles of the faces of a region `R` is simply connected
in the sense of Mathlib's `IsSimplyConnected`, then `R` is simply connected in the combinatorial
sense of `TauCeti.IsSimplyConnectedRegion`: it is nonempty and connected, and every integer edge
cochain closed on `R` is exact on `R`. So Aggarwal's convention for domains, whose union of faces
is required to be simply connected, gives regions to which the height-function and Kasteleyn
theory of the combinatorial notion applies.

## The argument

Let `c` be a cochain closed on `R`. On the closed triangle of a face `f` with base vertex `(a, b)`
the affine function `c(f.edge 0) (x − a) + c(f.edge 1) (y − b)` takes integer values at the vertices
and, by closedness, increases by `c(e)` along every edge `e` of `f`. Modulo `ℤ` these affine
functions glue to a continuous map `F(R) → ℝ/ℤ`, written down globally by interpolating `c` on the
three edges leaving the lattice point `(⌊x⌋, ⌊y⌋)` (the private `cochainInterp`). This map lifts
through the covering map `ℝ → ℝ/ℤ`, since `F(R)` is simply connected and locally path-connected
(`IsCoveringMap.existsUnique_continuousMap_lifts`). On each triangle the lift differs from the
affine function by a continuous integer-valued function, hence by a constant
(`IsCoveringMap.constOn_of_comp`), so its values at the lattice vertices are integers forming a
primitive of `c`. Connectedness of `R` follows from path-connectedness of `F(R)`
(`TauCeti.isPathConnected_regionUnion_iff`).

## Main statements

* `TauCeti.IsSimplyConnectedRegion.of_isSimplyConnected_regionUnion`: a region whose union of
  faces is simply connected is simply connected.

## References

* A. Aggarwal, *Universality for lozenge tiling local statistics*, Ann. of Math. 198 (2023),
  Section 1.2.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Proposition 1.33 (the
  lifting criterion).
-/

public section

open Set

namespace TauCeti

variable {c : TriEdge → ℤ} {R : Set TriFace}

/-- The interpolation of a cochain `c` on the three edges leaving `v = (⌊x⌋, ⌊y⌋)`: with
`s = x − ⌊x⌋` and `t = y − ⌊y⌋`, it is `c(v,1) (s − t) + c(v,3) t` on the half-open white triangle
`t ≤ s` and `c(v,3) s + c(v,2) (t − s)` on the black one. It is discontinuous in general; modulo
`ℤ` it is continuous on the union of the faces of every region on which `c` is closed. -/
private noncomputable def cochainInterp (c : TriEdge → ℤ) (p : ℝ × ℝ) : ℝ :=
  if p.2 - ⌊p.2⌋ ≤ p.1 - ⌊p.1⌋ then
    c ⟨(⌊p.1⌋, ⌊p.2⌋), 0⟩ * ((p.1 - ⌊p.1⌋) - (p.2 - ⌊p.2⌋)) +
      c ⟨(⌊p.1⌋, ⌊p.2⌋), 2⟩ * (p.2 - ⌊p.2⌋)
  else
    c ⟨(⌊p.1⌋, ⌊p.2⌋), 2⟩ * (p.1 - ⌊p.1⌋) +
      c ⟨(⌊p.1⌋, ⌊p.2⌋), 1⟩ * ((p.2 - ⌊p.2⌋) - (p.1 - ⌊p.1⌋))

/-- The affine function on the triangle of a face `f` with base vertex `(a, b)`, vanishing at
`(a, b)`, with slopes `c(f.edge 0)` along `e₁` and `c(f.edge 1)` along `e₂`. -/
private def faceAffine (c : TriEdge → ℤ) (f : TriFace) (p : ℝ × ℝ) : ℝ :=
  c (f.edge 0) * (p.1 - f.v.1) + c (f.edge 1) * (p.2 - f.v.2)

/-- `cochainInterp` computed from the integer parts `m = ⌊x⌋` and `n = ⌊y⌋`. -/
private theorem cochainInterp_of_floor {x y : ℝ} {m n : ℤ} (hm : ⌊x⌋ = m) (hn : ⌊y⌋ = n) :
    cochainInterp c (x, y) =
      if y - n ≤ x - m then c ⟨(m, n), 0⟩ * ((x - m) - (y - n)) + c ⟨(m, n), 2⟩ * (y - n)
      else c ⟨(m, n), 2⟩ * (x - m) + c ⟨(m, n), 1⟩ * ((y - n) - (x - m)) := by
  subst hm hn
  rfl

private theorem cochainInterp_latticeToReal (u : ℤ × ℤ) :
    cochainInterp c (latticeToReal u) = 0 := by
  obtain ⟨m, n⟩ := u
  rw [latticeToReal_mk, cochainInterp_of_floor (Int.floor_intCast m) (Int.floor_intCast n)]
  simp

private theorem continuous_faceAffine (c : TriEdge → ℤ) (f : TriFace) :
    Continuous (faceAffine c f) := by
  unfold faceAffine
  fun_prop

/-- Along every edge of a face on which `c` is closed, `faceAffine` increases by the value of `c`
on that edge. -/
private theorem faceAffine_target_sub_v {f : TriFace}
    (hc : c (f.edge 0) + c (f.edge 1) = c (f.edge 2)) {e : TriEdge} (he : e ∈ f.edges) :
    faceAffine c f (latticeToReal e.target) - faceAffine c f (latticeToReal e.v) = c e := by
  obtain ⟨⟨a, b⟩, w⟩ := f
  have hc' : (c (TriFace.edge ⟨(a, b), w⟩ 0) : ℝ) + c (TriFace.edge ⟨(a, b), w⟩ 1) =
      c (TriFace.edge ⟨(a, b), w⟩ 2) := by exact_mod_cast hc
  cases w <;>
    simp only [TriFace.edges_mk_false, TriFace.edges_mk_true, Finset.mem_insert,
      Finset.mem_singleton] at he <;>
    rcases he with rfl | rfl | rfl <;>
    simp only [TriFace.edge_mk_false, TriFace.edge_mk_true, Fin.isValue] at hc' <;>
    simp [faceAffine] at hc' ⊢ <;>
    linear_combination hc'

/-- On the triangle of a white face on which `c` is closed, `cochainInterp c` differs from
`faceAffine c f` by an integer. -/
private theorem exists_cochainInterp_eq_white {a b : ℤ}
    (hc : c ⟨(a, b), 0⟩ + c ⟨(a + 1, b), 1⟩ = c ⟨(a, b), 2⟩) {x y : ℝ}
    (hp : (x, y) ∈ (⟨(a, b), true⟩ : TriFace).triangle) :
    ∃ k : ℤ, cochainInterp c (x, y) = faceAffine c ⟨(a, b), true⟩ (x, y) + k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := TriFace.mem_triangle_iff.1 hp
  simp only [TriFace.diagIndex_mk_true, Int.cast_sub] at h1 h2 h3 h4 h5 h6
  have hc' : (c ⟨(a, b), 0⟩ : ℝ) + c ⟨(a + 1, b), 1⟩ = c ⟨(a, b), 2⟩ := by exact_mod_cast hc
  simp only [faceAffine, TriFace.edge_mk_true, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Prod.mk_add_mk, add_zero]
  rcases h2.lt_or_eq with hx | rfl
  · -- the interior of the unit square: the integer parts are `a` and `b`
    rw [cochainInterp_of_floor (Int.floor_eq_iff.2 ⟨h1, hx⟩)
      (Int.floor_eq_iff.2 ⟨h3, by linarith⟩)]
    refine ⟨0, ?_⟩
    split_ifs with h
    · push_cast
      linear_combination (b - y) * hc'
    · linarith
  rcases h4.lt_or_eq with hy | rfl
  · -- the edge `(a + 1, b) — (a + 1, b + 1)`, without its upper end
    rw [cochainInterp_of_floor (m := a + 1)
      (Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
      (Int.floor_eq_iff.2 ⟨h3, hy⟩)]
    refine ⟨-c ⟨(a, b), 0⟩, ?_⟩
    push_cast
    split_ifs with h
    · have hyb : y - b = 0 := by linarith
      rw [hyb]
      ring
    · ring
  · -- the vertex `(a + 1, b + 1)`
    rw [cochainInterp_of_floor (m := a + 1) (n := b + 1) (by simp) (by simp)]
    exact ⟨-(c ⟨(a, b), 0⟩ + c ⟨(a + 1, b), 1⟩), by push_cast; simp⟩

/-- On the triangle of a black face on which `c` is closed, `cochainInterp c` differs from
`faceAffine c f` by an integer. -/
private theorem exists_cochainInterp_eq_black {a b : ℤ}
    (hc : c ⟨(a, b + 1), 0⟩ + c ⟨(a, b), 1⟩ = c ⟨(a, b), 2⟩) {x y : ℝ}
    (hp : (x, y) ∈ (⟨(a, b), false⟩ : TriFace).triangle) :
    ∃ k : ℤ, cochainInterp c (x, y) = faceAffine c ⟨(a, b), false⟩ (x, y) + k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := TriFace.mem_triangle_iff.1 hp
  simp only [TriFace.diagIndex_mk_false, Int.cast_sub, Int.cast_one] at h1 h2 h3 h4 h5 h6
  have hc' : (c ⟨(a, b + 1), 0⟩ : ℝ) + c ⟨(a, b), 1⟩ = c ⟨(a, b), 2⟩ := by exact_mod_cast hc
  simp only [faceAffine, TriFace.edge_mk_false, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Prod.mk_add_mk, add_zero]
  rcases h4.lt_or_eq with hy | rfl
  · -- the interior of the unit square: the integer parts are `a` and `b`
    rw [cochainInterp_of_floor (Int.floor_eq_iff.2 ⟨h1, by linarith⟩)
      (Int.floor_eq_iff.2 ⟨h3, hy⟩)]
    refine ⟨0, ?_⟩
    push_cast
    split_ifs with h
    · -- on the diagonal `x − a = y − b`
      have hd : x - a - (y - b) = 0 := by linarith
      linear_combination (c ⟨(a, b), 0⟩ - c ⟨(a, b + 1), 0⟩ : ℝ) * hd + (b - y) * hc'
    · linear_combination (a - x) * hc'
  rcases h2.lt_or_eq with hx | rfl
  · -- the edge `(a, b + 1) — (a + 1, b + 1)`, without its right end
    rw [cochainInterp_of_floor (n := b + 1) (Int.floor_eq_iff.2 ⟨h1, hx⟩)
      (Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)]
    refine ⟨-c ⟨(a, b), 1⟩, ?_⟩
    split_ifs with h
    · push_cast
      ring
    · push_cast at h
      linarith
  · -- the vertex `(a + 1, b + 1)`
    rw [cochainInterp_of_floor (m := a + 1) (n := b + 1) (by simp) (by simp)]
    exact ⟨-(c ⟨(a, b + 1), 0⟩ + c ⟨(a, b), 1⟩), by push_cast; simp⟩

/-- On the triangle of a face on which `c` is closed, `cochainInterp c` differs from the affine
function `faceAffine c f` by an integer. -/
private theorem exists_cochainInterp_eq {f : TriFace}
    (hc : c (f.edge 0) + c (f.edge 1) = c (f.edge 2)) {p : ℝ × ℝ} (hp : p ∈ f.triangle) :
    ∃ k : ℤ, cochainInterp c p = faceAffine c f p + k := by
  obtain ⟨⟨a, b⟩, w⟩ := f
  obtain ⟨x, y⟩ := p
  cases w
  · simp only [TriFace.edge_mk_false, Fin.isValue] at hc
    exact exists_cochainInterp_eq_black (by simpa using hc) hp
  · simp only [TriFace.edge_mk_true, Fin.isValue] at hc
    exact exists_cochainInterp_eq_white (by simpa using hc) hp

/-- Modulo `ℤ`, `cochainInterp c` agrees on the triangle of a face on which `c` is closed with the
affine function `faceAffine c f`. -/
private theorem coe_cochainInterp_eq {f : TriFace}
    (hc : c (f.edge 0) + c (f.edge 1) = c (f.edge 2)) {p : ℝ × ℝ} (hp : p ∈ f.triangle) :
    (cochainInterp c p : UnitAddCircle) = faceAffine c f p := by
  obtain ⟨k, hk⟩ := exists_cochainInterp_eq hc hp
  rw [hk, AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := k)).2 ⟨k, by simp⟩,
    add_zero]

/-- Modulo `ℤ`, the interpolation of a cochain closed on `R` is continuous on the union of the
faces of `R`: on each triangle it agrees with an affine function. -/
private theorem continuousOn_cochainInterp (hc : IsClosedCochainOn R c) :
    ContinuousOn (fun p => (cochainInterp c p : UnitAddCircle)) (regionUnion R) := by
  rw [regionUnion_def, biUnion_eq_iUnion]
  refine (TriFace.locallyFinite_triangle.comp_injective Subtype.val_injective).continuousOn_iUnion
    (fun f => (TriFace.isCompact_triangle f.val).isClosed) fun f => ?_
  have hA : Continuous fun p => (faceAffine c f.val p : UnitAddCircle) := by
    have := continuous_faceAffine c f.val
    fun_prop
  exact hA.continuousOn.congr fun p hp =>
    coe_cochainInterp_eq (isClosedCochainOn_def.1 hc f.val f.property) hp

/-- **Lifting.** If the union of the faces of `R` is simply connected and `c` is closed on `R`,
the interpolation of `c` modulo `ℤ` lifts, on the union of the faces, to a real function
continuous there. -/
private theorem exists_lift_cochainInterp (hR : IsSimplyConnected (regionUnion R))
    (hc : IsClosedCochainOn R c) :
    ∃ ψ : ℝ × ℝ → ℝ, ContinuousOn ψ (regionUnion R) ∧
      ∀ p ∈ regionUnion R, (ψ p : UnitAddCircle) = cochainInterp c p := by
  classical
  have := hR.simplyConnectedSpace
  let φ : C(regionUnion R, UnitAddCircle) :=
    ⟨(regionUnion R).domRestrict fun p => (cochainInterp c p : UnitAddCircle),
      (continuousOn_cochainInterp hc).domRestrict⟩
  obtain ⟨p₀, hp₀⟩ := hR.nonempty
  obtain ⟨Ψ, ⟨-, hΨ⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    φ ⟨p₀, hp₀⟩ (cochainInterp c p₀) rfl
  refine ⟨fun p => if hp : p ∈ regionUnion R then Ψ ⟨p, hp⟩ else 0, ?_, fun p hp => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Ψ.continuous.congr fun p => ?_
    simp [p.property]
  · simpa [hp, φ] using congrFun hΨ ⟨p, hp⟩

/-- **Topological simple connectivity implies combinatorial simple connectivity.** If the union
`F(R) ⊆ ℝ²` of the closed triangles of the faces of `R` is simply connected, then `R` is nonempty
and connected, and every integer edge cochain closed on `R` is exact on `R`. -/
theorem IsSimplyConnectedRegion.of_isSimplyConnected_regionUnion
    (hR : IsSimplyConnected (regionUnion R)) : IsSimplyConnectedRegion R := by
  obtain ⟨hne, hconn⟩ := isPathConnected_regionUnion_iff.1 hR.isPathConnected
  refine ⟨hne, hconn, fun c hc => ?_⟩
  have hcf := isClosedCochainOn_def.1 hc
  obtain ⟨ψ, hψc, hψ⟩ := exists_lift_cochainInterp hR hc
  -- the lift takes integer values at the vertices of `R`
  have hint (u : ℤ × ℤ) (hu : u ∈ regionVertices R) : ∃ n : ℤ, ψ (latticeToReal u) = n := by
    have h := hψ _ (latticeToReal_mem_regionUnion hu)
    rw [cochainInterp_latticeToReal, AddCircle.coe_zero, AddCircle.coe_eq_zero_iff (1 : ℝ)] at h
    obtain ⟨n, hn⟩ := h
    exact ⟨n, by simpa using hn.symm⟩
  choose! g hg using hint
  refine isExactCochainOn_def.2 ⟨g, isCochainPrimitiveOn_def.2 fun e he => ?_⟩
  obtain ⟨f, hf, hef⟩ := mem_regionEdges.1 he
  have hv := TriFace.v_mem_vertices_of_mem_edges hef
  have ht := TriFace.target_mem_vertices_of_mem_edges hef
  -- on the triangle of `f`, the lift differs from the affine function by a constant
  have hconst := (AddCircle.isCoveringMap_coe (1 : ℝ)).constOn_of_comp
    (g := fun p => ψ p - faceAffine c f p) (TriFace.convex_triangle f).isPreconnected
    ((hψc.mono fun p hp => mem_regionUnion.2 ⟨f, hf, hp⟩).sub
      (continuous_faceAffine c f).continuousOn)
    (fun p hp p' hp' => by
      have hzero {q : ℝ × ℝ} (hq : q ∈ f.triangle) :
          ((ψ q - faceAffine c f q : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, hψ q (mem_regionUnion.2 ⟨f, hf, hq⟩),
          coe_cochainInterp_eq (hcf f hf) hq, sub_self]
      exact (hzero hp).trans (hzero hp').symm)
    (TriFace.latticeToReal_mem_triangle ht) (TriFace.latticeToReal_mem_triangle hv)
  have hA := faceAffine_target_sub_v (hcf f hf) hef
  simp only [hg _ (mem_regionVertices.2 ⟨f, hf, ht⟩),
    hg _ (mem_regionVertices.2 ⟨f, hf, hv⟩)] at hconst
  exact_mod_cast (by linarith : (c e : ℝ) = g e.target - g e.v)

end TauCeti
