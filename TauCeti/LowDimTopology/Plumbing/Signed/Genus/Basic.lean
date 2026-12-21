/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.Cube.Sublevel
public import TauCeti.LowDimTopology.Plumbing.OneVertex
public import TauCeti.LowDimTopology.Plumbing.Signed.Differential
import TauCeti.Algebra.Group.Pi.Lemmas

/-!
# The integral lattice complex of a plumbing graph with genus decorations

A plumbing graph may carry a genus `g_v ≥ 0` at each vertex, the genus of the surface plumbed
there. Némethi's lattice cohomology of such a graph keeps the vertex weights `χ_k` but corrects the
weight of every edge of the lattice by a term depending on the genus of its direction
(Némethi, arXiv:0709.0841, §3.2.1). This file constructs the corresponding integral chain model:
the free `ℤ[U]`-module (more generally `R[U]`-module) on the cubes of the lattice `V → ℤ`, with the
oriented cubical boundary weighted by the genus-corrected cube weight.

**The genus correction.** Némethi's `M^g(n)` is the largest dimension of `H¹(C, L)` for a compact
Riemann surface `C` of genus `g` and a holomorphic line bundle `L` on `C` with
`χ(L) = n ≥ 0`. By Riemann–Roch and Serre duality, `h¹(L) = h⁰(K_C - L)`, where `K_C - L` has
degree `g - 1 - n`; this vanishes when `n ≥ g`, and otherwise Clifford's theorem bounds it by
`⌊(g - 1 - n) / 2⌋ + 1`. The bound is attained: in degree `0` by the trivial bundle, and for
`g ≥ 2` on a hyperelliptic curve by a multiple of the hyperelliptic pencil, plus a point in odd
degree. So
`M^g(n) = ⌊(g - 1 - n) / 2⌋ + 1` for `n < g` and `M^g(n) = 0` for `n ≥ g`. This closed form is the
definition `TauCeti.genusCorrection` used here; its identification with the maximum of `h¹`
is algebraic geometry of curves that is not formalized. It gives the values that Némethi records:
`M⁰ = 0`, `M¹(0) = 1` and `M¹(n) = 0` for `n ≥ 1` (§3.2.2), and `M^g(n) ≤ g`.

**The weights.** For a characteristic covector `k` with weight function `χ = χ_k`, a lattice point
`l` keeps the weight `χ(l)`; the edge from `l` to `l + E_v` has the weight
(`TauCeti.PlumbingGraph.genusEdgeWeight`)

`max (χ(l), χ(l + E_v)) + M^(g_v)(|χ(l + E_v) - χ(l)|)`,

and a cube of positive dimension has the largest weight of its edges
(`TauCeti.PlumbingGraph.genusCubeWeight`). The genus correction is a fixed function of the genus
and of the jump of `χ` along the edge, not a free choice. In genus zero it vanishes, the weight of
an edge is the larger weight of its endpoints, and the weight of a cube is the largest weight of
its vertices: the characteristic cube weight
(`TauCeti.PlumbingGraph.genusCubeWeight_zero`). In general the corrected cube weight is at least
the characteristic one, and it can be larger: on a genus-one `(-1)`-vertex with `k(E) = 1` the
two endpoints of the edge `[0, E]` have weight `0`, while the edge has weight `0 + M¹(0) = 1`.

**The complex.** The genus-corrected weight is face monotone
(`TauCeti.PlumbingGraph.isFaceMonotone_genusCubeWeight`): the edges of a face are edges of the
cube, and a vertex of an edge weighs at most the edge since `M^g ≥ 0`. So its oriented weighted
cubical boundary (`TauCeti.PlumbingCube.signedWeightedBoundary`) has natural-number exponents and
squares to zero over every commutative ring
(`TauCeti.PlumbingGraph.genusLatticeDifferential_comp_self`). On genus-zero graphs it is the
oriented lattice differential `TauCeti.PlumbingGraph.signedLatticeDifferential`
(`TauCeti.PlumbingGraph.genusLatticeDifferential_zero`). Its sign `(-1) ^ i` counts the position `i`
of a direction from one; the convention `(-1) ^ (i - 1)` is the negated boundary, and the two
complexes are isomorphic through the dimension sign `(-1) ^ q` on cubes of dimension `q`
(`TauCeti.PlumbingCube.signedWeightedBoundary_comp_dimensionSign`).

No hypothesis on the graph is made: it may have cycles, and its intersection form need not be
definite. Invariance of the homology under blow-ups is a property of Némethi's negative-definite
domain and is not claimed here.

## Main definitions

* `TauCeti.genusCorrection`: Némethi's genus correction `M^g(n)`.
* `TauCeti.PlumbingGraph.genusEdgeWeight`: the genus-corrected weight of a lattice edge.
* `TauCeti.PlumbingGraph.genusCubeWeight`: the genus-corrected weight of a lattice cube.
* `TauCeti.PlumbingGraph.genusLatticeDifferential`: the oriented lattice differential over `R[U]`
  with the genus-corrected weights.
* `TauCeti.PlumbingGraph.genusLowerEdgeExponent`, `TauCeti.PlumbingGraph.genusUpperEdgeExponent`:
  the powers of `U` on the two ends of a lattice edge in its boundary.

## Main results

* `TauCeti.PlumbingGraph.genusCubeWeight_le_iff`: the cube weight is the largest of the weight of
  its base point and of the weights of its edges.
* `TauCeti.PlumbingGraph.isFaceMonotone_genusCubeWeight`: faces weigh at most the cube.
* `TauCeti.PlumbingGraph.IsNegativeDefinite.finite_setOfPred_genusCubeWeight_le`: on a
  negative-definite plumbing the sublevel sets of the genus-corrected weights are finite.
* `TauCeti.PlumbingGraph.genusLatticeDifferential_comp_self`: the differential squares to zero.
* `TauCeti.PlumbingGraph.genusLatticeDifferential_mapRange`: naturality in the coefficient ring.
* `TauCeti.PlumbingGraph.genusCubeWeight_zero` and
  `TauCeti.PlumbingGraph.genusLatticeDifferential_zero`: in genus zero the weights and the
  differential are the characteristic ones.
* `TauCeti.PlumbingGraph.genusLowerEdgeExponent_add_characteristicWeight`,
  `TauCeti.PlumbingGraph.genusUpperEdgeExponent_add_characteristicWeight`: the powers of `U` on the
  ends of an edge raise their weights to that of the edge, so the two ends balance; they vanish on
  the end of larger weight when the jump of the weight is at least the genus
  (`TauCeti.PlumbingGraph.genusUpperEdgeExponent_eq_zero_of_le`,
  `TauCeti.PlumbingGraph.genusLowerEdgeExponent_eq_zero_of_le`).
* `TauCeti.genusEdgeWeight_oneVertexPlumbing_neg_one`: on a `(-1)`-vertex of genus `g` with
  `k(E) = 1`, the edge `[n E, (n + 1) E]` weighs `max (χ(n E), χ((n + 1) E)) + M^g(|n|)`; this is
  `χ((n + 1) E)` for `n ≥ g` and `χ(n E)` for `n ≤ -g`
  (`TauCeti.genusEdgeWeight_oneVertexPlumbing_neg_one_of_genus_le`,
  `TauCeti.genusEdgeWeight_oneVertexPlumbing_neg_one_of_le_neg_genus`), and `M^g(0)` for `n = 0`
  (`TauCeti.genusEdgeWeight_oneVertexPlumbing_neg_one_zero`).
  On such an edge the balance of the two ends is an identity of exponents of `U`, and the powers of
  `U` vanish on the upper end for `n ≥ g` and on the lower end for `n ≤ -g`
  (`TauCeti.genusUpperEdgeExponent_oneVertexPlumbing_neg_one_eq_zero_of_genus_le`,
  `TauCeti.genusLowerEdgeExponent_oneVertexPlumbing_neg_one_eq_zero_of_le_neg_genus`), and both are
  `M^g(0)` on `[0, E]` (`TauCeti.genusLowerEdgeExponent_oneVertexPlumbing_neg_one_zero`,
  `TauCeti.genusUpperEdgeExponent_oneVertexPlumbing_neg_one_zero`).
* `TauCeti.genusLatticeDifferential_oneVertexPlumbing_neg_one`: on a `(-1)`-vertex of genus `g`
  with `k(E) = 1`, both faces of the edge `[0, E]` carry `U ^ M^g(0)`.
* `TauCeti.genusLatticeDifferential_oneVertexPlumbing_neg_one_genus_one`: on a genus-one
  `(-1)`-vertex with `k(E) = 1`, both faces of the edge `[0, E]` carry `U`.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*, Publ. RIMS **44** (2008),
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), §3.2.1 (the genus correction `M^g` and the
  weights) and §3.2.2 (its values in genus zero and one).
-/

public section

open Polynomial

namespace TauCeti

/-- Némethi's genus correction `M^g(n)`: the largest dimension of `H¹(C, L)` for a line bundle `L`
with holomorphic Euler characteristic `n` on a compact Riemann surface `C` of genus `g`. It is
defined here by its closed form `⌊(g - 1 - n) / 2⌋ + 1` for `n < g` and `0` for `n ≥ g`, which
follows from Riemann–Roch and Clifford's theorem (see the module docstring). -/
def genusCorrection (g n : ℕ) : ℕ :=
  if n < g then (g - 1 - n) / 2 + 1 else 0

/-- The genus correction below the genus. -/
theorem genusCorrection_of_lt {g n : ℕ} (h : n < g) :
    genusCorrection g n = (g - 1 - n) / 2 + 1 := by
  simp [genusCorrection, h]

/-- The genus correction vanishes from the genus on: a line bundle `L` with `χ(L) ≥ g` has
`h¹(L) = 0`. -/
theorem genusCorrection_eq_zero_of_le {g n : ℕ} (h : g ≤ n) : genusCorrection g n = 0 := by
  simp [genusCorrection, Nat.not_lt.mpr h]

/-- In genus zero there is no correction. -/
@[simp]
theorem genusCorrection_zero_left (n : ℕ) : genusCorrection 0 n = 0 :=
  genusCorrection_eq_zero_of_le (Nat.zero_le n)

/-- In genus one the correction is `1` for a jump `0`: the trivial bundle on an elliptic curve
has `h¹ = 1`. -/
@[simp]
theorem genusCorrection_one_zero : genusCorrection 1 0 = 1 :=
  genusCorrection_of_lt Nat.one_pos

/-- The genus correction is at most the genus. -/
theorem genusCorrection_le (g n : ℕ) : genusCorrection g n ≤ g := by
  unfold genusCorrection
  split_ifs with h <;> omega

namespace PlumbingGraph

variable {V : Type*} [LinearOrder V] [Fintype V] (P : PlumbingGraph V)
  (k : P.characteristicVectors) (g : V → ℕ)

/-- The genus-corrected weight of the lattice edge from `x` to `x + E_v`: the larger weight of its
endpoints, plus the genus correction `M^(g_v)` of the jump of the characteristic weight along the
edge. -/
noncomputable def genusEdgeWeight (x : V → ℤ) (v : V) : ℤ :=
  max (P.characteristicWeight k x) (P.characteristicWeight k (x + Pi.single v 1)) +
    genusCorrection (g v)
      (P.characteristicWeight k (x + Pi.single v 1) - P.characteristicWeight k x).natAbs

/-- The defining formula of the genus-corrected edge weight. -/
theorem genusEdgeWeight_def (x : V → ℤ) (v : V) :
    P.genusEdgeWeight k g x v =
      max (P.characteristicWeight k x) (P.characteristicWeight k (x + Pi.single v 1)) +
        genusCorrection (g v)
          (P.characteristicWeight k (x + Pi.single v 1) - P.characteristicWeight k x).natAbs :=
  (rfl)

/-- The starting point of an edge weighs at most the edge. -/
theorem characteristicWeight_le_genusEdgeWeight (x : V → ℤ) (v : V) :
    P.characteristicWeight k x ≤ P.genusEdgeWeight k g x v := by
  rw [genusEdgeWeight_def]
  have := le_max_left (P.characteristicWeight k x) (P.characteristicWeight k (x + Pi.single v 1))
  omega

/-- The end point of an edge weighs at most the edge. -/
theorem characteristicWeight_add_single_le_genusEdgeWeight (x : V → ℤ) (v : V) :
    P.characteristicWeight k (x + Pi.single v 1) ≤ P.genusEdgeWeight k g x v := by
  rw [genusEdgeWeight_def]
  have := le_max_right (P.characteristicWeight k x) (P.characteristicWeight k (x + Pi.single v 1))
  omega

/-- The power of `U` on the starting point `x` of the edge from `x` to `x + E_v` in its boundary:
the excess of the weight of the edge over `χ(x)`. -/
noncomputable def genusLowerEdgeExponent (x : V → ℤ) (v : V) : ℕ :=
  (P.genusEdgeWeight k g x v - P.characteristicWeight k x).toNat

/-- The defining formula of the power of `U` on the starting point of an edge. -/
theorem genusLowerEdgeExponent_def (x : V → ℤ) (v : V) :
    P.genusLowerEdgeExponent k g x v =
      (P.genusEdgeWeight k g x v - P.characteristicWeight k x).toNat :=
  (rfl)

/-- The power of `U` on the end point `x + E_v` of the edge from `x` to `x + E_v` in its boundary:
the excess of the weight of the edge over `χ(x + E_v)`. -/
noncomputable def genusUpperEdgeExponent (x : V → ℤ) (v : V) : ℕ :=
  (P.genusEdgeWeight k g x v - P.characteristicWeight k (x + Pi.single v 1)).toNat

/-- The defining formula of the power of `U` on the end point of an edge. -/
theorem genusUpperEdgeExponent_def (x : V → ℤ) (v : V) :
    P.genusUpperEdgeExponent k g x v =
      (P.genusEdgeWeight k g x v - P.characteristicWeight k (x + Pi.single v 1)).toNat :=
  (rfl)

/-- The starting point of an edge, multiplied by its power of `U`, carries the weight of the
edge. -/
theorem genusLowerEdgeExponent_add_characteristicWeight (x : V → ℤ) (v : V) :
    (P.genusLowerEdgeExponent k g x v : ℤ) + P.characteristicWeight k x =
      P.genusEdgeWeight k g x v := by
  rw [genusLowerEdgeExponent_def, Int.toNat_of_nonneg
    (sub_nonneg.2 (P.characteristicWeight_le_genusEdgeWeight k g x v)), sub_add_cancel]

/-- The end point of an edge, multiplied by its power of `U`, carries the weight of the edge. -/
theorem genusUpperEdgeExponent_add_characteristicWeight (x : V → ℤ) (v : V) :
    (P.genusUpperEdgeExponent k g x v : ℤ) + P.characteristicWeight k (x + Pi.single v 1) =
      P.genusEdgeWeight k g x v := by
  rw [genusUpperEdgeExponent_def, Int.toNat_of_nonneg
    (sub_nonneg.2 (P.characteristicWeight_add_single_le_genusEdgeWeight k g x v)),
    sub_add_cancel]

/-- Both ends of an edge, each multiplied by its power of `U`, carry the same weight, that of the
edge. -/
theorem genusUpperEdgeExponent_add_characteristicWeight_eq_genusLowerEdgeExponent_add
    (x : V → ℤ) (v : V) :
    (P.genusUpperEdgeExponent k g x v : ℤ) + P.characteristicWeight k (x + Pi.single v 1) =
      P.genusLowerEdgeExponent k g x v + P.characteristicWeight k x :=
  (P.genusUpperEdgeExponent_add_characteristicWeight k g x v).trans
    (P.genusLowerEdgeExponent_add_characteristicWeight k g x v).symm

/-- The end point of an edge carries no power of `U` when the weight does not decrease along the
edge and its jump is at least the genus, so that there is no genus correction. -/
theorem genusUpperEdgeExponent_eq_zero_of_le {x : V → ℤ} {v : V}
    (h : P.characteristicWeight k x ≤ P.characteristicWeight k (x + Pi.single v 1))
    (hg : g v ≤
      (P.characteristicWeight k (x + Pi.single v 1) - P.characteristicWeight k x).natAbs) :
    P.genusUpperEdgeExponent k g x v = 0 := by
  rw [genusUpperEdgeExponent_def, genusEdgeWeight_def, genusCorrection_eq_zero_of_le hg,
    Nat.cast_zero, add_zero, max_eq_right h, sub_self, Int.toNat_zero]

/-- The starting point of an edge carries no power of `U` when the weight does not increase along
the edge and its jump is at least the genus, so that there is no genus correction. -/
theorem genusLowerEdgeExponent_eq_zero_of_le {x : V → ℤ} {v : V}
    (h : P.characteristicWeight k (x + Pi.single v 1) ≤ P.characteristicWeight k x)
    (hg : g v ≤
      (P.characteristicWeight k (x + Pi.single v 1) - P.characteristicWeight k x).natAbs) :
    P.genusLowerEdgeExponent k g x v = 0 := by
  rw [genusLowerEdgeExponent_def, genusEdgeWeight_def, genusCorrection_eq_zero_of_le hg,
    Nat.cast_zero, add_zero, max_eq_left h, sub_self, Int.toNat_zero]

/-- The weights from which the genus-corrected weight of a cube is the largest: the weight of its
base point and the weights of its edges, the edge in direction `v` from the vertex indexed by `T`
for every `T ⊆ S \ {v}`. -/
private noncomputable def genusCubeWeightValues (C : PlumbingCube V) : Finset ℤ :=
  insert (P.characteristicWeight k C.base)
    (C.directions.biUnion fun v =>
      (C.directions.erase v).powerset.image fun T =>
        P.genusEdgeWeight k g (cubeVertex C.base T) v)

/-- The genus-corrected weight of a cube: the weight of its base point if it is a point, and
otherwise the largest weight of its edges. -/
noncomputable def genusCubeWeight (C : PlumbingCube V) : ℤ :=
  (genusCubeWeightValues P k g C).max' (Finset.insert_nonempty _ _)

/-- The genus-corrected cube weight is at most `t` exactly when the base point and all edges
of the cube weigh at most `t`. -/
theorem genusCubeWeight_le_iff {C : PlumbingCube V} {t : ℤ} :
    P.genusCubeWeight k g C ≤ t ↔ P.characteristicWeight k C.base ≤ t ∧
      ∀ v ∈ C.directions, ∀ T ⊆ C.directions.erase v,
        P.genusEdgeWeight k g (cubeVertex C.base T) v ≤ t := by
  simp only [genusCubeWeight, Finset.max'_le_iff, genusCubeWeightValues, Finset.mem_insert,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), fun v hv T hT => h _ (Or.inr ⟨v, hv, T, hT, rfl⟩)⟩
  · rintro ⟨hb, he⟩ y (rfl | ⟨v, hv, T, hT, rfl⟩)
    exacts [hb, he v hv T hT]

/-- The base point of a cube weighs at most the cube. -/
theorem characteristicWeight_base_le_genusCubeWeight (C : PlumbingCube V) :
    P.characteristicWeight k C.base ≤ P.genusCubeWeight k g C :=
  ((P.genusCubeWeight_le_iff k g).1 le_rfl).1

/-- An edge of a cube weighs at most the cube. -/
theorem genusEdgeWeight_le_genusCubeWeight {C : PlumbingCube V} {v : V} (hv : v ∈ C.directions)
    {T : Finset V} (hT : T ⊆ C.directions.erase v) :
    P.genusEdgeWeight k g (cubeVertex C.base T) v ≤ P.genusCubeWeight k g C :=
  ((P.genusCubeWeight_le_iff k g).1 le_rfl).2 v hv T hT

/-- Every vertex of a cube weighs at most the cube. -/
theorem characteristicWeight_cubeVertex_le_genusCubeWeight {C : PlumbingCube V} {T : Finset V}
    (hT : T ⊆ C.directions) :
    P.characteristicWeight k (cubeVertex C.base T) ≤ P.genusCubeWeight k g C := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [cubeVertex_empty]
    exact P.characteristicWeight_base_le_genusCubeWeight k g C
  · have hvT : v ∉ T.erase v := Finset.notMem_erase v T
    have hT' : T.erase v ⊆ C.directions.erase v := Finset.erase_subset_erase v hT
    calc P.characteristicWeight k (cubeVertex C.base T)
        = P.characteristicWeight k (cubeVertex C.base (T.erase v) + Pi.single v 1) := by
          rw [← cubeVertex_insert hvT, Finset.insert_erase hv]
      _ ≤ P.genusEdgeWeight k g (cubeVertex C.base (T.erase v)) v :=
          P.characteristicWeight_add_single_le_genusEdgeWeight k g _ v
      _ ≤ P.genusCubeWeight k g C := P.genusEdgeWeight_le_genusCubeWeight k g (hT hv) hT'

/-- A point weighs its characteristic weight. -/
theorem genusCubeWeight_of_directions_eq_empty {C : PlumbingCube V} (hC : C.directions = ∅) :
    P.genusCubeWeight k g C = P.characteristicWeight k C.base := by
  refine le_antisymm ((P.genusCubeWeight_le_iff k g).2 ⟨le_rfl, ?_⟩)
    (P.characteristicWeight_base_le_genusCubeWeight k g C)
  simp [hC]

/-- A lattice point, as a zero-dimensional cube, has its characteristic weight. -/
@[simp]
theorem genusCubeWeight_mk_empty (x : V → ℤ) :
    P.genusCubeWeight k g ⟨x, ∅⟩ = P.characteristicWeight k x :=
  P.genusCubeWeight_of_directions_eq_empty k g rfl

/-- An edge, as a one-dimensional cube, has its edge weight. -/
@[simp]
theorem genusCubeWeight_mk_singleton (x : V → ℤ) (v : V) :
    P.genusCubeWeight k g ⟨x, {v}⟩ = P.genusEdgeWeight k g x v := by
  refine le_antisymm ((P.genusCubeWeight_le_iff k g).2 ⟨?_, ?_⟩) ?_
  · exact P.characteristicWeight_le_genusEdgeWeight k g x v
  · intro u hu T hT
    rw [Finset.mem_singleton] at hu
    subst hu
    rw [Finset.erase_singleton, Finset.subset_empty] at hT
    subst hT
    rw [cubeVertex_empty]
  · simpa using P.genusEdgeWeight_le_genusCubeWeight k g (C := ⟨x, {v}⟩)
      (Finset.mem_singleton_self v) (Finset.empty_subset _)

/-- The genus-corrected cube weight is face monotone: the base point and the edges of a face
are vertices and edges of the cube. -/
theorem isFaceMonotone_genusCubeWeight :
    PlumbingCube.IsFaceMonotone (P.genusCubeWeight k g) := by
  refine (PlumbingCube.isFaceMonotone_iff _).2 fun C v hv => ⟨?_, ?_⟩
  · refine (P.genusCubeWeight_le_iff k g).2 ⟨?_, fun u hu T hT => ?_⟩
    · simpa using P.characteristicWeight_base_le_genusCubeWeight k g C
    · simp only [PlumbingCube.lowerFace_directions, PlumbingCube.lowerFace_base] at hu hT ⊢
      exact P.genusEdgeWeight_le_genusCubeWeight k g (Finset.mem_of_mem_erase hu)
        (hT.trans (by rw [Finset.erase_right_comm]; exact Finset.erase_subset v _))
  · refine (P.genusCubeWeight_le_iff k g).2 ⟨?_, fun u hu T hT => ?_⟩
    · have h := P.characteristicWeight_cubeVertex_le_genusCubeWeight k g (C := C)
        (Finset.insert_subset hv (Finset.empty_subset _))
      rwa [cubeVertex_insert (Finset.notMem_empty v), cubeVertex_empty,
        ← PlumbingCube.upperFace_base C v hv] at h
    · simp only [PlumbingCube.upperFace_directions, PlumbingCube.upperFace_base] at hu hT ⊢
      have hvu : u ≠ v := Finset.ne_of_mem_erase hu
      have hvT : v ∉ T := fun h => by
        have := hT h
        simp at this
      rw [cubeVertex_add_single_eq_insert hvT]
      refine P.genusEdgeWeight_le_genusCubeWeight k g (Finset.mem_of_mem_erase hu) ?_
      refine Finset.insert_subset (Finset.mem_erase_of_ne_of_mem hvu.symm hv) ?_
      exact hT.trans (by rw [Finset.erase_right_comm]; exact Finset.erase_subset v _)

/-- In general the genus-corrected cube weight is at least the characteristic cube weight. -/
theorem plumbingCube_characteristicWeight_le_genusCubeWeight (C : PlumbingCube V) :
    PlumbingCube.characteristicWeight P k C ≤ P.genusCubeWeight k g C := by
  rw [PlumbingCube.characteristicWeight_def]
  refine P.characteristicCubeWeight_le k fun y hy => ?_
  obtain ⟨T, hT, rfl⟩ := (mem_cubeVertices _ _ _).1 hy
  exact P.characteristicWeight_cubeVertex_le_genusCubeWeight k g hT

/-- **Némethi's finiteness condition** for the genus-corrected weights: on a negative-definite
plumbing only finitely many cubes weigh at most `n`, since the genus-corrected weight of a cube is
at least its characteristic weight. So every sublevel set `S_n` is a finite cube complex. -/
theorem IsNegativeDefinite.finite_setOfPred_genusCubeWeight_le (h : P.IsNegativeDefinite) (n : ℤ) :
    {C : PlumbingCube V | P.genusCubeWeight k g C ≤ n}.Finite :=
  (P.finite_characteristicCubeWeightSublevel h k n).subset fun C hC =>
    (P.mem_characteristicCubeWeightSublevel k n C).mpr
      ((P.plumbingCube_characteristicWeight_le_genusCubeWeight k g C).trans hC)

/-- In genus zero the genus-corrected cube weight is the characteristic cube weight, the largest
weight of the vertices. -/
@[simp]
theorem genusCubeWeight_zero :
    P.genusCubeWeight k 0 = PlumbingCube.characteristicWeight P k := by
  funext C
  refine le_antisymm ((P.genusCubeWeight_le_iff k 0).2 ⟨?_, fun v hv T hT => ?_⟩)
    (P.plumbingCube_characteristicWeight_le_genusCubeWeight k 0 C)
  · rw [PlumbingCube.characteristicWeight_def]
    exact P.characteristicWeight_le_characteristicCubeWeight_base k _ _
  · have hvT : v ∉ T := fun h => Finset.notMem_erase v _ (hT h)
    have hTS : T ⊆ C.directions := hT.trans (Finset.erase_subset v _)
    rw [PlumbingCube.characteristicWeight_def, genusEdgeWeight_def, Pi.zero_apply,
      genusCorrection_zero_left, Nat.cast_zero, add_zero, ← cubeVertex_insert hvT]
    exact max_le (P.characteristicWeight_cubeVertex_le_characteristicCubeWeight k hTS _)
      (P.characteristicWeight_cubeVertex_le_characteristicCubeWeight k
        (Finset.insert_subset hv hTS) _)

variable (R : Type*) [CommRing R]

/-- The oriented lattice differential over `R[U]` of a plumbing graph with genus decorations `g`:
the oriented cubical boundary weighted by the genus-corrected cube weight. -/
noncomputable def genusLatticeDifferential :
    (PlumbingCube V →₀ R[X]) →ₗ[R[X]] PlumbingCube V →₀ R[X] :=
  PlumbingCube.signedWeightedBoundary R (P.genusCubeWeight k g)

/-- The genus-corrected differential is the weighted boundary for the genus-corrected cube
weight. -/
theorem genusLatticeDifferential_def :
    P.genusLatticeDifferential k g R =
      PlumbingCube.signedWeightedBoundary R (P.genusCubeWeight k g) :=
  (rfl)

/-- The genus-corrected differential on a single cube. -/
@[simp]
theorem genusLatticeDifferential_single (C : PlumbingCube V) (a : R[X]) :
    P.genusLatticeDifferential k g R (Finsupp.single C a) =
      a • PlumbingCube.signedWeightedBoundaryOnGenerator R (P.genusCubeWeight k g) C :=
  PlumbingCube.signedWeightedBoundary_single R _ C a

/-- The genus-corrected lattice differential squares to zero. -/
theorem genusLatticeDifferential_comp_self :
    (P.genusLatticeDifferential k g R).comp (P.genusLatticeDifferential k g R) = 0 :=
  PlumbingCube.signedWeightedBoundary_comp_self (P.isFaceMonotone_genusCubeWeight k g)

/-- On a graph of genus zero the genus-corrected differential is the oriented lattice
differential. -/
@[simp]
theorem genusLatticeDifferential_zero :
    P.genusLatticeDifferential k 0 R = P.signedLatticeDifferential R k := by
  rw [genusLatticeDifferential_def, genusCubeWeight_zero,
    signedLatticeDifferential_eq_signedWeightedBoundary]

variable {R} {S : Type*} [CommRing S] (f : R →+* S) in
/-- Applying a ring homomorphism to all coefficients intertwines the genus-corrected lattice
differentials over the two coefficient rings. In particular the complex over `ℤ[U]` reduces
modulo two to the complex over `𝔽₂[U]`. -/
@[simp]
theorem genusLatticeDifferential_mapRange (c : PlumbingCube V →₀ R[X]) :
    P.genusLatticeDifferential k g S
        (Finsupp.mapRange (Polynomial.map f) (Polynomial.map_zero f) c) =
      Finsupp.mapRange (Polynomial.map f) (Polynomial.map_zero f)
        (P.genusLatticeDifferential k g R c) :=
  PlumbingCube.signedWeightedBoundary_mapRange f _ c

end PlumbingGraph

/-! ### A genus-one vertex -/

/-- On a `(-1)`-vertex of genus `g` with `k(E) = 1`, the edge `[n E, (n + 1) E]` weighs
`max (χ(n E), χ((n + 1) E))` plus the genus correction `M^g(|n|)` of the jump
`χ((n + 1) E) - χ(n E) = n`. -/
theorem genusEdgeWeight_oneVertexPlumbing_neg_one (g : Fin 1 → ℕ) (n : ℤ) :
    (oneVertexPlumbing (-1)).genusEdgeWeight
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ g (fun _ => n) 0 =
      max ((oneVertexPlumbing (-1)).characteristicWeight
          ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => n))
        ((oneVertexPlumbing (-1)).characteristicWeight
          ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => n + 1)) +
        genusCorrection (g 0) n.natAbs := by
  rw [PlumbingGraph.genusEdgeWeight_def, const_add_single_of_subsingleton,
    characteristicWeight_oneVertexPlumbing_neg_one_one_add_one, add_sub_cancel_left]

/-- On a `(-1)`-vertex of genus `g` with `k(E) = 1`, the weight increases along the edge
`[n E, (n + 1) E]` for `n ≥ g`, by at least the genus, so there is no genus correction: the edge
weighs `χ((n + 1) E)`. -/
theorem genusEdgeWeight_oneVertexPlumbing_neg_one_of_genus_le {g : Fin 1 → ℕ} {n : ℤ}
    (hn : (g 0 : ℤ) ≤ n) :
    (oneVertexPlumbing (-1)).genusEdgeWeight
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ g (fun _ => n) 0 =
      (oneVertexPlumbing (-1)).characteristicWeight
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => n + 1) := by
  rw [genusEdgeWeight_oneVertexPlumbing_neg_one, genusCorrection_eq_zero_of_le (by omega),
    Nat.cast_zero, add_zero, max_eq_right (by
      rw [characteristicWeight_oneVertexPlumbing_neg_one_one_add_one]; omega)]

/-- On a `(-1)`-vertex of genus `g` with `k(E) = 1`, the weight decreases along the edge
`[n E, (n + 1) E]` for `n ≤ -g`, by at least the genus, so there is no genus correction: the edge
weighs `χ(n E)`. -/
theorem genusEdgeWeight_oneVertexPlumbing_neg_one_of_le_neg_genus {g : Fin 1 → ℕ} {n : ℤ}
    (hn : n ≤ -(g 0 : ℤ)) :
    (oneVertexPlumbing (-1)).genusEdgeWeight
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ g (fun _ => n) 0 =
      (oneVertexPlumbing (-1)).characteristicWeight
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => n) := by
  rw [genusEdgeWeight_oneVertexPlumbing_neg_one, genusCorrection_eq_zero_of_le (by omega),
    Nat.cast_zero, add_zero, max_eq_left (by
      rw [characteristicWeight_oneVertexPlumbing_neg_one_one_add_one]; omega)]

/-- On a `(-1)`-vertex of genus `g` with `k(E) = 1`, the edge `[0, E]` joins two lattice points of
weight `0` and weighs `M^g(0)`. -/
theorem genusEdgeWeight_oneVertexPlumbing_neg_one_zero (g : Fin 1 → ℕ) :
    (oneVertexPlumbing (-1)).genusEdgeWeight
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ g (fun _ => 0) 0 =
      genusCorrection (g 0) 0 := by
  rw [genusEdgeWeight_oneVertexPlumbing_neg_one, zero_add,
    characteristicWeight_oneVertexPlumbing_neg_one_one_zero,
    characteristicWeight_oneVertexPlumbing_neg_one_one_one]
  simp

/-- On a `(-1)`-vertex of genus `g` with `k(E) = 1`, the weights `χ` of the lattice points are
natural numbers, so the balance of the two ends of the edge `[n E, (n + 1) E]` is an identity of
exponents of `U`. -/
theorem genusUpperEdgeExponent_oneVertexPlumbing_neg_one_add_toNat_eq_genusLowerEdgeExponent_add
    (g : Fin 1 → ℕ) (n : ℤ) :
    (oneVertexPlumbing (-1)).genusUpperEdgeExponent
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ g (fun _ => n) 0 +
        ((oneVertexPlumbing (-1)).characteristicWeight
          ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩
          (fun _ => n + 1)).toNat =
      (oneVertexPlumbing (-1)).genusLowerEdgeExponent
          ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ g (fun _ => n) 0 +
        ((oneVertexPlumbing (-1)).characteristicWeight
          ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩
          (fun _ => n)).toNat := by
  have hu := (oneVertexPlumbing (-1)).genusUpperEdgeExponent_add_characteristicWeight
    ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ g (fun _ => n) 0
  have hl := (oneVertexPlumbing (-1)).genusLowerEdgeExponent_add_characteristicWeight
    ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ g (fun _ => n) 0
  rw [const_add_single_of_subsingleton] at hu
  have h0 := characteristicWeight_oneVertexPlumbing_neg_one_one_nonneg n
  have h1 := characteristicWeight_oneVertexPlumbing_neg_one_one_nonneg (n + 1)
  omega

/-- On a `(-1)`-vertex of genus `g` with `k(E) = 1`, the weight increases along the edge
`[n E, (n + 1) E]` for `n ≥ g` and there is no genus correction: the upper end carries no power of
`U`. -/
theorem genusUpperEdgeExponent_oneVertexPlumbing_neg_one_eq_zero_of_genus_le {g : Fin 1 → ℕ}
    {n : ℤ} (hn : (g 0 : ℤ) ≤ n) :
    (oneVertexPlumbing (-1)).genusUpperEdgeExponent
      ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ g (fun _ => n) 0 = 0 := by
  rw [PlumbingGraph.genusUpperEdgeExponent_def,
    genusEdgeWeight_oneVertexPlumbing_neg_one_of_genus_le hn, const_add_single_of_subsingleton,
    sub_self, Int.toNat_zero]

/-- On a `(-1)`-vertex of genus `g` with `k(E) = 1`, the weight decreases along the edge
`[n E, (n + 1) E]` for `n ≤ -g` and there is no genus correction: the lower end carries no power of
`U`. -/
theorem genusLowerEdgeExponent_oneVertexPlumbing_neg_one_eq_zero_of_le_neg_genus {g : Fin 1 → ℕ}
    {n : ℤ} (hn : n ≤ -(g 0 : ℤ)) :
    (oneVertexPlumbing (-1)).genusLowerEdgeExponent
      ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ g (fun _ => n) 0 = 0 := by
  rw [PlumbingGraph.genusLowerEdgeExponent_def,
    genusEdgeWeight_oneVertexPlumbing_neg_one_of_le_neg_genus hn, sub_self, Int.toNat_zero]

/-- On a `(-1)`-vertex of genus `g` with `k(E) = 1`, the edge `[0, E]` joins two lattice points of
weight `0` and weighs `M^g(0)`, so its lower end `[0]` carries `U ^ M^g(0)`. -/
theorem genusLowerEdgeExponent_oneVertexPlumbing_neg_one_zero (g : Fin 1 → ℕ) :
    (oneVertexPlumbing (-1)).genusLowerEdgeExponent
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ g (fun _ => 0) 0 =
      genusCorrection (g 0) 0 := by
  rw [PlumbingGraph.genusLowerEdgeExponent_def, genusEdgeWeight_oneVertexPlumbing_neg_one_zero,
    characteristicWeight_oneVertexPlumbing_neg_one_one_zero, sub_zero, Int.toNat_natCast]

/-- On a `(-1)`-vertex of genus `g` with `k(E) = 1`, the edge `[0, E]` joins two lattice points of
weight `0` and weighs `M^g(0)`, so its upper end `[E]` carries `U ^ M^g(0)`. -/
theorem genusUpperEdgeExponent_oneVertexPlumbing_neg_one_zero (g : Fin 1 → ℕ) :
    (oneVertexPlumbing (-1)).genusUpperEdgeExponent
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ g (fun _ => 0) 0 =
      genusCorrection (g 0) 0 := by
  rw [PlumbingGraph.genusUpperEdgeExponent_def, genusEdgeWeight_oneVertexPlumbing_neg_one_zero,
    const_add_single_of_subsingleton, zero_add,
    characteristicWeight_oneVertexPlumbing_neg_one_one_one, sub_zero, Int.toNat_natCast]

/-- On a `(-1)`-vertex of genus at most one with `k(E) = 1`, the edge `[E, 2 E]` weighs
`χ(2 E) = 1`, so its lower end `[E]` carries `U`. -/
theorem genusLowerEdgeExponent_oneVertexPlumbing_neg_one_one_eq_one {g : Fin 1 → ℕ} (hg : g 0 ≤ 1) :
    (oneVertexPlumbing (-1)).genusLowerEdgeExponent
      ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ g (fun _ => 1) 0 = 1 := by
  rw [PlumbingGraph.genusLowerEdgeExponent_def,
    genusEdgeWeight_oneVertexPlumbing_neg_one_of_genus_le (by omega),
    characteristicWeight_oneVertexPlumbing_neg_one_one_add_one,
    characteristicWeight_oneVertexPlumbing_neg_one_one_one, zero_add, sub_zero, Int.toNat_one]

/-- On a `(-1)`-vertex of any genus `g` with `k(E) = 1`, both endpoints of the edge `[0, E]` have
weight `0` and the jump of the weight along it is `0`, so the edge has the weight `M^g(0)` and its
boundary is `-(U ^ M^g(0) · [0] - U ^ M^g(0) · [E])`, with the sign `(-1) ^ 1` of the only
direction. -/
theorem genusLatticeDifferential_oneVertexPlumbing_neg_one (g : Fin 1 → ℕ) (R : Type*)
    [CommRing R] :
    (oneVertexPlumbing (-1)).genusLatticeDifferential
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ g R
        (Finsupp.single ⟨0, {0}⟩ 1) =
      -(Finsupp.single ⟨0, ∅⟩ (X ^ genusCorrection (g 0) 0) -
        Finsupp.single ⟨Pi.single 0 1, ∅⟩ (X ^ genusCorrection (g 0) 0)) := by
  have h0 := (oneVertexPlumbing (-1)).characteristicWeight_zero
    ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩
  rw [PlumbingGraph.genusLatticeDifferential_single, one_smul,
    PlumbingCube.signedWeightedBoundaryOnGenerator_def]
  rw [Finset.sum_eq_single_of_mem ⟨0, Finset.mem_singleton_self 0⟩ (Finset.mem_attach _ _)
    fun b _ hb => absurd (Subsingleton.elim b _) hb]
  simp [PlumbingCube.directionIndex_def, PlumbingGraph.genusEdgeWeight_def, h0,
    characteristicWeight_oneVertexPlumbing_neg_one_single]

/-- On a genus-one `(-1)`-vertex with `k(E) = 1`, the edge `[0, E]` has the weight
`0 + M¹(0) = 1` while both its endpoints have weight `0`. So both faces of the edge carry `U`:
its boundary is `-(U · [0] - U · [E])`, with the sign `(-1) ^ 1` of the only direction. The
spherical rule, which forgets the genus, gives the exponents `0` instead
(`TauCeti.genusLatticeDifferential_oneVertexPlumbing_neg_one_genus_zero`). -/
theorem genusLatticeDifferential_oneVertexPlumbing_neg_one_genus_one (R : Type*) [CommRing R] :
    (oneVertexPlumbing (-1)).genusLatticeDifferential
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ (fun _ => 1) R
        (Finsupp.single ⟨0, {0}⟩ 1) =
      -(Finsupp.single ⟨0, ∅⟩ X - Finsupp.single ⟨Pi.single 0 1, ∅⟩ X) := by
  simpa using genusLatticeDifferential_oneVertexPlumbing_neg_one (fun _ => 1) R

/-- On the `(-1)`-vertex of genus zero with `k(E) = 1`, the edge `[0, E]` and its endpoints all
have weight `0`, so its boundary is `-([0] - [E])`, with no power of `U`. -/
theorem genusLatticeDifferential_oneVertexPlumbing_neg_one_genus_zero (R : Type*) [CommRing R] :
    (oneVertexPlumbing (-1)).genusLatticeDifferential
        ⟨fun _ => 1, isCharacteristicVector_oneVertexPlumbing_neg_one_one⟩ 0 R
        (Finsupp.single ⟨0, {0}⟩ 1) =
      -(Finsupp.single ⟨0, ∅⟩ 1 - Finsupp.single ⟨Pi.single 0 1, ∅⟩ 1) := by
  simpa using genusLatticeDifferential_oneVertexPlumbing_neg_one 0 R

end TauCeti
