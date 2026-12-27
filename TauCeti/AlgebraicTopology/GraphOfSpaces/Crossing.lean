/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GraphOfSpaces.Basing
public import TauCeti.AlgebraicTopology.GraphOfSpaces.TotalSpace
public import TauCeti.GroupTheory.GraphOfGroups.Pre.Presentation
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Topology.Homotopy.Path

/-!
# Crossing paths and the van Kampen homomorphism

Let `b` be a basing of a graph of spaces `X` over a Serre graph `Γ`. The cylinder of a dart `e`
carries the edge path `ε_e(t) = (y_e, t)` from `α_e(y_e)` to `ω_e(y_e)`, and with the connecting
paths of `b` it gives the crossing path `P_e = β_{rev e} · ε_e · β_e⁻¹` in the total space, from the
base point `x_{src e}` of the source vertex space to the base point `x_{tgt e}` of the terminal
one. Crossing paths compose along paths of `Γ`; for a spanning tree `T` and a base vertex `v₀`
this gives the tree paths `τ_v` from `x_{v₀}` to `x_v`.

The homotopy `(t, p) ↦ (p, t)` across the cylinder of `e`, from the source attaching map to the
terminal one, conjugates their induced maps on fundamental groups: for a loop `c` at `y_e`, the
loop `P_e⁻¹ · α_e#(c) · P_e` is homotopic to `ω_e#(c)`.
With the reversal and tree identities for crossing and tree paths, this is exactly what is needed
to send the generators of the fundamental group `π₁(b.π₁Graph, T)` of the pre-graph of groups of
`b` to loops in the total space: `g ∈ π₁(X_v, x_v)` goes to the class of `τ_v · g · τ_v⁻¹` and
the dart `e` to the class of `τ_{tgt e} · P_e⁻¹ · τ_{src e}⁻¹`, the loop crossing the cylinder of
`e` backwards. This is the van Kampen homomorphism `Basing.vanKampenHom`; the van Kampen theorem
for graphs of spaces (not proved here) states that it is bijective when `Γ` is connected and all
vertex and edge spaces are path connected.

Paths are concatenated left to right, while in Mathlib's fundamental group `p * q` runs `q`
first, so the loop `γ · δ` is the element `δ * γ`.

## Main definitions

* `TauCeti.GraphOfSpaces.cylinderHomotopy`: the homotopy across the cylinder of a dart, from the
  source attaching map to the terminal attaching map in the total space.
* `TauCeti.GraphOfSpaces.Basing.edgePath`: the edge path `ε_e` of a dart through the base point of
  its edge space.
* `TauCeti.GraphOfSpaces.Basing.crossing`: the crossing path `P_e`, and
  `TauCeti.GraphOfSpaces.Basing.crossingOf`, the same path for an arrow of the quiver of `Γ`.
* `TauCeti.GraphOfSpaces.Basing.pathAlong`: the concatenation of the crossing paths along a path
  of `Γ`, and `TauCeti.GraphOfSpaces.Basing.treePath`, the tree path `τ_v`.
* `TauCeti.GraphOfSpaces.Basing.vanKampenHom`: the van Kampen homomorphism
  `π₁(b.π₁Graph, T) →* π₁(TotalSpace X, x_{v₀})`.

## Main statements

* `TauCeti.GraphOfSpaces.Basing.crossing_rev`: `P_{rev e}` is homotopic to `P_e⁻¹`.
* `TauCeti.GraphOfSpaces.Basing.pathAlong_comp`: the path along a composite path of `Γ` is
  homotopic to the concatenation of the paths along its pieces.
* `TauCeti.GraphOfSpaces.Basing.treePath_tgt`: `τ_{tgt e}` is homotopic to `τ_{src e} · P_e` for
  a dart `e` of the tree.
* `TauCeti.GraphOfSpaces.Basing.fundamentalGroupMulEquivOfPath_crossing_map_α`: the cylinder
  relation `P_e⁻¹ · α_e#(c) · P_e ≃ ω_e#(c)`.
* `TauCeti.GraphOfSpaces.Basing.vanKampenHom_of`, `TauCeti.GraphOfSpaces.Basing.vanKampenHom_edge`:
  the values of the van Kampen homomorphism on the generators, and
  `TauCeti.GraphOfSpaces.Basing.vanKampenHom_of_self`: on the vertex group of the base vertex it
  is the map induced by the inclusion of the vertex space.

## References

* R. Geoghegan, *Topological Methods in Group Theory*, Graduate Texts in Mathematics 243,
  Springer, 2008, Section 6.2.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.B.
-/

public section

open FundamentalGroup unitInterval

namespace TauCeti.GraphOfSpaces

universe u v w x

variable {Γ : SerreGraph.{u, v}} (X : GraphOfSpaces.{u, v, w, x} Γ)

/-- The homotopy across the cylinder of a dart `e`: at time `t` it sends `p` to the point `(p, t)`
of the cylinder, so it runs from the source attaching map `α_e` to the terminal attaching map `ω_e`,
followed by the inclusions of the vertex spaces into the total space. -/
def cylinderHomotopy (e : Γ.E) :
    ((X.vertexIncl (Γ.src e)).comp (X.α e)).Homotopy ((X.vertexIncl (Γ.tgt e)).comp (X.ω e)) where
  toFun q := X.cylinder e (q.2, q.1)
  continuous_toFun := (X.cylinder e).continuous.comp (continuous_snd.prodMk continuous_fst)
  map_zero_left p := X.cylinder_zero e p
  map_one_left p := X.cylinder_one e p

@[simp] theorem cylinderHomotopy_apply (e : Γ.E) (t : I) (p : X.edgeSpace (Γ.toGeomEdge e)) :
    X.cylinderHomotopy e (t, p) = X.cylinder e (p, t) :=
  (rfl)

namespace Basing

variable {X} (b : X.Basing)

/-! ### Edge paths and crossing paths -/

/-- The edge path `ε_e` of a dart `e`: the path `t ↦ (y_e, t)` through the cylinder of `e`, from
`α_e(y_e)` in the source vertex space to `ω_e(y_e)` in the terminal one. -/
def edgePath (e : Γ.E) :
    Path (X.vertexIncl (Γ.src e) (X.α e (b.edgePoint (Γ.toGeomEdge e))))
      (X.vertexIncl (Γ.tgt e) (X.ω e (b.edgePoint (Γ.toGeomEdge e)))) :=
  (X.cylinderHomotopy e).evalAt (b.edgePoint (Γ.toGeomEdge e))

/-- The edge path of `e` is the trace of the base point of the edge space under the homotopy
across the cylinder of `e`. -/
theorem edgePath_def (e : Γ.E) :
    b.edgePath e = (X.cylinderHomotopy e).evalAt (b.edgePoint (Γ.toGeomEdge e)) :=
  (rfl)

@[simp] theorem edgePath_apply (e : Γ.E) (t : I) :
    b.edgePath e t = X.cylinder e (b.edgePoint (Γ.toGeomEdge e), t) :=
  (rfl)

/-- The crossing path `P_e = β_{rev e} · ε_e · β_e⁻¹` of a dart `e`, from the base point of the
source vertex space to the base point of the terminal vertex space: it runs along the connecting
path at the source end, across the cylinder of `e`, and back along the connecting path `β_e`. -/
noncomputable def crossing (e : Γ.E) :
    Path (X.vertexIncl (Γ.src e) (b.vertexPoint (Γ.src e)))
      (X.vertexIncl (Γ.tgt e) (b.vertexPoint (Γ.tgt e))) :=
  ((b.srcConnecting e).map (X.vertexIncl _).continuous).trans
    ((b.edgePath e).trans ((b.connecting e).map (X.vertexIncl _).continuous).symm)

theorem crossing_def (e : Γ.E) :
    b.crossing e = ((b.srcConnecting e).map (X.vertexIncl _).continuous).trans
      ((b.edgePath e).trans ((b.connecting e).map (X.vertexIncl _).continuous).symm) :=
  (rfl)

/-- The crossing path of an arrow `f : a ⟶ c` of the quiver of `Γ`: the crossing path of its dart,
read as a path from the base point over `a` to the base point over `c`. -/
noncomputable def crossingOf {a c : Γ.V} (f : a ⟶ c) :
    Path (X.vertexIncl a (b.vertexPoint a)) (X.vertexIncl c (b.vertexPoint c)) :=
  (b.crossing f.val).cast (by rw [f.property.1]) (by rw [f.property.2])

/-- The crossing path of an arrow whose dart is `e` is the crossing path of `e`, with its
endpoints recast. -/
theorem crossingOf_eq_cast {a c : Γ.V} (f : a ⟶ c) {e : Γ.E} (hf : f.val = e) :
    b.crossingOf f = (b.crossing e).cast (by rw [← hf, f.property.1])
      (by rw [← hf, f.property.2]) := by
  obtain ⟨e', h₁, h₂⟩ := f
  obtain rfl : e' = e := hf
  rfl

@[simp] theorem crossingOf_dart (e : Γ.E) : b.crossingOf (Γ.dart e) = b.crossing e :=
  b.crossingOf_eq_cast _ (Γ.dart_val e)

/-- The crossing path of an arrow has the same points as the crossing path of its dart. -/
@[simp] theorem coe_crossingOf {a c : Γ.V} (f : a ⟶ c) :
    ⇑(b.crossingOf f) = ⇑(b.crossing f.val) :=
  (rfl)

/-- The points of the crossing path of `rev e` are those of the crossing path of `e`, traversed
backwards, up to the reparametrization of a reversed concatenation. -/
private theorem crossing_rev_eq (e : Γ.E) :
    (b.crossing (Γ.rev e)).cast rfl (by rw [Γ.tgt_rev]) =
      ((b.connecting e).map (X.vertexIncl _).continuous).trans
        ((b.edgePath e).symm.trans ((b.srcConnecting e).map (X.vertexIncl _).continuous).symm) := by
  have hy : b.edgePoint (Γ.toGeomEdge (Γ.rev e)) = X.edgeCast e (b.edgePoint (Γ.toGeomEdge e)) := by
    rw [X.edgeCast_apply, ← Homeomorph.cast_apply X.edgeSpace (Γ.toGeomEdge_rev e).symm,
      Homeomorph.cast_apply_pi X.edgeSpace b.edgePoint (Γ.toGeomEdge_rev e).symm]
  have hend :
      X.vertexIncl (Γ.tgt (Γ.rev e)) (X.ω (Γ.rev e) (b.edgePoint (Γ.toGeomEdge (Γ.rev e)))) =
        X.vertexIncl (Γ.src e) (X.α e (b.edgePoint (Γ.toGeomEdge e))) := by
    rw [← cylinder_one, hy, ← symm_zero, cylinder_rev, cylinder_zero]
  -- Identify the three pieces of the crossing path of `rev e` with those of `e`.
  have h₁ : (b.srcConnecting (Γ.rev e)).map (X.vertexIncl _).continuous =
      ((b.connecting e).map (X.vertexIncl _).continuous).cast rfl
        (by rw [b.α_rev_edgePoint]; rfl) := by
    ext s
    -- Both sides are `s ↦ X.vertexIncl (Γ.tgt e) (β_e s)`: casts do not change points.
    rw [srcConnecting_rev]
    rfl
  have h₂ : b.edgePath (Γ.rev e) =
      (b.edgePath e).symm.cast (by rw [b.α_rev_edgePoint]; rfl) hend := by
    ext s
    rw [edgePath_apply, Path.cast_coe, Path.coe_symm, Function.comp_apply, edgePath_apply, hy,
      ← X.cylinder_rev e _ (σ s), symm_symm]
  have h₃ : (b.connecting (Γ.rev e)).map (X.vertexIncl _).continuous =
      ((b.srcConnecting e).map (X.vertexIncl _).continuous).cast (by rw [Γ.tgt_rev]) hend := by
    ext s
    simp [srcConnecting_def, Path.map_coe, Path.cast_coe]
  rw [crossing_def, h₁, h₂, h₃]
  -- The concatenation of the recast pieces is the recast concatenation, with the same points.
  rfl

/-- **Reversal of crossing paths.** The crossing path `P_{rev e}`, read as a path to the base
point over `tgt (rev e) = src e`, is homotopic to `P_e⁻¹`. -/
theorem crossing_rev (e : Γ.E) :
    ((b.crossing (Γ.rev e)).cast rfl (by rw [Γ.tgt_rev])).Homotopic (b.crossing e).symm := by
  rw [crossing_rev_eq, crossing_def, Path.trans_symm, Path.trans_symm, Path.symm_symm]
  exact (Path.Homotopic.trans_assoc _ _ _).symm

/-- **Reversal of crossing paths.** The crossing path of the reverse of an arrow `f` is homotopic
to the reverse of the crossing path of `f`. -/
theorem crossingOf_reverse {a c : Γ.V} (f : a ⟶ c) :
    (b.crossingOf (Quiver.reverse f)).Homotopic (b.crossingOf f).symm := by
  obtain ⟨e, rfl, rfl⟩ := f
  rw [b.crossingOf_eq_cast _ (Γ.reverse_val _), b.crossingOf_eq_cast _ rfl, Path.cast_rfl_rfl]
  exact b.crossing_rev e

/-! ### The cylinder relation -/

/-- **The cylinder relation.** For a loop `c` at the base point of the edge space of `e`, the loop
`P_e⁻¹ · α_e#(c) · P_e` is homotopic to `ω_e#(c)` in the total space: changing base point along
the crossing path carries the image of `α_e c` to the image of `ω_e c`. -/
theorem fundamentalGroupMulEquivOfPath_crossing_map_α (e : Γ.E)
    (c : b.π₁Graph.edgeGroup (Γ.toGeomEdge e)) :
    fundamentalGroupMulEquivOfPath (b.crossing e)
        (FundamentalGroup.map (X.vertexIncl (Γ.src e)) (b.vertexPoint (Γ.src e))
          (b.π₁Graph.α e c)) =
      FundamentalGroup.map (X.vertexIncl (Γ.tgt e)) (b.vertexPoint (Γ.tgt e))
        (b.π₁Graph.ω e c) := by
  rw [π₁Graph_α_apply, π₁Graph_ω_apply, map_fundamentalGroupMulEquivOfPath,
    map_fundamentalGroupMulEquivOfPath, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
    ← FundamentalGroup.map_comp, ← FundamentalGroup.map_comp,
    ← (X.cylinderHomotopy e).fundamentalGroupMulEquivOfPath_evalAt_map, ← MulEquiv.trans_apply,
    ← MulEquiv.trans_apply, ← fundamentalGroupMulEquivOfPath_trans,
    ← fundamentalGroupMulEquivOfPath_trans]
  refine DFunLike.congr_fun (Path.Homotopic.fundamentalGroupMulEquivOfPath_eq ?_) _
  -- `β_{rev e}⁻¹ · (β_{rev e} · ε_e · β_e⁻¹)` cancels to `ε_e · β_e⁻¹`.
  refine Path.Homotopic.Quotient.exact ?_
  open Path.Homotopic.Quotient in
  simp only [crossing_def, edgePath_def, ← Path.map_symm, mk_trans, mk_symm, ← trans_assoc,
    symm_trans, refl_trans]

/-! ### Paths along paths of the graph and tree paths -/

/-- The path in the total space along a path of `Γ`: the concatenation of the crossing paths of
its arrows, from the base point over its source to the base point over its target. -/
noncomputable def pathAlong {a : Γ.V} : {c : Γ.V} → Γ.Path a c →
    Path (X.vertexIncl a (b.vertexPoint a)) (X.vertexIncl c (b.vertexPoint c))
  | _, .nil => Path.refl _
  | _, .cons p f => (pathAlong p).trans (b.crossingOf f)

@[simp] theorem pathAlong_nil (a : Γ.V) :
    b.pathAlong (Quiver.Path.nil (a := a)) = Path.refl _ := by
  rw [pathAlong]

@[simp] theorem pathAlong_cons {a c d : Γ.V} (p : Γ.Path a c) (f : c ⟶ d) :
    b.pathAlong (p.cons f) = (b.pathAlong p).trans (b.crossingOf f) := by
  rw [pathAlong]

/-- The path along a composite path of `Γ` is homotopic to the concatenation of the paths along
its pieces. -/
theorem pathAlong_comp {a c d : Γ.V} (p : Γ.Path a c) (q : Γ.Path c d) :
    (b.pathAlong (p.comp q)).Homotopic ((b.pathAlong p).trans (b.pathAlong q)) := by
  induction q with
  | nil => simpa using (Path.Homotopic.trans_refl _).symm
  | cons q f ih =>
    rw [Quiver.Path.comp_cons, pathAlong_cons, pathAlong_cons]
    exact (ih.hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_assoc _ _ _)

/-- The tree path `τ_v` of a spanning tree `T` from the base vertex `v₀`: the path in the total
space along the tree path of `T` from `v₀` to `v`. -/
noncomputable def treePath (T : Γ.SpanningTree) (v₀ v : Γ.V) :
    Path (X.vertexIncl v₀ (b.vertexPoint v₀)) (X.vertexIncl v (b.vertexPoint v)) :=
  b.pathAlong (T.path v₀ v)

theorem treePath_def (T : Γ.SpanningTree) (v₀ v : Γ.V) :
    b.treePath T v₀ v = b.pathAlong (T.path v₀ v) :=
  (rfl)

/-- The tree path from the base vertex to itself is constant. -/
@[simp] theorem treePath_self (T : Γ.SpanningTree) (v₀ : Γ.V) :
    b.treePath T v₀ v₀ = Path.refl _ := by
  rw [treePath_def, T.path_self, pathAlong_nil]

/-- **Tree paths and tree darts.** For a dart `e` of the spanning tree, the tree path to the
terminal vertex of `e` is homotopic to the tree path to its source followed by the crossing path
of `e`. -/
theorem treePath_tgt (T : Γ.SpanningTree) (v₀ : Γ.V) {e : Γ.E} (he : e ∈ T.darts) :
    (b.treePath T v₀ (Γ.tgt e)).Homotopic ((b.treePath T v₀ (Γ.src e)).trans (b.crossing e)) := by
  rcases T.path_eq_cons_or_path_eq_cons_reverse v₀ (Γ.dart e) (by simpa using he) with h | h
  · rw [treePath_def (v := Γ.tgt e), h, pathAlong_cons, crossingOf_dart, ← treePath_def]
  -- Otherwise `τ_{src e} = τ_{tgt e} · P_{rev e} ≃ τ_{tgt e} · P_e⁻¹`.
  refine Path.Homotopic.Quotient.exact ?_
  have hrev := Path.Homotopic.Quotient.eq.mpr (b.crossingOf_reverse (Γ.dart e))
  open Path.Homotopic.Quotient in
  rw [treePath_def (v := Γ.src e), h, pathAlong_cons, mk_trans, mk_trans, hrev, crossingOf_dart,
    mk_symm, trans_assoc, symm_trans, trans_refl, ← treePath_def]

/-! ### The van Kampen homomorphism -/

variable (T : Γ.SpanningTree) (v₀ : Γ.V)

/-- The loop at the base point over `v₀` crossing the cylinder of an arrow `f : a ⟶ c` backwards:
`τ_c · P_f⁻¹ · τ_a⁻¹`. -/
private noncomputable def edgeElem {a c : Γ.V} (f : a ⟶ c) :
    FundamentalGroup X.TotalSpace (X.vertexIncl v₀ (b.vertexPoint v₀)) :=
  fromPath (Path.Homotopic.Quotient.mk
    ((b.treePath T v₀ c).trans ((b.crossingOf f).symm.trans (b.treePath T v₀ a).symm)))

/-- The loop of an arrow depends only on its dart. -/
private theorem edgeElem_congr {a c a' c' : Γ.V} (f : a ⟶ c) (g : a' ⟶ c')
    (h : f.val = g.val) : b.edgeElem T v₀ f = b.edgeElem T v₀ g := by
  obtain ⟨e, rfl, rfl⟩ := f
  obtain ⟨e', h₁, h₂⟩ := g
  obtain rfl : e = e' := h
  subst h₁ h₂
  -- The two arrows now differ only in their proof fields.
  rfl

/-- The loop of the reverse of an arrow is the inverse of the loop of the arrow. -/
private theorem edgeElem_reverse {a c : Γ.V} (f : a ⟶ c) :
    b.edgeElem T v₀ (Quiver.reverse f) = (b.edgeElem T v₀ f)⁻¹ := by
  have hrev := Path.Homotopic.Quotient.eq.mpr (b.crossingOf_reverse f)
  rw [edgeElem, edgeElem, FundamentalGroup.inv_def]
  congr 1
  open Path.Homotopic.Quotient in
  rw [asHom_fromPath, ← mk_symm, Path.trans_symm, Path.trans_symm, Path.symm_symm, Path.symm_symm,
    mk_trans, mk_trans, mk_symm, hrev, mk_symm, mk_trans, mk_trans, trans_assoc,
    Path.Homotopic.Quotient.symm_symm]

/-- The image of a vertex group: `g ∈ π₁(X_v, x_v)` goes to the class of `τ_v · g · τ_v⁻¹`. -/
private noncomputable def vertexHom (v : Γ.V) :
    b.π₁Graph.vertexGroup v →*
      FundamentalGroup X.TotalSpace (X.vertexIncl v₀ (b.vertexPoint v₀)) :=
  (fundamentalGroupMulEquivOfPath (b.treePath T v₀ v).symm).toMonoidHom.comp
    (FundamentalGroup.map (X.vertexIncl v) (b.vertexPoint v))

/-- The loop of a dart of the tree is trivial. -/
private theorem edgeElem_dart_eq_one {e : Γ.E} (he : e ∈ T.darts) :
    b.edgeElem T v₀ (Γ.dart e) = 1 := by
  rw [edgeElem, crossingOf_dart, fromPath_mk_eq_one_iff]
  refine Path.Homotopic.Quotient.exact ?_
  -- With `τ_{tgt e} ≃ τ_{src e} · P_e`, the loop `τ_{tgt e} · P_e⁻¹ · τ_{src e}⁻¹` cancels.
  open Path.Homotopic.Quotient in
  rw [mk_trans, Path.Homotopic.Quotient.eq.mpr (b.treePath_tgt T v₀ he)]
  open Path.Homotopic.Quotient in
  simp only [mk_trans, mk_symm, mk_refl, ← trans_assoc]
  open Path.Homotopic.Quotient in
  rw [trans_assoc (Path.Homotopic.Quotient.mk (b.treePath T v₀ (Γ.src e))), trans_symm,
    trans_refl, trans_symm]

/-- The loops of the darts satisfy the edge relations of `π₁(b.π₁Graph, T)`, by the cylinder
relation. -/
private theorem edgeElem_mul_vertexHom_ω_mul_inv (e : Γ.E)
    (c : b.π₁Graph.edgeGroup (Γ.toGeomEdge e)) :
    b.edgeElem T v₀ (Γ.dart e) * b.vertexHom T v₀ (Γ.tgt e) (b.π₁Graph.ω e c) *
        (b.edgeElem T v₀ (Γ.dart e))⁻¹ =
      b.vertexHom T v₀ (Γ.src e) (b.π₁Graph.α e c) := by
  rw [edgeElem, crossingOf_dart, ← fundamentalGroupMulEquivOfPath_loop_apply, vertexHom,
    vertexHom, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.coe_toMonoidHom, ← fundamentalGroupMulEquivOfPath_crossing_map_α,
    ← MulEquiv.trans_apply, ← fundamentalGroupMulEquivOfPath_trans, ← MulEquiv.trans_apply,
    ← fundamentalGroupMulEquivOfPath_trans]
  refine DFunLike.congr_fun (Path.Homotopic.fundamentalGroupMulEquivOfPath_eq ?_) _
  -- `P_e · τ_{tgt e}⁻¹ · (τ_{tgt e} · P_e⁻¹ · τ_{src e}⁻¹)` cancels to `τ_{src e}⁻¹`.
  refine Path.Homotopic.Quotient.exact ?_
  open Path.Homotopic.Quotient in
  simp only [mk_trans, mk_symm, ← trans_assoc]
  open Path.Homotopic.Quotient in
  rw [trans_assoc (Path.Homotopic.Quotient.mk (b.crossing e)), symm_trans, trans_refl,
    trans_symm, refl_trans]

/-- **The van Kampen homomorphism** of a basing `b`, a spanning tree `T` and a base vertex `v₀`:
the homomorphism from the fundamental group `π₁(b.π₁Graph, T)` of the pre-graph of groups of `b`
to the fundamental group of the total space at the base point over `v₀` sending `g ∈ π₁(X_v, x_v)`
to the class of `τ_v · g · τ_v⁻¹` and the dart `e` to the class of
`τ_{tgt e} · P_e⁻¹ · τ_{src e}⁻¹`, the loop crossing the cylinder of `e` backwards. -/
noncomputable def vanKampenHom :
    b.π₁Graph.π₁Tree T.darts →*
      FundamentalGroup X.TotalSpace (X.vertexIncl v₀ (b.vertexPoint v₀)) :=
  PreGraphOfGroups.π₁Tree.lift (b.vertexHom T v₀) (fun e => b.edgeElem T v₀ (Γ.dart e))
    (fun _ he => b.edgeElem_dart_eq_one T v₀ he)
    (fun e => by
      rw [b.edgeElem_congr T v₀ (Γ.dart (Γ.rev e)) (Quiver.reverse (Γ.dart e)) (by simp),
        edgeElem_reverse])
    (b.edgeElem_mul_vertexHom_ω_mul_inv T v₀)

/-- The van Kampen homomorphism sends `g ∈ π₁(X_v, x_v)` to the class of `τ_v · g · τ_v⁻¹`. -/
@[simp] theorem vanKampenHom_of (v : Γ.V) (g : b.π₁Graph.vertexGroup v) :
    b.vanKampenHom T v₀ (PreGraphOfGroups.π₁Tree.of T.darts v g) =
      fundamentalGroupMulEquivOfPath (b.treePath T v₀ v).symm
        (FundamentalGroup.map (X.vertexIncl v) (b.vertexPoint v) g) := by
  rw [vanKampenHom, PreGraphOfGroups.π₁Tree.lift_of, vertexHom, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]

/-- On the vertex group of the base vertex, the van Kampen homomorphism is the map induced by the
inclusion of the vertex space. -/
theorem vanKampenHom_of_self (g : b.π₁Graph.vertexGroup v₀) :
    b.vanKampenHom T v₀ (PreGraphOfGroups.π₁Tree.of T.darts v₀ g) =
      FundamentalGroup.map (X.vertexIncl v₀) (b.vertexPoint v₀) g := by
  rw [vanKampenHom_of, treePath_self, Path.refl_symm, fundamentalGroupMulEquivOfPath_refl,
    MulEquiv.refl_apply]

/-- The van Kampen homomorphism sends the dart `e` to the class of the loop
`τ_{tgt e} · P_e⁻¹ · τ_{src e}⁻¹`, which crosses the cylinder of `e` backwards. -/
@[simp] theorem vanKampenHom_edge (e : Γ.E) :
    b.vanKampenHom T v₀ (PreGraphOfGroups.π₁Tree.edge T.darts e) =
      fromPath (Path.Homotopic.Quotient.mk ((b.treePath T v₀ (Γ.tgt e)).trans
        ((b.crossing e).symm.trans (b.treePath T v₀ (Γ.src e)).symm))) := by
  rw [vanKampenHom, PreGraphOfGroups.π₁Tree.lift_edge, edgeElem, crossingOf_dart]

end Basing

end TauCeti.GraphOfSpaces
