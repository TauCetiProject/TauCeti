/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GraphOfSpaces.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.GroupTheory.GraphOfGroups.Pre.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Topology.Homotopy.Path

/-!
# Basings of graphs of spaces and the induced pre-graph of groups

A basing of a graph of spaces `X` over a Serre graph `Γ` chooses a point `x_v` of every vertex
space, a point `y_e` of every edge space and, for every dart `e`, a connecting path `β_e` in
`X_{tgt e}` from `x_{tgt e}` to `ω_e(y_e)`. The fundamental groups of the pieces at these points,
with the homomorphisms `c ↦ β_e · ω_e(c) · β_e⁻¹` induced by the attaching maps, form a pre-graph
of groups `b.π₁Graph`. When `Γ` is connected and every vertex and edge space is path connected,
its fundamental group, taken with respect to a base vertex and a spanning tree of `Γ`, is the
fundamental group of the total space of `X` (the van Kampen theorem for graphs of spaces, not
proved here).

Paths are concatenated left to right, while in Mathlib's fundamental group `p * q` runs `q`
first, so the loop `γ · δ` is the element `δ * γ`.

## Main definitions

* `TauCeti.GraphOfSpaces.Basing`: base points and connecting paths for a graph of spaces.
* `TauCeti.GraphOfSpaces.Basing.π₁Graph`: the pre-graph of groups of a basing.
* `TauCeti.GraphOfSpaces.Basing.srcConnecting`: the connecting path at the source end of a dart.
* `TauCeti.GraphOfSpaces.Basing.π₁GraphTwistedIso`: two basings of a graph of spaces, joined by
  paths between their base points (which exist when the pieces are path connected), give a twisted
  isomorphism of pre-graphs of groups whose twisting elements are the classes of the loops
  `TauCeti.GraphOfSpaces.Basing.twistLoop`; `TauCeti.GraphOfSpaces.Basing.π₁GraphIso` is the
  untwisted isomorphism when the connecting paths correspond up to homotopy.
* `TauCeti.GraphOfSpaces.BasedHom`: a morphism of graphs of spaces carrying one basing to another,
  and `TauCeti.GraphOfSpaces.BasedHom.π₁GraphHom`, the morphism of pre-graphs of groups it
  induces.

## Main statements

* `TauCeti.GraphOfSpaces.Basing.π₁Graph_α_apply`: the source boundary map of `b.π₁Graph` is
  `c ↦ β_{rev e} · α_e(c) · β_{rev e}⁻¹`.
* `TauCeti.GraphOfSpaces.Basing.srcConnecting_rev`: the connecting path at the source end of
  `rev e` is `β_e`.
* `TauCeti.GraphOfSpaces.Basing.instNonempty`: a basing exists when every vertex space is path
  connected and every edge space is nonempty.
* `TauCeti.GraphOfSpaces.Basing.π₁GraphTwistedIso_twist_eq_one_iff`: the twisting element of a
  dart is trivial exactly when its twisting loop is null-homotopic.
* `TauCeti.GraphOfSpaces.Basing.π₁GraphTwistedIso_twist_eq_one`: the twisting element of a dart
  is trivial when the connecting paths correspond up to homotopy.
* `TauCeti.GraphOfSpaces.BasedHom.π₁GraphHom_id`, `TauCeti.GraphOfSpaces.BasedHom.π₁GraphHom_comp`:
  the induced morphisms of pre-graphs of groups are functorial.

## References

* R. Geoghegan, *Topological Methods in Group Theory*, Graduate Texts in Mathematics 243,
  Springer, 2008, Section 6.2.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.B.
-/

public section

open FundamentalGroup

namespace TauCeti.GraphOfSpaces

universe u v w x w' x' w'' x''

variable {Γ : SerreGraph.{u, v}} (X : GraphOfSpaces.{u, v, w, x} Γ)

/-- A basing of a graph of spaces: a point of every vertex space and of every edge space, and for
every dart `e` a connecting path `β_e` in `X_{tgt e}` from the base point to the image under
`ω_e` of the base point of the edge space. -/
structure Basing where
  /-- The base point `x_v` of a vertex space. -/
  vertexPoint : ∀ a, X.vertexSpace a
  /-- The base point `y_e` of an edge space. -/
  edgePoint : ∀ y, X.edgeSpace y
  /-- The connecting path `β_e` from `x_{tgt e}` to `ω_e(y_e)`. -/
  connecting : ∀ e : Γ.E, Path (vertexPoint (Γ.tgt e)) (X.ω e (edgePoint (Γ.toGeomEdge e)))

namespace Basing

variable {X}

/-- A basing exists when every vertex space is path connected and every edge space is nonempty:
choose arbitrary base points and connect them by paths. -/
instance instNonempty [∀ a, PathConnectedSpace (X.vertexSpace a)]
    [∀ y, Nonempty (X.edgeSpace y)] : Nonempty X.Basing :=
  ⟨{ vertexPoint := fun _ => Classical.arbitrary _
     edgePoint := fun _ => Classical.arbitrary _
     connecting := fun _ => PathConnectedSpace.somePath _ _ }⟩

variable (b : X.Basing)

/-- The pre-graph of groups of a basing: the fundamental groups of the vertex and edge spaces at
the base points, and for a dart `e` the homomorphism `c ↦ β_e · ω_e(c) · β_e⁻¹` induced by the
attaching map `ω_e` and the connecting path `β_e`. Exposed at instance reducibility so that its
vertex and edge groups are definitionally fundamental groups. -/
@[expose, instance_reducible] noncomputable def π₁Graph : PreGraphOfGroups.{u, v, w, x} Γ where
  vertexGroup a := FundamentalGroup (X.vertexSpace a) (b.vertexPoint a)
  edgeGroup y := FundamentalGroup (X.edgeSpace y) (b.edgePoint y)
  ω e := (fundamentalGroupMulEquivOfPath (b.connecting e).symm).toMonoidHom.comp
    (FundamentalGroup.map (X.ω e) (b.edgePoint (Γ.toGeomEdge e)))

@[simp] theorem π₁Graph_ω_apply (e : Γ.E) (c : b.π₁Graph.edgeGroup (Γ.toGeomEdge e)) :
    b.π₁Graph.ω e c = fundamentalGroupMulEquivOfPath (b.connecting e).symm
      (FundamentalGroup.map (X.ω e) (b.edgePoint (Γ.toGeomEdge e)) c) :=
  (rfl)

/-- The source attaching map of a dart sends the edge base point to the image of the edge base
point under the terminal attaching map of the reversed dart. -/
theorem α_edgePoint (e : Γ.E) :
    X.α e (b.edgePoint (Γ.toGeomEdge e)) =
      Homeomorph.cast X.vertexSpace (Γ.tgt_rev e)
        (X.ω (Γ.rev e) (b.edgePoint (Γ.toGeomEdge (Γ.rev e)))) := by
  rw [X.α_apply, X.edgeCast_apply, ← Homeomorph.cast_apply X.edgeSpace (Γ.toGeomEdge_rev e).symm,
    Homeomorph.cast_apply_pi X.edgeSpace b.edgePoint (Γ.toGeomEdge_rev e).symm,
    Homeomorph.cast_apply]

/-- The connecting path at the source end of a dart `e`: the connecting path `β_{rev e}` of the
reversed dart, read as a path in `X_{src e}` from `x_{src e}` to `α_e(y_e)`. -/
noncomputable def srcConnecting (e : Γ.E) :
    Path (b.vertexPoint (Γ.src e)) (X.α e (b.edgePoint (Γ.toGeomEdge e))) :=
  ((b.connecting (Γ.rev e)).map (Homeomorph.cast X.vertexSpace (Γ.tgt_rev e)).continuous).cast
    (Homeomorph.cast_apply_pi X.vertexSpace b.vertexPoint (Γ.tgt_rev e)).symm (b.α_edgePoint e)

/-- The connecting path at the source end of `e` is `β_{rev e}` mapped by the cast
`X_{tgt (rev e)} ≃ₜ X_{src e}`, with its endpoints recast. -/
theorem srcConnecting_def (e : Γ.E) :
    b.srcConnecting e =
      ((b.connecting (Γ.rev e)).map (Homeomorph.cast X.vertexSpace (Γ.tgt_rev e)).continuous).cast
        (Homeomorph.cast_apply_pi X.vertexSpace b.vertexPoint (Γ.tgt_rev e)).symm
        (b.α_edgePoint e) :=
  (rfl)

/-- The source attaching map of a reversed dart sends the edge base point to the image of the edge
base point under the terminal attaching map of the dart. -/
theorem α_rev_edgePoint (e : Γ.E) :
    X.α (Γ.rev e) (b.edgePoint (Γ.toGeomEdge (Γ.rev e))) =
      X.ω e (b.edgePoint (Γ.toGeomEdge e)) := by
  rw [← X.α_rev_edgeCast, X.edgeCast_apply,
    ← Homeomorph.cast_apply X.edgeSpace (Γ.toGeomEdge_rev e).symm,
    Homeomorph.cast_apply_pi X.edgeSpace b.edgePoint (Γ.toGeomEdge_rev e).symm]

/-- The connecting path at the source end of the reversed dart `rev e` is the connecting path
`β_e`, with its endpoint recast. -/
@[simp] theorem srcConnecting_rev (e : Γ.E) :
    b.srcConnecting (Γ.rev e) = (b.connecting e).cast rfl (b.α_rev_edgePoint e) := by
  have h : ∀ {e' : Γ.E} (he : e' = e) (t : unitInterval),
      Homeomorph.cast X.vertexSpace (congrArg Γ.tgt he) (b.connecting e' t) =
        b.connecting e t := by
    rintro _ rfl t
    simp
  ext t
  exact h (Γ.rev_rev e) t

/-- **The source boundary map of the pre-graph of groups of a basing.** The homomorphism `α_e`
of `b.π₁Graph` is `c ↦ β_{rev e} · α_e(c) · β_{rev e}⁻¹`, where `β_{rev e}` is the connecting
path at the source end of `e`. -/
@[simp] theorem π₁Graph_α_apply (e : Γ.E) (c : b.π₁Graph.edgeGroup (Γ.toGeomEdge e)) :
    b.π₁Graph.α e c = fundamentalGroupMulEquivOfPath (b.srcConnecting e).symm
      (FundamentalGroup.map (X.α e) (b.edgePoint (Γ.toGeomEdge e)) c) := by
  -- The casts of vertex and edge groups in `PreGraphOfGroups.α` are induced by cast maps.
  have hv : ∀ g, MulEquiv.cast (M := b.π₁Graph.vertexGroup) (Γ.tgt_rev e) g =
      mapOfEq (Homeomorph.cast X.vertexSpace (Γ.tgt_rev e)).toContinuousMap _ g :=
    mulEquivCast_apply_eq_mapOfEq X.vertexSpace b.vertexPoint (Γ.tgt_rev e)
  have he : ∀ g, MulEquiv.cast (M := b.π₁Graph.edgeGroup) (Γ.toGeomEdge_rev e).symm g =
      mapOfEq (Homeomorph.cast X.edgeSpace (Γ.toGeomEdge_rev e).symm).toContinuousMap _ g :=
    mulEquivCast_apply_eq_mapOfEq X.edgeSpace b.edgePoint (Γ.toGeomEdge_rev e).symm
  rw [PreGraphOfGroups.α_apply, he, hv]
  have hx₀ : (Homeomorph.cast X.vertexSpace (Γ.tgt_rev e)).toContinuousMap
      (X.ω (Γ.rev e) (b.edgePoint (Γ.toGeomEdge (Γ.rev e)))) =
        X.α e (b.edgePoint (Γ.toGeomEdge e)) :=
    (b.α_edgePoint e).symm
  rw [π₁Graph_ω_apply, mapOfEq_fundamentalGroupMulEquivOfPath _ hx₀]
  have hα : ((Homeomorph.cast X.vertexSpace (Γ.tgt_rev e)).toContinuousMap.comp
      (X.ω (Γ.rev e))).comp
        (Homeomorph.cast X.edgeSpace (Γ.toGeomEdge_rev e).symm).toContinuousMap = X.α e := by
    ext p
    simp [X.α_apply, X.edgeCast_apply, Homeomorph.cast_apply]
  rw [← mapOfEq_rfl (X.ω _), mapOfEq_comp, mapOfEq_mapOfEq_eq_mapOfEq hα _ _ rfl, mapOfEq_rfl,
    srcConnecting_def, ← Path.map_symm, ← Path.cast_symm]
  -- The two sides differ only in the coercions `⇑h.toContinuousMap` and `⇑h` of the same
  -- homeomorphism `h`, which agree by definition.
  rfl

/-! ### Change of basing -/

variable (b' : X.Basing) (δ : ∀ a, Path (b.vertexPoint a) (b'.vertexPoint a))
  (η : ∀ y, Path (b.edgePoint y) (b'.edgePoint y))

/-- The twisting loop of a dart `e` for two basings `b`, `b'` joined by paths `δ_v` between the
vertex base points and `η_y` between the edge base points: the loop
`β'_e · ω_e(η_e)⁻¹ · β_e⁻¹ · δ_{tgt e}` at `x'_{tgt e}`. -/
noncomputable def twistLoop (e : Γ.E) :
    Path (b'.vertexPoint (Γ.tgt e)) (b'.vertexPoint (Γ.tgt e)) :=
  (b'.connecting e).trans (((η _).map (X.ω e).continuous).symm.trans
    ((b.connecting e).symm.trans (δ _)))

/-- The twisting loop of `e` is `β'_e · ω_e(η_e)⁻¹ · β_e⁻¹ · δ_{tgt e}`. -/
theorem twistLoop_def (e : Γ.E) :
    b.twistLoop b' δ η e = (b'.connecting e).trans (((η _).map (X.ω e).continuous).symm.trans
      ((b.connecting e).symm.trans (δ _))) :=
  (rfl)

/-- **Change of basing.** Two basings `b`, `b'` joined by paths `δ_v` in the vertex spaces and
`η_y` in the edge spaces give a twisted isomorphism from `b.π₁Graph` to `b'.π₁Graph`: its
components are the basepoint changes along `δ_v` and `η_y`, and the twisting element of a dart is
the class of its twisting loop. -/
noncomputable def π₁GraphTwistedIso : b.π₁Graph.TwistedIso b'.π₁Graph where
  vertexEquiv a := fundamentalGroupMulEquivOfPath (δ a)
  edgeEquiv y := fundamentalGroupMulEquivOfPath (η y)
  twist e := fromPath (Path.Homotopic.Quotient.mk (b.twistLoop b' δ η e))
  vertexEquiv_ω e c := by
    rw [π₁Graph_ω_apply, π₁Graph_ω_apply, ← fundamentalGroupMulEquivOfPath_loop_apply,
      map_fundamentalGroupMulEquivOfPath]
    simp only [← MulEquiv.trans_apply, ← fundamentalGroupMulEquivOfPath_trans]
    rw [← fundamentalGroupMulEquivOfPath_trans (b.connecting e).symm (δ _)]
    -- `ω_e(η) · β'⁻¹ · (β' · ω_e(η)⁻¹ · β⁻¹ · δ)` cancels to `β⁻¹ · δ`.
    have h : ((b.connecting e).symm.trans (δ _)).Homotopic
        ((((η _).map (X.ω e).continuous).trans (b'.connecting e).symm).trans
          (b.twistLoop b' δ η e)) := by
      refine Path.Homotopic.Quotient.exact ?_
      open Path.Homotopic.Quotient in
      simp only [twistLoop_def, mk_trans, mk_symm, trans_assoc]
      rw [← trans_assoc (Path.Homotopic.Quotient.mk (b'.connecting e)).symm, symm_trans,
        refl_trans, ← trans_assoc, trans_symm, refl_trans]
    rw [h.fundamentalGroupMulEquivOfPath_eq]

@[simp] theorem π₁GraphTwistedIso_vertexEquiv (a : Γ.V) :
    (b.π₁GraphTwistedIso b' δ η).vertexEquiv a = fundamentalGroupMulEquivOfPath (δ a) :=
  (rfl)

@[simp] theorem π₁GraphTwistedIso_edgeEquiv (y : Γ.GeomEdge) :
    (b.π₁GraphTwistedIso b' δ η).edgeEquiv y = fundamentalGroupMulEquivOfPath (η y) :=
  (rfl)

@[simp] theorem π₁GraphTwistedIso_twist (e : Γ.E) :
    (b.π₁GraphTwistedIso b' δ η).twist e =
      fromPath (Path.Homotopic.Quotient.mk (b.twistLoop b' δ η e)) :=
  (rfl)

/-- The twisting element of a dart is trivial exactly when its twisting loop is null-homotopic.
-/
theorem π₁GraphTwistedIso_twist_eq_one_iff (e : Γ.E) :
    (b.π₁GraphTwistedIso b' δ η).twist e = 1 ↔
      (b.twistLoop b' δ η e).Homotopic (Path.refl _) := by
  rw [π₁GraphTwistedIso_twist, one_def, ← Path.Homotopic.Quotient.mk_refl,
    ← Path.Homotopic.Quotient.eq]
  exact ⟨congrArg FundamentalGroup.toPath, congrArg FundamentalGroup.fromPath⟩

/-- The twisting element of a dart is trivial when the connecting path of `b'` is, up to
homotopy, the connecting path of `b` moved along `δ` and `η`: `β'_e ≃ δ_{tgt e}⁻¹ · β_e · ω_e(η_e)`.
-/
theorem π₁GraphTwistedIso_twist_eq_one {e : Γ.E}
    (h : ((δ _).symm.trans ((b.connecting e).trans ((η _).map (X.ω e).continuous))).Homotopic
      (b'.connecting e)) :
    (b.π₁GraphTwistedIso b' δ η).twist e = 1 := by
  refine (b.π₁GraphTwistedIso_twist_eq_one_iff b' δ η e).mpr
    (Path.Homotopic.Quotient.exact ?_)
  -- `(δ⁻¹ · β · ω_e(η)) · ω_e(η)⁻¹ · β⁻¹ · δ` cancels to the constant loop.
  open Path.Homotopic.Quotient in
  simp only [twistLoop_def, mk_trans, mk_symm, ← Path.Homotopic.Quotient.eq.mpr h, trans_assoc,
    mk_refl]
  open Path.Homotopic.Quotient in
  rw [← trans_assoc (Path.Homotopic.Quotient.mk ((η _).map (X.ω e).continuous)), trans_symm,
    refl_trans, ← trans_assoc (Path.Homotopic.Quotient.mk (b.connecting e)), trans_symm,
    refl_trans, symm_trans]

/-- **Change of basing without twisting.** If the connecting paths of `b'` are, up to homotopy,
those of `b` moved along `δ` and `η` (`β'_e ≃ δ_{tgt e}⁻¹ · β_e · ω_e(η_e)` for every dart), the
basepoint changes along `δ` and `η` form an isomorphism of pre-graphs of groups from `b.π₁Graph`
to `b'.π₁Graph`: the twisted isomorphism `b.π₁GraphTwistedIso b' δ η`, whose twisting elements are
then trivial. -/
noncomputable def π₁GraphIso
    (h : ∀ e, ((δ _).symm.trans ((b.connecting e).trans ((η _).map (X.ω e).continuous))).Homotopic
      (b'.connecting e)) :
    b.π₁Graph.Iso b'.π₁Graph :=
  (b.π₁GraphTwistedIso b' δ η).toIso fun e => b.π₁GraphTwistedIso_twist_eq_one b' δ η (h e)

variable (h : ∀ e, ((δ _).symm.trans ((b.connecting e).trans
  ((η _).map (X.ω e).continuous))).Homotopic (b'.connecting e))

@[simp] theorem π₁GraphIso_vertexEquiv (a : Γ.V) :
    (b.π₁GraphIso b' δ η h).vertexEquiv a = fundamentalGroupMulEquivOfPath (δ a) := by
  rw [π₁GraphIso, PreGraphOfGroups.TwistedIso.toIso_vertexEquiv, π₁GraphTwistedIso_vertexEquiv]

@[simp] theorem π₁GraphIso_edgeEquiv (y : Γ.GeomEdge) :
    (b.π₁GraphIso b' δ η h).edgeEquiv y = fundamentalGroupMulEquivOfPath (η y) := by
  rw [π₁GraphIso, PreGraphOfGroups.TwistedIso.toIso_edgeEquiv, π₁GraphTwistedIso_edgeEquiv]

/-- The isomorphism of a change of basing without twisting is the twisted isomorphism of the
change of basing. -/
@[simp] theorem π₁GraphIso_toTwistedIso :
    (b.π₁GraphIso b' δ η h).toTwistedIso = b.π₁GraphTwistedIso b' δ η :=
  PreGraphOfGroups.TwistedIso.toIso_toTwistedIso _ _

end Basing

/-! ### Morphisms of based graphs of spaces -/

variable {X} {Y : GraphOfSpaces.{u, v, w', x'} Γ} {Z : GraphOfSpaces.{u, v, w'', x''} Γ}

/-- A morphism of based graphs of spaces: a morphism of graphs of spaces sending base points to
base points and connecting paths to connecting paths up to homotopy. -/
@[ext] structure BasedHom (b : X.Basing) (b' : Y.Basing) extends Hom X Y where
  /-- The vertex maps preserve the vertex base points. -/
  vertexMap_vertexPoint (a : Γ.V) : vertexMap a (b.vertexPoint a) = b'.vertexPoint a
  /-- The edge maps preserve the edge base points. -/
  edgeMap_edgePoint (y : Γ.GeomEdge) : edgeMap y (b.edgePoint y) = b'.edgePoint y
  /-- The image of a connecting path is homotopic to the corresponding connecting path. -/
  connecting_homotopic (e : Γ.E) :
    (((b.connecting e).map (vertexMap (Γ.tgt e)).continuous).cast
      (vertexMap_vertexPoint (Γ.tgt e)).symm
      (by rw [map_ω, edgeMap_edgePoint])).Homotopic (b'.connecting e)

namespace BasedHom

variable {b : X.Basing} {b' : Y.Basing} {b'' : Z.Basing}

/-- **A morphism of based graphs of spaces induces a morphism of pre-graphs of groups**, given by
the maps induced on the fundamental groups of the vertex and edge spaces. -/
noncomputable def π₁GraphHom (f : BasedHom b b') :
    PreGraphOfGroups.Hom b.π₁Graph b'.π₁Graph where
  vertexHom a := mapOfEq (f.vertexMap a) (f.vertexMap_vertexPoint a)
  edgeHom y := mapOfEq (f.edgeMap y) (f.edgeMap_edgePoint y)
  vertexHom_ω e c := by
    have hx₀ : f.vertexMap (Γ.tgt e) (X.ω e (b.edgePoint (Γ.toGeomEdge e))) =
        Y.ω e (b'.edgePoint (Γ.toGeomEdge e)) := by
      rw [f.map_ω, f.edgeMap_edgePoint]
    rw [Basing.π₁Graph_ω_apply, Basing.π₁Graph_ω_apply,
      mapOfEq_fundamentalGroupMulEquivOfPath _ hx₀, ← mapOfEq_rfl (X.ω e), ← mapOfEq_rfl (Y.ω e),
      mapOfEq_mapOfEq_eq_mapOfEq_mapOfEq (ContinuousMap.ext (f.map_ω e)) _ _ _ _ c,
      ← Path.map_symm, Path.cast_symm,
      (f.connecting_homotopic e).symm₂.fundamentalGroupMulEquivOfPath_eq]

@[simp] theorem π₁GraphHom_vertexHom (f : BasedHom b b') (a : Γ.V) :
    f.π₁GraphHom.vertexHom a = mapOfEq (f.vertexMap a) (f.vertexMap_vertexPoint a) :=
  (rfl)

@[simp] theorem π₁GraphHom_edgeHom (f : BasedHom b b') (y : Γ.GeomEdge) :
    f.π₁GraphHom.edgeHom y = mapOfEq (f.edgeMap y) (f.edgeMap_edgePoint y) :=
  (rfl)

variable (b) in
/-- The identity morphism of a based graph of spaces. -/
protected def id : BasedHom b b :=
  ⟨Hom.id X, fun _ => by simp, fun _ => by simp, fun _ => by
    refine Path.Homotopic.Quotient.exact (congrArg Path.Homotopic.Quotient.mk ?_)
    ext t
    simp⟩

/-- Composition of morphisms of based graphs of spaces. -/
def comp (g : BasedHom b' b'') (f : BasedHom b b') : BasedHom b b'' :=
  ⟨g.toHom.comp f.toHom, fun _ => by simp [f.vertexMap_vertexPoint, g.vertexMap_vertexPoint],
    fun _ => by simp [f.edgeMap_edgePoint, g.edgeMap_edgePoint], fun e =>
    Path.Homotopic.cast_map_comp (Hom.comp_vertexMap g.toHom f.toHom (Γ.tgt e)).symm
      (f.connecting_homotopic e) (g.connecting_homotopic e) _ _⟩

@[simp] theorem id_toHom : (BasedHom.id b).toHom = Hom.id X := (rfl)

@[simp] theorem comp_toHom (g : BasedHom b' b'') (f : BasedHom b b') :
    (g.comp f).toHom = g.toHom.comp f.toHom := (rfl)

/-- The identity is a left unit for composition of based morphisms. -/
@[simp] theorem id_comp (f : BasedHom b b') : (BasedHom.id b').comp f = f := by
  ext <;> simp

/-- The identity is a right unit for composition of based morphisms. -/
@[simp] theorem comp_id (f : BasedHom b b') : f.comp (BasedHom.id b) = f := by
  ext <;> simp

/-- Composition of based morphisms is associative. -/
theorem comp_assoc {W : GraphOfSpaces Γ} {b''' : W.Basing} (h : BasedHom b'' b''')
    (g : BasedHom b' b'') (f : BasedHom b b') : (h.comp g).comp f = h.comp (g.comp f) := by
  ext <;> simp

/-- The identity of a based graph of spaces induces the identity of its pre-graph of groups. -/
@[simp] theorem π₁GraphHom_id : (BasedHom.id b).π₁GraphHom = PreGraphOfGroups.Hom.id _ := by
  ext a g
  · rw [PreGraphOfGroups.Hom.id_vertexHom, MonoidHom.id_apply, π₁GraphHom_vertexHom]
    exact (mapOfEq_congr (f₂ := ContinuousMap.id _) (by simp) _ rfl g).trans (mapOfEq_id rfl g)
  · rw [PreGraphOfGroups.Hom.id_edgeHom, MonoidHom.id_apply, π₁GraphHom_edgeHom]
    exact (mapOfEq_congr (f₂ := ContinuousMap.id _) (by simp) _ rfl g).trans (mapOfEq_id rfl g)

/-- The morphism of pre-graphs of groups induced by a composite is the composite of the induced
morphisms. -/
@[simp] theorem π₁GraphHom_comp (g : BasedHom b' b'') (f : BasedHom b b') :
    (g.comp f).π₁GraphHom = g.π₁GraphHom.comp f.π₁GraphHom := by
  ext a p
  · rw [PreGraphOfGroups.Hom.comp_vertexHom, MonoidHom.comp_apply, π₁GraphHom_vertexHom,
      π₁GraphHom_vertexHom, π₁GraphHom_vertexHom]
    exact (mapOfEq_mapOfEq_eq_mapOfEq (by simp) _ _ _ p).symm
  · rw [PreGraphOfGroups.Hom.comp_edgeHom, MonoidHom.comp_apply, π₁GraphHom_edgeHom,
      π₁GraphHom_edgeHom, π₁GraphHom_edgeHom]
    exact (mapOfEq_mapOfEq_eq_mapOfEq (by simp) _ _ _ p).symm

end BasedHom

end TauCeti.GraphOfSpaces
