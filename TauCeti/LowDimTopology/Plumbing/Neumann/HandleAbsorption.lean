/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.LowDimTopology.Plumbing.Neumann
public import TauCeti.Combinatorics.Graph.Serre.Cycle.FiniteBasis
public import TauCeti.LinearAlgebra.Quotient.Prod
public import TauCeti.LinearAlgebra.Dimension.Prod
public import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Oriented handle extrusion and the plumbing lattice

The inverse of Neumann's R5 joins a new zero vertex to an old vertex by two edges of
opposite signs and subtracts one from its integer genus decoration.

## References

* Némethi–Szilárd, Milnor fiber boundary of a non-isolated surface singularity,
  Lecture Notes in Mathematics 2037 (2012), §4.2.1, R5, and §4.2.2.

This contribution was aided by Muse Spark, Codex, and Claude.
-/

public section
namespace TauCeti.NeumannPlumbingGraph
universe u v
variable (Γ : NeumannPlumbingGraph.{u, v}) (i : Γ.graph.V)

/-- The graph of R5 extrusion: a new vertex and two edges joining it to the chosen vertex. -/
@[expose, implicit_reducible]
def extrudeHandleGraph : SerreGraph where
  V := Option Γ.graph.V
  E := Γ.graph.E ⊕ (Bool × Bool)
  src := Sum.elim (fun e => some (Γ.graph.src e)) (fun e => if e.2 then some i else none)
  rev := Sum.elim (fun e => .inl (Γ.graph.rev e)) (fun e => .inr (e.1, !e.2))
  rev_rev := by
    rintro (e | ⟨s, b⟩)
    · exact congrArg Sum.inl (Γ.graph.rev_rev e)
    · simp
  rev_ne := by
    rintro (e | ⟨s, b⟩)
    · exact fun h => Γ.graph.rev_ne e (Sum.inl.inj h)
    · cases b <;> simp

/-- Extrude an oriented handle, keeping the Euler decorations and original arrows. -/
@[expose, implicit_reducible]
def extrudeHandle : NeumannPlumbingGraph where
  graph := Γ.extrudeHandleGraph i
  fintypeV := inferInstanceAs (Fintype (Option Γ.graph.V))
  fintypeE := inferInstanceAs (Fintype (Γ.graph.E ⊕ (Bool × Bool)))
  decEqV := inferInstanceAs (DecidableEq (Option Γ.graph.V))
  genus := fun x => Option.elim x 0 (fun v => Γ.genus v - if v = i then 1 else 0)
  euler := fun x => Option.elim x 0 Γ.euler
  sign := Sum.elim Γ.sign (fun e => if e.1 then 1 else -1)
  sign_rev := by
    rintro (e | ⟨s, b⟩)
    · exact Γ.sign_rev e
    · rfl
  arrows := fun x => Option.elim x 0 Γ.arrows

/-- The new vertex has genus zero. -/
@[simp] theorem extrudeHandle_genus_none : (Γ.extrudeHandle i).genus none = 0 := rfl

/-- The old genus decorations lose one precisely at the chosen vertex. -/
@[simp] theorem extrudeHandle_genus_some (v : Γ.graph.V) :
    (Γ.extrudeHandle i).genus (some v) = Γ.genus v - if v = i then 1 else 0 := rfl

/-- The Euler number of the new vertex is zero. -/
@[simp] theorem extrudeHandle_euler_none : (Γ.extrudeHandle i).euler none = 0 := rfl

/-- Old Euler numbers are unchanged. -/
@[simp] theorem extrudeHandle_euler_some (v : Γ.graph.V) :
    (Γ.extrudeHandle i).euler (some v) = Γ.euler v := rfl

/-- The new vertex has no arrows. -/
@[simp] theorem extrudeHandle_arrows_none : (Γ.extrudeHandle i).arrows none = 0 := rfl

/-- Old arrow counts are unchanged. -/
@[simp] theorem extrudeHandle_arrows_some (v : Γ.graph.V) :
    (Γ.extrudeHandle i).arrows (some v) = Γ.arrows v := rfl

/-- Old darts retain their signs. -/
@[simp] theorem extrudeHandle_sign_inl (e : Γ.graph.E) :
    (Γ.extrudeHandle i).sign (.inl e) = Γ.sign e := rfl

/-- The first Boolean distinguishes the positive and negative new edges. -/
@[simp] theorem extrudeHandle_sign_inr (s b : Bool) :
    (Γ.extrudeHandle i).sign (.inr (s, b)) = if s then 1 else -1 := rfl

/-- Old darts start at their included old vertices. -/
@[simp] theorem extrudeHandle_src_inl (e : Γ.graph.E) :
    (Γ.extrudeHandle i).graph.src (.inl e) = some (Γ.graph.src e) := rfl

/-- A forward new dart starts at the chosen vertex. -/
@[simp] theorem extrudeHandle_src_inr_true (s : Bool) :
    (Γ.extrudeHandle i).graph.src (.inr (s, true)) = some i := rfl

/-- A reverse new dart starts at the new vertex. -/
@[simp] theorem extrudeHandle_src_inr_false (s : Bool) :
    (Γ.extrudeHandle i).graph.src (.inr (s, false)) = none := rfl

/-- Old darts end at their included old vertices. -/
@[simp] theorem extrudeHandle_tgt_inl (e : Γ.graph.E) :
    (Γ.extrudeHandle i).graph.tgt (.inl e) = some (Γ.graph.tgt e) := rfl

/-- A forward new dart ends at the new vertex. -/
@[simp] theorem extrudeHandle_tgt_inr_true (s : Bool) :
    (Γ.extrudeHandle i).graph.tgt (.inr (s, true)) = none := rfl

/-- A reverse new dart ends at the chosen vertex. -/
@[simp] theorem extrudeHandle_tgt_inr_false (s : Bool) :
    (Γ.extrudeHandle i).graph.tgt (.inr (s, false)) = some i := rfl

/-- Extrusion keeps every old intersection-matrix entry, including loop contributions. -/
@[simp] theorem intersectionMatrix_extrudeHandle_some_some (v w : Γ.graph.V) :
    (Γ.extrudeHandle i).intersectionMatrix (some v) (some w) = Γ.intersectionMatrix v w := by
  with_unfolding_all
    classical
    rw [intersectionMatrix_apply, intersectionMatrix_apply]
    simp only [Finset.sum_filter]
    change (if (some v : Option Γ.graph.V) = some w then Γ.euler v else 0) +
      (∑ e : Γ.graph.E ⊕ (Bool × Bool), _) = _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Option.some.injEq, extrudeHandle_src_inl, extrudeHandle_tgt_inl,
      extrudeHandle_sign_inl, Fintype.univ_bool, extrudeHandle_sign_inr,
      Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
      extrudeHandle_src_inr_true, extrudeHandle_tgt_inr_true, reduceCtorEq, and_false,
      ↓reduceIte, Finset.sum_singleton, extrudeHandle_src_inr_false,
      extrudeHandle_tgt_inr_false, false_and, add_zero, Finset.sum_const_zero, add_right_inj]
    apply Finset.sum_congr rfl
    intro e _he
    have h : ((some (Γ.graph.src e) : Option Γ.graph.V) = some v ∧
        (some (Γ.graph.tgt e) : Option Γ.graph.V) = some w) ↔
        (Γ.graph.src e = v ∧ Γ.graph.tgt e = w) :=
      ⟨fun h => ⟨Option.some.inj h.1, Option.some.inj h.2⟩,
        fun h => ⟨congrArg some h.1, congrArg some h.2⟩⟩
    exact ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

/-- The new row of the intersection matrix is zero. -/
@[simp] theorem intersectionMatrix_extrudeHandle_none (v : Option Γ.graph.V) :
    (Γ.extrudeHandle i).intersectionMatrix none v = 0 := by
  with_unfolding_all
    classical
    rw [intersectionMatrix_apply]
    simp only [Finset.sum_filter]
    change (if none = v then (0 : ℤ) else 0) +
      (∑ e : Γ.graph.E ⊕ (Bool × Bool), _) = _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    cases v <;> simp

/-- The new column of the intersection matrix is zero. -/
@[simp] theorem intersectionMatrix_extrudeHandle_none_right (v : Option Γ.graph.V) :
    (Γ.extrudeHandle i).intersectionMatrix v none = 0 := by
  with_unfolding_all
    rw [← (Γ.extrudeHandle i).intersectionMatrix_isSymm.apply]
    exact intersectionMatrix_extrudeHandle_none Γ i v

/-- The zero row introduced by handle extrusion makes the determinant vanish. -/
theorem det_intersectionMatrix_extrudeHandle :
    (Γ.extrudeHandle i).intersectionMatrix.det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero none (intersectionMatrix_extrudeHandle_none Γ i)

/-- The integer genus sum loses exactly one, with no positivity assumption. -/
theorem sum_genus_extrudeHandle :
    ∑ v, (Γ.extrudeHandle i).genus v + 1 = ∑ v, Γ.genus v := by
  classical
  change (∑ v : Option Γ.graph.V,
    Option.elim v 0 (fun v => Γ.genus v - if v = i then 1 else 0)) + 1 = _
  rw [Fintype.sum_option]
  simp [Finset.sum_sub_distrib]

/-- Reindexing the new vertex to the final scalar block gives the old matrix and a zero block. -/
theorem intersectionMatrix_extrudeHandle :
    Matrix.reindex (Equiv.optionEquivSumPUnit Γ.graph.V)
      (Equiv.optionEquivSumPUnit Γ.graph.V) (Γ.extrudeHandle i).intersectionMatrix =
      Matrix.fromBlocks Γ.intersectionMatrix 0 0 0 := by
  ext (v | ⟨⟩) (w | ⟨⟩) <;>
    simp [Matrix.reindex_apply, Matrix.fromBlocks]

/-- Matrix multiplication on the old coordinates is unchanged. -/
@[simp] theorem mulVec_intersectionMatrix_extrudeHandle_some (x : Option Γ.graph.V → ℤ)
    (v : Γ.graph.V) :
    (Γ.extrudeHandle i).intersectionMatrix.mulVec x (some v) =
      Γ.intersectionMatrix.mulVec (fun w => x (some w)) v := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  change (∑ w : Option Γ.graph.V, (Γ.extrudeHandle i).intersectionMatrix (some v) w * x w) = _
  rw [Fintype.sum_option]
  simp

/-- Matrix multiplication has zero new coordinate. -/
@[simp] theorem mulVec_intersectionMatrix_extrudeHandle_none (x : Option Γ.graph.V → ℤ) :
    (Γ.extrudeHandle i).intersectionMatrix.mulVec x none = 0 := by
  classical
  simp [Matrix.mulVec, dotProduct]

/-- Split the old coordinates from the new vertex coordinate. -/
@[expose, implicit_reducible]
def extrudeHandleCoordinates : (Option Γ.graph.V → ℤ) ≃ₗ[ℤ] (Γ.graph.V → ℤ) × ℤ :=
  (LinearEquiv.piOptionEquivProd ℤ).trans (LinearEquiv.prodComm ℤ _ _)

/-- The new intersection-map range becomes the old range times the zero submodule. -/
theorem map_range_extrudeHandle :
    (LinearMap.range (Γ.extrudeHandle i).intersectionMatrix.mulVecLin).map
      Γ.extrudeHandleCoordinates.toLinearMap =
      (LinearMap.range Γ.intersectionMatrix.mulVecLin).prod ⊥ := by
  classical
  ext x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    constructor
    · exact ⟨fun v => z (some v), funext fun v =>
        (mulVec_intersectionMatrix_extrudeHandle_some Γ i z v).symm⟩
    · exact mulVec_intersectionMatrix_extrudeHandle_none Γ i z
  · rintro ⟨⟨z, hz⟩, ht⟩
    have hzero : x.2 = 0 := ht
    refine ⟨(Γ.extrudeHandle i).intersectionMatrix.mulVec
      ((Γ.extrudeHandleCoordinates).symm (z, 0)), ⟨_, rfl⟩, ?_⟩
    apply Prod.ext
    · exact (funext fun v => mulVec_intersectionMatrix_extrudeHandle_some Γ i
        ((Γ.extrudeHandleCoordinates).symm (z, 0)) v).trans hz
    · exact (mulVec_intersectionMatrix_extrudeHandle_none Γ i _).trans hzero.symm

/-- Extrusion adjoins one free integer summand to the intersection-matrix cokernel. -/
noncomputable def cokerExtrudeHandleEquiv :
    ((Option Γ.graph.V → ℤ) ⧸
      LinearMap.range (Γ.extrudeHandle i).intersectionMatrix.mulVecLin) ≃ₗ[ℤ]
      ((Γ.graph.V → ℤ) ⧸ LinearMap.range Γ.intersectionMatrix.mulVecLin) × ℤ :=
  (Submodule.Quotient.equiv _ _ Γ.extrudeHandleCoordinates
    (map_range_extrudeHandle Γ i)).trans <|
    (Submodule.quotientProdEquiv _ ⊥).trans <|
      LinearEquiv.prodCongr (LinearEquiv.refl ℤ _) (Submodule.quotEquivOfEqBot ⊥ rfl)

/-- The new scalar summand raises the integer cokernel finrank by one, including torsion cases. -/
theorem finrank_coker_extrudeHandle :
    Module.finrank ℤ ((Option Γ.graph.V → ℤ) ⧸
      LinearMap.range (Γ.extrudeHandle i).intersectionMatrix.mulVecLin) =
      Module.finrank ℤ ((Γ.graph.V → ℤ) ⧸
        LinearMap.range Γ.intersectionMatrix.mulVecLin) + 1 := by
  exact (cokerExtrudeHandleEquiv Γ i).finrank_eq.trans (by
    simp only [Module.finrank, Module.rank_prod_ring_of_hasRankNullity]
    rw [Cardinal.toNat_add (by simp) (by simp)]
    simp)

/-- Extrusion includes the old graph without changing any original dart. -/
@[expose, implicit_reducible]
def extrudeHandleInclusion : Γ.graph.Hom (Γ.extrudeHandle i).graph where
  mapV := some
  mapE := Sum.inl
  map_src _ := rfl
  map_rev _ := rfl

/-- Reversal preserves the included old darts. -/
@[simp] theorem extrudeHandle_rev_inl (e : Γ.graph.E) :
    (Γ.extrudeHandle i).graph.rev (.inl e) = .inl (Γ.graph.rev e) := rfl

/-- Reversal exchanges the two darts of each new geometric edge. -/
@[simp] theorem extrudeHandle_rev_inr (s b : Bool) :
    (Γ.extrudeHandle i).graph.rev (.inr (s, b)) = .inr (s, !b) := rfl

/-- The two new geometric edges are indexed by their signs, separately from the old edges. -/
def extrudeHandleGeomEdgeEquiv :
    (Γ.extrudeHandle i).graph.GeomEdge ≃ Γ.graph.GeomEdge ⊕ Bool := by
  let f : (Γ.extrudeHandle i).graph.GeomEdge → Γ.graph.GeomEdge ⊕ Bool :=
    SerreGraph.GeomEdge.lift _
      (Sum.elim (fun e => .inl (Γ.graph.toGeomEdge e)) (fun e => .inr e.1)) (by
        rintro (e | ⟨s, _b⟩) <;> simp)
  let g : Γ.graph.GeomEdge ⊕ Bool → (Γ.extrudeHandle i).graph.GeomEdge :=
    Sum.elim (SerreGraph.GeomEdge.lift Γ.graph
      (fun e => (Γ.extrudeHandle i).graph.toGeomEdge (.inl e))
      (fun e => (Γ.extrudeHandle i).graph.toGeomEdge_rev (.inl e)))
      (fun s => (Γ.extrudeHandle i).graph.toGeomEdge (.inr (s, true)))
  have hfOld (e : Γ.graph.E) : f ((Γ.extrudeHandle i).graph.toGeomEdge (.inl e)) =
      .inl (Γ.graph.toGeomEdge e) := SerreGraph.GeomEdge.lift_toGeomEdge ..
  have hfNew (s b : Bool) : f ((Γ.extrudeHandle i).graph.toGeomEdge (.inr (s, b))) =
      .inr s := SerreGraph.GeomEdge.lift_toGeomEdge ..
  have hgOld (e : Γ.graph.E) : g (.inl (Γ.graph.toGeomEdge e)) =
      (Γ.extrudeHandle i).graph.toGeomEdge (.inl e) :=
    SerreGraph.GeomEdge.lift_toGeomEdge ..
  refine ⟨f, g, ?_, ?_⟩
  · intro q
    obtain ⟨e | ⟨s, b⟩, rfl⟩ := (Γ.extrudeHandle i).graph.toGeomEdge_surjective q
    · rw [hfOld, hgOld]
    · rw [hfNew]
      cases b
      · exact ((Γ.extrudeHandle i).graph.toGeomEdge_rev (.inr (s, false)))
      · rfl
  · rintro (q | s)
    · obtain ⟨e, rfl⟩ := Γ.graph.toGeomEdge_surjective q
      rw [hgOld, hfOld]
    · exact hfNew s true

/-- Extrusion adds precisely two geometric edges. -/
theorem card_geomEdge_extrudeHandle :
    Nat.card (Γ.extrudeHandle i).graph.GeomEdge = Nat.card Γ.graph.GeomEdge + 2 := by
  rw [Nat.card_congr (extrudeHandleGeomEdgeEquiv Γ i), Nat.card_sum]
  simp [Nat.card_eq_fintype_card]

/-- Collapse the new vertex to the vertex where the handle was extruded. -/
@[expose, implicit_reducible]
def extrudeHandleCollapse (v : Option Γ.graph.V) : Γ.graph.V := Option.elim v i id

/-- Collapsing the new vertex sends graph paths to paths, allowing length-zero images. -/
theorem nonempty_path_extrudeHandle_collapse {a b : Option Γ.graph.V}
    (p : (Γ.extrudeHandle i).graph.Path a b) :
    Nonempty (Γ.graph.Path (Γ.extrudeHandleCollapse i a) (Γ.extrudeHandleCollapse i b)) := by
  apply SerreGraph.nonempty_path_of_path (Γ.extrudeHandleCollapse i) _ p
  rintro (e | ⟨s, b⟩)
  · exact ⟨(Γ.graph.dart e).toPath⟩
  · cases b <;> exact ⟨.nil⟩

/-- Collapsing the new vertex and including the old ones give inverse component maps. -/
def extrudeHandleComponentEquiv {O : Set (Γ.extrudeHandle i).graph.E}
    (hO : ∀ e, e ∈ O ∨ (Γ.extrudeHandle i).graph.rev e ∈ O) {O' : Set Γ.graph.E}
    (hO' : ∀ e, e ∈ O' ∨ Γ.graph.rev e ∈ O') :
    ((Γ.extrudeHandle i).graph.supportGraph O).ConnectedComponent ≃
      (Γ.graph.supportGraph O').ConnectedComponent where
  toFun := Quot.map (Γ.extrudeHandleCollapse i) (by
    intro a b hab
    have hp := (SerreGraph.reachable_supportGraph_iff_nonempty_path
      (Γ := (Γ.extrudeHandle i).graph) hO).mp hab
    exact (SerreGraph.reachable_supportGraph_iff_nonempty_path (Γ := Γ.graph) hO').mpr
      (hp.elim fun p => nonempty_path_extrudeHandle_collapse Γ i p))
  invFun := Quot.map some (by
    intro a b hab
    have hp := (SerreGraph.reachable_supportGraph_iff_nonempty_path (Γ := Γ.graph) hO').mp hab
    exact (SerreGraph.reachable_supportGraph_iff_nonempty_path
      (Γ := (Γ.extrudeHandle i).graph) hO).mpr
      (hp.elim fun p => ⟨(Γ.extrudeHandleInclusion i).toPrefunctor.mapPath p⟩))
  left_inv q := Quot.induction_on q fun v => by
    cases v with
    | some v => rfl
    | none =>
      apply Quot.sound
      apply (SerreGraph.reachable_supportGraph_iff_nonempty_path
        (Γ := (Γ.extrudeHandle i).graph) hO).mpr
      exact ⟨((Γ.extrudeHandle i).graph.dart (.inr (false, true))).toPath⟩
  right_inv q := Quot.induction_on q fun _ => rfl

/-- Every choice of orientations gains one binary cycle dimension under extrusion. -/
theorem finrank_cycleSpace_extrudeHandle {O : Set (Γ.extrudeHandle i).graph.E}
    (hO : (Γ.extrudeHandle i).graph.IsOrientation O) {O' : Set Γ.graph.E}
    (hO' : Γ.graph.IsOrientation O') :
    Module.finrank (ZMod 2) ((Γ.extrudeHandle i).graph.cycleSpace O) =
      Module.finrank (ZMod 2) (Γ.graph.cycleSpace O') + 1 := by
  classical
  have hv : Nat.card (Γ.extrudeHandle i).graph.V = Nat.card Γ.graph.V + 1 := by
    change Nat.card (Option Γ.graph.V) = _
    simp [Nat.card_eq_fintype_card]
  have he : Nat.card O = Nat.card O' + 2 := by
    rw [Nat.card_congr (Equiv.ofBijective _ hO.bijective_toGeomEdge),
      card_geomEdge_extrudeHandle, Nat.card_congr (Equiv.ofBijective _
        hO'.bijective_toGeomEdge)]
  have hc := Nat.card_congr (extrudeHandleComponentEquiv Γ i hO.mem_or_rev_mem hO'.mem_or_rev_mem)
  have hn := (Γ.extrudeHandle i).graph.finrank_cycleSpace_add_card (O := O)
  have ho := Γ.graph.finrank_cycleSpace_add_card (O := O')
  omega
end TauCeti.NeumannPlumbingGraph
