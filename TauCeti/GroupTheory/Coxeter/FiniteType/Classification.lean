/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.FiniteType.Exceptional
public import TauCeti.GroupTheory.Coxeter.FiniteType.PosDef
import TauCeti.GroupTheory.Coxeter.Geometric.Component
import TauCeti.GroupTheory.Coxeter.Geometric.Finite

/-!
# Classification of finite Coxeter systems

A connected positive definite diagram of finite rank has a unique valid finite type.
The uniqueness of the standard labelled diagrams is proved in
`TauCeti.FiniteCoxeterType.eq_of_valid_of_coxeterMatrix_eq`.

The component decomposition of the geometric form and the finiteness criterion
then classify arbitrary finite Coxeter systems (Davis, *The Geometry and Topology
of Coxeter Groups*, Theorems C.1.2 and 6.12.9).
-/

public section

open TauCeti

/-- **Classification of connected positive definite Coxeter matrices of finite rank**
(Davis, Theorem C.1.2). The type is unique, but the relabelling need not be. -/
theorem CoxeterMatrix.existsUnique_finiteCoxeterType {I : Type*} [Finite I] (M : CoxeterMatrix I)
    (hconn : M.graph.Connected) (hpos : M.geometricForm.toQuadraticMap.PosDef) :
    ∃! t : FiniteCoxeterType, t.Valid ∧
      ∃ e : I ≃ Fin t.rank, ∀ i j, M i j = t.coxeterMatrix (e i) (e j) := by
  obtain ⟨t, ht, e, he⟩ := M.exists_finiteCoxeterType hconn hpos
  refine ⟨t, ⟨ht, e, he⟩, ?_⟩
  rintro u ⟨hu, f, hf⟩
  refine FiniteCoxeterType.eq_of_valid_of_coxeterMatrix_eq hu ht (f.symm.trans e) fun i j ↦ ?_
  rw [Equiv.trans_apply, Equiv.trans_apply, ← he, hf, f.apply_symm_apply, f.apply_symm_apply]

/-- **Classification of finite Coxeter groups.** A Coxeter system is finite precisely
when its index type is finite and every connected component is a valid finite type
up to relabelling. -/
theorem CoxeterSystem.finite_iff_forall_connectedComponent {I W : Type*} [Group W]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W) :
    Finite W ↔ Finite I ∧ ∀ K : M.graph.ConnectedComponent,
      ∃ t : FiniteCoxeterType, t.Valid ∧
        ∃ e : K.supp ≃ Fin t.rank, ∀ i j : K.supp, M i j = t.coxeterMatrix (e i) (e j) := by
  rw [cs.finite_iff_geometricForm_posDef, M.geometricForm_posDef_iff_forall_connectedComponent]
  refine and_congr_right fun _ ↦ forall_congr' fun K ↦ ⟨fun hp ↦ ?_, ?_⟩
  · simpa only [CoxeterMatrix.restrict_apply] using
      ((M.restrict K.supp).existsUnique_finiteCoxeterType
        (M.connected_graph_restrict_supp K) hp).exists
  · rintro ⟨t, -, e, he⟩
    exact (M.restrict K.supp).geometricForm_posDef_of_eq
      (fun i j ↦ (M.restrict_apply K.supp i j).trans (he i j))
      t.geometricForm_posDef
