/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.IncMatrix.Oriented
public import TauCeti.InformationTheory.Coding.Elementary.SingleParityCheck
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Combinatorics.Graph.Serre.Cycle.Basic

/-!
# Image of the oriented incidence matrix

For a connected graph the image consists of the vertex functions with coordinate sum zero.
For an arbitrary finite graph, the image admits a linear retraction, so every functional
vanishing on the incidence kernel is in the image of the dual incidence map.
-/

public section

open Matrix TauCeti LinearMap

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)
  (O : DoubledQuiver.Orientation G) [Fintype O.carrier] (R : Type*) [CommRing R]

private theorem single_sub_single_mem_range_mulVecLin_orientedIncMatrix
    {v q : V} (hv : G.Reachable v q) :
    Pi.single v (1 : R) - Pi.single q 1 ∈ range (G.orientedIncMatrix O R).mulVecLin := by
  have hr : (G.toSerreGraph.supportGraph O.carrier).Reachable v q := by
    rw [O.supportGraph_toSerreGraph]
    exact hv
  obtain ⟨c, hc⟩ := TauCeti.SerreGraph.single_sub_single_mem_range_incidenceBoundary (R := R) hr
  refine ⟨Finsupp.equivFunOnFinite c, ?_⟩
  rw [Matrix.mulVecLin_apply, ← neg_neg (G.orientedIncMatrix O R *ᵥ _),
    ← incidenceBoundary_eq_neg_mulVec, Equiv.symm_apply_apply, hc]
  simp only [FunLike.coe_sub, Finsupp.coe_single, neg_sub]

/-- For a connected graph, the image of the oriented incidence matrix is the submodule of vertex
functions whose coordinate sum is zero. -/
theorem range_mulVecLin_orientedIncMatrix_eq_singleParityCheckCode [Fintype V]
    (hG : G.Connected) :
    range (G.orientedIncMatrix O R).mulVecLin = singleParityCheckCode R V := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    rw [mem_singleParityCheckCode, Matrix.mulVecLin_apply, ← one_dotProduct,
      dotProduct_mulVec, ← mulVec_transpose, transpose_orientedIncMatrix_mulVec_one,
      zero_dotProduct]
  · intro f hf
    obtain ⟨q⟩ := hG.nonempty
    rw [mem_singleParityCheckCode] at hf
    have hsum : ∑ v, f v • (Pi.single v 1 - Pi.single q 1) = f := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hf, zero_smul, sub_zero]
      simpa using (Pi.basisFun R V).sum_repr f
    rw [← hsum]
    exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _
      (G.single_sub_single_mem_range_mulVecLin_orientedIncMatrix O R (hG.preconnected v q))

/-- The image of the dual oriented incidence map consists of the functionals vanishing on
the kernel of the incidence map. -/
theorem range_dualMap_mulVecLin_orientedIncMatrix [Finite V] :
    range (G.orientedIncMatrix O R).mulVecLin.dualMap =
      (ker (G.orientedIncMatrix O R).mulVecLin).dualAnnihilator := by
  classical
  let := Fintype.ofFinite V
  let B := (G.orientedIncMatrix O R).mulVecLin
  apply range_dualMap_eq_dualAnnihilator_ker_of_subtype_range_surjective
  -- Send each vertex basis vector to its difference with a representative of its component.
  have hrep (c : G.ConnectedComponent) : ∃ v, G.connectedComponentMk v = c :=
    c.ind fun v ↦ ⟨v, rfl⟩
  choose q hq using hrep
  let d (v : V) : range B :=
    ⟨Pi.single v 1 - Pi.single (q (G.connectedComponentMk v)) 1,
      G.single_sub_single_mem_range_mulVecLin_orientedIncMatrix O R
        (ConnectedComponent.eq.mp (hq (G.connectedComponentMk v)).symm)⟩
  let p : (V → R) →ₗ[R] range B := (Pi.basisFun R V).constr R d
  have hsingle (v : V) : p (Pi.single v 1) = d v := by
    simp [p]
  have hcomp : ((range B).subtype.comp p).comp B = B := by
    apply (Pi.basisFun R O.carrier).ext
    intro e
    have hcol : B (Pi.single e 1) = Pi.single e.val.fst 1 - Pi.single e.val.snd 1 := by
      ext v
      simp only [B, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
        orientedIncMatrix_apply, Pi.sub_apply, Pi.single_apply, eq_comm]
    have he := ConnectedComponent.sound e.val.adj.reachable
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, hcol, map_sub, hsingle,
      Submodule.subtype_apply, d]
    rw [he, sub_sub_sub_cancel_right]
  intro f
  refine ⟨f.comp p, ?_⟩
  change (range B).subtype.dualMap (f.comp p) = f
  ext z
  obtain ⟨x, hx⟩ := z.property
  change B x = (z : V → R) at hx
  have hp : p (B x) = z := by
    apply Subtype.ext
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, hx] using
      LinearMap.congr_fun hcomp x
  simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, Submodule.subtype_apply, ← hx, hp]

end SimpleGraph
