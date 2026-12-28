/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Rigidity.Matroid
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Regression examples: small generic rigidity matroids

* In the plane the three edges of a triangle are independent, while the complete graph on four
  vertices has rank `5 = 2 * 4 - 3`, so its six edges are dependent.
* On the line the four edges of a 4-cycle have rank `3`.
* On the line the edge `01` is independent, but its row vanishes at a placement with `p 0 = p 1`:
  the description of the independent sets by forests needs distinct points.
-/

public section

open Matrix Matroid Set SimpleGraph

namespace TauCeti.Examples.RigidityMatroid

/-! ### The complete graph on four vertices in the plane -/

/-- The five edges `01`, `02`, `12`, `13`, `23` of the complete graph on four vertices. -/
def fiveEdges : Fin 5 → (⊤ : SimpleGraph (Fin 4)).edgeSet :=
  ![⟨s(0, 1), by simp⟩, ⟨s(0, 2), by simp⟩, ⟨s(1, 2), by simp⟩, ⟨s(1, 3), by simp⟩,
    ⟨s(2, 3), by simp⟩]

/-- The points `(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 2)` of the plane. -/
noncomputable def fourPoints : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[0, 1], !₂[1, 2]]

/-- The rows of the five edges are linearly independent at the four points. -/
theorem linearIndependent_fiveEdges : LinearIndependent ℝ fun i ↦
    ((⊤ : SimpleGraph (Fin 4)).rigidityMatrix fourPoints).row (fiveEdges i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h (w : Fin 4) (k : Fin 2) := congrFun hg (w, k)
  -- The columns of the vertex `3` involve the last two edges, those of `0` the first two.
  have h4 : g 4 = 0 := by
    simpa [Fin.sum_univ_five, fiveEdges, fourPoints] using h 3 0
  have h3 : g 3 = 0 := by
    simpa [Fin.sum_univ_five, fiveEdges, fourPoints, h4] using h 3 1
  have h0 : g 0 = 0 := by
    simpa [Fin.sum_univ_five, fiveEdges, fourPoints] using h 0 0
  have h1 : g 1 = 0 := by
    simpa [Fin.sum_univ_five, fiveEdges, fourPoints] using h 0 1
  have h2 : g 2 = 0 := by
    simpa [Fin.sum_univ_five, fiveEdges, fourPoints, h0, h3] using h 1 0
  intro i
  fin_cases i <;> assumption

/-- Two infinitesimal translations and an infinitesimal rotation are linearly independent elements
of the kernel of the rigidity matrix, so its rank is at most `8 - 3`. -/
theorem rank_rigidityMatrix_le {p : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hp : IsGenericPlacement p) : ((⊤ : SimpleGraph (Fin 4)).rigidityMatrix p).rank ≤ 5 := by
  let q : Fin 3 → Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![fun _ ↦ !₂[1, 0], fun _ ↦ !₂[0, 1], fun v ↦ !₂[-p v 1, p v 0]]
  have hq (i : Fin 3) : (fun wk : Fin 4 × Fin 2 ↦ q i wk.1 wk.2) ∈
      LinearMap.ker ((⊤ : SimpleGraph (Fin 4)).rigidityMatrix p).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, rigidityMatrix_mulVec_eq_zero_iff]
    intro u v _
    fin_cases i
    · simp [q]
    · simp [q]
    · simp only [q, Fin.reduceFinMk, cons_val, cons_val_zero, cons_val_one, cons_val_fin_one,
        PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
      ring
  have hli : LinearIndependent ℝ fun i ↦ (⟨_, hq i⟩ : LinearMap.ker
      ((⊤ : SimpleGraph (Fin 4)).rigidityMatrix p).mulVecLin) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h (w : Fin 4) (k : Fin 2) := congrFun (congrArg Subtype.val hg) (w, k)
    have h0 : g 0 = g 2 * p 0 1 := by
      simpa [Fin.sum_univ_three, q, add_neg_eq_zero] using h 0 0
    have h1 : g 0 = g 2 * p 1 1 := by
      simpa [Fin.sum_univ_three, q, add_neg_eq_zero] using h 1 0
    have h1' : g 1 + g 2 * p 0 0 = 0 := by simpa [Fin.sum_univ_three, q] using h 0 1
    -- The points `0` and `1` have different ordinates, so there is no rotation.
    have h2 : g 2 = 0 := (mul_eq_mul_left_iff.1 (h0.symm.trans h1)).resolve_left
      (hp.apply_ne_apply (by decide) 1)
    intro i
    fin_cases i
    · simpa [h2] using h0
    · simpa [h2] using h1'
    · exact h2
  have hker := hli.fintype_card_le_finrank
  rw [Matrix.finrank_ker_mulVecLin] at hker
  simp only [Fintype.card_fin, Fintype.card_prod, Nat.reduceMul] at hker
  omega

/-- In the plane the five edges of the complete graph other than `03` are independent. -/
theorem indep_range_fiveEdges : ((⊤ : SimpleGraph (Fin 4)).rigidityMatroid 2).Indep
    (range fun i ↦ (fiveEdges i : Sym2 (Fin 4))) := by
  refine rigidityMatroid_indep_iff.2
    ⟨range_subset_iff.2 fun i ↦ (fiveEdges i).property, fourPoints, ?_⟩
  have h : ((↑) ⁻¹' range fun i ↦ (fiveEdges i : Sym2 (Fin 4)) :
      Set (⊤ : SimpleGraph (Fin 4)).edgeSet) = fiveEdges '' univ := by
    ext e
    simp [Subtype.ext_iff]
  rw [h]
  exact LinearIndepOn.image_of_comp fiveEdges _
    (linearIndepOn_univ_iff.2 linearIndependent_fiveEdges)

-- In particular the triangle on `0`, `1`, `2` is independent.
example : ((⊤ : SimpleGraph (Fin 4)).rigidityMatroid 2).Indep {s(0, 1), s(0, 2), s(1, 2)} := by
  refine indep_range_fiveEdges.subset ?_
  rintro _ (rfl | rfl | rfl)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

-- The complete graph on four vertices has rank `5 = 2 * 4 - 3` in the plane.
example : ((⊤ : SimpleGraph (Fin 4)).rigidityMatroid 2).eRank = 5 := by
  obtain ⟨p, hp⟩ := exists_isGenericPlacement (Fin 4) 2
  refine le_antisymm ?_ ?_
  · rw [← eRk_ground, rigidityMatroid_ground, ← Subtype.range_coe (s := edgeSet _), ← image_univ,
      hp.eRk_rigidityMatroid_image]
    exact_mod_cast (Matrix.rank_submatrix_le_of_finite_width _ _ _).trans
      (rank_rigidityMatrix_le hp)
  · have hinj : Function.Injective fun i ↦ (fiveEdges i : Sym2 (Fin 4)) := by decide
    have h := indep_range_fiveEdges.encard_le_eRank
    rwa [← image_univ, hinj.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin] at h

/-! ### Dimension one -/

-- On the line the four edges of a 4-cycle have rank `3`, being connected on four vertices.
example : ((cycleGraph 4).rigidityMatroid 1).eRank = 3 := by
  have h := (cycleGraph 4).isGraphicMatroid_cycleMatroid.eRk_add_numComponents subset_rfl
  have hcomp : numComponents (cycleGraph 4).edgeSet = 1 := by
    rw [numComponents_def, fromEdgeSet_edgeSet, Nat.card_eq_one_iff_unique]
    have hc : (cycleGraph 4).Connected := connected_cycleGraph_add_one
    exact ⟨hc.preconnected.subsingleton_connectedComponent,
      hc.nonempty.map (connectedComponentMk _)⟩
  rw [hcomp, Nat.card_fin, ← cycleMatroid_ground, eRk_ground] at h
  rw [rigidityMatroid_one]
  exact ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top 1) (h.trans (by norm_num))

-- The edge `01` of the path `0 - 1 - 2` is independent on the line, but its row is zero at the
-- placement `0, 0, 1`, whose points are not distinct.
example : ((pathGraph 3).rigidityMatroid 1).Indep {s(0, 1)} :=
  indep_singleton.2 (isNonloop_of_loopless (by simp [pathGraph_adj]))

example : (pathGraph 3).rigidityMatrix ![!₂[(0 : ℝ)], !₂[0], !₂[1]]
    ⟨s(0, 1), by simp [pathGraph_adj]⟩ = 0 := by
  ext ⟨w, k⟩
  simp

end TauCeti.Examples.RigidityMatroid
