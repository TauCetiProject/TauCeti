/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.LowDimTopology.Plumbing.Neumann.HandleAbsorption
public import TauCeti.LowDimTopology.Plumbing.String

/-!
# Ordinary-import consumers of oriented handle extrusion

The genus-one vertex of Euler number −1 gains a free integer cokernel and one cycle,
while the string with weights −2, −3 gains a zero row and column. The first example's
homology free rank remains two. This contribution was aided by Muse Spark, Codex, and Claude.
-/

public section
namespace TauCeti.Examples.HandleExtrusion
open NeumannPlumbingGraph

/-- A single genus-one vertex with Euler number −1 and no darts or arrows. -/
@[expose, implicit_reducible]
def oneVertex : NeumannPlumbingGraph where
  graph := {
    V := Unit
    E := Empty
    src := Empty.elim
    rev := Empty.elim
    rev_rev e := e.elim
    rev_ne e := e.elim }
  fintypeV := inferInstanceAs (Fintype Unit)
  fintypeE := inferInstanceAs (Fintype Empty)
  decEqV := inferInstanceAs (DecidableEq Unit)
  genus _ := 1
  euler _ := -1
  sign e := e.elim
  sign_rev e := e.elim
  arrows _ := 0

/-- The original one-vertex intersection matrix is the scalar −1. -/
@[simp] theorem oneVertex_intersectionMatrix (v w : Unit) :
    oneVertex.intersectionMatrix v w = -1 := by
  rw [intersectionMatrix_apply]
  change (if v = w then (-1 : ℤ) else 0) + (∑ e : Empty, _) = -1
  simp

/-- Extrusion has diagonal entries −1, 0 and zero off-diagonal entries. -/
theorem oneVertex_extrudeHandle_matrix :
    (oneVertex.extrudeHandle ()).intersectionMatrix =
      Matrix.of (fun v w : Option Unit => if v = some () ∧ w = some () then -1 else 0) := by
  let : Unique oneVertex.graph.V := inferInstanceAs (Unique Unit)
  ext (v | v) (w | w)
  · simp [Matrix.of_apply]
  · simp [Matrix.of_apply]
  · simp [Matrix.of_apply]
  · have hv := Subsingleton.elim v ()
    have hw := Subsingleton.elim w ()
    subst v
    subst w
    simp [Matrix.of_apply]

/-- Its determinant vanishes. -/
theorem oneVertex_extrudeHandle_det :
    (oneVertex.extrudeHandle ()).intersectionMatrix.det = 0 :=
  det_intersectionMatrix_extrudeHandle oneVertex ()

/-- Multiplication by the original −1 matrix is onto. -/
theorem oneVertex_range : LinearMap.range oneVertex.intersectionMatrix.mulVecLin = ⊤ := by
  let : Unique oneVertex.graph.V := inferInstanceAs (Unique Unit)
  apply LinearMap.range_eq_top.mpr
  intro x
  refine ⟨-x, ?_⟩
  ext v
  simpa [Matrix.mulVec, dotProduct] using
    congrArg x (Subsingleton.elim (default : oneVertex.graph.V) v)

/-- The one-vertex cokernel is trivial. -/
theorem oneVertex_coker_finrank :
    Module.finrank ℤ ((Unit → ℤ) ⧸ LinearMap.range oneVertex.intersectionMatrix.mulVecLin) = 0 := by
  let : Subsingleton ((Unit → ℤ) ⧸ LinearMap.range oneVertex.intersectionMatrix.mulVecLin) :=
    Submodule.Quotient.subsingleton_iff.mpr oneVertex_range
  exact Module.finrank_zero_of_subsingleton

/-- The extruded one-vertex cokernel is an actual free integer line. -/
noncomputable def oneVertex_extrudeHandle_cokerEquiv :
    ((Option Unit → ℤ) ⧸ LinearMap.range
      (oneVertex.extrudeHandle ()).intersectionMatrix.mulVecLin) ≃ₗ[ℤ] ℤ := by
  letI : Subsingleton ((Unit → ℤ) ⧸ LinearMap.range oneVertex.intersectionMatrix.mulVecLin) :=
    Submodule.Quotient.subsingleton_iff.mpr oneVertex_range
  letI : Unique ((Unit → ℤ) ⧸ LinearMap.range oneVertex.intersectionMatrix.mulVecLin) :=
    uniqueOfSubsingleton 0
  exact (cokerExtrudeHandleEquiv oneVertex ()).trans LinearEquiv.uniqueProd

/-- No orientation of the original dart-free vertex has a binary cycle. -/
theorem oneVertex_cycle_finrank {O : Set oneVertex.graph.E} :
    Module.finrank (ZMod 2) (oneVertex.graph.cycleSpace O) = 0 := by
  let : Unique oneVertex.graph.V := inferInstanceAs (Unique Unit)
  let : IsEmpty oneVertex.graph.E := inferInstanceAs (IsEmpty Empty)
  have h := oneVertex.graph.finrank_cycleSpace_add_card (O := O)
  simpa using h

/-- Every orientation of the extrusion has precisely one binary cycle. -/
theorem oneVertex_extrudeHandle_cycle_finrank
    {O : Set (oneVertex.extrudeHandle ()).graph.E}
    (hO : (oneVertex.extrudeHandle ()).graph.IsOrientation O) :
    Module.finrank (ZMod 2) ((oneVertex.extrudeHandle ()).graph.cycleSpace O) = 1 := by
  have hEmpty : oneVertex.graph.IsOrientation ∅ := by
    rw [SerreGraph.isOrientation_iff]
    intro e
    exact e.elim
  rw [finrank_cycleSpace_extrudeHandle oneVertex () hO hEmpty,
    oneVertex_cycle_finrank, zero_add]

/-- The §5.3 free rank before extrusion is two. -/
theorem oneVertex_freeRank {O : Set oneVertex.graph.E} :
    (Module.finrank ℤ ((Unit → ℤ) ⧸
      LinearMap.range oneVertex.intersectionMatrix.mulVecLin) : ℤ) +
      Module.finrank (ZMod 2) (oneVertex.graph.cycleSpace O) +
      2 * ∑ v, oneVertex.genus v = 2 := by
  rw [oneVertex_coker_finrank, oneVertex_cycle_finrank]
  simp [oneVertex]

/-- The §5.3 free rank after extrusion is still two. -/
theorem oneVertex_extrudeHandle_freeRank
    {O : Set (oneVertex.extrudeHandle ()).graph.E}
    (hO : (oneVertex.extrudeHandle ()).graph.IsOrientation O) :
    (Module.finrank ℤ ((Option Unit → ℤ) ⧸
      LinearMap.range (oneVertex.extrudeHandle ()).intersectionMatrix.mulVecLin) : ℤ) +
      Module.finrank (ZMod 2) ((oneVertex.extrudeHandle ()).graph.cycleSpace O) +
      2 * ∑ v, (oneVertex.extrudeHandle ()).genus v = 2 := by
  have hr : Module.finrank ℤ ((Option Unit → ℤ) ⧸ LinearMap.range
      (oneVertex.extrudeHandle ()).intersectionMatrix.mulVecLin) = 1 := by
    simpa only [Module.finrank_self] using oneVertex_extrudeHandle_cokerEquiv.finrank_eq
  rw [hr, oneVertex_extrudeHandle_cycle_finrank hO]
  have hg := sum_genus_extrudeHandle oneVertex ()
  have hgOld : ∑ v, oneVertex.genus v = 1 := by simp [oneVertex]
  rw [hgOld] at hg
  push_cast
  omega

/-- The Neumann graph of the two-sphere string with weights −2 and −3. -/
@[expose, implicit_reducible]
def twoString : NeumannPlumbingGraph := ofPlumbingGraph (stringPlumbing [2, 3])

/-- The initial string vertex, with its actual native vertex type. -/
@[expose, implicit_reducible]
def twoStringVertex : twoString.graph.V := by
  with_unfolding_all exact (0 : Fin 2)

/-- Its extrusion is the original 2×2 string matrix plus a final zero row and column. -/
theorem twoString_extrudeHandle_matrix :
    Matrix.reindex (Equiv.optionEquivSumPUnit (Fin 2))
      (Equiv.optionEquivSumPUnit (Fin 2))
      (twoString.extrudeHandle twoStringVertex).intersectionMatrix =
      Matrix.fromBlocks !![-2, 1; 1, -3] 0 0 0 := by
  calc
    _ = Matrix.fromBlocks twoString.intersectionMatrix 0 0 0 := by
      with_unfolding_all
        exact intersectionMatrix_extrudeHandle twoString twoStringVertex
    _ = _ := by
      congr 1
      rw [show twoString.intersectionMatrix = (stringPlumbing [2, 3]).intersectionMatrix from
        intersectionMatrix_ofPlumbingGraph (stringPlumbing [2, 3])]
      ext v w
      rw [stringPlumbing_intersectionMatrix_apply]
      fin_cases v <;> fin_cases w <;> norm_num

/-- The three-vertex extruded string has determinant zero. -/
theorem twoString_extrudeHandle_det :
    (twoString.extrudeHandle twoStringVertex).intersectionMatrix.det = 0 :=
  det_intersectionMatrix_extrudeHandle twoString twoStringVertex
end TauCeti.Examples.HandleExtrusion
