/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

/-!
# Subsets of `GL m ℝ` cut out by polynomial equations

A subset of `GL m ℝ` cut out by polynomial equations in the matrix entries is closed
(`Matrix.GeneralLinearGroup.isClosed_of_forall_eval_eq_zero`) and has finitely many connected
components (`Matrix.GeneralLinearGroup.finite_connectedComponents_of_forall_eval_eq_zero`). The
family of equations may be infinite, since finitely many of them generate the same ideal. The subset
is then the continuous image of the semialgebraic set of the entry vectors that satisfy the
equations and have nonzero determinant, and a semialgebraic set has finitely many connected
components.

The group `{g | gᵀ A g = A}` of isometries of a real bilinear form is cut out by polynomial
equations (`Matrix.exists_mvPolynomial_forall_mem_unitaryGroupOf_iff`), so it has finitely many
connected components (`Matrix.finite_connectedComponents_unitaryGroupOf`).
-/

public section

noncomputable section

open TauCeti

namespace Matrix.GeneralLinearGroup

variable {m : Type*} [Fintype m] [DecidableEq m] {S : Set (GL m ℝ)} {ι : Type*}
  (p : ι → MvPolynomial (m × m) ℝ)
  (h : ∀ g : GL m ℝ, g ∈ S ↔
    ∀ i, MvPolynomial.eval (fun x ↦ (g : Matrix m m ℝ) x.1 x.2) (p i) = 0)

include h

/-- A subset of `GL m ℝ` cut out by polynomial equations in the matrix entries is closed. -/
theorem isClosed_of_forall_eval_eq_zero : IsClosed S := by
  have hS : S =
      ⋂ i, {g : GL m ℝ | MvPolynomial.eval (fun x ↦ (g : Matrix m m ℝ) x.1 x.2) (p i) = 0} := by
    ext g
    simp [h g]
  rw [hS]
  refine isClosed_iInter fun i ↦ isClosed_eq ((p i).continuous_eval.comp ?_) continuous_const
  exact continuous_pi fun x ↦ Units.continuous_val.matrix_elem x.1 x.2

/-- **A subset of `GL m ℝ` cut out by polynomial equations in the matrix entries has finitely many
connected components.** The family of equations may be infinite. -/
theorem finite_connectedComponents_of_forall_eval_eq_zero :
    Finite (ConnectedComponents S) := by
  let T : Set (m × m → ℝ) := (⋂ i, {x | MvPolynomial.eval x (p i) = 0}) ∩
    {x | MvPolynomial.eval x (mvPolynomialX m m ℝ).det ≠ 0}
  have hT : IsSemialgebraic T :=
    (isSemialgebraic_iInter_eval_eq_zero p).inter (isSemialgebraic_eval_ne_zero _)
  have := finite_connectedComponents_iff_finite_image_connectedComponentIn.2
    hT.finite_image_connectedComponentIn
  let f (x : T) : S := ⟨mkOfDetNeZero (Matrix.of fun i j ↦ x.val (i, j))
    ((eval_det_mvPolynomialX m ℝ _).symm.trans_ne x.property.2),
    (h _).2 (Set.mem_iInter.1 x.property.1)⟩
  have hf : Continuous f := by
    -- An operator norm makes `GL m ℝ` an open subset of the matrices.
    open scoped Matrix.Norms.Operator in
    refine Continuous.subtype_mk (Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2 ?_) _
    refine continuous_matrix fun i j ↦ ?_
    simp only [Function.comp_apply, val_mkOfDetNeZero, Matrix.of_apply]
    exact (_root_.continuous_apply (i, j)).comp continuous_subtypeVal
  have hsurj : Function.Surjective f := fun ⟨g, hg⟩ ↦ by
    have hx : (fun x : m × m ↦ (g : Matrix m m ℝ) x.1 x.2) ∈ T := by
      refine ⟨Set.mem_iInter.2 ((h g).1 hg), ?_⟩
      rw [Set.mem_ofPred_eq, eval_det_mvPolynomialX]
      exact g.det_ne_zero
    exact ⟨⟨_, hx⟩, Subtype.ext (GeneralLinearGroup.ext fun _ _ ↦ by simp [f])⟩
  exact hf.finite_connectedComponents_of_surjective hsurj

end Matrix.GeneralLinearGroup

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The group `{g | gᵀ A g = A}` of isometries of a real bilinear form is cut out in `GL m ℝ` by
polynomial equations in the matrix entries, one for each entry of `gᵀ A g - A`. -/
theorem exists_mvPolynomial_forall_mem_unitaryGroupOf_iff (A : Matrix m m ℝ) :
    ∃ p : m × m → MvPolynomial (m × m) ℝ, ∀ g : GL m ℝ, g ∈ unitaryGroupOf A ↔
      ∀ x, MvPolynomial.eval (fun x ↦ (g : Matrix m m ℝ) x.1 x.2) (p x) = 0 := by
  refine ⟨fun x ↦ ∑ l, (∑ k, MvPolynomial.X (k, x.1) * MvPolynomial.C (A k l)) *
    MvPolynomial.X (l, x.2) - MvPolynomial.C (A x.1 x.2), fun g ↦ ?_⟩
  rw [mem_unitaryGroupOf_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    ← Matrix.ext_iff, Prod.forall]
  simp [Matrix.mul_apply, sub_eq_zero]

/-- The group `{g | gᵀ A g = A}` of isometries of a real bilinear form has finitely many connected
components. -/
theorem finite_connectedComponents_unitaryGroupOf (A : Matrix m m ℝ) :
    Finite (ConnectedComponents (unitaryGroupOf A)) :=
  have ⟨p, hp⟩ := exists_mvPolynomial_forall_mem_unitaryGroupOf_iff A
  GeneralLinearGroup.finite_connectedComponents_of_forall_eval_eq_zero p hp

end Matrix
