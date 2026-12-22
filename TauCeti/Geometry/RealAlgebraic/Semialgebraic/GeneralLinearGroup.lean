/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Instances.Matrix
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components

/-!
# Subsets of `GL m ℝ` cut out by polynomial equations

A subset of `GL m ℝ` cut out by polynomial equations in the matrix entries is closed
(`Matrix.GeneralLinearGroup.isClosed_of_forall_eval_eq_zero`) and has finitely many connected
components (`Matrix.GeneralLinearGroup.finite_connectedComponents_of_forall_eval_eq_zero`). The
family of equations may be infinite, since finitely many of them generate the same ideal. The subset
is then the continuous image of the semialgebraic set of the entry vectors that satisfy the
equations and have nonzero determinant, and a semialgebraic set has finitely many connected
components.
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
  -- Finitely many of the equations generate the same ideal, so they have the same solutions.
  have hzero : IsSemialgebraic (⋂ i, {x | MvPolynomial.eval x (p i) = 0}) := by
    obtain ⟨t, -, ht⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range p)).1
      (IsNoetherian.noetherian (Ideal.span (Set.range p)))
    have hle (s : Set (MvPolynomial (m × m) ℝ)) (x : m × m → ℝ) :
        Ideal.span s ≤ RingHom.ker (MvPolynomial.eval x) ↔
          ∀ q ∈ s, MvPolynomial.eval x q = 0 := by
      simp [Ideal.span_le, Set.subset_def, RingHom.mem_ker]
    have heq : ⋂ i, {x | MvPolynomial.eval x (p i) = 0} =
        ⋂ q ∈ (t : Set (MvPolynomial (m × m) ℝ)), {x | MvPolynomial.eval x q = 0} := by
      ext x
      have h1 := hle (Set.range p) x
      rw [Ideal.span, ht, ← Ideal.span, hle, Set.forall_mem_range] at h1
      simpa using h1.symm
    rw [heq]
    exact .biInter t.finite_toSet fun q _ ↦ isSemialgebraic_eval_eq_zero q
  have hT : IsSemialgebraic T := hzero.inter (isSemialgebraic_eval_ne_zero _)
  have := finite_connectedComponents_iff_finite_image_connectedComponentIn.2
    hT.finite_image_connectedComponentIn
  have hdet (x : m × m → ℝ) : MvPolynomial.eval x (mvPolynomialX m m ℝ).det =
      (Matrix.of fun i j ↦ x (i, j)).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (mvPolynomialX_mapMatrix_eval (Matrix.of fun i j ↦ x (i, j)))
  let f (x : T) : S := ⟨mkOfDetNeZero (Matrix.of fun i j ↦ x.val (i, j))
    ((hdet _).symm.trans_ne x.property.2), (h _).2 (Set.mem_iInter.1 x.property.1)⟩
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
      rw [Set.mem_ofPred_eq, hdet]
      exact g.det_ne_zero
    exact ⟨⟨_, hx⟩, Subtype.ext (GeneralLinearGroup.ext fun _ _ ↦ by simp [f])⟩
  exact hf.finite_connectedComponents_of_surjective hsurj

end Matrix.GeneralLinearGroup
