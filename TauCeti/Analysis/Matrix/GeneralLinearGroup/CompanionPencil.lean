/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.LinearAlgebra.Matrix.CompanionPencil
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Matrix.Normed

/-!
# The path from a polynomial to its companion pencil

Let `R` be a real Banach algebra, not necessarily commutative, let `p` be a polynomial over `R` of
degree at most `d`, and let `z : R` be such that `p(z)` is a unit. Then `diag(1, …, 1, p(z))` is
joined to the companion pencil `TauCeti.companionPencil d p z` by a path of invertible matrices of
size `d + 1` (`TauCeti.exists_joined_diagonal_companionPencil`), namely the elementary homotopy
`TauCeti.companionHomotopy`.

Applied to an algebra of loops, this replaces an invertible polynomial loop, up to stabilization
and homotopy, by a loop of degree one, which is the linearization step in the proof of Bott
periodicity.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Math.
  112 (1964), 229–247, §3.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- **Linearization of an invertible polynomial**: if the value `q` at `z` of a polynomial `p` of
degree at most `d` over a real Banach algebra is a unit, then the invertible matrix
`diag(1, …, 1, q)` is joined to the companion pencil of `p` at `z` by a path of invertible
matrices. -/
theorem exists_joined_diagonal_companionPencil {d : ℕ} {p : R[X]} (hp : p.natDegree ≤ d) {z : R}
    {q : Rˣ} (hq : (q : R) = p.eval z) :
    ∃ P : GL (Fin (d + 1)) R, (P : Matrix (Fin (d + 1)) (Fin (d + 1)) R) = companionPencil d p z ∧
      Joined (GeneralLinearGroup.diagonal (Fin.snoc (α := fun _ ↦ Rˣ) 1 q)) P := by
  -- Every stage of the homotopy is a unit, and the units of a Banach algebra carry the
  -- topology of the algebra.
  have hemb : Topology.IsEmbedding
      (Units.val : GL (Fin (d + 1)) R → Matrix (Fin (d + 1)) (Fin (d + 1)) R) := by
    open scoped Matrix.Norms.Operator in exact Units.isOpenEmbedding_val.isEmbedding
  have hu (t : ℝ) : IsUnit (companionHomotopy d p z t) :=
    (isUnit_companionHomotopy_iff p z t).2 ⟨q, hq⟩
  have hγ : Continuous fun t : unitInterval ↦ (hu t).unit := by
    refine hemb.continuous_iff.2 ?_
    simpa only [Function.comp_def, IsUnit.unit_spec] using
      (continuous_companionHomotopy p).comp (continuous_subtypeVal.prodMk continuous_const)
  refine ⟨(hu 1).unit, by rw [IsUnit.unit_spec, companionHomotopy_one hp],
    ⟨⟨⟨fun t ↦ (hu t).unit, hγ⟩, Units.ext ?_, by simp⟩⟩⟩
  ext i j
  rw [IsUnit.unit_spec, Set.Icc.coe_zero, companionHomotopy_zero, ← hq,
    GeneralLinearGroup.coe_diagonal_apply, diagonal_apply, diagonal_apply]
  induction i using Fin.lastCases <;> simp

end TauCeti
