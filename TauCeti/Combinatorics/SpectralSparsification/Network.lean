/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Energy
public import Mathlib.Analysis.Matrix.Order

/-!
# Spectral approximation of electrical networks

We use `TauCeti.ElectricalNetwork` and its Laplacian from the electrical network library.
A constant reweighting gives an approximation when its factor differs from one by at most
the tolerance (`isApprox_reweight_const`).
`TauCeti.SpectralSparsification.IsApprox` compares the Laplacians in Mathlib's Loewner order.
Since the quadratic form of a Laplacian is the Dirichlet energy, `H` is an `ε`-approximation of
`N` exactly when every potential has `H`-energy between `1 - ε` and `1 + ε` times its `N`-energy
(`isApprox_iff_dirichletEnergy`); this is the form in which approximation is applied to cuts and
effective resistances.
-/

public section

open scoped MatrixOrder NNReal

namespace TauCeti.SpectralSparsification

variable {V : Type*}

open scoped Classical in
/-- The network `H` is an `ε`-spectral approximation of `N` when its Laplacian lies between
`(1 - ε) • N.laplacian` and `(1 + ε) • N.laplacian` in Loewner order. See Spielman,
*Spectral and Algebraic Graph Theory*, §32.2. -/
def IsApprox [Fintype V] (ε : ℝ) (N H : ElectricalNetwork V) : Prop :=
  (1 - ε) • N.laplacian ≤ H.laplacian ∧ H.laplacian ≤ (1 + ε) • N.laplacian

-- Deliberately not `@[simp]`: simp should preserve `IsApprox` in goals and hypotheses.
/-- Spectral approximation is equivalent to the two Loewner bounds on `H.laplacian`
relative to `N.laplacian`. -/
theorem isApprox_iff [Fintype V] [d : DecidableEq V] (ε : ℝ) (N H : ElectricalNetwork V) :
    IsApprox ε N H ↔
      (1 - ε) • N.laplacian ≤ H.laplacian ∧ H.laplacian ≤ (1 + ε) • N.laplacian := by
  have hd : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  rw [hd]
  exact Iff.rfl

/-- Scaling all conductances by a constant `c` gives a spectral approximation of the original
network if `c` differs from one by at most the tolerance. -/
theorem isApprox_reweight_const [Fintype V] (N : ElectricalNetwork V) {ε : ℝ} {c : ℝ≥0}
    (h : |(c : ℝ) - 1| ≤ ε) : IsApprox ε N (N.reweight fun _ => c) := by
  classical
  rw [isApprox_iff, N.laplacian_reweight_const]
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor
  · rw [Matrix.le_iff, ← sub_smul]
    exact N.posSemidef_laplacian.smul (by linarith)
  · rw [Matrix.le_iff, ← sub_smul]
    exact N.posSemidef_laplacian.smul (by linarith)

/-- The network `H` is an `ε`-spectral approximation of `N` exactly when every potential has
`H`-energy between `1 - ε` and `1 + ε` times its `N`-energy. -/
theorem isApprox_iff_dirichletEnergy [Fintype V] {ε : ℝ} {N H : ElectricalNetwork V} :
    IsApprox ε N H ↔ ∀ f, (1 - ε) * N.dirichletEnergy f ≤ H.dirichletEnergy f ∧
      H.dirichletEnergy f ≤ (1 + ε) * N.dirichletEnergy f := by
  classical
  have hN := N.posSemidef_laplacian.isHermitian
  have hH := H.posSemidef_laplacian.isHermitian
  rw [isApprox_iff, Matrix.le_iff, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right (hH.sub (hN.smul (.all _))),
    and_iff_right ((hN.smul (.all _)).sub hH), ← forall_and]
  refine forall_congr' fun f => ?_
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec, ElectricalNetwork.dirichletEnergy_eq_dotProduct]

end TauCeti.SpectralSparsification
