/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance
public import Mathlib.Analysis.Matrix.Order

/-!
# Spectral approximation of electrical networks

We use `TauCeti.ElectricalNetwork` and its Laplacian from the electrical network library.
`TauCeti.ElectricalNetwork.reweight` scales conductances by factors on unordered pairs.
`TauCeti.SpectralSparsification.IsApprox` compares the Laplacians in Mathlib's Loewner order.
-/

public section

open scoped MatrixOrder NNReal

namespace TauCeti

variable {V : Type*}

/-- Multiply each conductance of `N` by the nonnegative factor `w` on its unordered pair
of endpoints, including loops. -/
def ElectricalNetwork.reweight (N : ElectricalNetwork V) (w : Sym2 V → ℝ≥0) :
    ElectricalNetwork V where
  cond x y := (w s(x, y) : ℝ) * N.cond x y
  symm x y := congrArg₂ (· * ·) (congrArg (fun p => (w p : ℝ)) Sym2.eq_swap) (N.symm x y)
  nonneg x y := mul_nonneg (w s(x, y)).coe_nonneg (N.nonneg x y)

/-- The conductance of `N.reweight w` is the original conductance scaled by the factor
for its unordered pair. -/
@[simp]
theorem ElectricalNetwork.reweight_cond (N : ElectricalNetwork V) (w : Sym2 V → ℝ≥0) (x y : V) :
    (N.reweight w).cond x y = (w s(x, y) : ℝ) * N.cond x y := (rfl)

namespace SpectralSparsification

/-- The network `H` is an `ε`-spectral approximation of `N` when its Laplacian lies between
`(1 - ε) • N.laplacian` and `(1 + ε) • N.laplacian` in Loewner order. See Spielman,
*Spectral and Algebraic Graph Theory*, §32.2. -/
def IsApprox [Fintype V] [DecidableEq V] (ε : ℝ) (N H : ElectricalNetwork V) : Prop :=
  (1 - ε) • N.laplacian ≤ H.laplacian ∧ H.laplacian ≤ (1 + ε) • N.laplacian

/-- Spectral approximation is equivalent to the two Loewner bounds on `H.laplacian`
relative to `N.laplacian`. -/
@[simp]
theorem isApprox_iff [Fintype V] [DecidableEq V] (ε : ℝ) (N H : ElectricalNetwork V) :
    IsApprox ε N H ↔
      (1 - ε) • N.laplacian ≤ H.laplacian ∧ H.laplacian ≤ (1 + ε) • N.laplacian := Iff.rfl

end SpectralSparsification

end TauCeti
