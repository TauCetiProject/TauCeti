/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.FullColumns
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep

/-!
# Full columns of the weights of the infinite unitary group

Let `Φ` be a CM type of a CM field `E`, and let `μ`, `ν` be families of Young diagrams with at most
`n` rows at the infinite places of `E`, such that `ν τ` is `μ τ` with `d τ` columns of the full
height `n` prepended. In rank `n` a full column is one more power of the determinant: the
representations `TauCeti.CMType.schurWeightRep` of `U(n)^Φ` of the weights `(ν, e)` and
`(μ, e + d)` are equivalent, by the linear isometry that deletes the full columns.

A theta kernel from rank `n` to a larger rank `n'` uses one family `ν` of shapes for both ranks. The
equivalence then replaces the weight `(ν, e)` on the side of rank `n` by `(μ, e + d)`, whose shapes
have columns of height less than `n` if `d` counts the columns of height `n` of `ν`.

## Main definitions

* `TauCeti.CMType.schurWeightRepFullColumnsEquiv`: the equivalence of the representations of the
  weights `(ν, e)` and `(μ, e + d)`.

## Attribution

In `src/Lib/Weil/CompactLift/ThetaKernelDefs.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0), which
descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), the relation between the exponents `e` and `e + d` is the last condition of
`New.IsLiftWeight`. There the tableaux that index the coordinates have only the columns of height
less than the rank, so no equivalence is needed.
-/

public noncomputable section

open Matrix NumberField

namespace TauCeti.CMType

open DualWeylModule

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} {d : InfinitePlace E → ℕ} {μ ν : InfinitePlace E → YoungDiagram}
  (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] [∀ τ, DecidableEq (BoundedSSYT n (ν τ))]
  (hμ : ∀ τ, (μ τ).colLen 0 ≤ n) (hν : ∀ τ, (ν τ).colLen 0 ≤ n)
  (h : ∀ τ, ∀ i < n, (ν τ).rowLen i = (μ τ).rowLen i + d τ)

/-- **Full columns are powers of the determinant.** If each `ν τ` is `μ τ` with `d τ` columns of the
full height `n` prepended, both with at most `n` rows, then deleting the full columns is an
equivalence from the representation of `U(n)^Φ` of weight `(ν, e)` to that of weight
`(μ, e + d)`. -/
def schurWeightRepFullColumnsEquiv :
    (Φ.schurWeightRep n ν e).Equiv (Φ.schurWeightRep n μ fun τ ↦ e τ + d τ) :=
  .mk (WeylCoord.fullColumnsEquiv hμ hν h).toLinearEquiv fun z ↦ by
    ext x : 2
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, WeylCoord.coords_fullColumnsEquiv,
      coords_schurWeightRep_apply, coe_prodSchurRep_eq_submatrix hμ hν h, submatrix_mulVec_equiv]
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- `schurWeightRepFullColumnsEquiv` deletes the full columns. -/
@[simp]
theorem schurWeightRepFullColumnsEquiv_apply (x : WeylCoord (fun _ : InfinitePlace E ↦ n) ν) :
    Φ.schurWeightRepFullColumnsEquiv e hμ hν h x = WeylCoord.fullColumnsEquiv hμ hν h x :=
  (rfl)

/-- The inverse of `schurWeightRepFullColumnsEquiv` puts the full columns back. -/
@[simp]
theorem schurWeightRepFullColumnsEquiv_symm_apply
    (x : WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :
    (Φ.schurWeightRepFullColumnsEquiv e hμ hν h).symm x =
      (WeylCoord.fullColumnsEquiv hμ hν h).symm x :=
  (rfl)

end TauCeti.CMType
