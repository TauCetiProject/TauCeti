/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight.Branching

/-!
# Restricting forms to a hyperplane through a branching map

Let `V` be a definite hermitian space of rank `n` and `V'` a definite line. A branching matrix `br`
from the coordinates of a weight `ν` of `U(n + 1)` to those of a weight `κ₀` of `U(n)` that is
equivariant for the block inclusion `TauCeti.glBlockSucc` defines an intertwining map
`TauCeti.CMType.branchingIntertwiner` from the weight representation `ρ_{ν,e}` of `U(n + 1)^Φ`,
read on `U(V ⊕ V')` through `TauCeti.infiniteAdelicUnitaryGroup.blockSuccEquiv` and restricted
along `z ↦ diag(z, 1)`, to the weight representation `ρ_{κ₀,e}` of `U(n)^Φ`. Feeding this
intertwiner into `TauCeti.FramedHermitianSpace.restrictLeftIntertwiner` restricts algebraic
modular forms of weight `ρ_{ν,e}` on `V ⊕ V'` along `h ↦ diag(h, u)` to forms of weight `ρ_{κ₀,e}`
on `V` with coordinates `c • br *ᵥ ψ(diag(h, u))`; level preservation is given in general by
`TauCeti.FramedHermitianSpace.restrictLeftIntertwiner_mem_algebraicModularFormsOfLevel`.

## Main results

* `TauCeti.FramedHermitianSpace.coords_restrictLeftIntertwiner_branchingIntertwiner`: the
  restriction formula in Weyl coordinates,
  `(restrictLeftIntertwiner (branchingIntertwiner e br hbr) u c ψ)(h) = c • br *ᵥ ψ(diag(h, u))`.

Nonzero equivariant branching matrices `br`, as required by the hypothesis `hbr`, exist when at
every place `ν τ` has at most `n + 1` rows, `κ₀ τ` has at most `n` rows, and the shifted highest
weights interlace, by
`TauCeti.DualWeylModule.exists_ne_zero_prodSchurRep_glBlockSucc_equivariant`.

## Provenance

Adapted from `New.Data.restrictToY` in `New/UpperBound/Objects/Columns.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
weights are the concrete weights `μ(X_m)` and `μ(Y_m)` of the theta-lift chain, the constant is
`∏_τ τ(conj π_N)^{-n_τ}` and the branching matrix is the one of
`TauCeti.DualWeylModule.exists_int_prodBranchingMatrix`; here the weights, the constant `c` and the
equivariant branching matrix are arbitrary.
-/

public section

noncomputable section

open Matrix NumberField Representation

namespace TauCeti

open DualWeylModule

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (V : FramedHermitianSpace E (1 : Fin n → ℤˣ))
  (V' : FramedHermitianSpace E (1 : Unit → ℤˣ)) {ν κ₀ : InfinitePlace E → YoungDiagram}
  [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))] [∀ τ, DecidableEq (BoundedSSYT n (κ₀ τ))]
  (e : InfinitePlace E → ℤ)
  (br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ)
  (hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
    br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
        (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
      (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) * br)
  (c : ℂ)

local notation "diagFin" => finiteAdelicUnitaryGroup.sumHom E (Fin n) Unit

/-- **The restriction formula in coordinates**:
`(restrictLeftIntertwiner (branchingIntertwiner e br hbr) u c ψ)(h) = c • br *ᵥ ψ(diag(h, u))`
on Weyl coordinates. -/
theorem coords_restrictLeftIntertwiner_branchingIntertwiner
    (u : finiteAdelicUnitaryGroup E Unit)
    (ψ : ((V.sum V').algebraicModularForms (Φ.blockSuccWeightRep n ν e)).toSubmodule)
    (h : finiteAdelicUnitaryGroup E (Fin n)) :
    ((V.restrictLeftIntertwiner V' (Φ.branchingIntertwiner e br hbr) u c ψ).val.val h).coords =
      c • (br *ᵥ (ψ.val.val (diagFin (h, u))).coords) := by
  rw [restrictLeftIntertwiner_apply, WeylCoord.coords_smul, CMType.coords_branchingIntertwiner]

end FramedHermitianSpace

end TauCeti
