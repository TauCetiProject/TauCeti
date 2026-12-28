/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.CoefficientMap
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight.Branching

/-!
# Restricting forms to a hyperplane through a branching map

Let `V` be a definite hermitian space of rank `n` and `V'` a definite line. A branching matrix `br`
from the coordinates of a weight `ν` of `U(n + 1)` to those of a weight `κ₀` of `U(n)` that is
equivariant for the block inclusion `TauCeti.glBlockSucc` defines an intertwining map from the
weight representation `ρ_{ν,e}` of `U(n + 1)^Φ`, read on `U(V ⊕ V')` through
`TauCeti.infiniteAdelicUnitaryGroup.blockSuccEquiv` and restricted along `z ↦ diag(z, 1)`, to the
weight representation `ρ_{κ₀,e}` of `U(n)^Φ`. Composing the restriction `h ↦ ψ(diag(h, 1))` with it
and scaling by a constant `c` gives the restriction

  `res(ψ)(h) = c • br(ψ(diag(h, 1)))`

from the algebraic modular forms of weight `ρ_{ν,e}` on `V ⊕ V'` to those of weight `ρ_{κ₀,e}` on
`V`. It preserves levels: a form of level `(K, χ)` restricts to a form of level the `k` with
`diag(k, 1) ∈ K`, with the character `k ↦ χ(diag(k, 1))`.

## Main definitions

* `TauCeti.FramedHermitianSpace.restrictLeftBranching`: the restriction `res`, built from the
  intertwiner `TauCeti.CMType.branchingIntertwiner`.

## Main results

* `TauCeti.FramedHermitianSpace.restrictLeftBranching_apply`,
  `TauCeti.FramedHermitianSpace.coords_restrictLeftBranching`:
  `res(ψ)(h) = c • br(ψ(diag(h, 1)))`, as a vector and in coordinates.
* `TauCeti.FramedHermitianSpace.restrictLeftBranching_mem_algebraicModularFormsOfLevel`: `res`
  preserves levels.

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

/-- **Restriction to `U(V)` through a branching map.** For an equivariant branching matrix `br`
from `ν` to `κ₀` and a constant `c`, the linear map sending an algebraic modular form `ψ` on
`V ⊕ V'` of weight `blockSuccWeightRep n ν e` to the algebraic modular form
`h ↦ c • br(ψ(diag(h, 1)))` on `V` of weight `schurWeightRep n κ₀ e`. When at every place
`ν τ` has at most `n + 1` rows, `κ₀ τ` has at most `n` rows, and the shifted highest weights
interlace, a nonzero such `br` exists by
`TauCeti.DualWeylModule.exists_ne_zero_prodSchurRep_glBlockSucc_equivariant`. -/
def restrictLeftBranching :
    ((V.sum V').algebraicModularForms (Φ.blockSuccWeightRep n ν e)).toSubmodule →ₗ[ℂ]
      (V.algebraicModularForms (Φ.schurWeightRep n κ₀ e)).toSubmodule :=
  c • ((V.algebraicModularFormsMap (Φ.branchingIntertwiner e br hbr)).toLinearMap ∘ₗ
    (V.restrictLeft V' (Φ.blockSuccWeightRep n ν e) 1).restrict
      fun _ hψ ↦ V.restrictLeft_mem_algebraicModularForms V' 1 hψ)

/-- **The restriction formula**: `res(ψ)(h) = c • br(ψ(diag(h, 1)))`. -/
@[simp]
theorem restrictLeftBranching_apply
    (ψ : ((V.sum V').algebraicModularForms (Φ.blockSuccWeightRep n ν e)).toSubmodule)
    (h : finiteAdelicUnitaryGroup E (Fin n)) :
    (V.restrictLeftBranching Φ V' e br hbr c ψ).val.val h =
      c • Φ.branchingIntertwiner e br hbr (ψ.val.val (diagFin (h, 1))) := by
  simp [restrictLeftBranching, algebraicModularFormsMap_apply_val_val]

/-- **The restriction formula in coordinates**:
`res(ψ)(h) = c • br *ᵥ ψ(diag(h, 1))` on Weyl coordinates. -/
theorem coords_restrictLeftBranching
    (ψ : ((V.sum V').algebraicModularForms (Φ.blockSuccWeightRep n ν e)).toSubmodule)
    (h : finiteAdelicUnitaryGroup E (Fin n)) :
    ((V.restrictLeftBranching Φ V' e br hbr c ψ).val.val h).coords =
      c • (br *ᵥ (ψ.val.val (diagFin (h, 1))).coords) := by
  rw [restrictLeftBranching_apply, WeylCoord.coords_smul, CMType.coords_branchingIntertwiner]

/-- **The restriction preserves levels.** If `ψ` has level `(K, χ)`, then `res(ψ)` has the level
`J` of the `k` with `diag(k, 1) ∈ K` and the character `k ↦ χ(diag(k, 1))` of `J`. -/
theorem restrictLeftBranching_mem_algebraicModularFormsOfLevel
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n ⊕ Unit))} {χ : K →* ℂ}
    (ψ : ((V.sum V').algebraicModularForms (Φ.blockSuccWeightRep n ν e)).toSubmodule)
    (hψ : ψ.val ∈ (V.sum V').algebraicModularFormsOfLevel (Φ.blockSuccWeightRep n ν e) K χ) :
    (V.restrictLeftBranching Φ V' e br hbr c ψ).val ∈
      V.algebraicModularFormsOfLevel (Φ.schurWeightRep n κ₀ e)
        (K.comap (MonoidHom.comp diagFin (MonoidHom.inl _ _)))
        (χ.comp ((MonoidHom.comp diagFin (MonoidHom.inl _ _)).subgroupComap K)) := by
  have h := V.coindMap_mem_algebraicModularFormsOfLevel (Φ.branchingIntertwiner e br hbr)
    (V.restrictLeft_mem_algebraicModularFormsOfLevel V' 1 hψ)
  convert Submodule.smul_mem _ c h using 1
  simp [restrictLeftBranching, algebraicModularFormsMap_apply_val]

end FramedHermitianSpace

end TauCeti
