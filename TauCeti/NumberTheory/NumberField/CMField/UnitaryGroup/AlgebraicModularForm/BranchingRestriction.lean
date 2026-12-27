/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.CoefficientMap
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight.Branching
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Branching.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct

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

* `TauCeti.CMType.branchingIntertwiner`: the intertwining map with matrix `br` in Weyl coordinates.
* `TauCeti.FramedHermitianSpace.restrictToY`: the restriction `res`.

## Main results

* `TauCeti.DualWeylModule.exists_ne_zero_prodSchurRep_glBlockSucc`: nonzero equivariant branching
  matrices exist, by `TauCeti.DualWeylModule.exists_int_prodBranchingMatrix`.
* `TauCeti.FramedHermitianSpace.restrictToY_apply`,
  `TauCeti.FramedHermitianSpace.coords_restrictToY`: `res(ψ)(h) = c • br(ψ(diag(h, 1)))`, as a
  vector and in coordinates.
* `TauCeti.FramedHermitianSpace.restrictToY_mem_algebraicModularFormsOfLevel`: `res` preserves
  levels.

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

/-- **Equivariant branching matrices exist.** If `ν τ = γ τ + κ τ` and
`κ₀ τ = (γ τ).dropRows 1 + κ τ` row by row, with `γ τ` and `κ τ` of at most `N τ` rows, there is a
nonzero complex matrix `br` from the coordinates of `ν` to those of `κ₀` with
`br ρ_ν(glBlockSucc g) = ρ_{κ₀}(g) br` for every family `g` of invertible matrices. -/
theorem DualWeylModule.exists_ne_zero_prodSchurRep_glBlockSucc {ι : Type*} [Fintype ι]
    [DecidableEq ι] {N : ι → ℕ} {γ κ ν κ₀ : ι → YoungDiagram} (e : ι → ℤ)
    (hν : ∀ τ i, (ν τ).rowLen i = (γ τ).rowLen i + (κ τ).rowLen i)
    (hκ₀ : ∀ τ i, (κ₀ τ).rowLen i = ((γ τ).dropRows 1).rowLen i + (κ τ).rowLen i)
    (hγ : ∀ τ, (γ τ).colLen 0 ≤ N τ) (hκ : ∀ τ, (κ τ).colLen 0 ≤ N τ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ + 1) (ν τ))] [∀ τ, DecidableEq (BoundedSSYT (N τ) (κ₀ τ))] :
    ∃ br : Matrix (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (ν τ)) ℂ, br ≠ 0 ∧
      ∀ g : ∀ τ, GL (Fin (N τ)) ℂ,
        br * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) ν e
            (fun τ ↦ glBlockSucc ℂ (N τ) (g τ)) : Matrix _ _ ℂ) =
          (prodSchurRep (R := ℂ) (N := N) κ₀ e g : Matrix _ _ ℂ) * br := by
  obtain ⟨br, hne, heq, -⟩ := exists_int_prodBranchingMatrix (q := fun _ ↦ 0) e hν hκ₀ hγ hκ
    fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
  have h1 (m : ℕ) : (Fin.snoc (1 : Fin m → ℂˣ) 1 : Fin (m + 1) → ℂˣ) = 1 :=
    funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
  exact ⟨br.map (Int.castRingHom ℂ), hne, fun g ↦ by simpa [h1] using heq ℂ g 1⟩

namespace CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} {ν κ₀ : InfinitePlace E → YoungDiagram}
  [∀ τ, DecidableEq (BoundedSSYT (n + 1) (ν τ))] [∀ τ, DecidableEq (BoundedSSYT n (κ₀ τ))]
  (e : InfinitePlace E → ℤ)

/-- **The branching intertwiner.** Let `br` be a matrix from the coordinates of the weight `ν` of
`U(n + 1)` to those of `κ₀` of `U(n)` with `br ρ_ν(glBlockSucc g) = ρ_{κ₀}(g) br` for every family
`g` of invertible matrices. The linear map with matrix `br` in Weyl coordinates intertwines
`z ↦ ρ_{ν,e}(diag(z, 1))`, for `blockSuccWeightRep`, with the weight representation `ρ_{κ₀,e}` of
`U(n)^Φ`. -/
def branchingIntertwiner
    (br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ)
    (hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) * br) :
    IntertwiningMap (MonoidHom.comp (Φ.blockSuccWeightRep n ν e)
      (MonoidHom.comp (infiniteAdelicUnitaryGroup.sumHom E 1 1)
        (MonoidHom.inl _ _))) (Φ.schurWeightRep n κ₀ e) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((WeylCoord.toCoords _ ν).symm.arrowCongr (WeylCoord.toCoords _ κ₀).symm (Matrix.toLin' br))
    fun z w ↦ WeylCoord.ext <| by
      simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, blockSuccWeightRep_apply,
        WeylCoord.coords_arrowCongr_toLin', coords_schurWeightRep_apply,
        unitaryAt_blockSuccEquiv_sumHom, RingHom.map_glBlockSucc, mulVec_mulVec, hbr]

/-- The branching intertwiner acts on Weyl coordinates by `br`. -/
theorem coords_branchingIntertwiner
    (br : Matrix (∀ τ, BoundedSSYT n (κ₀ τ)) (∀ τ, BoundedSSYT (n + 1) (ν τ)) ℂ)
    (hbr : ∀ g : InfinitePlace E → GL (Fin n) ℂ,
      br * (prodSchurRep (R := ℂ) (N := fun _ ↦ n + 1) ν e
          (fun τ ↦ glBlockSucc ℂ n (g τ)) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ n) κ₀ e g : Matrix _ _ ℂ) * br)
    (w : WeylCoord (fun _ : InfinitePlace E ↦ n + 1) ν) :
    (Φ.branchingIntertwiner e br hbr w).coords = br *ᵥ w.coords :=
  WeylCoord.coords_arrowCongr_toLin' br w

end CMType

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
`h ↦ c • br(ψ(diag(h, 1)))` on `V` of weight `schurWeightRep n κ₀ e`. -/
def restrictToY :
    ((V.sum V').algebraicModularForms (Φ.blockSuccWeightRep n ν e)).toSubmodule →ₗ[ℂ]
      (V.algebraicModularForms (Φ.schurWeightRep n κ₀ e)).toSubmodule :=
  c • ((V.algebraicModularFormsMap (Φ.branchingIntertwiner e br hbr)).toLinearMap ∘ₗ
    (V.restrictLeft V' (Φ.blockSuccWeightRep n ν e) 1).restrict
      fun _ hψ ↦ V.restrictLeft_mem_algebraicModularForms V' 1 hψ)

/-- **The restriction formula**: `res(ψ)(h) = c • br(ψ(diag(h, 1)))`. -/
theorem restrictToY_apply
    (ψ : ((V.sum V').algebraicModularForms (Φ.blockSuccWeightRep n ν e)).toSubmodule)
    (h : finiteAdelicUnitaryGroup E (Fin n)) :
    (V.restrictToY Φ V' e br hbr c ψ).val.val h =
      c • Φ.branchingIntertwiner e br hbr (ψ.val.val (diagFin (h, 1))) := by
  simp [restrictToY, algebraicModularFormsMap_apply_val_val]

/-- **The restriction formula in coordinates**:
`res(ψ)(h) = c • br *ᵥ ψ(diag(h, 1))` on Weyl coordinates. -/
theorem coords_restrictToY
    (ψ : ((V.sum V').algebraicModularForms (Φ.blockSuccWeightRep n ν e)).toSubmodule)
    (h : finiteAdelicUnitaryGroup E (Fin n)) :
    ((V.restrictToY Φ V' e br hbr c ψ).val.val h).coords =
      c • (br *ᵥ (ψ.val.val (diagFin (h, 1))).coords) := by
  rw [restrictToY_apply, WeylCoord.coords_smul, CMType.coords_branchingIntertwiner]

/-- **The restriction preserves levels.** If `ψ` has level `(K, χ)`, then `res(ψ)` has the level
`J` of the `k` with `diag(k, 1) ∈ K` and the character `k ↦ χ(diag(k, 1))` of `J`. -/
theorem restrictToY_mem_algebraicModularFormsOfLevel
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n ⊕ Unit))} {χ : K →* ℂ}
    (ψ : ((V.sum V').algebraicModularForms (Φ.blockSuccWeightRep n ν e)).toSubmodule)
    (hψ : ψ.val ∈ (V.sum V').algebraicModularFormsOfLevel (Φ.blockSuccWeightRep n ν e) K χ) :
    (V.restrictToY Φ V' e br hbr c ψ).val ∈
      V.algebraicModularFormsOfLevel (Φ.schurWeightRep n κ₀ e)
        (K.comap (MonoidHom.comp diagFin (MonoidHom.inl _ _)))
        (χ.comp ((MonoidHom.comp diagFin (MonoidHom.inl _ _)).subgroupComap K)) := by
  have h := V.coindMap_mem_algebraicModularFormsOfLevel (Φ.branchingIntertwiner e br hbr)
    (V.restrictLeft_mem_algebraicModularFormsOfLevel V' 1 hψ)
  convert Submodule.smul_mem _ c h using 1
  simp [restrictToY, algebraicModularFormsMap_apply_val]

end FramedHermitianSpace

end TauCeti
