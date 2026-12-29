/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Basic
import TauCeti.LinearAlgebra.RootSystem.Base.CartanMatrix

/-!
# Cartan data and based root data

A Cartan datum `D` on lattices `X` and `Y` and a root datum `P` with a base `b` on the same lattices
both have simple roots, simple coroots and a pairing of `X` and `Y`. An identification of the two is
a bijection from the index type of `D` to the simple roots of `b` under which these data agree. A
Cartan datum of finite type has one with the root datum and base of Mathlib's realization of its
transposed Cartan matrix on the given lattices `X` and `Y`.

Constructions for Cartan data and for based root data, such as the two notions of crystal, are
compared along such an identification.

## Main definitions

* `TauCeti.CartanDatum.BaseEquiv`: an identification of the simple roots, simple coroots and
  pairing of a Cartan datum with those of a based root datum.
* `TauCeti.CartanDatum.IsFiniteType.baseEquiv`: the identification for a datum of finite type.

## Main results

* `TauCeti.CartanDatum.BaseEquiv.cartanMatrix_apply_apply`: the Cartan matrix of the base is the
  transpose of the Cartan matrix of the datum.
-/

public section

namespace TauCeti

variable {ι κ X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- An identification of the simple roots, simple coroots and pairing of a Cartan datum `D` with
those of a root datum `P` with base `b`: a bijection `σ` from the index type of `D` to the simple
roots of `b` such that `αᵢ` and `hᵢ` are the root and coroot of `P` with index `σ i`, where the
pairing of `P` is that of `D`. -/
structure CartanDatum.BaseEquiv (D : CartanDatum ι X Y) {P : RootDatum κ X Y} (b : P.Base) extends
    ι ≃ b.support where
  /-- The two pairings agree. -/
  toLinearMap_eq : P.toLinearMap = D.pairing
  /-- The simple roots agree. -/
  root_toFun (i : ι) : P.root (toFun i) = D.root i
  /-- The simple coroots agree. -/
  coroot_toFun (i : ι) : P.coroot (toFun i) = D.coroot i

namespace CartanDatum

namespace BaseEquiv

variable {D : CartanDatum ι X Y} {P : RootDatum κ X Y} {b : P.Base}

instance : EquivLike (D.BaseEquiv b) ι b.support where
  coe σ := σ.toFun
  inv σ := σ.invFun
  left_inv σ := σ.left_inv
  right_inv σ := σ.right_inv
  coe_injective' σ τ h _ := by
    obtain ⟨σ, _, _, _⟩ := σ
    obtain ⟨τ, _, _, _⟩ := τ
    congr
    exact Equiv.coe_fn_injective h

@[ext]
theorem ext {σ τ : D.BaseEquiv b} (h : ∀ i, σ i = τ i) : σ = τ := DFunLike.ext _ _ h

variable (σ : D.BaseEquiv b)

@[simp]
theorem coe_toEquiv : ⇑σ.toEquiv = σ := (rfl)

@[simp]
theorem root_apply (i : ι) : P.root (σ i) = D.root i := σ.root_toFun i

@[simp]
theorem coroot_apply (i : ι) : P.coroot (σ i) = D.coroot i := σ.coroot_toFun i

/-- The simple roots of `P`, as functionals on `Y`, are those of `D`. -/
theorem root'_apply (i : ι) (y : Y) : P.root' (σ i) y = D.pairing (D.root i) y := by
  rw [RootPairing.root', σ.toLinearMap_eq, σ.root_apply]

/-- The pairings of `x` with a simple coroot in `P` and in `D` agree. -/
theorem toLinearMap_apply_coroot (i : ι) (x : X) :
    P.toLinearMap x (P.coroot (σ i)) = D.pairing x (D.coroot i) := by
  rw [σ.toLinearMap_eq, σ.coroot_apply]

/-- The simple coroots of `P`, as functionals on `X`, are those of `D`. -/
theorem coroot'_apply (i : ι) (x : X) : P.coroot' (σ i) x = D.pairing x (D.coroot i) := by
  rw [RootPairing.coroot', LinearMap.flip_apply, σ.toLinearMap_apply_coroot]

@[simp]
theorem apply_toEquiv_symm_apply (j : b.support) : σ (σ.toEquiv.symm j) = j :=
  σ.toEquiv.apply_symm_apply j

@[simp]
theorem toEquiv_symm_apply_apply (i : ι) : σ.toEquiv.symm (σ i) = i :=
  σ.toEquiv.symm_apply_apply i

theorem root_toEquiv_symm_apply (j : b.support) : D.root (σ.toEquiv.symm j) = P.root j := by
  rw [← σ.root_apply, apply_toEquiv_symm_apply]

theorem coroot_toEquiv_symm_apply (j : b.support) :
    D.coroot (σ.toEquiv.symm j) = P.coroot j := by
  rw [← σ.coroot_apply, apply_toEquiv_symm_apply]

/-- The Cartan matrix of the base is the transpose of that of the datum: its entry at `(i, j)` is
`⟨αᵢ, hⱼ⟩`, and the entry of `D.cartan` is `⟨αⱼ, hᵢ⟩`. -/
@[simp]
theorem cartanMatrix_apply_apply (i j : ι) : b.cartanMatrix (σ i) (σ j) = D.cartan j i := by
  rw [CartanDatum.cartan_apply, ← σ.toLinearMap_eq, ← σ.root_apply, ← σ.coroot_apply,
    P.root_coroot_eq_pairing]
  exact b.cartanMatrix_apply_int (σ i) (σ j)

end BaseEquiv

/-- The simple roots, simple coroots and pairing of a Cartan datum of finite type are those of its
root pairing and base. -/
noncomputable def IsFiniteType.baseEquiv [Fintype ι] [DecidableEq ι] {D : CartanDatum ι X Y}
    (hD : D.IsFiniteType) : D.BaseEquiv hD.base where
  toEquiv := hD.toRealisation.rootPairingBaseEquiv
  toLinearMap_eq := by simp
  root_toFun i := by simp
  coroot_toFun i := by simp

@[simp]
theorem IsFiniteType.val_baseEquiv_apply [Fintype ι] [DecidableEq ι] {D : CartanDatum ι X Y}
    (hD : D.IsFiniteType) (i : ι) :
    (hD.baseEquiv i : hD.toRealisation.idx) = hD.baseIdx i :=
  (hD.toRealisation.val_rootPairingBaseEquiv_apply i).trans
    (hD.toRealisation.baseIdx_apply i).symm

end CartanDatum

end TauCeti
