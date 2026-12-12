/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
public import TauCeti.Topology.ContinuousMap.UltrametricStoneWeierstrass

/-!
# Multipliers of dual Weyl modules evaluated along a family of matrices

Let `Φ` be a set of places, `z : C(X, Φ → Matrix (Fin N) (Fin N) k)` a continuous family of
square matrices and `y : Φ → Matrix (Fin N) (Fin n) k` a fixed family of rectangular matrices.
Evaluating a polynomial `F` in the variables `x_{τ,a,s}` at the matrices `z γ τ * y τ` gives a
continuous function of `γ` (`TauCeti.DualWeylModule.evalMulLeft`), namely the value at `y` of the
row substitution `Matrix.prodMvPolynomialMulLeft (z γ) F`
(`TauCeti.DualWeylModule.evalMulLeft_apply`). Applied to the members of the multi-place dual Weyl
modules of the column degrees in a set `D`, these functions span the submodule
`TauCeti.DualWeylModule.evalMulLeftSubmodule z y D` of `C(X, k)`. For finite `Φ`, expanding in the
bideterminant basis (`TauCeti.DualWeylModule.prodMvPolynomialMulLeft_prod_rename_bideterminant`)
writes its members as sums of matrix coefficients of the representations of those degrees.

If `D` is stable under raising the degree of the first column at any place, the entries
`γ ↦ (z γ τ * y τ) a 0` of the first column are multipliers of this submodule
(`TauCeti.DualWeylModule.evalMulLeft_X_mem_leftOrder`). When the first column of every `y τ` is
one family `v`, linearly independent over a subfield `L` containing all entries of `z`, these
multipliers determine `z γ`. The ultrametric Stone–Weierstrass theorem for modules then shows that
a continuous function agreeing on every fiber of `z` with a member of the submodule lies in its
closure (`TauCeti.DualWeylModule.mem_topologicalClosure_evalMulLeftSubmodule`).

## Main definitions

* `TauCeti.DualWeylModule.evalMulLeft`: the algebra map `F ↦ (γ ↦ F (z γ * y))`.
* `TauCeti.DualWeylModule.evalMulLeftSubmodule`: the image of the dual Weyl modules of the
  degrees in `D` under `evalMulLeft z y`.

## Main results

* `TauCeti.DualWeylModule.evalMulLeft_apply`: the value at `γ` is that of the row substitution
  by `z γ` at `y`.
* `TauCeti.DualWeylModule.X_mem_multiDualWeylModule`: a first-column variable is a dual Weyl
  vector.
* `TauCeti.DualWeylModule.evalMulLeft_X_mem_leftOrder`: the first-column entries are multipliers.
* `TauCeti.DualWeylModule.mem_topologicalClosure_evalMulLeftSubmodule`: the density criterion.

## References

Adapted from the proof of `New.mem_uniformClosure_weylRep_coeff` (the space `S`, the multipliers
`h_mul` and the fiber comparison `z_eq`) in `src/Lib/GaloisRep/WeightCongruence.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), with the
polynomial model `TauCeti.multiDualWeylModule` in place of the semi-invariants `New.nabla`.
-/

public section

open MvPolynomial Matrix

namespace TauCeti.DualWeylModule

variable {X k Φ : Type*} [TopologicalSpace X] {N n : ℕ}

section Membership

variable [CommRing k] [Nontrivial k] [DecidableEq Φ]

/-- A variable of the first column at place `τ` is a dual Weyl vector of degree one in that column
and zero elsewhere. -/
theorem X_mem_multiDualWeylModule [NeZero n] (τ : Φ) (a : Fin N) :
    (MvPolynomial.X ⟨τ, a, 0⟩ : MvPolynomial (Σ _ : Φ, Fin N × Fin n) k) ∈
      multiDualWeylModule k (fun _ ↦ N) (Pi.single τ (Pi.single 0 1)) := by
  rw [mem_multiDualWeylModule, support_X]
  refine ⟨fun m hm σ s ↦ ?_, fun σ s t hst ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hm]
    rcases eq_or_ne σ τ with rfl | hσ
    · rcases eq_or_ne s 0 with rfl | hs
      · simp [Finsupp.single_apply]
      · simp [hs]
    · simp [hσ]
  · rw [multiColumnOperation_X]
    -- the column `0` of the variable is never a column `t > s`
    have ht : (0 : Fin n) ≠ t := ((Fin.zero_le s).trans_lt hst).ne
    rcases eq_or_ne τ σ with rfl | hσ
    · simp [ht]
    · simp [hσ]

end Membership

section Eval

variable [CommRing k] [TopologicalSpace k] [IsTopologicalRing k]

/-- Evaluation at `z γ * y`: the `k`-algebra map sending a polynomial `F` in the variables
`x_{τ,a,s}` to the continuous function `γ ↦ F (z γ * y)`, where the variable `x_{τ,a,s}` takes the
value `(z γ τ * y τ) a s`. -/
noncomputable def evalMulLeft (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) :
    MvPolynomial (Σ _ : Φ, Fin N × Fin n) k →ₐ[k] C(X, k) :=
  aeval fun p ↦ ⟨fun γ ↦ (z γ p.1 * y p.1) p.2.1 p.2.2,
    ((((continuous_apply p.1).comp z.continuous).matrix_mul continuous_const).matrix_elem _ _)⟩

/-- The value of `evalMulLeft z y` on a variable. -/
@[simp]
theorem evalMulLeft_X (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) (p : Σ _ : Φ, Fin N × Fin n) (γ : X) :
    evalMulLeft z y (MvPolynomial.X p) γ = (z γ p.1 * y p.1) p.2.1 p.2.2 := by
  rw [evalMulLeft, aeval_X]
  -- the value of the continuous map built in `evalMulLeft`
  rfl

/-- The value of `evalMulLeft z y F` at `γ` is the value at `y` of the row substitution of `F` by
the family of matrices `z γ`. -/
theorem evalMulLeft_apply (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) (F : MvPolynomial (Σ _ : Φ, Fin N × Fin n) k) (γ : X) :
    evalMulLeft z y F γ = eval (fun p ↦ y p.1 p.2.1 p.2.2) (prodMvPolynomialMulLeft (z γ) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [evalMulLeft]
  | add F G hF hG => simp [hF, hG]
  | mul_X F p hF => simp [hF, Matrix.mul_apply]

variable [DecidableEq Φ]

/-- The span of the functions `γ ↦ F (z γ * y)`, for `F` in the multi-place dual Weyl modules of
`N`-rowed matrices of the column degrees in `D`. -/
noncomputable def evalMulLeftSubmodule (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) (D : Set (Φ → Fin n → ℕ)) : Submodule k C(X, k) :=
  (⨆ d ∈ D, multiDualWeylModule k (fun _ ↦ N) d).map (evalMulLeft z y).toLinearMap

/-- **First-column entries are multipliers.** If raising the degree of the first column at any
place by one keeps a column degree in `D`, then for every place `τ` and row `a` the function
`γ ↦ (z γ τ * y τ) a 0` multiplies `evalMulLeftSubmodule z y D` into itself. -/
theorem evalMulLeft_X_mem_leftOrder [Nontrivial k] [NeZero n]
    (z : C(X, Φ → Matrix (Fin N) (Fin N) k)) (y : Φ → Matrix (Fin N) (Fin n) k)
    {D : Set (Φ → Fin n → ℕ)} (hD : ∀ d ∈ D, ∀ τ, d + Pi.single τ (Pi.single 0 1) ∈ D)
    (τ : Φ) (a : Fin N) :
    evalMulLeft z y (MvPolynomial.X ⟨τ, a, 0⟩) ∈ (evalMulLeftSubmodule z y D).leftOrder := by
  let M (d : Φ → Fin n → ℕ) : Submodule k (MvPolynomial (Σ _ : Φ, Fin N × Fin n) k) :=
    multiDualWeylModule k (fun _ ↦ N) d
  -- multiplying by the variable maps the module of `d` into that of `d + Pi.single τ _`
  have hX : ∀ G ∈ ⨆ d ∈ D, M d, MvPolynomial.X ⟨τ, a, 0⟩ * G ∈ ⨆ d ∈ D, M d := by
    intro G hG
    refine (iSup₂_le (f := fun d (_ : d ∈ D) ↦ M d) fun d hd H hH ↦ ?_ :
      (⨆ d ∈ D, M d) ≤ (⨆ d ∈ D, M d).comap (LinearMap.mulLeft k (MvPolynomial.X ⟨τ, a, 0⟩))) hG
    have hmem : MvPolynomial.X ⟨τ, a, 0⟩ * H ∈ M (Pi.single τ (Pi.single 0 1) + d) :=
      SetLike.mul_mem_graded (A := M) (X_mem_multiDualWeylModule τ a) hH
    rw [add_comm] at hmem
    exact le_iSup₂ (f := fun d (_ : d ∈ D) ↦ M d) _ (hD d hd τ) hmem
  rw [Submodule.mem_leftOrder_iff]
  rintro _ ⟨F, hF, rfl⟩
  -- `(evalMulLeft z y).toLinearMap` applies `evalMulLeft z y` by definition
  exact ⟨_, hX F hF, map_mul (evalMulLeft z y) _ _⟩

end Eval

section Density

variable [CompactSpace X] [NormedField k] [IsUltrametricDist k] [DecidableEq Φ] [NeZero n]

/-- **Density criterion.** Let `k` be an ultrametric normed field, `X` compact, `L` a subfield of
`k` containing every entry of `z`, and `v` a family linearly independent over `L` that is the first
column of every `y τ`. If `D` is stable under raising the degree of the first column, a continuous
`φ` that agrees on every fiber of `z` with some member of `evalMulLeftSubmodule z y D` lies in its
closure. -/
theorem mem_topologicalClosure_evalMulLeftSubmodule (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) {D : Set (Φ → Fin n → ℕ)}
    (hD : ∀ d ∈ D, ∀ τ, d + Pi.single τ (Pi.single 0 1) ∈ D) {L : Subfield k}
    (hL : ∀ γ τ i j, z γ τ i j ∈ L) {v : Fin N → k} (hv : LinearIndependent L v)
    (hy : ∀ τ b, y τ b 0 = v b) (φ : C(X, k))
    (h_fiber : ∀ a, ∃ d ∈ evalMulLeftSubmodule z y D, ∀ x, z x = z a → φ x = d x) :
    φ ∈ (evalMulLeftSubmodule z y D).topologicalClosure := by
  -- the rows of `z` over `L`, indexed by a place and a row
  let zL : X → Matrix (Φ × Fin N) (Fin N) L := fun γ p b ↦ ⟨z γ p.1 p.2 b, hL γ p.1 p.2 b⟩
  refine ContinuousMap.mem_topologicalClosure_of_linearIndependent_multipliers _ zL hv
    (fun p ↦ ⟨_, evalMulLeft_X_mem_leftOrder z y hD p.1 p.2, fun γ ↦ ?_⟩) φ fun a ↦ ?_
  · simp [zL, Matrix.mul_apply, hy]
  · obtain ⟨d, hd, h⟩ := h_fiber a
    -- equal matrices over `L` have equal entries in `k`
    exact ⟨d, hd, fun x hx ↦ h x (funext fun τ ↦ Matrix.ext fun i j ↦
      congrArg Subtype.val (congrFun (congrFun hx (τ, i)) j))⟩

end Density

end TauCeti.DualWeylModule
