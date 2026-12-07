/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Polynomial.Module.AEval
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Conjugacy descent for `GL_n` over finite field extensions

Two elements of `GL_n(k₀)` that become conjugate in `GL_n(k')` over a finite field extension
`k₀ ⊆ k'` are already conjugate in `GL_n(k₀)`. The proof restricts scalars of the associated
`k'[X]`-module `Module.AEval'` to `k₀[X]`, identifies it with `[k' : k₀]` copies of the base
evaluation module (`Matrix.GeneralLinearGroup.nonempty_aeval_map_linearEquiv_fun`), and cancels
the direct-power factor by Krull-Schmidt (`TauCeti.nonempty_linearEquiv_of_fun_linearEquiv`).

## Main results

* `Matrix.GeneralLinearGroup.nonempty_aeval_map_linearEquiv_fun`: restriction of scalars of
  `Module.AEval'` along a finite field extension `k₀ ⊆ k'` decomposes into `[k' : k₀]` copies of
  the base evaluation module.
* `Matrix.GeneralLinearGroup.isConj_of_isConj_map`: conjugacy in `GL_n(k')` implies conjugacy in
  `GL_n(k₀)` for a finite field extension `k₀ ⊆ k'`.
* `Matrix.GeneralLinearGroup.isConj_map_iff`: two elements of `GL_n(k₀)` are conjugate in
  `GL_n(k')` if and only if they are conjugate in `GL_n(k₀)`.
-/

public section

open Matrix Module Polynomial TauCeti

namespace Matrix.GeneralLinearGroup

variable {k₀ k' n : Type*} [Field k₀] [Field k'] [Algebra k₀ k'] [Module.Finite k₀ k']
  [Fintype n] [DecidableEq n]

/-- Restricting scalars of the polynomial evaluation module of `γ.map (algebraMap k₀ k')` from
`k'[X]` to `k₀[X]` yields `Module.finrank k₀ k'` copies of `AEval' γ.mulVecLin`. -/
theorem nonempty_aeval_map_linearEquiv_fun (γ : GL n k₀) :
    Nonempty (AEval' (((γ.map (algebraMap k₀ k') : GL n k') :
        Matrix n n k').mulVecLin.restrictScalars k₀)
      ≃ₗ[k₀[X]] (Fin (Module.finrank k₀ k') → AEval' (γ : Matrix n n k₀).mulVecLin)) := by
  let b := Module.finBasis k₀ k'
  let d := Module.finrank k₀ k'
  let coordEquiv : (n → k') ≃ₗ[k₀] (Fin d → n → k₀) :=
    { toFun := fun v j i ↦ b.equivFun (v i) j, invFun := fun w i ↦ b.equivFun.symm fun j ↦ w j i,
      map_add' := fun _ _ ↦ by ext j i; simp, map_smul' := fun _ _ ↦ by ext j i; simp,
      left_inv := fun _ ↦ by ext i; simp,
      right_inv := fun w ↦ by
        ext j i; exact congrFun (b.equivFun.apply_symm_apply fun j ↦ w j i) j }
  have hcoord_apply (v : n → k') (j : Fin d) (i : n) : coordEquiv v j i = b.equivFun (v i) j := rfl
  have hcoord (w : n → k') (j : Fin d) :
      coordEquiv (((γ.map (algebraMap k₀ k') : GL n k') :
          Matrix n n k').mulVecLin w) j =
        (γ : Matrix n n k₀).mulVecLin (coordEquiv w j) := by
    ext i
    simp [hcoord_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, ← Algebra.smul_def]
  let ψ : (n → k') ≃ₗ[k₀] (Fin d → AEval' (γ : Matrix n n k₀).mulVecLin) :=
    coordEquiv.trans (LinearEquiv.piCongrRight fun _ : Fin d ↦
      AEval'.of (γ : Matrix n n k₀).mulVecLin)
  refine ⟨LinearEquiv.ofAEval (((γ.map (algebraMap k₀ k') : GL n k') :
      Matrix n n k').mulVecLin.restrictScalars k₀) ψ fun w ↦ ?_⟩
  ext j
  simp only [ψ, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    Pi.smul_apply, AEval'.X_smul_of]
  exact congrArg (AEval'.of (γ : Matrix n n k₀).mulVecLin) (hcoord w j)

/-- Two elements of `GL_n(k₀)` that are conjugate in `GL_n(k')` for a finite field extension
`k₀ ⊆ k'` are already conjugate in `GL_n(k₀)`. -/
theorem isConj_of_isConj_map {γ₁ γ₂ : GL n k₀}
    (h : IsConj (γ₁.map (algebraMap k₀ k')) (γ₂.map (algebraMap k₀ k'))) : IsConj γ₁ γ₂ := by
  classical
  obtain ⟨P, hP⟩ := isConj_iff.mp h
  let f₁ : Module.End k₀ (n → k₀) := (γ₁ : Matrix n n k₀).mulVecLin
  let f₂ : Module.End k₀ (n → k₀) := (γ₂ : Matrix n n k₀).mulVecLin
  have hPmul : (P : Matrix n n k') * (γ₁.map (algebraMap k₀ k') : Matrix n n k') =
      (γ₂.map (algebraMap k₀ k') : Matrix n n k') * (P : Matrix n n k') := by
    have h' := congrArg (fun u : GL n k' ↦ (u : Matrix n n k')) (eq_mul_inv_iff_mul_eq.mp hP.symm)
    simpa [mul_assoc] using h'.symm
  let eP : (n → k') ≃ₗ[k₀] (n → k') :=
    (LinearEquiv.ofLinearMap (P : Matrix n n k').mulVecLin
      ((P⁻¹ : GL n k') : Matrix n n k').mulVecLin
      (by rw [← Matrix.mulVecLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.mulVecLin_one])).restrictScalars k₀
  obtain ⟨eG⟩ := AEval'.nonempty_linearEquiv_iff
    (f := ((γ₁.map (algebraMap k₀ k') : GL n k') : Matrix n n k').mulVecLin.restrictScalars k₀)
    (g := ((γ₂.map (algebraMap k₀ k') : GL n k') : Matrix n n k').mulVecLin.restrictScalars k₀)
    |>.mpr ⟨eP, fun v ↦ by
      simp only [eP, LinearEquiv.restrictScalars_apply, LinearEquiv.coe_ofLinearMap,
        LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPmul]⟩
  obtain ⟨e₁⟩ := nonempty_aeval_map_linearEquiv_fun (k' := k') γ₁
  obtain ⟨e₂⟩ := nonempty_aeval_map_linearEquiv_fun (k' := k') γ₂
  have : FiniteDimensional k₀ (AEval' f₁) := (AEval'.of f₁).finiteDimensional
  have : FiniteDimensional k₀ (AEval' f₂) := (AEval'.of f₂).finiteDimensional
  have : IsNoetherian k₀[X] (AEval' f₁) :=
    isNoetherian_of_tower k₀ (inferInstance : IsNoetherian k₀ (AEval' f₁))
  have : IsArtinian k₀[X] (AEval' f₁) :=
    isArtinian_of_tower k₀ (inferInstance : IsArtinian k₀ (AEval' f₁))
  have : IsArtinian k₀[X] (AEval' f₂) :=
    isArtinian_of_tower k₀ (inferInstance : IsArtinian k₀ (AEval' f₂))
  have : Nonempty (Fin (Module.finrank k₀ k')) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨e₀, he₀⟩ := AEval'.nonempty_linearEquiv_iff.mp
    (nonempty_linearEquiv_of_fun_linearEquiv (e₁.symm.trans (eG.trans e₂)))
  let Q : GL n k₀ :=
    ⟨LinearMap.toMatrix' e₀.toLinearMap, LinearMap.toMatrix' e₀.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]⟩
  have hcomp : e₀.toLinearMap.comp f₁ = f₂.comp e₀.toLinearMap := LinearMap.ext he₀
  have hQmul : (Q : Matrix n n k₀) * (γ₁ : Matrix n n k₀) =
      (γ₂ : Matrix n n k₀) * (Q : Matrix n n k₀) := by
    have hmat := congrArg LinearMap.toMatrix' hcomp
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp] at hmat
    simpa only [Q, f₁, f₂, Matrix.toMatrix'_mulVecLin] using hmat
  refine isConj_iff.mpr ⟨Q, Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul, hQmul, mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, mul_one]

/-- Two elements of `GL_n(k₀)` are conjugate in `GL_n(k')` for a finite field extension `k₀ ⊆ k'`
if and only if they are already conjugate in `GL_n(k₀)`. -/
theorem isConj_map_iff {γ₁ γ₂ : GL n k₀} :
    IsConj (γ₁.map (algebraMap k₀ k')) (γ₂.map (algebraMap k₀ k')) ↔ IsConj γ₁ γ₂ :=
  ⟨isConj_of_isConj_map, fun h ↦ (GeneralLinearGroup.map (algebraMap k₀ k')).map_isConj h⟩

end Matrix.GeneralLinearGroup
