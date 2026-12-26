/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Field-isomorphism functoriality in Green's Hall algebra

A field isomorphism `σ : k₁ ≃+* k₂` acts entrywise on matrices via `TauCeti.SimilarityClass.map σ`
and induces a `ℂ`-algebra isomorphism
`TauCeti.HallAlgebra.map σ : HallAlgebra k₁ ≃ₐ[ℂ] HallAlgebra k₂`.

## Main definitions and results

* `TauCeti.HallAlgebra.map`: the induced `ℂ`-algebra isomorphism
  `HallAlgebra k₁ ≃ₐ[ℂ] HallAlgebra k₂`.
* `TauCeti.HallAlgebra.map_apply`, `TauCeti.HallAlgebra.map_apply_map`,
  `TauCeti.HallAlgebra.map_refl`, `TauCeti.HallAlgebra.map_trans`, `TauCeti.HallAlgebra.map_symm`:
  evaluation and functoriality simp lemmas for `HallAlgebra.map`.
* `TauCeti.HallAlgebra.toClassFunction_map`, `TauCeti.HallAlgebra.map_constOne`,
  `TauCeti.HallAlgebra.map_rankPart`, `TauCeti.HallAlgebra.map_moebius`: compatibility of
  `HallAlgebra.map` with restriction to `GL_n`, `constOne`, `rankPart`, and `moebius`.
* `TauCeti.HallAlgebra.map_eigenvalueSum`, `TauCeti.HallAlgebra.map_greenCuspidal`: for ring
  maps `φ : K₂ →+* K₁` and `ψ : K₁ →+* K₂` extending `σ⁻¹` and `σ`, `HallAlgebra.map σ` sends the
  eigenvalue sum `β_η` and Green's cuspidal function `C_η` to `β_{η ∘ φ}` and `C_{η ∘ φ}`.

## Provenance

* Adapted from `New.evalGL_labelChar_map` in `src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean`
  of `grh-lean` (https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  extracting the general field-isomorphism functoriality `HallAlgebra k₁ ≃ₐ[ℂ] HallAlgebra k₂`
  and its compatibility with `toClassFunction`, `constOne`, `rankPart`, and `moebius`.
-/

public section

open Module

namespace TauCeti

namespace HallAlgebra

open SimilarityClass

variable {k₁ k₂ : Type*} [Field k₁] [Field k₂]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The `ℂ`-algebra isomorphism `HallAlgebra k₁ ≃ₐ[ℂ] HallAlgebra k₂` induced by a field
isomorphism `σ : k₁ ≃+* k₂`. -/
noncomputable def map (σ : k₁ ≃+* k₂) : HallAlgebra k₁ ≃ₐ[ℂ] HallAlgebra k₂ where
  toFun F c := F (SimilarityClass.map σ.symm c)
  invFun F c := F (SimilarityClass.map σ c)
  left_inv F := ext fun c ↦ by simp
  right_inv F := ext fun c ↦ by simp
  map_add' F H := ext fun c ↦ by simp [add_apply]
  map_smul' a F := ext fun c ↦ by simp [smul_apply]
  map_mul' F H := ext fun ⟨n, M⟩ ↦ by
    -- Pick a matrix representative `M` and transport its invariant-subspace sum along
    -- `LinearEquiv.piCongrRightₛₗ`.
    obtain ⟨M, rfl⟩ := ConjClasses.mk_surjective M
    let M₁ : Matrix (Fin n) (Fin n) k₁ := M.map σ.symm
    let g₁ : Module.End k₁ (Fin n → k₁) := M₁.mulVecLin
    let g₂ : Module.End k₂ (Fin n → k₂) := (M₁.map σ).mulVecLin
    have hM : M₁.map σ = M := by ext i j; simp [M₁]
    have h1 : SimilarityClass.map σ.symm ⟨n, ConjClasses.mk M⟩ = ofEnd g₁ := by
      rw [← ofEnd_mulVecLin, map_ofEnd_mulVecLin]
    have h2 : (⟨n, ConjClasses.mk M⟩ : SimilarityClass k₂) = ofEnd g₂ := by simp [g₂, hM]
    rw [h1, h2, mul_ofEnd, mul_ofEnd]
    let e := LinearEquiv.piCongrRightₛₗ fun _ : Fin n ↦ σ.toSemilinearEquiv
    let he : ∀ x, e (g₁ x) = g₂ (e x) := Matrix.piCongrRightₛₗ_mulVecLin σ M₁
    let eInv := Module.End.invtSubmoduleEquiv e he
    refine (finsum_congr fun W ↦ ?_).trans (finsum_comp_equiv eInv)
    have hR := map_ofEnd_invtRestrict e he W
    have hQ := map_ofEnd_invtQuot e he W
    simp [← hR, ← hQ]

/-- Evaluating `HallAlgebra.map σ F` at `c` evaluates `F` at `SimilarityClass.map σ.symm c`. -/
@[simp]
theorem map_apply (σ : k₁ ≃+* k₂) (F : HallAlgebra k₁) (c : SimilarityClass k₂) :
    map σ F c = F (SimilarityClass.map σ.symm c) := by rfl

/-- Evaluating `HallAlgebra.map σ F` at `SimilarityClass.map σ c` recovers `F c`.
Not tagged `@[simp]` because `map_apply` together with `SimilarityClass.map_symm_map`
already simplifies the left-hand side to `F c` (tagging it would fail `simpNF`). -/
theorem map_apply_map (σ : k₁ ≃+* k₂) (F : HallAlgebra k₁) (c : SimilarityClass k₁) :
    map σ F (SimilarityClass.map σ c) = F c := by
  simp

/-- `HallAlgebra.map` sends the identity ring isomorphism to the identity algebra equivalence. -/
@[simp]
theorem map_refl : map (RingEquiv.refl k₁) = AlgEquiv.refl := by
  ext F c
  simp

/-- `HallAlgebra.map` respects composition of field isomorphisms. -/
@[simp]
theorem map_trans {k₃ : Type*} [Field k₃] (σ : k₁ ≃+* k₂) (τ : k₂ ≃+* k₃) :
    map (σ.trans τ) = (map σ).trans (map τ) := by
  ext F c
  simp [RingEquiv.symm_trans]

/-- The inverse of `HallAlgebra.map σ` is `HallAlgebra.map σ.symm`. -/
@[simp]
theorem map_symm (σ : k₁ ≃+* k₂) : (map σ).symm = map σ.symm :=
  AlgEquiv.ext fun _ ↦ ext fun _ ↦ by rfl

/-- `HallAlgebra.map σ` commutes with restriction to `GL_n`. -/
theorem toClassFunction_map (σ : k₁ ≃+* k₂) (F : HallAlgebra k₁)
    {n : Type*} [Fintype n] [DecidableEq n] (g : Matrix.GeneralLinearGroup n k₁) :
    ((map σ F).toClassFunction n).val (g.map (σ : k₁ →+* k₂)) = (F.toClassFunction n).val g := by
  rw [toClassFunction_apply, toClassFunction_apply, Matrix.toLin'_apply', Matrix.toLin'_apply']
  have hg : ((g.map (σ : k₁ →+* k₂) : Matrix.GeneralLinearGroup n k₂) : Matrix n n k₂) =
      (g : Matrix n n k₁).map σ := by
    ext i j
    simp [Matrix.GeneralLinearGroup.map_apply]
  rw [hg, ← map_ofEnd_mulVecLin, map_apply_map]

/-- `HallAlgebra.map σ` preserves `constOne`. -/
@[simp]
theorem map_constOne (σ : k₁ ≃+* k₂) : map σ (constOne : HallAlgebra k₁) = constOne :=
  ext fun c ↦ by simp [constOne_apply]

/-- `HallAlgebra.map σ` commutes with `rankPart n`. -/
@[simp]
theorem map_rankPart (σ : k₁ ≃+* k₂) (n : ℕ) (F : HallAlgebra k₁) :
    map σ (rankPart n F) = rankPart n (map σ F) :=
  ext fun c ↦ by simp [rankPart_apply]

/-- `HallAlgebra.map σ` preserves `moebius`. -/
@[simp]
theorem map_moebius [Finite k₁] [Finite k₂] (σ : k₁ ≃+* k₂) :
    map σ (moebius : HallAlgebra k₁) = moebius := by
  have h : (constOne : HallAlgebra k₂) * map σ moebius = 1 := by
    rw [← map_constOne σ, ← map_mul (map σ), constOne_mul_moebius, map_one]
  calc map σ (moebius : HallAlgebra k₁)
      = moebius * (constOne * map σ moebius) := by rw [← mul_assoc, moebius_mul_constOne, one_mul]
    _ = moebius := by rw [h, mul_one]

section Green

variable {K₁ K₂ : Type*} [Field K₁] [Field K₂] [Algebra k₁ K₁] [Algebra k₂ K₂] (σ : k₁ ≃+* k₂)
  {φ : K₂ →+* K₁} (hφ : ∀ a, φ (algebraMap k₂ K₂ a) = algebraMap k₁ K₁ (σ.symm a))
  {ψ : K₁ →+* K₂} (hψ : ∀ a, ψ (algebraMap k₁ K₁ a) = algebraMap k₂ K₂ (σ a))

include hφ hψ

/-- Transport of an eigenvalue sum: if the ring maps `φ : K₂ →+* K₁` and `ψ : K₁ →+* K₂` extend
`σ⁻¹` and `σ` for `σ : k₁ ≃+* k₂`, then `HallAlgebra.map σ` sends `β_η` to `β_{η ∘ φ}`, since `φ`
carries the eigenvalues in `K₂` of a class over `k₂` to those in `K₁` of its image under `σ⁻¹`.
The map `ψ` only bounds the number of these eigenvalues; neither map needs to be surjective, so
both may be Frobenius endomorphisms. -/
theorem map_eigenvalueSum (η : K₁ → ℂ) :
    map σ (eigenvalueSum K₁ η) = eigenvalueSum K₂ (η ∘ φ) := by
  classical
  ext c
  set f := c.charpoly
  have h₁ : (f.map (σ.symm : k₂ →+* k₁)).map (algebraMap k₁ K₁) =
      (f.map (algebraMap k₂ K₂)).map φ := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a ↦ (hφ a).symm
  have h₂ : ((f.map (σ.symm : k₂ →+* k₁)).map (algebraMap k₁ K₁)).map ψ =
      f.map (algebraMap k₂ K₂) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a ↦ by simp [hψ]
  -- `φ` maps the roots in `K₂` into the roots in `K₁`, and `ψ` maps them back, so the injective
  -- `φ` matches them with multiplicity.
  have h_le : (f.aroots K₂).map φ ≤ (f.map (σ.symm : k₂ →+* k₁)).aroots K₁ := by
    rw [Polynomial.aroots_def, Polynomial.aroots_def, h₁]
    exact Polynomial.map_roots_le_of_injective _ φ.injective
  have h_ge : ((f.map (σ.symm : k₂ →+* k₁)).aroots K₁).map ψ ≤ f.aroots K₂ := by
    have h := Polynomial.map_roots_le_of_injective
      ((f.map (σ.symm : k₂ →+* k₁)).map (algebraMap k₁ K₁)) ψ.injective
    rwa [h₂] at h
  have h_roots : (f.map (σ.symm : k₂ →+* k₁)).aroots K₁ = (f.aroots K₂).map φ :=
    (Multiset.eq_of_le_of_card_le h_le (by simpa using Multiset.card_le_card h_ge)).symm
  simp [eigenvalueSum_apply, f, h_roots, Multiset.map_map]

/-- Transport of Green's cuspidal function: if the ring maps `φ : K₂ →+* K₁` and `ψ : K₁ →+* K₂`
extend `σ⁻¹` and `σ` for `σ : k₁ ≃+* k₂`, then `HallAlgebra.map σ` sends `C_η` to `C_{η ∘ φ}`. -/
theorem map_greenCuspidal [Finite k₁] [Finite k₂] (η : K₁ → ℂ) :
    map σ (greenCuspidal K₁ η) = greenCuspidal K₂ (η ∘ φ) := by
  let F : HallAlgebra k₁ := fun c ↦ eigenvalueSum K₁ η c * moebius c
  rw [greenCuspidal_eq_mul_constOne K₁ η (F := F) fun _ ↦ rfl,
    greenCuspidal_eq_mul_constOne K₂ (η ∘ φ) (F := map σ F) fun c ↦ ?_, map_mul,
    map_constOne]
  rw [← map_eigenvalueSum σ hφ hψ, ← map_moebius σ, map_apply, map_apply, map_apply]

end Green

end HallAlgebra

end TauCeti
