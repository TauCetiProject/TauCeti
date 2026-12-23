/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic


/-!
# Sums over the rational vectors of one norm

Let `E` be a CM field and `G_f` the finite adelic unitary group of the standard definite form of
rank `n′`. For a function `Φ₀` on `𝔸_f^{n′}` and `α ∈ E`, the **sum over the rational vectors of
norm `α`** is the function `σ(g) = ∑_{x ∈ E^{n′}, x* x = α} Φ₀(g⁻¹ x)` on `G_f`, the function
whose class sum Siegel's formula computes
(`ShortGRH/SiegelWeilAndRallisFormulasOnUnitaryGroups` §3.3 (a)).
This file defines it, with its analogue for `n′ × p` matrices with `ξ* ξ = α`, and shows that it
is left invariant under the rational points and right invariant under the elements fixing `Φ₀`.

## Main definitions

* `TauCeti.normVectorSum`: `σ(g) = ∑_{x* x = α} Φ₀(g⁻¹ x)`.
* `TauCeti.normMatrixSum`: `g ↦ ∑_{ξ* ξ = α} Φ₀(g⁻¹ ξ)` over the rational `n′ × p` matrices.
* `TauCeti.matrixNorm`: the norm `ξ* ξ ∈ E⁺` of a rational `n′ × 1` matrix.

## Main results

* `TauCeti.normMatrixSum_mul_left`, `TauCeti.normMatrixSum_mul_right`: the invariances.
* `TauCeti.normVectorSum_eq_normMatrixSum`: vectors are `n′ × 1` matrices.

## Attribution

Adapted from the vector sums of `classSum_eq_mul_normDensity` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing
open TauCeti.GlobalNumberFields

namespace TauCeti

open FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

section Matrices

variable {n' p : Type*} [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p]

open Classical in
variable (n' p) in
/-- The **sum over the rational matrices of norm `α`**: on `G_f`, the function
`g ↦ ∑_{ξ ∈ E^{n′ × p}, ξ* ξ = α} Φ₀(g⁻¹ ξ)`, with `α` read as a scalar `p × p` matrix. -/
def normMatrixSum (Φ₀ : (n' × p → 𝔸ᶠ[E]) → ℂ) (α : E) (g : finiteAdelicUnitaryGroup E n') : ℂ :=
  ∑' ξ : Matrix n' p E, if ξᴴ * ξ = α • (1 : Matrix p p E) then
    Φ₀ (fun ij ↦ ((((g : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
      ξ.map (algebraMap E 𝔸ᶠ[E])) ij.1 ij.2) else 0

open Classical in
/-- The defining formula of `normMatrixSum`. -/
theorem normMatrixSum_def (Φ₀ : (n' × p → 𝔸ᶠ[E]) → ℂ) (α : E)
    (g : finiteAdelicUnitaryGroup E n') :
    normMatrixSum n' p Φ₀ α g = ∑' ξ : Matrix n' p E, if ξᴴ * ξ = α • (1 : Matrix p p E) then
      Φ₀ (fun ij ↦ ((((g : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
        ξ.map (algebraMap E 𝔸ᶠ[E])) ij.1 ij.2) else 0 :=
  (rfl)

/-- The sum over the rational matrices of norm `α` is left invariant under the rational points of
the standard space. -/
theorem normMatrixSum_mul_left (Φ₀ : (n' × p → 𝔸ᶠ[E]) → ℂ) (α : E)
    {γ : finiteAdelicUnitaryGroup E n'}
    (hγ : γ ∈ (FramedHermitianSpace.standard E n').finiteRationalPoints)
    (g : finiteAdelicUnitaryGroup E n') :
    normMatrixSum n' p Φ₀ α (γ * g) = normMatrixSum n' p Φ₀ α g := by
  rw [finiteRationalPoints_def, MonoidHom.mem_range] at hγ
  obtain ⟨γ₀, rfl⟩ := hγ
  classical
  have hγ₀ : star ((γ₀ : GL n' E) : Matrix n' n' E) * ((γ₀ : GL n' E) : Matrix n' n' E) = 1 := by
    simpa using mem_unitaryGroupOf_iff.1 γ₀.property
  -- reindex by `ξ ↦ γ₀ ξ`
  let e : Matrix n' p E ≃ Matrix n' p E :=
    { toFun := fun ξ ↦ ((γ₀ : GL n' E) : Matrix n' n' E) * ξ
      invFun := fun ξ ↦ (((γ₀ : GL n' E)⁻¹ : GL n' E) : Matrix n' n' E) * ξ
      left_inv := fun ξ ↦ by simp [← Matrix.mul_assoc]
      right_inv := fun ξ ↦ by simp [← Matrix.mul_assoc] }
  rw [normMatrixSum_def, normMatrixSum_def, ← e.tsum_eq]
  refine tsum_congr fun ξ ↦ ?_
  have hn : (e ξ)ᴴ * e ξ = ξᴴ * ξ := by
    simp only [e, Equiv.coe_fn_mk, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ ((γ₀ : GL n' E) : Matrix n' n' E), ← star_eq_conjTranspose, hγ₀,
      Matrix.one_mul]
  have hX : (((((FramedHermitianSpace.standard E n').finiteRationalEmbedding γ₀ * g :
      finiteAdelicUnitaryGroup E n') : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
        (e ξ).map (algebraMap E 𝔸ᶠ[E]) =
      (((g : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *
        ξ.map (algebraMap E 𝔸ᶠ[E]) := by
    simp only [e, Equiv.coe_fn_mk, Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul,
      coe_finiteRationalEmbedding, frame_standard, Prod.snd_one, inv_one, one_mul, mul_one,
      Matrix.map_mul, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, show ((γ₀ : GL n' E) : Matrix n' n' E).map (algebraMap E 𝔸ᶠ[E]) =
      ((GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ₀ : GL n' E) : GL n' 𝔸ᶠ[E]) :
        Matrix n' n' 𝔸ᶠ[E]) from rfl, Units.inv_mul, Matrix.one_mul]
  rw [hn, hX]

/-- The sum over the rational matrices of norm `α` is right invariant under every element
fixing `Φ₀`. -/
theorem normMatrixSum_mul_right (Φ₀ : (n' × p → 𝔸ᶠ[E]) → ℂ) (α : E)
    {k : finiteAdelicUnitaryGroup E n'}
    (hk : ∀ X : Matrix n' p 𝔸ᶠ[E],
      Φ₀ (fun ij ↦ ((((k : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) * X) ij.1 ij.2) =
        Φ₀ (fun ij ↦ X ij.1 ij.2))
    (g : finiteAdelicUnitaryGroup E n') :
    normMatrixSum n' p Φ₀ α (g * k) = normMatrixSum n' p Φ₀ α g := by
  classical
  rw [normMatrixSum_def, normMatrixSum_def]
  refine tsum_congr fun ξ ↦ ?_
  simp only [Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, hk]

end Matrices

section Vectors

variable {n' : Type*} [Fintype n'] [DecidableEq n']

open Classical in
variable (n') in
/-- The **sum over the rational vectors of norm `α`**: on `G_f`, the function
`g ↦ ∑_{x ∈ E^{n′}, x* x = α} Φ₀(g⁻¹ x)`. -/
def normVectorSum (Φ₀ : (n' → 𝔸ᶠ[E]) → ℂ) (α : E) (g : finiteAdelicUnitaryGroup E n') : ℂ :=
  ∑' x : n' → E, if star x ⬝ᵥ x = α then
    Φ₀ ((((g : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *ᵥ
      fun i ↦ algebraMap E 𝔸ᶠ[E] (x i)) else 0

open Classical in
/-- The defining formula of `normVectorSum`. -/
theorem normVectorSum_def (Φ₀ : (n' → 𝔸ᶠ[E]) → ℂ) (α : E)
    (g : finiteAdelicUnitaryGroup E n') :
    normVectorSum n' Φ₀ α g = ∑' x : n' → E, if star x ⬝ᵥ x = α then
      Φ₀ ((((g : GL n' 𝔸ᶠ[E])⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) *ᵥ
        fun i ↦ algebraMap E 𝔸ᶠ[E] (x i)) else 0 :=
  (rfl)

/-- The sum over the rational vectors of norm `α` is the sum over the rational `n′ × 1` matrices
of norm `α`. -/
theorem normVectorSum_eq_normMatrixSum (Φ₀ : (n' → 𝔸ᶠ[E]) → ℂ) (α : E)
    (g : finiteAdelicUnitaryGroup E n') :
    normVectorSum n' Φ₀ α g = normMatrixSum n' Unit (fun y ↦ Φ₀ fun i ↦ y (i, ())) α g := by
  classical
  let e : (n' → E) ≃ Matrix n' Unit E :=
    { toFun := fun x i _ ↦ x i
      invFun := fun ξ i ↦ ξ i ()
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he (x : n' → E) (i : n') (j : Unit) : e x i j = x i := rfl
  have hiff (x : n' → E) : (e x)ᴴ * e x = α • (1 : Matrix Unit Unit E) ↔ star x ⬝ᵥ x = α := by
    constructor
    · intro h
      simpa [he, Matrix.mul_apply, dotProduct] using congrFun (congrFun h ()) ()
    · intro h
      ext i j
      simp [he, Matrix.mul_apply, dotProduct, ← h]
  rw [normVectorSum_def]
  rw [normMatrixSum_def, ← e.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  simp only [hiff]
  split_ifs
  · congr 1
  · rfl

end Vectors

section Norm

variable {n' : Type*} [Fintype n']

/-- The **norm `ξ* ξ` of a rational `n′ × 1` matrix**, as an element of `E⁺`. -/
def matrixNorm {p : Type*} [Unique p] (ξ : Matrix n' p E) : maximalRealSubfield E :=
  ⟨(ξᴴ * ξ) default default, (IsCMField.complexConj_eq_self_iff (K := E) _).1 (by
    rw [← IsCMField.star_eq_complexConj]
    exact (isHermitian_conjTranspose_mul_self ξ).apply default default)⟩

/-- The norm of a rational `n′ × 1` matrix `ξ` is the entry of `ξ* ξ`. -/
theorem coe_matrixNorm {p : Type*} [Unique p] (ξ : Matrix n' p E) :
    (matrixNorm ξ : E) = (ξᴴ * ξ) default default :=
  (rfl)

/-- `ξ* ξ` is the scalar `α` exactly when the norm of `ξ` is `α`. -/
theorem conjTranspose_mul_self_eq_smul_one_iff {p : Type*} [DecidableEq p] [Unique p]
    (ξ : Matrix n' p E) (α : maximalRealSubfield E) :
    ξᴴ * ξ = (α : E) • (1 : Matrix p p E) ↔ matrixNorm ξ = α := by
  rw [← Subtype.coe_inj, coe_matrixNorm]
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    ext i j
    rw [Subsingleton.elim i default, Subsingleton.elim j default, h]
    simp

end Norm

end TauCeti
