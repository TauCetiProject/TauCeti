/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.LinearAlgebra.Eigenspace.Scale
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Scaling an eigenbasis of a Lie endomorphism

Let `K` be an algebra over a field `k`, `N` a `K`-linear endomorphism of a Lie algebra `L` over
`K` preserving brackets, and `b` a basis of eigenvectors of `N` with eigenvalues `ν` in `k`. The
bracket of eigenvectors of eigenvalues `s` and `t` is an eigenvector of eigenvalue `s t`, so for a
multiplicative function `F`, the scaling `Module.Basis.scale b ν F` of each eigenvector of
eigenvalue `s` by `F s` preserves brackets. For a complex Lie algebra and nonzero real eigenvalues,
`F = √|·|` gives a Lie automorphism of `L`.

## Main definitions

* `Module.Basis.sqrtAbsLieEquiv`: the Lie automorphism scaling each eigenvector of eigenvalue
  `ν ≠ 0` by `√|ν|`.

## Main results

* `Module.Basis.scale_lie`: the scaling of an eigenbasis of a bracket-preserving endomorphism by a
  multiplicative function of the eigenvalues preserves brackets.
* `Module.Basis.sqrtAbsLieEquiv_apply_of_eigenvector` and
  `Module.Basis.sqrtAbsLieEquiv_symm_apply_of_eigenvector`: `sqrtAbsLieEquiv` and its inverse act
  on an eigenvector of eigenvalue `μ` by `√|μ|` and `(√|μ|)⁻¹`.
-/

public section

namespace Module.Basis

section ScaleLie

variable {ι k K L : Type*} [Field k] [CommRing K] [IsDomain K] [Algebra k K] [LieRing L]
  [LieAlgebra K L] (b : Basis ι K L) (ν : ι → k) {N : L →ₗ[K] L}
  (hb : ∀ i, N (b i) = algebraMap k K (ν i) • b i)
include hb

/-- **Scaling an eigenbasis of a bracket-preserving endomorphism preserves brackets.** If `b` is a
basis of eigenvectors of a bracket-preserving `N` with eigenvalues `ν` and `F` is multiplicative,
then `b.scale ν F` preserves brackets. -/
theorem scale_lie (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (F : k → k)
    (hF : ∀ s t, F (s * t) = F s * F t) (x y : L) :
    b.scale ν F ⁅x, y⁆ = ⁅b.scale ν F x, b.scale ν F y⁆ := by
  have hx : x ∈ Submodule.span K (Set.range b) := b.mem_span x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have hy : y ∈ Submodule.span K (Set.range b) := b.mem_span y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      have hv : N ⁅b i, b j⁆ = algebraMap k K (ν i * ν j) • ⁅b i, b j⁆ := by
        rw [hN, hb, hb, smul_lie, lie_smul, smul_smul, map_mul]
      rw [b.scale_apply_of_eigenvector ν hb F hv, scale_apply_basis, scale_apply_basis, smul_lie,
        lie_smul, smul_smul, hF, map_mul]
    | zero => simp
    | add y y' _ _ hy hy' => rw [lie_add, map_add, hy, hy', map_add, lie_add]
    | smul a y _ hy => rw [lie_smul, map_smul, hy, map_smul, lie_smul]
  | zero => simp
  | add x x' _ _ hx hx' => rw [add_lie, map_add, hx, hx', map_add, add_lie]
  | smul a x _ hx => rw [smul_lie, map_smul, hx, map_smul, smul_lie]

end ScaleLie

section SqrtAbs

variable {ι L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Basis ι ℂ L) (ν : ι → ℝ)
  {N : L →ₗ[ℂ] L} (hb : ∀ i, N (b i) = (ν i : ℂ) • b i)
include hb

/-- The eigenbasis hypothesis with the real eigenvalues mapped by `algebraMap ℝ ℂ`. -/
private theorem apply_eq_algebraMap_smul (i : ι) : N (b i) = algebraMap ℝ ℂ (ν i) • b i := by
  rw [Complex.coe_algebraMap, hb]

/-- The Lie automorphism scaling each eigenvector of eigenvalue `ν ≠ 0` of a bracket-preserving
endomorphism `N` by `√|ν|`, for an eigenbasis `b` of `N`: the basis equivalence from `b` to its
rescaling by `√|ν i|`. -/
noncomputable def sqrtAbsLieEquiv (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0) :
    L ≃ₗ⁅ℂ⁆ L :=
  have hw (i : ι) : IsUnit (algebraMap ℝ ℂ √|ν i|) :=
    ((map_ne_zero _).mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hν i))).ne').isUnit
  { b.equiv (b.isUnitSMul hw) (Equiv.refl ι) with
    map_lie' {x y} := by
      simpa only [LinearEquiv.toFun_eq_coe, b.equiv_isUnitSMul_apply ν (fun t ↦ √|t|) hw] using
        b.scale_lie ν (b.apply_eq_algebraMap_smul ν hb) hN _
          (fun s t ↦ by rw [abs_mul, Real.sqrt_mul (abs_nonneg s)]) x y }

variable (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0)

/-- `sqrtAbsLieEquiv` is the scaling by `√|·|`. -/
@[simp]
theorem sqrtAbsLieEquiv_apply (x : L) :
    b.sqrtAbsLieEquiv ν hb hN hν x = b.scale ν (fun t ↦ √|t|) x :=
  b.equiv_isUnitSMul_apply ν (fun t ↦ √|t|) _ x

/-- The inverse of `sqrtAbsLieEquiv` is the scaling by `(√|·|)⁻¹`. -/
@[simp]
theorem sqrtAbsLieEquiv_symm_apply (x : L) :
    (b.sqrtAbsLieEquiv ν hb hN hν).symm x = b.scale ν (fun t ↦ (√|t|)⁻¹) x := by
  have h : ((b.sqrtAbsLieEquiv ν hb hN hν).symm.toLinearEquiv : L →ₗ[ℂ] L) =
      b.scale ν fun t ↦ (√|t|)⁻¹ := b.ext fun i ↦ by
    rw [LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv, LieEquiv.symm_apply_eq, scale_apply_basis,
      map_smul, sqrtAbsLieEquiv_apply, scale_apply_basis, smul_smul, ← map_mul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (abs_pos.mpr (hν i))).ne', map_one, one_smul]
  exact LinearMap.congr_fun h x

/-- `sqrtAbsLieEquiv` scales an eigenvector of eigenvalue `μ` by `√|μ|`. -/
theorem sqrtAbsLieEquiv_apply_of_eigenvector {v : L} {μ : ℝ} (hv : N v = (μ : ℂ) • v) :
    b.sqrtAbsLieEquiv ν hb hN hν v = ((√|μ| : ℝ) : ℂ) • v := by
  rw [sqrtAbsLieEquiv_apply, b.scale_apply_of_eigenvector ν (b.apply_eq_algebraMap_smul ν hb) _
    (by rwa [Complex.coe_algebraMap]), Complex.coe_algebraMap]

/-- The inverse of `sqrtAbsLieEquiv` scales an eigenvector of eigenvalue `μ` by `(√|μ|)⁻¹`. -/
theorem sqrtAbsLieEquiv_symm_apply_of_eigenvector {v : L} {μ : ℝ} (hv : N v = (μ : ℂ) • v) :
    (b.sqrtAbsLieEquiv ν hb hN hν).symm v = (((√|μ|)⁻¹ : ℝ) : ℂ) • v := by
  rw [sqrtAbsLieEquiv_symm_apply,
    b.scale_apply_of_eigenvector ν (b.apply_eq_algebraMap_smul ν hb) _
    (by rwa [Complex.coe_algebraMap]), Complex.coe_algebraMap]

end SqrtAbs

end Module.Basis
