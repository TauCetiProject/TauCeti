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
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Bilinear
import TauCeti.Algebra.Lie.Hom

/-!
# Scaling an eigenbasis of a Lie endomorphism

Let `K` be an algebra over a field `k`, `N` a `K`-linear endomorphism of a Lie algebra `L` over
`K` preserving brackets, and `b` a basis of eigenvectors of `N` with eigenvalues `ν` in `k`. The
bracket of eigenvectors of eigenvalues `s` and `t` is an eigenvector of eigenvalue `s t`, so for a
multiplicative function `F`, the scaling `Module.Basis.scale b ν F` of each eigenvector of
eigenvalue `s` by `F s` preserves brackets. When `F (ν i)` is a unit in `K` for every `i`, this
yields a Lie automorphism `Module.Basis.scaleLieEquiv`. For a complex Lie algebra and nonzero real
eigenvalues, `F = √|·|` gives `Module.Basis.sqrtAbsLieEquiv`.

## Main definitions

* `Module.Basis.scaleLieEquiv`: the Lie automorphism scaling each eigenvector of eigenvalue `ν` by
  a nonzero multiplicative function `F ν`.
* `Module.Basis.sqrtAbsLieEquiv`: the Lie automorphism scaling each eigenvector of eigenvalue
  `ν ≠ 0` by `√|ν|`.

## Main results

* `Module.Basis.scale_lie`: the scaling of an eigenbasis of a bracket-preserving endomorphism by a
  multiplicative function of the eigenvalues preserves brackets.
* `Module.Basis.scale_leibniz`: the scaling of an eigenbasis of a bracket-preserving endomorphism
  by a function turning products of eigenvalues into sums satisfies the Leibniz rule.
* `Module.Basis.scaleLieEquiv_apply`, `Module.Basis.scaleLieEquiv_symm_apply`,
  `Module.Basis.scaleLieEquiv_apply_of_eigenvector`, and
  `Module.Basis.scaleLieEquiv_symm_apply_of_eigenvector`: evaluation of `scaleLieEquiv` and its
  inverse on arbitrary elements and on eigenvectors.
* `Module.Basis.sqrtAbsLieEquiv_apply_of_eigenvector` and
  `Module.Basis.sqrtAbsLieEquiv_symm_apply_of_eigenvector`: `sqrtAbsLieEquiv` and its inverse act
  on an eigenvector of eigenvalue `μ` by `√|μ|` and `(√|μ|)⁻¹`.
-/

public section

namespace Module.Basis

section ScaleLie

attribute [local instance 100] LieRing.ofAssociativeRing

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
  let f := b.scale ν F
  have hbil : (LinearMap.llcomp K L L L f).comp (LieAlgebra.ad K L).toLinearMap =
      ((LieAlgebra.ad K L).toLinearMap.compl₂ f).comp f := by
    refine LinearMap.ext_basis b b fun i j ↦ ?_
    have hv : N ⁅b i, b j⁆ = algebraMap k K (ν i * ν j) • ⁅b i, b j⁆ := by
      rw [map_mul]
      exact ({ N with map_lie' {x y} := hN x y } : L →ₗ⁅K⁆ L).map_lie_of_apply_eq_smul (hb i) (hb j)
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.compl₂_apply,
      LieHom.coe_toLinearMap, LieAlgebra.ad_apply, f, b.scale_apply_of_eigenvector ν hb F hv,
      scale_apply_basis, hF, map_mul, smul_lie, lie_smul, smul_smul, mul_comm]
  exact LinearMap.congr_fun (LinearMap.congr_fun hbil x) y

/-- **Scaling an eigenbasis of a bracket-preserving endomorphism by a function additive on
eigenvalue products gives a Lie derivation.** If `b` is a basis of eigenvectors of a
bracket-preserving `N` with eigenvalues `ν` and `F (ν i * ν j) = F (ν i) + F (ν j)` for all
`i, j`, then `b.scale ν F` satisfies the Leibniz rule. -/
theorem scale_leibniz (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (F : k → k)
    (hF : ∀ i j, F (ν i * ν j) = F (ν i) + F (ν j)) (x y : L) :
    b.scale ν F ⁅x, y⁆ = ⁅x, b.scale ν F y⁆ - ⁅y, b.scale ν F x⁆ := by
  let f := b.scale ν F
  rw [sub_eq_add_neg, lie_skew (f x) y, add_comm]
  have hbil : (LinearMap.llcomp K L L L f).comp (LieAlgebra.ad K L).toLinearMap =
      (LieAlgebra.ad K L).toLinearMap.comp f + (LieAlgebra.ad K L).toLinearMap.compl₂ f := by
    refine LinearMap.ext_basis b b fun i j ↦ ?_
    have hv : N ⁅b i, b j⁆ = algebraMap k K (ν i * ν j) • ⁅b i, b j⁆ := by
      rw [map_mul]
      exact ({ N with map_lie' {x y} := hN x y } : L →ₗ⁅K⁆ L).map_lie_of_apply_eq_smul (hb i) (hb j)
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.add_apply,
      LinearMap.compl₂_apply, LieHom.coe_toLinearMap, LieAlgebra.ad_apply, f,
      b.scale_apply_of_eigenvector ν hb F hv, scale_apply_basis, hF i j, map_add, add_smul,
      smul_lie, lie_smul]
  exact LinearMap.congr_fun (LinearMap.congr_fun hbil x) y

/-- **Scaling an eigenbasis of a bracket-preserving endomorphism by a nonzero multiplicative
function gives a Lie automorphism.** If `b` is a basis of eigenvectors of a bracket-preserving `N`
with eigenvalues `ν`, `F` is multiplicative, and `F (ν i)` maps to a unit in `K` for all `i`,
then `b.scale ν F` is a Lie algebra automorphism of `L`. -/
noncomputable def scaleLieEquiv (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (F : k → k)
    (hF : ∀ s t, F (s * t) = F s * F t) (hw : ∀ i, IsUnit (algebraMap k K (F (ν i)))) :
    L ≃ₗ⁅K⁆ L :=
  { b.equiv (b.isUnitSMul hw) (Equiv.refl ι) with
    map_lie' {x y} := by
      simpa only [LinearEquiv.toFun_eq_coe, b.equiv_isUnitSMul_apply ν F hw] using
        b.scale_lie ν hb hN F hF x y }

section ScaleLieEquiv

variable (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (F : k → k)
  (hF : ∀ s t, F (s * t) = F s * F t) (hw : ∀ i, IsUnit (algebraMap k K (F (ν i))))

/-- `scaleLieEquiv` acts as `b.scale ν F`. -/
@[simp]
theorem scaleLieEquiv_apply (x : L) :
    b.scaleLieEquiv ν hb hN F hF hw x = b.scale ν F x :=
  b.equiv_isUnitSMul_apply ν F hw x

/-- The inverse of `scaleLieEquiv` acts as `b.scale ν (fun t ↦ (F t)⁻¹)`. -/
@[simp]
theorem scaleLieEquiv_symm_apply (x : L) :
    (b.scaleLieEquiv ν hb hN F hF hw).symm x = b.scale ν (fun t ↦ (F t)⁻¹) x := by
  have h : ((b.scaleLieEquiv ν hb hN F hF hw).symm.toLinearEquiv : L →ₗ[K] L) =
      b.scale ν fun t ↦ (F t)⁻¹ := b.ext fun i ↦ by
    have hFi : F (ν i) ≠ 0 := fun h0 ↦ by
      have hunit := hw i
      rw [h0, map_zero] at hunit
      exact hunit.ne_zero rfl
    rw [LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv, LieEquiv.symm_apply_eq]
    simp [smul_smul, ← map_mul, inv_mul_cancel₀ hFi]
  exact LinearMap.congr_fun h x

/-- `scaleLieEquiv` scales an eigenvector of `N` of eigenvalue `μ` by `F μ`. -/
theorem scaleLieEquiv_apply_of_eigenvector {v : L} {μ : k} (hv : N v = algebraMap k K μ • v) :
    b.scaleLieEquiv ν hb hN F hF hw v = algebraMap k K (F μ) • v := by
  rw [scaleLieEquiv_apply, b.scale_apply_of_eigenvector ν hb F hv]

/-- The inverse of `scaleLieEquiv` scales an eigenvector of `N` of eigenvalue `μ` by `(F μ)⁻¹`. -/
theorem scaleLieEquiv_symm_apply_of_eigenvector {v : L} {μ : k}
    (hv : N v = algebraMap k K μ • v) :
    (b.scaleLieEquiv ν hb hN F hF hw).symm v = algebraMap k K (F μ)⁻¹ • v := by
  rw [scaleLieEquiv_symm_apply, b.scale_apply_of_eigenvector ν hb (fun t ↦ (F t)⁻¹) hv]

end ScaleLieEquiv

end ScaleLie

section SqrtAbs

variable {ι L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Basis ι ℂ L) (ν : ι → ℝ)
  {N : L →ₗ[ℂ] L} (hb : ∀ i, N (b i) = (ν i : ℂ) • b i)
include hb

/-- The eigenbasis hypothesis with the real eigenvalues mapped by `algebraMap ℝ ℂ`. -/
private theorem apply_eq_algebraMap_smul (i : ι) : N (b i) = algebraMap ℝ ℂ (ν i) • b i := by
  rw [Complex.coe_algebraMap, hb]

/-- The Lie automorphism scaling each eigenvector of eigenvalue `ν ≠ 0` of a bracket-preserving
endomorphism `N` by `√|ν|`, for an eigenbasis `b` of `N`: `Module.Basis.scaleLieEquiv` with
scaling `√|·|`. -/
noncomputable def sqrtAbsLieEquiv (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0) :
    L ≃ₗ⁅ℂ⁆ L :=
  b.scaleLieEquiv ν (b.apply_eq_algebraMap_smul ν hb) hN (fun t ↦ √|t|)
    (fun s t ↦ by rw [abs_mul, Real.sqrt_mul (abs_nonneg s)])
    fun i ↦ ((map_ne_zero _).mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hν i))).ne').isUnit

variable (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0)

/-- `sqrtAbsLieEquiv` is the scaling by `√|·|`. -/
@[simp]
theorem sqrtAbsLieEquiv_apply (x : L) :
    b.sqrtAbsLieEquiv ν hb hN hν x = b.scale ν (fun t ↦ √|t|) x :=
  b.scaleLieEquiv_apply ν _ hN _ _ _ x

/-- The inverse of `sqrtAbsLieEquiv` is the scaling by `(√|·|)⁻¹`. -/
@[simp]
theorem sqrtAbsLieEquiv_symm_apply (x : L) :
    (b.sqrtAbsLieEquiv ν hb hN hν).symm x = b.scale ν (fun t ↦ (√|t|)⁻¹) x :=
  b.scaleLieEquiv_symm_apply ν _ hN _ _ _ x

/-- `sqrtAbsLieEquiv` scales an eigenvector of eigenvalue `μ` by `√|μ|`. -/
theorem sqrtAbsLieEquiv_apply_of_eigenvector {v : L} {μ : ℝ} (hv : N v = (μ : ℂ) • v) :
    b.sqrtAbsLieEquiv ν hb hN hν v = ((√|μ| : ℝ) : ℂ) • v := by
  rw [← Complex.coe_algebraMap]
  exact b.scaleLieEquiv_apply_of_eigenvector ν (b.apply_eq_algebraMap_smul ν hb) hN _ _ _
    (by rwa [Complex.coe_algebraMap])

/-- The inverse of `sqrtAbsLieEquiv` scales an eigenvector of eigenvalue `μ` by `(√|μ|)⁻¹`. -/
theorem sqrtAbsLieEquiv_symm_apply_of_eigenvector {v : L} {μ : ℝ} (hv : N v = (μ : ℂ) • v) :
    (b.sqrtAbsLieEquiv ν hb hN hν).symm v = (((√|μ|)⁻¹ : ℝ) : ℂ) • v := by
  rw [← Complex.coe_algebraMap]
  exact b.scaleLieEquiv_symm_apply_of_eigenvector ν (b.apply_eq_algebraMap_smul ν hb) hN _ _ _
    (by rwa [Complex.coe_algebraMap])

end SqrtAbs

end Module.Basis
