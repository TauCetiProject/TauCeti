/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensorHaar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fourier inversion on an adelic vector space with a pairing

Let `K` be a number field with adele ring `𝔸` and standard character `ψ` (`adeleAddChar K`), let
`V` be a finite-dimensional `K`-vector space with a nondegenerate bilinear form `B`, and let
`V_𝔸 = 𝔸 ⊗[K] V` with the self-dual measure `dx = adeleTensorSelfDualHaar K V` and the base-changed
form `B_𝔸`. The Fourier transform for the pairing `ψ (B_𝔸 (·, ·))` is Mathlib's

`f̂ (y) = VectorFourier.fourierIntegral ψ dx B_𝔸 f y = ∫ ψ (-B_𝔸 x y) f x dx`.

This file shows that `dx` is self-dual for this pairing on products of adelic Schwartz–Bruhat
functions in the coordinates of a basis: with `τ` the `K`-linear map with `B (τ x) y = B y x`,
`f̂̂ (x) = f (-τ x)`; this is `f (-x)` for symmetric `B` and `f x` for alternating `B`.

For a basis `b` of `V` and its `B`-dual basis `c = B.dualBasis hB b`, `B_𝔸 x y = ∑ᵢ xᵢ yᵢ`, where
`xᵢ` are the coordinates of `x` in `c` and `yᵢ` those of `y` in `b`. The self-dual measure is the
product of the measures `adeleSelfDualHaar K` in the coordinates of `c`
(`measurePreserving_baseChangeMeasurableEquiv`), so the transform of `x ↦ ∏ᵢ gᵢ (xᵢ)` is
`y ↦ ∏ᵢ 𝓕_sd gᵢ (yᵢ)`, a product in the coordinates of `b`
(`fourierIntegral_prod_baseChange_dualBasis`). Every basis `c` is the `B`-dual basis of its
`B.flip`-dual basis `b`, and `b` is in turn the `B`-dual basis of its `B.flip`-dual basis `b'`.
Applying the factorization to `(c, b)` and then to `(b, b')`, and the inversion formula
`adeleSelfDualFourier_adeleSelfDualFourier` of `𝔸` in each coordinate, gives
`f̂̂ (x) = ∏ᵢ gᵢ (-x'ᵢ)` with `x'ᵢ` the coordinates of `x` in `b'`. Since `τ` carries `b'` to `c`,
these are the coordinates of `τ x` in `c`.

Only products in coordinates are treated here. The adelic Schwartz–Bruhat space `S(V_𝔸)` of finite
sums of such products is not defined in Tau Ceti yet.

## Main results

* `TauCeti.GlobalNumberFields.baseChange_eq_sum_dualBasis`: `B_𝔸 x y = ∑ᵢ xᵢ yᵢ` in the
  coordinates of a `B`-dual pair of bases.
* `TauCeti.GlobalNumberFields.fourierIntegral_prod_baseChange_dualBasis`: the transform of a
  product in the coordinates of `B.dualBasis hB b` is the product of the self-dual transforms in the
  coordinates of `b`.
* `TauCeti.GlobalNumberFields.fourierIntegral_fourierIntegral_prod_baseChange_of_transpose`:
  `f̂̂ (x) = f (-τ x)` for a product `f` of adelic Schwartz–Bruhat functions in the coordinates of
  any basis, with the symmetric and alternating cases `..._of_isSymm` and `..._of_isAlt`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open Module MeasureTheory Measure NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {ι : Type*}

/-- **The base-changed pairing in coordinates**: for a basis `b` of `V` and its `B`-dual basis `c`,
`B_𝔸 x y = ∑ᵢ xᵢ yᵢ`, where `xᵢ` are the coordinates of `x` in `c ⊗ 1` and `yᵢ` those of `y` in
`b ⊗ 1`. -/
theorem baseChange_eq_sum_dualBasis [Fintype ι] [DecidableEq ι] (hB : B.Nondegenerate)
    (b : Basis ι K V) (x y : 𝔸[K] ⊗[K] V) :
    B.baseChange 𝔸[K] x y = ∑ i, ((B.dualBasis hB b).baseChange 𝔸[K]).equivFun x i *
      (b.baseChange 𝔸[K]).equivFun y i := by
  conv_lhs => rw [← ((B.dualBasis hB b).baseChange 𝔸[K]).sum_equivFun x]
  simp only [_root_.map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Basis.baseChange_apply, LinearMap.BilinForm.baseChange_one_tmul_dualBasis, smul_eq_mul,
    Basis.equivFun_apply]

omit [NumberField K] in
/-- `τ` carries the `B.flip`-dual basis of `b` to the `B`-dual basis of `b`, when
`B (τ x) y = B y x`. -/
private theorem apply_flip_dualBasis_of_transpose [Finite ι] [DecidableEq ι]
    (hB : B.Nondegenerate) {τ : V →ₗ[K] V} (hτ : ∀ x y, B (τ x) y = B y x) (b : Basis ι K V)
    (i : ι) : τ (B.flip.dualBasis hB.flip b i) = B.dualBasis hB b i := by
  refine sub_eq_zero.1 (hB.1 _ fun v ↦ ?_)
  have h : B (τ (B.flip.dualBasis hB.flip b i) - B.dualBasis hB b i) = 0 :=
    b.ext fun j ↦ by
      rw [map_sub, LinearMap.sub_apply, hτ, LinearMap.BilinForm.apply_dualBasis_left,
        LinearMap.zero_apply, sub_eq_zero]
      exact LinearMap.BilinForm.apply_dualBasis_left (B := B.flip) hB.flip b i j
  exact LinearMap.congr_fun h v

/-- The coordinates of `τ_𝔸 z` in `(B.dualBasis hB b) ⊗ 1` are those of `z` in
`(B.flip.dualBasis hB.flip b) ⊗ 1`, when `B (τ x) y = B y x`. -/
private theorem equivFun_baseChange_apply_of_transpose [Finite ι] [DecidableEq ι]
    (hB : B.Nondegenerate) {τ : V →ₗ[K] V} (hτ : ∀ x y, B (τ x) y = B y x) (b : Basis ι K V)
    (z : 𝔸[K] ⊗[K] V) :
    ((B.dualBasis hB b).baseChange 𝔸[K]).equivFun (τ.baseChange 𝔸[K] z) =
      ((B.flip.dualBasis hB.flip b).baseChange 𝔸[K]).equivFun z := by
  have hrepr : (B.dualBasis hB b).repr.toLinearMap ∘ₗ τ =
      (B.flip.dualBasis hB.flip b).repr.toLinearMap :=
    (B.flip.dualBasis hB.flip b).ext fun i ↦ by
      simp [apply_flip_dualBasis_of_transpose hB hτ]
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    ext i
    have := congrArg (fun φ ↦ φ v i) hrepr
    simp_all [Basis.baseChange_repr_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [NumberField K] in
/-- The `B`-dual basis of the `B.flip`-dual basis of `c` is `c`. -/
private theorem dualBasis_flip_dualBasis [Finite ι] [DecidableEq ι] (hB : B.Nondegenerate)
    (c : Basis ι K V) : B.dualBasis hB (B.flip.dualBasis hB.flip c) = c :=
  DFunLike.coe_injective <| (LinearMap.BilinForm.dualBasis_eq_iff hB _ _).2 fun i j ↦ by
    change B.flip _ _ = _
    rw [LinearMap.BilinForm.apply_dualBasis_left]
    simp only [eq_comm]

variable [FiniteDimensional K V] [TopologicalSpace (𝔸[K] ⊗[K] V)]
  [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)] [MeasurableSpace (𝔸[K] ⊗[K] V)]
  [BorelSpace (𝔸[K] ⊗[K] V)]

/-- **The transform of a product in coordinates**: for a basis `b` of `V` and its `B`-dual basis
`c`, the transform for `ψ (B_𝔸 (·, ·))` and the self-dual measure of `x ↦ ∏ᵢ gᵢ (xᵢ)`, with `xᵢ` the
coordinates of `x` in `c ⊗ 1`, is `y ↦ ∏ᵢ 𝓕_sd gᵢ (yᵢ)`, with `yᵢ` those of `y` in `b ⊗ 1`. No
integrability hypothesis is needed. -/
theorem fourierIntegral_prod_baseChange_dualBasis [Fintype ι] [DecidableEq ι]
    (hB : B.Nondegenerate) (b : Basis ι K V) (g : ι → 𝔸[K] → ℂ) (y : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        (fun x ↦ ∏ i, g i (((B.dualBasis hB b).baseChange 𝔸[K]).equivFun x i)) y =
      ∏ i, adeleSelfDualFourier K (g i) ((b.baseChange 𝔸[K]).equivFun y i) := by
  set c := B.dualBasis hB b
  have h := (measurePreserving_baseChangeMeasurableEquiv c).integral_comp'
    fun t ↦ ∏ i, adeleAddChar K (-(t i * (b.baseChange 𝔸[K]).equivFun y i)) • g i (t i)
  rw [integral_fintype_prod_eq_prod
    (fun i s ↦ adeleAddChar K (-(s * (b.baseChange 𝔸[K]).equivFun y i)) • g i s)] at h
  simp only [adeleSelfDualFourier_apply, ← h, coe_baseChangeMeasurableEquiv]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [baseChange_eq_sum_dualBasis hB b, ← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod,
    Circle.smul_def, smul_eq_mul, c]
  rw [Finset.prod_mul_distrib]
  exact congrArg (· * _) (map_prod Circle.coeHom _ _)

/-- **Fourier inversion on `V_𝔸`**: for a nondegenerate form `B` on `V`, a `K`-linear `τ` with
`B (τ x) y = B y x` and a product `f (x) = ∏ᵢ gᵢ (xᵢ)` of adelic Schwartz–Bruhat functions in the
coordinates `xᵢ` of `x` in `c ⊗ 1` for a basis `c` of `V`, the transform for `ψ (B_𝔸 (·, ·))` and
the self-dual measure satisfies `f̂̂ (x) = f (-τ x)`. -/
theorem fourierIntegral_fourierIntegral_prod_baseChange_of_transpose [Fintype ι]
    (hB : B.Nondegenerate) {τ : V →ₗ[K] V} (hτ : ∀ x y, B (τ x) y = B y x) (c : Basis ι K V)
    {g : ι → 𝔸[K] → ℂ} (hg : ∀ i, g i ∈ adeleSchwartzBruhat K) (z : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) fun x ↦ ∏ i, g i ((c.baseChange 𝔸[K]).equivFun x i)) z =
      ∏ i, g i ((c.baseChange 𝔸[K]).equivFun (-τ.baseChange 𝔸[K] z) i) := by
  classical
  set b := B.flip.dualBasis hB.flip c
  have h1 : (VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
      (B.baseChange 𝔸[K]) fun x ↦ ∏ i, g i ((c.baseChange 𝔸[K]).equivFun x i)) =
      fun y ↦ ∏ i, adeleSelfDualFourier K (g i) ((b.baseChange 𝔸[K]).equivFun y i) := by
    ext y
    conv_lhs => rw [← dualBasis_flip_dualBasis hB c]
    exact fourierIntegral_prod_baseChange_dualBasis hB b g y
  rw [h1]
  conv_lhs => rw [← dualBasis_flip_dualBasis hB b]
  rw [fourierIntegral_prod_baseChange_dualBasis, map_neg, ← dualBasis_flip_dualBasis hB c,
    equivFun_baseChange_apply_of_transpose hB hτ]
  simp [adeleSelfDualFourier_adeleSelfDualFourier (hg _), b]

/-- **Fourier inversion on `V_𝔸` for a symmetric form**: `f̂̂ (x) = f (-x)` for a product `f` of
adelic Schwartz–Bruhat functions in the coordinates of a basis. -/
theorem fourierIntegral_fourierIntegral_prod_baseChange_of_isSymm [Fintype ι]
    (hB : B.Nondegenerate) (hsymm : B.IsSymm) (c : Basis ι K V)
    {g : ι → 𝔸[K] → ℂ} (hg : ∀ i, g i ∈ adeleSchwartzBruhat K) (z : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) fun x ↦ ∏ i, g i ((c.baseChange 𝔸[K]).equivFun x i)) z =
      ∏ i, g i ((c.baseChange 𝔸[K]).equivFun (-z) i) := by
  simpa using fourierIntegral_fourierIntegral_prod_baseChange_of_transpose hB
    (τ := LinearMap.id) (fun x y ↦ hsymm.eq x y) c hg z

/-- **Fourier inversion on `V_𝔸` for an alternating form**: `f̂̂ = f` for a product `f` of adelic
Schwartz–Bruhat functions in the coordinates of a basis. -/
theorem fourierIntegral_fourierIntegral_prod_baseChange_of_isAlt [Fintype ι]
    (hB : B.Nondegenerate) (halt : B.IsAlt) (c : Basis ι K V)
    {g : ι → 𝔸[K] → ℂ} (hg : ∀ i, g i ∈ adeleSchwartzBruhat K) (z : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) fun x ↦ ∏ i, g i ((c.baseChange 𝔸[K]).equivFun x i)) z =
      ∏ i, g i ((c.baseChange 𝔸[K]).equivFun z i) := by
  simpa [LinearMap.baseChange_neg] using
    fourierIntegral_fourierIntegral_prod_baseChange_of_transpose hB (τ := -LinearMap.id)
      (fun x y ↦ by rw [LinearMap.neg_apply, LinearMap.id_apply, LinearMap.map_neg₂,
        halt.neg_eq]) c hg z

end TauCeti.GlobalNumberFields
