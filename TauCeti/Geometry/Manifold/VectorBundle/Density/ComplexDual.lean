/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex.RealPart

/-!
# Complex-linear dual densities of a complex vector bundle

Let `W → N` be a complex vector bundle over a real manifold. Its bundle of complex-linear dual
densities is the complex vector bundle

`W* ⊗ |Λ|_N = Hom_ℂ(W, ℂ ⊗ |Λ|_N)`

(`TauCeti.DensityBundle.ComplexDual`), where `W*` is the complex dual of `W`. It is a smooth bundle
over `N` (`TauCeti.DensityBundle.ComplexDual.instContMDiffVectorBundle`): its sections turn sections
of `W` into complex densities, which can be integrated over `N`. Taking real parts identifies it, as
a smooth real vector bundle, with the bundle `Hom_ℝ(W, |Λ|_N)` of real-linear dual densities of the
underlying real bundle of `W` (`TauCeti.DensityBundle.ComplexDual.realPartEquiv`).

## Main declarations

* `TauCeti.DensityBundle.ComplexDual`: the bundle of complex-linear dual densities, with model
  fibre `TauCeti.DensityBundle.ComplexDualModel`.
* `TauCeti.DensityBundle.ComplexDual.realPartEquiv`: its identification with the real-linear dual
  densities, smooth in both directions
  (`TauCeti.DensityBundle.ComplexDual.contMDiff_realPartEquiv`,
  `TauCeti.DensityBundle.ComplexDual.contMDiff_realPartEquiv_symm`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in vector bundles).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TensorProduct TauCeti.Complexification

namespace TauCeti.DensityBundle

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  (W : N → Type*) [∀ y, AddCommGroup (W y)] [∀ y, Module ℂ (W y)] [∀ y, TopologicalSpace (W y)]

/-- The bundle `Hom_ℂ(W, ℂ ⊗ |Λ|_N)` of complex-linear dual densities of a complex vector bundle `W`
over a real manifold `N`. -/
@[expose]
def ComplexDual (y : N) : Type _ :=
  W y →L[ℂ] ℂ ⊗[ℝ] DensityBundle J N y

/-- The model fibre `Hom_ℂ(G, ℂ ⊗ ℝ)` of the bundle `TauCeti.DensityBundle.ComplexDual` of
complex-linear dual densities of a complex vector bundle with model fibre `G`. -/
@[expose]
def ComplexDualModel (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] : Type _ :=
  G →L[ℂ] Complexification ℝ

namespace ComplexDualModel

instance instNormedAddCommGroup : NormedAddCommGroup (ComplexDualModel G) :=
  inferInstanceAs (NormedAddCommGroup (G →L[ℂ] Complexification ℝ))

instance instNormedSpace : NormedSpace ℂ (ComplexDualModel G) :=
  inferInstanceAs (NormedSpace ℂ (G →L[ℂ] Complexification ℝ))

instance instFiniteDimensional [FiniteDimensional ℂ G] :
    FiniteDimensional ℂ (ComplexDualModel G) :=
  inferInstanceAs (FiniteDimensional ℂ (G →L[ℂ] Complexification ℝ))

end ComplexDualModel

namespace ComplexDual

local notation "HomB" => fun y : N ↦ W y →L[ℂ] ℂ ⊗[ℝ] DensityBundle J N y
local notation "PC" => ComplexDualModel G
local notation "PHom" => G →L[ℂ] Complexification ℝ

instance instAddCommGroup (y : N) : AddCommGroup (ComplexDual J W y) :=
  inferInstanceAs (AddCommGroup (HomB y))

instance instModuleComplex (y : N) : Module ℂ (ComplexDual J W y) :=
  inferInstanceAs (Module ℂ (HomB y))

instance instModuleReal (y : N) : Module ℝ (ComplexDual J W y) :=
  inferInstanceAs (Module ℝ (HomB y))

instance instIsScalarTower (y : N) : IsScalarTower ℝ ℂ (ComplexDual J W y) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (HomB y))

instance instTopologicalSpace (y : N) : TopologicalSpace (ComplexDual J W y) :=
  inferInstanceAs (TopologicalSpace (HomB y))

instance instIsTopologicalAddGroup (y : N) : IsTopologicalAddGroup (ComplexDual J W y) :=
  inferInstanceAs (IsTopologicalAddGroup (HomB y))

instance instContinuousSMulReal (y : N) : ContinuousSMul ℝ (ComplexDual J W y) :=
  inferInstanceAs (ContinuousSMul ℝ (HomB y))

instance instContinuousSMulComplex (y : N) : ContinuousSMul ℂ (ComplexDual J W y) :=
  inferInstanceAs (ContinuousSMul ℂ (HomB y))

/-- A complex-linear dual density at `y` is a function from the fibre `W y` to the complex
densities at `y`. -/
instance instFunLike (y : N) :
    FunLike (ComplexDual J W y) (W y) (ℂ ⊗[ℝ] DensityBundle J N y) :=
  inferInstanceAs (FunLike (HomB y) (W y) (ℂ ⊗[ℝ] DensityBundle J N y))

instance instContinuousLinearMapClass (y : N) :
    ContinuousLinearMapClass (ComplexDual J W y) ℂ (W y) (ℂ ⊗[ℝ] DensityBundle J N y) :=
  inferInstanceAs (ContinuousLinearMapClass (HomB y) ℂ (W y) (ℂ ⊗[ℝ] DensityBundle J N y))

variable {J W} in
/-- Two complex-linear dual densities at `y` with the same values are equal. -/
@[ext]
theorem ext {y : N} {ℓ ℓ' : ComplexDual J W y} (h : ∀ w, ℓ w = ℓ' w) : ℓ = ℓ' :=
  DFunLike.ext ℓ ℓ' h

/-! The operations on complex-linear dual densities are pointwise, so the generic simp lemmas
`zero_apply`, `add_apply`, `neg_apply`, `sub_apply` and `smul_apply` evaluate them. -/

instance instIsZeroApply (y : N) : IsZeroApply (ComplexDual J W y) :=
  inferInstanceAs (IsZeroApply (HomB y))

instance instIsAddApply (y : N) : IsAddApply (ComplexDual J W y) :=
  inferInstanceAs (IsAddApply (HomB y))

instance instIsNegApply (y : N) : IsNegApply (ComplexDual J W y) :=
  inferInstanceAs (IsNegApply (HomB y))

instance instIsSubApply (y : N) : IsSubApply (ComplexDual J W y) :=
  inferInstanceAs (IsSubApply (HomB y))

instance instIsSMulApplyComplex (y : N) : IsSMulApply ℂ (ComplexDual J W y) :=
  inferInstanceAs (IsSMulApply ℂ (HomB y))

instance instIsSMulApplyReal (y : N) : IsSMulApply ℝ (ComplexDual J W y) :=
  inferInstanceAs (IsSMulApply ℝ (HomB y))

section Bundle

variable [FiniteDimensional ℝ E] [IsManifold J ∞ N] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℂ G W]

instance instTopologicalSpaceTotalSpace : TopologicalSpace (TotalSpace PC (ComplexDual J W)) :=
  inferInstanceAs (TopologicalSpace (TotalSpace PHom HomB))

instance instFiberBundle : FiberBundle PC (ComplexDual J W) :=
  inferInstanceAs (FiberBundle PHom HomB)

instance instVectorBundleComplex : VectorBundle ℂ PC (ComplexDual J W) :=
  inferInstanceAs (VectorBundle ℂ PHom HomB)

instance instVectorBundleReal : VectorBundle ℝ PC (ComplexDual J W) :=
  VectorBundle.restrictScalars ℝ ℂ _ _

/-- The bundle of complex-linear dual densities of a smooth complex vector bundle is a smooth real
vector bundle. -/
instance instContMDiffVectorBundle [∀ y, Module ℝ (W y)] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W J] : ContMDiffVectorBundle ∞ PC (ComplexDual J W) J :=
  inferInstanceAs (ContMDiffVectorBundle ∞ PHom HomB J)

end Bundle

variable [∀ y, Module ℝ (W y)] [∀ y, IsScalarTower ℝ ℂ (W y)] [∀ y, ContinuousSMul ℂ (W y)]

/-- **Taking real parts**: the isomorphism `ℓ ↦ Re ∘ ℓ` from the complex-linear dual densities of
`W` at `y` to the real-linear ones. -/
def realPartEquiv (y : N) : ComplexDual J W y ≃L[ℝ] (W y →L[ℝ] DensityBundle J N y) :=
  homRealPartEquiv (W := W y) (D := DensityBundle J N y)

variable {J W}

/-- The real part of a complex-linear dual density `ℓ` is `w ↦ Re (ℓ w)`. -/
@[simp]
theorem realPartEquiv_apply_apply {y : N} (ℓ : ComplexDual J W y) (w : W y) :
    realPartEquiv J W y ℓ w = realPart (DensityBundle J N y) (ℓ w) :=
  homRealPartEquiv_apply_apply (W := W y) (D := DensityBundle J N y) ℓ w

/-- The complex-linear dual density with real part `r` is `w ↦ 1 ⊗ r w - i ⊗ r (i w)`. -/
theorem realPartEquiv_symm_apply_apply {y : N} (r : W y →L[ℝ] DensityBundle J N y) (w : W y) :
    (realPartEquiv J W y).symm r w = 1 ⊗ₜ[ℝ] r w - Complex.I ⊗ₜ[ℝ] r (Complex.I • w) :=
  homRealPartEquiv_symm_apply_apply (W := W y) (D := DensityBundle J N y) r w

/-- The complex-linear dual density with real part `r` has real part `r`. -/
@[simp]
theorem realPart_realPartEquiv_symm_apply {y : N} (r : W y →L[ℝ] DensityBundle J N y) (w : W y) :
    realPart (DensityBundle J N y) ((realPartEquiv J W y).symm r w) = r w :=
  realPart_homRealPartEquiv_symm_apply (W := W y) (D := DensityBundle J N y) r w

/-- The complex-linear dual density with real part `r` has imaginary part `w ↦ -r (i w)`. -/
@[simp]
theorem imaginaryPart_realPartEquiv_symm_apply {y : N} (r : W y →L[ℝ] DensityBundle J N y)
    (w : W y) :
    imaginaryPart (DensityBundle J N y) ((realPartEquiv J W y).symm r w) = -r (Complex.I • w) :=
  imaginaryPart_homRealPartEquiv_symm_apply (W := W y) (D := DensityBundle J N y) r w

/-- Multiplying a complex-linear dual density by a complex number `c` precomposes its real part with
multiplication by `c`. -/
theorem realPartEquiv_smul_apply {y : N} (c : ℂ) (ℓ : ComplexDual J W y) (w : W y) :
    realPartEquiv J W y (c • ℓ) w = realPartEquiv J W y ℓ (c • w) :=
  homRealPartEquiv_smul_apply (W := W y) (D := DensityBundle J N y) c ℓ w

variable [FiniteDimensional ℝ E] [IsManifold J ∞ N] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℂ G W] [VectorBundle ℝ G W] {n : ℕ∞ω}

/-- Taking real parts is a `C^n` map from the complex-linear to the real-linear dual densities, for
every `n`. -/
theorem contMDiff_realPartEquiv :
    ContMDiff (J.prod 𝓘(ℝ, PC)) (J.prod 𝓘(ℝ, G →L[ℝ] ℝ)) n
      (fun p : TotalSpace PC (ComplexDual J W) ↦
        TotalSpace.mk' (G →L[ℝ] ℝ) (E := fun y ↦ W y →L[ℝ] DensityBundle J N y) p.proj
          (realPartEquiv J W p.proj p.snd)) :=
  contMDiff_homRealPartEquiv (V := W) (L := DensityBundle J N)

/-- The complex-linear dual density with a given real part is a `C^n` function of it, for every
`n`. -/
theorem contMDiff_realPartEquiv_symm :
    ContMDiff (J.prod 𝓘(ℝ, G →L[ℝ] ℝ)) (J.prod 𝓘(ℝ, PC)) n
      (fun p : TotalSpace (G →L[ℝ] ℝ) (fun y ↦ W y →L[ℝ] DensityBundle J N y) ↦
        TotalSpace.mk' PC (E := ComplexDual J W) p.proj ((realPartEquiv J W p.proj).symm p.snd)) :=
  contMDiff_homRealPartEquiv_symm (V := W) (L := DensityBundle J N)

end ComplexDual

end TauCeti.DensityBundle
