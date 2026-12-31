/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Density.ComplexDual
public import TauCeti.Geometry.Manifold.VectorBundle.Density.DualExternalTensor
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.RealToComplex
import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Map
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The coefficient bundle of kernels between complex vector bundles

Let `V → M` and `W → N` be finite-rank smooth complex vector bundles over real manifolds. The
Schwartz kernels of complex-linear operators from the sections of `W` to the distributional sections
of `V` have coefficients in the complex vector bundle

`V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N) = V ⊠ (W* ⊗ |Λ|_N)`

over `M × N`, where the external tensor product and the dual `W*` are complex
(`TauCeti.DensityBundle.KernelCoeffComplex`). The underlying real bundles of `V` and `W` have the
real coefficient bundle `V ⊠ Hom_ℝ(W, |Λ|_N)` (`TauCeti.DensityBundle.KernelCoeff`). Write `r_ℂ` for
the complex-linear dual density with real part `r`
(`TauCeti.DensityBundle.ComplexDual.realPartEquiv`). The complex coefficient bundle is a quotient of
the real one, by the smooth bundle map

`v ⊗ r ↦ v ⊗ r_ℂ`

(`TauCeti.DensityBundle.kernelCoeffToComplexCLM`), which has the smooth right inverse

`v ⊗ ℓ ↦ (v ⊗ Re ℓ - (i v) ⊗ Re (i ℓ)) / 2`

(`TauCeti.DensityBundle.kernelCoeffOfComplexCLM`).

## Main declarations

* `TauCeti.DensityBundle.KernelCoeffComplex`: the bundle `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)`.
* `TauCeti.DensityBundle.kernelCoeffToComplexCLM`, `TauCeti.DensityBundle.kernelCoeffOfComplexCLM`:
  the quotient map from the real coefficient bundle, and its right inverse, both smooth
  (`TauCeti.DensityBundle.contMDiff_kernelCoeffToComplexCLM`,
  `TauCeti.DensityBundle.contMDiff_kernelCoeffOfComplexCLM`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in vector bundles and their kernels).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TensorProduct

namespace TauCeti.DensityBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]

local notation "PK" => ProjectiveTensor ℝ F (G →L[ℝ] ℝ)
local notation "PKC" => ProjectiveTensor ℂ F (ComplexDualModel G)

variable (J V W) in
/-- The complex bundle `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` over `M × N`, the coefficient bundle of the
distributional kernels of complex-linear operators from the sections of `W` to the distributional
sections of `V`. -/
abbrev KernelCoeffComplex : M × N → Type _ :=
  ExternalTensor ℂ V (ComplexDual J W)

/-- The coefficient bundle `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` is a smooth real vector bundle. -/
instance instContMDiffVectorBundleKernelCoeffComplex [FiniteDimensional ℝ E'] [IsManifold J ∞ N]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W J] :
    ContMDiffVectorBundle ∞ PKC (KernelCoeffComplex J V W) (I.prod J) :=
  ContMDiffVectorBundle.externalTensor_restrictScalars

variable [∀ y, ContinuousSMul ℂ (W y)]

variable (J V W) in
/-- The quotient map `v ⊗ r ↦ v ⊗ r_ℂ` from `V ⊠ Hom_ℝ(W, |Λ|_N)` to `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)`,
where `r_ℂ` is the complex-linear dual density with real part `r`. -/
def kernelCoeffToComplexCLM (p : M × N) : KernelCoeff J V W p →L[ℝ] KernelCoeffComplex J V W p :=
  externalTensorToComplexCLM V (ComplexDual J W) p ∘L
    ExternalTensor.mapL (.id ℝ (V p.1)) (ComplexDual.realPartEquiv J W p.2).symm

/-- The quotient map sends `v ⊗ r` to `v ⊗ r_ℂ`. -/
@[simp]
theorem kernelCoeffToComplexCLM_tmul (p : M × N) (v : V p.1)
    (r : W p.2 →L[ℝ] DensityBundle J N p.2) :
    kernelCoeffToComplexCLM J V W p (v ⊗ₜ[ℝ] r : KernelCoeff J V W p) =
      (v ⊗ₜ[ℂ] (ComplexDual.realPartEquiv J W p.2).symm r : KernelCoeffComplex J V W p) := by
  rw [kernelCoeffToComplexCLM, ContinuousLinearMap.comp_apply, ExternalTensor.mapL_tmul]
  exact externalTensorToComplexCLM_tmul p v _

variable (J V W) in
/-- The map `v ⊗ ℓ ↦ (v ⊗ Re ℓ - (i v) ⊗ Re (i ℓ)) / 2` from `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` to
`V ⊠ Hom_ℝ(W, |Λ|_N)`, a right inverse of the quotient map
(`TauCeti.DensityBundle.kernelCoeffToComplexCLM_kernelCoeffOfComplexCLM`). -/
def kernelCoeffOfComplexCLM (p : M × N) : KernelCoeffComplex J V W p →L[ℝ] KernelCoeff J V W p :=
  ExternalTensor.mapL (.id ℝ (V p.1)) (ComplexDual.realPartEquiv J W p.2) ∘L
    ⟨externalTensorOfComplex V (ComplexDual J W) p, by
      have : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional
      have : IsModuleTopology ℝ (KernelCoeffComplex J V W p) :=
        IsModuleTopology.restrictScalars ℝ ℂ _
      exact IsModuleTopology.continuous_of_linearMap _⟩

/-- The right inverse of the quotient map sends `v ⊗ ℓ` to
`(v ⊗ Re ℓ - (i v) ⊗ Re (i ℓ)) / 2`. -/
theorem kernelCoeffOfComplexCLM_tmul (p : M × N) (v : V p.1) (ℓ : ComplexDual J W p.2) :
    kernelCoeffOfComplexCLM J V W p (v ⊗ₜ[ℂ] ℓ : KernelCoeffComplex J V W p) =
      (2⁻¹ : ℝ) • ((v ⊗ₜ[ℝ] ComplexDual.realPartEquiv J W p.2 ℓ : KernelCoeff J V W p) -
        ((Complex.I • v) ⊗ₜ[ℝ] ComplexDual.realPartEquiv J W p.2 (Complex.I • ℓ) :
          KernelCoeff J V W p)) := by
  have h := congrArg (ExternalTensor.mapL (.id ℝ (V p.1)) (ComplexDual.realPartEquiv J W p.2) :
    ExternalTensor ℝ V (ComplexDual J W) p →L[ℝ] KernelCoeff J V W p)
      (externalTensorOfComplex_tmul (W := ComplexDual J W) p v ℓ)
  rw [map_smul, map_sub, ExternalTensor.mapL_tmul, ExternalTensor.mapL_tmul] at h
  exact h

/-- The map `kernelCoeffOfComplexCLM` is a right inverse of the quotient map. -/
@[simp]
theorem kernelCoeffToComplexCLM_kernelCoeffOfComplexCLM (p : M × N)
    (z : KernelCoeffComplex J V W p) :
    kernelCoeffToComplexCLM J V W p (kernelCoeffOfComplexCLM J V W p z) = z := by
  have h : (ExternalTensor.mapL (.id ℝ (V p.1)) (ComplexDual.realPartEquiv J W p.2).symm :
        KernelCoeff J V W p →L[ℝ] ExternalTensor ℝ V (ComplexDual J W) p) ∘L
      (ExternalTensor.mapL (.id ℝ (V p.1)) (ComplexDual.realPartEquiv J W p.2) :
        ExternalTensor ℝ V (ComplexDual J W) p →L[ℝ] KernelCoeff J V W p) =
      .id ℝ (ExternalTensor ℝ V (ComplexDual J W) p) :=
    ContinuousLinearMap.coe_injective <| ExternalTensor.linearMap_ext fun v ℓ ↦ by
      simp [ExternalTensor.mapL_tmul]
  -- Both maps are compositions, whose inner factors cancel by `h`.
  exact (congrArg (externalTensorToComplexCLM V (ComplexDual J W) p)
    (DFunLike.congr_fun h (externalTensorOfComplex V (ComplexDual J W) p z))).trans
      (externalTensorToComplexCLM_externalTensorOfComplex p z)

section Smooth

/-! ### Smoothness

The two maps are the maps between `V ⊠ X` over `ℝ` and `V ⊠ Y` over `ℂ` induced by real-linear
bundle maps between a real bundle `X` and a complex bundle `Y` over `N`, for `X = Hom_ℝ(W, |Λ|_N)`
and `Y = Hom_ℂ(W, ℂ ⊗ |Λ|_N)`. -/

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] {n : ℕ∞ω}

section Generic

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
  {X Y : N → Type*} [∀ y, AddCommGroup (X y)] [∀ y, Module ℝ (X y)] [∀ y, TopologicalSpace (X y)]
  [TopologicalSpace (TotalSpace P X)] [FiberBundle P X] [VectorBundle ℝ P X]
  [∀ y, AddCommGroup (Y y)] [∀ y, Module ℝ (Y y)] [∀ y, Module ℂ (Y y)]
  [∀ y, IsScalarTower ℝ ℂ (Y y)] [∀ y, TopologicalSpace (Y y)]
  [TopologicalSpace (TotalSpace Q Y)] [FiberBundle Q Y] [VectorBundle ℝ Q Y] [VectorBundle ℂ Q Y]

private theorem contMDiff_externalTensorToComplexCLM_comp_mapL [∀ y, IsTopologicalAddGroup (Y y)]
    [∀ y, ContinuousSMul ℝ (Y y)] {B : ∀ y, X y →L[ℝ] Y y}
    (hB : ContMDiff (J.prod 𝓘(ℝ, P)) (J.prod 𝓘(ℝ, Q)) n
      (fun p : TotalSpace P X ↦ TotalSpace.mk' Q (E := Y) p.proj (B p.proj p.snd))) :
    ContMDiff ((I.prod J).prod 𝓘(ℝ, ProjectiveTensor ℝ F P))
      ((I.prod J).prod 𝓘(ℝ, ProjectiveTensor ℂ F Q)) n
      (fun q : TotalSpace (ProjectiveTensor ℝ F P) (ExternalTensor ℝ V X) ↦
        TotalSpace.mk' (ProjectiveTensor ℂ F Q) (E := ExternalTensor ℂ V Y) q.proj
          (externalTensorToComplexCLM V Y q.proj
            (ExternalTensor.mapL (.id ℝ (V q.proj.1)) (B q.proj.2) q.snd))) :=
  (contMDiff_hom_bundle_iff _).1 <| contMDiff_externalTensorToComplexCLM.clm_bundle_comp
    (ExternalTensor.contMDiff_mapL_of_contMDiff_fst_snd contMDiff_fst contMDiff_snd
      (contMDiff_id_endomorphism (𝕜 := ℝ) (F₁ := F) (V := V) (I := I))
      ((contMDiff_hom_bundle_iff B).2 hB))

private theorem contMDiff_mapL_comp_externalTensorOfComplex [∀ y, IsTopologicalAddGroup (X y)]
    [∀ y, ContinuousSMul ℝ (X y)] {B : ∀ y, Y y →L[ℝ] X y}
    (hB : ContMDiff (J.prod 𝓘(ℝ, Q)) (J.prod 𝓘(ℝ, P)) n
      (fun p : TotalSpace Q Y ↦ TotalSpace.mk' P (E := X) p.proj (B p.proj p.snd))) :
    ContMDiff ((I.prod J).prod 𝓘(ℝ, ProjectiveTensor ℂ F Q))
      ((I.prod J).prod 𝓘(ℝ, ProjectiveTensor ℝ F P)) n
      (fun q : TotalSpace (ProjectiveTensor ℂ F Q) (ExternalTensor ℂ V Y) ↦
        TotalSpace.mk' (ProjectiveTensor ℝ F P) (E := ExternalTensor ℝ V X) q.proj
          (ExternalTensor.mapL (.id ℝ (V q.proj.1)) (B q.proj.2)
            (externalTensorOfComplex V Y q.proj q.snd))) :=
  ((contMDiff_hom_bundle_iff _).1 (ExternalTensor.contMDiff_mapL_of_contMDiff_fst_snd contMDiff_fst
    contMDiff_snd (contMDiff_id_endomorphism (𝕜 := ℝ) (F₁ := F) (V := V) (I := I))
      ((contMDiff_hom_bundle_iff B).2 hB))).comp contMDiff_externalTensorOfComplex

end Generic

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ N]

/-- The quotient map from the real to the complex coefficient bundle is a `C^n` map of total
spaces, for every `n`. -/
theorem contMDiff_kernelCoeffToComplexCLM :
    ContMDiff ((I.prod J).prod 𝓘(ℝ, PK)) ((I.prod J).prod 𝓘(ℝ, PKC)) n
      (fun q : TotalSpace PK (KernelCoeff J V W) ↦
        TotalSpace.mk' PKC (E := KernelCoeffComplex J V W) q.proj
          (kernelCoeffToComplexCLM J V W q.proj q.snd)) :=
  contMDiff_externalTensorToComplexCLM_comp_mapL
    (X := fun y ↦ W y →L[ℝ] DensityBundle J N y) (Y := ComplexDual J W)
    (B := fun y ↦ (ComplexDual.realPartEquiv J W y).symm) ComplexDual.contMDiff_realPartEquiv_symm

/-- The right inverse of the quotient map from the real to the complex coefficient bundle is a
`C^n` map of total spaces, for every `n`. -/
theorem contMDiff_kernelCoeffOfComplexCLM :
    ContMDiff ((I.prod J).prod 𝓘(ℝ, PKC)) ((I.prod J).prod 𝓘(ℝ, PK)) n
      (fun q : TotalSpace PKC (KernelCoeffComplex J V W) ↦
        TotalSpace.mk' PK (E := KernelCoeff J V W) q.proj
          (kernelCoeffOfComplexCLM J V W q.proj q.snd)) :=
  contMDiff_mapL_comp_externalTensorOfComplex
    (X := fun y ↦ W y →L[ℝ] DensityBundle J N y) (Y := ComplexDual J W)
    (B := fun y ↦ ComplexDual.realPartEquiv J W y) ComplexDual.contMDiff_realPartEquiv

end Smooth

end TauCeti.DensityBundle
