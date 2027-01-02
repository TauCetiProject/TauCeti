/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct.RealToComplex
import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Map
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# From real to complex external tensor products of complex vector bundles

Let `V` over `M` and `W` over `N` be complex vector bundles of finite rank over real manifolds. The
fibre of their real external tensor product over `(x, y)` is `V x ⊗[ℝ] W y` and that of their
complex one is `V x ⊗[ℂ] W y`. This file provides the quotient map

`q : V x ⊗[ℝ] W y → V x ⊗[ℂ] W y`, `v ⊗ w ↦ v ⊗ w`

between them (`TauCeti.externalTensorToComplexCLM`), which is `TauCeti.tensorToComplexCLM` for the
pullbacks of `V` and `W` to `M × N`, and shows that it is complex-linear in each factor of a pure
tensor and a `C^n` bundle map for every `n` and every model of `M × N`
(`TauCeti.contMDiff_externalTensorToComplexCLM`). Its right inverse
`v ⊗ w ↦ (v ⊗ w - (i v) ⊗ (i w)) / 2` (`TauCeti.externalTensorOfComplex`) is also a `C^n` bundle map
(`TauCeti.contMDiff_externalTensorOfComplex`).

Composing these two maps with `id ⊠ B`, for a smooth real-linear bundle map `B` between a real
bundle `X` and a complex bundle `Y` over `N`, gives smooth bundle maps `V ⊠ X → V ⊠ Y` and
`V ⊠ Y → V ⊠ X` between the real and the complex external tensor product
(`TauCeti.contMDiff_externalTensorToComplexCLM_mapL`,
`TauCeti.contMDiff_mapL_externalTensorOfComplex`).

## Main declarations

* `TauCeti.externalTensorToComplexCLM`: the quotient map from the real to the complex external
  tensor product.
* `TauCeti.contMDiff_externalTensorToComplexCLM`: it is a `C^n` bundle map.
* `TauCeti.externalTensorOfComplex`: its right inverse, from the complex to the real external tensor
  product, with its continuous version `TauCeti.externalTensorOfComplexCLM`. It is natural for
  tensor products of complex-linear maps of fibres (`TauCeti.externalTensorOfComplex_map`).
* `TauCeti.contMDiff_externalTensorOfComplex`: the right inverse is a `C^n` bundle map.
* `TauCeti.contMDiff_externalTensorToComplexCLM_mapL`,
  `TauCeti.contMDiff_mapL_externalTensorOfComplex`: the composites with `id ⊠ B` are `C^n`.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TensorProduct

namespace TauCeti

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)]

variable (V W) in
/-- The quotient map `v ⊗ w ↦ v ⊗ w` from the real to the complex external tensor product of two
complex vector bundles `V` over `M` and `W` over `N`, at `(x, y)` the map
`V x ⊗[ℝ] W y → V x ⊗[ℂ] W y`. -/
def externalTensorToComplexCLM (p : M × N) :
    ExternalTensor ℝ V W p →L[ℝ] ExternalTensor ℂ V W p :=
  tensorToComplexCLM (((ContinuousMap.fst : C(M × N, M)) *ᵖ V) p)
    (((ContinuousMap.snd : C(M × N, N)) *ᵖ W) p)

/-- The quotient map sends the pure tensor `v ⊗ w` over `ℝ` to `v ⊗ w` over `ℂ`. -/
@[simp]
theorem externalTensorToComplexCLM_tmul (p : M × N) (v : V p.1) (w : W p.2) :
    externalTensorToComplexCLM V W p (v ⊗ₜ w : ExternalTensor ℝ V W p) =
      (v ⊗ₜ[ℂ] w : ExternalTensor ℂ V W p) :=
  tensorToComplexCLM_tmul (A := ((ContinuousMap.fst : C(M × N, M)) *ᵖ V) p)
    (B := ((ContinuousMap.snd : C(M × N, N)) *ᵖ W) p) v w

/-- The quotient map is complex-linear in the first factor of a pure tensor. -/
theorem externalTensorToComplexCLM_smul_tmul (p : M × N) (c : ℂ) (v : V p.1) (w : W p.2) :
    externalTensorToComplexCLM V W p ((c • v) ⊗ₜ w : ExternalTensor ℝ V W p) =
      c • externalTensorToComplexCLM V W p (v ⊗ₜ w : ExternalTensor ℝ V W p) := by
  rw [externalTensorToComplexCLM_tmul, externalTensorToComplexCLM_tmul, ExternalTensor.smul_tmul']

/-- The quotient map is complex-linear in the second factor of a pure tensor. -/
theorem externalTensorToComplexCLM_tmul_smul (p : M × N) (c : ℂ) (v : V p.1) (w : W p.2) :
    externalTensorToComplexCLM V W p (v ⊗ₜ (c • w) : ExternalTensor ℝ V W p) =
      c • externalTensorToComplexCLM V W p (v ⊗ₜ w : ExternalTensor ℝ V W p) := by
  rw [externalTensorToComplexCLM_tmul, externalTensorToComplexCLM_tmul, ExternalTensor.tmul_smul]

variable (V W) in
/-- The map `v ⊗ w ↦ (v ⊗ w - (i v) ⊗ (i w)) / 2` from the complex to the real external tensor
product of two complex vector bundles, at `(x, y)` the map `TauCeti.tensorOfComplex` from
`V x ⊗[ℂ] W y` to `V x ⊗[ℝ] W y`. It is a right inverse of the quotient map
(`TauCeti.externalTensorToComplexCLM_externalTensorOfComplex`). -/
def externalTensorOfComplex (p : M × N) :
    ExternalTensor ℂ V W p →ₗ[ℝ] ExternalTensor ℝ V W p :=
  (tensorOfComplex (V p.1) (W p.2)).restrictScalars ℝ

/-- The map `externalTensorOfComplex` sends `v ⊗ w` to `(v ⊗ w - (i v) ⊗ (i w)) / 2`. -/
theorem externalTensorOfComplex_tmul (p : M × N) (v : V p.1) (w : W p.2) :
    externalTensorOfComplex V W p (v ⊗ₜ[ℂ] w : ExternalTensor ℂ V W p) =
      (2⁻¹ : ℝ) • ((v ⊗ₜ w : ExternalTensor ℝ V W p) -
        ((Complex.I • v) ⊗ₜ (Complex.I • w) : ExternalTensor ℝ V W p)) :=
  tensorOfComplex_tmul v w

/-- The map `externalTensorOfComplex` is a right inverse of the quotient map from the real to the
complex external tensor product. -/
@[simp]
theorem externalTensorToComplexCLM_externalTensorOfComplex (p : M × N)
    (z : ExternalTensor ℂ V W p) :
    externalTensorToComplexCLM V W p (externalTensorOfComplex V W p z) = z :=
  tensorToComplexCLM_tensorOfComplex (A := ((ContinuousMap.fst : C(M × N, M)) *ᵖ V) p)
    (B := ((ContinuousMap.snd : C(M × N, N)) *ᵖ W) p) z

/-- The map `externalTensorOfComplex` is natural: for complex-linear maps `φ` and `ψ` of fibres it
intertwines `φ ⊗ ψ` on the complex tensor product with `φ ⊗ ψ` on the real one. -/
theorem externalTensorOfComplex_map {M' N' : Type*} [TopologicalSpace M'] [TopologicalSpace N']
    {V' : M' → Type*} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, Module ℂ (V' x)]
    [∀ x, IsScalarTower ℝ ℂ (V' x)]
    {W' : N' → Type*} [∀ y, AddCommGroup (W' y)] [∀ y, Module ℝ (W' y)] [∀ y, Module ℂ (W' y)]
    [∀ y, IsScalarTower ℝ ℂ (W' y)] {p : M × N} {q : M' × N'} (φ : V p.1 →ₗ[ℂ] V' q.1)
    (ψ : W p.2 →ₗ[ℂ] W' q.2) (z : V p.1 ⊗[ℂ] W p.2) :
    externalTensorOfComplex V' W' q (TensorProduct.map φ ψ z) =
      TensorProduct.map (φ.restrictScalars ℝ) (ψ.restrictScalars ℝ)
        (externalTensorOfComplex V W p z) :=
  tensorOfComplex_map φ ψ z

variable (V W) in
/-- The right inverse `TauCeti.externalTensorOfComplex` of the quotient map from the real to the
complex external tensor product, as a continuous linear map. -/
def externalTensorOfComplexCLM (p : M × N) :
    ExternalTensor ℂ V W p →L[ℝ] ExternalTensor ℝ V W p :=
  ⟨externalTensorOfComplex V W p, by
    have : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional
    have : IsModuleTopology ℝ (ExternalTensor ℂ V W p) := IsModuleTopology.restrictScalars ℝ ℂ _
    exact IsModuleTopology.continuous_of_linearMap _⟩

@[simp]
theorem externalTensorOfComplexCLM_apply (p : M × N) (z : ExternalTensor ℂ V W p) :
    externalTensorOfComplexCLM V W p z = externalTensorOfComplex V W p z :=
  (rfl)

/-- The map `externalTensorOfComplexCLM` sends `v ⊗ w` to `(v ⊗ w - (i v) ⊗ (i w)) / 2`. -/
theorem externalTensorOfComplexCLM_tmul (p : M × N) (v : V p.1) (w : W p.2) :
    externalTensorOfComplexCLM V W p (v ⊗ₜ[ℂ] w : ExternalTensor ℂ V W p) =
      (2⁻¹ : ℝ) • ((v ⊗ₜ w : ExternalTensor ℝ V W p) -
        ((Complex.I • v) ⊗ₜ (Complex.I • w) : ExternalTensor ℝ V W p)) := by
  rw [externalTensorOfComplexCLM_apply, externalTensorOfComplex_tmul]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H (M × N)] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  [∀ y, TopologicalSpace (W y)] [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W]
  [VectorBundle ℝ F' W] [VectorBundle ℂ F' W]

/-- **The quotient map from the real to the complex external tensor product is a `C^n` bundle
map**, for every `n` and every model of `M × N`, such as the product model or its Euclidean
variant. -/
theorem contMDiff_externalTensorToComplexCLM :
    ContMDiff I (I.prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ProjectiveTensor ℂ F F')) n
      (fun p ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ProjectiveTensor ℂ F F')
        (E := fun p ↦ ExternalTensor ℝ V W p →L[ℝ] ExternalTensor ℂ V W p) p
        (externalTensorToComplexCLM V W p)) :=
  contMDiff_tensorToComplexCLM (E₁ := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (E₂ := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)

/-- **The right inverse of the quotient map from the real to the complex external tensor product is
a `C^n` bundle map**, for every `n` and every model of `M × N`. -/
theorem contMDiff_externalTensorOfComplex :
    ContMDiff (I.prod 𝓘(ℝ, ProjectiveTensor ℂ F F')) (I.prod 𝓘(ℝ, ProjectiveTensor ℝ F F')) n
      (fun p : TotalSpace (ProjectiveTensor ℂ F F') (ExternalTensor ℂ V W) ↦
        TotalSpace.mk' (ProjectiveTensor ℝ F F') (E := ExternalTensor ℝ V W) p.proj
          (externalTensorOfComplex V W p.proj p.snd)) :=
  contMDiff_tensorOfComplex (E₁ := (ContinuousMap.fst : C(M × N, M)) *ᵖ V)
    (E₂ := (ContinuousMap.snd : C(M × N, N)) *ᵖ W)

section Map

/-! ### Composition with a bundle map of the second factor -/

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' N]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
  {X Y : N → Type*} [∀ y, AddCommGroup (X y)] [∀ y, Module ℝ (X y)] [∀ y, TopologicalSpace (X y)]
  [TopologicalSpace (TotalSpace P X)] [FiberBundle P X] [VectorBundle ℝ P X]
  [∀ y, AddCommGroup (Y y)] [∀ y, Module ℝ (Y y)] [∀ y, Module ℂ (Y y)]
  [∀ y, IsScalarTower ℝ ℂ (Y y)] [∀ y, TopologicalSpace (Y y)]
  [TopologicalSpace (TotalSpace Q Y)] [FiberBundle Q Y] [VectorBundle ℝ Q Y] [VectorBundle ℂ Q Y]

/-- For a real-linear `C^n` bundle map `B : X → Y` from a real to a complex vector bundle, the
bundle map `v ⊗ x ↦ v ⊗ B x` from the real external tensor product `V ⊠ X` to the complex one
`V ⊠ Y` is `C^n`. -/
theorem contMDiff_externalTensorToComplexCLM_mapL [∀ y, IsTopologicalAddGroup (Y y)]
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

/-- For a real-linear `C^n` bundle map `B : Y → X` from a complex to a real vector bundle, the
bundle map `v ⊗ y ↦ (v ⊗ B y - (i v) ⊗ B (i y)) / 2` from the complex external tensor product
`V ⊠ Y` to the real one `V ⊠ X` is `C^n`. -/
theorem contMDiff_mapL_externalTensorOfComplex [∀ y, IsTopologicalAddGroup (X y)]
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

end Map

end TauCeti
