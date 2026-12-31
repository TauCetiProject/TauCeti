/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.DoubleDual
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module

/-!
# Sections of the double dual of a finite-rank bundle

For a vector bundle `V → M` with finite-dimensional model fibre `F` over a complete field, the
canonical evaluation `v ↦ (φ ↦ φ v)` identifies `C^n` sections of `V` with `C^n` sections of its
continuous double dual `fun x ↦ StrongDual 𝕜 (StrongDual 𝕜 (V x))`, linearly over the `C^n`
functions (`ContMDiffSection.doubleDualEquiv`). Smoothness in both directions is
`TauCeti.contMDiff_bundleDoubleDual` and `TauCeti.contMDiff_bundleDoubleDualEquiv_symm`. No metric
or orientation is chosen.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {n : ℕ∞ω}
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

variable (I F n V) in
/-- `C^n` sections of a finite-rank vector bundle `V` identify `C^n(M)`-linearly with `C^n` sections
of its continuous double dual, through evaluation on covectors in each fibre. -/
def doubleDualEquiv :
    Cₛ^n⟮I; F, V⟯ ≃ₗ[C^n⟮I, M; 𝕜⟯]
      Cₛ^n⟮I; StrongDual 𝕜 (StrongDual 𝕜 F), fun x ↦ StrongDual 𝕜 (StrongDual 𝕜 (V x))⟯ where
  toFun s := ⟨fun x ↦ TauCeti.bundleDoubleDual (F := F) V x (s x),
    (TauCeti.contMDiff_bundleDoubleDual (𝕜 := 𝕜) (F := F) (I := I) (n := n) V).clm_bundle_apply
      s.contMDiff⟩
  invFun s := ⟨fun x ↦ (TauCeti.bundleDoubleDualEquiv (𝕜 := 𝕜) (F := F) V x).symm (s x),
    (TauCeti.contMDiff_bundleDoubleDualEquiv_symm (𝕜 := 𝕜) (F := F) (I := I) (n := n)
      V).clm_bundle_apply s.contMDiff⟩
  map_add' s t := by ext x φ; simp
  map_smul' f s := by ext x φ; simp
  left_inv s := by
    ext x
    simp only [coeFn_mk, ← TauCeti.bundleDoubleDualEquiv_toContinuousLinearMap,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  right_inv s := by
    ext x φ
    simp only [coeFn_mk, TauCeti.bundleDoubleDual_apply]
    exact TauCeti.apply_bundleDoubleDualEquiv_symm V x (s x) φ

/-- The double-dual section of `s` evaluates a covector `φ` at `x` on `s x`. -/
@[simp]
theorem doubleDualEquiv_apply (s : Cₛ^n⟮I; F, V⟯) (x : M) (φ : StrongDual 𝕜 (V x)) :
    doubleDualEquiv I F n V s x φ = φ (s x) :=
  TauCeti.bundleDoubleDual_apply V x (s x) φ

/-- A covector `φ` at `x` takes the section of a double-dual section `s` to `s x φ`. -/
@[simp]
theorem apply_doubleDualEquiv_symm_apply
    (s : Cₛ^n⟮I; StrongDual 𝕜 (StrongDual 𝕜 F), fun x ↦ StrongDual 𝕜 (StrongDual 𝕜 (V x))⟯)
    (x : M) (φ : StrongDual 𝕜 (V x)) :
    φ ((doubleDualEquiv I F n V).symm s x) = s x φ :=
  TauCeti.apply_bundleDoubleDualEquiv_symm V x (s x) φ

end ContMDiffSection
