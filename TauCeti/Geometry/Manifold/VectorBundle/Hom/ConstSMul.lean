/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Multiplication by a constant as a bundle endomorphism

Let `V → M` be a real vector bundle which is also a vector bundle over a normed field extension
`𝕜` of `ℝ`, for instance a complex vector bundle over a real manifold. Multiplication by a
constant `c : 𝕜` on the fibres is a real-linear bundle endomorphism
(`TauCeti.fiberSMulCLM`), and it is a smooth section of the real endomorphism bundle
(`TauCeti.contMDiff_fiberSMulCLM`), with no finiteness or regularity assumption on the bundle. For
`𝕜 = ℂ` and `c = i` this is the complex structure of `V` seen as a real bundle.

## Main declarations

* `TauCeti.fiberSMulCLM`: multiplication by a constant on the fibres, as real-linear maps.
* `TauCeti.contMDiff_fiberSMulCLM`: multiplication by a constant is a smooth bundle map.
* `TauCeti.contMDiff_distribSMul_toLinearMap`: multiplication by a constant is a smooth map of
  total spaces.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, IsScalarTower ℝ 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕜 F V]

/-- Multiplication by a constant `c` of a normed field extension `𝕜` of `ℝ` on the fibres of a
`𝕜`-linear bundle, as continuous real-linear maps. -/
def fiberSMulCLM (c : 𝕜) (x : M) : V x →L[ℝ] V x :=
  have := VectorBundle.continuousSMul 𝕜 F V x
  c • ContinuousLinearMap.id ℝ (V x)

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V] in
@[simp]
theorem fiberSMulCLM_apply (c : 𝕜) (x : M) (v : V x) : fiberSMulCLM F V c x v = c • v :=
  (rfl)

/-- Multiplication by a constant is a smooth section of the endomorphism bundle. -/
theorem contMDiff_fiberSMulCLM (c : 𝕜) {n : ℕ∞ω} :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n (fun x ↦
      TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ V x →L[ℝ] V x) x (fiberSMulCLM F V c x)) := by
  have (x : M) := VectorBundle.continuousSMul 𝕜 F V x
  exact contMDiffOn_univ.1 (Manifold.contMDiffOn_hom_const_smul c
    (contMDiff_id_endomorphism (𝕜 := ℝ) (I := I) (F₁ := F) (V := V)).contMDiffOn)

variable (I) in
omit [IsScalarTower ℝ 𝕜 F] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V] in
/-- Multiplication by a constant `c` on the fibres, as a family of real-linear maps, is a smooth
bundle map. -/
theorem contMDiff_distribSMul_toLinearMap (c : 𝕜) :
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞ fun p : TotalSpace F V ↦
      (⟨p.proj, DistribSMul.toLinearMap ℝ (V p.proj) c p.snd⟩ : TotalSpace F V) :=
  (contMDiff_const (c := c)).smul_totalSpace contMDiff_id

end TauCeti
