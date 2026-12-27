/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic

/-!
# The smooth kernel of a real Cauchy–Riemann operator

A real Cauchy–Riemann operator `D` on a complex vector bundle `V → M` is real linear on smooth
sections, so the smooth sections `s` with `D s = 0` form a real vector space
(`TauCeti.IsRealCauchyRiemannOperator.smoothKernel`), a subspace of the space of all sections.

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.smoothKernel`: the smooth sections `s` with `D s = 0`.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.IsRealCauchyRiemannOperator

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {j : SmoothAlmostComplexStructure I M}
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}

/-- **The smooth kernel of a real Cauchy–Riemann operator** `D`: the real vector space of smooth
sections `s` with `D s = 0`, as a subspace of the space of all sections. -/
def smoothKernel (hD : IsRealCauchyRiemannOperator F j D) : Submodule ℝ (∀ x, V x) where
  carrier := {s | ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (s x)) ∧ D s = 0}
  zero_mem' := by
    have h0 : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ fun x ↦ TotalSpace.mk' F x ((0 : ∀ x, V x) x) :=
      contMDiff_zeroSection ℝ V
    refine ⟨h0, funext fun x ↦ ?_⟩
    simpa using hD.smul_const 0 ((h0 x).mdifferentiableAt (by simp))
  add_mem' := fun ⟨hs, h⟩ ⟨hs', h'⟩ ↦ ⟨hs.add_section hs', funext fun x ↦ by
    rw [hD.add ((hs x).mdifferentiableAt (by simp)) ((hs' x).mdifferentiableAt (by simp)), h, h']
    exact add_zero _⟩
  smul_mem' := fun c _ ⟨hs, h⟩ ↦ ⟨hs.const_smul_section, funext fun x ↦ by
    rw [hD.smul_const c ((hs x).mdifferentiableAt (by simp)), h]
    exact smul_zero c⟩

/-- A section lies in the smooth kernel of `D` exactly when it is smooth and `D s = 0`. -/
@[simp]
theorem mem_smoothKernel_iff (hD : IsRealCauchyRiemannOperator F j D) {s : ∀ x, V x} :
    s ∈ hD.smoothKernel ↔
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (s x)) ∧ D s = 0 :=
  Iff.rfl

end TauCeti.IsRealCauchyRiemannOperator
