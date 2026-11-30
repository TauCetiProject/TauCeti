/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential

/-!
# Local harmonic primitives of closed and coclosed one-forms

A closed real one-form has local primitives by the degree-one Poincaré lemma. When the form is
also coclosed, each such primitive is harmonic: the Hodge Laplacian of a function is minus its
Laplace–Beltrami operator, and the codifferential at a point depends only on the germ of the form.
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A closed and coclosed one-form is locally the differential of a smooth harmonic function. -/
theorem exists_local_harmonic_primitive {m l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hkl : 0 + 1 + l = m) (a : SmoothForm I M ℝ 1)
    (ha : mextDerivₗ I 1 a = 0) (hδ : codifferential o hkl a = 0) (x : M) :
    ∃ g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, ∃ U : Set M, x ∈ U ∧
      IsPrimitiveOn (a : RoughForm I M ℝ 1) g U ∧ EqOn (Manifold.laplaceBeltrami I g) 0 U := by
  obtain ⟨g, hg, U, hx, hp⟩ := exists_contMDiff_isPrimitiveOn (r := ⊤) le_top a.isSmoothForm
    (by simpa only [mextDerivₗ_apply, Submodule.coe_zero] using congrArg Subtype.val ha) x
  let f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨g, hg⟩
  refine ⟨f, U, hx, hp, fun y hy ↦ ?_⟩
  have heq : ∀ᶠ z in 𝓝 y, (mextDerivₗ I 0 (ofFunction f)).val z = a.val z := by
    filter_upwards [hp.isOpen.mem_nhds hy] with z hz
    rw [mextDerivₗ_apply, coe_ofFunction]
    exact hp.mextDeriv_eq z hz
  have hcod := codifferential_congr_of_eventuallyEq o hkl heq
  have hΔ := hodgeLaplacian_ofFunction_apply_zero (l := l + 1) o (by omega) f y
  rw [hodgeLaplacian_zero_add_one o _ hkl, hcod, hδ, Submodule.coe_zero, Pi.zero_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hΔ
  exact neg_eq_zero.1 hΔ.symm

end TauCeti.SmoothForm
