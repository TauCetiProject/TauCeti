/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential

/-!
# Harmonic forms as sections of the form bundles

On a compact oriented boundaryless Riemannian manifold of dimension `m`, a smooth section of the
bundle `Λᵏ⁺¹ T*M` is killed by the codifferential `d*` (`TauCeti.codifferentialSection`) and the
exterior derivative `d` (`TauCeti.mextDerivSection`) exactly when the corresponding smooth form is
harmonic (`TauCeti.harmonicForms`). So these sections have the dimension of the harmonic forms.

## Main results

* `TauCeti.mem_ker_codifferentialSection_inf_ker_mextDerivSection_iff`: the sections killed by
  `d*` and `d` are the harmonic forms.
* `TauCeti.finrank_ker_codifferentialSection_inf_ker_mextDerivSection`: they have the dimension of
  the harmonic forms.
-/

public section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {m k l : ℕ} (o : Manifold.Orientation I M (Fin m))

/-- **Harmonic forms are the harmonic sections.** A smooth section of `Λᵏ⁺¹ T*M` is killed by the
codifferential and the exterior derivative exactly when the corresponding smooth form is
harmonic. -/
theorem mem_ker_codifferentialSection_inf_ker_mextDerivSection_iff (hkl : k + 1 + l = m)
    (s : Cₛ^∞⟮I; E [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯) :
    s ∈ LinearMap.ker (codifferentialSection o hkl) ⊓
        LinearMap.ker (mextDerivSection I M (k + 1)) ↔
      SmoothBundleForm.ofContMDiffSection s ∈ harmonicForms o hkl := by
  rw [mem_harmonicForms_add_one_iff, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    ← ofContMDiffSection_mextDerivSection, ← ofContMDiffSection_codifferentialSection, and_comm]
  simp only [← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply, LinearEquiv.map_eq_zero_iff]

/-- The smooth sections of `Λᵏ⁺¹ T*M` killed by the codifferential and the exterior derivative
have the dimension of the harmonic `(k + 1)`-forms. -/
theorem finrank_ker_codifferentialSection_inf_ker_mextDerivSection (hkl : k + 1 + l = m) :
    finrank ℝ ↥(LinearMap.ker (codifferentialSection o hkl) ⊓
      LinearMap.ker (mextDerivSection I M (k + 1))) = finrank ℝ (harmonicForms o hkl) := by
  refine (LinearEquiv.ofSubmodules
    (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) (k + 1)).symm _ _ ?_).finrank_eq
  ext α
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm,
    mem_ker_codifferentialSection_inf_ker_mextDerivSection_iff]
  simp

end TauCeti
