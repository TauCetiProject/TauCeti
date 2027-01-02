/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Function
public import TauCeti.LinearAlgebra.LinearMap.HodgeDecomposition

/-!
# The Hodge decomposition of the de Rham complex of smooth sections

Let `M` be a compact oriented Riemannian manifold of dimension `m`. The exterior derivative `d` and
the codifferential `d*` on the smooth sections of the bundles `Λᵏ T*M` have a Hodge decomposition
in the algebraic sense of `LinearMap.HasHodgeDecomposition`: `d ∘ d = 0` and `d* ∘ d* = 0`, exact
and coclosed sections vanish, as do coexact and closed ones, and the smooth sections split into the
range and the kernel of the Hodge Laplacian `Δ = d d* + d* d`. Results about complexes with a Hodge
decomposition, such as their splittings in Sobolev spaces, therefore apply to the de Rham complex.

## Main results

* `TauCeti.hasHodgeDecomposition_mextDerivSection`,
  `TauCeti.hasHodgeDecomposition_mextDerivSection_top`,
  `TauCeti.hasHodgeDecomposition_codifferentialSection_zero`: the de Rham complex of smooth sections
  has a Hodge decomposition in the middle degrees, in the top degree and in degree zero.
* `TauCeti.mextDerivSection_comp_add_comp_eq_hodgeLaplacianSection`,
  `TauCeti.mextDerivSection_comp_add_zero_eq_hodgeLaplacianSection`,
  `TauCeti.codifferentialSection_comp_add_zero_eq_hodgeLaplacianSection`: the Laplacians of these
  complexes are the Hodge Laplacian.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Chapter 6.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {m k l : ℕ}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

/-! ### The Laplacians of the de Rham complex -/

variable (Z : Type*) [AddCommGroup Z] [Module ℝ Z]

/-- In the top degree the Laplacian `d ∘ d* + 0 ∘ 0` of the de Rham complex is the Hodge
Laplacian. -/
theorem mextDerivSection_comp_add_zero_eq_hodgeLaplacianSection (hkl : k + 1 + 0 = m) :
    mextDerivSection 𝓘(ℝ, CoordinateSpace n) M k ∘ₗ codifferentialSection o hkl +
        (0 : Z →ₗ[ℝ] _) ∘ₗ (0 : _ →ₗ[ℝ] Z) = hodgeLaplacianSection o hkl := by
  rw [LinearMap.comp_zero, add_zero, hodgeLaplacianSection_add_one_zero_eq_comp o hkl]

/-- In degree zero the Laplacian `d* ∘ d + 0 ∘ 0` of the de Rham complex is the Hodge Laplacian. -/
theorem codifferentialSection_comp_add_zero_eq_hodgeLaplacianSection (hkl : 0 + 1 + l = m)
    (hl : 0 + (l + 1) = m) :
    codifferentialSection o hkl ∘ₗ mextDerivSection 𝓘(ℝ, CoordinateSpace n) M 0 +
        (0 : Z →ₗ[ℝ] _) ∘ₗ (0 : _ →ₗ[ℝ] Z) = hodgeLaplacianSection o hl := by
  rw [LinearMap.comp_zero, add_zero, hodgeLaplacianSection_zero_add_one_eq_comp o hl hkl]

/-- In the middle degrees the Laplacian `d ∘ d* + d* ∘ d` of the de Rham complex is the Hodge
Laplacian. -/
theorem mextDerivSection_comp_add_comp_eq_hodgeLaplacianSection (hkl : k + 1 + 1 + l = m)
    (hkl' : k + 1 + (l + 1) = m) :
    mextDerivSection 𝓘(ℝ, CoordinateSpace n) M k ∘ₗ codifferentialSection o hkl' +
        codifferentialSection o hkl ∘ₗ mextDerivSection 𝓘(ℝ, CoordinateSpace n) M (k + 1) =
      hodgeLaplacianSection o hkl' :=
  (add_comm _ _).trans (hodgeLaplacianSection_add_one_add_one_eq_comp_add_comp o hkl' hkl).symm

variable [T2Space M] [CompactSpace M]

/-! ### The de Rham complex of smooth sections -/

/-- **A coclosed exact section of `Λᵏ⁺¹ T*M` vanishes.** -/
theorem disjoint_range_mextDerivSection_ker_codifferentialSection (hkl : k + 1 + l = m) :
    Disjoint (LinearMap.range (mextDerivSection 𝓘(ℝ, CoordinateSpace n) M k))
      (LinearMap.ker (codifferentialSection o hkl)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨s, rfl⟩ hs
  have h := eq_zero_of_mem_exactForms_of_codifferential_eq_zero o hkl
    (φ := SmoothBundleForm.ofContMDiffSection (mextDerivSection 𝓘(ℝ, CoordinateSpace n) M k s))
    (by
      rw [exactForms_succ, ofContMDiffSection_mextDerivSection]
      exact LinearMap.mem_range_self _ _)
    (by rw [← ofContMDiffSection_codifferentialSection, LinearMap.mem_ker.1 hs,
      ← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply, map_zero])
  simpa only [← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply,
    LinearEquiv.map_eq_zero_iff] using h

/-- **A closed coexact section of `Λᵏ T*M` vanishes.** -/
theorem disjoint_range_codifferentialSection_ker_mextDerivSection (hkl : k + 1 + l = m) :
    Disjoint (LinearMap.range (codifferentialSection o hkl))
      (LinearMap.ker (mextDerivSection 𝓘(ℝ, CoordinateSpace n) M k)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨s, rfl⟩ hs
  have h := Submodule.disjoint_def.1
    (disjoint_closedForms_coexactForms o (show k + (l + 1) = m by omega))
    (SmoothBundleForm.ofContMDiffSection (codifferentialSection o hkl s))
    (by rw [mem_closedForms_iff_mextDerivₗ_eq_zero, ← ofContMDiffSection_mextDerivSection,
          LinearMap.mem_ker.1 hs, ← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply,
          map_zero])
    (by rw [mem_coexactForms_add_one, ofContMDiffSection_codifferentialSection]; exact ⟨_, rfl⟩)
  simpa only [← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply,
    LinearEquiv.map_eq_zero_iff] using h

/-- **The Hodge decomposition of the de Rham complex in the middle degrees**: on a compact oriented
Riemannian manifold of dimension `m = k + 2 + l`, the exterior derivatives
`Γ(Λᵏ T*M) → Γ(Λᵏ⁺¹ T*M) → Γ(Λᵏ⁺² T*M)` have a Hodge decomposition with respect to the
codifferentials in the other direction. -/
theorem hasHodgeDecomposition_mextDerivSection (hkl : k + 1 + 1 + l = m)
    (hkl' : k + 1 + (l + 1) = m) :
    (mextDerivSection 𝓘(ℝ, CoordinateSpace n) M k).HasHodgeDecomposition
      (mextDerivSection 𝓘(ℝ, CoordinateSpace n) M (k + 1)) (codifferentialSection o hkl')
      (codifferentialSection o hkl) where
  comp_eq_zero := mextDerivSection_comp_mextDerivSection
  adjoint_comp_eq_zero := codifferentialSection_comp_codifferentialSection o hkl' hkl
  disjoint_range_ker_left := disjoint_range_mextDerivSection_ker_codifferentialSection o hkl'
  disjoint_range_adjoint_ker_left :=
    disjoint_range_codifferentialSection_ker_mextDerivSection o hkl'
  disjoint_range_ker_right := disjoint_range_mextDerivSection_ker_codifferentialSection o hkl
  disjoint_range_adjoint_ker_right :=
    disjoint_range_codifferentialSection_ker_mextDerivSection o hkl
  codisjoint_range_ker_inf_ker := by
    rw [mextDerivSection_comp_add_comp_eq_hodgeLaplacianSection o hkl hkl',
      ← ker_hodgeLaplacianSection o hkl']
    let : MeasurableSpace M := borel M
    have : BorelSpace M := ⟨rfl⟩
    have : SecondCountableTopology M :=
      ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
    exact (isCompl_range_ker_hodgeLaplacianSection o hkl').codisjoint

/-- **The Hodge decomposition of the de Rham complex in the top degree**: if `m = k + 1`, then
`d : Γ(Λᵏ T*M) → Γ(Λᵐ T*M)` and the zero map out of `Γ(Λᵐ T*M)` have a Hodge decomposition
with respect to the codifferential and the zero map in the other direction. -/
theorem hasHodgeDecomposition_mextDerivSection_top (hkl : k + 1 + 0 = m) :
    (mextDerivSection 𝓘(ℝ, CoordinateSpace n) M k).HasHodgeDecomposition
      (0 : _ →ₗ[ℝ] Z) (codifferentialSection o hkl) 0 where
  comp_eq_zero := LinearMap.zero_comp _
  adjoint_comp_eq_zero := LinearMap.comp_zero _
  disjoint_range_ker_left := disjoint_range_mextDerivSection_ker_codifferentialSection o hkl
  disjoint_range_adjoint_ker_left :=
    disjoint_range_codifferentialSection_ker_mextDerivSection o hkl
  disjoint_range_ker_right := by simp
  disjoint_range_adjoint_ker_right := by simp
  codisjoint_range_ker_inf_ker := by
    rw [mextDerivSection_comp_add_zero_eq_hodgeLaplacianSection o Z hkl, LinearMap.ker_zero,
      inf_top_eq, ← ker_hodgeLaplacianSection_top o hkl]
    exact (isCompl_range_ker_hodgeLaplacianSection_top o hkl).codisjoint

/-- **The Hodge decomposition of the de Rham complex in degree zero**: if `m = 1 + l`, then
`d* : Γ(Λ¹ T*M) → Γ(Λ⁰ T*M)` and the zero map out of `Γ(Λ⁰ T*M)` have a Hodge decomposition
with respect to the exterior derivative and the zero map in the other direction. -/
theorem hasHodgeDecomposition_codifferentialSection_zero (hkl : 0 + 1 + l = m) :
    (codifferentialSection o hkl).HasHodgeDecomposition
      (0 : _ →ₗ[ℝ] Z) (mextDerivSection 𝓘(ℝ, CoordinateSpace n) M 0) 0 where
  comp_eq_zero := LinearMap.zero_comp _
  adjoint_comp_eq_zero := LinearMap.comp_zero _
  disjoint_range_ker_left := disjoint_range_codifferentialSection_ker_mextDerivSection o hkl
  disjoint_range_adjoint_ker_left :=
    disjoint_range_mextDerivSection_ker_codifferentialSection o hkl
  disjoint_range_ker_right := by simp
  disjoint_range_adjoint_ker_right := by simp
  codisjoint_range_ker_inf_ker := by
    have hl : 0 + (l + 1) = m := by omega
    rw [codifferentialSection_comp_add_zero_eq_hodgeLaplacianSection o Z hkl hl,
      LinearMap.ker_zero, inf_top_eq, ← ker_hodgeLaplacianSection_zero o hl]
    exact (isCompl_range_ker_hodgeLaplacianSection_zero o hl).codisjoint

end TauCeti
