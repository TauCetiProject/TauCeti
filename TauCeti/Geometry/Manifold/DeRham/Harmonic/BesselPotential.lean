/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Function
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.HodgeDecomposition

/-!
# The Hodge decomposition of `H^{s,p}`-forms

Let `M` be a compact oriented Riemannian manifold of dimension `m`. The exterior derivative `d` and
the codifferential `d*` are first-order differential operators on the smooth sections of the bundles
`Λᵏ T*M`, so they act as bounded operators `H^{s+1,p} → H^{s,p}` of Bessel-potential spaces for
`1 < p < ∞`. Neither is elliptic in general, but the Hodge Laplacian `Δ = d d* + d* d` is. This file
deduces the splittings of `H^{s,p}(Λᵏ T*M)` by `d` and `d*` from the general theory for elliptic
complexes.

The fibre metric of `Λᵏ T*M` does not appear in the statements: what is used of it is that `d` and
`d*` form a Hodge complex in the algebraic sense of `LinearMap.IsHodgeComplex`.

## Main results

* `TauCeti.isHodgeComplex_mextDerivSection`, `TauCeti.isHodgeComplex_mextDerivSection_top`,
  `TauCeti.isHodgeComplex_codifferentialSection_zero`: the de Rham complex of smooth sections is a
  Hodge complex in the middle degrees, in the top degree and in degree zero.
* `TauCeti.isTopCompl_range_mextDeriv_ker_codifferential_besselPotential`:
  `H^{s,p}(Λᵏ⁺¹ T*M) = d H^{s+1,p}(Λᵏ T*M) ⊕ ker d*`.
* `TauCeti.isTopCompl_range_codifferential_ker_mextDeriv_besselPotential`:
  `H^{s,p}(Λᵏ T*M) = d* H^{s+1,p}(Λᵏ⁺¹ T*M) ⊕ ker d`.
* `TauCeti.isTopCompl_range_mextDeriv_sup_harmonic_range_codifferential_besselPotential`: the Hodge
  decomposition of `H^{s,p}`-forms into exact, harmonic and coexact ones.
* `TauCeti.finiteDimensional_besselPotential_deRhamCohomology`: the cohomology of the complex of
  `H^{s,p}`-forms is finite-dimensional.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Chapter 6.
* M. E. Taylor, *Partial Differential Equations I*, Chapter 5, and *III*, Chapter 13.
-/

public section

open Bundle
open scoped Manifold ContDiff ENNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {m k l : ℕ}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] in
/-- The zero section of `Λᵏ T*M` is the zero form. -/
private theorem ofContMDiffSection_zero :
    SmoothBundleForm.ofContMDiffSection (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n);
      CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯) = 0 := by
  rw [← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply, map_zero]

/-- A section of `Λᵏ T*M` is killed by the Hodge Laplacian exactly when it is a harmonic form. -/
private theorem mem_ker_hodgeLaplacianSection_iff (hkl : k + l = m) (s :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯) :
    s ∈ LinearMap.ker (hodgeLaplacianSection o hkl) ↔
      SmoothBundleForm.ofContMDiffSection s ∈ harmonicForms o hkl := by
  rw [mem_harmonicForms, ← ofContMDiffSection_hodgeLaplacianSection, LinearMap.mem_ker,
    ← SmoothBundleForm.ofContMDiffSection_injective.eq_iff (b := 0), ofContMDiffSection_zero]

/-- In the top degree the Hodge Laplacian is `d ∘ d*`. -/
private theorem mextDerivSection_comp_add_zero (hkl : k + 1 + 0 = m) :
    mextDerivSection 𝓘(ℝ, CoordinateSpace n) M k ∘ₗ codifferentialSection o hkl +
        (0 : PUnit.{1} →ₗ[ℝ] _) ∘ₗ (0 : _ →ₗ[ℝ] PUnit.{1}) = hodgeLaplacianSection o hkl := by
  rw [LinearMap.comp_zero, add_zero, hodgeLaplacianSection_add_one_zero_eq_comp o hkl]

/-- In degree zero the Hodge Laplacian is `d* ∘ d`. -/
private theorem codifferentialSection_comp_add_zero (hkl : 0 + 1 + l = m) (hl : 0 + (l + 1) = m) :
    codifferentialSection o hkl ∘ₗ mextDerivSection 𝓘(ℝ, CoordinateSpace n) M 0 +
        (0 : PUnit.{1} →ₗ[ℝ] _) ∘ₗ (0 : _ →ₗ[ℝ] PUnit.{1}) = hodgeLaplacianSection o hl := by
  rw [LinearMap.comp_zero, add_zero, hodgeLaplacianSection_zero_add_one_eq_comp o hl hkl]

/-- In the middle degrees the Hodge Laplacian is `d ∘ d* + d* ∘ d`. -/
private theorem mextDerivSection_comp_add_comp (hkl : k + 1 + 1 + l = m)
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
      ofContMDiffSection_zero])
  exact SmoothBundleForm.ofContMDiffSection_injective (h.trans ofContMDiffSection_zero.symm)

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
          LinearMap.mem_ker.1 hs, ofContMDiffSection_zero])
    (by rw [mem_coexactForms_add_one, ofContMDiffSection_codifferentialSection]; exact ⟨_, rfl⟩)
  exact SmoothBundleForm.ofContMDiffSection_injective (h.trans ofContMDiffSection_zero.symm)

/-- **The de Rham complex is a Hodge complex in the middle degrees**: on a compact oriented
Riemannian manifold of dimension `m = k + 2 + l`, the exterior derivatives
`Γ(Λᵏ T*M) → Γ(Λᵏ⁺¹ T*M) → Γ(Λᵏ⁺² T*M)` and the codifferentials in the other direction form a Hodge
complex. -/
theorem isHodgeComplex_mextDerivSection (hkl : k + 1 + 1 + l = m) (hkl' : k + 1 + (l + 1) = m) :
    (mextDerivSection 𝓘(ℝ, CoordinateSpace n) M k).IsHodgeComplex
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
    rw [show mextDerivSection 𝓘(ℝ, CoordinateSpace n) M k ∘ₗ codifferentialSection o hkl' +
        codifferentialSection o hkl ∘ₗ mextDerivSection 𝓘(ℝ, CoordinateSpace n) M (k + 1) =
          hodgeLaplacianSection o hkl' from
        (add_comm _ _).trans
          (hodgeLaplacianSection_add_one_add_one_eq_comp_add_comp o hkl' hkl).symm,
      ← show LinearMap.ker (hodgeLaplacianSection o hkl') = _ from
        Submodule.ext fun s ↦ (mem_ker_hodgeLaplacianSection_iff o hkl' s).trans
          (ofContMDiffSection_mem_harmonicForms_iff o hkl' s)]
    let : MeasurableSpace M := borel M
    have : BorelSpace M := ⟨rfl⟩
    have : SecondCountableTopology M :=
      ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
    exact (isCompl_range_ker_hodgeLaplacianSection o hkl').codisjoint

variable (Z : Type*) [AddCommGroup Z] [Module ℝ Z]

/-- **The de Rham complex is a Hodge complex in the top degree**: if `m = k + 1`, then
`d : Γ(Λᵏ T*M) → Γ(Λᵐ T*M)` and the zero map out of `Γ(Λᵐ T*M)` form a Hodge complex, with the
codifferential and the zero map in the other direction. -/
theorem isHodgeComplex_mextDerivSection_top (hkl : k + 1 + 0 = m) :
    (mextDerivSection 𝓘(ℝ, CoordinateSpace n) M k).IsHodgeComplex
      (0 : _ →ₗ[ℝ] Z) (codifferentialSection o hkl) 0 where
  comp_eq_zero := LinearMap.zero_comp _
  adjoint_comp_eq_zero := LinearMap.comp_zero _
  disjoint_range_ker_left := disjoint_range_mextDerivSection_ker_codifferentialSection o hkl
  disjoint_range_adjoint_ker_left :=
    disjoint_range_codifferentialSection_ker_mextDerivSection o hkl
  disjoint_range_ker_right := by simp
  disjoint_range_adjoint_ker_right := by simp
  codisjoint_range_ker_inf_ker := by
    rw [LinearMap.comp_zero, add_zero, LinearMap.ker_zero, inf_top_eq,
      ← hodgeLaplacianSection_add_one_zero_eq_comp o hkl,
      ← show LinearMap.ker (hodgeLaplacianSection o hkl) = _ from
        Submodule.ext fun s ↦ (mem_ker_hodgeLaplacianSection_iff o hkl s).trans
          (ofContMDiffSection_mem_harmonicForms_top_iff o hkl s)]
    exact (isCompl_range_ker_hodgeLaplacianSection_top o hkl).codisjoint

/-- **The de Rham complex is a Hodge complex in degree zero**: if `m = 1 + l`, then
`d* : Γ(Λ¹ T*M) → Γ(Λ⁰ T*M)` and the zero map out of `Γ(Λ⁰ T*M)` form a Hodge complex, with the
exterior derivative and the zero map in the other direction. -/
theorem isHodgeComplex_codifferentialSection_zero (hkl : 0 + 1 + l = m) :
    (codifferentialSection o hkl).IsHodgeComplex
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
    rw [LinearMap.comp_zero, add_zero, LinearMap.ker_zero, inf_top_eq,
      ← hodgeLaplacianSection_zero_add_one_eq_comp o hl hkl,
      ← show LinearMap.ker (hodgeLaplacianSection o hl) = _ from
        Submodule.ext fun s ↦ (mem_ker_hodgeLaplacianSection_iff o hl s).trans
          (ofContMDiffSection_mem_harmonicForms_zero_iff o hl s)]
    exact (isCompl_range_ker_hodgeLaplacianSection_zero o hl).codisjoint

/-! ### The de Rham complex on `H^{s,p}` -/

omit [CompactSpace M] in
/-- A second-order operator that equals the Hodge Laplacian is elliptic. -/
private theorem isSectionElliptic_of_eq_hodgeLaplacianSection (hkl : k + l = m)
    {T : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯}
    (hT : T = hodgeLaplacianSection o hkl) :
    IsSectionElliptic ⟨T, hT ▸ hodgeLaplacianSection_mem_differentialOperators_two o hkl⟩ := by
  subst hT
  exact (isSectionLaplaceType_hodgeLaplacianSection o hkl).isSectionElliptic

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (fun x : M ↦
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1 + 1)]→L[ℝ] Trivial M ℝ x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {q r s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **`H^{s,p}(Λᵏ⁺¹ T*M) = d H^{s+1,p}(Λᵏ T*M) ⊕ ker d*`** for every real `s` and `1 < p < ∞`, as a
topological direct sum, on a compact oriented Riemannian manifold. The first summand is closed
although `d` is not elliptic. The index `t` of the space in which `d* u = 0` is read is irrelevant,
as long as `t + 1 ≤ s`. -/
theorem isTopCompl_range_mextDeriv_ker_codifferential_besselPotential (hkl : k + 1 + l = m)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + (1 : ℕ) = r) (ht : t + (1 : ℕ) ≤ s) :
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top
      (mextDerivSection_mem_differentialOperators_one I₀ M k) hr.le).range.IsTopCompl
    (B.besselPotentialDifferentialOperatorCLM A hp hp_top
      (codifferentialSection_mem_differentialOperators_one o hkl) ht).ker := by
  have hrk : r + (1 : ℕ) ≤ s + (2 : ℕ) := by subst hr; push_cast; linarith
  rcases l with _ | l
  · exact (isSectionElliptic_of_eq_hodgeLaplacianSection o hkl
      (mextDerivSection_comp_add_zero o hkl))
      |>.isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_isHodgeComplex A B _ _
        (isHodgeComplex_mextDerivSection_top o _ hkl) hp hp_top _ hrk _
  · have hkl' : k + 1 + 1 + l = m := by omega
    exact (isSectionElliptic_of_eq_hodgeLaplacianSection o hkl
      (mextDerivSection_comp_add_comp o hkl' hkl))
      |>.isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_isHodgeComplex A B _ _
        (isHodgeComplex_mextDerivSection o hkl' hkl) hp hp_top _ hrk _

/-- **`H^{s,p}(Λᵏ T*M) = d* H^{s+1,p}(Λᵏ⁺¹ T*M) ⊕ ker d`** for every real `s` and `1 < p < ∞`, as a
topological direct sum, on a compact oriented Riemannian manifold. -/
theorem isTopCompl_range_codifferential_ker_mextDeriv_besselPotential (hkl : k + 1 + l = m)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + (1 : ℕ) = r) (ht : t + (1 : ℕ) ≤ s) :
    (B.besselPotentialDifferentialOperatorCLM A hp hp_top
      (codifferentialSection_mem_differentialOperators_one o hkl) hr.le).range.IsTopCompl
    (A.besselPotentialDifferentialOperatorCLM B hp hp_top
      (mextDerivSection_mem_differentialOperators_one I₀ M k) ht).ker := by
  have hrk : r + (1 : ℕ) ≤ s + (2 : ℕ) := by subst hr; push_cast; linarith
  rcases k with _ | k
  · have hl : 0 + (l + 1) = m := by omega
    exact (isSectionElliptic_of_eq_hodgeLaplacianSection o hl
      (codifferentialSection_comp_add_zero o hkl hl))
      |>.isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_isHodgeComplex B A _ _
        (isHodgeComplex_codifferentialSection_zero o _ hkl) hp hp_top _ hrk _
  · have hkl' : k + 1 + (l + 1) = m := by omega
    exact (isSectionElliptic_of_eq_hodgeLaplacianSection o hkl' ((add_comm _ _).trans
      (mextDerivSection_comp_add_comp o hkl hkl')))
      |>.isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_isHodgeComplex B A _ _
        (isHodgeComplex_mextDerivSection o hkl hkl').symm hp hp_top _ hrk _

/-- **A harmonic form in `d H^{s+1,p}(Λᵏ T*M)` vanishes**, for a compact oriented Riemannian
manifold and `1 < p < ∞`. -/
theorem disjoint_range_mextDeriv_harmonic_besselPotential (hkl : k + 1 + l = m)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + (1 : ℕ) = r) :
    Disjoint (A.besselPotentialDifferentialOperatorCLM B hp hp_top
        (mextDerivSection_mem_differentialOperators_one I₀ M k) hr.le).range
      ((LinearMap.ker (hodgeLaplacianSection o hkl)).map
        (B.besselPotentialOfContMDiffSection s hp hp_top)) := by
  refine (isTopCompl_range_mextDeriv_ker_codifferential_besselPotential o A B hkl hp hp_top hr
    (sub_add_cancel s (1 : ℕ)).le).isCompl.disjoint.mono_right ?_
  rintro _ ⟨v, hv, rfl⟩
  have hv' := ((ofContMDiffSection_mem_harmonicForms_iff o hkl v).1
    ((mem_ker_hodgeLaplacianSection_iff o hkl v).1 hv)).1
  simp [LinearMap.mem_ker.1 hv']

/-- **The Hodge decomposition of `H^{s,p}`-forms**: on a compact oriented Riemannian manifold of
dimension `m = k + 2 + l`, for every real `s` and `1 < p < ∞`,
`H^{s,p}(Λᵏ⁺¹ T*M) = (d H^{s+1,p}(Λᵏ T*M) ⊕ ℋᵏ⁺¹) ⊕ d* H^{s+1,p}(Λᵏ⁺² T*M)`, where `ℋᵏ⁺¹` consists
of the smooth harmonic forms and the outer sum is a topological direct sum. The inner sum is direct
by `TauCeti.disjoint_range_mextDeriv_harmonic_besselPotential`. -/
theorem isTopCompl_range_mextDeriv_sup_harmonic_range_codifferential_besselPotential
    (hkl : k + 1 + 1 + l = m) (hkl' : k + 1 + (l + 1) = m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + (1 : ℕ) = r) :
    ((A.besselPotentialDifferentialOperatorCLM B hp hp_top
        (mextDerivSection_mem_differentialOperators_one I₀ M k) hr.le).range ⊔
      (LinearMap.ker (hodgeLaplacianSection o hkl')).map
        (B.besselPotentialOfContMDiffSection s hp hp_top)).IsTopCompl
      (C.besselPotentialDifferentialOperatorCLM B hp hp_top
        (codifferentialSection_mem_differentialOperators_one o hkl) hr.le).range := by
  have hrk : r + (1 : ℕ) ≤ s + (2 : ℕ) := by subst hr; push_cast; linarith
  have hH := isHodgeComplex_mextDerivSection o hkl hkl'
  rw [← mextDerivSection_comp_add_comp o hkl hkl', hH.ker_comp_add_comp]
  exact (isSectionElliptic_of_eq_hodgeLaplacianSection o hkl'
    (mextDerivSection_comp_add_comp o hkl hkl'))
    |>.isTopCompl_range_sup_map_ker_inf_ker_range_besselPotentialDifferentialOperatorCLM A B C
      (mextDerivSection_mem_differentialOperators_one I₀ M k)
      (codifferentialSection_mem_differentialOperators_one o hkl')
      (mextDerivSection_mem_differentialOperators_one I₀ M (k + 1))
      (codifferentialSection_mem_differentialOperators_one o hkl)
      hH hp hp_top _ hrk _ hrk

include o in
/-- **The de Rham cohomology of `H^{s,p}`-forms is finite-dimensional**: on a compact oriented
Riemannian manifold of dimension `m = k + 2 + l`, the closed forms in `H^{s,p}(Λᵏ⁺¹ T*M)` modulo
`d H^{s+1,p}(Λᵏ T*M)` have finite dimension. By
`TauCeti.IsSectionElliptic.besselPotentialCohomologyEquiv` the quotient is the cohomology of the
smooth forms. -/
theorem finiteDimensional_besselPotential_deRhamCohomology
    (hkl : k + 1 + 1 + l = m) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + (1 : ℕ) = r)
    (hq : q + (1 : ℕ) ≤ s) :
    FiniteDimensional ℝ ((B.besselPotentialDifferentialOperatorCLM C hp hp_top
      (mextDerivSection_mem_differentialOperators_one I₀ M (k + 1)) hq).ker ⧸
      (A.besselPotentialDifferentialOperatorCLM B hp hp_top
        (mextDerivSection_mem_differentialOperators_one I₀ M k) hr.le).range.comap
      (B.besselPotentialDifferentialOperatorCLM C hp hp_top
        (mextDerivSection_mem_differentialOperators_one I₀ M (k + 1)) hq).ker.subtype) := by
  have hkl' : k + 1 + (l + 1) = m := by omega
  have hrk : r + (1 : ℕ) ≤ s + (2 : ℕ) := by subst hr; push_cast; linarith
  exact (isSectionElliptic_of_eq_hodgeLaplacianSection o hkl'
    (mextDerivSection_comp_add_comp o hkl hkl'))
    |>.finiteDimensional_ker_quotient_range_besselPotentialDifferentialOperatorCLM A B C
      (mextDerivSection_mem_differentialOperators_one I₀ M k)
      (codifferentialSection_mem_differentialOperators_one o hkl')
      (mextDerivSection_mem_differentialOperators_one I₀ M (k + 1))
      (codifferentialSection_mem_differentialOperators_one o hkl)
      (isHodgeComplex_mextDerivSection o hkl hkl') hp hp_top _ hrk _

end TauCeti
