/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeComplex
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
`d*` form a Hodge complex in the algebraic sense of `LinearMap.IsHodgeComplex`
(`TauCeti.isHodgeComplex_mextDerivSection`).

## Main results

* `TauCeti.isTopCompl_range_mextDeriv_ker_codifferential_besselPotential`:
  `H^{s,p}(Λᵏ⁺¹ T*M) = d H^{s+1,p}(Λᵏ T*M) ⊕ ker d*`.
* `TauCeti.isTopCompl_range_codifferential_ker_mextDeriv_besselPotential`:
  `H^{s,p}(Λᵏ T*M) = d* H^{s+1,p}(Λᵏ⁺¹ T*M) ⊕ ker d`.
* `TauCeti.isTopCompl_range_mextDeriv_sup_harmonic_range_codifferential_besselPotential`: the Hodge
  decomposition of `H^{s,p}`-forms into exact, harmonic and coexact ones, in the degrees `k + 1`
  strictly between `0` and `m`.
* `TauCeti.finiteDimensional_ker_mextDeriv_quotient_range_mextDeriv_besselPotential`: the cohomology
  of the complex of `H^{s,p}`-forms is finite-dimensional in the degrees `k + 1` strictly between
  `0` and `m`.
* `TauCeti.finiteDimensional_ker_mextDeriv_besselPotential_zero`,
  `TauCeti.finiteDimensional_quotient_range_mextDeriv_besselPotential_top`: it is finite-dimensional
  in degree `0` and in the top degree `m` as well.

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

variable [T2Space M] [CompactSpace M]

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
      (mextDerivSection_comp_add_zero_eq_hodgeLaplacianSection o PUnit.{1} hkl))
      |>.isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_isHodgeComplex A B _ _
        (isHodgeComplex_mextDerivSection_top o _ hkl) hp hp_top _ hrk _
  · have hkl' : k + 1 + 1 + l = m := by omega
    exact (isSectionElliptic_of_eq_hodgeLaplacianSection o hkl
      (mextDerivSection_comp_add_comp_eq_hodgeLaplacianSection o hkl' hkl))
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
      (codifferentialSection_comp_add_zero_eq_hodgeLaplacianSection o PUnit.{1} hkl hl))
      |>.isTopCompl_range_ker_besselPotentialDifferentialOperatorCLM_of_isHodgeComplex B A _ _
        (isHodgeComplex_codifferentialSection_zero o _ hkl) hp hp_top _ hrk _
  · have hkl' : k + 1 + (l + 1) = m := by omega
    exact (isSectionElliptic_of_eq_hodgeLaplacianSection o hkl' ((add_comm _ _).trans
      (mextDerivSection_comp_add_comp_eq_hodgeLaplacianSection o hkl hkl')))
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
  rw [ker_hodgeLaplacianSection] at hv
  simp [LinearMap.mem_ker.1 hv.1]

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
  rw [← mextDerivSection_comp_add_comp_eq_hodgeLaplacianSection o hkl hkl', hH.ker_comp_add_comp]
  exact (isSectionElliptic_of_eq_hodgeLaplacianSection o hkl'
    (mextDerivSection_comp_add_comp_eq_hodgeLaplacianSection o hkl hkl'))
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
theorem finiteDimensional_ker_mextDeriv_quotient_range_mextDeriv_besselPotential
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
    (mextDerivSection_comp_add_comp_eq_hodgeLaplacianSection o hkl hkl'))
    |>.finiteDimensional_ker_quotient_range_besselPotentialDifferentialOperatorCLM A B C
      (mextDerivSection_mem_differentialOperators_one I₀ M k)
      (codifferentialSection_mem_differentialOperators_one o hkl')
      (mextDerivSection_mem_differentialOperators_one I₀ M (k + 1))
      (codifferentialSection_mem_differentialOperators_one o hkl)
      (isHodgeComplex_mextDerivSection o hkl hkl') hp hp_top _ hrk _

include o in
/-- **Closed `H^{s,p}`-functions form a finite-dimensional space**: on a compact oriented Riemannian
manifold of dimension `m = 1 + l`, for every real `s` and `1 < p < ∞`, the kernel of
`d : H^{s,p}(Λ⁰ T*M) → H^{q,p}(Λ¹ T*M)` is finite-dimensional. It is the de Rham cohomology of
`H^{s,p}`-forms in degree zero. -/
theorem finiteDimensional_ker_mextDeriv_besselPotential_zero
    (A₀ : SquareChartPartition ι I₀ ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) →L[ℝ] DensityBundle I₀ M x))
    (B₁ : SquareChartPartition κ I₀ ((CoordinateSpace n [⋀^Fin (0 + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x : M ↦ (TangentSpace I₀ x [⋀^Fin (0 + 1)]→L[ℝ] Trivial M ℝ x) →L[ℝ]
        DensityBundle I₀ M x))
    (hkl : 0 + 1 + l = m) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hq : q + (1 : ℕ) ≤ s) :
    FiniteDimensional ℝ (A₀.besselPotentialDifferentialOperatorCLM B₁ hp hp_top
      (mextDerivSection_mem_differentialOperators_one I₀ M 0) hq).ker := by
  have hl : 0 + (l + 1) = m := by omega
  -- `d* ∘ d` is the Hodge Laplacian, so the kernel of `d` is smooth and finite-dimensional.
  have hLe := isSectionElliptic_of_eq_hodgeLaplacianSection o hl
    (hodgeLaplacianSection_zero_add_one_eq_comp o hl hkl).symm
  have := IsSectionElliptic.finiteDimensional_ker _ hLe
  have : FiniteDimensional ℝ (LinearMap.ker (mextDerivSection I₀ M 0)) :=
    Submodule.finiteDimensional_of_le
      (LinearMap.ker_le_ker_comp (mextDerivSection I₀ M 0) (codifferentialSection o hkl))
  rw [hLe.ker_besselPotentialDifferentialOperatorCLM_of_comp A₀ B₁
    (mextDerivSection_mem_differentialOperators_one I₀ M 0)
    (codifferentialSection_mem_differentialOperators_one o hkl) hp hp_top hq]
  infer_instance

include o in
/-- **The top-degree de Rham cohomology of `H^{s,p}`-forms is finite-dimensional**: on a compact
oriented Riemannian manifold of dimension `m = k + 1`, for every real `s` and `1 < p < ∞`, the
quotient of `H^{s,p}(Λᵐ T*M)` by `d H^{s+1,p}(Λᵏ T*M)` is finite-dimensional. -/
theorem finiteDimensional_quotient_range_mextDeriv_besselPotential_top (hkl : k + 1 + 0 = m)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hr : s + (1 : ℕ) = r) :
    FiniteDimensional ℝ (B.besselPotentialSpace s p ⧸
      (A.besselPotentialDifferentialOperatorCLM B hp hp_top
        (mextDerivSection_mem_differentialOperators_one I₀ M k) hr.le).range) := by
  have ht : s - (1 : ℕ) + (1 : ℕ) ≤ s := (sub_add_cancel _ _).le
  -- `d ∘ d*` is the Hodge Laplacian, so the kernel of `d*` is smooth and finite-dimensional.
  have hLe := isSectionElliptic_of_eq_hodgeLaplacianSection o hkl
    (hodgeLaplacianSection_add_one_zero_eq_comp o hkl).symm
  have := IsSectionElliptic.finiteDimensional_ker _ hLe
  have : FiniteDimensional ℝ (LinearMap.ker (codifferentialSection o hkl)) :=
    Submodule.finiteDimensional_of_le
      (LinearMap.ker_le_ker_comp (codifferentialSection o hkl) (mextDerivSection I₀ M k))
  have : FiniteDimensional ℝ (B.besselPotentialDifferentialOperatorCLM A hp hp_top
      (codifferentialSection_mem_differentialOperators_one o hkl) ht).ker := by
    rw [hLe.ker_besselPotentialDifferentialOperatorCLM_of_comp B A
      (codifferentialSection_mem_differentialOperators_one o hkl)
      (mextDerivSection_mem_differentialOperators_one I₀ M k) hp hp_top ht]
    infer_instance
  -- The quotient by the range of `d` is the kernel of `d*`.
  exact Module.Finite.equiv (Submodule.quotientEquivOfIsCompl _ _
    (isTopCompl_range_mextDeriv_ker_codifferential_besselPotential o A B hkl hp hp_top hr
      ht).isCompl).symm

end TauCeti
