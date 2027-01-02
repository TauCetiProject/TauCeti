/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Dolbeault.Hodge
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Defs
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Spectrum
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Complex

/-!
# The geometric L² spectrum of the Dolbeault Laplacian

On a compact almost Hermitian manifold, the Dolbeault Laplacian on the complexified alternating-form
bundle is elliptic and formally self-adjoint. Its realization in geometric `L²`, with domain
`H²`, is self-adjoint with compact resolvent. Its eigenvectors are classes of smooth forms and
form a Hilbert basis; bounded sets contain only finitely many eigenvalues, counted with
multiplicity. All degrees are included, as are dimension zero and the empty manifold.

The fibre metric is the complexified Gram metric, opened through the existing
`ComplexFormMetric` scoped instances. The measure is the Riemannian volume. Thus the Hilbert
space here uses the geometric inner product rather than an atlas Sobolev inner product.
No integrability of the almost complex structure is needed for these spectral statements.
The realization is `sectionChartSobolevRealization`, and the smooth eigenbasis is supplied by
`IsSectionClassicalElliptic.exists_hilbertBasis_toLp_eq`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §7.
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Chapter IV, §5.
-/

public noncomputable section

open Bundle ContMDiffSection MeasureTheory Module
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification InnerProductSpace
  Distributions

namespace TauCeti.SmoothAlmostComplexStructure

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {k l d : ℕ}

open scoped TauCeti.DeRhamHodge
open DeRhamHodge

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "Vₖ" => Complexification (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)
local notation "Eₖ" => fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)

variable (J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 * d)))
  (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
    ⟪J x u, v⟫_ℝ = -⟪u, J x v⟫_ℝ)

include hJ in
/-- The Dolbeault Laplacian is a classical operator of order two in every degree. -/
theorem delBarLaplacianSection_mem_sectionClassicalPseudodifferentialOperators
    (hkl : k + l = 2 * d) :
    J.delBarLaplacianSection o hkl ∈
      sectionClassicalPseudodifferentialOperators (n := n) (V := Vₖ) (E := Eₖ)
        (W := Vₖ) (F := Eₖ) 2 := by
  rcases k with _ | k <;> rcases l with _ | l
  · simp
  · rw [J.delBarLaplacianSection_zero_add_one_eq_comp o hkl (by omega)]
    simpa only [one_add_one_eq_two] using comp_mem_sectionClassicalPseudodifferentialOperators
      (J.delBarCodifferentialSection_mem_sectionClassicalPseudodifferentialOperators
        (k := 0) (l := l) o hJ (by omega))
      (J.delBarSection_mem_sectionClassicalPseudodifferentialOperators 0)
  · rw [J.delBarLaplacianSection_add_one_zero_eq_comp o hkl]
    simpa only [one_add_one_eq_two] using comp_mem_sectionClassicalPseudodifferentialOperators
      (J.delBarSection_mem_sectionClassicalPseudodifferentialOperators k)
      (J.delBarCodifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl)
  · rw [J.delBarLaplacianSection_add_one_add_one_eq_comp_add_comp o hkl (by omega)]
    refine add_mem ?_ ?_
    · simpa only [one_add_one_eq_two] using comp_mem_sectionClassicalPseudodifferentialOperators
        (J.delBarSection_mem_sectionClassicalPseudodifferentialOperators k)
        (J.delBarCodifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl)
    · simpa only [one_add_one_eq_two] using comp_mem_sectionClassicalPseudodifferentialOperators
        (J.delBarCodifferentialSection_mem_sectionClassicalPseudodifferentialOperators
          (k := k + 1) (l := l) o hJ (by omega))
        (J.delBarSection_mem_sectionClassicalPseudodifferentialOperators (k + 1))

variable [CompactSpace M]

include hJ in
/-- The Dolbeault Laplacian is elliptic in every degree, including both end degrees. -/
theorem isSectionClassicalElliptic_delBarLaplacianSection (hkl : k + l = 2 * d) :
    IsSectionClassicalElliptic (n := n) (V := Vₖ) (E := Eₖ) (W := Vₖ) (F := Eₖ) 2
      (J.delBarLaplacianSection o hkl) := by
  rcases k with _ | k <;> rcases l with _ | l
  · rw [isSectionClassicalElliptic_iff]
    intro x
    rw [isSectionClassicalEllipticAt_iff]
    intro ξ hξ
    have hz : Module.finrank ℝ (TangentSpace I₀ x) = 0 := by
      simpa [← hkl] using o.finrank_tangentSpace_eq x
    have : Subsingleton (TangentSpace I₀ x) := Module.finrank_zero_iff.1 hz
    exact (hξ (Subsingleton.elim _ _)).elim
  · rw [J.delBarLaplacianSection_zero_add_one_eq_comp o hkl (by omega)]
    simpa only [mul_one] using
      J.isSectionClassicalElliptic_delBarCodifferentialSection_comp_delBarSection_zero
        (l := l) o hJ (by omega)
  · rw [J.delBarLaplacianSection_add_one_zero_eq_comp o hkl]
    simpa only [mul_one] using
      J.isSectionClassicalElliptic_delBarSection_comp_delBarCodifferentialSection_top o hJ hkl
  · rw [J.delBarLaplacianSection_add_one_add_one_eq_comp_add_comp o hkl (by omega)]
    simpa only [mul_one] using
      J.isSectionClassicalElliptic_delBarSection_comp_add_comp o hJ hkl (by omega)

open scoped TauCeti.ComplexFormMetric

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

include hJ in
/-- The Dolbeault Laplacian is formally self-adjoint for the geometric Gram metric and volume. -/
theorem integral_inner_delBarLaplacianSection (hkl : k + l = 2 * d) :
    ∀ u v : Cₛ^∞⟮I₀; Vₖ, Eₖ⟯,
      ∫ x, ⟪J.delBarLaplacianSection o hkl u x, v x⟫_ℂ ∂riemannianVolume I₀ M =
      ∫ x, ⟪u x, J.delBarLaplacianSection o hkl v x⟫_ℂ ∂riemannianVolume I₀ M := by
  rcases k with _ | k <;> rcases l with _ | l
  · simp
  · rw [J.delBarLaplacianSection_zero_add_one_eq_comp o hkl (by omega)]
    simpa only [LinearMap.zero_comp, LinearMap.comp_zero, zero_add, add_zero] using
      forall_integral_inner_comp_add_comp_eq
        (P := (0 : Module.End ℂ Cₛ^∞⟮I₀; Complexification
          (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯)) (P' := 0)
        (fun _ _ ↦ by simp) (J.integral_inner_delBarSection o (by omega) hJ)
  · rw [J.delBarLaplacianSection_add_one_zero_eq_comp o hkl]
    simpa only [LinearMap.zero_comp, LinearMap.comp_zero, zero_add, add_zero] using
      forall_integral_inner_comp_add_comp_eq
        (Q := (0 : Module.End ℂ Cₛ^∞⟮I₀; Complexification
          (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯)) (Q' := 0)
        (J.integral_inner_delBarSection o hkl hJ) (fun _ _ ↦ by simp)
  · rw [J.delBarLaplacianSection_add_one_add_one_eq_comp_add_comp o hkl (by omega)]
    exact forall_integral_inner_comp_add_comp_eq (J.integral_inner_delBarSection o hkl hJ)
      (J.integral_inner_delBarSection o (by omega) hJ)

include hJ in
/-- Geometric `L²` has a complete orthonormal basis of smooth Dolbeault eigensections, with real
eigenvalues of finite multiplicity and only finitely many in each bounded interval. -/
theorem exists_hilbertBasis_delBarLaplacianSection (hkl : k + l = 2 * d) :
    ∃ (κ : Type) (B : HilbertBasis κ ℂ (LpSection ℂ Vₖ Eₖ 2 (riemannianVolume I₀ M)))
      (u : κ → Cₛ^∞⟮I₀; Vₖ, Eₖ⟯) (lam : κ → ℝ),
      (∀ i, B i = ContMDiffSection.toLp 2 (riemannianVolume I₀ M) (u i) ∧
        J.delBarLaplacianSection o hkl (u i) = (lam i : ℂ) • u i) ∧
      Northcott fun i ↦ |lam i| := by
  exact IsSectionClassicalElliptic.exists_hilbertBasis_toLp_eq
    hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M k).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (J.delBarLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl)
    (J.isSectionClassicalElliptic_delBarLaplacianSection o hJ hkl) (by norm_num)
    (J.integral_inner_delBarLaplacianSection o hJ hkl)

/-! ### The realization with domain H² -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization (Complexification (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ))
    (π (Complexification (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ))
      (fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ]
        Trivial M ℝ x)))) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ (Complexification (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ)))
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

include hJ in
/-- The geometric `L²` realization of the Dolbeault Laplacian, with domain `H²`, is self-adjoint.
The domain is the image of `sectionChartSobolevSpace he ψ t ρ hρ b 2` under the geometric `L²`
inclusion, as characterized by `mem_domain_sectionChartSobolevRealization_iff`. -/
theorem isSelfAdjoint_sectionChartSobolevRealization_delBarLaplacianSection
    (hkl : k + l = 2 * d) :
    IsSelfAdjoint (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume
      he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (J.delBarLaplacianSection o hkl) (by norm_num : (0 : ℝ) ≤ 2)) :=
  (J.isSectionClassicalElliptic_delBarLaplacianSection o hJ hkl
    ).isSelfAdjoint_sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume
      he ψ t ρ hρ b hψ hρψ (by norm_num)
      (gramMetric M k).isContMDiffRiemannianBundle_rclikeToReal_complexification
      (J.delBarLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl)
      (J.integral_inner_delBarLaplacianSection o hJ hkl)

include hJ in
/-- The geometric `H²` realization of the Dolbeault Laplacian has compact resolvent. -/
theorem hasCompactResolvent_sectionChartSobolevRealization_delBarLaplacianSection
    (hkl : k + l = 2 * d) :
    (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume
      he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (J.delBarLaplacianSection o hkl) (by norm_num : (0 : ℝ) ≤ 2)).HasCompactResolvent :=
  (J.isSectionClassicalElliptic_delBarLaplacianSection o hJ hkl
    ).hasCompactResolvent_sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume
      he ψ t ρ hρ b hψ hρψ
      (gramMetric M k).isContMDiffRiemannianBundle_rclikeToReal_complexification
      (J.delBarLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl)
      (by norm_num) (J.integral_inner_delBarLaplacianSection o hJ hkl)

include hJ in
/-- The maximal weak Dolbeault Laplacian has exactly the geometric `H²` domain: an `L²` pair
`(f, g)` lies on its graph if and only if it solves the equation against every smooth test section.
In particular no extra domain hypothesis on a weak solution is assumed. -/
theorem mem_graph_sectionChartSobolevRealization_delBarLaplacianSection_iff
    (hkl : k + l = 2 * d) {f g : LpSection ℂ Vₖ Eₖ 2 (riemannianVolume I₀ M)} :
    (f, g) ∈ (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume
      he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (J.delBarLaplacianSection o hkl) (by norm_num : (0 : ℝ) ≤ 2)).graph ↔
      ∀ u, ⟪f, ContMDiffSection.toLp 2 (riemannianVolume I₀ M)
        (J.delBarLaplacianSection o hkl u)⟫_ℂ =
          ⟪g, ContMDiffSection.toLp 2 (riemannianVolume I₀ M) u⟫_ℂ :=
  (J.isSectionClassicalElliptic_delBarLaplacianSection o hJ hkl
    ).mem_graph_sectionChartSobolevRealization_iff_forall_inner_eq
      hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (by norm_num)
      (gramMetric M k).isContMDiffRiemannianBundle_rclikeToReal_complexification
      (J.delBarLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl)
      (J.delBarLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl)
      (J.integral_inner_delBarLaplacianSection o hJ hkl)

include hJ in
/-- The geometric `L²` kernel consists exactly of the classes of smooth forms annihilated by the
Dolbeault Laplacian. In particular every weakly harmonic `L²` form is smooth. -/
theorem mem_ker_sectionChartSobolevRealization_delBarLaplacianSection_iff
    (hkl : k + l = 2 * d) {f : LpSection ℂ Vₖ Eₖ 2 (riemannianVolume I₀ M)} :
    f ∈ (sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume
      he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (J.delBarLaplacianSection o hkl) (by norm_num : (0 : ℝ) ≤ 2)).ker ↔
      ∃ α : SmoothForm I₀ M ℂ k, J.delBarLaplacian o hkl α = 0 ∧
        ContMDiffSection.toLp 2 (riemannianVolume I₀ M)
          ((complexifiedFormSectionEquiv I₀ M k).symm α) = f := by
  rw [(J.isSectionClassicalElliptic_delBarLaplacianSection o hJ hkl
    ).ker_sectionChartSobolevRealization_eq_map hasSmoothPositiveDensity_riemannianVolume
      he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (J.delBarLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl)
      (by norm_num)]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨complexifiedFormSectionEquiv I₀ M k u, ?_, by simp⟩
    rw [← complexifiedFormSectionEquiv_delBarLaplacianSection, LinearMap.mem_ker.1 hu, map_zero]
  · rintro ⟨α, hα, rfl⟩
    refine ⟨(complexifiedFormSectionEquiv I₀ M k).symm α, ?_, rfl⟩
    apply LinearMap.mem_ker.2
    apply (complexifiedFormSectionEquiv I₀ M k).injective
    simpa using hα

end TauCeti.SmoothAlmostComplexStructure
