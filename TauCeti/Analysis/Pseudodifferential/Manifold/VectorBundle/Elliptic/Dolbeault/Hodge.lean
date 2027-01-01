/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Dolbeault
public import TauCeti.Geometry.Manifold.DifferentialOperator.Dolbeault.FormalAdjoint
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Defs
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Green
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.ExactSymbol
import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType.Vanishing
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.LinearAlgebra.LinearMap.HodgeDecomposition
import TauCeti.MeasureTheory.Function.LpSection.Dense

/-!
# Hodge theory of the Dolbeault complex

Let `M` be a compact oriented Riemannian manifold of real dimension `2d`, modelled on `ℝⁿ`, with a
smooth almost complex structure `J` that is skew-adjoint for the metric at every point, as an
orthogonal one is. The operator `∂bar` on the smooth sections of `ℂ ⊗ Λᵏ T*M` has the formal adjoint
`∂bar* = -⋆ ∂ ⋆` (`TauCeti.SmoothAlmostComplexStructure.integral_inner_delBarSection`), which is
again a classical pseudodifferential operator of order `1`. Since the symbol sequence of `∂bar` is
exact, the Laplacian `∂bar ∂bar* + ∂bar* ∂bar` is elliptic, and the Hodge theory of elliptic
complexes applies. The harmonic sections are those killed by `∂bar*` and `∂bar`.

* Every smooth section of `ℂ ⊗ Λᵏ⁺¹ T*M`, `0 < k + 1 < 2d`, is a sum of a `∂bar`-exact, a harmonic
  and a `∂bar*`-exact one; the functions split as `ker ∂bar ⊕ range ∂bar*`. The harmonic sections
  form a finite-dimensional space in every positive degree. This uses no integrability of `J`.
* The range and the kernel of the Laplacian are complementary in every degree, the functions and
  the top degree included, and its kernel consists of the harmonic sections.
* If `J` is integrable, that is, if its Nijenhuis tensor vanishes, then `∂bar ∘ ∂bar = 0` and the
  cohomology `ker ∂bar ⧸ range ∂bar` is represented by the harmonic sections, in every positive
  degree including the top one.
* In each bidegree: the harmonic forms of type `(p, q + 1)`, those killed by `∂bar*` and `∂bar`,
  form a finite-dimensional space, with no integrability of `J`. For integrable `J`, every
  `∂bar`-closed form of type `(p, q + 1)` is `∂bar` of a form of type `(p,q)` plus a harmonic form
  of type `(p, q + 1)`, so the harmonic forms of type `(p, q + 1)` represent the cohomology of
  `Ω^{p,q} → Ω^{p,q+1} → Ω^{p,q+2}` under `∂bar`, the Dolbeault cohomology in bidegree
  `(p, q + 1)`.
* **The Hodge decomposition in each bidegree**: every smooth form of type `(p, q + 1)`,
  `p + q + 1 < 2d`, is a sum of `∂bar` of a form of type `(p,q)`, a harmonic form of type
  `(p, q + 1)` and `∂bar*` of a form of type `(p, q + 2)`, with no integrability of `J`; the forms
  of type `(p, 0)` split as the direct sum of the `∂bar`-closed ones and the `∂bar*`-exact ones.
  For integrable `J` the three summands are independent, and the forms of type `(p, q + 1)` are
  the direct sums `ker ∂bar ⊕ range ∂bar*` and `range ∂bar ⊕ ker ∂bar*`.
* **Serre symmetry**: for integrable `J`, the conjugate Hodge star of harmonic representatives is a
  conjugate-linear isomorphism from the cohomology of `∂bar` in bidegree `(p,q)` onto the one in
  bidegree `(d - p, d - q)`, so `h^{p,q} = h^{d-p,d-q}`. In bidegree `(p, 0)` the cohomology is the
  space of `∂bar`-closed forms of type `(p, 0)`. The isomorphism depends on the metric.

## Main definitions

In the namespace `TauCeti.SmoothAlmostComplexStructure`:

* `kerDelBarSectionQuotientRangeEquiv`: for integrable `J`, the isomorphism of the cohomology
  `ker ∂bar ⧸ range ∂bar` at `ℂ ⊗ Λᵏ⁺¹ T*M` with the harmonic sections.
* `kerDelBarTypeQuotientRangeEquiv`: for integrable `J`, the isomorphism of the cohomology of `∂bar`
  in bidegree `(p, q + 1)` with `delBarHarmonicTypeForms`, the forms of type `(p, q + 1)` killed by
  `∂bar*` and `∂bar`.
* `kerDelBarTypeQuotientRangeBarHodgeStarEquiv`, `kerDelBarTypeZeroBarHodgeStarQuotientRangeEquiv`:
  for integrable `J`, the conjugate Hodge star from the cohomology of `∂bar` in bidegree `(p,q)` to
  the one in bidegree `(d - p, d - q)`, for `0 < q < d` and for `q = 0` (whose inverse covers
  `q = d`).

## Main results

In the namespace `TauCeti.SmoothAlmostComplexStructure`:

* `isSectionClassicalElliptic_delBarSection_comp_add_comp`: `∂bar ∂bar* + ∂bar* ∂bar` is elliptic;
  so are `∂bar* ∂bar` on functions and `∂bar ∂bar*` in the top degree
  (`isSectionClassicalElliptic_delBarSection_comp_delBarCodifferentialSection_top`).
* `isCompl_range_ker_delBarSection_comp_add_comp`, `ker_delBarSection_comp_add_comp`: the range
  and the kernel of the Laplacian are complementary, and its kernel consists of the harmonic
  sections; likewise on functions and in the top degree. The Green operator built from this
  splitting is `TauCeti.SmoothAlmostComplexStructure.delBarGreenOperator`, in
  `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Dolbeault.Green`.
* `range_delBarSection_sup_ker_inf_ker_sup_range_eq_top`,
  `isCompl_ker_delBarSection_zero_range_delBarCodifferentialSection`: the Hodge decomposition.
* `ker_delBarSection_eq_range_sup_ker_inf_ker`,
  `ker_delBarType_eq_range_sup_delBarHarmonicTypeForms`: `∂bar`-closed forms are exact up to
  harmonic ones, in each degree and in each bidegree.
* `range_delBarType_sup_delBarHarmonicTypeForms_sup_range_delBarCodifferentialType_eq_top`,
  `isCompl_ker_delBarType_zero_range_delBarCodifferentialType`: the Hodge decomposition in each
  bidegree.
* `disjoint_range_delBarType_delBarHarmonicTypeForms`,
  `disjoint_range_delBarType_sup_delBarHarmonicTypeForms_range_delBarCodifferentialType`: for
  integrable `J`, the three summands of the Hodge decomposition in each bidegree are independent.
* `isCompl_ker_delBarType_range_delBarCodifferentialType`,
  `isCompl_range_delBarType_ker_delBarCodifferentialType`: for integrable `J`, `ker ∂bar` and
  `range ∂bar*`, and `range ∂bar` and `ker ∂bar*`, are complementary in each bidegree.
* `finiteDimensional_ker_delBarCodifferentialSection_inf_ker`,
  `finiteDimensional_delBarHarmonicTypeForms`: finiteness of the harmonic spaces in every positive
  degree, the top one included, with no integrability of `J`.
* `kerDelBarTypeQuotientRangeBarHodgeStarEquiv_symm_apply`,
  `kerDelBarTypeQuotientRangeBarHodgeStarEquiv_kerDelBarTypeQuotientRangeBarHodgeStarEquiv`,
  `coe_kerDelBarTypeZeroBarHodgeStarQuotientRangeEquiv_symm_apply`: the inverse of the conjugate
  Hodge star on the cohomology of `∂bar`, and its square `(-1) ^ (k l)`.
* `finrank_ker_delBarType_quotient_range_eq`,
  `finrank_ker_delBarType_zero_eq_finrank_ker_delBarType_quotient_range`: Serre symmetry
  `h^{p,q} = h^{d-p,d-q}` of the cohomology of `∂bar`, for integrable `J`.

## References

* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (Hodge theory of elliptic complexes, and the Dolbeault complex as an example).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5 and §7.
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.2, and Section 4.1 (Serre symmetry through the conjugate star).
-/

public noncomputable section

open Bundle ContMDiffSection MeasureTheory Module
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification InnerProductSpace
  RealInnerProductSpace

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {k l d : ℕ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 * d)))
  (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x), ⟪J x u, v⟫ = -⟪u, J x v⟫)

include hJ in
/-- **`∂bar*` is a classical pseudodifferential operator of order `1`** between the complexified
form bundles `ℂ ⊗ Λᵏ⁺¹ T*M` and `ℂ ⊗ Λᵏ T*M`, for `J` skew-adjoint for the metric at every
point. -/
theorem delBarCodifferentialSection_mem_sectionClassicalPseudodifferentialOperators
    (hkl : k + 1 + l = 2 * d) :
    J.delBarCodifferentialSection o hkl ∈ sectionClassicalPseudodifferentialOperators 1 := by
  simpa using mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
    (J.delBarCodifferentialSection_mem_differentialOperators_one o hkl hJ)

variable [CompactSpace M]

open DeRhamHodge

/-- Puts the complexified form bundles of `M` (written `M` and `n` in the arguments) into the
setting of the elliptic theory of complex bundles: gives `M` its Borel σ-algebra, and the fibres of
every `ℂ ⊗ Λʲ T*M` the Hermitian metric of the complexified Gram metric. The elliptic theory reads
the real structure of a fibre off its complex structure. That is the real structure of
`ℂ ⊗[ℝ] Λʲ T*ₓM` definitionally, but instance search does not see this, so the real module
structure and the bundle structures that depend on it are installed again in that form. Each
application of the elliptic theory below runs in its own declaration, as the definitional
unfolding it triggers is expensive. -/
local macro "complexified_gram_metrics " n:term:max M:term:max : tactic => `(tactic| (
  let _ : MeasurableSpace $M := borel $M
  have _ : BorelSpace $M := ⟨rfl⟩
  have _ := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace $n) $M
  have _ := (hasSmoothPositiveDensity_riemannianVolume (E := CoordinateSpace $n)
    (M := $M)).isPositiveDensityMeasure.isOpenPosMeasure
  have hCM (j : ℕ) :
      ContMDiffVectorBundle ∞ (Complexification (CoordinateSpace $n [⋀^Fin j]→L[ℝ] ℝ))
        (fun x : $M ↦ ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace $n) x [⋀^Fin j]→L[ℝ] ℝ))
        𝓘(ℝ, CoordinateSpace $n) := inferInstance
  let _ := fun j x ↦ (gramMetric (n := $n) $M j).complexificationNormedAddCommGroup x
  let _ := fun j x ↦ (gramMetric (n := $n) $M j).complexificationInnerProductSpace x
  let _ : ∀ j (x : $M),
      Module ℝ (ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace $n) x [⋀^Fin j]→L[ℝ] ℝ)) :=
    fun j x ↦ (NormedSpace.complexToReal
      (E := ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace $n) x [⋀^Fin j]→L[ℝ] ℝ))).toModule
  have _ (j : ℕ) : VectorBundle ℝ (Complexification (CoordinateSpace $n [⋀^Fin j]→L[ℝ] ℝ))
      (fun x : $M ↦ ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace $n) x [⋀^Fin j]→L[ℝ] ℝ)) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have _ (j : ℕ) :
      ContMDiffVectorBundle ∞ (Complexification (CoordinateSpace $n [⋀^Fin j]→L[ℝ] ℝ))
        (fun x : $M ↦ ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace $n) x [⋀^Fin j]→L[ℝ] ℝ))
        𝓘(ℝ, CoordinateSpace $n) := hCM j
  have _ (j : ℕ) := (gramMetric (n := $n) $M j).continuousFiberNorm_complexification))

/-! ### The Laplacian -/

include hJ in
/-- **The Laplacian `∂bar ∂bar* + ∂bar* ∂bar` is elliptic** of order `2` on `ℂ ⊗ Λᵏ⁺¹ T*M`, in the
degrees `0 < k + 1 < 2d`, for every smooth almost complex structure `J` that is skew-adjoint for
the metric at every point. No integrability of `J` is needed. -/
theorem isSectionClassicalElliptic_delBarSection_comp_add_comp
    (hkl : k + 1 + (l + 1) = 2 * d) (hkl' : k + 1 + 1 + l = 2 * d) :
    IsSectionClassicalElliptic (2 * 1)
      (J.delBarSection k ∘ₗ J.delBarCodifferentialSection o hkl +
        J.delBarCodifferentialSection o hkl' ∘ₗ J.delBarSection (k + 1)) := by
  have hP := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators k
  have hQ := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators (k + 1)
  have hex := fun x ξ (hξ : ξ ≠ 0) ↦
    J.exact_sectionClassicalPrincipalSymbol_delBarSection (k := k) x (ξ := ξ) hξ
  complexified_gram_metrics n M
  exact isSectionClassicalElliptic_comp_add_comp_of_exact_of_forall_integral_inner_eq
    hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M k).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (gramMetric M (k + 1 + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hQ
    (J.integral_inner_delBarSection o hkl hJ) (J.integral_inner_delBarSection o hkl' hJ) hex

include hJ in
/-- **The Laplacian `∂bar* ∂bar` on functions is elliptic** of order `2`, for every smooth almost
complex structure `J` that is skew-adjoint for the metric at every point. -/
theorem isSectionClassicalElliptic_delBarCodifferentialSection_comp_delBarSection_zero
    (hkl : 0 + 1 + l = 2 * d) :
    IsSectionClassicalElliptic (2 * 1)
      (J.delBarCodifferentialSection o hkl ∘ₗ J.delBarSection 0) := by
  have hQ := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators 0
  have hinj := fun x ξ (hξ : ξ ≠ 0) ↦
    J.injective_sectionClassicalPrincipalSymbol_delBarSection_zero x (ξ := ξ) hξ
  complexified_gram_metrics n M
  -- This is the Laplacian of `Γ(ℂ ⊗ Λ⁰ T*M) --0--> Γ(ℂ ⊗ Λ⁰ T*M) --∂bar--> Γ(ℂ ⊗ Λ¹ T*M)`.
  have h := isSectionClassicalElliptic_comp_add_comp_of_exact_of_forall_integral_inner_eq
    (P := (0 : Module.End ℂ Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] ℝ)⟯)) (P' := 0)
    (Q := J.delBarSection 0) (Q' := J.delBarCodifferentialSection o hkl)
    hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M 0).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (gramMetric M 0).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (gramMetric M (0 + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (zero_mem _) hQ (fun u v ↦ by simp) (J.integral_inner_delBarSection o hkl hJ)
    fun x ξ hξ ↦ by
      rw [sectionClassicalPrincipalSymbol_zero]
      exact (LinearMap.exact_zero_iff_injective _ _).2 (hinj x ξ hξ)
  rwa [LinearMap.zero_comp, zero_add] at h

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] [CompactSpace M] in
include o in
/-- The smooth sections of `ℂ ⊗ Λʲ T*M` vanish in the degrees `j` above the real dimension `2d`. -/
private theorem section_eq_zero_of_two_mul_lt {j : ℕ} (hj : 2 * d < j)
    (σ : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)⟯) : σ = 0 :=
  (complexifiedFormSectionEquiv I₀ M j).injective <| by
    rw [map_zero]
    exact SmoothForm.eq_zero_of_finrank_lt (by rw [← o.card_eq, Fintype.card_fin]; omega) _

include hJ in
/-- **The Laplacian `∂bar ∂bar*` in the top degree is elliptic** of order `2`, for every smooth
almost complex structure `J` that is skew-adjoint for the metric at every point. -/
theorem isSectionClassicalElliptic_delBarSection_comp_delBarCodifferentialSection_top
    (hkl : k + 1 + 0 = 2 * d) :
    IsSectionClassicalElliptic (2 * 1)
      (J.delBarSection k ∘ₗ J.delBarCodifferentialSection o hkl) := by
  have hP := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators k
  have hQ := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators (k + 1)
  have hex := fun x ξ (hξ : ξ ≠ 0) ↦
    J.exact_sectionClassicalPrincipalSymbol_delBarSection (k := k) x (ξ := ξ) hξ
  have h0 := section_eq_zero_of_two_mul_lt (M := M) o (j := k + 1 + 1) (by omega)
  complexified_gram_metrics n M
  -- This is the Laplacian of `Γ(ℂ ⊗ Λᵏ T*M) --∂bar--> Γ(ℂ ⊗ Λᵏ⁺¹ T*M) --∂bar--> Γ(ℂ ⊗ Λᵏ⁺² T*M)`,
  -- whose last bundle is zero, so that the zero operator is the formal adjoint of the second map.
  have h := isSectionClassicalElliptic_comp_add_comp_of_exact_of_forall_integral_inner_eq
    (P := J.delBarSection k) (P' := J.delBarCodifferentialSection o hkl)
    (Q := J.delBarSection (k + 1)) (Q' := 0) hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M k).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (gramMetric M (k + 1 + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hQ
    (J.integral_inner_delBarSection o hkl hJ) (fun u v ↦ by simp [h0 v]) hex
  rwa [LinearMap.zero_comp, add_zero] at h

/-! ### The range and the kernel of the Laplacian -/

include hJ in
/-- **The range and the kernel of the Laplacian `∂bar ∂bar* + ∂bar* ∂bar` are complementary** in
the smooth sections of `ℂ ⊗ Λᵏ⁺¹ T*M`, `0 < k + 1 < 2d`, for every smooth almost complex
structure `J` that is skew-adjoint for the metric at every point. -/
theorem isCompl_range_ker_delBarSection_comp_add_comp
    (hkl : k + 1 + (l + 1) = 2 * d) (hkl' : k + 1 + 1 + l = 2 * d) :
    IsCompl
      (LinearMap.range (J.delBarSection k ∘ₗ J.delBarCodifferentialSection o hkl +
        J.delBarCodifferentialSection o hkl' ∘ₗ J.delBarSection (k + 1)))
      (LinearMap.ker (J.delBarSection k ∘ₗ J.delBarCodifferentialSection o hkl +
        J.delBarCodifferentialSection o hkl' ∘ₗ J.delBarSection (k + 1))) := by
  have hΔ := J.isSectionClassicalElliptic_delBarSection_comp_add_comp o hJ hkl hkl'
  have hP := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators k
  have hP' := J.delBarCodifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl
  have hQ := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators (k + 1)
  have hQ' :=
    J.delBarCodifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl'
  complexified_gram_metrics n M
  exact IsSectionClassicalElliptic.isCompl_range_comp_add_comp_ker
    hasSmoothPositiveDensity_riemannianVolume hΔ
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hP' hQ hQ'
    (J.integral_inner_delBarSection o hkl hJ) (J.integral_inner_delBarSection o hkl' hJ)

include hJ in
/-- **The kernel of the Laplacian `∂bar ∂bar* + ∂bar* ∂bar`** on `ℂ ⊗ Λᵏ⁺¹ T*M`, `0 < k + 1 < 2d`,
consists of the harmonic sections, killed by `∂bar*` and `∂bar`. -/
theorem ker_delBarSection_comp_add_comp
    (hkl : k + 1 + (l + 1) = 2 * d) (hkl' : k + 1 + 1 + l = 2 * d) :
    LinearMap.ker (J.delBarSection k ∘ₗ J.delBarCodifferentialSection o hkl +
        J.delBarCodifferentialSection o hkl' ∘ₗ J.delBarSection (k + 1)) =
      LinearMap.ker (J.delBarCodifferentialSection o hkl) ⊓
        LinearMap.ker (J.delBarSection (k + 1)) := by
  complexified_gram_metrics n M
  exact ContMDiffSection.ker_comp_add_comp_eq_inf_ker (J.integral_inner_delBarSection o hkl hJ)
    (J.integral_inner_delBarSection o hkl' hJ)

include hJ in
/-- **The range and the kernel of the Laplacian `∂bar* ∂bar` on functions are complementary**, for
every smooth almost complex structure `J` that is skew-adjoint for the metric at every point. -/
theorem isCompl_range_ker_delBarCodifferentialSection_comp_delBarSection_zero
    (hkl : 0 + 1 + l = 2 * d) :
    IsCompl (LinearMap.range (J.delBarCodifferentialSection o hkl ∘ₗ J.delBarSection 0))
      (LinearMap.ker (J.delBarCodifferentialSection o hkl ∘ₗ J.delBarSection 0)) := by
  have hΔ := J.isSectionClassicalElliptic_delBarCodifferentialSection_comp_delBarSection_zero o hJ
    hkl
  have hQ := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators 0
  have hQ' := J.delBarCodifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl
  complexified_gram_metrics n M
  -- This is the Laplacian of `Γ(ℂ ⊗ Λ⁰ T*M) --0--> Γ(ℂ ⊗ Λ⁰ T*M) --∂bar--> Γ(ℂ ⊗ Λ¹ T*M)`.
  have h := IsSectionClassicalElliptic.isCompl_range_comp_add_comp_ker (m := 1)
    (P := (0 : Module.End ℂ Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] ℝ)⟯)) (P' := 0)
    (Q := J.delBarSection 0) (Q' := J.delBarCodifferentialSection o hkl)
    hasSmoothPositiveDensity_riemannianVolume (by rwa [LinearMap.zero_comp, zero_add])
    (gramMetric M 0).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (zero_mem _) (zero_mem _) hQ hQ' (fun u v ↦ by simp)
    (J.integral_inner_delBarSection o hkl hJ)
  rwa [LinearMap.zero_comp, zero_add] at h

include hJ in
/-- **The kernel of the Laplacian `∂bar* ∂bar` on functions** consists of the functions killed by
`∂bar`. -/
theorem ker_delBarCodifferentialSection_comp_delBarSection_zero (hkl : 0 + 1 + l = 2 * d) :
    LinearMap.ker (J.delBarCodifferentialSection o hkl ∘ₗ J.delBarSection 0) =
      LinearMap.ker (J.delBarSection 0) := by
  complexified_gram_metrics n M
  have h := ContMDiffSection.ker_comp_add_comp_eq_inf_ker
    (P := (0 : Module.End ℂ Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] ℝ)⟯)) (P' := 0)
    (Q := J.delBarSection 0) (Q' := J.delBarCodifferentialSection o hkl) (fun u v ↦ by simp)
    (J.integral_inner_delBarSection o hkl hJ)
  rwa [LinearMap.zero_comp, zero_add, LinearMap.ker_zero, top_inf_eq] at h

include hJ in
/-- **The range and the kernel of the Laplacian `∂bar ∂bar*` in the top degree are
complementary**, for every smooth almost complex structure `J` that is skew-adjoint for the metric
at every point. -/
theorem isCompl_range_ker_delBarSection_comp_delBarCodifferentialSection_top
    (hkl : k + 1 + 0 = 2 * d) :
    IsCompl (LinearMap.range (J.delBarSection k ∘ₗ J.delBarCodifferentialSection o hkl))
      (LinearMap.ker (J.delBarSection k ∘ₗ J.delBarCodifferentialSection o hkl)) := by
  have hΔ := J.isSectionClassicalElliptic_delBarSection_comp_delBarCodifferentialSection_top o hJ
    hkl
  have hP := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators k
  have hP' := J.delBarCodifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl
  complexified_gram_metrics n M
  -- This is the Laplacian of `Γ(ℂ ⊗ Λᵏ T*M) --∂bar--> Γ(ℂ ⊗ Λᵏ⁺¹ T*M) --0--> Γ(ℂ ⊗ Λᵏ⁺¹ T*M)`.
  have h := IsSectionClassicalElliptic.isCompl_range_comp_add_comp_ker (m := 1)
    (P := J.delBarSection k) (P' := J.delBarCodifferentialSection o hkl)
    (Q := (0 : Module.End ℂ Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] ℝ)⟯)) (Q' := 0)
    hasSmoothPositiveDensity_riemannianVolume (by rwa [LinearMap.zero_comp, add_zero])
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification
    hP hP' (zero_mem _) (zero_mem _) (J.integral_inner_delBarSection o hkl hJ)
    (fun u v ↦ by simp)
  rwa [LinearMap.zero_comp, add_zero] at h

include hJ in
/-- **The kernel of the Laplacian `∂bar ∂bar*` in the top degree** consists of the sections killed
by `∂bar*`. -/
theorem ker_delBarSection_comp_delBarCodifferentialSection_top (hkl : k + 1 + 0 = 2 * d) :
    LinearMap.ker (J.delBarSection k ∘ₗ J.delBarCodifferentialSection o hkl) =
      LinearMap.ker (J.delBarCodifferentialSection o hkl) := by
  complexified_gram_metrics n M
  have h := ContMDiffSection.ker_comp_add_comp_eq_inf_ker
    (P := J.delBarSection k) (P' := J.delBarCodifferentialSection o hkl)
    (Q := (0 : Module.End ℂ Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] ℝ)⟯)) (Q' := 0)
    (J.integral_inner_delBarSection o hkl hJ) (fun u v ↦ by simp)
  rwa [LinearMap.zero_comp, add_zero, LinearMap.ker_zero, inf_top_eq] at h

/-! ### Orthogonality -/

include hJ in
/-- **`∂bar`-exact sections meet the kernel of `∂bar*` trivially**, since `∂bar*` is the formal
adjoint of `∂bar`. -/
theorem disjoint_range_delBarSection_ker_delBarCodifferentialSection
    (hkl : k + 1 + l = 2 * d) :
    Disjoint (LinearMap.range (J.delBarSection k))
      (LinearMap.ker (J.delBarCodifferentialSection o hkl)) := by
  complexified_gram_metrics n M
  exact ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq
    (J.integral_inner_delBarSection o hkl hJ)

include hJ in
/-- **`∂bar*`-exact sections meet the kernel of `∂bar` trivially**, since `∂bar` is the formal
adjoint of `∂bar*`. -/
theorem disjoint_range_delBarCodifferentialSection_ker_delBarSection
    (hkl : k + 1 + l = 2 * d) :
    Disjoint (LinearMap.range (J.delBarCodifferentialSection o hkl))
      (LinearMap.ker (J.delBarSection k)) := by
  complexified_gram_metrics n M
  exact ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq
    (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq
      (J.integral_inner_delBarSection o hkl hJ))

/-! ### The Hodge decomposition -/

include hJ in
/-- **The Hodge decomposition of the Dolbeault complex.** On a compact oriented Riemannian manifold
of real dimension `2d`, with a smooth almost complex structure `J` skew-adjoint for the metric at
every point, every smooth section of `ℂ ⊗ Λᵏ⁺¹ T*M`, `0 < k + 1 < 2d`, is the sum of a section in
the range of `∂bar`, a harmonic section, killed by `∂bar*` and `∂bar`, and a section in the range of
`∂bar*`. -/
theorem range_delBarSection_sup_ker_inf_ker_sup_range_eq_top
    (hkl : k + 1 + (l + 1) = 2 * d) (hkl' : k + 1 + 1 + l = 2 * d) :
    LinearMap.range (J.delBarSection k) ⊔
        (LinearMap.ker (J.delBarCodifferentialSection o hkl) ⊓
          LinearMap.ker (J.delBarSection (k + 1))) ⊔
      LinearMap.range (J.delBarCodifferentialSection o hkl') = ⊤ := by
  have hΔ := J.isSectionClassicalElliptic_delBarSection_comp_add_comp o hJ hkl hkl'
  have hP := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators k
  have hP' := J.delBarCodifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl
  have hQ := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators (k + 1)
  have hQ' :=
    J.delBarCodifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl'
  complexified_gram_metrics n M
  exact hΔ.range_sup_ker_inf_ker_sup_range_eq_top hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hP' hQ hQ'
    (J.integral_inner_delBarSection o hkl hJ) (J.integral_inner_delBarSection o hkl' hJ) one_pos

include hJ in
/-- The smooth functions are the sums of a function killed by `∂bar` and one in the range of
`∂bar*`. -/
private theorem ker_delBarSection_zero_sup_range_eq_top (hkl : 0 + 1 + l = 2 * d) :
    LinearMap.ker (J.delBarSection 0) ⊔
      LinearMap.range (J.delBarCodifferentialSection o hkl) = ⊤ := by
  have hΔ := J.isSectionClassicalElliptic_delBarCodifferentialSection_comp_delBarSection_zero o hJ
    hkl
  have hQ := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators 0
  have hQ' := J.delBarCodifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl
  complexified_gram_metrics n M
  have h := IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top (m := 1)
    (P := (0 : Module.End ℂ Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] ℝ)⟯)) (P' := 0)
    (Q := J.delBarSection 0) (Q' := J.delBarCodifferentialSection o hkl)
    hasSmoothPositiveDensity_riemannianVolume (by rwa [LinearMap.zero_comp, zero_add])
    (gramMetric M 0).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (zero_mem _) (zero_mem _) hQ hQ' (fun u v ↦ by simp)
    (J.integral_inner_delBarSection o hkl hJ) one_pos
  rwa [LinearMap.range_zero, LinearMap.ker_zero, top_inf_eq, bot_sup_eq] at h

include hJ in
/-- **The Hodge decomposition on functions.** On a compact oriented Riemannian manifold of positive
real dimension `2d`, with a smooth almost complex structure `J` skew-adjoint for the metric at every
point, the smooth sections of `ℂ ⊗ Λ⁰ T*M` are the direct sum of the kernel of `∂bar` and the range
of `∂bar*`. -/
theorem isCompl_ker_delBarSection_zero_range_delBarCodifferentialSection
    (hkl : 0 + 1 + l = 2 * d) :
    IsCompl (LinearMap.ker (J.delBarSection 0))
      (LinearMap.range (J.delBarCodifferentialSection o hkl)) :=
  ⟨(J.disjoint_range_delBarCodifferentialSection_ker_delBarSection o hJ hkl).symm,
    codisjoint_iff.2 (J.ker_delBarSection_zero_sup_range_eq_top o hJ hkl)⟩

/-! ### Cohomology and harmonic sections -/

include hJ in
/-- **The harmonic sections are finite-dimensional.** On a compact oriented Riemannian manifold of
real dimension `2d`, with a smooth almost complex structure `J` skew-adjoint for the metric at every
point, the harmonic sections of `ℂ ⊗ Λᵏ⁺¹ T*M`, `0 < k + 1 ≤ 2d`, killed by `∂bar*` and `∂bar`,
form a finite-dimensional space. No integrability of `J` is needed: the symbol sequence of `∂bar`
is exact, and this needs no `∂bar ∘ ∂bar = 0`. -/
theorem finiteDimensional_ker_delBarCodifferentialSection_inf_ker
    (hkl : k + 1 + l = 2 * d) :
    FiniteDimensional ℂ ↥(LinearMap.ker (J.delBarCodifferentialSection o hkl) ⊓
      LinearMap.ker (J.delBarSection (k + 1))) := by
  have hP := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators k
  have hQ := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators (k + 1)
  have hex := fun x ξ (hξ : ξ ≠ 0) ↦
    J.exact_sectionClassicalPrincipalSymbol_delBarSection (k := k) x (ξ := ξ) hξ
  complexified_gram_metrics n M
  -- Naming the operators avoids an expensive unification.
  exact finiteDimensional_ker_inf_ker_of_exact_of_forall_integral_inner_eq (m := 1)
    (P := J.delBarSection k) (P' := J.delBarCodifferentialSection o hkl)
    (Q := J.delBarSection (k + 1)) hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M k).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (gramMetric M (k + 1 + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hQ
    (J.integral_inner_delBarSection o hkl hJ) one_pos hex

section Integrable

variable (hN : J.nijenhuis = 0)

include hJ hN in
/-- **`∂bar`-closed sections are exact up to harmonic ones.** On a compact oriented Riemannian
manifold of real dimension `2d`, with an integrable almost complex structure `J` skew-adjoint for
the metric at every point, every smooth section of `ℂ ⊗ Λᵏ⁺¹ T*M` killed by `∂bar` is the sum of a
section in the range of `∂bar` and a harmonic one, killed by `∂bar*` and `∂bar`. This holds in every
degree `0 < k + 1 ≤ 2d`. -/
theorem ker_delBarSection_eq_range_sup_ker_inf_ker (hkl : k + 1 + l = 2 * d) :
    LinearMap.ker (J.delBarSection (k + 1)) = LinearMap.range (J.delBarSection k) ⊔
      (LinearMap.ker (J.delBarCodifferentialSection o hkl) ⊓
        LinearMap.ker (J.delBarSection (k + 1))) := by
  have hP := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators k
  have hQ := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators (k + 1)
  have hex := fun x ξ (hξ : ξ ≠ 0) ↦
    J.exact_sectionClassicalPrincipalSymbol_delBarSection (k := k) x (ξ := ξ) hξ
  complexified_gram_metrics n M
  -- Naming the operators avoids an expensive unification.
  exact ker_eq_range_sup_ker_inf_ker_of_exact (m := 1) (P := J.delBarSection k)
    (P' := J.delBarCodifferentialSection o hkl) (Q := J.delBarSection (k + 1))
    hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M k).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (gramMetric M (k + 1 + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hQ
    (J.integral_inner_delBarSection o hkl hJ) (J.delBarSection_comp_delBarSection hN) one_pos hex

/-- **The cohomology of `∂bar` is represented by harmonic sections.** On a compact oriented
Riemannian manifold of real dimension `2d`, with an integrable almost complex structure `J`
skew-adjoint for the metric at every point, the cohomology `ker ∂bar ⧸ range ∂bar` at
`ℂ ⊗ Λᵏ⁺¹ T*M`, `0 < k + 1 ≤ 2d`, is isomorphic to the space of harmonic sections, killed by `∂bar*`
and `∂bar`. The inverse sends a harmonic section to its class
(`TauCeti.SmoothAlmostComplexStructure.kerDelBarSectionQuotientRangeEquiv_symm_apply`). -/
def kerDelBarSectionQuotientRangeEquiv (hkl : k + 1 + l = 2 * d) :
    (LinearMap.ker (J.delBarSection (k + 1)) ⧸
        (LinearMap.range (J.delBarSection k)).comap
          (LinearMap.ker (J.delBarSection (k + 1))).subtype) ≃ₗ[ℂ]
      ↥(LinearMap.ker (J.delBarCodifferentialSection o hkl) ⊓
        LinearMap.ker (J.delBarSection (k + 1))) :=
  LinearMap.kerQuotientRangeEquivOfDisjoint
    (J.disjoint_range_delBarSection_ker_delBarCodifferentialSection o hJ hkl)
    (J.ker_delBarSection_eq_range_sup_ker_inf_ker o hJ hN hkl)

/-- The isomorphism `TauCeti.SmoothAlmostComplexStructure.kerDelBarSectionQuotientRangeEquiv` sends
the class of a harmonic section to itself. -/
@[simp]
theorem kerDelBarSectionQuotientRangeEquiv_symm_apply (hkl : k + 1 + l = 2 * d)
    (h : ↥(LinearMap.ker (J.delBarCodifferentialSection o hkl) ⊓
      LinearMap.ker (J.delBarSection (k + 1)))) :
    (J.kerDelBarSectionQuotientRangeEquiv o hJ hN hkl).symm h =
      Submodule.Quotient.mk ⟨h, (Submodule.mem_inf.1 h.property).2⟩ :=
  LinearMap.kerQuotientRangeEquivOfDisjoint_symm_apply _ _ h

/-- **The harmonic representative of a `∂bar`-cohomology class.** The isomorphism
`TauCeti.SmoothAlmostComplexStructure.kerDelBarSectionQuotientRangeEquiv` sends the class of a
`∂bar`-closed section `f` to a harmonic section differing from `f` by an element of the range of
`∂bar`. -/
theorem sub_kerDelBarSectionQuotientRangeEquiv_mk_mem_range (hkl : k + 1 + l = 2 * d)
    (f : LinearMap.ker (J.delBarSection (k + 1))) :
    (f : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) -
        (J.kerDelBarSectionQuotientRangeEquiv o hJ hN hkl (Submodule.Quotient.mk f) :
          Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
            fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) ∈
      LinearMap.range (J.delBarSection k) :=
  LinearMap.sub_kerQuotientRangeEquivOfDisjoint_mk_mem_range _ _ f

end Integrable

/-! ### Harmonic forms of each type -/

section Bidegree

variable {p q : ℕ}

include hJ in
/-- `∂bar`-exact forms of type `(p, q + 1)` killed by `∂bar*` vanish. -/
theorem disjoint_range_delBarType_ker_delBarCodifferential_comp_subtype
    (hkl : p + q + 1 + l = 2 * d) :
    Disjoint (LinearMap.range (J.delBarType (F := ℂ) p q))
      (LinearMap.ker
        (J.delBarCodifferential o hkl ∘ₗ (J.typeForms (F := ℂ) p (q + 1)).subtype)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨α, rfl⟩ hα
  have h := Submodule.disjoint_def.1
    (J.disjoint_range_delBarSection_ker_delBarCodifferentialSection o hJ hkl)
    (J.delBarSection (p + q) ((complexifiedFormSectionEquiv I₀ M (p + q)).symm α)) ⟨_, rfl⟩
    ((complexifiedFormSectionEquiv I₀ M (p + q)).injective (by simpa using hα))
  refine Subtype.ext ?_
  simpa using congrArg (complexifiedFormSectionEquiv I₀ M (p + q + 1)) h

include hJ in
/-- `∂bar`-exact harmonic forms of type `(p, q + 1)` vanish. -/
theorem disjoint_range_delBarType_delBarHarmonicTypeForms (hkl : p + q + 1 + l = 2 * d) :
    Disjoint (LinearMap.range (J.delBarType (F := ℂ) p q)) (J.delBarHarmonicTypeForms o hkl) :=
  (J.disjoint_range_delBarType_ker_delBarCodifferential_comp_subtype o hJ hkl).mono_right
    ((J.delBarHarmonicTypeForms_def o hkl).trans_le inf_le_left)

include hJ in
/-- `∂bar*`-exact forms of type `(p,q)` killed by `∂bar` vanish. -/
theorem disjoint_range_delBarCodifferentialType_ker_delBarType (hkl : p + q + 1 + l = 2 * d) :
    Disjoint (LinearMap.range (J.delBarCodifferentialType o hJ hkl))
      (LinearMap.ker (J.delBarType (F := ℂ) p q)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨β, rfl⟩ hβ
  have h := Submodule.disjoint_def.1
    (J.disjoint_range_delBarCodifferentialSection_ker_delBarSection o hJ hkl)
    (J.delBarCodifferentialSection o hkl
      ((complexifiedFormSectionEquiv I₀ M (p + q + 1)).symm β)) ⟨_, rfl⟩
    ((complexifiedFormSectionEquiv I₀ M (p + q + 1)).injective
      (by simpa using congrArg Subtype.val (LinearMap.mem_ker.1 hβ)))
  refine Subtype.ext ?_
  simpa using congrArg (complexifiedFormSectionEquiv I₀ M (p + q)) h

omit [T2Space M] [CompactSpace M] in
/-- A section killed by `∂bar*` and `∂bar` gives a form killed by `∂bar*` and `∂bar`. -/
private theorem delBarCodifferential_eq_zero_and_delBar_eq_zero_of_mem_ker_inf_ker
    (hkl : k + 1 + l = 2 * d)
    {h : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯}
    (hh : h ∈ LinearMap.ker (J.delBarCodifferentialSection o hkl) ⊓
      LinearMap.ker (J.delBarSection (k + 1))) :
    J.delBarCodifferential o hkl (complexifiedFormSectionEquiv I₀ M (k + 1) h) = 0 ∧
      J.delBar (complexifiedFormSectionEquiv I₀ M (k + 1) h) = 0 := by
  constructor
  · rw [← complexifiedFormSectionEquiv_delBarCodifferentialSection,
      LinearMap.mem_ker.1 (Submodule.mem_inf.1 hh).1, map_zero]
  · rw [← complexifiedFormSectionEquiv_delBarSection,
      LinearMap.mem_ker.1 (Submodule.mem_inf.1 hh).2, map_zero]

omit [T2Space M] [CompactSpace M] in
include hJ in
/-- The component of type `(p, q + 1)` of a form killed by `∂bar*` and `∂bar` is a harmonic form of
type `(p, q + 1)`. -/
private theorem typeProjection_mem_delBarHarmonicTypeForms (hkl : p + q + 1 + l = 2 * d)
    {h : SmoothForm I₀ M ℂ (p + q + 1)} (hh₁ : J.delBarCodifferential o hkl h = 0)
    (hh₂ : J.delBar h = 0) :
    (⟨J.typeProjection p (q + 1) h, (J.mem_typeForms p (q + 1) _).2
      (J.isOfType_typeProjection rfl _)⟩ : J.typeForms (F := ℂ) p (q + 1)) ∈
      J.delBarHarmonicTypeForms o hkl :=
  (J.mem_delBarHarmonicTypeForms o hkl _).2
    ⟨(J.typeProjection_delBarCodifferential o hkl hJ p q h).symm.trans (by rw [hh₁, map_zero]),
      (J.typeProjection_delBar p (q + 1) h).symm.trans (by rw [hh₂, map_zero])⟩

include hJ in
/-- Every smooth `(k + 1)`-form, `0 < k + 1 < 2d`, is `∂bar ρ + h + ∂bar* γ` with `h` killed by
`∂bar*` and `∂bar`. -/
private theorem exists_delBar_add_add_delBarCodifferential_eq (hkl : k + 1 + (l + 1) = 2 * d)
    (hkl' : k + 1 + 1 + l = 2 * d) (φ : SmoothForm I₀ M ℂ (k + 1)) :
    ∃ (ρ : SmoothForm I₀ M ℂ k) (h : SmoothForm I₀ M ℂ (k + 1))
      (γ : SmoothForm I₀ M ℂ (k + 1 + 1)), J.delBarCodifferential o hkl h = 0 ∧
        J.delBar h = 0 ∧ J.delBar ρ + h + J.delBarCodifferential o hkl' γ = φ := by
  have hmem : (complexifiedFormSectionEquiv I₀ M (k + 1)).symm φ ∈
      LinearMap.range (J.delBarSection k) ⊔
          (LinearMap.ker (J.delBarCodifferentialSection o hkl) ⊓
            LinearMap.ker (J.delBarSection (k + 1))) ⊔
        LinearMap.range (J.delBarCodifferentialSection o hkl') := by
    rw [J.range_delBarSection_sup_ker_inf_ker_sup_range_eq_top o hJ hkl hkl']
    exact Submodule.mem_top
  obtain ⟨_, hy, _, ⟨γ, rfl⟩, hsum⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨_, ⟨ρ, rfl⟩, h, hh, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨hh₁, hh₂⟩ :=
    J.delBarCodifferential_eq_zero_and_delBar_eq_zero_of_mem_ker_inf_ker o hkl hh
  exact ⟨complexifiedFormSectionEquiv I₀ M k ρ, _, complexifiedFormSectionEquiv I₀ M (k + 1 + 1) γ,
    hh₁, hh₂, by simpa using congrArg (complexifiedFormSectionEquiv I₀ M (k + 1)) hsum⟩

include hJ in
/-- **The Hodge decomposition in each bidegree.** On a compact oriented Riemannian manifold of real
dimension `2d`, with a smooth almost complex structure `J` skew-adjoint for the metric at every
point, every smooth form of type `(p, q + 1)`, `p + q + 1 < 2d`, is the sum of `∂bar` of a form of
type `(p,q)`, a harmonic form of type `(p, q + 1)`, killed by `∂bar*` and `∂bar`, and `∂bar*` of a
form of type `(p, q + 2)`. No integrability of `J` is needed. For integrable `J` the sum is direct,
by `disjoint_range_delBarType_delBarHarmonicTypeForms` and
`disjoint_range_delBarType_sup_delBarHarmonicTypeForms_range_delBarCodifferentialType`. -/
theorem range_delBarType_sup_delBarHarmonicTypeForms_sup_range_delBarCodifferentialType_eq_top
    (hkl : p + q + 1 + (l + 1) = 2 * d) (hkl' : p + (q + 1) + 1 + l = 2 * d) :
    LinearMap.range (J.delBarType (F := ℂ) p q) ⊔ J.delBarHarmonicTypeForms o hkl ⊔
      LinearMap.range (J.delBarCodifferentialType o hJ hkl') = ⊤ := by
  -- Decompose `β = ∂bar ρ + h + ∂bar* γ` without regard to types, and project to the type
  -- `(p, q + 1)`. As in `ker_delBarType_eq_range_sup_delBarHarmonicTypeForms`, the degrees
  -- `p + (q + 1)` and `p + q + 1` agree definitionally but not syntactically.
  refine eq_top_iff.2 fun β _ ↦ ?_
  obtain ⟨ρ, h, γ, hh₁, hh₂, hsum⟩ := J.exists_delBar_add_add_delBarCodifferential_eq o hJ hkl hkl'
    (β : SmoothForm I₀ M ℂ (p + (q + 1)))
  refine Submodule.mem_sup.2 ⟨_, Submodule.mem_sup.2
      ⟨J.delBarType p q ⟨J.typeProjection p q ρ, (J.mem_typeForms p q _).2
          (J.isOfType_typeProjection rfl _)⟩, ⟨_, rfl⟩,
        _, J.typeProjection_mem_delBarHarmonicTypeForms o hJ hkl hh₁ hh₂, rfl⟩,
      J.delBarCodifferentialType o hJ hkl' ⟨J.typeProjection p (q + 1 + 1) γ,
        (J.mem_typeForms p (q + 1 + 1) _).2 (J.isOfType_typeProjection rfl _)⟩, ⟨_, rfl⟩,
      Subtype.ext ?_⟩
  refine Eq.trans ?_ ((congrArg (J.typeProjection p (q + 1)) hsum).trans
    ((J.mem_typeForms p (q + 1) _).1 β.property).typeProjection_self)
  rw [map_add, map_add, J.typeProjection_delBar,
    J.typeProjection_delBarCodifferential o hkl' hJ, Submodule.coe_add, Submodule.coe_add,
    coe_delBarType, coe_delBarCodifferentialType]

include hJ in
/-- Every smooth `p`-form, `p < 2d`, is `σ + h + ∂bar* γ` with `∂bar h = 0` and `σ` without
component of type `(p, 0)`: on functions `σ = 0`, and in positive degree `σ` is `∂bar`-exact. -/
private theorem exists_add_add_delBarCodifferential_eq (hkl : p + 0 + 1 + l = 2 * d)
    (φ : SmoothForm I₀ M ℂ (p + 0)) :
    ∃ (σ h : SmoothForm I₀ M ℂ (p + 0)) (γ : SmoothForm I₀ M ℂ (p + 0 + 1)),
      J.typeProjection p 0 σ = 0 ∧ J.delBar h = 0 ∧ σ + h + J.delBarCodifferential o hkl γ = φ := by
  cases p with
  | zero =>
    -- On functions, `φ = h + ∂bar* γ` with `∂bar h = 0`.
    have hmem : (complexifiedFormSectionEquiv I₀ M 0).symm φ ∈
        LinearMap.ker (J.delBarSection 0) ⊔
          LinearMap.range (J.delBarCodifferentialSection o hkl) :=
      (J.isCompl_ker_delBarSection_zero_range_delBarCodifferentialSection o hJ
        hkl).sup_eq_top ▸ Submodule.mem_top
    obtain ⟨h, hh, _, ⟨γ, rfl⟩, hsum⟩ := Submodule.mem_sup.1 hmem
    refine ⟨0, complexifiedFormSectionEquiv I₀ M 0 h,
      complexifiedFormSectionEquiv I₀ M (0 + 1) γ, map_zero _, ?_, ?_⟩
    · rw [← complexifiedFormSectionEquiv_delBarSection, LinearMap.mem_ker.1 hh, map_zero]
    · simpa using congrArg (complexifiedFormSectionEquiv I₀ M 0) hsum
  | succ k =>
    -- In positive degree, `φ = ∂bar ρ + h + ∂bar* γ` with `h` harmonic.
    obtain ⟨ρ, h, γ, -, hh, hsum⟩ := J.exists_delBar_add_add_delBarCodifferential_eq o hJ
      (by omega : k + 1 + (l + 1) = 2 * d) hkl φ
    exact ⟨J.delBar ρ, h, γ, J.typeProjection_zero_right_delBar_eq_zero (k + 1) _, hh, hsum⟩

include hJ in
/-- **The Hodge decomposition in bidegree `(p, 0)`.** On a compact oriented Riemannian manifold of
real dimension `2d`, with a smooth almost complex structure `J` skew-adjoint for the metric at every
point, the smooth forms of type `(p, 0)`, `p < 2d`, are the direct sum of the `∂bar`-closed ones and
the image under `∂bar*` of the forms of type `(p, 1)`. No integrability of `J` is needed. -/
theorem isCompl_ker_delBarType_zero_range_delBarCodifferentialType
    (hkl : p + 0 + 1 + l = 2 * d) :
    IsCompl (LinearMap.ker (J.delBarType (F := ℂ) p 0))
      (LinearMap.range (J.delBarCodifferentialType o hJ hkl)) := by
  refine ⟨(J.disjoint_range_delBarCodifferentialType_ker_delBarType o hJ hkl).symm,
    codisjoint_iff.2 (eq_top_iff.2 fun β _ ↦ ?_)⟩
  -- Write `β = σ + h + ∂bar* γ` and project to the type `(p, 0)`, which kills `σ`.
  obtain ⟨σ, h, γ, hσ, hh, hsum⟩ := J.exists_add_add_delBarCodifferential_eq o hJ hkl β
  refine Submodule.mem_sup.2 ⟨⟨J.typeProjection p 0 h, (J.mem_typeForms p 0 _).2
      (J.isOfType_typeProjection rfl _)⟩, LinearMap.mem_ker.2 <| Subtype.ext ?_,
    J.delBarCodifferentialType o hJ hkl ⟨J.typeProjection p 1 γ, (J.mem_typeForms p 1 _).2
      (J.isOfType_typeProjection rfl _)⟩, ⟨_, rfl⟩, Subtype.ext ?_⟩
  · rw [coe_delBarType, ZeroMemClass.coe_zero]
    exact (J.typeProjection_delBar p 0 h).symm.trans (by rw [hh, map_zero])
  · refine Eq.trans ?_ ((congrArg (J.typeProjection p 0) hsum).trans
      ((J.mem_typeForms p 0 _).1 β.property).typeProjection_self)
    rw [map_add, map_add, hσ, zero_add (J.typeProjection p 0 h), Submodule.coe_add,
      coe_delBarCodifferentialType]
    exact congrArg (J.typeProjection p 0 h + ·)
      (J.typeProjection_delBarCodifferential o hkl hJ p 0 γ).symm

variable (hN : J.nijenhuis = 0)

include hJ hN in
/-- **`∂bar`-closed forms of type `(p, q + 1)` are exact up to harmonic ones.** On a compact
oriented Riemannian manifold of real dimension `2d`, with an integrable almost complex structure `J`
skew-adjoint for the metric at every point, every smooth form of type `(p, q + 1)` killed by `∂bar`
is the sum of `∂bar` of a form of type `(p,q)` and a harmonic form of type `(p, q + 1)`. -/
theorem ker_delBarType_eq_range_sup_delBarHarmonicTypeForms (hkl : p + q + 1 + l = 2 * d) :
    LinearMap.ker (J.delBarType (F := ℂ) p (q + 1)) =
      LinearMap.range (J.delBarType (F := ℂ) p q) ⊔ J.delBarHarmonicTypeForms o hkl := by
  -- Forms of type `(p, q + 1)` have degree `p + (q + 1)`, while `∂bar` of forms of degree `p + q`
  -- and the type lemmas `typeProjection_delBar`, `typeProjection_delBarCodifferential` live in
  -- degree `p + q + 1`. The two degrees agree definitionally (by unfolding `Nat.add`), not
  -- syntactically, so `rw` cannot move between them: the `Eq.trans` steps below close goals across
  -- this identification and the coercion out of the forms of type `(p, q + 1)`.
  set e := complexifiedFormSectionEquiv I₀ M (p + q)
  set e' := complexifiedFormSectionEquiv I₀ M (p + q + 1)
  refine le_antisymm (fun β hβ ↦ ?_) (sup_le ?_ (J.delBarHarmonicTypeForms_le_ker o hkl))
  · have hβ' : J.delBar (k := p + q + 1) (β : SmoothForm I₀ M ℂ (p + (q + 1))) = 0 := by
      simpa using congrArg Subtype.val (LinearMap.mem_ker.1 hβ)
    -- Decompose `β = ∂bar ρ + h` without regard to types, and project to the type `(p, q + 1)`.
    have hmem : e'.symm (β : SmoothForm I₀ M ℂ (p + (q + 1))) ∈
        LinearMap.ker (J.delBarSection (p + q + 1)) :=
      (complexifiedFormSectionEquiv I₀ M (p + q + 1 + 1)).injective (by simpa [e'] using hβ')
    rw [J.ker_delBarSection_eq_range_sup_ker_inf_ker o hJ hN hkl] at hmem
    obtain ⟨_, ⟨ρ, rfl⟩, h, hh, hsum⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨hh₁, hh₂⟩ :=
      J.delBarCodifferential_eq_zero_and_delBar_eq_zero_of_mem_ker_inf_ker o hkl hh
    have hsum' : J.delBar (e ρ) + e' h = (β : SmoothForm I₀ M ℂ (p + (q + 1))) := by
      simpa [e, e'] using congrArg e' hsum
    refine Submodule.mem_sup.2
      ⟨J.delBarType p q ⟨J.typeProjection p q (e ρ), (J.mem_typeForms p q _).2
          (J.isOfType_typeProjection rfl _)⟩, ⟨_, rfl⟩,
        _, J.typeProjection_mem_delBarHarmonicTypeForms o hJ hkl hh₁ hh₂, Subtype.ext ?_⟩
    · refine Eq.trans ?_ ((congrArg (J.typeProjection p (q + 1)) hsum').trans
        ((J.mem_typeForms p (q + 1) _).1 β.property).typeProjection_self)
      rw [map_add, J.typeProjection_delBar, Submodule.coe_add, coe_delBarType]
  · rintro _ ⟨α, rfl⟩
    refine LinearMap.mem_ker.2 <| Subtype.ext ?_
    rw [coe_delBarType, coe_delBarType]
    exact J.delBar_delBar_eq_zero_of_nijenhuis_eq_zero hN (α : SmoothForm I₀ M ℂ (p + q))

include hJ hN in
/-- **`∂bar`-closed and `∂bar*`-exact forms are complementary in each bidegree.** On a compact
oriented Riemannian manifold of real dimension `2d`, with an integrable almost complex structure `J`
skew-adjoint for the metric at every point, the smooth forms of type `(p, q + 1)`,
`p + q + 1 < 2d`, are the direct sum of the `∂bar`-closed ones and the image under `∂bar*` of the
forms of type `(p, q + 2)`. With
`TauCeti.SmoothAlmostComplexStructure.ker_delBarType_eq_range_sup_delBarHarmonicTypeForms`, this
is the direct sum of `∂bar`-exact, harmonic and `∂bar*`-exact forms of type `(p, q + 1)`. In
bidegree `(p, 0)` this is
`TauCeti.SmoothAlmostComplexStructure.isCompl_ker_delBarType_zero_range_delBarCodifferentialType`,
which needs no integrability. -/
theorem isCompl_ker_delBarType_range_delBarCodifferentialType
    (hkl : p + (q + 1) + 1 + l = 2 * d) :
    IsCompl (LinearMap.ker (J.delBarType (F := ℂ) p (q + 1)))
      (LinearMap.range (J.delBarCodifferentialType o hJ hkl)) := by
  have hkl' : p + q + 1 + (l + 1) = 2 * d := by omega
  refine ⟨(J.disjoint_range_delBarCodifferentialType_ker_delBarType o hJ hkl).symm,
    codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  rw [← J.range_delBarType_sup_delBarHarmonicTypeForms_sup_range_delBarCodifferentialType_eq_top
    o hJ hkl' hkl, ← J.ker_delBarType_eq_range_sup_delBarHarmonicTypeForms o hJ hN hkl']

include hJ hN in
/-- **The Hodge decomposition in each bidegree is direct.** On a compact oriented Riemannian
manifold of real dimension `2d`, with an integrable almost complex structure `J` skew-adjoint for
the metric at every point, a form of type `(p, q + 1)` that is both the sum of a `∂bar`-exact and a
harmonic form, and `∂bar*` of a form of type `(p, q + 2)`, vanishes. With
`TauCeti.SmoothAlmostComplexStructure.disjoint_range_delBarType_delBarHarmonicTypeForms`, the three
summands of the Hodge decomposition in each bidegree are independent. -/
theorem disjoint_range_delBarType_sup_delBarHarmonicTypeForms_range_delBarCodifferentialType
    (hkl : p + q + 1 + (l + 1) = 2 * d) (hkl' : p + (q + 1) + 1 + l = 2 * d) :
    Disjoint (LinearMap.range (J.delBarType (F := ℂ) p q) ⊔ J.delBarHarmonicTypeForms o hkl)
      (LinearMap.range (J.delBarCodifferentialType o hJ hkl')) := by
  rw [← J.ker_delBarType_eq_range_sup_delBarHarmonicTypeForms o hJ hN hkl]
  exact (J.disjoint_range_delBarCodifferentialType_ker_delBarType o hJ hkl').symm

include hJ hN in
/-- **`∂bar`-exact forms and the kernel of `∂bar*` are complementary in each bidegree.** On a
compact oriented Riemannian manifold of real dimension `2d`, with an integrable almost complex
structure `J` skew-adjoint for the metric at every point, the smooth forms of type `(p, q + 1)`,
`0 < p + q + 1 ≤ 2d`, are the direct sum of `∂bar` of the forms of type `(p,q)` and the kernel of
`∂bar*`. -/
theorem isCompl_range_delBarType_ker_delBarCodifferentialType (hkl : p + q + 1 + l = 2 * d) :
    IsCompl (LinearMap.range (J.delBarType (F := ℂ) p q))
      (LinearMap.ker (J.delBarCodifferentialType o hJ hkl)) := by
  refine ⟨?_, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  · rw [ker_delBarCodifferentialType]
    exact J.disjoint_range_delBarType_ker_delBarCodifferential_comp_subtype o hJ hkl
  have hharm : J.delBarHarmonicTypeForms o hkl ≤
      LinearMap.ker (J.delBarCodifferentialType o hJ hkl) := by
    rw [J.delBarHarmonicTypeForms_eq_ker_inf_ker o hJ hkl]
    exact inf_le_left
  cases l with
  | zero =>
    -- In the top degree every form is `∂bar`-closed: `∂bar` of a form of type `(p, q + 1)` has
    -- type `(p, q + 2)` in degree `2d + 1`, so it vanishes.
    have hE : finrank ℝ (CoordinateSpace n) = 2 * d := by rw [← o.card_eq, Fintype.card_fin]
    have htop : ⊤ ≤ LinearMap.ker (J.delBarType (F := ℂ) p (q + 1)) := fun β _ ↦
      LinearMap.mem_ker.2 <| Subtype.ext <| by
        have hβ := ((J.mem_typeForms p (q + 1) _).1 β.property).delBar
        rw [coe_delBarType, ZeroMemClass.coe_zero]
        by_cases hp : d < p
        · exact hβ.eq_zero_of_finrank_lt_two_mul_left (by omega)
        · exact hβ.eq_zero_of_finrank_lt_two_mul_right (by omega)
    refine htop.trans ?_
    rw [J.ker_delBarType_eq_range_sup_delBarHarmonicTypeForms o hJ hN hkl]
    exact sup_le_sup_left hharm _
  | succ l =>
    -- Otherwise, the `∂bar*`-exact summand of the Hodge decomposition is killed by `∂bar*`.
    rw [← J.range_delBarType_sup_delBarHarmonicTypeForms_sup_range_delBarCodifferentialType_eq_top
      o hJ hkl (by omega : p + (q + 1) + 1 + l = 2 * d)]
    refine sup_le (sup_le_sup_left hharm _) ?_
    rintro _ ⟨γ, rfl⟩
    refine le_sup_right (a := LinearMap.range (J.delBarType (F := ℂ) p q))
      (LinearMap.mem_ker.2 <| Subtype.ext ?_)
    rw [coe_delBarCodifferentialType, coe_delBarCodifferentialType, ZeroMemClass.coe_zero]
    exact J.delBarCodifferential_delBarCodifferential_of_nijenhuis_eq_zero hN o hkl (l' := l)
      (by omega) (γ : SmoothForm I₀ M ℂ (p + (q + 1 + 1)))

-- As in `TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex`, inferring the coefficient
-- ring through nested submodules of smooth forms exceeds the default instance budget, so it is
-- fixed in these two instances.
/-- The additive group of the forms of type `(p,q)`, with complex coefficients fixed. -/
local instance instAddCommGroupTypeForms (p q : ℕ) : AddCommGroup (J.typeForms (F := ℂ) p q) :=
  Submodule.addCommGroup _

/-- Quotients of the `∂bar`-closed forms of type `(p,q)`, with complex coefficients fixed. -/
local instance instHasQuotientKerDelBarType (p q : ℕ) :
    HasQuotient ↥(LinearMap.ker (J.delBarType (F := ℂ) p q))
      (Submodule ℂ ↥(LinearMap.ker (J.delBarType (F := ℂ) p q))) :=
  Submodule.hasQuotient (R := ℂ) (M := ↥(LinearMap.ker (J.delBarType (F := ℂ) p q)))

/-- **Dolbeault cohomology is represented by harmonic forms.** On a compact oriented Riemannian
manifold of real dimension `2d`, with an integrable almost complex structure `J` skew-adjoint for
the metric at every point, the cohomology in bidegree `(p, q + 1)` of `∂bar` on the smooth forms of
each type is isomorphic to the space of harmonic forms of type `(p, q + 1)`. The inverse sends a
harmonic form to its class
(`TauCeti.SmoothAlmostComplexStructure.kerDelBarTypeQuotientRangeEquiv_symm_apply`). -/
def kerDelBarTypeQuotientRangeEquiv (hkl : p + q + 1 + l = 2 * d) :
    (LinearMap.ker (J.delBarType (F := ℂ) p (q + 1)) ⧸
        (LinearMap.range (J.delBarType (F := ℂ) p q)).comap
          (LinearMap.ker (J.delBarType (F := ℂ) p (q + 1))).subtype) ≃ₗ[ℂ]
      J.delBarHarmonicTypeForms o hkl :=
  (LinearMap.kerQuotientRangeEquivOfDisjoint
    (J.disjoint_range_delBarType_ker_delBarCodifferential_comp_subtype o hJ hkl)
    (by rw [← J.delBarHarmonicTypeForms_def o hkl]
        exact J.ker_delBarType_eq_range_sup_delBarHarmonicTypeForms o hJ hN hkl)).trans
    (LinearEquiv.ofEq _ _ (J.delBarHarmonicTypeForms_def o hkl).symm)

/-- The isomorphism `TauCeti.SmoothAlmostComplexStructure.kerDelBarTypeQuotientRangeEquiv` sends the
class of a harmonic form to itself. -/
@[simp]
theorem kerDelBarTypeQuotientRangeEquiv_symm_apply (hkl : p + q + 1 + l = 2 * d)
    (h : J.delBarHarmonicTypeForms o hkl) :
    (J.kerDelBarTypeQuotientRangeEquiv o hJ hN hkl).symm h =
      Submodule.Quotient.mk ⟨h, J.delBarHarmonicTypeForms_le_ker o hkl h.property⟩ := by
  rw [kerDelBarTypeQuotientRangeEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
    LinearMap.kerQuotientRangeEquivOfDisjoint_symm_apply]
  rfl

/-- **The harmonic representative of a Dolbeault class.** The isomorphism
`TauCeti.SmoothAlmostComplexStructure.kerDelBarTypeQuotientRangeEquiv` sends the class of a
`∂bar`-closed form `f` of type `(p, q + 1)` to a harmonic form differing from `f` by `∂bar` of a
form of type `(p,q)`. -/
theorem sub_kerDelBarTypeQuotientRangeEquiv_mk_mem_range (hkl : p + q + 1 + l = 2 * d)
    (f : LinearMap.ker (J.delBarType (F := ℂ) p (q + 1))) :
    (f : J.typeForms (F := ℂ) p (q + 1)) -
        (J.kerDelBarTypeQuotientRangeEquiv o hJ hN hkl (Submodule.Quotient.mk f) :
          J.typeForms (F := ℂ) p (q + 1)) ∈
      LinearMap.range (J.delBarType (F := ℂ) p q) := by
  rw [kerDelBarTypeQuotientRangeEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact LinearMap.sub_kerQuotientRangeEquivOfDisjoint_mk_mem_range _ _ f

omit [T2Space M] [CompactSpace M] in
/-- The harmonic forms of type `(p, q + 1)` are finite-dimensional when the harmonic sections of
`ℂ ⊗ Λ^{p+q+1} T*M` are, as they inject into them. -/
private theorem finiteDimensional_delBarHarmonicTypeForms_of_finiteDimensional
    (hkl : p + q + 1 + l = 2 * d)
    [FiniteDimensional ℂ ↥(LinearMap.ker (J.delBarCodifferentialSection o hkl) ⊓
      LinearMap.ker (J.delBarSection (p + q + 1)))] :
    FiniteDimensional ℂ (J.delBarHarmonicTypeForms o hkl) := by
  -- The harmonic forms of type `(p, q + 1)` are harmonic sections.
  let f : J.delBarHarmonicTypeForms o hkl →ₗ[ℂ]
      ↥(LinearMap.ker (J.delBarCodifferentialSection o hkl) ⊓
        LinearMap.ker (J.delBarSection (p + q + 1))) :=
    ((complexifiedFormSectionEquiv I₀ M (p + q + 1)).symm.toLinearMap ∘ₗ
      (J.typeForms (F := ℂ) p (q + 1)).subtype ∘ₗ
        (J.delBarHarmonicTypeForms o hkl).subtype).codRestrict _ fun β ↦ by
        obtain ⟨h₁, h₂⟩ := (J.mem_delBarHarmonicTypeForms o hkl _).1 β.property
        exact Submodule.mem_inf.2
          ⟨(complexifiedFormSectionEquiv I₀ M (p + q)).injective (by simpa using h₁),
            (complexifiedFormSectionEquiv I₀ M (p + q + 1 + 1)).injective (by simpa using h₂)⟩
  exact FiniteDimensional.of_injective f fun β γ h ↦ Subtype.ext <| Subtype.ext <|
    (complexifiedFormSectionEquiv I₀ M (p + q + 1)).symm.injective (congrArg Subtype.val h)

include hJ in
/-- **The harmonic forms of type `(p, q + 1)` form a finite-dimensional space** on a compact
manifold, in every bidegree with `0 < p + q + 1 ≤ 2d`, for every smooth almost complex structure
`J` skew-adjoint for the metric at every point. No integrability of `J` is needed. For integrable
`J`, by `TauCeti.SmoothAlmostComplexStructure.kerDelBarTypeQuotientRangeEquiv`, so is the cohomology
of `∂bar` in bidegree `(p, q + 1)`. -/
theorem finiteDimensional_delBarHarmonicTypeForms (hkl : p + q + 1 + l = 2 * d) :
    FiniteDimensional ℂ (J.delBarHarmonicTypeForms o hkl) :=
  have := J.finiteDimensional_ker_delBarCodifferentialSection_inf_ker o hJ hkl
  J.finiteDimensional_delBarHarmonicTypeForms_of_finiteDimensional o hkl

/-! ### Serre symmetry of the cohomology of `∂bar` -/

variable {p' q' l' : ℕ}

/-- **The conjugate Hodge star on the cohomology of `∂bar`.** On a compact oriented Riemannian
manifold of real dimension `2d`, with an integrable almost complex structure `J` skew-adjoint for
the metric at every point, the conjugate Hodge star of harmonic representatives is a
conjugate-linear isomorphism from the cohomology of `∂bar` in bidegree `(p, q + 1)` onto the one in
bidegree `(p', q' + 1)`, where `p' = d - p` and `q' + 1 = d - (q + 1)`. It sends the class of a
harmonic form `h` to the class of `barStar h`
(`TauCeti.SmoothAlmostComplexStructure.kerDelBarTypeQuotientRangeBarHodgeStarEquiv_mk`). It depends
on the metric. -/
def kerDelBarTypeQuotientRangeBarHodgeStarEquiv (hp : p + p' = d) (hq : q + 1 + (q' + 1) = d) :
    (LinearMap.ker (J.delBarType (F := ℂ) p (q + 1)) ⧸
        (LinearMap.range (J.delBarType (F := ℂ) p q)).comap
          (LinearMap.ker (J.delBarType (F := ℂ) p (q + 1))).subtype) ≃ₗ⋆[ℂ]
      (LinearMap.ker (J.delBarType (F := ℂ) p' (q' + 1)) ⧸
        (LinearMap.range (J.delBarType (F := ℂ) p' q')).comap
          (LinearMap.ker (J.delBarType (F := ℂ) p' (q' + 1))).subtype) :=
  -- The complementary degrees `p' + q' + 1` and `p + q + 1` are determined by `hp` and `hq`.
  ((J.kerDelBarTypeQuotientRangeEquiv o hJ hN (by omega : p + q + 1 + (p' + q' + 1) = 2 * d)).trans
    (J.delBarHarmonicTypeFormsBarHodgeStarEquiv o hJ hp hq
      (by omega : p + q + 1 + (p' + q' + 1) = 2 * d)
      (by omega : p' + q' + 1 + (p + q + 1) = 2 * d))).trans
    (J.kerDelBarTypeQuotientRangeEquiv o hJ hN
      (by omega : p' + q' + 1 + (p + q + 1) = 2 * d)).symm

/-- The conjugate Hodge star on the cohomology of `∂bar` sends the class of a harmonic form `h` to
the class of the harmonic form `barStar h`. -/
@[simp]
theorem kerDelBarTypeQuotientRangeBarHodgeStarEquiv_mk (hp : p + p' = d)
    (hq : q + 1 + (q' + 1) = d) (hkl : p + q + 1 + l = 2 * d)
    (h : J.delBarHarmonicTypeForms o hkl) :
    J.kerDelBarTypeQuotientRangeBarHodgeStarEquiv o hJ hN hp hq
        (Submodule.Quotient.mk ⟨h, J.delBarHarmonicTypeForms_le_ker o hkl h.property⟩) =
      Submodule.Quotient.mk
        ⟨J.delBarHarmonicTypeFormsBarHodgeStarEquiv o hJ hp hq hkl
            (by omega : p' + q' + 1 + (p + q + 1) = 2 * d) h,
          J.delBarHarmonicTypeForms_le_ker o _
            (J.delBarHarmonicTypeFormsBarHodgeStarEquiv o hJ hp hq hkl
              (by omega : p' + q' + 1 + (p + q + 1) = 2 * d) h).property⟩ := by
  obtain rfl : l = p' + q' + 1 := by omega
  rw [← J.kerDelBarTypeQuotientRangeEquiv_symm_apply o hJ hN hkl,
    ← J.kerDelBarTypeQuotientRangeEquiv_symm_apply o hJ hN,
    kerDelBarTypeQuotientRangeBarHodgeStarEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

/-- **The inverse of the conjugate Hodge star on the cohomology of `∂bar`** is `(-1) ^ (k l)` times
the conjugate Hodge star in the other direction, in degrees `k = p + q + 1` and
`l = p' + q' + 1`. -/
@[simp]
theorem kerDelBarTypeQuotientRangeBarHodgeStarEquiv_symm_apply (hp : p + p' = d)
    (hq : q + 1 + (q' + 1) = d)
    (x : LinearMap.ker (J.delBarType (F := ℂ) p' (q' + 1)) ⧸
      (LinearMap.range (J.delBarType (F := ℂ) p' q')).comap
        (LinearMap.ker (J.delBarType (F := ℂ) p' (q' + 1))).subtype) :
    (J.kerDelBarTypeQuotientRangeBarHodgeStarEquiv o hJ hN hp hq).symm x =
      ((-1 : ℂ) ^ ((p + (q + 1)) * (p' + (q' + 1)))) •
        J.kerDelBarTypeQuotientRangeBarHodgeStarEquiv o hJ hN (by omega) (by omega) x := by
  simp only [kerDelBarTypeQuotientRangeBarHodgeStarEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, delBarHarmonicTypeFormsBarHodgeStarEquiv_symm_apply,
    LinearEquiv.map_smul, LinearEquiv.trans_apply]

/-- **The square of the conjugate Hodge star on the cohomology of `∂bar`**: going from bidegree
`(p, q + 1)` to `(p', q' + 1)` and back multiplies a class by `(-1) ^ (k l)`, in degrees
`k = p + q + 1` and `l = p' + q' + 1`. -/
@[simp]
theorem kerDelBarTypeQuotientRangeBarHodgeStarEquiv_kerDelBarTypeQuotientRangeBarHodgeStarEquiv
    (hp : p + p' = d) (hq : q + 1 + (q' + 1) = d)
    (x : LinearMap.ker (J.delBarType (F := ℂ) p (q + 1)) ⧸
      (LinearMap.range (J.delBarType (F := ℂ) p q)).comap
        (LinearMap.ker (J.delBarType (F := ℂ) p (q + 1))).subtype) :
    J.kerDelBarTypeQuotientRangeBarHodgeStarEquiv o hJ hN (by omega) (by omega)
        (J.kerDelBarTypeQuotientRangeBarHodgeStarEquiv o hJ hN hp hq x) =
      ((-1 : ℂ) ^ ((p + (q + 1)) * (p' + (q' + 1)))) • x := by
  simp only [kerDelBarTypeQuotientRangeBarHodgeStarEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply,
    delBarHarmonicTypeFormsBarHodgeStarEquiv_delBarHarmonicTypeFormsBarHodgeStarEquiv,
    LinearEquiv.map_smul, LinearEquiv.symm_apply_apply]

include o hJ hN in
/-- **Serre symmetry of the cohomology of `∂bar`**: on a compact oriented Riemannian manifold of
real dimension `2d`, with an integrable almost complex structure `J` skew-adjoint for the metric at
every point, the cohomology of `∂bar` in bidegrees `(p, q + 1)` and `(d - p, d - (q + 1))` have the
same dimension, `h^{p,q+1} = h^{d-p,d-q-1}`. -/
theorem finrank_ker_delBarType_quotient_range_eq (hp : p + p' = d) (hq : q + 1 + (q' + 1) = d) :
    finrank ℂ (LinearMap.ker (J.delBarType (F := ℂ) p (q + 1)) ⧸
        (LinearMap.range (J.delBarType (F := ℂ) p q)).comap
          (LinearMap.ker (J.delBarType (F := ℂ) p (q + 1))).subtype) =
      finrank ℂ (LinearMap.ker (J.delBarType (F := ℂ) p' (q' + 1)) ⧸
        (LinearMap.range (J.delBarType (F := ℂ) p' q')).comap
          (LinearMap.ker (J.delBarType (F := ℂ) p' (q' + 1))).subtype) :=
  (J.kerDelBarTypeQuotientRangeBarHodgeStarEquiv o hJ hN hp hq).finrank_eqₛₗ

/-- **The conjugate Hodge star from `∂bar`-closed forms of type `(p, 0)` to the cohomology of
`∂bar` in bidegree `(d - p, d)`.** On a compact oriented Riemannian manifold of real dimension `2d`,
with an integrable almost complex structure `J` skew-adjoint for the metric at every point, the
conjugate Hodge star followed by the class map is a conjugate-linear isomorphism from the
`∂bar`-closed forms of type `(p, 0)`, which are the cohomology of `∂bar` in bidegree `(p, 0)`, onto
the cohomology of `∂bar` in bidegree `(p', q' + 1)`, where `p' = d - p` and `q' + 1 = d`. -/
def kerDelBarTypeZeroBarHodgeStarQuotientRangeEquiv (hp : p + p' = d) (hq : q' + 1 = d) :
    LinearMap.ker (J.delBarType (F := ℂ) p 0) ≃ₗ⋆[ℂ]
      (LinearMap.ker (J.delBarType (F := ℂ) p' (q' + 1)) ⧸
        (LinearMap.range (J.delBarType (F := ℂ) p' q')).comap
          (LinearMap.ker (J.delBarType (F := ℂ) p' (q' + 1))).subtype) :=
  -- The complementary degree `p` is determined by `hp` and `hq`.
  (J.kerDelBarTypeZeroBarHodgeStarEquiv o hJ hp hq (by omega : p' + q' + 1 + p = 2 * d)).trans
    (J.kerDelBarTypeQuotientRangeEquiv o hJ hN (by omega : p' + q' + 1 + p = 2 * d)).symm

/-- The conjugate Hodge star from `∂bar`-closed forms of type `(p, 0)` to the cohomology of `∂bar`
sends a form `β` to the class of the harmonic form `barStar β`. -/
@[simp]
theorem kerDelBarTypeZeroBarHodgeStarQuotientRangeEquiv_apply (hp : p + p' = d) (hq : q' + 1 = d)
    (β : LinearMap.ker (J.delBarType (F := ℂ) p 0)) :
    J.kerDelBarTypeZeroBarHodgeStarQuotientRangeEquiv o hJ hN hp hq β =
      Submodule.Quotient.mk
        ⟨J.kerDelBarTypeZeroBarHodgeStarEquiv o hJ hp hq (by omega : p' + q' + 1 + p = 2 * d) β,
          J.delBarHarmonicTypeForms_le_ker o _
            (J.kerDelBarTypeZeroBarHodgeStarEquiv o hJ hp hq
              (by omega : p' + q' + 1 + p = 2 * d) β).property⟩ := by
  rw [kerDelBarTypeZeroBarHodgeStarQuotientRangeEquiv, LinearEquiv.trans_apply,
    J.kerDelBarTypeQuotientRangeEquiv_symm_apply o hJ hN]

/-- **The inverse of the conjugate Hodge star from `∂bar`-closed forms of type `(p, 0)` to the
cohomology of `∂bar`** sends a class to `(-1) ^ (k l)` times the conjugate Hodge star of its
harmonic representative, in degrees `k = p` and `l = p' + q' + 1`. -/
@[simp]
theorem coe_kerDelBarTypeZeroBarHodgeStarQuotientRangeEquiv_symm_apply (hp : p + p' = d)
    (hq : q' + 1 = d)
    (x : LinearMap.ker (J.delBarType (F := ℂ) p' (q' + 1)) ⧸
      (LinearMap.range (J.delBarType (F := ℂ) p' q')).comap
        (LinearMap.ker (J.delBarType (F := ℂ) p' (q' + 1))).subtype) :
    (((J.kerDelBarTypeZeroBarHodgeStarQuotientRangeEquiv o hJ hN hp hq).symm x :
        J.typeForms (F := ℂ) p 0) : SmoothForm I₀ M ℂ (p + 0)) =
      (-1 : ℝ) ^ ((p + 0) * (p' + (q' + 1))) • SmoothForm.barHodgeStar o (by omega)
        ((J.kerDelBarTypeQuotientRangeEquiv o hJ hN (by omega : p' + q' + 1 + p = 2 * d) x :
            J.typeForms (F := ℂ) p' (q' + 1)) : SmoothForm I₀ M ℂ (p' + (q' + 1))) := by
  rw [kerDelBarTypeZeroBarHodgeStarQuotientRangeEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, coe_kerDelBarTypeZeroBarHodgeStarEquiv_symm_apply]

include o hJ hN in
/-- **Serre symmetry between bidegrees `(p, 0)` and `(d - p, d)`**: on a compact oriented
Riemannian manifold of real dimension `2d`, with an integrable almost complex structure `J`
skew-adjoint for the metric at every point, the `∂bar`-closed forms of type `(p, 0)` and the
cohomology of `∂bar` in bidegree `(d - p, d)` have the same dimension, `h^{p,0} = h^{d-p,d}`. -/
theorem finrank_ker_delBarType_zero_eq_finrank_ker_delBarType_quotient_range (hp : p + p' = d)
    (hq : q' + 1 = d) :
    finrank ℂ (LinearMap.ker (J.delBarType (F := ℂ) p 0)) =
      finrank ℂ (LinearMap.ker (J.delBarType (F := ℂ) p' (q' + 1)) ⧸
        (LinearMap.range (J.delBarType (F := ℂ) p' q')).comap
          (LinearMap.ker (J.delBarType (F := ℂ) p' (q' + 1))).subtype) :=
  (J.kerDelBarTypeZeroBarHodgeStarQuotientRangeEquiv o hJ hN hp hq).finrank_eqₛₗ

end Bidegree

end SmoothAlmostComplexStructure

end TauCeti
