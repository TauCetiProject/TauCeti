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
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.ExactSymbol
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
* If `J` is integrable, that is, if its Nijenhuis tensor vanishes, then `∂bar ∘ ∂bar = 0` and the
  cohomology `ker ∂bar ⧸ range ∂bar` is represented by the harmonic sections, in every positive
  degree including the top one.
* All of this respects the types. The harmonic forms of type `(p, q + 1)` form a
  finite-dimensional space, and for integrable `J` they represent the cohomology of
  `Ω^{p,q} → Ω^{p,q+1} → Ω^{p,q+2}` under `∂bar`, the Dolbeault cohomology in bidegree `(p, q + 1)`.

## Main definitions

In the namespace `TauCeti.SmoothAlmostComplexStructure`:

* `kerDelBarSectionQuotientRangeEquiv`: for integrable `J`, the isomorphism of the cohomology
  `ker ∂bar ⧸ range ∂bar` at `ℂ ⊗ Λᵏ⁺¹ T*M` with the harmonic sections.
* `harmonicTypeForms`: the forms of type `(p, q + 1)` killed by `∂bar*` and `∂bar`.
* `kerDelBarTypeQuotientRangeEquiv`: for integrable `J`, the isomorphism of the cohomology of `∂bar`
  in bidegree `(p, q + 1)` with `harmonicTypeForms`.

## Main results

In the namespace `TauCeti.SmoothAlmostComplexStructure`:

* `isSectionClassicalElliptic_delBarSection_comp_add_comp`: `∂bar ∂bar* + ∂bar* ∂bar` is elliptic.
* `range_delBarSection_sup_ker_inf_ker_sup_range_eq_top`,
  `isCompl_ker_delBarSection_zero_range_delBarCodifferentialSection`: the Hodge decomposition.
* `ker_delBarSection_eq_range_sup_ker_inf_ker`, `ker_delBarType_eq_range_sup_harmonicTypeForms`:
  `∂bar`-closed forms are exact up to harmonic ones, in each degree and in each bidegree.
* `finiteDimensional_ker_delBarCodifferentialSection_inf_ker`,
  `finiteDimensional_harmonicTypeForms`: finiteness of the harmonic spaces in every positive degree,
  the top one included, with no integrability of `J`.

## References

* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (Hodge theory of elliptic complexes, and the Dolbeault complex as an example).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5 and §7.
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.2.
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

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] [CompactSpace M] in
/-- `∂bar ∘ ∂bar = 0` on the sections of `ℂ ⊗ Λᵏ T*M` for every `J` once `n < k + 2`, as the forms
of degree `k + 2` vanish. -/
private theorem delBarSection_comp_delBarSection_of_lt (hk : n < k + 2) :
    J.delBarSection (k + 1) ∘ₗ J.delBarSection k = 0 := by
  ext1 σ
  apply (complexifiedFormSectionEquiv I₀ M (k + 1 + 1)).injective
  ext x v
  refine (ContinuousAlternatingMap.map_linearDependent _ v fun hv ↦ ?_).trans (by simp)
  have := hv.fintype_card_le_finrank
  simp at this
  omega

include hJ in
/-- `∂bar`-closed sections are exact up to harmonic ones wherever `∂bar ∘ ∂bar = 0`. -/
private theorem ker_delBarSection_eq_range_sup_ker_inf_ker_of_comp_eq_zero
    (hkl : k + 1 + l = 2 * d) (hQP : J.delBarSection (k + 1) ∘ₗ J.delBarSection k = 0) :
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
    (J.integral_inner_delBarSection o hkl hJ) hQP one_pos hex

include hJ in
/-- **The harmonic sections are finite-dimensional.** On a compact oriented Riemannian manifold of
real dimension `2d`, with a smooth almost complex structure `J` skew-adjoint for the metric at every
point, the harmonic sections of `ℂ ⊗ Λᵏ⁺¹ T*M`, `0 < k + 1 ≤ 2d`, killed by `∂bar*` and `∂bar`,
form a finite-dimensional space. No integrability of `J` is needed: below the top degree they are
the kernel of the elliptic Laplacian, and in the top degree `∂bar ∘ ∂bar = 0` holds for every `J`,
so they represent the finite-dimensional cohomology of `∂bar`. -/
theorem finiteDimensional_ker_delBarCodifferentialSection_inf_ker
    (hkl : k + 1 + l = 2 * d) :
    FiniteDimensional ℂ ↥(LinearMap.ker (J.delBarCodifferentialSection o hkl) ⊓
      LinearMap.ker (J.delBarSection (k + 1))) := by
  have hP := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators k
  have hQ := J.delBarSection_mem_sectionClassicalPseudodifferentialOperators (k + 1)
  rcases l with _ | l
  · -- In the top degree the forms of degree `2d + 1` vanish, so `∂bar ∘ ∂bar = 0`.
    have hn : n = 2 * d := by simpa using o.card_eq.symm
    have hQP := J.delBarSection_comp_delBarSection_of_lt (k := k) (by omega)
    have := finiteDimensional_ker_quotient_range_of_exact hP hQ hQP one_pos
      fun x _ hξ ↦ J.exact_sectionClassicalPrincipalSymbol_delBarSection x hξ
    exact (LinearMap.kerQuotientRangeEquivOfDisjoint
      (J.disjoint_range_delBarSection_ker_delBarCodifferentialSection o hJ hkl)
      (J.ker_delBarSection_eq_range_sup_ker_inf_ker_of_comp_eq_zero o hJ hkl hQP)).finiteDimensional
  have hkl' : k + 1 + 1 + l = 2 * d := by omega
  have hΔ := J.isSectionClassicalElliptic_delBarSection_comp_add_comp o hJ hkl hkl'
  have hP' := J.delBarCodifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl
  have hQ' :=
    J.delBarCodifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hJ hkl'
  complexified_gram_metrics n M
  exact hΔ.finiteDimensional_ker_inf_ker hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hP' hQ hQ'
    (J.integral_inner_delBarSection o hkl hJ) (J.integral_inner_delBarSection o hkl' hJ) one_pos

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
        LinearMap.ker (J.delBarSection (k + 1))) :=
  J.ker_delBarSection_eq_range_sup_ker_inf_ker_of_comp_eq_zero o hJ hkl
    (J.delBarSection_comp_delBarSection hN)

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

omit [T2Space M] [CompactSpace M] in
/-- The **harmonic forms of type `(p, q + 1)`** for `∂bar`: the complex-valued smooth forms of type
`(p, q + 1)` killed by `∂bar*` and `∂bar`. -/
def harmonicTypeForms (hkl : p + q + 1 + l = 2 * d) :
    Submodule ℂ (J.typeForms (F := ℂ) p (q + 1)) :=
  LinearMap.ker (J.delBarCodifferential o hkl ∘ₗ (J.typeForms (F := ℂ) p (q + 1)).subtype) ⊓
    LinearMap.ker (J.delBarType p (q + 1))

omit [T2Space M] [CompactSpace M] in
/-- A form of type `(p, q + 1)` is harmonic exactly when `∂bar*` and `∂bar` kill it. -/
@[simp]
theorem mem_harmonicTypeForms (hkl : p + q + 1 + l = 2 * d)
    (β : J.typeForms (F := ℂ) p (q + 1)) :
    β ∈ J.harmonicTypeForms o hkl ↔
      J.delBarCodifferential o hkl β = 0 ∧ J.delBar (β : SmoothForm I₀ M ℂ (p + (q + 1))) = 0 := by
  rw [harmonicTypeForms, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    ← Submodule.coe_eq_zero (x := J.delBarType p (q + 1) β), coe_delBarType, LinearMap.comp_apply,
    Submodule.subtype_apply]

omit [T2Space M] [CompactSpace M] in
/-- Harmonic forms of type `(p, q + 1)` are `∂bar`-closed. -/
theorem harmonicTypeForms_le_ker (hkl : p + q + 1 + l = 2 * d) :
    J.harmonicTypeForms o hkl ≤ LinearMap.ker (J.delBarType p (q + 1)) :=
  inf_le_right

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

variable (hN : J.nijenhuis = 0)

include hJ hN in
/-- **`∂bar`-closed forms of type `(p, q + 1)` are exact up to harmonic ones.** On a compact
oriented Riemannian manifold of real dimension `2d`, with an integrable almost complex structure `J`
skew-adjoint for the metric at every point, every smooth form of type `(p, q + 1)` killed by `∂bar`
is the sum of `∂bar` of a form of type `(p,q)` and a harmonic form of type `(p, q + 1)`. -/
theorem ker_delBarType_eq_range_sup_harmonicTypeForms (hkl : p + q + 1 + l = 2 * d) :
    LinearMap.ker (J.delBarType (F := ℂ) p (q + 1)) =
      LinearMap.range (J.delBarType (F := ℂ) p q) ⊔ J.harmonicTypeForms o hkl := by
  set e := complexifiedFormSectionEquiv I₀ M (p + q)
  set e' := complexifiedFormSectionEquiv I₀ M (p + q + 1)
  refine le_antisymm (fun β hβ ↦ ?_) (sup_le ?_ inf_le_right)
  · have hβ' : J.delBar (k := p + q + 1) (β : SmoothForm I₀ M ℂ (p + (q + 1))) = 0 := by
      simpa using congrArg Subtype.val (LinearMap.mem_ker.1 hβ)
    -- Decompose `β = ∂bar ρ + h` without regard to types, and project to the type `(p, q + 1)`.
    have hmem : e'.symm (β : SmoothForm I₀ M ℂ (p + (q + 1))) ∈
        LinearMap.ker (J.delBarSection (p + q + 1)) :=
      (complexifiedFormSectionEquiv I₀ M (p + q + 1 + 1)).injective (by simpa [e'] using hβ')
    rw [J.ker_delBarSection_eq_range_sup_ker_inf_ker o hJ hN hkl] at hmem
    obtain ⟨_, ⟨ρ, rfl⟩, h, hh, hsum⟩ := Submodule.mem_sup.1 hmem
    have hh₁ : J.delBarCodifferential o hkl (e' h) = 0 := by
      rw [← complexifiedFormSectionEquiv_delBarCodifferentialSection,
        LinearMap.mem_ker.1 (Submodule.mem_inf.1 hh).1, map_zero]
    have hh₂ : J.delBar (e' h) = 0 := by
      rw [← complexifiedFormSectionEquiv_delBarSection,
        LinearMap.mem_ker.1 (Submodule.mem_inf.1 hh).2, map_zero]
    have hsum' : J.delBar (e ρ) + e' h = (β : SmoothForm I₀ M ℂ (p + (q + 1))) := by
      simpa [e, e'] using congrArg e' hsum
    refine Submodule.mem_sup.2
      ⟨J.delBarType p q ⟨J.typeProjection p q (e ρ), (J.mem_typeForms p q _).2
          (J.isOfType_typeProjection rfl _)⟩, ⟨_, rfl⟩,
        ⟨J.typeProjection p (q + 1) (e' h), (J.mem_typeForms p (q + 1) _).2
          (J.isOfType_typeProjection rfl _)⟩, (J.mem_harmonicTypeForms o hkl _).2 ⟨?_, ?_⟩,
        Subtype.ext ?_⟩
    · exact (J.typeProjection_delBarCodifferential o hkl hJ p q (e' h)).symm.trans
        (by rw [hh₁, map_zero])
    · exact (J.typeProjection_delBar p (q + 1) (e' h)).symm.trans (by rw [hh₂, map_zero])
    · refine Eq.trans ?_ ((congrArg (J.typeProjection p (q + 1)) hsum').trans
        ((J.mem_typeForms p (q + 1) _).1 β.property).typeProjection_self)
      rw [map_add, J.typeProjection_delBar, Submodule.coe_add, coe_delBarType]
  · rintro _ ⟨α, rfl⟩
    refine LinearMap.mem_ker.2 <| Subtype.ext ?_
    rw [coe_delBarType, coe_delBarType]
    exact J.delBar_delBar_eq_zero_of_nijenhuis_eq_zero hN (α : SmoothForm I₀ M ℂ (p + q))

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
      J.harmonicTypeForms o hkl :=
  LinearMap.kerQuotientRangeEquivOfDisjoint
    (J.disjoint_range_delBarType_ker_delBarCodifferential_comp_subtype o hJ hkl)
    (J.ker_delBarType_eq_range_sup_harmonicTypeForms o hJ hN hkl)

/-- The isomorphism `TauCeti.SmoothAlmostComplexStructure.kerDelBarTypeQuotientRangeEquiv` sends the
class of a harmonic form to itself. -/
@[simp]
theorem kerDelBarTypeQuotientRangeEquiv_symm_apply (hkl : p + q + 1 + l = 2 * d)
    (h : J.harmonicTypeForms o hkl) :
    (J.kerDelBarTypeQuotientRangeEquiv o hJ hN hkl).symm h =
      Submodule.Quotient.mk ⟨h, J.harmonicTypeForms_le_ker o hkl h.property⟩ :=
  LinearMap.kerQuotientRangeEquivOfDisjoint_symm_apply _ _ h

/-- **The harmonic representative of a Dolbeault class.** The isomorphism
`TauCeti.SmoothAlmostComplexStructure.kerDelBarTypeQuotientRangeEquiv` sends the class of a
`∂bar`-closed form `f` of type `(p, q + 1)` to a harmonic form differing from `f` by `∂bar` of a
form of type `(p,q)`. -/
theorem sub_kerDelBarTypeQuotientRangeEquiv_mk_mem_range (hkl : p + q + 1 + l = 2 * d)
    (f : LinearMap.ker (J.delBarType (F := ℂ) p (q + 1))) :
    (f : J.typeForms (F := ℂ) p (q + 1)) -
        (J.kerDelBarTypeQuotientRangeEquiv o hJ hN hkl (Submodule.Quotient.mk f) :
          J.typeForms (F := ℂ) p (q + 1)) ∈
      LinearMap.range (J.delBarType (F := ℂ) p q) :=
  LinearMap.sub_kerQuotientRangeEquivOfDisjoint_mk_mem_range _ _ f

omit [T2Space M] [CompactSpace M] in
/-- The harmonic forms of type `(p, q + 1)` are finite-dimensional when the harmonic sections of
`ℂ ⊗ Λ^{p+q+1} T*M` are, as they inject into them. -/
private theorem finiteDimensional_harmonicTypeForms_of_finiteDimensional
    (hkl : p + q + 1 + l = 2 * d)
    [FiniteDimensional ℂ ↥(LinearMap.ker (J.delBarCodifferentialSection o hkl) ⊓
      LinearMap.ker (J.delBarSection (p + q + 1)))] :
    FiniteDimensional ℂ (J.harmonicTypeForms o hkl) := by
  -- The harmonic forms of type `(p, q + 1)` are harmonic sections.
  let f : J.harmonicTypeForms o hkl →ₗ[ℂ]
      ↥(LinearMap.ker (J.delBarCodifferentialSection o hkl) ⊓
        LinearMap.ker (J.delBarSection (p + q + 1))) :=
    ((complexifiedFormSectionEquiv I₀ M (p + q + 1)).symm.toLinearMap ∘ₗ
      (J.typeForms (F := ℂ) p (q + 1)).subtype ∘ₗ (J.harmonicTypeForms o hkl).subtype).codRestrict
      _ fun β ↦ by
        obtain ⟨h₁, h₂⟩ := (J.mem_harmonicTypeForms o hkl _).1 β.property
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
theorem finiteDimensional_harmonicTypeForms (hkl : p + q + 1 + l = 2 * d) :
    FiniteDimensional ℂ (J.harmonicTypeForms o hkl) :=
  have := J.finiteDimensional_ker_delBarCodifferentialSection_inf_ker o hJ hkl
  J.finiteDimensional_harmonicTypeForms_of_finiteDimensional o hkl

end Bidegree

end SmoothAlmostComplexStructure

end TauCeti
