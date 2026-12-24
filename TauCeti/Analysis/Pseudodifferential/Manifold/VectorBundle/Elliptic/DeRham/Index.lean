/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Defs
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.FiniteComplex
public import TauCeti.Geometry.Manifold.DeRham.Basic
import TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative.Complexification
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity

/-!
# The de Rham operator from even to odd forms and its index

Let `M` be an oriented Riemannian manifold modelled on `ℝⁿ`. The complexified de Rham complex
`d_ℂ : Γ(ℂ ⊗ Λʲ T*M) → Γ(ℂ ⊗ Λʲ⁺¹ T*M)` is an elliptic complex with formal adjoint `d*_ℂ`
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Basic`). This file rolls
it up into one operator between the bundles of even and of odd forms,

`d_ℂ + d*_ℂ : Γ(⊕ₖ ℂ ⊗ Λ²ᵏ T*M) → Γ(⊕ₖ ℂ ⊗ Λ²ᵏ⁺¹ T*M)`,

and proves that on a compact `M` it is elliptic and that its index is the Euler characteristic
`∑ⱼ (-1)ʲ dim H^j_dR(M)` of de Rham cohomology. This is the general theory of
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.FiniteComplex`, for which the
exactness of the symbol sequence and the identification of the cohomology of the complex of sections
with de Rham cohomology are available.

The real operator `d + d*` on forms of all degrees, without the splitting into even and odd forms,
is `TauCeti.deRhamOperator`.

## Main definitions

* `TauCeti.evenDeRhamOperator`: the operator `d_ℂ + d*_ℂ` from even to odd forms.
* The scoped instances of `TauCeti.ComplexFormMetric` put on `ℂ ⊗ Λʲ T*M` the Hermitian metric
  complexifying the Gram metric of `j`-forms, for all `j` at once.

## Main results

* `TauCeti.projLinearMap_castSucc_evenDeRhamOperator`,
  `TauCeti.projLinearMap_last_evenDeRhamOperator`: the components of the operator.
* `TauCeti.isSectionClassicalElliptic_evenDeRhamOperator`: it is elliptic of order `1`.
* `TauCeti.index_sectionChartSobolevExtension_evenDeRhamOperator`: its index is
  `∑ⱼ (-1)ʲ dim H^j_dR(M)`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (rolling up an elliptic complex, and the de Rham complex).
-/

public noncomputable section

open Bundle ContMDiffSection MeasureTheory Module
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification InnerProductSpace Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

open DeRhamHodge

/-! ### The complexified codifferential in all degrees -/

variable {m : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

/-- The complexified codifferential `Γ(ℂ ⊗ Λʲ⁺¹ T*M) → Γ(ℂ ⊗ Λʲ T*M)` for all `j`, read as `0` when
`j + 1` exceeds the dimension `m`, where the codifferential is not defined. -/
private def codifferentialOrZero (j : ℕ) :
    Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (j + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (j + 1)]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
      Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)⟯ :=
  if h : j + 1 + (m - (j + 1)) = m then complexifyLinearMap (codifferentialSection o h) else 0

omit [T2Space M] in
/-- Up to the dimension, `codifferentialOrZero` is the complexified codifferential. -/
private theorem codifferentialOrZero_eq {j l : ℕ} (hkl : j + 1 + l = m) :
    codifferentialOrZero o j = complexifyLinearMap (codifferentialSection o hkl) := by
  obtain rfl : l = m - (j + 1) := by lia
  rw [codifferentialOrZero, dite_eq_left hkl]

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] in
/-- `d_ℂ` vanishes from the dimension on. -/
private theorem complexifyLinearMap_mextDerivSection_eq_zero {j : ℕ} (hj : n ≤ j) :
    complexifyLinearMap (mextDerivSection I₀ M j) = 0 := by
  rw [mextDerivSection_eq_zero_of_finrank_le (by simpa using hj), map_zero]

/-- `codifferentialOrZero` is the formal adjoint of `d_ℂ` in every degree. -/
private theorem integral_inner_codifferentialOrZero [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (j : ℕ) :
    letI := (gramMetric (n := n) M j).complexificationNormedAddCommGroup
    letI := (gramMetric (n := n) M j).complexificationInnerProductSpace
    letI := (gramMetric (n := n) M (j + 1)).complexificationNormedAddCommGroup
    letI := (gramMetric (n := n) M (j + 1)).complexificationInnerProductSpace
    ∀ u v, ∫ x, ⟪complexifyLinearMap (mextDerivSection I₀ M j) u x, v x⟫_ℂ
        ∂riemannianVolume I₀ M =
      ∫ x, ⟪u x, codifferentialOrZero o j v x⟫_ℂ ∂riemannianVolume I₀ M := by
  by_cases h : j + 1 + (m - (j + 1)) = m
  · rw [codifferentialOrZero_eq o h]
    exact integral_inner_complexifyLinearMap_mextDerivSection o h
  · have hm : m = n := by simpa using o.card_eq
    rw [complexifyLinearMap_mextDerivSection_eq_zero (by lia), codifferentialOrZero,
      dite_eq_right h]
    intro u v
    let := (gramMetric (n := n) M j).complexificationNormedAddCommGroup
    let := (gramMetric (n := n) M j).complexificationInnerProductSpace
    let := (gramMetric (n := n) M (j + 1)).complexificationNormedAddCommGroup
    let := (gramMetric (n := n) M (j + 1)).complexificationInnerProductSpace
    simp only [LinearMap.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
    exact (integral_congr_ae (.of_forall fun x ↦ (inner_zero_left (v x)).trans
      (inner_zero_right (u x)).symm))

/-! ### The Hermitian metrics of the complexified form bundles -/

namespace ComplexFormMetric

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] in
/-- Smoothness for the real structure of `ℂ ⊗[ℝ] Λʲ T*ₓM` as a tensor product. -/
private theorem contMDiffVectorBundle_tensorProduct (j : ℕ) :
    ContMDiffVectorBundle ∞ (Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ))
      (fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)) I₀ :=
  inferInstance

/-- The norm of a fibre of `ℂ ⊗ Λʲ T*M` for the complexified Gram metric. -/
scoped instance instNormedAddCommGroup (j : ℕ) (x : M) :
    NormedAddCommGroup (ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)) :=
  (gramMetric (n := n) M j).complexificationNormedAddCommGroup x

/-- The Hermitian inner product of a fibre of `ℂ ⊗ Λʲ T*M`, the complexified Gram metric. -/
scoped instance instInnerProductSpace (j : ℕ) (x : M) :
    InnerProductSpace ℂ (ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)) :=
  (gramMetric (n := n) M j).complexificationInnerProductSpace x

/-- The real structure of a fibre of `ℂ ⊗ Λʲ T*M` read off its Hermitian metric, as the elliptic
theory of complex bundles does. It is that of the tensor product `ℂ ⊗[ℝ] Λʲ T*ₓM` definitionally,
but not reducibly. -/
scoped instance instModuleReal (j : ℕ) (x : M) :
    Module ℝ (ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)) :=
  (NormedSpace.complexToReal
    (E := ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x))).toModule

/-- `ℂ ⊗ Λʲ T*M` is a real vector bundle for the real structure read off the Hermitian metric. -/
scoped instance instVectorBundleReal (j : ℕ) :
    VectorBundle ℝ (Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ))
      (fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)) :=
  VectorBundle.restrictScalars ℝ ℂ _ _

/-- `ℂ ⊗ Λʲ T*M` is a smooth real vector bundle for the real structure read off the Hermitian
metric. -/
scoped instance instContMDiffVectorBundle (j : ℕ) :
    ContMDiffVectorBundle ∞ (Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ))
      (fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)) I₀ :=
  contMDiffVectorBundle_tensorProduct j

/-- The norm of `ℂ ⊗ Λʲ T*M` is continuous on the total space. -/
scoped instance instContinuousFiberNorm (j : ℕ) :
    ContinuousFiberNorm (Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ))
      (fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)) :=
  (gramMetric (n := n) M j).continuousFiberNorm_complexification

end ComplexFormMetric

open scoped ComplexFormMetric

/-! ### The de Rham operator -/

/-- The smooth sections of a bundle with normed fibres, with the additive structure and the topology
of the fibres read off their norms, as in `TauCeti.foldedOperator`. -/
private abbrev HermitianSection (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : M → Type*) [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
    [FiberBundle V E] :=
  Cₛ^∞⟮I₀; V, E⟯

variable (M) in
/-- The sections of `ℂ ⊗ Λʲ T*M`, with the fibre structures read off the norm of the Hermitian
metric. -/
private abbrev FormSection (j : ℕ) :=
  HermitianSection (n := n) (M := M) (Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ))
    fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)

variable (n M) in
/-- The complexified exterior derivative, between sections read through the Hermitian metrics. -/
private def hermitianExteriorDerivative (j : ℕ) :
    FormSection (n := n) M j →ₗ[ℂ] FormSection (n := n) M (j + 1) :=
  complexifyLinearMap (mextDerivSection I₀ M j)

/-- The complexified codifferential, between sections read through the Hermitian metrics. -/
private def hermitianCodifferential (j : ℕ) :
    FormSection (n := n) M (j + 1) →ₗ[ℂ] FormSection (n := n) M j :=
  codifferentialOrZero o j

/-- **The de Rham operator** `d_ℂ + d*_ℂ : Γ(⊕ₖ ℂ ⊗ Λ²ᵏ T*M) → Γ(⊕ₖ ℂ ⊗ Λ²ᵏ⁺¹ T*M)` from even to odd
complex forms on an oriented Riemannian manifold modelled on `ℝⁿ`: the folded operator
(`TauCeti.foldedOperator`) of the complexified de Rham complex. The bundles of even and of odd forms
are the orthogonal direct sums over `k ≤ ⌊n/2⌋` of the form bundles with their Hermitian metrics;
these contain all form bundles of `M`, and in even dimension also the zero bundle
`ℂ ⊗ Λⁿ⁺¹ T*M`. Its components are given by `TauCeti.projLinearMap_castSucc_evenDeRhamOperator` and
`TauCeti.projLinearMap_last_evenDeRhamOperator`. -/
def evenDeRhamOperator :
    Cₛ^∞⟮I₀; ∀ k : Fin (n / 2 + 1), Complexification (CoordinateSpace n [⋀^Fin (2 * k)]→L[ℝ] ℝ),
        HermitianPi ℂ fun (k : Fin (n / 2 + 1)) (x : M) ↦
          ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (2 * k)]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
      Cₛ^∞⟮I₀; ∀ k : Fin (n / 2 + 1),
          Complexification (CoordinateSpace n [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ),
        HermitianPi ℂ fun (k : Fin (n / 2 + 1)) (x : M) ↦
          ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (2 * k + 1)]→L[ℝ] Trivial M ℝ x)⟯ :=
  foldedOperator (V := fun j ↦ Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ))
    (E := fun j x ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)) (n / 2)
    (hermitianExteriorDerivative n M) (hermitianCodifferential o)

omit [T2Space M] in
/-- **The component of degree `2k + 1`, below the top one, of the de Rham operator** at an even form
`u = (u₀, u₂, …)` is `d_ℂ u_{2k} + d*_ℂ u_{2k + 2}`. In terms of the dimension `m = 2k + 2 + l`,
this covers every odd degree below the dimension. -/
theorem projLinearMap_castSucc_evenDeRhamOperator (k : Fin (n / 2)) {l : ℕ}
    (hkl : 2 * (k : ℕ) + 1 + 1 + l = m)
    (u : Cₛ^∞⟮I₀; ∀ k : Fin (n / 2 + 1),
        Complexification (CoordinateSpace n [⋀^Fin (2 * k)]→L[ℝ] ℝ),
      HermitianPi ℂ fun (k : Fin (n / 2 + 1)) (x : M) ↦
        ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (2 * k)]→L[ℝ] Trivial M ℝ x)⟯) :
    HermitianPi.projLinearMap (fun (k : Fin (n / 2 + 1)) (x : M) ↦
          ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (2 * k + 1)]→L[ℝ] Trivial M ℝ x))
        (fun k : Fin (n / 2 + 1) ↦ Complexification (CoordinateSpace n [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ))
        I₀ ∞ k.castSucc (evenDeRhamOperator o u) =
      complexifyLinearMap (mextDerivSection I₀ M (2 * k))
          (HermitianPi.projLinearMap (fun (k : Fin (n / 2 + 1)) (x : M) ↦
              ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (2 * k)]→L[ℝ] Trivial M ℝ x))
            (fun k : Fin (n / 2 + 1) ↦ Complexification (CoordinateSpace n [⋀^Fin (2 * k)]→L[ℝ] ℝ))
            I₀ ∞ k.castSucc u) +
        complexifyLinearMap (codifferentialSection o hkl)
          (HermitianPi.projLinearMap (fun (k : Fin (n / 2 + 1)) (x : M) ↦
              ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (2 * k)]→L[ℝ] Trivial M ℝ x))
            (fun k : Fin (n / 2 + 1) ↦ Complexification (CoordinateSpace n [⋀^Fin (2 * k)]→L[ℝ] ℝ))
            I₀ ∞ k.succ u) := by
  rw [evenDeRhamOperator, ← codifferentialOrZero_eq o hkl]
  exact projLinearMap_castSucc_foldedOperator
    (V := fun j ↦ Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ))
    (E := fun j x ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)) (N := n / 2)
    (d := hermitianExteriorDerivative n M) (d' := hermitianCodifferential o) k u

omit [T2Space M] in
/-- **The component of top degree `2⌊n/2⌋ + 1` of the de Rham operator** at an even form
`u = (u₀, u₂, …)` is `d_ℂ u_{2⌊n/2⌋}`. In even dimension it vanishes, as there are no forms of
degree `n + 1`. -/
theorem projLinearMap_last_evenDeRhamOperator
    (u : Cₛ^∞⟮I₀; ∀ k : Fin (n / 2 + 1),
        Complexification (CoordinateSpace n [⋀^Fin (2 * k)]→L[ℝ] ℝ),
      HermitianPi ℂ fun (k : Fin (n / 2 + 1)) (x : M) ↦
        ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (2 * k)]→L[ℝ] Trivial M ℝ x)⟯) :
    HermitianPi.projLinearMap (fun (k : Fin (n / 2 + 1)) (x : M) ↦
          ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (2 * k + 1)]→L[ℝ] Trivial M ℝ x))
        (fun k : Fin (n / 2 + 1) ↦ Complexification (CoordinateSpace n [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ))
        I₀ ∞ (Fin.last (n / 2)) (evenDeRhamOperator o u) =
      complexifyLinearMap (mextDerivSection I₀ M (2 * (n / 2)))
        (HermitianPi.projLinearMap (fun (k : Fin (n / 2 + 1)) (x : M) ↦
            ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (2 * k)]→L[ℝ] Trivial M ℝ x))
          (fun k : Fin (n / 2 + 1) ↦ Complexification (CoordinateSpace n [⋀^Fin (2 * k)]→L[ℝ] ℝ))
          I₀ ∞ (Fin.last (n / 2)) u) := by
  rw [evenDeRhamOperator]
  exact projLinearMap_last_foldedOperator
    (V := fun j ↦ Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ))
    (E := fun j x ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)) (N := n / 2)
    (d := hermitianExteriorDerivative n M) (d' := hermitianCodifferential o) u

/-- `d_ℂ` has order `1`. -/
private theorem hermitianExteriorDerivative_mem (j : ℕ) :
    hermitianExteriorDerivative n M j ∈ sectionClassicalPseudodifferentialOperators 1 :=
  complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M j

omit [T2Space M] in
/-- `d_ℂ ∘ d_ℂ = 0`. -/
private theorem hermitianExteriorDerivative_comp (j : ℕ) :
    hermitianExteriorDerivative n M (j + 1) ∘ₗ hermitianExteriorDerivative n M j = 0 :=
  LinearMap.ext fun s ↦
    complexifyLinearMap_mextDerivSection_complexifyLinearMap_mextDerivSection s

omit [T2Space M] in
/-- `d_ℂ` vanishes from the dimension on. -/
private theorem hermitianExteriorDerivative_eq_zero {j : ℕ} (hj : n ≤ j) :
    hermitianExteriorDerivative n M j = 0 :=
  complexifyLinearMap_mextDerivSection_eq_zero hj

/-- `d*_ℂ` is the formal adjoint of `d_ℂ`. -/
private theorem integral_inner_hermitianExteriorDerivative [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (j : ℕ) (u : FormSection (n := n) M j) (v : FormSection (n := n) M (j + 1)) :
    ∫ x, ⟪hermitianExteriorDerivative n M j u x, v x⟫_ℂ ∂riemannianVolume I₀ M =
      ∫ x, ⟪u x, hermitianCodifferential o j v x⟫_ℂ ∂riemannianVolume I₀ M :=
  integral_inner_codifferentialOrZero o j u v

/-- The symbol sequence of `d_ℂ` is exact. -/
private theorem exact_hermitianExteriorDerivative (j : ℕ) (x : M)
    {ξ : TangentSpace I₀ x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Exact (sectionClassicalPrincipalSymbol 1 (hermitianExteriorDerivative n M j) x ξ)
      (sectionClassicalPrincipalSymbol 1 (hermitianExteriorDerivative n M (j + 1)) x ξ) :=
  exact_sectionClassicalPrincipalSymbol_complexifyLinearMap_mextDerivSection x hξ

/-- The symbol of `d_ℂ` on functions is injective. -/
private theorem injective_hermitianExteriorDerivative_zero (x : M)
    {ξ : TangentSpace I₀ x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Injective
      (sectionClassicalPrincipalSymbol 1 (hermitianExteriorDerivative n M 0) x ξ) :=
  injective_sectionClassicalPrincipalSymbol_complexifyLinearMap_mextDerivSection_zero x hξ

omit [T2Space M] in
/-- The Hermitian metric of `ℂ ⊗ Λʲ T*M` is smooth. -/
private theorem isContMDiffRiemannianBundle_complexForm (j : ℕ) :
    letI := fun x : M ↦ InnerProductSpace.rclikeToReal ℂ
      (ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x))
    IsContMDiffRiemannianBundle I₀ ∞ (Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ))
      (fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)) :=
  (gramMetric M j).isContMDiffRiemannianBundle_rclikeToReal_complexification

omit [T2Space M] in
/-- The kernel of `d_ℂ` on functions has the dimension of `H⁰_dR(M)`. -/
private theorem finrank_ker_hermitianExteriorDerivative_zero :
    finrank ℂ (LinearMap.ker (hermitianExteriorDerivative n M 0)) =
      finrank ℝ (deRhamCohomology I₀ M 0) :=
  finrank_ker_complexifyLinearMap_mextDerivSection_zero_eq_finrank_deRhamCohomology I₀ M

omit [T2Space M] in
/-- The cohomology of `d_ℂ` in degree `j + 1` has the dimension of `H^{j+1}_dR(M)`. -/
private theorem finrank_ker_quotient_range_hermitianExteriorDerivative (j : ℕ) :
    finrank ℂ (LinearMap.ker (hermitianExteriorDerivative n M (j + 1)) ⧸
        (LinearMap.range (hermitianExteriorDerivative n M j)).comap
          (LinearMap.ker (hermitianExteriorDerivative n M (j + 1))).subtype) =
      finrank ℝ (deRhamCohomology I₀ M (j + 1)) :=
  finrank_ker_quotient_range_complexifyLinearMap_mextDerivSection_eq_finrank_deRhamCohomology I₀ M j

omit [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] in
variable (n M) in
/-- The alternating sum of the Betti numbers, extended to the degrees `0, …, 2⌊n/2⌋ + 1` of the
folded complex: the cohomology above the dimension vanishes. -/
private theorem sum_range_neg_one_pow_mul_finrank_deRhamCohomology :
    ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (finrank ℝ (deRhamCohomology I₀ M j) : ℤ) =
      finrank ℝ (deRhamCohomology I₀ M 0) + ∑ j ∈ Finset.range (2 * (n / 2) + 1),
        (-1) ^ (j + 1) * (finrank ℝ (deRhamCohomology I₀ M (j + 1)) : ℤ) := by
  rw [Finset.sum_subset (Finset.range_subset_range.2 (by lia : n + 1 ≤ 2 * (n / 2) + 1 + 1))
    fun j _ hj ↦ ?_, Finset.sum_range_succ', pow_zero, one_mul, add_comm]
  have := subsingleton_deRhamCohomology_of_finrank_lt I₀ M (k := j)
    (by simpa [Nat.lt_succ_iff] using hj)
  rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

omit [T2Space M] in
/-- The Euler characteristic of the complex `d_ℂ` is that of de Rham cohomology. -/
private theorem finrank_add_sum_hermitianExteriorDerivative :
    finrank ℂ (LinearMap.ker (hermitianExteriorDerivative n M 0)) +
        ∑ j ∈ Finset.range (2 * (n / 2) + 1), (-1) ^ (j + 1) *
          (finrank ℂ (LinearMap.ker (hermitianExteriorDerivative n M (j + 1)) ⧸
            (LinearMap.range (hermitianExteriorDerivative n M j)).comap
              (LinearMap.ker (hermitianExteriorDerivative n M (j + 1))).subtype) : ℤ) =
      ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (finrank ℝ (deRhamCohomology I₀ M j) : ℤ) := by
  rw [sum_range_neg_one_pow_mul_finrank_deRhamCohomology,
    finrank_ker_hermitianExteriorDerivative_zero]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [finrank_ker_quotient_range_hermitianExteriorDerivative]

/-! ### Ellipticity and index -/

/-- **The de Rham operator is elliptic.** On a compact oriented Riemannian manifold the operator
`d_ℂ + d*_ℂ : Γ(⊕ₖ ℂ ⊗ Λ²ᵏ T*M) → Γ(⊕ₖ ℂ ⊗ Λ²ᵏ⁺¹ T*M)` is elliptic of order `1`, because the symbol
sequence `ξ ∧ ·` of the de Rham complex is exact at every nonzero covector `ξ`. -/
theorem isSectionClassicalElliptic_evenDeRhamOperator [CompactSpace M] :
    IsSectionClassicalElliptic 1 (evenDeRhamOperator o) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  exact (isSectionClassicalElliptic_foldedOperator_iff
    hasSmoothPositiveDensity_riemannianVolume isContMDiffRiemannianBundle_complexForm
    hermitianExteriorDerivative_mem (integral_inner_hermitianExteriorDerivative o)
    hermitianExteriorDerivative_comp (hermitianExteriorDerivative_eq_zero (by lia))).2
    fun x ξ hξ ↦ ⟨injective_hermitianExteriorDerivative_zero x hξ,
      fun j _ ↦ exact_hermitianExteriorDerivative j x hξ⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization
    (∀ k : Fin (n / 2 + 1), Complexification (CoordinateSpace n [⋀^Fin (2 * k)]→L[ℝ] ℝ))
    (π (∀ k : Fin (n / 2 + 1), Complexification (CoordinateSpace n [⋀^Fin (2 * k)]→L[ℝ] ℝ))
      (HermitianPi ℂ fun (k : Fin (n / 2 + 1)) (x : M) ↦
        ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (2 * k)]→L[ℝ] Trivial M ℝ x)))}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {bV : Module.Basis κ ℂ
    (∀ k : Fin (n / 2 + 1), Complexification (CoordinateSpace n [⋀^Fin (2 * k)]→L[ℝ] ℝ))}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization
    (∀ k : Fin (n / 2 + 1), Complexification (CoordinateSpace n [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ))
    (π (∀ k : Fin (n / 2 + 1), Complexification (CoordinateSpace n [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ))
      (HermitianPi ℂ fun (k : Fin (n / 2 + 1)) (x : M) ↦
        ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (2 * k + 1)]→L[ℝ] Trivial M ℝ x)))}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {bW : Module.Basis κ' ℂ
    (∀ k : Fin (n / 2 + 1), Complexification (CoordinateSpace n [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ))}

/-- **The index of the de Rham operator is the Euler characteristic of de Rham cohomology.** On a
compact oriented Riemannian manifold `M` modelled on `ℝⁿ`, for every real `s` the extension
`H^s → H^{s - 1}` of `d_ℂ + d*_ℂ : Γ(⊕ₖ ℂ ⊗ Λ²ᵏ T*M) → Γ(⊕ₖ ℂ ⊗ Λ²ᵏ⁺¹ T*M)` has index

`∑_{j ≤ n} (-1)ʲ dim H^j_dR(M)`.

In particular the index depends neither on the Riemannian metric nor on the orientation, nor on `s`
and the data `e`, `ψ`, `t`, `ρ`, … defining the Sobolev spaces. -/
theorem index_sectionChartSobolevExtension_evenDeRhamOperator [CompactSpace M]
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ bV he' φ t' χ hχ bW
        (evenDeRhamOperator o) s (s - 1)).index =
      ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (finrank ℝ (deRhamCohomology I₀ M j) : ℤ) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  rw [← finrank_add_sum_hermitianExteriorDerivative]
  exact IsSectionClassicalElliptic.index_sectionChartSobolevExtension_foldedOperator
    (V := fun j ↦ Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ))
    (E := fun j x ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x))
    (N := n / 2) (d := hermitianExteriorDerivative n M) (d' := hermitianCodifferential o)
    (isSectionClassicalElliptic_evenDeRhamOperator o) one_pos
    hasSmoothPositiveDensity_riemannianVolume isContMDiffRiemannianBundle_complexForm
    hermitianExteriorDerivative_mem (integral_inner_hermitianExteriorDerivative o)
    hermitianExteriorDerivative_comp (hermitianExteriorDerivative_eq_zero (by lia))
    hψ hρψ hφ hχφ s

end TauCeti
