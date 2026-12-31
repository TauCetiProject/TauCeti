/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Index
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Orientation
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Real.Realization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Real.Congr

/-!
# The abelian deformation operator on Sobolev spaces

Let `(M, g, o)` be a closed oriented Riemannian four-manifold, modelled on `ℝⁿ`. The abelian
deformation operator `T(a) = (-2 d*a, (da)⁺)` of the Seiberg–Witten equations
(`TauCeti.SeibergWitten.abelianDeformationOperator`, acting on imaginary forms through their real
parts) maps one-forms to pairs of a function and a self-dual two-form. On smooth forms its kernel
and cokernel are known (`TauCeti.SeibergWitten.finrank_ker_abelianDeformationOperator`,
`TauCeti.SeibergWitten.finrank_quotient_range_abelianDeformationOperator`). This file realizes `T`
as a Fredholm operator between real Sobolev spaces, the form in which it enters the analysis of the
Seiberg–Witten equations, and identifies the kernel and the cokernel of the realization with the
harmonic models of `H¹` and of `H⁰ ⊕ H⁺`.

* **The realization.** `T` read on sections, `Γ(Λ¹ T*M) → Γ(Λ⁰ T*M ⊕ Λ⁺)`
  (`TauCeti.SeibergWitten.abelianDeformationSection`), is a first-order elliptic operator
  (`TauCeti.SeibergWitten.isSectionElliptic_abelianDeformationSection`). Its complexification is
  therefore an elliptic classical pseudodifferential operator of order `1`, and its extension to
  Sobolev spaces restricts to the real realization `H^s(M; Λ¹ T*M) → H^(s - 1)(M; Λ⁰ T*M ⊕ Λ⁺)`
  (`TauCeti.SeibergWitten.abelianDeformationRealSobolev`); at the order `s + 1` it is the
  realization `H^(s + 1) → H^s`. It agrees with `T` on smooth sections, is Fredholm
  (`TauCeti.SeibergWitten.isFredholm_abelianDeformationRealSobolev`), and is elliptically regular
  (`TauCeti.SeibergWitten.`
  `exists_toSectionChartRealSobolevSpace_eq_of_abelianDeformationRealSobolev_eq`). Its realizations
  at two Sobolev orders commute with the inclusions
  (`TauCeti.SeibergWitten.abelianDeformationRealSobolev_sectionChartRealSobolevInclusion`), and
  it does not depend on the chart and frame data
  (`TauCeti.SeibergWitten.abelianDeformationRealSobolev_sectionChartRealSobolevSpaceCongr`).
* **Kernel and cokernel.** By elliptic regularity the inclusion of smooth sections identifies the
  harmonic one-forms with the kernel of the realization
  (`TauCeti.SeibergWitten.abelianDeformationRealSobolevKerEquiv`), and the pairs of a harmonic
  function and a harmonic self-dual two-form with its cokernel
  (`TauCeti.SeibergWitten.abelianDeformationRealSobolevCokerEquiv`), for every Sobolev order. So
  the kernel has dimension `b₁`, the cokernel `b₀ + b₂⁺`, and the index is `b₁ - b₀ - b₂⁺`, which
  is `b₁ - 1 - b₂⁺` on a connected manifold
  (`TauCeti.SeibergWitten.index_abelianDeformationRealSobolev_of_connectedSpace`).

## Main definitions

* `TauCeti.SeibergWitten.abelianDeformationRealSobolev`: the real Sobolev realization of `T`.
* `TauCeti.SeibergWitten.abelianDeformationRealSobolevKerEquiv`: harmonic one-forms `≃` its kernel.
* `TauCeti.SeibergWitten.abelianDeformationRealSobolevCokerEquiv`: the harmonic model of
  `H⁰ ⊕ H⁺` `≃` its cokernel.

## Main results

* `TauCeti.SeibergWitten.isSectionClassicalElliptic_complexifyLinearMap_abelianDeformationSection`:
  the complexified `T` is an elliptic classical pseudodifferential operator of order `1`.
* `TauCeti.SeibergWitten.isFredholm_abelianDeformationRealSobolev`: the realization is Fredholm.
* `TauCeti.SeibergWitten.abelianDeformationRealSobolev_sectionChartRealSobolevInclusion`,
  `TauCeti.SeibergWitten.`
  `exists_sectionChartRealSobolevInclusion_eq_of_abelianDeformationRealSobolev_eq`: the
  realizations at two Sobolev orders and the inclusions form regularity squares.
* `TauCeti.SeibergWitten.abelianDeformationRealSobolev_sectionChartRealSobolevSpaceCongr`: the
  realization does not depend on the chart and frame data.
* `TauCeti.SeibergWitten.finrank_ker_abelianDeformationRealSobolev`,
  `TauCeti.SeibergWitten.finrank_quotient_range_abelianDeformationRealSobolev`: its kernel has
  dimension `b₁` and its cokernel dimension `b₀ + b₂⁺`.
* `TauCeti.SeibergWitten.index_abelianDeformationRealSobolev`,
  `TauCeti.SeibergWitten.index_abelianDeformationRealSobolev_of_connectedSpace`: its index is
  `b₁ - b₀ - b₂⁺`, and `b₁ - 1 - b₂⁺` on a connected manifold.

## References

* E. Witten, *Monopoles and four-manifolds*, Math. Res. Lett. 1 (1994), 769–796, §2: the operator
  `T` and its index `b₁ - 1 - b₂⁺`.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press
  (1990), §4.2.1: the cohomology of the abelian deformation complex is `H¹ ⊕ H⁰ ⊕ H⁺`.
-/

public section

noncomputable section

open Bundle LinearMap Module ContMDiffSection
open scoped Manifold ContDiff TensorProduct Distributions TauCeti.Complexification

namespace TauCeti

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

namespace SeibergWitten

section Sobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))

/-! ### The complexified operator in the pseudodifferential calculus -/

/-- **The complexified `T` is a classical pseudodifferential operator of order `1`.** -/
theorem complexifyLinearMap_abelianDeformationSection_mem :
    complexifyLinearMap (abelianDeformationSection o) ∈
      sectionClassicalPseudodifferentialOperators 1 := by
  simpa using complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (abelianDeformationSection_mem_differentialOperators_one o)

/-- **The complexified `T` is elliptic**, as a classical pseudodifferential operator of order
`1`. -/
theorem isSectionClassicalElliptic_complexifyLinearMap_abelianDeformationSection :
    IsSectionClassicalElliptic 1 (complexifyLinearMap (abelianDeformationSection o)) := by
  simpa using (isSectionClassicalElliptic_complexifyLinearMap_iff
    (abelianDeformationSection_mem_differentialOperators_one o)).2
    (isSectionElliptic_abelianDeformationSection o)

/-! ### The realization on real Sobolev spaces -/

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (τ : ι → Trivialization (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)
    (π (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x)))
  [∀ i, MemTrivializationAtlas (τ i)] (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (τ i).complexification.baseSet)
  (b : Module.Basis κ ℂ (Complexification (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)))
  (hb : ∀ k, Complexification.conj _ (b k) = b k)
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (τ' : ι' → Trivialization ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))
    (π ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))
      ((fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
        (fun x ↦ selfDualSubspace o x))))
  [∀ j, MemTrivializationAtlas (τ' j)] (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (τ' j).complexification.baseSet)
  (b' : Module.Basis κ' ℂ (Complexification ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))))
  (hb' : ∀ k, Complexification.conj _ (b' k) = b' k)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)

/-- **The real Sobolev realization of `T`**, `H^s(M; Λ¹ T*M) → H^(s - 1)(M; Λ⁰ T*M ⊕ Λ⁺)`: the
extension of the complexification of `T` to the Sobolev spaces of the complexified bundles,
restricted to the fixed points of conjugation (`TauCeti.sectionChartRealSobolevExtension`). At the
order `s + 1` it is the realization `H^(s + 1) → H^s`. -/
def abelianDeformationRealSobolev (s : ℝ) :
    sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s →L[ℝ]
      sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1) :=
  sectionChartRealSobolevExtension he ψ τ ρ hρ b he' φ τ' χ hχ b' hb hb'
    (complexifyLinearMap_conjEquiv (abelianDeformationSection o))
    (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
      (complexifyLinearMap_abelianDeformationSection_mem o) hψ hρψ (le_refl (s - 1)))

/-- The realization of `T` is the real realization `TauCeti.sectionChartRealSobolevExtension` of the
complexification of `T`, for any proofs `hP` and `hPext` of its two compatibility hypotheses (taken
as binders, so that the statement carries no proof term). -/
theorem abelianDeformationRealSobolev_def (s : ℝ) (hP : _) (hPext : _) :
    abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ s =
      sectionChartRealSobolevExtension he ψ τ ρ hρ b he' φ τ' χ hχ b' hb hb'
        (P := complexifyLinearMap (abelianDeformationSection o)) (s := s) (q := s - 1) hP hPext :=
  (rfl)

/-- The realization of `T` acts as the extension of the complexification of `T`. -/
@[simp]
theorem coe_abelianDeformationRealSobolev_apply (s : ℝ)
    (x : sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s) :
    (abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ s x :
        sectionChartSobolevSpace he' φ (fun j ↦ (τ' j).complexification) χ hχ b' (s - 1)) =
      sectionChartSobolevExtension he ψ (fun i ↦ (τ i).complexification) ρ hρ b
        he' φ (fun j ↦ (τ' j).complexification) χ hχ b'
          (complexifyLinearMap (abelianDeformationSection o)) s (s - 1) x :=
  coe_sectionChartRealSobolevExtension_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x

/-- **The realization of `T` agrees with `T` on smooth sections.** -/
@[simp]
theorem abelianDeformationRealSobolev_toSectionChartRealSobolevSpace (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯) :
    abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ s
        (toSectionChartRealSobolevSpace he ψ τ ρ hρ b hb s u) =
      toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1) (abelianDeformationSection o u) :=
  sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace he ψ τ ρ hρ b hb he' φ τ' χ hχ
    b' hb' (complexifyLinearMap_abelianDeformationSection_mem o) hψ hρψ s u

/-- **The realizations of `T` commute with the inclusions** `H^u ⊆ H^s` and
`H^(u - 1) ⊆ H^(s - 1)` of real Sobolev spaces, for `s ≤ u`. -/
theorem abelianDeformationRealSobolev_sectionChartRealSobolevInclusion {s u : ℝ} (hsu : s ≤ u)
    (x : sectionChartRealSobolevSpace he ψ τ ρ hρ b hb u) :
    abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ s
        (sectionChartRealSobolevInclusion he ψ τ ρ hρ b hb hsu x) =
      sectionChartRealSobolevInclusion he' φ τ' χ hχ b' hb' (by linarith : s - 1 ≤ u - 1)
        (abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ u x) :=
  sectionChartRealSobolevExtension_sectionChartRealSobolevInclusion he ψ τ ρ hρ b hb he' φ τ' χ hχ
    b' hb' (complexifyLinearMap_abelianDeformationSection_mem o) hψ hρψ hsu (by linarith) le_rfl
    le_rfl x

section Congr

variable {ι₂ κ₂ ι₂' κ₂' : Type*} [Fintype ι₂] [Fintype κ₂] [Fintype ι₂'] [Fintype κ₂']
  {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ))
  (τ₂ : ι₂ → Trivialization (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)
    (π (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x)))
  [∀ i, MemTrivializationAtlas (τ₂ i)] (ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (τ₂ i).complexification.baseSet)
  (b₂ : Module.Basis κ₂ ℂ (Complexification (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ)))
  (hb₂ : ∀ k, Complexification.conj _ (b₂ k) = b₂ k)
  {e₂' : ι₂' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ))
  (τ₂' : ι₂' → Trivialization ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))
    (π ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))
      ((fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
        (fun x ↦ selfDualSubspace o x))))
  [∀ j, MemTrivializationAtlas (τ₂' j)] (χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (τ₂' j).complexification.baseSet)
  (b₂' : Module.Basis κ₂' ℂ
    (Complexification ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ))))
  (hb₂' : ∀ k, Complexification.conj _ (b₂' k) = b₂' k)
  (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
  (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1)
  (hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1)
  (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1)

/-- **The realizations of `T` do not depend on the chart and frame data**: the isomorphisms
`H^s ≃ H^s` and `H^(s - 1) ≃ H^(s - 1)` between the real Sobolev spaces of two families of chart
and frame data for `Λ¹ T*M` and for `Λ⁰ T*M ⊕ Λ⁺` (`TauCeti.sectionChartRealSobolevSpaceCongr`)
intertwine the realizations of `T` built from the two families. -/
theorem abelianDeformationRealSobolev_sectionChartRealSobolevSpaceCongr (s : ℝ)
    (x : sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s) :
    abelianDeformationRealSobolev o he₂ ψ₂ τ₂ ρ₂ hρ₂ b₂ hb₂ he₂' φ₂ τ₂' χ₂ hχ₂ b₂' hb₂' hψ₂ hρψ₂ s
        (sectionChartRealSobolevSpaceCongr he ψ τ ρ hρ b hb he₂ ψ₂ τ₂ ρ₂ hρ₂ b₂ hb₂ hψ hρψ hψ₂ hρψ₂
          s x) =
      sectionChartRealSobolevSpaceCongr he' φ τ' χ hχ b' hb' he₂' φ₂ τ₂' χ₂ hχ₂ b₂' hb₂' hφ hχφ hφ₂
        hχφ₂ (s - 1)
        (abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ s x) :=
  sectionChartRealSobolevExtension_sectionChartRealSobolevSpaceCongr he ψ τ ρ hρ b hb he₂ ψ₂ τ₂ ρ₂
    hρ₂ b₂ hb₂ hψ hρψ hψ₂ hρψ₂ he' φ τ' χ hχ b' hb' he₂' φ₂ τ₂' χ₂ hχ₂ b₂' hb₂' hφ hχφ hφ₂ hχφ₂
    (complexifyLinearMap_abelianDeformationSection_mem o) le_rfl x

end Congr

variable [CompactSpace M]

include hφ hχφ in
/-- **The realization of `T` is Fredholm** on a closed manifold, since `T` is elliptic. -/
theorem isFredholm_abelianDeformationRealSobolev (s : ℝ) :
    (abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ s).IsFredholm :=
  isFredholm_sectionChartRealSobolevExtension _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((isSectionClassicalElliptic_complexifyLinearMap_abelianDeformationSection o
      ).isFredholm_sectionChartSobolevExtension
      (complexifyLinearMap_abelianDeformationSection_mem o) hψ hρψ hφ hχφ s)

include hφ hχφ in
/-- **Elliptic regularity for the realization of `T`.** An element of `H^s(M; Λ¹ T*M)` that the
realization of `T` maps to a smooth section `f` of `Λ⁰ T*M ⊕ Λ⁺` is a smooth section `u` with
`T u = f`. -/
theorem exists_toSectionChartRealSobolevSpace_eq_of_abelianDeformationRealSobolev_eq (s : ℝ)
    (x : sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s) (f : DeformationTargetSection o)
    (h : abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ s x =
      toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1) f) :
    ∃ u, toSectionChartRealSobolevSpace he ψ τ ρ hρ b hb s u = x ∧
      abelianDeformationSection o u = f :=
  (isSectionClassicalElliptic_complexifyLinearMap_abelianDeformationSection o
    ).exists_toSectionChartRealSobolevSpace_eq he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
    (complexifyLinearMap_abelianDeformationSection_mem o) hψ hρψ hφ hχφ h

include hφ hχφ in
/-- **Elliptic regularity for the realizations of `T` on the Sobolev scale.** For `s ≤ u`, an
element of `H^s(M; Λ¹ T*M)` that the realization of `T` maps into
`H^(u - 1)(M; Λ⁰ T*M ⊕ Λ⁺) ⊆ H^(s - 1)(M; Λ⁰ T*M ⊕ Λ⁺)` lies in `H^u(M; Λ¹ T*M)`. -/
theorem exists_sectionChartRealSobolevInclusion_eq_of_abelianDeformationRealSobolev_eq
    {s u : ℝ} (hsu : s ≤ u) (x : sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s)
    (y : sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (u - 1))
    (h : abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ s x =
      sectionChartRealSobolevInclusion he' φ τ' χ hχ b' hb' (by linarith : s - 1 ≤ u - 1) y) :
    ∃ x', sectionChartRealSobolevInclusion he ψ τ ρ hρ b hb hsu x' = x :=
  (isSectionClassicalElliptic_complexifyLinearMap_abelianDeformationSection o
    ).exists_sectionChartRealSobolevInclusion_eq he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
    (complexifyLinearMap_abelianDeformationSection_mem o) hψ hρψ hφ hχφ hsu x y h

include hφ hχφ in
/-- **The kernel of the realization of `T` is the space of harmonic one-forms.** On a closed
oriented Riemannian four-manifold, the inclusion of smooth sections identifies the closed and
coclosed one-forms with the kernel of the realization
`H^s(M; Λ¹ T*M) → H^(s - 1)(M; Λ⁰ T*M ⊕ Λ⁺)` of `T`, for every Sobolev order `s`. -/
def abelianDeformationRealSobolevKerEquiv (s : ℝ) :
    harmonicForms o (show 0 + 1 + 3 = 2 + 2 from rfl) ≃ₗ[ℝ]
      ker (abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ s :
        sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s →ₗ[ℝ]
          sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1)) :=
  (LinearEquiv.ofSubmodules
      (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) 1) _
      (ker (abelianDeformationSection o)) (by
        rw [abelianDeformationSection_def, ker_deformationOperatorSection,
          ker_abelianDeformationOperator_eq_ker_asdDeformationOperator,
          ker_asdDeformationOperator_eq_harmonicForms])).trans
    ((isSectionClassicalElliptic_complexifyLinearMap_abelianDeformationSection o
      ).sectionChartRealSobolevKerEquiv he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
      (complexifyLinearMap_abelianDeformationSection_mem o) hψ hρψ hφ hχφ s)

/-- `TauCeti.SeibergWitten.abelianDeformationRealSobolevKerEquiv` sends a harmonic one-form to its
section, as an element of `H^s(M; Λ¹ T*M)`. -/
@[simp]
theorem coe_abelianDeformationRealSobolevKerEquiv_apply (s : ℝ)
    (a : harmonicForms o (show 0 + 1 + 3 = 2 + 2 from rfl)) :
    (abelianDeformationRealSobolevKerEquiv o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s
        a : sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s) =
      toSectionChartRealSobolevSpace he ψ τ ρ hρ b hb s
        (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) 1 a) :=
  -- The equivalence is the composite of the transport of forms to sections and of the inclusion
  -- of the smooth kernel, so this is the characteristic lemma of the latter.
  (isSectionClassicalElliptic_complexifyLinearMap_abelianDeformationSection o
    ).coe_sectionChartRealSobolevKerEquiv_apply he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
    (complexifyLinearMap_abelianDeformationSection_mem o) hψ hρψ hφ hχφ s _

include hφ hχφ in
/-- **The kernel of the realization of `T` has dimension `b₁`.** -/
theorem finrank_ker_abelianDeformationRealSobolev (s : ℝ) :
    finrank ℝ (ker (abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ s :
        sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s →ₗ[ℝ]
          sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1))) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) :=
  (abelianDeformationRealSobolevKerEquiv o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ
    s).symm.finrank_eq.trans (harmonicFormsEquivDeRhamCohomology o _).finrank_eq

include hφ hχφ in
/-- **The cokernel of the realization of `T` is the harmonic model of `H⁰ ⊕ H⁺`.** On a closed
oriented Riemannian four-manifold, the inclusion of smooth sections identifies the pairs of a
harmonic function and a harmonic self-dual two-form with the cokernel of the realization
`H^s(M; Λ¹ T*M) → H^(s - 1)(M; Λ⁰ T*M ⊕ Λ⁺)` of `T`, for every Sobolev order `s`: they span a
complement of its range. -/
def abelianDeformationRealSobolevCokerEquiv (s : ℝ) :
    (harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)).prod
        ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) ≃ₗ[ℝ]
      sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1) ⧸
        range (abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ s :
          sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s →ₗ[ℝ]
            sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1)) :=
  ((Submodule.quotientEquivOfIsCompl _ _ ((isCompl_range_abelianDeformationOperator_iff o).2
      (isCompl_range_asdDeformationOperator_prod_harmonicForms o))).symm.trans
    (Submodule.Quotient.equiv _ (range (abelianDeformationSection o))
      (deformationTargetSectionEquiv o)
      (by rw [abelianDeformationSection_def, range_deformationOperatorSection]))).trans
    ((isSectionClassicalElliptic_complexifyLinearMap_abelianDeformationSection o
      ).sectionChartRealSobolevCokerEquiv he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
      (complexifyLinearMap_abelianDeformationSection_mem o) hψ hρψ hφ hχφ s)

/-- `TauCeti.SeibergWitten.abelianDeformationRealSobolevCokerEquiv` sends a pair of a harmonic
function and a harmonic self-dual two-form to the class of its section in
`H^(s - 1)(M; Λ⁰ T*M ⊕ Λ⁺)`. -/
@[simp]
theorem abelianDeformationRealSobolevCokerEquiv_apply (s : ℝ)
    (p : (harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)).prod
        ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype)) :
    abelianDeformationRealSobolevCokerEquiv o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ
        s p =
      Submodule.Quotient.mk (toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1)
        (deformationTargetSectionEquiv o p)) := by
  have hc := (isCompl_range_abelianDeformationOperator_iff o).2
    (isCompl_range_asdDeformationOperator_prod_harmonicForms o)
  have hr : (range (abelianDeformationOperator o)).map
      (deformationTargetSectionEquiv o).toLinearMap = range (abelianDeformationSection o) := by
    rw [abelianDeformationSection_def, range_deformationOperatorSection]
  -- On smooth sections, `p` goes to its class modulo the range of `T`, then to the class of its
  -- section.
  have h : Submodule.Quotient.equiv _ _ (deformationTargetSectionEquiv o) hr
      ((Submodule.quotientEquivOfIsCompl _ _ hc).symm p) =
        Submodule.Quotient.mk (deformationTargetSectionEquiv o p) := by
    rw [(LinearEquiv.symm_apply_eq _).2 (Submodule.quotientEquivOfIsCompl_apply_mk_right hc p).symm,
      Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]
  -- The equivalence is the composite of this step with the inclusion of the smooth cokernel.
  exact (congrArg _ h).trans
    ((isSectionClassicalElliptic_complexifyLinearMap_abelianDeformationSection o
      ).sectionChartRealSobolevCokerEquiv_mk he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
      (complexifyLinearMap_abelianDeformationSection_mem o) hψ hρψ hφ hχφ s _)

include hφ hχφ in
/-- **The cokernel of the realization of `T` has dimension `b₀ + b₂⁺`.** -/
theorem finrank_quotient_range_abelianDeformationRealSobolev (s : ℝ) :
    finrank ℝ (sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1) ⧸
        range (abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ s :
          sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s →ₗ[ℝ]
            sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1))) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) +
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  have := finiteDimensional_harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)
  have : FiniteDimensional ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
      (SmoothForm.selfDualForms o).subtype) :=
    finiteDimensional_comap_subtype_selfDualForms_harmonicForms (k := 1) o
  rw [← (abelianDeformationRealSobolevCokerEquiv o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ
      hχφ s).finrank_eq, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod,
    (harmonicFormsEquivDeRhamCohomology o _).finrank_eq]

include hφ hχφ in
/-- **The index of the realization of `T` is `b₁ - b₀ - b₂⁺`**, for every Sobolev order: it is the
index of `T` on smooth forms. -/
theorem index_abelianDeformationRealSobolev (s : ℝ) :
    (abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ s :
        sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s →ₗ[ℝ]
          sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1)).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) -
        finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) -
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) :=
  ((isSectionClassicalElliptic_complexifyLinearMap_abelianDeformationSection o
      ).index_sectionChartRealSobolevExtension_eq_index he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
      (complexifyLinearMap_abelianDeformationSection_mem o) hψ hρψ hφ hχφ s).trans <| by
    rw [index_abelianDeformationSection, index_abelianDeformationOperator]

include hφ hχφ in
/-- **The index of the realization of `T` on a connected manifold is `b₁ - 1 - b₂⁺`.** -/
theorem index_abelianDeformationRealSobolev_of_connectedSpace [ConnectedSpace M] (s : ℝ) :
    (abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ s :
        sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s →ₗ[ℝ]
          sectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1)).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) - 1 -
        finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  rw [index_abelianDeformationRealSobolev o he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ,
    finrank_deRhamCohomology_zero, Nat.cast_one]

end Sobolev

end SeibergWitten

end TauCeti
