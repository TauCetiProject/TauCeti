/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Index
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.CanonicalOrientation
public import TauCeti.LinearAlgebra.Determinant.ModuleStructure

/-!
# The canonical orientation of `δ₀` read through harmonic forms

Let `(M, g, o)` be a closed oriented Riemannian four-manifold with a compatible almost complex
structure `J`. Taubes's canonical orientation of the Atiyah–Hitchin–Singer operator
`δ₀ = (-d*, √2 d⁺) : Ω¹ → Ω⁰ ⊕ Ω⁺` is the complex orientation of its complex-linear part `δ_ω`,
transported along the segment from `δ_ω` to `δ₀`. It is constructed on the real Sobolev realization
`H^s → H^(s - 1)` of `δ₀` (`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`). This file
carries it to the smooth forms and to the harmonic model, where it is an orientation of
`det (ker δ₀) ⊗ (det (H⁰ ⊕ H⁺))^*`; as `ker δ₀ = H¹`, this is the line that a homology orientation
orients.

* **On smooth forms.** The determinant line of the realization is that of `δ₀` on smooth sections
  (`TauCeti.SeibergWitten.asdDeformationRealSobolevDetLineEquiv`), which is that of `δ₀` on smooth
  forms by the identification of sections with forms
  (`TauCeti.SeibergWitten.asdDeformationSectionDetLineEquiv`, from the commuting square
  `TauCeti.SeibergWitten.deformationHomotopyCoordSection_zero_comp`). Carrying the canonical
  orientation back along both gives the canonical orientation of `δ₀` on smooth sections and on
  smooth forms (`TauCeti.SeibergWitten.asdDeformationSectionCanonicalOrientation`,
  `TauCeti.SeibergWitten.asdDeformationOperatorCanonicalOrientation`). The realization is a
  closed subspace of a Sobolev space, and its determinant line appears with the additive group
  structure of its norm on one side and that of a submodule on the other; the two are compared
  structure by structure (`LinearMap.detLineCongrOfHEq`).
* **The harmonic model.** The harmonic functions and harmonic self-dual two-forms `H⁰ ⊕ H⁺`
  complement the range of `δ₀`
  (`TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_prod_harmonicForms`) and its kernel
  is the space `H¹` of harmonic one-forms
  (`TauCeti.SeibergWitten.ker_asdDeformationOperator_eq_harmonicForms`). Through the complement
  the determinant line of `δ₀` is `det (ker δ₀) ⊗ (det (H⁰ ⊕ H⁺))^*`
  (`LinearMap.detLineEquivOfIsCompl`), and the canonical orientation becomes an orientation of this
  line (`TauCeti.SeibergWitten.canonicalHarmonicOrientation`), in the order `ker δ₀ = H¹`, then
  `H⁰ ⊕ H⁺`. The orientation is not transported along the equality `ker δ₀ = H¹` here.
* **The Seiberg–Witten operator.** The abelian deformation operator `T = (-2 d*, d⁺)` of the
  Seiberg–Witten equations is `δ₀` followed by the positive rescaling `(f, η) ↦ (2 f, η / √2)` of
  the target. Transport along it orients the determinant line of `T`
  (`TauCeti.SeibergWitten.abelianDeformationOperatorCanonicalOrientation`). Read through the
  same harmonic model, which also complements the range of `T`, it is the canonical harmonic
  orientation, up to the identification `ker δ₀ = ker T`
  (`TauCeti.SeibergWitten.asdDeformationKerDetLineEquiv`), since the rescaling acts on `H⁰ ⊕ H⁺`
  with positive determinant
  (`TauCeti.SeibergWitten.map_detLineEquivOfIsCompl_abelianDeformationOperatorCanonicalOrientation`,
  from `TauCeti.SeibergWitten.map_detLineEquivOfIsCompl_map_asdDeformationDetLineEquiv`).

The orientations here depend on the Sobolev index `s` and the chart data of the realization only
through `TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`; the comparison of the
harmonic model with de Rham cohomology is not made here.

## Main definitions

* `TauCeti.SeibergWitten.asdDeformationSectionDetLineEquiv`: the determinant line of `δ₀` on
  smooth forms is that on smooth sections.
* `TauCeti.SeibergWitten.asdDeformationSectionCanonicalOrientation`,
  `TauCeti.SeibergWitten.asdDeformationOperatorCanonicalOrientation`: the canonical orientation of
  `δ₀` on smooth sections and on smooth forms.
* `TauCeti.SeibergWitten.canonicalHarmonicOrientation`: the canonical orientation of
  `det (ker δ₀) ⊗ (det (H⁰ ⊕ H⁺))^*`.
* `TauCeti.SeibergWitten.abelianDeformationOperatorCanonicalOrientation`: the canonical orientation
  of `T = (-2 d*, d⁺)`.

## Main results

* `TauCeti.SeibergWitten.map_detLineEquivOfIsCompl_abelianDeformationOperatorCanonicalOrientation`:
  read through the harmonic complement, the canonical orientation of `T` is the canonical harmonic
  orientation, up to the identification of the kernels of `δ₀` and `T`.

## References

* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the canonical homology orientation from the complex-linear deformation operator.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §7.1.6: orientations of determinant lines through harmonic forms.
-/

public section

noncomputable section

open Bundle LinearMap
open scoped Manifold ContDiff Distributions TensorProduct TauCeti.Complexification

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

namespace SeibergWitten

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))
  (J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M) (hJo : J.IsCompatibleOrientation o)

/-! ### `δ₀` on smooth forms and on smooth sections -/

/-- **`δ₀` on sections and on forms.** Read on the smooth sections of the model `ℝⁿ`, `δ₀` is
`δ₀` on smooth forms conjugated by the identifications of one-forms with sections of `Λ¹ T*M` and
of pairs of a function and a self-dual two-form with sections of `Λ⁰ T*M ⊕ Λ⁺`. -/
theorem deformationHomotopyCoordSection_zero_comp :
    deformationHomotopyCoordSection o J hJo 0 ∘ₗ
        (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ)
          1).toLinearMap =
      (deformationTargetSectionEquiv o).toLinearMap ∘ₗ asdDeformationOperator o := by
  ext a : 1
  simp [deformationHomotopyCoordSection_apply]

/-- **The determinant line of `δ₀` on smooth forms is that on smooth sections**: transport along
the commuting square `TauCeti.SeibergWitten.deformationHomotopyCoordSection_zero_comp`
(`LinearMap.detLineCongr`). -/
def asdDeformationSectionDetLineEquiv :
    (asdDeformationOperator o).detLine ≃ₗ[ℝ] (deformationHomotopyCoordSection o J hJo 0).detLine :=
  LinearMap.detLineCongr _ _ _ (deformationHomotopyCoordSection_zero_comp o J hJo)

/-- Unfolding `asdDeformationSectionDetLineEquiv` as determinant-line transport along the commuting
square `TauCeti.SeibergWitten.deformationHomotopyCoordSection_zero_comp`. -/
theorem asdDeformationSectionDetLineEquiv_def :
    asdDeformationSectionDetLineEquiv o J hJo =
      LinearMap.detLineCongr _ _ _ (deformationHomotopyCoordSection_zero_comp o J hJo) :=
  (rfl)

/-! ### The canonical orientation on smooth forms -/

variable [T2Space M]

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

variable [CompactSpace M]

/-- **The canonical orientation of `δ₀` on smooth sections** (Taubes): the canonical orientation
of the real Sobolev realization `H^s → H^(s - 1)` of `δ₀`
(`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`), carried to the determinant line of
`δ₀` on smooth sections (`TauCeti.SeibergWitten.asdDeformationRealSobolevDetLineEquiv`). The
determinant line of the realization is first read with the module structure of a submodule instead
of the one of its norm (`LinearMap.detLineCongrOfHEq`). -/
def asdDeformationSectionCanonicalOrientation (s : ℝ) :
    Module.Ray ℝ (deformationHomotopyCoordSection o J hJo 0).detLine :=
  (Module.Ray.map (asdDeformationRealSobolevDetLineEquiv o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
      hb' hψ hρψ hφ hχφ s)).symm
    (Module.Ray.map (by exact LinearMap.detLineCongrOfHEq rfl HEq.rfl rfl HEq.rfl HEq.rfl)
      (asdDeformationCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
        hφ hχφ s))

/-- **The canonical orientation of `δ₀` on smooth forms** (Taubes): the canonical orientation of
`δ₀` on smooth sections (`TauCeti.SeibergWitten.asdDeformationSectionCanonicalOrientation`),
carried to smooth forms (`TauCeti.SeibergWitten.asdDeformationSectionDetLineEquiv`). -/
def asdDeformationOperatorCanonicalOrientation (s : ℝ) :
    Module.Ray ℝ (asdDeformationOperator o).detLine :=
  (Module.Ray.map (asdDeformationSectionDetLineEquiv o J hJo)).symm
    (asdDeformationSectionCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
      hφ hχφ s)

/-! ### The harmonic model -/

/-- **Taubes's canonical orientation in the harmonic model**: the canonical orientation of `δ₀` on
smooth forms (`TauCeti.SeibergWitten.asdDeformationOperatorCanonicalOrientation`), read as an
orientation of `det (ker δ₀) ⊗ (det (H⁰ ⊕ H⁺))^*` through the complement `H⁰ ⊕ H⁺` of the range of
`δ₀` formed by the harmonic functions and harmonic self-dual two-forms
(`TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_prod_harmonicForms`,
`LinearMap.detLineEquivOfIsCompl`). The kernel `ker δ₀` is the space `H¹` of harmonic one-forms
(`TauCeti.SeibergWitten.ker_asdDeformationOperator_eq_harmonicForms`); the orientation is not
transported along that equality here. -/
def canonicalHarmonicOrientation (s : ℝ) :
    Module.Ray ℝ (TauCeti.detLine ℝ (ker (asdDeformationOperator o)) ⊗[ℝ]
      Module.Dual ℝ (TauCeti.detLine ℝ
        ((harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)).prod
          ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms o).subtype)))) :=
  Module.Ray.map (detLineEquivOfIsCompl (isCompl_range_asdDeformationOperator_prod_harmonicForms o))
    (asdDeformationOperatorCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
      hφ hχφ s)

/-! ### The Seiberg–Witten deformation operator `T = (-2 d*, d⁺)` -/

/-- **The canonical orientation of `T = (-2 d*, d⁺)`**: the canonical orientation of `δ₀` on smooth
forms (`TauCeti.SeibergWitten.asdDeformationOperatorCanonicalOrientation`), transported along the
positive rescaling `(f, η) ↦ (2 f, η / √2)` of the target that carries `δ₀` to `T`
(`TauCeti.SeibergWitten.asdDeformationDetLineEquiv`). Read through the harmonic functions and
harmonic self-dual two-forms, which also complement the range of `T`, it is the canonical harmonic
orientation up to the identification of the kernels of `δ₀` and `T`
(`TauCeti.SeibergWitten.map_detLineEquivOfIsCompl_abelianDeformationOperatorCanonicalOrientation`).
-/
def abelianDeformationOperatorCanonicalOrientation (s : ℝ) :
    Module.Ray ℝ (abelianDeformationOperator o).detLine :=
  Module.Ray.map (asdDeformationDetLineEquiv o)
    (asdDeformationOperatorCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
      hφ hχφ s)

/-- **The canonical orientation of `T` is the canonical harmonic orientation.** Read through the
harmonic functions and harmonic self-dual two-forms, which also complement the range of
`T = (-2 d*, d⁺)` (`TauCeti.SeibergWitten.isCompl_range_abelianDeformationOperator_iff`), the
canonical orientation of `T` is the canonical harmonic orientation of `δ₀`, carried along the
identification of the kernels of `δ₀` and `T`
(`TauCeti.SeibergWitten.asdDeformationKerDetLineEquiv`): the rescaling from `δ₀` to `T` acts on
`H⁰ ⊕ H⁺` with positive determinant. -/
theorem map_detLineEquivOfIsCompl_abelianDeformationOperatorCanonicalOrientation (s : ℝ) :
    Module.Ray.map (detLineEquivOfIsCompl ((isCompl_range_abelianDeformationOperator_iff o).2
        (isCompl_range_asdDeformationOperator_prod_harmonicForms o)))
        (abelianDeformationOperatorCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
          hb' hψ hρψ hφ hχφ s) =
      Module.Ray.map ((asdDeformationKerDetLineEquiv o).rTensor _)
        (canonicalHarmonicOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ
          hχφ s) :=
  have := finiteDimensional_harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)
  have := finiteDimensional_comap_subtype_selfDualForms_harmonicForms (k := 1) o
  map_detLineEquivOfIsCompl_map_asdDeformationDetLineEquiv o _ _

end SeibergWitten

end TauCeti
