/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.DetLine
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.CanonicalOrientation

/-!
# Taubes's canonical homology orientation

Let `(M, g, o)` be a closed oriented Riemannian four-manifold with a compatible almost complex
structure `J`. Taubes orients the determinant line of the Atiyah–Hitchin–Singer operator
`δ₀ = (-d*, √2 d⁺) : Ω¹ → Ω⁰ ⊕ Ω⁺` by transporting the complex orientation of its complex-linear
part `δ_ω` along the straight path of Fredholm operators from `δ_ω` to `δ₀`
(`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`, on the real Sobolev realization
`H^s → H^(s - 1)` of `δ₀`). This file reads that orientation in de Rham cohomology: it is an
orientation of

`det H¹(M) ⊗ (det (H⁰(M) × H⁺))^*`,

in the target order `H¹`, then `H⁰ ⊕ H⁺`, where `H⁺` is the space of harmonic self-dual two-forms
(`TauCeti.SeibergWitten.canonicalHomologyOrientation`, written `h_can` below). The orientation is
built from a Sobolev index `s` and from the chart, trivialization, basis and cutoff data of the
Sobolev spaces on which the canonical orientation lives. It does not depend on `s`
(`TauCeti.SeibergWitten.canonicalHomologyOrientation_eq`). Its independence of the other choices,
on which its identification with Taubes's canonical homology orientation `h_can` rests, is not
proved here.

The reading is the composite of three identifications of determinant lines.

* **Sobolev spaces to smooth sections.** By elliptic regularity the inclusions of smooth sections
  into `H^s(M; Λ¹ T*M)` and `H^(s - 1)(M; Λ⁰ T*M ⊕ Λ⁺)` form a regularity square with `δ₀` on
  smooth sections and its realization, which identifies their determinant lines. Through it the
  canonical orientation is an orientation of the determinant line of `δ₀` on smooth sections
  (`TauCeti.SeibergWitten.asdDeformationSmoothOrientation`), characterized by the generic
  `TauCeti.IsComplexLinearMap.eq_canonicalDetLineOrientationOfRegularity_iff`.
* **Smooth sections to smooth forms.** Smooth sections are smooth forms, and `δ₀` on sections is
  `δ₀` on forms (`TauCeti.SeibergWitten.asdDeformationCoordSectionDetLineEquiv`).
* **Smooth forms to de Rham cohomology.** The Hodge decomposition identifies the kernel of `δ₀`
  with `H¹(M)` and a complement of its range with `H⁰(M) × H⁺`
  (`TauCeti.SeibergWitten.asdDeformationDeRhamDetLineEquiv`).

The first two carry the canonical orientation to an orientation of the determinant line of `δ₀` on
smooth forms (`TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation`), and `h_can` is its
image under the third. The Seiberg–Witten deformation operator `T = (-2 d*, d⁺)` is `δ₀` followed by
the positive rescaling `(f, η) ↦ (2 f, η / √2)` of its target, and the canonical orientation
transported to the determinant line of `T` gives the same orientation `h_can` of
`det H¹(M) ⊗ (det (H⁰(M) × H⁺))^*`
(`TauCeti.SeibergWitten.canonicalHomologyOrientation_eq_map_abelianDeformationDeRhamDetLineEquiv`):
the normalization of the deformation operator does not affect `h_can`.

**Independence of the Sobolev index.** For `s ≤ u` the inclusions `H^u ⊆ H^s` and
`H^(u - 1) ⊆ H^(s - 1)` of real Sobolev spaces commute with the realizations of the whole path
`δ_t` (`TauCeti.SeibergWitten.deformationHomotopyRealSobolev_sectionChartRealSobolevInclusion`),
intertwine the almost complex structures of `J₁` and `J′`, are injective with dense range, and have
the regularity property along the segment of realizations from `δ_ω` to `δ₀`, which is the segment
of realizations of `δ_t` (`TauCeti.SeibergWitten.deformationHomotopyRealSobolev_add_smul_sub`), by
elliptic regularity on the Sobolev scale
(`TauCeti.SeibergWitten.`
`exists_sectionChartRealSobolevInclusion_eq_of_deformationHomotopyRealSobolev_eq`). By
`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity_eq_of_comp` they carry the
canonical orientation at the index `u` to that at the index `s`, so the canonical orientation of
`δ₀` on smooth sections is the same for all indices
(`TauCeti.SeibergWitten.asdDeformationSmoothOrientation_eq`), and so is `h_can`.

## Main definitions

* `TauCeti.SeibergWitten.asdDeformationSmoothOrientation`: the canonical orientation of `δ₀` on
  smooth sections, read through the regularity square of the realization
  (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity`).
* `TauCeti.SeibergWitten.asdDeformationCoordSectionDetLineEquiv`: the determinant line of `δ₀` on
  smooth forms is that of `δ₀` on smooth sections.
* `TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation`: the canonical orientation of the
  determinant line of `δ₀` on smooth forms.
* `TauCeti.SeibergWitten.canonicalHomologyOrientation`: the canonical homology orientation, for a
  given Sobolev index and chart data (independent of the index by
  `TauCeti.SeibergWitten.canonicalHomologyOrientation_eq`).

## Main results

* `TauCeti.SeibergWitten.asdDeformationSmoothOrientation_def`: the canonical orientation on smooth
  sections unfolds to that of the realization, read through the regularity square.
* `TauCeti.SeibergWitten.asdDeformationSmoothOrientation_eq`,
  `TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation_eq`,
  `TauCeti.SeibergWitten.canonicalHomologyOrientation_eq`: the canonical orientations of `δ₀` on
  smooth sections and on smooth forms, and `h_can`, do not depend on the Sobolev index.
* `TauCeti.SeibergWitten.canonicalHomologyOrientation_eq_rayOfNeZero`: `h_can` is the ray of the
  image of any vector of the canonical orientation.
* `TauCeti.SeibergWitten.canonicalHomologyOrientation_eq_map_abelianDeformationDeRhamDetLineEquiv`:
  `h_can` read through the determinant line of `T`.

## References

* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 and §7.1.6: the cohomology of the deformation complex and orientations of its
  determinant line through harmonic forms.
-/

public section

noncomputable section

open Bundle Module exteriorPower ContMDiffSection
open scoped Manifold ContDiff TensorProduct Distributions TauCeti.Complexification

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
  [T2Space M] [CompactSpace M]

/-- The harmonic self-dual two-forms `H⁺` of a closed oriented Riemannian four-manifold. -/
local notation "H⁺" => Submodule.comap (Submodule.subtype (SmoothForm.selfDualForms o))
  (harmonicForms (k := 2) (l := 2) o rfl)

/-- The smooth sections of `Λ¹ T*M` of a manifold modelled on `ℝⁿ`. -/
local notation "Γ¹" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
  fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯

/-- The smooth sections of `Λ⁰ T*M ⊕ Λ⁺` of a manifold modelled on `ℝⁿ`. -/
local notation "Γ⁰⁺" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n);
  (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ),
  (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
    (fun x ↦ selfDualSubspace o x)⟯

omit [T2Space M] [CompactSpace M] in
/-- **`δ₀` on smooth sections is `δ₀` on smooth forms**: the identifications of smooth forms with
smooth sections of `Λ¹ T*M` and of `Λ⁰ T*M ⊕ Λ⁺` conjugate `δ₀` on forms to `δ_t` at `t = 0` on
the section spaces of the model `ℝⁿ` (`TauCeti.SeibergWitten.deformationHomotopyCoordSection`). -/
theorem deformationHomotopyCoordSection_zero_comp_toContMDiffSectionEquiv :
    deformationHomotopyCoordSection o J hJo 0 ∘ₗ
        (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) 1 :
          SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1 ≃ₗ[ℝ] Γ¹).toLinearMap =
      (deformationTargetSectionEquiv o :
          (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 × SmoothForm.selfDualForms o) ≃ₗ[ℝ]
            Γ⁰⁺).toLinearMap ∘ₗ
        asdDeformationOperator o :=
  LinearMap.ext fun a ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      deformationHomotopyCoordSection_apply, deformationHomotopySection_zero,
      asdDeformationSection_apply, SmoothBundleForm.toContMDiffSectionEquiv_apply,
      SmoothBundleForm.ofContMDiffSection_toContMDiffSection]

omit [T2Space M] [CompactSpace M] in
/-- **The determinant line of `δ₀` on smooth forms is that of `δ₀` on smooth sections**: the
identifications of smooth forms with smooth sections of `Λ¹ T*M` and of `Λ⁰ T*M ⊕ Λ⁺` conjugate
`δ₀` on forms to `δ_t` at `t = 0` on the section spaces of the model `ℝⁿ`
(`TauCeti.SeibergWitten.deformationHomotopyCoordSection_zero_comp_toContMDiffSectionEquiv`), so
they identify the determinant lines (`LinearMap.detLineCongr`). -/
def asdDeformationCoordSectionDetLineEquiv :
    (asdDeformationOperator o).detLine ≃ₗ[ℝ] (deformationHomotopyCoordSection o J hJo 0).detLine :=
  (asdDeformationOperator o).detLineCongr
    (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) 1 :
      SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1 ≃ₗ[ℝ] Γ¹)
    (deformationTargetSectionEquiv o :
      (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 × SmoothForm.selfDualForms o) ≃ₗ[ℝ] Γ⁰⁺)
    (deformationHomotopyCoordSection_zero_comp_toContMDiffSectionEquiv o J hJo)

omit [T2Space M] [CompactSpace M] in
/-- `TauCeti.SeibergWitten.asdDeformationCoordSectionDetLineEquiv` is the transport of determinant
lines along the identifications of smooth forms with smooth sections. -/
theorem asdDeformationCoordSectionDetLineEquiv_def :
    @Eq ((asdDeformationOperator o).detLine ≃ₗ[ℝ]
        (deformationHomotopyCoordSection o J hJo 0).detLine)
      (asdDeformationCoordSectionDetLineEquiv o J hJo)
      ((asdDeformationOperator o).detLineCongr
        (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) 1 :
          SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 1 ≃ₗ[ℝ] Γ¹)
        (deformationTargetSectionEquiv o :
          (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 × SmoothForm.selfDualForms o) ≃ₗ[ℝ] Γ⁰⁺)
        (deformationHomotopyCoordSection_zero_comp_toContMDiffSectionEquiv o J hJo)) :=
  (rfl)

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

/-! ### The canonical orientation on smooth sections through the regularity square -/

/-- **The canonical orientation of `δ₀` on smooth sections, read through the regularity square**:
the canonical orientation of the real Sobolev realization `H^s → H^(s - 1)` of `δ₀`
(`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`), read on the determinant line
`det (ker δ₀) ⊗ (det (Γ(Λ⁰ ⊕ Λ⁺) ⧸ δ₀ Γ(Λ¹)))^*` of `δ₀` acting on smooth sections through the
inclusions of smooth sections into the Sobolev spaces
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity`). After unfolding by
`TauCeti.SeibergWitten.asdDeformationSmoothOrientation_def`, it is the unique orientation that the
identification of the square carries to the canonical orientation of the realization
(`TauCeti.IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientationOfRegularity`,
`TauCeti.IsComplexLinearMap.eq_canonicalDetLineOrientationOfRegularity_iff`). It does not depend
on the Sobolev index (`TauCeti.SeibergWitten.asdDeformationSmoothOrientation_eq`). A specialized
statement naming `TauCeti.SeibergWitten.asdDeformationCanonicalOrientation` exceeds the heartbeat
limit, because the synthesized module structures of the Sobolev spaces differ from the
normed-space ones in its type. -/
def asdDeformationSmoothOrientation (s : ℝ) :
    Module.Ray ℝ (deformationHomotopyCoordSection o J hJo 0).detLine :=
  (isComplexLinearMap_deformationHomotopyRealSobolev_one o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
      hb' hψ hρψ hφ hχφ s).canonicalDetLineOrientationOfRegularity
    (isFredholm_deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
      hφ hχφ 1 s)
    (isCompactOperator_deformationHomotopyRealSobolev_sub o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
      hb' hψ hρψ 1 0 s)
    (deformationHomotopyRealSobolev_toSectionChartRealSobolevSpace o J hJo he ψ τ ρ hρ b hb he' φ
      τ' χ hχ b' hb' hψ hρψ 0 s)
    (toSectionChartRealSobolevSpace_injective he ψ τ ρ hρ b hb hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he' φ τ' χ hχ b' hb' hφ hχφ (s - 1))
    (denseRange_toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1))
    (exists_toSectionChartRealSobolevSpace_eq_of_deformationHomotopyRealSobolev_eq o J hJo he ψ τ ρ
      hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ 0 s)

/-- `TauCeti.SeibergWitten.asdDeformationSmoothOrientation` unfolds to the canonical orientation
of the realization of `δ₀` read through the regularity square of `δ₀` on smooth sections
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity`). -/
theorem asdDeformationSmoothOrientation_def (s : ℝ) :
    asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      (isComplexLinearMap_deformationHomotopyRealSobolev_one o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ
          b' hb' hψ hρψ hφ hχφ s).canonicalDetLineOrientationOfRegularity
        (isFredholm_deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ
          hρψ hφ hχφ 1 s)
        (isCompactOperator_deformationHomotopyRealSobolev_sub o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ
          b' hb' hψ hρψ 1 0 s)
        (deformationHomotopyRealSobolev_toSectionChartRealSobolevSpace o J hJo he ψ τ ρ hρ b hb he'
          φ τ' χ hχ b' hb' hψ hρψ 0 s)
        (toSectionChartRealSobolevSpace_injective he ψ τ ρ hρ b hb hψ hρψ s)
        (toSectionChartRealSobolevSpace_injective he' φ τ' χ hχ b' hb' hφ hχφ (s - 1))
        (denseRange_toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1))
        (exists_toSectionChartRealSobolevSpace_eq_of_deformationHomotopyRealSobolev_eq o J hJo he ψ
          τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ 0 s) :=
  (rfl)

/-- **The canonical orientation of `δ₀` on smooth sections does not depend on the Sobolev index**,
for indices `s ≤ u`: the inclusions `H^u ⊆ H^s` and `H^(u - 1) ⊆ H^(s - 1)` of real Sobolev spaces
commute with the realizations of the whole path `δ_t`, intertwine the almost complex structures of
`J₁` and `J′` and have the regularity property along the path, so they carry the canonical
orientation at the index `u` to the one at the index `s`
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity_eq_of_comp`). -/
private theorem asdDeformationSmoothOrientation_eq_of_le {s u : ℝ} (hsu : s ≤ u) :
    asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ
        u := by
  have hsu' : s - 1 ≤ u - 1 := by linarith
  -- The canonical orientations at the two indices agree when read through the composite of the
  -- square between the indices with the square of the index `u`.
  have key := (isComplexLinearMap_deformationHomotopyRealSobolev_one o J hJo he ψ τ ρ hρ b hb he' φ
      τ' χ hχ b' hb' hψ hρψ hφ hχφ s).canonicalDetLineOrientationOfRegularity_eq_of_comp
    (T' := deformationHomotopyCoordSection o J hJo 0)
    (i₂₁ := sectionChartRealSobolevInclusion he ψ τ ρ hρ b hb hsu)
    (j₂₁ := sectionChartRealSobolevInclusion he' φ τ' χ hχ b' hb' hsu')
    (i₂ := toSectionChartRealSobolevSpace he ψ τ ρ hρ b hb u)
    (j₂ := toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (u - 1))
    (isFredholm_deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
      hφ hχφ 1 s)
    (isCompactOperator_deformationHomotopyRealSobolev_sub o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
      hb' hψ hρψ 1 0 s)
    (isComplexLinearMap_deformationHomotopyRealSobolev_one o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ
      b' hb' hψ hρψ hφ hχφ u)
    (isFredholm_deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
      hφ hχφ 1 u)
    (isCompactOperator_deformationHomotopyRealSobolev_sub o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
      hb' hψ hρψ 1 0 u)
    (deformationHomotopyRealSobolev_sectionChartRealSobolevInclusion o J hJo he ψ τ ρ hρ b hb he' φ
      τ' χ hχ b' hb' hψ hρψ 1 hsu)
    (deformationHomotopyRealSobolev_sectionChartRealSobolevInclusion o J hJo he ψ τ ρ hρ b hb he' φ
      τ' χ hχ b' hb' hψ hρψ 0 hsu)
    (sectionChartRealSobolevInclusion_injective he ψ τ ρ hρ b hb hsu)
    (sectionChartRealSobolevInclusion_injective he' φ τ' χ hχ b' hb' hsu')
    (denseRange_sectionChartRealSobolevInclusion he' φ τ' χ hχ b' hb' hsu')
    -- Along the segment from `δ_ω` to `δ₀` the inclusions have the regularity property.
    (fun t _ ↦
      exists_sectionChartRealSobolevInclusion_eq_of_deformationHomotopyRealSobolev_add_smul_sub_eq o
        J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ 1 0 t hsu)
    (fun x ↦ (sectionChartRealSobolevComplexStructure_sectionChartRealSobolevInclusion he ψ τ ρ hρ
      b hb _ _ hψ hρψ hsu x).symm)
    (fun y ↦ (sectionChartRealSobolevComplexStructure_sectionChartRealSobolevInclusion he' φ τ' χ
      hχ b' hb' _ _ hφ hχφ hsu' y).symm)
    (deformationHomotopyRealSobolev_toSectionChartRealSobolevSpace o J hJo he ψ τ ρ hρ b hb he' φ
      τ' χ hχ b' hb' hψ hρψ 0 u)
    (toSectionChartRealSobolevSpace_injective he ψ τ ρ hρ b hb hψ hρψ u)
    (toSectionChartRealSobolevSpace_injective he' φ τ' χ hχ b' hb' hφ hχφ (u - 1))
    (denseRange_toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (u - 1))
    (exists_toSectionChartRealSobolevSpace_eq_of_deformationHomotopyRealSobolev_eq o J hJo he ψ τ ρ
      hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ 0 u)
    -- The smooth sections, included at the index `u - 1` and then into the index `s - 1`, are the
    -- smooth sections included at the index `s - 1`, which are dense.
    ((denseRange_toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1)).mono <| by
      rintro _ ⟨y, rfl⟩
      exact ⟨y, sectionChartRealSobolevInclusion_toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb'
        hsu' y⟩)
  -- The composite square into the index `s` is the square of the index `s`.
  exact (asdDeformationSmoothOrientation_def o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
    hφ hχφ s).trans <| (IsComplexLinearMap.canonicalDetLineOrientationOfRegularity_congr
      (LinearMap.ext fun x ↦ (sectionChartRealSobolevInclusion_toSectionChartRealSobolevSpace he ψ τ
        ρ hρ b hb hsu x).symm)
      (LinearMap.ext fun y ↦ (sectionChartRealSobolevInclusion_toSectionChartRealSobolevSpace he' φ
        τ' χ hχ b' hb' hsu' y).symm) ..).trans <|
    key.trans (asdDeformationSmoothOrientation_def o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ
      hρψ hφ hχφ u).symm

/-- **The canonical orientation of `δ₀` on smooth sections does not depend on the Sobolev index**
at which the complex orientation of `δ_ω` is transported to `δ₀`. -/
theorem asdDeformationSmoothOrientation_eq (s u : ℝ) :
    asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ
        u := by
  rcases le_total s u with hsu | hus
  · exact asdDeformationSmoothOrientation_eq_of_le o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ
      hρψ hφ hχφ hsu
  · exact (asdDeformationSmoothOrientation_eq_of_le o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
      hψ hρψ hφ hχφ hus).symm

/-! ### The canonical orientation on smooth forms and `h_can` -/

/-- **The canonical orientation of `δ₀` on smooth forms**: the canonical orientation of the
determinant line of the real Sobolev realization `H^s → H^(s - 1)` of `δ₀`
(`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`), read on the determinant line of `δ₀`
on smooth sections through the regularity square of elliptic regularity
(`TauCeti.SeibergWitten.asdDeformationSmoothOrientation`) and carried to that of `δ₀` on smooth
forms (`TauCeti.SeibergWitten.asdDeformationCoordSectionDetLineEquiv`). It does not depend on the
Sobolev index `s` (`TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation_eq`); its
independence of the chart, trivialization, basis and cutoff data of the Sobolev spaces, which makes
it Taubes's canonical orientation of `δ₀`, is not proved here. -/
def asdDeformationFormCanonicalOrientation (s : ℝ) :
    Module.Ray ℝ (asdDeformationOperator o).detLine :=
  Module.Ray.map (asdDeformationCoordSectionDetLineEquiv o J hJo).symm
    (asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s)

/-- The canonical orientation of `δ₀` on smooth forms is the canonical orientation on smooth
sections, carried along the identification of smooth forms with smooth sections. -/
theorem asdDeformationFormCanonicalOrientation_def (s : ℝ) :
    asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ
        hχφ s =
      Module.Ray.map (asdDeformationCoordSectionDetLineEquiv o J hJo).symm
        (asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ
          s) :=
  (rfl)

/-- **The canonical orientation of `δ₀` on smooth forms does not depend on the Sobolev index.** -/
theorem asdDeformationFormCanonicalOrientation_eq (s u : ℝ) :
    asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ
        hχφ s =
      asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ
        hχφ u := by
  rw [asdDeformationFormCanonicalOrientation_def, asdDeformationFormCanonicalOrientation_def,
    asdDeformationSmoothOrientation_eq o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ
      s u]

/-- **The canonical homology orientation `h_can`**: the canonical orientation of the
determinant line of `δ₀` (`TauCeti.SeibergWitten.asdDeformationFormCanonicalOrientation`), the
complex orientation of the complex-linear part `δ_ω` transported along the straight path to `δ₀`,
read as an orientation of `det H¹(M) ⊗ (det (H⁰(M) × H⁺))^*` through the Hodge decomposition
(`TauCeti.SeibergWitten.asdDeformationDeRhamDetLineEquiv`). It is built from the Sobolev index
`s` and the chart, trivialization, basis and cutoff data of the Sobolev spaces. It does not depend
on `s` (`TauCeti.SeibergWitten.canonicalHomologyOrientation_eq`); its independence of the other
choices, on which the identification with Taubes's `h_can` rests, is not proved here. -/
def canonicalHomologyOrientation (s : ℝ) :
    Module.Ray ℝ (TauCeti.detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) ⊗[ℝ]
      Dual ℝ (TauCeti.detLine ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0 × H⁺))) :=
  Module.Ray.map (asdDeformationDeRhamDetLineEquiv o)
    (asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
      hφ hχφ s)

/-- `h_can` is the canonical orientation of `δ₀` on smooth forms, read in de Rham cohomology. -/
theorem canonicalHomologyOrientation_def (s : ℝ) :
    canonicalHomologyOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      Module.Ray.map (asdDeformationDeRhamDetLineEquiv o)
        (asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ
          hρψ hφ hχφ s) :=
  (rfl)

/-- **`h_can` does not depend on the Sobolev index** at which the complex orientation of `δ_ω` is
transported to `δ₀`. -/
theorem canonicalHomologyOrientation_eq (s u : ℝ) :
    canonicalHomologyOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      canonicalHomologyOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ
        u := by
  rw [canonicalHomologyOrientation_def, canonicalHomologyOrientation_def,
    asdDeformationFormCanonicalOrientation_eq o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
      hφ hχφ s u]

/-- **`h_can` from a vector of the canonical orientation.** If a nonzero `z` in the determinant
line of `δ₀` on smooth forms spans the canonical orientation, then `h_can` is the ray of its image
in `det H¹(M) ⊗ (det (H⁰(M) × H⁺))^*`. -/
theorem canonicalHomologyOrientation_eq_rayOfNeZero (s : ℝ)
    {z : (asdDeformationOperator o).detLine} (hz : z ≠ 0)
    (hoz : rayOfNeZero ℝ z hz =
      asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ
        hφ hχφ s) :
    canonicalHomologyOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      rayOfNeZero ℝ (asdDeformationDeRhamDetLineEquiv o z)
        ((LinearEquiv.map_ne_zero_iff _).2 hz) := by
  rw [canonicalHomologyOrientation_def, ← hoz, Module.Ray.map_apply]

/-- **`h_can` read through the Seiberg–Witten deformation operator.** Transport the canonical
orientation of `δ₀ = (-d*, √2 d⁺)` on smooth forms to the determinant line of `T = (-2 d*, d⁺)`
along the positive rescaling `(f, η) ↦ (2 f, η / √2)` of the target
(`TauCeti.SeibergWitten.asdDeformationDetLineEquiv`), and read it in de Rham cohomology through
the Hodge decomposition of `T` (`TauCeti.SeibergWitten.abelianDeformationDeRhamDetLineEquiv`).
The result is `h_can`. -/
theorem canonicalHomologyOrientation_eq_map_abelianDeformationDeRhamDetLineEquiv (s : ℝ) :
    canonicalHomologyOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s =
      Module.Ray.map (abelianDeformationDeRhamDetLineEquiv o)
        (Module.Ray.map (asdDeformationDetLineEquiv o)
          (asdDeformationFormCanonicalOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ
            hρψ hφ hχφ s)) := by
  rw [map_abelianDeformationDeRhamDetLineEquiv_map_asdDeformationDetLineEquiv,
    canonicalHomologyOrientation_def]

end SeibergWitten

end TauCeti
