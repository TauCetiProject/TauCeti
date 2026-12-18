/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity.Canonical
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Decomposition
public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Orientation
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.CanonicalOrientation

/-!
# The canonical orientation of `δ₀` on smooth forms and on harmonic forms

Let `(M, g, o)` be a closed oriented Riemannian four-manifold, modelled on `ℝⁿ`, with a compatible
almost complex structure `J`. Taubes's canonical orientation of the deformation operator
`δ₀ = (-d*, √2 d⁺) : Ω¹ → Ω⁰ ⊕ Ω⁺` is the complex orientation of its complex-linear part `δ_ω`,
transported along the straight path from `δ_ω` to `δ₀`. That transport needs Banach spaces, so it
is made on the real Sobolev realizations `H^s → H^(s - 1)` of the path
(`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`), for a Sobolev index `s` and the
charts, cutoffs and trivializations from which the Sobolev spaces are built. This file reads that
orientation on `δ₀` itself, and then through the harmonic forms, which is how it becomes a
homology orientation.

**Smooth sections.** The realization of `δ_t` agrees with `δ_t` on smooth sections
(`TauCeti.SeibergWitten.deformationHomotopyRealSobolev_toSectionChartRealSobolevSpace`), and by
elliptic regularity an element of `H^s` that the realization maps to a smooth section is smooth
(`TauCeti.SeibergWitten.`
`exists_toSectionChartRealSobolevSpace_eq_of_deformationHomotopyRealSobolev_eq`).
So `δ₀` on smooth sections and its realization form a regularity square, and the canonical
orientation is read on the determinant line `det (ker δ₀) ⊗ (det (Γ(Λ⁰ ⊕ Λ⁺) ⧸ δ₀ Γ(Λ¹)))^*` of
`δ₀` on smooth sections (`TauCeti.SeibergWitten.asdDeformationSmoothOrientation`, through
`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity`), as the orientation that
the identification of the square carries to the canonical orientation of the realization
(`TauCeti.SeibergWitten.asdDeformationSmoothOrientation_def`).

**Smooth forms.** Sections of `Λ¹ T*M` and of `Λ⁰ T*M ⊕ Λ⁺` are smooth forms
(`TauCeti.SmoothBundleForm.toContMDiffSectionEquiv`,
`TauCeti.SeibergWitten.deformationTargetSectionEquiv`), and these identifications intertwine `δ₀`
on forms (`TauCeti.SeibergWitten.asdDeformationOperator`) with `δ₀` on sections; so they identify
the determinant lines (`TauCeti.SeibergWitten.asdDeformationSectionDetLineEquiv`).

**Harmonic forms.** On a closed manifold the harmonic functions and the harmonic self-dual
two-forms, the harmonic representatives `ℋ⁰ ⊕ ℋ⁺` of `H⁰ ⊕ H⁺`, complement the range of `δ₀`
(`TauCeti.SeibergWitten.isCompl_range_asdDeformationOperator_prod_harmonicForms`), and the kernel
of `δ₀` is the space `ℋ¹` of harmonic one-forms
(`TauCeti.SeibergWitten.ker_asdDeformationOperator_eq_harmonicForms`). Through this complement the
determinant line of `δ₀` is `det ℋ¹ ⊗ (det (ℋ⁰ ⊕ ℋ⁺))^*` (`LinearMap.detLineEquivOfIsCompl`), in
the target order `H¹`, then `H⁰ ⊕ H⁺`, and the canonical orientation becomes an orientation of this
line: Taubes's canonical homology orientation
(`TauCeti.SeibergWitten.asdDeformationHomologyOrientation`).

**The Seiberg–Witten normalization.** The abelian deformation operator `T = (-2 d*, d⁺)` of the
Seiberg–Witten equations is `δ₀` followed by the positive rescaling `(f, η) ↦ (2 f, η / √2)` of
the target. It has the same kernel, and `ℋ⁰ ⊕ ℋ⁺` complements its range too. Transporting the
canonical orientation of `δ₀` to `T` (`TauCeti.SeibergWitten.asdDeformationDetLineEquiv`) and
reading it through the same complement gives the same orientation of
`det ℋ¹ ⊗ (det (ℋ⁰ ⊕ ℋ⁺))^*`
(`TauCeti.SeibergWitten.map_detLineEquivOfIsCompl_asdDeformationHomologyOrientation`):
the rescaling does not change the homology orientation.

These orientations are built from a choice of Sobolev index `s` and of the data of the Sobolev
spaces. That they do not depend on these choices reduces, by
`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity_eq_of_comp`, to the inclusions
of real Sobolev spaces of higher into lower regularity forming regularity squares for the
realizations of the whole path `δ_t`, which is not done here.

## Main definitions

* `TauCeti.SeibergWitten.asdDeformationSmoothOrientation`: the canonical orientation of `δ₀` on
  smooth sections.
* `TauCeti.SeibergWitten.asdDeformationSectionDetLineEquiv`: the determinant line of `δ₀` on smooth
  forms is that on smooth sections.
* `TauCeti.SeibergWitten.asdDeformationHomologyOrientation`: the canonical homology orientation, an
  orientation of `det ℋ¹ ⊗ (det (ℋ⁰ ⊕ ℋ⁺))^*`.

## Main results

* `TauCeti.SeibergWitten.deformationHomotopyRealSobolev_toSectionChartRealSobolevSpace`,
  `TauCeti.SeibergWitten.`
  `exists_toSectionChartRealSobolevSpace_eq_of_deformationHomotopyRealSobolev_eq`:
  the realizations of `δ_t` and `δ_t` on smooth sections form regularity squares.
* `TauCeti.SeibergWitten.asdDeformationSmoothOrientation_def`: the canonical orientation on smooth
  sections is that of the realization, read through the regularity square.
* `TauCeti.SeibergWitten.map_detLineEquivOfIsCompl_asdDeformationHomologyOrientation`:
  the canonical homology orientations of `δ₀` and of `T` agree.

## References

* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 and §7.1.6: the abelian deformation complex and orientations through harmonic forms.
-/

public section

noncomputable section

open Bundle Module exteriorPower ContMDiffSection LinearMap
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

/-- The smooth sections of `Λ¹ T*M` of a manifold modelled on `ℝⁿ`. -/
local notation "Γ¹" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
  fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯

/-- The smooth sections of `Λ⁰ T*M ⊕ Λ⁺` of a manifold modelled on `ℝⁿ`. -/
local notation "Γ⁰⁺" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n);
  (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × (Fin 3 → ℝ),
  (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x) ×ᵇ
    (fun x ↦ selfDualSubspace o x)⟯

/-! ### `δ₀` on smooth forms and on smooth sections -/

/-- `δ₀` on smooth sections is `δ₀` on smooth forms, read through the identifications of forms
with sections. -/
theorem deformationHomotopyCoordSection_zero_comp_toContMDiffSectionEquiv :
    deformationHomotopyCoordSection o J hJo 0 ∘ₗ
        (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ)
          1).toLinearMap =
      (deformationTargetSectionEquiv o).toLinearMap ∘ₗ asdDeformationOperator o := by
  ext a : 1
  simp [deformationHomotopyCoordSection_apply, deformationHomotopySection_zero]

/-- **The determinant line of `δ₀` on smooth forms is that on smooth sections**: the identification
of determinant lines (`LinearMap.detLineCongr`) along the identifications of smooth one-forms with
the sections of `Λ¹ T*M`, and of pairs of a function and a self-dual two-form with the sections of
`Λ⁰ T*M ⊕ Λ⁺`. -/
def asdDeformationSectionDetLineEquiv :
    (asdDeformationOperator o).detLine ≃ₗ[ℝ] (deformationHomotopyCoordSection o J hJo 0).detLine :=
  (asdDeformationOperator o).detLineCongr
    (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) 1)
    (deformationTargetSectionEquiv o)
    (deformationHomotopyCoordSection_zero_comp_toContMDiffSectionEquiv o J hJo)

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

/-! ### The regularity squares of `δ_t` -/

/-- **The realization of `δ_t` agrees with `δ_t` on smooth sections.** -/
@[simp]
theorem deformationHomotopyRealSobolev_toSectionChartRealSobolevSpace (t s : ℝ) (u : Γ¹) :
    deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t s
        (toSectionChartRealSobolevSpace he ψ τ ρ hρ b hb s u) =
      toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1)
        (deformationHomotopyCoordSection o J hJo t u) := by
  apply Subtype.ext
  rw [coe_deformationHomotopyRealSobolev_apply, coe_toSectionChartRealSobolevSpace_apply,
    coe_toSectionChartRealSobolevSpace_apply,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
      (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo t) hψ hρψ (le_refl (s - 1)),
    complexifyLinearMap_oneTmulLinearMap]

variable [CompactSpace M]

include hφ hχφ in
/-- **Elliptic regularity for the realization of `δ_t`.** An element of `H^s(M; Λ¹ T*M)` that the
realization of `δ_t` maps to a smooth section of `Λ⁰ T*M ⊕ Λ⁺` is a smooth section. -/
theorem exists_toSectionChartRealSobolevSpace_eq_of_deformationHomotopyRealSobolev_eq (t s : ℝ)
    (x : sectionChartRealSobolevSpace he ψ τ ρ hρ b hb s) (f : Γ⁰⁺)
    (h : deformationHomotopyRealSobolev o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ t s x =
      toSectionChartRealSobolevSpace he' φ τ' χ hχ b' hb' (s - 1) f) :
    ∃ u, toSectionChartRealSobolevSpace he ψ τ ρ hρ b hb s u = x :=
  (isSectionClassicalElliptic_complexifyLinearMap_deformationHomotopyCoordSection o J hJo
      t).exists_toSectionChartRealSobolevSpace_eq_of_apply_eq he ψ τ ρ hρ b hb he' φ τ' χ hχ b'
      hb' (complexifyLinearMap_deformationHomotopyCoordSection_mem o J hJo t) hψ hρψ hφ hχφ s x f
      (Subtype.ext (by
        rw [coe_sectionChartRealSobolevExtension_apply,
          ← coe_deformationHomotopyRealSobolev_apply o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb'
            hψ hρψ, h]))

/-! ### The canonical orientation on smooth sections -/

/-- **The canonical orientation of `δ₀` on smooth sections**: the canonical orientation of the real
Sobolev realization `H^s → H^(s - 1)` of `δ₀`
(`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`),
read on the determinant line `det (ker δ₀) ⊗ (det (Γ(Λ⁰ ⊕ Λ⁺) ⧸ δ₀ Γ(Λ¹)))^*` of `δ₀` acting on
smooth sections through the inclusions of smooth sections into the Sobolev spaces
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity`). -/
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

/-- `TauCeti.SeibergWitten.asdDeformationSmoothOrientation` is the canonical orientation of the
realization of `δ₀` read through the regularity square of `δ₀` on smooth sections. So the
identification of that square carries it to
`TauCeti.SeibergWitten.asdDeformationCanonicalOrientation`
(`TauCeti.IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientationOfRegularity`),
and it is the only orientation that the identification carries there
(`TauCeti.IsComplexLinearMap.eq_canonicalDetLineOrientationOfRegularity_iff`). -/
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

/-! ### The canonical homology orientation -/

/-- **Taubes's canonical homology orientation.** The canonical orientation of `δ₀`
(`TauCeti.SeibergWitten.asdDeformationSmoothOrientation`) read on the determinant line of `δ₀` on
smooth forms (`TauCeti.SeibergWitten.asdDeformationSectionDetLineEquiv`), and then through the
complement `ℋ⁰ ⊕ ℋ⁺` of the range of `δ₀` formed by the harmonic functions and the harmonic
self-dual two-forms (`LinearMap.detLineEquivOfIsCompl`): an orientation of
`det (ker δ₀) ⊗ (det (ℋ⁰ ⊕ ℋ⁺))^*`, where `ker δ₀ = ℋ¹` is the space of harmonic one-forms
(`TauCeti.SeibergWitten.ker_asdDeformationOperator_eq_harmonicForms`). -/
def asdDeformationHomologyOrientation (s : ℝ) :
    Module.Ray ℝ (TauCeti.detLine ℝ (ker (asdDeformationOperator o)) ⊗[ℝ]
      Dual ℝ (TauCeti.detLine ℝ ((harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)).prod
        ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype)))) :=
  Module.Ray.map ((asdDeformationSectionDetLineEquiv o J hJo).symm.trans
      (detLineEquivOfIsCompl (isCompl_range_asdDeformationOperator_prod_harmonicForms o)))
    (asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ s)

/-- The canonical homology orientation is the canonical orientation of `δ₀` on smooth sections,
read on smooth forms and then through the harmonic complement `ℋ⁰ ⊕ ℋ⁺`. -/
theorem asdDeformationHomologyOrientation_def (s : ℝ) :
    asdDeformationHomologyOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ
        s =
      Module.Ray.map (detLineEquivOfIsCompl
          (isCompl_range_asdDeformationOperator_prod_harmonicForms o))
        (Module.Ray.map (asdDeformationSectionDetLineEquiv o J hJo).symm
          (asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ
            hχφ s)) :=
  Module.Ray.map_trans _ _ _

/-- **The canonical homology orientations of `δ₀` and of `T` agree.** Transport the canonical
orientation of `δ₀` on smooth forms to the abelian deformation operator `T = (-2 d*, d⁺)` of the
Seiberg–Witten equations along the positive rescaling of the target
(`TauCeti.SeibergWitten.asdDeformationDetLineEquiv`), and read it through the complement `ℋ⁰ ⊕ ℋ⁺`
of the range of `T`. The result is the canonical homology orientation
`TauCeti.SeibergWitten.asdDeformationHomologyOrientation`, through the identity `ker T = ker δ₀`. -/
theorem map_detLineEquivOfIsCompl_asdDeformationHomologyOrientation
    (s : ℝ) :
    Module.Ray.map (((asdDeformationSectionDetLineEquiv o J hJo).symm.trans
        (asdDeformationDetLineEquiv o)).trans (detLineEquivOfIsCompl
          ((isCompl_range_abelianDeformationOperator_iff o).2
            (isCompl_range_asdDeformationOperator_prod_harmonicForms o))))
        (asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ
          hχφ s) =
      Module.Ray.map ((LinearEquiv.detLineCongr (LinearEquiv.ofEq _ _
          (ker_abelianDeformationOperator_eq_ker_asdDeformationOperator o).symm) :
          TauCeti.detLine ℝ (ker (asdDeformationOperator o)) ≃ₗ[ℝ]
            TauCeti.detLine ℝ (ker (abelianDeformationOperator o))).rTensor _)
        (asdDeformationHomologyOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ
          hχφ s) := by
  have := finiteDimensional_harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)
  have := finiteDimensional_comap_subtype_selfDualForms_harmonicForms (k := 1) o
  rw [asdDeformationHomologyOrientation_def, Module.Ray.map_trans, Module.Ray.map_trans]
  -- Read on smooth forms, this is the comparison of the two harmonic readings for every ray.
  generalize Module.Ray.map (asdDeformationSectionDetLineEquiv o J hJo).symm
    (asdDeformationSmoothOrientation o J hJo he ψ τ ρ hρ b hb he' φ τ' χ hχ b' hb' hψ hρψ hφ hχφ
      s) = x
  induction x using Module.Ray.ind with
  | h z hz =>
    simp only [Module.Ray.map_apply]
    exact (ray_eq_iff _ _).2
      (sameRay_detLineEquivOfIsCompl_asdDeformationDetLineEquiv o
        (isCompl_range_asdDeformationOperator_prod_harmonicForms o) _)

end SeibergWitten

end TauCeti
