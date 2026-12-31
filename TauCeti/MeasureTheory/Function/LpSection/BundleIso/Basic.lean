/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.BundleMap
public import TauCeti.Topology.VectorBundle.BundleMap.Homeomorph

/-!
# The unitary of an isometric bundle isomorphism

Let `E → M` and `E' → N` be vector bundles over `𝕜 = ℝ` or `ℂ` with continuous fibre norms, let
`φ : M ≃ₜ N` be a homeomorphism which carries the measure `μ` on `M` to the measure `ν` on `N`, and
let `A x : E x ≃ₗᵢ[𝕜] E' (φ x)` be the fibre maps of a bundle isomorphism `Φ` covering `φ`. This
file defines the linear isometric equivalence

`U : Lᵖ(E, μ) ≃ₗᵢ Lᵖ(E', ν)`, `(U s) y = A (φ⁻¹ y) (s (φ⁻¹ y))`

(`TauCeti.LpSection.bundleIsoEquiv`), which is unitary for `p = 2`. In terms of points of `M` it is
`(U s) (φ x) = A x (s x)`, and its inverse is `(U⁻¹ t) x = (A x)⁻¹ (t (φ x))`.

It is the case of an invertible bundle map in `TauCeti.LpSection.compBundleMapEquiv`, with the data
given on `M` and the identifications of the fibres over `φ (φ⁻¹ y)` and `y` supplied by
`TauCeti.bundleIsoFiber`. For the identity of a trivial line bundle it is the Koopman operator
`f ↦ f ∘ φ⁻¹`, for instance for a rotation of the circle.

## Main definitions

* `TauCeti.LpSection.bundleIsoEquiv`: the linear isometric equivalence induced by an isometric
  bundle isomorphism covering a measure-preserving homeomorphism.

## Main results

* `TauCeti.LpSection.coeFn_bundleIsoEquiv`, `TauCeti.LpSection.coeFn_bundleIsoEquiv_comp`,
  `TauCeti.LpSection.coeFn_bundleIsoEquiv_symm`: representatives of the images.
* `TauCeti.LpSection.bundleIsoEquiv_mk`, `TauCeti.LpSection.bundleIsoEquiv_symm_mk`: the values on
  classes of sections.
* `TauCeti.LpSection.bundleIsoEquiv_refl`, `TauCeti.LpSection.bundleIsoEquiv_trans`,
  `TauCeti.LpSection.bundleIsoEquiv_symm`: compatibility with identities, composition and inverses.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., §10.2.3, for the `L²` spaces
  of sections.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ENNReal

namespace TauCeti.LpSection

variable {𝕜 M N P F F' F'' : Type*} [RCLike 𝕜]
  [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [TopologicalSpace P] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup F''] [NormedSpace 𝕜 F'']
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  {E' : N → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ y, NormedAddCommGroup (E' y)]
  [∀ y, NormedSpace 𝕜 (E' y)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  [ContinuousFiberNorm F' E']
  {E'' : P → Type*} [TopologicalSpace (TotalSpace F'' E'')] [∀ z, NormedAddCommGroup (E'' z)]
  [∀ z, NormedSpace 𝕜 (E'' z)] [FiberBundle F'' E''] [VectorBundle 𝕜 F'' E'']
  [ContinuousFiberNorm F'' E'']
  {μ : Measure M} {ν : Measure N} {ρ : Measure P} {φ : M ≃ₜ N}

omit [SecondCountableTopology M] [SecondCountableTopology N] in
/-- The inverse of a measure-preserving homeomorphism is measure preserving. -/
theorem _root_.MeasureTheory.MeasurePreserving.homeomorph_symm (hφ : MeasurePreserving φ μ ν) :
    MeasurePreserving φ.symm ν μ :=
  -- The coercions of `φ.toMeasurableEquiv` and of its inverse are `φ` and `φ.symm`.
  MeasurePreserving.symm φ.toMeasurableEquiv hφ

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **The unitary of an isometric bundle isomorphism.** Let `Φ` be a homeomorphism of total spaces
which covers a measure-preserving homeomorphism `φ` from `μ` to `ν` and restricts to linear
isometric equivalences `A x : E x ≃ₗᵢ[𝕜] E' (φ x)` of the fibres. Then
`s ↦ (y ↦ A (φ⁻¹ y) (s (φ⁻¹ y)))` is a linear isometric equivalence from `Lᵖ(E, μ)` to
`Lᵖ(E', ν)`, a unitary operator for `p = 2`. -/
def bundleIsoEquiv (hφ : MeasurePreserving φ μ ν) (A : ∀ x, E x ≃ₗᵢ[𝕜] E' (φ x))
    (Φ : TotalSpace F E ≃ₜ TotalSpace F' E') (hΦ : ∀ x v, Φ ⟨x, v⟩ = ⟨φ x, A x v⟩) :
    LpSection 𝕜 F E p μ ≃ₗᵢ[𝕜] LpSection 𝕜 F' E' p ν :=
  compBundleMapEquiv p hφ.homeomorph_symm hφ
    (fun y ↦ (bundleIsoFiber φ A y).toLinearIsometry) (fun x ↦ (A x).symm.toLinearIsometry)
    ((isContinuousBundleMap_bundleIsoFiber hΦ).aestronglyMeasurableBundleMap
      hφ.homeomorph_symm.aemeasurable)
    ((isContinuousBundleMap_linearIsometryEquiv_symm_of_homeomorph
      hΦ).aestronglyMeasurableBundleMap hφ.aemeasurable)
    (fun s x ↦ (congrArg (A x).symm (bundleIsoFiber_apply_section φ A s x)).trans
      ((A x).symm_apply_apply (s x)))
    (fun t y ↦ bundleIsoFiber_apply_symm_section φ A t y)

variable {p}

section

variable (hφ : MeasurePreserving φ μ ν) {A : ∀ x, E x ≃ₗᵢ[𝕜] E' (φ x)}
  {Φ : TotalSpace F E ≃ₜ TotalSpace F' E'} (hΦ : ∀ x v, Φ ⟨x, v⟩ = ⟨φ x, A x v⟩)

/-- `TauCeti.LpSection.bundleIsoEquiv` is the transport of sections along the maps
`TauCeti.bundleIsoFiber φ A y`, which cover `φ⁻¹`. -/
theorem coe_bundleIsoEquiv :
    ⇑(bundleIsoEquiv p hφ A Φ hΦ) =
      compBundleMapₗᵢ p hφ.homeomorph_symm (fun y ↦ (bundleIsoFiber φ A y).toLinearIsometry)
        ((isContinuousBundleMap_bundleIsoFiber hΦ).aestronglyMeasurableBundleMap
          hφ.homeomorph_symm.aemeasurable) :=
  coe_compBundleMapEquiv ..

/-- The inverse of `TauCeti.LpSection.bundleIsoEquiv` is the transport of sections along the
inverses of the maps `A x`, which cover `φ`. -/
theorem coe_bundleIsoEquiv_symm :
    ⇑(bundleIsoEquiv p hφ A Φ hΦ).symm =
      compBundleMapₗᵢ p hφ (fun x ↦ (A x).symm.toLinearIsometry)
        ((isContinuousBundleMap_linearIsometryEquiv_symm_of_homeomorph
          hΦ).aestronglyMeasurableBundleMap hφ.aemeasurable) :=
  coe_compBundleMapEquiv_symm ..

/-- The image of `s` under `TauCeti.LpSection.bundleIsoEquiv` is `y ↦ A (φ⁻¹ y) (s (φ⁻¹ y))`, almost
everywhere on `N`. -/
theorem coeFn_bundleIsoEquiv (s : LpSection 𝕜 F E p μ) :
    ∀ᵐ y ∂ν, bundleIsoEquiv p hφ A Φ hΦ s y = bundleIsoFiber φ A y (s (φ.symm y)) :=
  coeFn_compBundleMapEquiv _ _ _ _ _ _ s

/-- The image of `s` under `TauCeti.LpSection.bundleIsoEquiv` has the value `A x (s x)` at `φ x`,
almost everywhere on `M`. -/
theorem coeFn_bundleIsoEquiv_comp (s : LpSection 𝕜 F E p μ) :
    ∀ᵐ x ∂μ, bundleIsoEquiv p hφ A Φ hΦ s (φ x) = A x (s x) := by
  filter_upwards [hφ.quasiMeasurePreserving.ae (coeFn_bundleIsoEquiv hφ hΦ s)] with x hx
  exact hx.trans (bundleIsoFiber_apply_section φ A s x)

/-- The image of `t` under the inverse of `TauCeti.LpSection.bundleIsoEquiv` is
`x ↦ (A x)⁻¹ (t (φ x))`, almost everywhere on `M`. -/
theorem coeFn_bundleIsoEquiv_symm (t : LpSection 𝕜 F' E' p ν) :
    ∀ᵐ x ∂μ, (bundleIsoEquiv p hφ A Φ hΦ).symm t x = (A x).symm (t (φ x)) :=
  coeFn_compBundleMapEquiv_symm _ _ _ _ _ _ t

/-- `TauCeti.LpSection.bundleIsoEquiv` sends the class of a section `s` to the class of
`y ↦ A (φ⁻¹ y) (s (φ⁻¹ y))`. -/
@[simp]
theorem bundleIsoEquiv_mk {s : ∀ x, E x} (hs : AEStronglyMeasurableSection 𝕜 F μ s)
    (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    bundleIsoEquiv p hφ A Φ hΦ (mk s hs hsp) =
      mk (fun y ↦ bundleIsoFiber φ A y (s (φ.symm y)))
        (hs.comp_bundleMap ((isContinuousBundleMap_bundleIsoFiber
          hΦ).aestronglyMeasurableBundleMap hφ.homeomorph_symm.aemeasurable)
          hφ.homeomorph_symm.quasiMeasurePreserving)
        (by simpa only [LinearIsometryEquiv.norm_map, Function.comp_def] using
          hsp.comp_measurePreserving hφ.homeomorph_symm) :=
  (congrFun ((coe_bundleIsoEquiv hφ hΦ).trans (coe_compBundleMapₗᵢ ..)) _).trans <|
    compBundleMap_mk hφ.homeomorph_symm _ _ hs hsp

/-- The inverse of `TauCeti.LpSection.bundleIsoEquiv` sends the class of a section `t` to the class
of `x ↦ (A x)⁻¹ (t (φ x))`. -/
@[simp]
theorem bundleIsoEquiv_symm_mk {t : ∀ y, E' y} (ht : AEStronglyMeasurableSection 𝕜 F' ν t)
    (htp : MemLp (fun y ↦ ‖t y‖) p ν) :
    (bundleIsoEquiv p hφ A Φ hΦ).symm (mk t ht htp) =
      mk (fun x ↦ (A x).symm (t (φ x)))
        (ht.comp_bundleMap ((isContinuousBundleMap_linearIsometryEquiv_symm_of_homeomorph
          hΦ).aestronglyMeasurableBundleMap hφ.aemeasurable) hφ.quasiMeasurePreserving)
        (by simpa only [LinearIsometryEquiv.norm_map, Function.comp_def] using
          htp.comp_measurePreserving hφ) :=
  (congrFun ((coe_bundleIsoEquiv_symm hφ hΦ).trans (coe_compBundleMapₗᵢ ..)) _).trans <|
    compBundleMap_mk hφ _ _ ht htp

/-- The inverse of the unitary of a bundle isomorphism is the unitary of the inverse bundle
isomorphism. -/
theorem bundleIsoEquiv_symm :
    (bundleIsoEquiv p hφ A Φ hΦ).symm =
      bundleIsoEquiv p hφ.homeomorph_symm (fun y ↦ (bundleIsoFiber φ A y).symm) Φ.symm
        (symm_apply_mk_eq_mk_bundleIsoFiber_symm hΦ) := by
  -- Compare the inverses: both are transport along the maps `bundleIsoFiber φ A y`.
  refine LinearIsometryEquiv.symm_bijective.injective (DFunLike.coe_injective ?_)
  rw [LinearIsometryEquiv.symm_symm, coe_bundleIsoEquiv, coe_bundleIsoEquiv_symm]
  simp only [LinearIsometryEquiv.symm_symm]

end

/-- The unitary of the identity bundle isomorphism is the identity. -/
@[simp]
theorem bundleIsoEquiv_refl :
    bundleIsoEquiv p (φ := Homeomorph.refl M) (MeasurePreserving.id μ)
      (fun x ↦ LinearIsometryEquiv.refl 𝕜 (E x)) (Homeomorph.refl (TotalSpace F E))
      (fun _ _ ↦ rfl) = LinearIsometryEquiv.refl 𝕜 (LpSection 𝕜 F E p μ) := by
  -- Compare the inverses, which are transports along the identity maps of the fibres.
  refine LinearIsometryEquiv.symm_bijective.injective (LinearIsometryEquiv.ext fun s ↦ ?_)
  exact (congrFun (coe_bundleIsoEquiv_symm (φ := Homeomorph.refl M) (MeasurePreserving.id μ)
    (A := fun x ↦ LinearIsometryEquiv.refl 𝕜 (E x)) (Φ := Homeomorph.refl (TotalSpace F E))
    fun _ _ ↦ rfl) s).trans (DFunLike.congr_fun compBundleMapₗᵢ_id s)

/-- **Functoriality.** The unitary of a bundle isomorphism covering `φ` followed by that of a bundle
isomorphism covering `φ₂` is the unitary of the composite, which covers `φ₂ ∘ φ`. -/
theorem bundleIsoEquiv_trans {φ₂ : N ≃ₜ P} (hφ : MeasurePreserving φ μ ν)
    (hφ₂ : MeasurePreserving φ₂ ν ρ) {A : ∀ x, E x ≃ₗᵢ[𝕜] E' (φ x)}
    {A₂ : ∀ y, E' y ≃ₗᵢ[𝕜] E'' (φ₂ y)} {Φ : TotalSpace F E ≃ₜ TotalSpace F' E'}
    {Φ₂ : TotalSpace F' E' ≃ₜ TotalSpace F'' E''} (hΦ : ∀ x v, Φ ⟨x, v⟩ = ⟨φ x, A x v⟩)
    (hΦ₂ : ∀ y v, Φ₂ ⟨y, v⟩ = ⟨φ₂ y, A₂ y v⟩) :
    (bundleIsoEquiv p hφ A Φ hΦ).trans (bundleIsoEquiv p hφ₂ A₂ Φ₂ hΦ₂) =
      bundleIsoEquiv p (φ := φ.trans φ₂) (hφ₂.comp hφ) (fun x ↦ (A x).trans (A₂ (φ x)))
        (Φ.trans Φ₂) (fun x v ↦ (congrArg Φ₂ (hΦ x v)).trans (hΦ₂ (φ x) (A x v))) := by
  -- Compare the inverses, which are transports along maps that involve no identification of fibres.
  refine LinearIsometryEquiv.symm_bijective.injective (LinearIsometryEquiv.ext fun u ↦ ?_)
  have hΦ₁₂ (x : M) (v : E x) : (Φ.trans Φ₂) ⟨x, v⟩ = ⟨(φ.trans φ₂) x, (A x).trans (A₂ (φ x)) v⟩ :=
    (congrArg Φ₂ (hΦ x v)).trans (hΦ₂ (φ x) (A x v))
  rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, coe_bundleIsoEquiv_symm,
    coe_bundleIsoEquiv_symm]
  exact (DFunLike.congr_fun (compBundleMapₗᵢ_comp hφ₂ hφ _ _) u).trans
    (congrFun (coe_bundleIsoEquiv_symm (φ := φ.trans φ₂) (hφ₂.comp hφ) hΦ₁₂) u).symm

end TauCeti.LpSection
