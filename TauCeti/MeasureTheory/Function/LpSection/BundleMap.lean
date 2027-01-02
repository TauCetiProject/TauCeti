/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Chart
public import TauCeti.MeasureTheory.Function.LpSection.Measurable.BundleMap

/-!
# Transport of `Lᵖ` sections along bundle maps

Let `E → M` and `E' → N` be vector bundles, let `ψ : N → M` be a map of the bases and let
`A y : E (ψ y) →L[𝕜] E' y` be a family of continuous linear maps, a *bundle map covering `ψ`*.
It transports a section `s` of `E` to the section

`(A^* s)(y) = A y (s (ψ y))`

of `E'`. If `ψ` is measure preserving from `ν` to `μ` and `‖A y‖ ≤ C` for almost every `y`, with
`C ≥ 0`, this is a bounded operator `Lᵖ(E, μ) → Lᵖ(E', ν)` of norm at most `C`, for every
`1 ≤ p ≤ ∞`
(`TauCeti.LpSection.compBundleMap`). When every `A y` is a linear isometry it is a linear isometry
(`TauCeti.LpSection.compBundleMapₗᵢ`), and when `ψ` and the fibre maps are invertible, with inverse
data covering a measure-preserving inverse map, it is a linear isometric equivalence
(`TauCeti.LpSection.compBundleMapEquiv`), a unitary operator on `L²`.

For a unitary bundle isomorphism `Φ` covering a measure-preserving homeomorphism `φ : M → N` this
is the unitary `L²(E, μ) → L²(E', ν)` given by `s ↦ (y ↦ Φ (s (φ⁻¹ y)))`: take `ψ = φ⁻¹` and let
`A y` be the restriction of `Φ` to the fibre over `φ⁻¹ y`. With `E = E'` and a measure-preserving
group action on a bundle, these operators form the induced unitary action on `L²` sections, and for
a trivial line bundle they are the Koopman operators `f ↦ f ∘ φ⁻¹`. Mathlib's
`MeasureTheory.Lp.compMeasurePreservingₗᵢ` is the special case of the trivial bundle with identity
fibre maps.

The only regularity asked of the bundle map is that it is a.e.-strongly measurable in charts
(`TauCeti.AEStronglyMeasurableBundleMap`), which makes transported sections measurable. When `ψ` is
a.e.-measurable, and `N` or the model fibre of `E'` is second countable, bundle maps that are
continuous in charts have this property
(`TauCeti.IsContinuousBundleMap.aestronglyMeasurableBundleMap`). The map `ψ` itself need not be
continuous, only measure preserving. Sums, multiples and adjoints of these operators are treated in
`TauCeti.MeasureTheory.Function.LpSection.BundleMap.Algebra`.

## Main definitions

* `TauCeti.LpSection.compBundleMap`: the bounded operator `Lᵖ(E, μ) → Lᵖ(E', ν)` induced by an
  essentially bounded bundle map covering a measure-preserving map.
* `TauCeti.LpSection.compBundleMapEquivL`: the continuous linear equivalence induced by an
  essentially bounded bundle map with an essentially bounded inverse.
* `TauCeti.LpSection.compBundleMapₗᵢ`: the linear isometry induced by a fibrewise isometric bundle
  map.
* `TauCeti.LpSection.compBundleMapEquiv`: the linear isometric equivalence induced by a fibrewise
  isometric bundle map with an inverse.

## Main results

* `TauCeti.LpSection.coeFn_compBundleMap`: the operator is `s ↦ (y ↦ A y (s (ψ y)))`.
* `TauCeti.LpSection.norm_compBundleMap_le`, `TauCeti.LpSection.norm_compBundleMap_le_essSup`: its
  norm is at most any essential bound `C ≥ 0` of `‖A y‖`, hence at most the essential supremum.
* `TauCeti.LpSection.norm_compBundleMapEquivL_apply_le`,
  `TauCeti.LpSection.norm_le_mul_norm_compBundleMapEquivL_apply`: an invertible bundle map changes
  norms at most by the essential bounds of its fibre maps and of their inverses.
* `TauCeti.LpSection.compBundleMap_comp`, `TauCeti.LpSection.compBundleMap_id`: transport is
  compatible with composition of bundle maps and is the identity for the identity bundle map;
  `TauCeti.LpSection.compBundleMapₗᵢ_comp`, `TauCeti.LpSection.compBundleMapₗᵢ_id`,
  `TauCeti.LpSection.compBundleMapEquiv_trans`, `TauCeti.LpSection.compBundleMapEquiv_refl` and
  `TauCeti.LpSection.compBundleMapEquiv_symm` are the same laws for the isometries and the
  isometric equivalences.
* `TauCeti.LpSection.trivialEquiv_compBundleMapₗᵢ_id`: for trivial bundles and identity fibre
  maps, transport is Mathlib's composition with a measure-preserving map.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., §10.2.3, for the `L²` spaces
  of sections.
* M. Reed, B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*, §XIII.16
  (decomposable operators).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti

variable {𝕜 M N P F F' F'' : Type*} [RCLike 𝕜]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup F''] [NormedSpace 𝕜 F'']
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {E' : N → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ y, NormedAddCommGroup (E' y)]
  [∀ y, NormedSpace 𝕜 (E' y)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  {E'' : P → Type*} [TopologicalSpace (TotalSpace F'' E'')] [∀ z, NormedAddCommGroup (E'' z)]
  [∀ z, NormedSpace 𝕜 (E'' z)] [FiberBundle F'' E''] [VectorBundle 𝕜 F'' E'']
  {ψ : N → M}

section Bounded

variable [MeasurableSpace N] [MeasurableSpace P] {ν : Measure N} {ρ : Measure P}
  {A : ∀ y, E (ψ y) →L[𝕜] E' y} {C : ℝ}

omit [TopologicalSpace M] [TopologicalSpace N] in
/-- If the fibre maps have norm at most `C` almost everywhere, the transport of a section has norm
at most `max C 0` times the norm of the section, almost everywhere. -/
private theorem ae_norm_comp_bundleMap_le (hC : ∀ᵐ y ∂ν, ‖A y‖ ≤ C) (s : ∀ x, E x) :
    ∀ᵐ y ∂ν, ‖A y (s (ψ y))‖ ≤ max C 0 * ‖s (ψ y)‖ := by
  filter_upwards [hC] with y hy
  exact ((A y).le_of_opNorm_le hy _).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))

omit [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] in
/-- Composing an essentially bounded bundle map covering `ψ` with an essentially bounded bundle map
covering a quasi-measure-preserving map `ψ₂` gives an essentially bounded bundle map. -/
theorem exists_ae_norm_comp_le {ψ₂ : P → N} (hψ₂ : QuasiMeasurePreserving ψ₂ ρ ν)
    {A₂ : ∀ z, E' (ψ₂ z) →L[𝕜] E'' z} (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C)
    (hA₂C : ∃ C, ∀ᵐ z ∂ρ, ‖A₂ z‖ ≤ C) :
    ∃ C, ∀ᵐ z ∂ρ, ‖(A₂ z).comp (A (ψ₂ z))‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := hAC
  obtain ⟨C₂, hC₂⟩ := hA₂C
  refine ⟨C₂ * max C₁ 0, ?_⟩
  filter_upwards [hC₂, hψ₂.ae hC₁] with z h₂ h₁
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h₂ (h₁.trans (le_max_left _ _))
    (norm_nonneg _) ((norm_nonneg _).trans h₂))

omit [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] in
/-- A bundle map of linear isometries is essentially bounded, by `1`. -/
theorem exists_ae_norm_toContinuousLinearMap_le (A : ∀ y, E (ψ y) →ₗᵢ[𝕜] E' y) :
    ∃ C, ∀ᵐ y ∂ν, ‖(A y).toContinuousLinearMap‖ ≤ C :=
  ⟨1, ae_of_all _ fun y ↦ (A y).norm_toContinuousLinearMap_le⟩

end Bounded

/-! ### Transport of `Lᵖ` sections -/

section LpSection

variable [MeasurableSpace M] [MeasurableSpace N] [MeasurableSpace P] {μ : Measure M}
  {ν : Measure N} {ρ : Measure P} [OpensMeasurableSpace M] [SecondCountableTopology M]
  [OpensMeasurableSpace N] [SecondCountableTopology N] [OpensMeasurableSpace P]
  [SecondCountableTopology P]
  [ContinuousFiberNorm F E] [ContinuousFiberNorm F' E'] [ContinuousFiberNorm F'' E'']
  {p : ℝ≥0∞} {A : ∀ y, E (ψ y) →L[𝕜] E' y} {C : ℝ}

omit [ContinuousFiberNorm F E] in
/-- A bundle map whose fibre maps have essentially bounded norm, covering a measure-preserving map,
transports sections with `p`-integrable fibre norm to sections with `p`-integrable fibre norm. -/
theorem memLp_norm_comp_bundleMap (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A)
    (hψ : MeasurePreserving ψ ν μ) (hAC : ∀ᵐ y ∂ν, ‖A y‖ ≤ C) {s : ∀ x, E x}
    (hs : AEStronglyMeasurableSection 𝕜 F μ s) (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    MemLp (fun y ↦ ‖A y (s (ψ y))‖) p ν := by
  refine ((hsp.comp_measurePreserving hψ).const_mul (max C 0)).of_le
    (hs.comp_bundleMap hA hψ.quasiMeasurePreserving).aestronglyMeasurable_norm ?_
  filter_upwards [ae_norm_comp_bundleMap_le hAC s] with y hy
  rwa [norm_norm, Function.comp_apply,
    Real.norm_of_nonneg (mul_nonneg (le_max_right C 0) (norm_nonneg _))]

namespace LpSection

/-- The transport `s ↦ (y ↦ A y (s (ψ y)))` of `Lᵖ` sections along an a.e.-strongly measurable
bundle map with essentially bounded fibre maps, covering a measure-preserving map, as a linear
map. -/
private def compBundleMapₗ (hψ : MeasurePreserving ψ ν μ) (A : ∀ y, E (ψ y) →L[𝕜] E' y)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C) :
    LpSection 𝕜 F E p μ →ₗ[𝕜] LpSection 𝕜 F' E' p ν where
  toFun f := mk (fun y ↦ A y (f (ψ y)))
    (f.aestronglyMeasurableSection.comp_bundleMap hA hψ.quasiMeasurePreserving)
    (memLp_norm_comp_bundleMap hA hψ hAC.choose_spec f.aestronglyMeasurableSection f.memLp_norm)
  map_add' f g := by
    rw [mk_add, mk_eq_mk_iff]
    filter_upwards [hψ.quasiMeasurePreserving.ae (coeFn_add f g)] with y hy
    rw [hy, map_add]
  map_smul' c f := by
    rw [RingHom.id_apply, mk_smul, mk_eq_mk_iff]
    filter_upwards [hψ.quasiMeasurePreserving.ae (coeFn_smul f c)] with y hy
    rw [hy, map_smul]

private theorem compBundleMapₗ_apply (hψ : MeasurePreserving ψ ν μ)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C)
    (f : LpSection 𝕜 F E p μ) :
    compBundleMapₗ hψ A hA hAC f = mk (fun y ↦ A y (f (ψ y)))
      (f.aestronglyMeasurableSection.comp_bundleMap hA hψ.quasiMeasurePreserving)
      (memLp_norm_comp_bundleMap hA hψ hAC.choose_spec f.aestronglyMeasurableSection
        f.memLp_norm) :=
  rfl

/-- If the fibre maps have norm at most `C` almost everywhere, the transport of `f` has norm at most
`max C 0` times the norm of `f`. -/
private theorem norm_compBundleMapₗ_le (hψ : MeasurePreserving ψ ν μ)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C)
    (hC : ∀ᵐ y ∂ν, ‖A y‖ ≤ C) (f : LpSection 𝕜 F E p μ) :
    ‖compBundleMapₗ hψ A hA hAC f‖ ≤ max C 0 * ‖f‖ := by
  -- Bound the `eLpNorm` pointwise, then pull it back along the measure-preserving `ψ`.
  have hle : eLpNorm (fun y ↦ ‖A y (f (ψ y))‖) p ν ≤
      ENNReal.ofReal (max C 0) * eLpNorm (fun x ↦ ‖f x‖) p μ := calc
    _ ≤ ENNReal.ofReal (max C 0) * eLpNorm ((fun x ↦ ‖f x‖) ∘ ψ) p ν := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (f.aestronglyMeasurableSection.comp_bundleMap hA
          hψ.quasiMeasurePreserving).aestronglyMeasurable_norm ?_ p
      filter_upwards [ae_norm_comp_bundleMap_le hC f] with y hy
      rwa [norm_norm, Function.comp_apply, norm_norm]
    _ = ENNReal.ofReal (max C 0) * eLpNorm (fun x ↦ ‖f x‖) p μ := by
      rw [eLpNorm_comp_measurePreserving f.aestronglyMeasurable_norm hψ]
  calc ‖compBundleMapₗ hψ A hA hAC f‖ = (eLpNorm (fun y ↦ ‖A y (f (ψ y))‖) p ν).toReal := by
        rw [compBundleMapₗ_apply, norm_mk]
    _ ≤ (ENNReal.ofReal (max C 0) * eLpNorm (fun x ↦ ‖f x‖) p μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.memLp_norm.eLpNorm_ne_top)
          hle
    _ = max C 0 * ‖f‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right C 0), norm_def]

variable [Fact (1 ≤ p)]

variable (p) in
/-- **Transport along a bundle map.** An a.e.-strongly measurable bundle map
`A y : E (ψ y) →L[𝕜] E' y`, covering a measure-preserving map `ψ` from `ν` to `μ`, whose fibre maps
have essentially bounded norm, induces the bounded operator `s ↦ (y ↦ A y (s (ψ y)))` from
`Lᵖ(E, μ)` to `Lᵖ(E', ν)`. -/
def compBundleMap (hψ : MeasurePreserving ψ ν μ) (A : ∀ y, E (ψ y) →L[𝕜] E' y)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C) :
    LpSection 𝕜 F E p μ →L[𝕜] LpSection 𝕜 F' E' p ν :=
  -- The bound is supplied by a tactic: elaborating it as a term makes unification unfold the
  -- normed group structure of `LpSection` and time out.
  (compBundleMapₗ hψ A hA hAC).mkContinuous (max hAC.choose 0) fun f ↦ by
    -- `compBundleMapₗ` is the linear map of which the bound is asked.
    exact norm_compBundleMapₗ_le hψ hA hAC hAC.choose_spec f

/-- The value of the transport of `f` is the class of `y ↦ A y (f (ψ y))`. -/
theorem compBundleMap_apply (hψ : MeasurePreserving ψ ν μ)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C)
    (f : LpSection 𝕜 F E p μ) :
    compBundleMap p hψ A hA hAC f = mk (fun y ↦ A y (f (ψ y)))
      (f.aestronglyMeasurableSection.comp_bundleMap hA hψ.quasiMeasurePreserving)
      (memLp_norm_comp_bundleMap hA hψ hAC.choose_spec f.aestronglyMeasurableSection
        f.memLp_norm) :=
  (rfl)

@[simp]
theorem compBundleMap_mk (hψ : MeasurePreserving ψ ν μ)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C)
    {s : ∀ x, E x} (hs : AEStronglyMeasurableSection 𝕜 F μ s) (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    compBundleMap p hψ A hA hAC (mk s hs hsp) =
      mk (fun y ↦ A y (s (ψ y))) (hs.comp_bundleMap hA hψ.quasiMeasurePreserving)
        (memLp_norm_comp_bundleMap hA hψ hAC.choose_spec hs hsp) := by
  rw [compBundleMap_apply, mk_eq_mk_iff]
  filter_upwards [hψ.quasiMeasurePreserving.ae (coeFn_mk hs hsp)] with y hy
  rw [hy]

/-- The transport of `f` agrees `ν`-almost everywhere with `y ↦ A y (f (ψ y))`. -/
theorem coeFn_compBundleMap (hψ : MeasurePreserving ψ ν μ)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C)
    (f : LpSection 𝕜 F E p μ) :
    ∀ᵐ y ∂ν, compBundleMap p hψ A hA hAC f y = A y (f (ψ y)) := by
  rw [compBundleMap_apply]
  exact coeFn_mk _ _

/-- The norm of the transport of `f` is the `Lᵖ(ν)` norm of the fibre norm of
`y ↦ A y (f (ψ y))`. -/
theorem norm_compBundleMap_apply (hψ : MeasurePreserving ψ ν μ)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C)
    (f : LpSection 𝕜 F E p μ) :
    ‖compBundleMap p hψ A hA hAC f‖ = (eLpNorm (fun y ↦ ‖A y (f (ψ y))‖) p ν).toReal := by
  rw [compBundleMap_apply]
  exact norm_mk _ _

/-- The transport along a bundle map whose fibre maps have norm at most `C`, with `C ≥ 0`, almost
everywhere has norm at most `C`. -/
theorem norm_compBundleMap_le (hψ : MeasurePreserving ψ ν μ)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C) (hC₀ : 0 ≤ C)
    (hC : ∀ᵐ y ∂ν, ‖A y‖ ≤ C) : ‖compBundleMap p hψ A hA hAC‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC₀ fun f ↦ by
    have h := norm_compBundleMapₗ_le hψ hA hAC hC f
    rwa [max_eq_left hC₀, compBundleMapₗ_apply, ← compBundleMap_apply] at h

/-- If the fibre maps have norm at most `C` almost everywhere, then transport along them increases
norms at most by the factor `C`. The sign of `C` is not restricted: a negative `C` is possible only
if the measures vanish. -/
theorem norm_compBundleMap_apply_le (hψ : MeasurePreserving ψ ν μ)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C)
    (hC : ∀ᵐ y ∂ν, ‖A y‖ ≤ C) (f : LpSection 𝕜 F E p μ) :
    ‖compBundleMap p hψ A hA hAC f‖ ≤ C * ‖f‖ := by
  rcases le_or_gt 0 C with hC₀ | hC₀
  · exact (compBundleMap p hψ A hA hAC).le_of_opNorm_le (norm_compBundleMap_le hψ hA hAC hC₀ hC) f
  · have hν : ν = 0 := ae_eq_bot.1 <| eventually_false_iff_eq_bot.1 <|
      hC.mono fun y hy ↦ ((norm_nonneg (A y)).trans hy).not_gt hC₀
    have hμ : μ = 0 := by rw [← hψ.map_eq, hν, Measure.map_zero]
    have hf : f = 0 := (ext_iff _ _).2 (eventually_bot.filter_mono (ae_eq_bot.2 hμ).le)
    rw [hf, map_zero, norm_zero, norm_zero, mul_zero]

/-- **The norm of the operator of a bundle map** is at most the essential supremum of the norms of
the fibre maps. The essential supremum is finite, so its real value loses nothing. -/
theorem norm_compBundleMap_le_essSup (hψ : MeasurePreserving ψ ν μ)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C) :
    ‖compBundleMap p hψ A hA hAC‖ ≤ (essSup (fun y ↦ ‖A y‖ₑ) ν).toReal := by
  have ⟨C, hC⟩ := hAC
  have hfin : essSup (fun y ↦ ‖A y‖ₑ) ν ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top : ENNReal.ofReal C ≠ ∞)
      (essSup_le_of_ae_le _ ?_)
    filter_upwards [hC] with y hy
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hy
  refine norm_compBundleMap_le hψ hA hAC ENNReal.toReal_nonneg ?_
  filter_upwards [ENNReal.ae_le_essSup (μ := ν) fun y ↦ ‖A y‖ₑ] with y hy
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hfin hy

/-- Bundle maps covering the same map that agree almost everywhere induce the same operator. -/
theorem compBundleMap_congr {A₂ : ∀ y, E (ψ y) →L[𝕜] E' y} (hψ : MeasurePreserving ψ ν μ)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C)
    (hA₂ : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A₂) (hA₂C : ∃ C, ∀ᵐ y ∂ν, ‖A₂ y‖ ≤ C)
    (h : ∀ᵐ y ∂ν, A y = A₂ y) :
    compBundleMap p hψ A hA hAC = compBundleMap p hψ A₂ hA₂ hA₂C := by
  refine ContinuousLinearMap.ext fun f ↦ ext _ _ ?_
  filter_upwards [coeFn_compBundleMap hψ hA hAC f, coeFn_compBundleMap hψ hA₂ hA₂C f, h]
    with y h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- **Functoriality.** Transport along `A` covering `ψ` followed by transport along `A₂` covering
`ψ₂` is transport along the composite bundle map `z ↦ A₂ z ∘ A (ψ₂ z)` covering `ψ ∘ ψ₂`. -/
theorem compBundleMap_comp {ψ₂ : P → N} (hψ : MeasurePreserving ψ ν μ)
    (hψ₂ : MeasurePreserving ψ₂ ρ ν) (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A)
    (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C) {A₂ : ∀ z, E' (ψ₂ z) →L[𝕜] E'' z}
    (hA₂ : AEStronglyMeasurableBundleMap 𝕜 F' F'' ψ₂ ρ A₂) (hA₂C : ∃ C, ∀ᵐ z ∂ρ, ‖A₂ z‖ ≤ C) :
    (compBundleMap p hψ₂ A₂ hA₂ hA₂C).comp (compBundleMap p hψ A hA hAC) =
      compBundleMap p (hψ.comp hψ₂) (fun z ↦ (A₂ z).comp (A (ψ₂ z)))
        (hA₂.comp hA hψ₂.quasiMeasurePreserving)
        (exists_ae_norm_comp_le hψ₂.quasiMeasurePreserving hAC hA₂C) := by
  refine ContinuousLinearMap.ext fun f ↦ (ext_iff _ _).2 ?_
  filter_upwards [coeFn_compBundleMap hψ₂ hA₂ hA₂C (compBundleMap p hψ A hA hAC f),
    hψ₂.quasiMeasurePreserving.ae (coeFn_compBundleMap hψ hA hAC f),
    coeFn_compBundleMap (hψ.comp hψ₂) (hA₂.comp hA hψ₂.quasiMeasurePreserving)
      (exists_ae_norm_comp_le hψ₂.quasiMeasurePreserving hAC hA₂C) f] with z h₁ h₂ h₃
  -- The two sides differ by unfolding `ψ ∘ ψ₂` inside the fibre, which `rw` cannot reach.
  rw [ContinuousLinearMap.comp_apply, h₁, h₂, h₃]
  rfl

/-- Transport along the identity bundle map is the identity. -/
@[simp]
theorem compBundleMap_id :
    compBundleMap p (MeasurePreserving.id μ) (fun x ↦ ContinuousLinearMap.id 𝕜 (E x))
      (.id 𝕜 F E μ) ⟨1, ae_of_all _ fun _ ↦ ContinuousLinearMap.norm_id_le⟩ =
      ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F E p μ) := by
  refine ContinuousLinearMap.ext fun f ↦ (ext_iff _ _).2 ?_
  filter_upwards [coeFn_compBundleMap (MeasurePreserving.id μ) (.id 𝕜 F E μ)
    ⟨1, ae_of_all _ fun _ ↦ ContinuousLinearMap.norm_id_le⟩ f] with x hx
  simp only [hx, ContinuousLinearMap.id_apply, id_eq]

/-! ### Invertible bundle maps -/

section Invertible

variable {ψ' : M → N} {B : ∀ x, E' (ψ' x) →L[𝕜] E x}

/-- Transport along `A` followed by transport along `B` is the identity when `B` undoes `A`
fibrewise. -/
private theorem compBundleMap_compBundleMap (hψ : MeasurePreserving ψ ν μ)
    (hψ' : MeasurePreserving ψ' μ ν) (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A)
    (hB : AEStronglyMeasurableBundleMap 𝕜 F' F ψ' μ B) (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C)
    (hBC : ∃ C, ∀ᵐ x ∂μ, ‖B x‖ ≤ C)
    (hBA : ∀ (s : ∀ x, E x) x, B x (A (ψ' x) (s (ψ (ψ' x)))) = s x) (f : LpSection 𝕜 F E p μ) :
    compBundleMap p hψ' B hB hBC (compBundleMap p hψ A hA hAC f) = f :=
  (ext_iff _ _).2 <| by
    filter_upwards [coeFn_compBundleMap hψ' hB hBC (compBundleMap p hψ A hA hAC f),
      hψ'.quasiMeasurePreserving.ae (coeFn_compBundleMap hψ hA hAC f)] with x h₁ h₂
    rw [h₁, h₂]
    exact hBA f x

variable (p) in
/-- **Transport along an invertible bundle map.** Let `A y : E (ψ y) →L[𝕜] E' y` cover a
measure-preserving map `ψ` from `ν` to `μ` and `B x : E' (ψ' x) →L[𝕜] E x` cover a
measure-preserving map `ψ'` from `μ` to `ν`, both a.e.-strongly measurable and of essentially
bounded norm, such that transporting any section along `A` and then along `B`, or along `B` and then
along `A`, gives it back. Then transport along `A` is a continuous linear equivalence
`Lᵖ(E, μ) ≃L[𝕜] Lᵖ(E', ν)` with inverse transport along `B`. For `ψ = ψ' = id` the data are
continuous linear equivalences `G x : E x ≃L[𝕜] E' x`, with `A x = G x` and `B x = (G x)⁻¹`. -/
def compBundleMapEquivL (hψ : MeasurePreserving ψ ν μ) (hψ' : MeasurePreserving ψ' μ ν)
    (A : ∀ y, E (ψ y) →L[𝕜] E' y) (B : ∀ x, E' (ψ' x) →L[𝕜] E x)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A)
    (hB : AEStronglyMeasurableBundleMap 𝕜 F' F ψ' μ B)
    (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C) (hBC : ∃ C, ∀ᵐ x ∂μ, ‖B x‖ ≤ C)
    (hBA : ∀ (s : ∀ x, E x) x, B x (A (ψ' x) (s (ψ (ψ' x)))) = s x)
    (hAB : ∀ (t : ∀ y, E' y) y, A y (B (ψ y) (t (ψ' (ψ y)))) = t y) :
    LpSection 𝕜 F E p μ ≃L[𝕜] LpSection 𝕜 F' E' p ν :=
  .ofContinuousLinearMap (compBundleMap p hψ A hA hAC) (compBundleMap p hψ' B hB hBC)
    (ContinuousLinearMap.ext <| compBundleMap_compBundleMap hψ' hψ hB hA hBC hAC hAB)
    (ContinuousLinearMap.ext <| compBundleMap_compBundleMap hψ hψ' hA hB hAC hBC hBA)

variable (hψ : MeasurePreserving ψ ν μ) (hψ' : MeasurePreserving ψ' μ ν)
  (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν A)
  (hB : AEStronglyMeasurableBundleMap 𝕜 F' F ψ' μ B)
  (hAC : ∃ C, ∀ᵐ y ∂ν, ‖A y‖ ≤ C) (hBC : ∃ C, ∀ᵐ x ∂μ, ‖B x‖ ≤ C)
  (hBA : ∀ (s : ∀ x, E x) x, B x (A (ψ' x) (s (ψ (ψ' x)))) = s x)
  (hAB : ∀ (t : ∀ y, E' y) y, A y (B (ψ y) (t (ψ' (ψ y)))) = t y)

/-- The equivalence of `(A, B)` is transport along `A`. -/
@[simp]
theorem coe_compBundleMapEquivL :
    ⇑(compBundleMapEquivL p hψ hψ' A B hA hB hAC hBC hBA hAB) = compBundleMap p hψ A hA hAC :=
  (rfl)

/-- The inverse of the equivalence of `(A, B)` is transport along `B`. -/
@[simp]
theorem coe_compBundleMapEquivL_symm :
    ⇑(compBundleMapEquivL p hψ hψ' A B hA hB hAC hBC hBA hAB).symm =
      compBundleMap p hψ' B hB hBC :=
  (rfl)

/-- The image of `f` under the equivalence of `(A, B)` is `y ↦ A y (f (ψ y))`, almost
everywhere. -/
theorem coeFn_compBundleMapEquivL (f : LpSection 𝕜 F E p μ) :
    ∀ᵐ y ∂ν, compBundleMapEquivL p hψ hψ' A B hA hB hAC hBC hBA hAB f y = A y (f (ψ y)) :=
  coeFn_compBundleMap hψ hA hAC f

/-- The image of `t` under the inverse of the equivalence of `(A, B)` is `x ↦ B x (t (ψ' x))`,
almost everywhere. -/
theorem coeFn_compBundleMapEquivL_symm (t : LpSection 𝕜 F' E' p ν) :
    ∀ᵐ x ∂μ, (compBundleMapEquivL p hψ hψ' A B hA hB hAC hBC hBA hAB).symm t x =
      B x (t (ψ' x)) :=
  coeFn_compBundleMap hψ' hB hBC t

/-- If the maps `A y` have norm at most `C` almost everywhere, then the equivalence of `(A, B)`
increases norms at most by the factor `C`. -/
theorem norm_compBundleMapEquivL_apply_le (hC : ∀ᵐ y ∂ν, ‖A y‖ ≤ C)
    (f : LpSection 𝕜 F E p μ) :
    ‖compBundleMapEquivL p hψ hψ' A B hA hB hAC hBC hBA hAB f‖ ≤ C * ‖f‖ :=
  norm_compBundleMap_apply_le hψ hA hAC hC f

/-- If the inverse maps `B x` have norm at most `C` almost everywhere, then the equivalence of
`(A, B)` decreases norms at most by the factor `C`. -/
theorem norm_le_mul_norm_compBundleMapEquivL_apply (hC : ∀ᵐ x ∂μ, ‖B x‖ ≤ C)
    (f : LpSection 𝕜 F E p μ) :
    ‖f‖ ≤ C * ‖compBundleMapEquivL p hψ hψ' A B hA hB hAC hBC hBA hAB f‖ :=
  (congrArg norm (compBundleMap_compBundleMap hψ hψ' hA hB hAC hBC hBA f)).symm.trans_le <|
    norm_compBundleMap_apply_le hψ' hB hBC hC _

/-- The inverse of the equivalence of `(A, B)` is the equivalence of `(B, A)`. -/
theorem compBundleMapEquivL_symm :
    (compBundleMapEquivL p hψ hψ' A B hA hB hAC hBC hBA hAB).symm =
      compBundleMapEquivL p hψ' hψ B A hB hA hBC hAC hAB hBA :=
  ContinuousLinearEquiv.ext <| by rw [coe_compBundleMapEquivL_symm, coe_compBundleMapEquivL]

end Invertible

/-! ### Isometric bundle maps -/

variable {A : ∀ y, E (ψ y) →ₗᵢ[𝕜] E' y}

variable (p) in
/-- **Transport along an isometric bundle map.** An a.e.-strongly measurable bundle map of linear
isometries `A y : E (ψ y) →ₗᵢ[𝕜] E' y`, covering a measure-preserving map `ψ` from `ν` to `μ`,
induces the linear isometry `s ↦ (y ↦ A y (s (ψ y)))` from `Lᵖ(E, μ)` to `Lᵖ(E', ν)`. -/
def compBundleMapₗᵢ (hψ : MeasurePreserving ψ ν μ) (A : ∀ y, E (ψ y) →ₗᵢ[𝕜] E' y)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν fun y ↦ (A y).toContinuousLinearMap) :
    LpSection 𝕜 F E p μ →ₗᵢ[𝕜] LpSection 𝕜 F' E' p ν where
  toLinearMap := (compBundleMap p hψ _ hA (exists_ae_norm_toContinuousLinearMap_le A)).toLinearMap
  norm_map' f := by
    rw [ContinuousLinearMap.coe_coe, norm_compBundleMap_apply, norm_def,
      ← eLpNorm_comp_measurePreserving f.aestronglyMeasurable_norm hψ]
    simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map,
      Function.comp_def]

@[simp]
theorem coe_compBundleMapₗᵢ (hψ : MeasurePreserving ψ ν μ)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν fun y ↦ (A y).toContinuousLinearMap) :
    ⇑(compBundleMapₗᵢ p hψ A hA) =
      compBundleMap p hψ _ hA (exists_ae_norm_toContinuousLinearMap_le A) :=
  (rfl)

theorem coeFn_compBundleMapₗᵢ (hψ : MeasurePreserving ψ ν μ)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν fun y ↦ (A y).toContinuousLinearMap)
    (f : LpSection 𝕜 F E p μ) :
    ∀ᵐ y ∂ν, compBundleMapₗᵢ p hψ A hA f y = A y (f (ψ y)) :=
  coeFn_compBundleMap hψ hA (exists_ae_norm_toContinuousLinearMap_le A) f

/-- **Functoriality** of transport along isometric bundle maps: transport along `A` covering `ψ`
followed by transport along `A₂` covering `ψ₂` is transport along `z ↦ A₂ z ∘ A (ψ₂ z)`. -/
theorem compBundleMapₗᵢ_comp {ψ₂ : P → N} (hψ : MeasurePreserving ψ ν μ)
    (hψ₂ : MeasurePreserving ψ₂ ρ ν)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν fun y ↦ (A y).toContinuousLinearMap)
    {A₂ : ∀ z, E' (ψ₂ z) →ₗᵢ[𝕜] E'' z}
    (hA₂ : AEStronglyMeasurableBundleMap 𝕜 F' F'' ψ₂ ρ fun z ↦ (A₂ z).toContinuousLinearMap) :
    (compBundleMapₗᵢ p hψ₂ A₂ hA₂).comp (compBundleMapₗᵢ p hψ A hA) =
      compBundleMapₗᵢ p (hψ.comp hψ₂) (fun z ↦ (A₂ z).comp (A (ψ₂ z)))
        (hA₂.comp hA hψ₂.quasiMeasurePreserving) :=
  LinearIsometry.ext fun f ↦ DFunLike.congr_fun (compBundleMap_comp hψ hψ₂ hA
    (exists_ae_norm_toContinuousLinearMap_le A) hA₂ (exists_ae_norm_toContinuousLinearMap_le A₂)) f

/-- Transport along the identity isometric bundle map is the identity. -/
@[simp]
theorem compBundleMapₗᵢ_id :
    compBundleMapₗᵢ p (MeasurePreserving.id μ) (fun x ↦ (LinearIsometry.id : E x →ₗᵢ[𝕜] E x))
      (.id 𝕜 F E μ) = LinearIsometry.id :=
  LinearIsometry.ext fun f ↦ DFunLike.congr_fun compBundleMap_id f

variable {ψ' : M → N} {B : ∀ x, E' (ψ' x) →ₗᵢ[𝕜] E x}

/-- Transport along `A` followed by transport along `B` is the identity when `B` undoes `A`
fibrewise. -/
private theorem compBundleMapₗᵢ_compBundleMapₗᵢ (hψ : MeasurePreserving ψ ν μ)
    (hψ' : MeasurePreserving ψ' μ ν)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν fun y ↦ (A y).toContinuousLinearMap)
    (hB : AEStronglyMeasurableBundleMap 𝕜 F' F ψ' μ fun x ↦ (B x).toContinuousLinearMap)
    (hBA : ∀ (s : ∀ x, E x) x, B x (A (ψ' x) (s (ψ (ψ' x)))) = s x) (f : LpSection 𝕜 F E p μ) :
    compBundleMapₗᵢ p hψ' B hB (compBundleMapₗᵢ p hψ A hA f) = f := by
  rw [coe_compBundleMapₗᵢ, coe_compBundleMapₗᵢ]
  exact compBundleMap_compBundleMap hψ hψ' hA hB _ _ hBA f

variable (p) in
/-- **The unitary of a bundle isomorphism.** Let `A y : E (ψ y) →ₗᵢ[𝕜] E' y` cover a
measure-preserving map `ψ` from `ν` to `μ` and `B x : E' (ψ' x) →ₗᵢ[𝕜] E x` cover a
measure-preserving map `ψ'` from `μ` to `ν`, both a.e.-strongly measurable, such that transporting
any section along `A` and then along `B`, or along `B` and then along `A`, gives it back. Then
transport along `A` is a linear isometric equivalence `Lᵖ(E, μ) ≃ₗᵢ[𝕜] Lᵖ(E', ν)` with inverse
transport along `B`; for `p = 2` it is a unitary operator. -/
def compBundleMapEquiv (hψ : MeasurePreserving ψ ν μ) (hψ' : MeasurePreserving ψ' μ ν)
    (A : ∀ y, E (ψ y) →ₗᵢ[𝕜] E' y) (B : ∀ x, E' (ψ' x) →ₗᵢ[𝕜] E x)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν fun y ↦ (A y).toContinuousLinearMap)
    (hB : AEStronglyMeasurableBundleMap 𝕜 F' F ψ' μ fun x ↦ (B x).toContinuousLinearMap)
    (hBA : ∀ (s : ∀ x, E x) x, B x (A (ψ' x) (s (ψ (ψ' x)))) = s x)
    (hAB : ∀ (t : ∀ y, E' y) y, A y (B (ψ y) (t (ψ' (ψ y)))) = t y) :
    LpSection 𝕜 F E p μ ≃ₗᵢ[𝕜] LpSection 𝕜 F' E' p ν where
  toLinearEquiv := LinearEquiv.ofLinearMap (compBundleMapₗᵢ p hψ A hA).toLinearMap
    (compBundleMapₗᵢ p hψ' B hB).toLinearMap
    (LinearMap.ext <| compBundleMapₗᵢ_compBundleMapₗᵢ hψ' hψ hB hA hAB)
    (LinearMap.ext <| compBundleMapₗᵢ_compBundleMapₗᵢ hψ hψ' hA hB hBA)
  norm_map' := (compBundleMapₗᵢ p hψ A hA).norm_map

variable (hψ : MeasurePreserving ψ ν μ) (hψ' : MeasurePreserving ψ' μ ν)
  (hA : AEStronglyMeasurableBundleMap 𝕜 F F' ψ ν fun y ↦ (A y).toContinuousLinearMap)
  (hB : AEStronglyMeasurableBundleMap 𝕜 F' F ψ' μ fun x ↦ (B x).toContinuousLinearMap)
  (hBA : ∀ (s : ∀ x, E x) x, B x (A (ψ' x) (s (ψ (ψ' x)))) = s x)
  (hAB : ∀ (t : ∀ y, E' y) y, A y (B (ψ y) (t (ψ' (ψ y)))) = t y)

@[simp]
theorem coe_compBundleMapEquiv :
    ⇑(compBundleMapEquiv p hψ hψ' A B hA hB hBA hAB) = compBundleMapₗᵢ p hψ A hA :=
  (rfl)

@[simp]
theorem coe_compBundleMapEquiv_symm :
    ⇑(compBundleMapEquiv p hψ hψ' A B hA hB hBA hAB).symm = compBundleMapₗᵢ p hψ' B hB :=
  (rfl)

theorem coeFn_compBundleMapEquiv (f : LpSection 𝕜 F E p μ) :
    ∀ᵐ y ∂ν, compBundleMapEquiv p hψ hψ' A B hA hB hBA hAB f y = A y (f (ψ y)) :=
  coeFn_compBundleMapₗᵢ hψ hA f

theorem coeFn_compBundleMapEquiv_symm (t : LpSection 𝕜 F' E' p ν) :
    ∀ᵐ x ∂μ, (compBundleMapEquiv p hψ hψ' A B hA hB hBA hAB).symm t x = B x (t (ψ' x)) :=
  coeFn_compBundleMapₗᵢ hψ' hB t

/-- The inverse of the isometric equivalence of `(A, B)` is the isometric equivalence of
`(B, A)`. -/
theorem compBundleMapEquiv_symm :
    (compBundleMapEquiv p hψ hψ' A B hA hB hBA hAB).symm =
      compBundleMapEquiv p hψ' hψ B A hB hA hAB hBA :=
  LinearIsometryEquiv.ext fun _ ↦ by rw [coe_compBundleMapEquiv_symm, coe_compBundleMapEquiv]

/-- The isometric equivalence of the identity bundle isomorphism is the identity. -/
@[simp]
theorem compBundleMapEquiv_refl :
    compBundleMapEquiv p (MeasurePreserving.id μ) (MeasurePreserving.id μ)
      (fun x ↦ (LinearIsometry.id : E x →ₗᵢ[𝕜] E x)) (fun _ ↦ LinearIsometry.id)
      (.id 𝕜 F E μ) (.id 𝕜 F E μ) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) = LinearIsometryEquiv.refl 𝕜 (LpSection 𝕜 F E p μ) :=
  LinearIsometryEquiv.ext fun f ↦ DFunLike.congr_fun compBundleMapₗᵢ_id f

/-- Composing the isometric equivalences of `(A, B)` and `(A₂, B₂)` gives the isometric
equivalence of the composite bundle isomorphism `(z ↦ A₂ z ∘ A (ψ₂ z), x ↦ B x ∘ B₂ (ψ' x))`. -/
theorem compBundleMapEquiv_trans {ψ₂ : P → N} {ψ₂' : N → P} (hψ₂ : MeasurePreserving ψ₂ ρ ν)
    (hψ₂' : MeasurePreserving ψ₂' ν ρ) {A₂ : ∀ z, E' (ψ₂ z) →ₗᵢ[𝕜] E'' z}
    {B₂ : ∀ y, E'' (ψ₂' y) →ₗᵢ[𝕜] E' y}
    (hA₂ : AEStronglyMeasurableBundleMap 𝕜 F' F'' ψ₂ ρ fun z ↦ (A₂ z).toContinuousLinearMap)
    (hB₂ : AEStronglyMeasurableBundleMap 𝕜 F'' F' ψ₂' ν fun y ↦ (B₂ y).toContinuousLinearMap)
    (hBA₂ : ∀ (t : ∀ y, E' y) y, B₂ y (A₂ (ψ₂' y) (t (ψ₂ (ψ₂' y)))) = t y)
    (hAB₂ : ∀ (u : ∀ z, E'' z) z, A₂ z (B₂ (ψ₂ z) (u (ψ₂' (ψ₂ z)))) = u z) :
    (compBundleMapEquiv p hψ hψ' A B hA hB hBA hAB).trans
        (compBundleMapEquiv p hψ₂ hψ₂' A₂ B₂ hA₂ hB₂ hBA₂ hAB₂) =
      compBundleMapEquiv p (hψ.comp hψ₂) (hψ₂'.comp hψ') (fun z ↦ (A₂ z).comp (A (ψ₂ z)))
        (fun x ↦ (B x).comp (B₂ (ψ' x)))
        (hA₂.comp hA hψ₂.quasiMeasurePreserving)
        (hB.comp hB₂ hψ'.quasiMeasurePreserving)
        (fun s x ↦ (congrArg (B x) (hBA₂ (fun y ↦ A y (s (ψ y))) (ψ' x))).trans (hBA s x))
        (fun u z ↦ (congrArg (A₂ z) (hAB (fun y ↦ B₂ y (u (ψ₂' y))) (ψ₂ z))).trans
          (hAB₂ u z)) :=
  LinearIsometryEquiv.ext fun f ↦ DFunLike.congr_fun (compBundleMapₗᵢ_comp hψ hψ₂ hA hA₂) f

/-! ### Trivial bundles -/

variable (p) in
/-- For trivial bundles and identity fibre maps, transport along a measure-preserving map `ψ` is
composition with `ψ`: under the identification `TauCeti.LpSection.trivialEquiv` of `Lᵖ` sections
of a trivial bundle with `Lp`, it is Mathlib's `MeasureTheory.Lp.compMeasurePreservingₗᵢ`. -/
theorem trivialEquiv_compBundleMapₗᵢ_id (hψ : MeasurePreserving ψ ν μ)
    (f : LpSection 𝕜 F (Trivial M F) p μ) :
    trivialEquiv 𝕜 p ν (compBundleMapₗᵢ p hψ (fun _ ↦ LinearIsometry.id)
      ((isContinuousBundleMap_trivial_id 𝕜 F ψ).aestronglyMeasurableBundleMap
        hψ.aemeasurable) f) =
      Lp.compMeasurePreservingₗᵢ 𝕜 ψ hψ (trivialEquiv 𝕜 p μ f) := by
  have hid := (isContinuousBundleMap_trivial_id 𝕜 F ψ).aestronglyMeasurableBundleMap
    hψ.aemeasurable
  refine Lp.ext ?_
  filter_upwards [coeFn_trivialEquiv (compBundleMapₗᵢ p hψ (fun _ ↦ LinearIsometry.id) hid f),
    coeFn_compBundleMapₗᵢ hψ hid f,
    Lp.coeFn_compMeasurePreserving (trivialEquiv 𝕜 p μ f) hψ,
    hψ.quasiMeasurePreserving.ae (coeFn_trivialEquiv f)] with y h₁ h₂ h₃ h₄
  rw [h₁, h₂, LinearIsometry.id_apply, ← h₄]
  exact h₃.symm

end LpSection

end LpSection

end TauCeti
