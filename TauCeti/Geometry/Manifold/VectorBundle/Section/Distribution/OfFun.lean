/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Pushforward
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial.BundleTest
import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial.Topology
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Distribution densities of locally integrable functions on manifolds and their pushforward

Let `X` be a boundaryless manifold modelled on a finite-dimensional space, with a measure `μ` on
its Borel sets. The continuous linear functionals on the scalar tests on `X`, the compactly
supported smooth real functions (`TauCeti.BundleTest I ℝ (Bundle.Trivial X ℝ)`), are the
distribution densities on `X`. A locally integrable function `f : X → W` with values in a normed
space defines one, the density `f μ`

`s ↦ ∫ x, s x • f x ∂μ`

(`TauCeti.BundleTest.ofFun`, `TauCeti.BundleTest.ofFun_apply`). It is continuous for the test
topology because on the tests supported in a fixed compact set `K` it factors through the sup norm
on `C(K, ℝ)`, against which integration with the weight `f` is bounded. Following Mathlib's
`Distribution.ofFun`, the functional is zero when `f` is not locally integrable. This is the
manifold counterpart of `Distribution.ofFun` for distributions on open subsets of a normed space;
the scalar tests carry no density factor, so the measure `μ` is part of the data.

The support of `f μ` lies in the closed support of `f`
(`TauCeti.BundleTest.dsupport_ofFun_subset_tsupport`). On a `σ`-compact manifold `f` vanishes
almost everywhere off the support of `f μ`
(`TauCeti.BundleTest.ae_eq_zero_of_notMem_dsupport_ofFun`), by the fundamental lemma of the
calculus of variations on manifolds (`IsOpen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero`).
For a continuous `f` and a measure charging every nonempty open set, the two supports agree
(`TauCeti.BundleTest.dsupport_ofFun`).

These densities are what the pushforward along smooth maps
(`TauCeti.BundleTest.pushforward`, defined for every map proper on the support) acts on. If the
smooth map `Φ : X → Y` is proper on the support of `f μ`, then for every scalar test `s` on `Y`
the function `x ↦ s (Φ x) • f x` is integrable although `s ∘ Φ` need not have compact support
(`TauCeti.BundleTest.IsProperOnSupport.integrable_comp_smul`), and

`⟨Φ_* (f μ), s⟩ = ∫ x, s (Φ x) • f x ∂μ`

(`TauCeti.BundleTest.pushforward_ofFun_apply`). Two cases are singled out:

* **Constant maps.** Pushing `f μ` forward along the constant map with value `c` gives the point
  mass at `c` weighted by the total mass `∫ f dμ`
  (`TauCeti.BundleTest.pushforward_const_ofFun`). Thus a smooth compactly supported density of
  total mass one, whose wave front set is empty, is pushed forward to `δ_c`: the critical points
  of the map create singularities. On the other hand, for a measure charging every nonempty open
  set, a nonzero constant density on a noncompact manifold has no pushforward to a point, since
  the constant map is not proper on its support
  (`TauCeti.BundleTest.not_isProperOnSupport_ofFun_const_const`).
* **Integration over the fibres.** On a product `X × Y` with a product measure `μ × ν`, pushing
  the density `f (μ × ν)` forward along the first projection gives the density of its fibre
  integral `x ↦ ∫ y, f (x, y) ∂ν` (`TauCeti.BundleTest.pushforward_fst_ofFun`), whenever the
  projection is proper on the support of `f (μ × ν)`, for instance when `f` has compact support
  (`TauCeti.BundleTest.isProperOnSupport_ofFun_of_hasCompactSupport`).

These are the manifold forms of `Distribution.pushforward_ofFun_apply`,
`Distribution.pushforward_const_ofFun` and `Distribution.pushforward_fst_ofFun`.

## Main declarations

* `TauCeti.BundleTest.ofFun`: the distribution density `f μ` of a locally integrable function.
* `TauCeti.BundleTest.ofFun_apply`, `TauCeti.BundleTest.ofFun_eq_zero`: its values.
* `TauCeti.BundleTest.ofFun_add`, `TauCeti.BundleTest.ofFun_neg`, `TauCeti.BundleTest.ofFun_smul`:
  linearity in the function.
* `TauCeti.BundleTest.ofFun_congr_ae`, `TauCeti.BundleTest.ofFun_injective`: the density determines
  the function up to equality almost everywhere.
* `TauCeti.BundleTest.dsupport_ofFun_subset_tsupport`,
  `TauCeti.BundleTest.ae_eq_zero_of_notMem_dsupport_ofFun`, `TauCeti.BundleTest.dsupport_ofFun`:
  its support.
* `TauCeti.BundleTest.pushforward_ofFun_apply`: the pushforward of a density.
* `TauCeti.BundleTest.pushforward_const_ofFun`: pushforward along a constant map.
* `TauCeti.BundleTest.pushforward_fst_ofFun`: integration over the fibres of a projection.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities on manifolds) and §8.2 (the pushforward of a
  distribution along a map proper on its support, before Theorem 8.2.13).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, §3
  (pushforward along maps proper on the support).
-/

public noncomputable section

open Bundle Set Filter Function TopologicalSpace ContMDiffSection MeasureTheory
open scoped ContDiff Manifold Topology CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {μ : Measure X} {f : X → W}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] in
/-- **Integrability against a test.** The product `x ↦ s x • f x` of a scalar test `s` with a
locally integrable function `f` is integrable. -/
theorem integrable_smul (s : BundleTest I ℝ (Trivial X ℝ)) (hf : LocallyIntegrable f μ) :
    Integrable (fun x ↦ s x • f x) μ :=
  hf.integrable_smul_left_of_hasCompactSupport s.continuous s.isCompact_tsupport

/-- The linear functional `s ↦ ∫ x, s x • f x ∂μ` on scalar tests. -/
private def ofFunLinearMap (hf : LocallyIntegrable f μ) :
    BundleTest I ℝ (Trivial X ℝ) →ₗ[ℝ] W where
  toFun s := ∫ x, s x • f x ∂μ
  map_add' s t := by
    simp only [add_apply, add_smul]
    exact integral_add (integrable_smul s hf) (integrable_smul t hf)
  map_smul' a s := by
    simp only [smul_apply, smul_assoc, RingHom.id_apply]
    exact integral_smul a _

section Continuity

variable [I.Boundaryless]

attribute [local instance] ContMDiffMap.manifoldWeakWhitneyTopology

/-- Integration against a locally integrable function is continuous on the scalar tests: on the
tests supported in a compact set `K` it is integration against the weight `f` on `K`, which is
bounded for the sup norm on `C(K, ℝ)`. -/
private theorem continuous_ofFunLinearMap (hf : LocallyIntegrable f μ) :
    Continuous (ofFunLinearMap (I := I) hf) := by
  let := frameTopology (I := I) (n := ∞) (fun x : X ↦ trivializationAt ℝ (Trivial X ℝ) x)
    (fun x ↦ ⟨_, (trivializationAt ℝ (Trivial X ℝ) x).open_baseSet⟩) fun _ ↦ subset_rfl
  refine (continuous_iff_continuous_comp _).2 fun K ↦ ?_
  have hK := K.isCompact.measurableSet
  -- Restricting a test supported in `K` to `K` is continuous for the sup norm on `C(K, ℝ)`.
  have hC : Continuous fun σ : supportedIn I ℝ ∞ (Trivial X ℝ) K ↦
      (ContinuousMap.ofClass (trivialEquiv σ.val : C^∞⟮I, X; ℝ⟯)).restrict (K : Set X) :=
    (ContinuousMap.continuous_restrict _).comp
      (ContMDiffMap.continuous_toContinuousMap_manifoldWeakWhitney.comp
        (continuous_trivialEquiv_frameTopology.comp continuous_subtypeVal))
  have hfK : Integrable (fun x : (K : Set X) ↦ f x) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hK).1 (hf.integrableOn_isCompact K.isCompact)
  refine (((ContinuousLinearMap.lsmul ℝ ℝ).continuousMapIntegralCLM hfK).continuous.comp
    hC).congr fun σ ↦ ?_
  simp only [comp_apply, ContinuousLinearMap.continuousMapIntegralCLM_apply,
    ContinuousMap.restrict_apply, ContinuousLinearMap.lsmul_apply]
  refine (integral_subtype_comap hK fun x ↦ (trivialEquiv σ.val : C^∞⟮I, X; ℝ⟯) x • f x).trans ?_
  -- Off `K` the test vanishes.
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).trans ?_
  · simp [σ.val.eq_zero_of_notMem_tsupport fun h ↦ hx (mem_supportedIn.1 σ.property h)]
  · simp [ofFunLinearMap, ofSupportedIn_apply]

open scoped Classical in
variable (I) in
/-- **The distribution density** `f μ` of a function `f : X → W` and a measure `μ` on a manifold:
the continuous linear functional `s ↦ ∫ x, s x • f x ∂μ` on the scalar tests on `X`
(`TauCeti.BundleTest.ofFun_apply`). Following Mathlib's `Distribution.ofFun`, it is zero when `f`
is not locally integrable (`TauCeti.BundleTest.ofFun_eq_zero`). -/
def ofFun (f : X → W) (μ : Measure X) : BundleTest I ℝ (Trivial X ℝ) →L_c[ℝ] W :=
  if hf : LocallyIntegrable f μ then
    { toLinearMap := ofFunLinearMap hf
      cont := continuous_ofFunLinearMap hf }
  else 0

/-- The values of the distribution density of a locally integrable function. -/
theorem ofFun_apply (hf : LocallyIntegrable f μ) (s : BundleTest I ℝ (Trivial X ℝ)) :
    ofFun I f μ s = ∫ x, s x • f x ∂μ := by
  simp only [ofFun, hf, ↓reduceDIte]
  rfl

/-- The distribution density of a function which is not locally integrable is zero. -/
theorem ofFun_eq_zero (hf : ¬LocallyIntegrable f μ) : ofFun I f μ = 0 := by
  simp only [ofFun, hf, ↓reduceDIte]

open scoped Classical in
/-- The values of the distribution density, by cases on local integrability. -/
@[grind =]
theorem ofFun_apply_eq_ite (s : BundleTest I ℝ (Trivial X ℝ)) :
    ofFun I f μ s = if LocallyIntegrable f μ then ∫ x, s x • f x ∂μ else 0 := by
  split_ifs with hf
  · exact ofFun_apply hf s
  · simp [ofFun_eq_zero hf]

/-- The distribution density of the zero function is zero. -/
@[simp, grind =]
theorem ofFun_zero : ofFun I (0 : X → W) μ = 0 := by
  ext s
  rw [ofFun_apply (f := 0) locallyIntegrable_zero]
  simp

/-- The distribution density only depends on the function up to equality almost everywhere. -/
theorem ofFun_congr_ae {g : X → W} (h : f =ᵐ[μ] g) : ofFun I f μ = ofFun I g μ := by
  by_cases hf : LocallyIntegrable f μ
  · ext s
    rw [ofFun_apply hf, ofFun_apply (hf.congr h)]
    exact integral_congr_ae (h.mono fun x hx ↦ by simp [hx])
  · rw [ofFun_eq_zero hf, ofFun_eq_zero fun hg ↦ hf (hg.congr h.symm)]

/-- The distribution density is additive in locally integrable functions. -/
@[simp]
theorem ofFun_add {g : X → W} (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ) :
    ofFun I (f + g) μ = ofFun I f μ + ofFun I g μ := by
  ext s
  simp only [_root_.add_apply, ofFun_apply hf, ofFun_apply hg,
    ofFun_apply (hf.add hg), Pi.add_apply, smul_add]
  exact integral_add (integrable_smul s hf) (integrable_smul s hg)

/-- The distribution density of `-f` is the negative of that of `f`. -/
@[simp]
theorem ofFun_neg : ofFun I (-f) μ = -ofFun I f μ := by
  by_cases hf : LocallyIntegrable f μ
  · ext s
    simp [ofFun_apply hf, ofFun_apply hf.neg, integral_neg]
  · rw [ofFun_eq_zero hf, ofFun_eq_zero (by simpa using hf), neg_zero]

/-- The distribution density is homogeneous for real scalars. -/
@[simp]
theorem ofFun_smul (c : ℝ) : ofFun I (c • f) μ = c • ofFun I f μ := by
  by_cases hf : LocallyIntegrable f μ
  · ext s
    simp only [_root_.smul_apply, ofFun_apply (hf.smul c), ofFun_apply hf,
      ← integral_smul, Pi.smul_apply, smul_comm c]
  · by_cases hc : c = 0
    · simp [hc]
    · rw [ofFun_eq_zero hf, ofFun_eq_zero (by simpa [hc] using hf), smul_zero]

/-- **The support of a density** lies in the closed support of the function. -/
theorem dsupport_ofFun_subset_tsupport : dsupport ⇑(ofFun I f μ) ⊆ tsupport f := by
  by_cases hf : LocallyIntegrable f μ
  · refine compl_subset_compl.1 fun x hx ↦ (notMem_dsupport_iff.2 ⟨_,
      (isClosed_tsupport f).isOpen_compl, hx, isVanishingOn_iff.2 fun s hs ↦ ?_⟩)
    -- A test supported off the support of `f` kills `f` pointwise.
    rw [ofFun_apply hf]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : s y = 0
    · simp [hy]
    · simp [image_eq_zero_of_notMem_tsupport (hs (subset_closure hy))]
  · simp [ofFun_eq_zero hf, dsupport_zero]

/-- A density of a compactly supported function has compact support, so every continuous map is
proper on its support. -/
theorem isProperOnSupport_ofFun_of_hasCompactSupport {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hf : HasCompactSupport f) {Φ : X → Y} (hΦ : Continuous Φ) :
    IsProperOnSupport ⇑(ofFun I f μ) Φ :=
  isProperOnSupport_of_isCompact_dsupport
    (hf.of_isClosed_subset (isClosed_dsupport _) dsupport_ofFun_subset_tsupport) hΦ

variable [SigmaCompactSpace X] [CompleteSpace W]

/-- **A function vanishes off the support of its density**, almost everywhere. -/
theorem ae_eq_zero_of_notMem_dsupport_ofFun (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, x ∉ dsupport ⇑(ofFun I f μ) → f x = 0 := by
  refine (isClosed_dsupport _).isOpen_compl.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
    (hf.locallyIntegrableOn _) fun g hg hgc hgU ↦ ?_
  -- `g` is a test supported off the support of `f μ`, on which `f μ` vanishes.
  let s := ofHasCompactSupport I ⟨g, hg⟩ (by rwa [ContMDiffMap.coeFn_mk])
  have hs (x : X) : s x = g x :=
    (ofHasCompactSupport_apply _ _ x).trans (congrFun (ContMDiffMap.coeFn_mk g hg) x)
  have hsg : {x | s x ≠ 0} = support g := Set.ext fun x ↦ by simp [hs]
  have h : ofFun I f μ s = 0 :=
    map_eq_zero_of_disjoint_dsupport _ (by rw [hsg]; exact subset_compl_iff_disjoint_right.1 hgU)
  rwa [ofFun_apply hf, funext hs] at h

/-- **A density determines its function** almost everywhere: locally integrable functions with
the same density agree almost everywhere. -/
theorem ofFun_injective {g : X → W} (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ)
    (h : ofFun I f μ = ofFun I g μ) : f =ᵐ[μ] g := by
  have h0 : ofFun I (f - g) μ = 0 := by
    rw [sub_eq_add_neg, ofFun_add hf hg.neg, ofFun_neg, h, add_neg_cancel]
  refine (sub_ae_eq_zero _ _).1 ?_
  filter_upwards [ae_eq_zero_of_notMem_dsupport_ofFun (I := I) (hf.sub hg)] with x hx
  exact hx (by simp [h0, dsupport_zero])

/-- **The support of the density of a continuous function** is the closed support of the function,
when the measure charges every nonempty open set. -/
theorem dsupport_ofFun [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ] (hf : Continuous f) :
    dsupport ⇑(ofFun I f μ) = tsupport f := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H X
  have hU := (isClosed_dsupport ⇑(ofFun I f μ)).isOpen_compl
  -- `f` vanishes almost everywhere off the support of `f μ`, hence everywhere there by continuity.
  have h : EqOn f 0 (dsupport ⇑(ofFun I f μ))ᶜ :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2
      (ae_eq_zero_of_notMem_dsupport_ofFun hf.locallyIntegrable)) hU hf.continuousOn
      continuousOn_const
  refine dsupport_ofFun_subset_tsupport.antisymm
    (closure_minimal (fun x hx ↦ ?_) (isClosed_dsupport _))
  by_contra hxT
  exact hx (h hxT)

/-- **A nonzero constant density on a noncompact manifold cannot be pushed to a point**, for a
measure charging every nonempty open set: the constant map is not proper on its support, which is
the whole manifold. For instance the pushforward of the constant density on `ℝ` to a point is not
defined. -/
theorem not_isProperOnSupport_ofFun_const_const [NoncompactSpace X] [μ.IsOpenPosMeasure]
    [IsLocallyFiniteMeasure μ] {v : W} (hv : v ≠ 0) {Y : Type*} [TopologicalSpace Y] (c : Y) :
    ¬IsProperOnSupport ⇑(ofFun I (fun _ : X ↦ v) μ) fun _ : X ↦ c := by
  intro h
  have hc := h.isCompact (isCompact_singleton (x := c))
  rw [preimage_const_of_mem rfl, inter_univ, dsupport_ofFun continuous_const, _root_.tsupport,
    support_const hv, closure_univ] at hc
  exact noncompact_univ X hc

end Continuity

/-! ### The pushforward of a density -/

section Pushforward

variable [I.Boundaryless] [SigmaCompactSpace X] [CompleteSpace W]
  {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
  [IsManifold J ∞ Y] {Φ : C^∞⟮I, X; J, Y⟯}

/-- Near the support of `f μ` over the support of `s`, the cutoff `χ` is one, and off the support
of `f μ` the function `f` vanishes almost everywhere, so cutting off does not change
`(s ∘ Φ) • f` almost everywhere. -/
private theorem ae_cutoffCompCLM_smul_eq (hf : LocallyIntegrable f μ)
    {s : BundleTest J ℝ (Trivial Y ℝ)} {χ : C^∞⟮I, X; ℝ⟯} (hχc : HasCompactSupport χ)
    (hχ : ∀ᶠ x in 𝓝ˢ (dsupport ⇑(ofFun I f μ) ∩ Φ ⁻¹' closure {y | s y ≠ 0}), χ x = 1) :
    (fun x ↦ cutoffCompCLM χ hχc Φ s x • f x) =ᵐ[μ] fun x ↦ s (Φ x) • f x := by
  filter_upwards [ae_eq_zero_of_notMem_dsupport_ofFun (I := I) hf] with x hx
  by_cases hxT : x ∈ dsupport ⇑(ofFun I f μ)
  · rw [(cutoffCompCLM_eventuallyEq hχc Φ s hχ hxT).self_of_nhds]
  · simp [hx hxT]

/-- If `Φ` is proper on the support of the density `f μ`, the function `x ↦ s (Φ x) • f x` is
integrable for every scalar test `s` on `Y`, although `s ∘ Φ` need not have compact support. -/
theorem IsProperOnSupport.integrable_comp_smul (hT : IsProperOnSupport ⇑(ofFun I f μ) Φ)
    (hf : LocallyIntegrable f μ) (s : BundleTest J ℝ (Trivial Y ℝ)) :
    Integrable (fun x ↦ s (Φ x) • f x) μ :=
  let ⟨_, hχc, hχ⟩ := hT.exists_eventually_eq_one s.isCompact_tsupport
  (integrable_smul _ hf).congr (ae_cutoffCompCLM_smul_eq hf hχc hχ)

/-- **The pushforward of a density.** If `f` is locally integrable and `Φ` is proper on the
support of the density `f μ`, its pushforward pairs a scalar test `s` on `Y` with `f` through
`s ∘ Φ`:

`⟨Φ_* (f μ), s⟩ = ∫ x, s (Φ x) • f x ∂μ`.

The integrand is integrable by `TauCeti.BundleTest.IsProperOnSupport.integrable_comp_smul`. -/
theorem pushforward_ofFun_apply (hf : LocallyIntegrable f μ)
    (hT : IsProperOnSupport ⇑(ofFun I f μ) Φ) (s : BundleTest J ℝ (Trivial Y ℝ)) :
    pushforward (ofFun I f μ) Φ hT s = ∫ x, s (Φ x) • f x ∂μ := by
  obtain ⟨χ, hχc, hχ⟩ := hT.exists_eventually_eq_one s.isCompact_tsupport
  rw [pushforward_apply_eq_cutoffCompCLM hT s hχc hχ, ofFun_apply hf]
  exact integral_congr_ae (ae_cutoffCompCLM_smul_eq hf hχc hχ)

/-- **Pushforward of a density along a constant map.** Pushing the density `f μ` forward along the
constant map with value `c` gives the point mass at `c` weighted by the total mass `∫ f dμ`. For
instance a smooth compactly supported density of total mass one is pushed forward to the point
mass `δ_c`, although its wave front set is empty. -/
theorem pushforward_const_ofFun (hf : LocallyIntegrable f μ) (c : Y)
    (hT : IsProperOnSupport ⇑(ofFun I f μ) (ContMDiffMap.const c : C^∞⟮I, X; J, Y⟯)) :
    pushforward (ofFun I f μ) (ContMDiffMap.const c) hT =
      delta (I := J) (F := ℝ) (V := Trivial Y ℝ) c
        (ContinuousLinearMap.toSpanSingleton ℝ (∫ x, f x ∂μ)) := by
  ext s
  simp only [pushforward_ofFun_apply hf hT, ContMDiffMap.const_apply, delta_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  exact integral_smul (s c) f

end Pushforward

/-! ### Integration over the fibres -/

section Fibre

variable [I.Boundaryless] [SigmaCompactSpace X] [CompleteSpace W]
  {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}
  [SFinite μ] [SFinite ν] {f : X × Y → W}

omit [SFinite μ] in
/-- The fibre integral `x ↦ ∫ y, f (x, y) ∂ν` of a density proper over `X` is locally integrable:
over a compact set `K` it is the fibre integral of `(χ ∘ fst) • f` for a cutoff `χ` equal to one
near `K`, which is integrable. -/
private theorem locallyIntegrable_integral_fst (hf : LocallyIntegrable f (μ.prod ν))
    (hT : IsProperOnSupport ⇑(ofFun (I.prod J) f (μ.prod ν)) (ContMDiffMap.fst : C^∞⟮I.prod J,
      X × Y; I, X⟯)) :
    LocallyIntegrable (fun x ↦ ∫ y, f (x, y) ∂ν) μ := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H X
  refine (locallyIntegrable_iff (μ := μ)).2 fun K hK ↦ ?_
  obtain ⟨χ, hχc, hχ⟩ := hK.exists_contMDiffMap_one_nhds_hasCompactSupport I
  have h := (hT.integrable_comp_smul hf (ofHasCompactSupport I χ hχc)).integral_prod_left
  refine h.integrableOn.congr_fun (fun x hx ↦ ?_) hK.measurableSet
  simp [hχ.self_of_nhdsSet x hx]

/-- **Integration over the fibres.** Pushing the density `f (μ × ν)` on `X × Y` forward along the
first projection gives the density of its fibre integral `x ↦ ∫ y, f (x, y) ∂ν`, provided the
projection is proper on the support of `f (μ × ν)`, for example when `f` has compact support
(`TauCeti.BundleTest.isProperOnSupport_ofFun_of_hasCompactSupport`). -/
theorem pushforward_fst_ofFun (hf : LocallyIntegrable f (μ.prod ν))
    (hT : IsProperOnSupport ⇑(ofFun (I.prod J) f (μ.prod ν)) (ContMDiffMap.fst : C^∞⟮I.prod J,
      X × Y; I, X⟯)) :
    pushforward (ofFun (I.prod J) f (μ.prod ν)) ContMDiffMap.fst hT =
      ofFun I (fun x ↦ ∫ y, f (x, y) ∂ν) μ := by
  ext s
  rw [pushforward_ofFun_apply hf hT, ofFun_apply (locallyIntegrable_integral_fst hf hT),
    integral_prod _ (hT.integrable_comp_smul hf s)]
  simp only [ContMDiffMap.fst_apply]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ integral_smul (s x) fun y ↦ f (x, y))

end Fibre

end TauCeti.BundleTest
