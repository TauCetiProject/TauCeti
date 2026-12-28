/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.MeasureTheory.Function.LpSection.BundleMap
public import TauCeti.MeasureTheory.Function.LpSection.LpSMul
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bounded operators on `Lᵖ` sections from essentially bounded measurable bundle maps

Let `E` and `E'` be vector bundles over the same base `B`, whose fibres carry norms varying
continuously over the total spaces, and let `A x : E x →L[𝕜] E' x` be a family of continuous linear
maps, a *bundle map*. Applied pointwise, `A` sends a section `s` of `E` to the section
`x ↦ A x (s x)` of `E'`.

For this to act on `Lᵖ` sections, `A` need not be continuous. It is enough that it is measurable in
charts (`TauCeti.AEStronglyMeasurableBundleMap`): for every vector `v` of the model fibre and every
pair of atlas charts, the coordinates of `A` applied to the vector with coordinates `v` are
a.e.-strongly measurable. Equivalently, `A` sends a.e.-strongly measurable sections to a.e.-strongly
measurable sections (`TauCeti.aestronglyMeasurableBundleMap_iff_forall_section`), a description that
does not mention charts. If in addition `‖A x‖ ≤ C` for almost every `x`, then `A` induces a bounded
operator `Lᵖ(E, μ) → Lᵖ(E', μ)` of norm at most `C`, for every `1 ≤ p ≤ ∞`
(`TauCeti.LpSection.bundleMapL`), and

* its norm is at most the essential supremum of `‖A x‖`
  (`TauCeti.LpSection.norm_bundleMapL_le_essSup`);
* composition of operators is fibrewise composition
  (`TauCeti.LpSection.bundleMapL_comp`);
* for `p = 2` and fibres with inner products, its adjoint is the operator of the fibrewise adjoints
  `x ↦ (A x)†` (`TauCeti.LpSection.adjoint_bundleMapL`), when `E` has finite rank.

Multiplication by an essentially bounded scalar function `φ` is the operator of the bundle map
`x ↦ φ x • id` (`TauCeti.LpSection.bundleMapL_smul_id`). For a bundle map that is continuous in
charts the operator is the transport `TauCeti.LpSection.compBundleMap` over the identity of the base
(`TauCeti.LpSection.bundleMapL_eq_compBundleMap`), which in turn allows bundle maps covering a
measure-preserving map of bases.

## Main definitions

* `TauCeti.AEStronglyMeasurableBundleMap 𝕜 F F' μ A`: measurability in charts of a bundle map.
* `TauCeti.LpSection.bundleMapL`: the bounded operator on `Lᵖ` sections induced by an essentially
  bounded measurable bundle map.

## Main results

* `TauCeti.AEStronglyMeasurableBundleMap.comp`, `TauCeti.AEStronglyMeasurableBundleMap.adjoint`:
  composites and fibrewise adjoints of measurable bundle maps are measurable.
* `TauCeti.LpSection.norm_bundleMapL_le`: the norm is at most an essential bound of `‖A x‖`.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., §10.2.3, for the `L²` spaces
  of sections.
* M. Reed, B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*, §XIII.16
  (decomposable operators).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Module
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {𝕜 B F F' F'' : Type*} [RCLike 𝕜] [TopologicalSpace B] [MeasurableSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup F''] [NormedSpace 𝕜 F'']
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
  {E'' : B → Type*} [TopologicalSpace (TotalSpace F'' E'')] [∀ x, NormedAddCommGroup (E'' x)]
  {p : ℝ≥0∞} {μ : Measure B}

section Normed

variable [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [∀ x, NormedSpace 𝕜 (E' x)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  [∀ x, NormedSpace 𝕜 (E'' x)] [FiberBundle F'' E''] [VectorBundle 𝕜 F'' E'']
  {A : ∀ x, E x →L[𝕜] E' x}

/-! ### Measurable bundle maps -/

variable (𝕜 F F') in
/-- A family of continuous linear maps `A x : E x →L[𝕜] E' x`, a bundle map over the identity of
the base, is *a.e.-strongly measurable* for the measure `μ` on the base when, for every atlas chart
`e` of `E`, every atlas chart `e'` of `E'` and every vector `v` of the model fibre of `E`, the
coordinates in `e'` of `A x` applied to the vector of `E x` with coordinates `v` in `e` are
a.e.-strongly measurable for `μ` restricted to the set where both charts are defined. -/
def AEStronglyMeasurableBundleMap (μ : Measure B) (A : ∀ x, E x →L[𝕜] E' x) : Prop :=
  ∀ (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    (e' : Trivialization F' (π F' E')) [MemTrivializationAtlas e'] (v : F),
    AEStronglyMeasurable (fun x ↦ e'.continuousLinearMapAt 𝕜 x (A x (e.symmL 𝕜 x v)))
      (μ.restrict (e.baseSet ∩ e'.baseSet))

theorem aestronglyMeasurableBundleMap_iff :
    AEStronglyMeasurableBundleMap 𝕜 F F' μ A ↔
      ∀ (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
        (e' : Trivialization F' (π F' E')) [MemTrivializationAtlas e'] (v : F),
        AEStronglyMeasurable (fun x ↦ e'.continuousLinearMapAt 𝕜 x (A x (e.symmL 𝕜 x v)))
          (μ.restrict (e.baseSet ∩ e'.baseSet)) :=
  Iff.rfl

variable [OpensMeasurableSpace B] [SecondCountableTopology B]

/-- A bundle map continuous in charts is a.e.-strongly measurable for every measure. -/
theorem IsContinuousBundleMap.aestronglyMeasurableBundleMap
    (hA : IsContinuousBundleMap 𝕜 F F' id A) : AEStronglyMeasurableBundleMap 𝕜 F F' μ A := by
  intro e _ e' _ v
  have h := isContinuousBundleMap_iff.1 hA e e' v
  rw [preimage_id] at h
  exact h.aestronglyMeasurable (e.open_baseSet.inter e'.open_baseSet).measurableSet

/-- An a.e.-strongly measurable bundle map sends a.e.-strongly measurable sections to a.e.-strongly
measurable sections. -/
theorem AEStronglyMeasurableSection.bundleMap_apply {s : ∀ x, E x}
    (hs : AEStronglyMeasurableSection 𝕜 F μ s) (hA : AEStronglyMeasurableBundleMap 𝕜 F F' μ A) :
    AEStronglyMeasurableSection 𝕜 F' μ (fun x ↦ A x (s x)) := by
  cases isEmpty_or_nonempty B
  · exact .of_isEmpty _
  obtain ⟨b, hb⟩ := FiberBundle.exists_iUnion_baseSet_trivializationAt_eq_univ F E (B := B)
  refine .mk fun e' _ ↦ ?_
  have hcover : e'.baseSet = ⋃ n, (trivializationAt F E (b n)).baseSet ∩ e'.baseSet := by
    rw [← iUnion_inter, hb, univ_inter]
  rw [hcover, aestronglyMeasurable_iUnion_iff]
  intro n
  -- Where the charts `e` and `e'` are both defined, the coordinates of `x ↦ A x (s x)` in `e'` are
  -- the chart expression of `A` at the coordinates of `s` in `e`; the chart expression is
  -- continuous in the vector and measurable in the point.
  set e := trivializationAt F E (b n)
  have hc : AEStronglyMeasurable (fun x ↦ e.continuousLinearMapAt 𝕜 x (s x))
      (μ.restrict (e.baseSet ∩ e'.baseSet)) :=
    (hs.aestronglyMeasurable_continuousLinearMapAt e).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
  refine (hc.apply_of_forall_of_continuousAt
    (g := fun x w ↦ e'.continuousLinearMapAt 𝕜 x (A x (e.symmL 𝕜 x w))) (fun w ↦ hA e e' w)
    (ae_of_all _ fun x ↦ ((e'.continuousLinearMapAt 𝕜 x).continuous.comp
      ((A x).continuous.comp (e.symmL 𝕜 x).continuous)).continuousAt)).congr ?_
  filter_upwards [ae_restrict_mem (e.open_baseSet.inter e'.open_baseSet).measurableSet] with x hx
  rw [e.symmL_continuousLinearMapAt hx.1]

/-- **Measurability of a bundle map, without charts**: a bundle map is a.e.-strongly measurable
exactly when it sends a.e.-strongly measurable sections to a.e.-strongly measurable sections. -/
theorem aestronglyMeasurableBundleMap_iff_forall_section :
    AEStronglyMeasurableBundleMap 𝕜 F F' μ A ↔ ∀ s : ∀ x, E x,
      AEStronglyMeasurableSection 𝕜 F μ s →
        AEStronglyMeasurableSection 𝕜 F' μ (fun x ↦ A x (s x)) :=
  ⟨fun hA _ hs ↦ hs.bundleMap_apply hA, fun h e _ e' _ v ↦
    ((h _ (e.aestronglyMeasurableSection_symmL v)).aestronglyMeasurable_continuousLinearMapAt
      e').mono_measure (Measure.restrict_mono inter_subset_right le_rfl)⟩

namespace AEStronglyMeasurableBundleMap

variable (𝕜 F E μ) in
/-- The identity bundle map is a.e.-strongly measurable. -/
protected theorem id :
    AEStronglyMeasurableBundleMap 𝕜 F F μ (fun x ↦ ContinuousLinearMap.id 𝕜 (E x)) :=
  aestronglyMeasurableBundleMap_iff_forall_section.2 fun _ hs ↦ hs

/-- The fibrewise composite of a.e.-strongly measurable bundle maps is a.e.-strongly measurable. -/
protected theorem comp {A₂ : ∀ x, E' x →L[𝕜] E'' x}
    (hA₂ : AEStronglyMeasurableBundleMap 𝕜 F' F'' μ A₂)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' μ A) :
    AEStronglyMeasurableBundleMap 𝕜 F F'' μ (fun x ↦ A₂ x ∘L A x) :=
  aestronglyMeasurableBundleMap_iff_forall_section.2 fun _ hs ↦
    (hs.bundleMap_apply hA).bundleMap_apply hA₂

/-- The product of an a.e.-strongly measurable scalar function and an a.e.-strongly measurable
bundle map is an a.e.-strongly measurable bundle map. -/
protected theorem smul {φ : B → 𝕜} (hφ : AEStronglyMeasurable φ μ)
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' μ A) :
    AEStronglyMeasurableBundleMap 𝕜 F F' μ (fun x ↦ φ x • A x) :=
  aestronglyMeasurableBundleMap_iff_forall_section.2 fun _ hs ↦ (hs.bundleMap_apply hA).smul hφ

end AEStronglyMeasurableBundleMap

/-! ### The operator on `Lᵖ` sections -/

variable [ContinuousFiberNorm F E] [ContinuousFiberNorm F' E'] [ContinuousFiberNorm F'' E'']
  {C : ℝ}

omit [ContinuousFiberNorm F E] in
/-- An essentially bounded measurable bundle map sends sections with `p`-integrable fibre norm to
sections with `p`-integrable fibre norm. -/
theorem memLp_norm_bundleMap_apply (hA : AEStronglyMeasurableBundleMap 𝕜 F F' μ A)
    (hAC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) {s : ∀ x, E x} (hs : AEStronglyMeasurableSection 𝕜 F μ s)
    (hsp : MemLp (fun x ↦ ‖s x‖) p μ) : MemLp (fun x ↦ ‖A x (s x)‖) p μ := by
  refine hsp.of_le_mul (c := C) (hs.bundleMap_apply hA).aestronglyMeasurable_norm ?_
  filter_upwards [hAC] with x hx
  rw [norm_norm, norm_norm]
  exact (A x).le_of_opNorm_le hx _

namespace LpSection

/-- The operator `s ↦ (x ↦ A x (s x))` on `Lᵖ` sections, as a linear map. -/
private def bundleMapₗ (A : ∀ x, E x →L[𝕜] E' x) (hA : AEStronglyMeasurableBundleMap 𝕜 F F' μ A)
    (hAC : ∃ C, ∀ᵐ x ∂μ, ‖A x‖ ≤ C) : LpSection 𝕜 F E p μ →ₗ[𝕜] LpSection 𝕜 F' E' p μ where
  toFun f := mk (fun x ↦ A x (f x)) (f.aestronglyMeasurableSection.bundleMap_apply hA)
    (memLp_norm_bundleMap_apply hA hAC.choose_spec f.aestronglyMeasurableSection f.memLp_norm)
  map_add' f g := by
    rw [mk_add, mk_eq_mk_iff]
    filter_upwards [coeFn_add f g] with x hx
    rw [hx, map_add]
  map_smul' c f := by
    rw [RingHom.id_apply, mk_smul, mk_eq_mk_iff]
    filter_upwards [coeFn_smul f c] with x hx
    rw [hx, map_smul]

private theorem bundleMapₗ_apply (hA : AEStronglyMeasurableBundleMap 𝕜 F F' μ A)
    (hAC : ∃ C, ∀ᵐ x ∂μ, ‖A x‖ ≤ C) (f : LpSection 𝕜 F E p μ) :
    bundleMapₗ A hA hAC f =
      mk (fun x ↦ A x (f x)) (f.aestronglyMeasurableSection.bundleMap_apply hA)
        (memLp_norm_bundleMap_apply hA hAC.choose_spec f.aestronglyMeasurableSection
          f.memLp_norm) :=
  rfl

/-- If the fibre maps have norm at most `C ≥ 0` almost everywhere, applying them to a section
multiplies its norm by at most `C`. -/
private theorem norm_bundleMapₗ_le (hA : AEStronglyMeasurableBundleMap 𝕜 F F' μ A)
    (hAC : ∃ C, ∀ᵐ x ∂μ, ‖A x‖ ≤ C) (hC₀ : 0 ≤ C) (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C)
    (f : LpSection 𝕜 F E p μ) : ‖bundleMapₗ A hA hAC f‖ ≤ C * ‖f‖ := by
  have hle : eLpNorm (fun x ↦ ‖A x (f x)‖) p μ ≤
      ENNReal.ofReal C * eLpNorm (fun x ↦ ‖f x‖) p μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (f.aestronglyMeasurableSection.bundleMap_apply hA).aestronglyMeasurable_norm ?_ p
    filter_upwards [hC] with x hx
    rw [norm_norm, norm_norm]
    exact (A x).le_of_opNorm_le hx _
  calc ‖bundleMapₗ A hA hAC f‖ = (eLpNorm (fun x ↦ ‖A x (f x)‖) p μ).toReal := by
        rw [bundleMapₗ_apply, norm_mk]
    _ ≤ (ENNReal.ofReal C * eLpNorm (fun x ↦ ‖f x‖) p μ).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.memLp_norm.eLpNorm_ne_top) hle
    _ = C * ‖f‖ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀, norm_def]

variable [Fact (1 ≤ p)]

variable (p) in
/-- **The operator of an essentially bounded bundle map.** An a.e.-strongly measurable bundle map
`A x : E x →L[𝕜] E' x` whose fibre maps have essentially bounded norm induces the bounded operator
`s ↦ (x ↦ A x (s x))` from `Lᵖ(E, μ)` to `Lᵖ(E', μ)`. -/
def bundleMapL (A : ∀ x, E x →L[𝕜] E' x) (hA : AEStronglyMeasurableBundleMap 𝕜 F F' μ A)
    (hAC : ∃ C, ∀ᵐ x ∂μ, ‖A x‖ ≤ C) : LpSection 𝕜 F E p μ →L[𝕜] LpSection 𝕜 F' E' p μ :=
  -- As for `compBundleMap`, the bound is supplied by a tactic to keep unification from unfolding
  -- the normed group structure of `LpSection`.
  (bundleMapₗ A hA hAC).mkContinuous (max hAC.choose 0) fun f ↦ by
    exact norm_bundleMapₗ_le hA hAC (le_max_right _ _)
      (hAC.choose_spec.mono fun _ hx ↦ hx.trans (le_max_left _ _)) f

variable (hA : AEStronglyMeasurableBundleMap 𝕜 F F' μ A) (hAC : ∃ C, ∀ᵐ x ∂μ, ‖A x‖ ≤ C)

private theorem bundleMapL_apply (f : LpSection 𝕜 F E p μ) :
    bundleMapL p A hA hAC f =
      mk (fun x ↦ A x (f x)) (f.aestronglyMeasurableSection.bundleMap_apply hA)
        (memLp_norm_bundleMap_apply hA hAC.choose_spec f.aestronglyMeasurableSection
          f.memLp_norm) :=
  (rfl)

/-- The image of the class of `s` under the operator of `A` is the class of `x ↦ A x (s x)`. -/
@[simp]
theorem bundleMapL_mk {s : ∀ x, E x} (hs : AEStronglyMeasurableSection 𝕜 F μ s)
    (hsp : MemLp (fun x ↦ ‖s x‖) p μ) :
    bundleMapL p A hA hAC (mk s hs hsp) = mk (fun x ↦ A x (s x)) (hs.bundleMap_apply hA)
      (memLp_norm_bundleMap_apply hA hAC.choose_spec hs hsp) := by
  rw [bundleMapL_apply, mk_eq_mk_iff]
  exact (coeFn_mk hs hsp).mono fun x hx ↦ by rw [hx]

/-- The image of `f` under the operator of `A` agrees almost everywhere with `x ↦ A x (f x)`. -/
theorem coeFn_bundleMapL (f : LpSection 𝕜 F E p μ) :
    ∀ᵐ x ∂μ, bundleMapL p A hA hAC f x = A x (f x) := by
  rw [bundleMapL_apply]
  exact coeFn_mk _ _

/-- The operator of a bundle map whose fibre maps have norm at most `C` almost everywhere has norm
at most `C`. -/
theorem norm_bundleMapL_le (hC₀ : 0 ≤ C) (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) :
    ‖bundleMapL p A hA hAC‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC₀ fun f ↦ by
    exact norm_bundleMapₗ_le hA hAC hC₀ hC f

/-- **The norm of the operator of a bundle map** is at most the essential supremum of the norms of
the fibre maps. The essential supremum is finite, so its real value loses nothing. -/
theorem norm_bundleMapL_le_essSup :
    ‖bundleMapL p A hA hAC‖ ≤ (essSup (fun x ↦ ‖A x‖ₑ) μ).toReal := by
  have ⟨C, hC⟩ := hAC
  have hfin : essSup (fun x ↦ ‖A x‖ₑ) μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top : ENNReal.ofReal C ≠ ∞)
      (essSup_le_of_ae_le _ ?_)
    filter_upwards [hC] with x hx
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx
  refine norm_bundleMapL_le hA hAC ENNReal.toReal_nonneg ?_
  filter_upwards [ENNReal.ae_le_essSup (μ := μ) fun x ↦ ‖A x‖ₑ] with x hx
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hfin hx

/-- Bundle maps that agree almost everywhere induce the same operator. -/
theorem bundleMapL_congr {A₂ : ∀ x, E x →L[𝕜] E' x}
    (hA₂ : AEStronglyMeasurableBundleMap 𝕜 F F' μ A₂) (hA₂C : ∃ C, ∀ᵐ x ∂μ, ‖A₂ x‖ ≤ C)
    (h : ∀ᵐ x ∂μ, A x = A₂ x) : bundleMapL p A hA hAC = bundleMapL p A₂ hA₂ hA₂C := by
  refine ContinuousLinearMap.ext fun f ↦ ext _ _ ?_
  filter_upwards [coeFn_bundleMapL hA hAC f, coeFn_bundleMapL hA₂ hA₂C f, h] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- The operator of the identity bundle map is the identity. -/
@[simp]
theorem bundleMapL_id :
    bundleMapL p (fun x ↦ ContinuousLinearMap.id 𝕜 (E x)) (.id 𝕜 F E μ)
      ⟨1, ae_of_all _ fun _ ↦ ContinuousLinearMap.norm_id_le⟩ =
      ContinuousLinearMap.id 𝕜 (LpSection 𝕜 F E p μ) := by
  refine ContinuousLinearMap.ext fun f ↦ ext _ _ ?_
  filter_upwards [coeFn_bundleMapL (AEStronglyMeasurableBundleMap.id 𝕜 F E μ)
    ⟨1, ae_of_all _ fun _ ↦ ContinuousLinearMap.norm_id_le⟩ f] with x hx
  rw [hx, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

/-- **Composition of operators of bundle maps** is the operator of the fibrewise composite. -/
theorem bundleMapL_comp {A₂ : ∀ x, E' x →L[𝕜] E'' x}
    (hA₂ : AEStronglyMeasurableBundleMap 𝕜 F' F'' μ A₂) (hA₂C : ∃ C, ∀ᵐ x ∂μ, ‖A₂ x‖ ≤ C) :
    bundleMapL p A₂ hA₂ hA₂C ∘L bundleMapL p A hA hAC =
      bundleMapL p (fun x ↦ A₂ x ∘L A x) (hA₂.comp hA)
        (exists_ae_norm_comp_le (ψ := id) (ψ₂ := id) (.id μ) hAC hA₂C) := by
  -- CHECK: `exists_ae_norm_comp_le` is stated for bundle maps covering `ψ` and `ψ₂`; at `id` its
  -- types agree with those here after unfolding `id`.
  have hAA₂ : ∃ C, ∀ᵐ x ∂μ, ‖A₂ x ∘L A x‖ ≤ C :=
    exists_ae_norm_comp_le (ψ := id) (ψ₂ := id) (.id μ) hAC hA₂C
  refine ContinuousLinearMap.ext fun f ↦ ext _ _ ?_
  filter_upwards [coeFn_bundleMapL hA₂ hA₂C (bundleMapL p A hA hAC f), coeFn_bundleMapL hA hAC f,
    coeFn_bundleMapL (hA₂.comp hA) hAA₂ f] with x h₁ h₂ h₃
  rw [ContinuousLinearMap.comp_apply, h₁, h₂, h₃, ContinuousLinearMap.comp_apply]

/-- For a bundle map that is continuous in charts, the operator is the transport
`TauCeti.LpSection.compBundleMap` along the bundle map, covering the identity of the base. -/
theorem bundleMapL_eq_compBundleMap (hA₀ : IsContinuousBundleMap 𝕜 F F' id A) :
    bundleMapL p A hA₀.aestronglyMeasurableBundleMap hAC =
      compBundleMap p (MeasurePreserving.id μ) A hA₀ hAC := by
  refine ContinuousLinearMap.ext fun f ↦ ext _ _ ?_
  filter_upwards [coeFn_bundleMapL hA₀.aestronglyMeasurableBundleMap hAC f,
    coeFn_compBundleMap (MeasurePreserving.id μ) hA₀ hAC f] with x h₁ h₂
  exact h₁.trans h₂.symm

omit [TopologicalSpace B] [OpensMeasurableSpace B] [SecondCountableTopology B] in
/-- The multiple by an `L^∞` function of the identity bundle map is essentially bounded. -/
theorem exists_ae_norm_smul_id_le (φ : Lp 𝕜 ∞ μ) :
    ∃ C, ∀ᵐ x ∂μ, ‖φ x • ContinuousLinearMap.id 𝕜 (E x)‖ ≤ C := by
  refine ⟨‖φ‖, (Lp.ae_norm_le_norm_top φ).mono fun x hx ↦ ?_⟩
  calc ‖φ x • ContinuousLinearMap.id 𝕜 (E x)‖
      = ‖φ x‖ * ‖ContinuousLinearMap.id 𝕜 (E x)‖ := norm_smul _ _
    _ ≤ ‖φ x‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
    _ ≤ ‖φ‖ := by rwa [mul_one]

/-- Multiplication by an essentially bounded function `φ` is the operator of the bundle map
`x ↦ φ x • id`. -/
theorem bundleMapL_smul_id (φ : Lp 𝕜 ∞ μ) :
    bundleMapL p (fun x ↦ φ x • ContinuousLinearMap.id 𝕜 (E x))
      ((AEStronglyMeasurableBundleMap.id 𝕜 F E μ).smul (Lp.aestronglyMeasurable φ))
      (exists_ae_norm_smul_id_le φ) = lpSMulL 𝕜 F E p μ φ := by
  refine ContinuousLinearMap.ext fun f ↦ ext _ _ ?_
  filter_upwards [coeFn_bundleMapL
    ((AEStronglyMeasurableBundleMap.id 𝕜 F E μ).smul (Lp.aestronglyMeasurable φ))
    (exists_ae_norm_smul_id_le φ) f, coeFn_lpSMul φ f] with x h₁ h₂
  rw [h₁, ContinuousLinearMap.lsmul_apply, h₂, _root_.smul_apply,
    ContinuousLinearMap.id_apply]

end LpSection

end Normed

/-! ### Fibrewise adjoints -/

section Inner

variable [∀ x, InnerProductSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [∀ x, InnerProductSpace 𝕜 (E' x)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  [∀ x, CompleteSpace (E x)] [∀ x, CompleteSpace (E' x)]
  [OpensMeasurableSpace B] [SecondCountableTopology B]
  [ContinuousFiberNorm F E] [ContinuousFiberNorm F' E'] {A : ∀ x, E x →L[𝕜] E' x}

/-- **The fibrewise adjoint of a measurable bundle map** out of a bundle of finite rank, for
continuous fibre metrics, is measurable. -/
protected theorem AEStronglyMeasurableBundleMap.adjoint [FiniteDimensional 𝕜 F]
    (hA : AEStronglyMeasurableBundleMap 𝕜 F F' μ A) :
    AEStronglyMeasurableBundleMap 𝕜 F' F μ (fun x ↦ ContinuousLinearMap.adjoint (A x)) := by
  refine aestronglyMeasurableBundleMap_iff_forall_section.2 fun t ht ↦ ?_
  -- In a measurable isometric frame `Φ` of `E`, the coordinates of `x ↦ (A x)† (t x)` are the
  -- inner products `⟪A x (Φ x (b i)), t x⟫` with the images of the frame vectors.
  obtain ⟨Φ, hΦ⟩ := exists_isMeasurableIsometricFrame F E (EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)))
    finrank_euclideanSpace_fin
  let b := EuclideanSpace.basisFun (Fin (finrank 𝕜 F)) 𝕜
  refine (isMeasurableIsometricFrame_iff.1 (hΦ μ) _).2 ?_
  have hcoord (i : Fin (finrank 𝕜 F)) :
      AEStronglyMeasurable (fun x ↦ ⟪A x (Φ x (b i)), t x⟫_𝕜 • b i) μ :=
    ((((hΦ μ).aestronglyMeasurableSection_apply (f := fun _ ↦ b i)
      aestronglyMeasurable_const).bundleMap_apply hA).aestronglyMeasurable_inner ht).smul_const
        (b i)
  refine (Finset.univ.aestronglyMeasurable_fun_sum fun i _ ↦ hcoord i).congr
    (.of_forall fun x ↦ ?_)
  calc ∑ i, ⟪A x (Φ x (b i)), t x⟫_𝕜 • b i
      = ∑ i, ⟪b i, (Φ x).symm (ContinuousLinearMap.adjoint (A x) (t x))⟫_𝕜 • b i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← LinearIsometryEquiv.inner_map_eq_flip, ContinuousLinearMap.adjoint_inner_right]
    _ = (Φ x).symm (ContinuousLinearMap.adjoint (A x) (t x)) := b.sum_repr' _

omit [TopologicalSpace B] [OpensMeasurableSpace B] [SecondCountableTopology B] in
/-- The fibrewise adjoint of an essentially bounded bundle map is essentially bounded, by the same
constants. -/
theorem exists_ae_norm_adjoint_le (hAC : ∃ C, ∀ᵐ x ∂μ, ‖A x‖ ≤ C) :
    ∃ C, ∀ᵐ x ∂μ, ‖ContinuousLinearMap.adjoint (A x)‖ ≤ C :=
  hAC.imp fun _ hC ↦ hC.mono fun x hx ↦ by rwa [LinearIsometryEquiv.norm_map]

namespace LpSection

variable [FiniteDimensional 𝕜 F] (hA : AEStronglyMeasurableBundleMap 𝕜 F F' μ A)
  (hAC : ∃ C, ∀ᵐ x ∂μ, ‖A x‖ ≤ C)

/-- For `L²` sections, `⟪A f, g⟫ = ⟪f, A† g⟫`, with `A†` the bundle map of fibrewise adjoints. -/
theorem inner_bundleMapL_left (f : LpSection 𝕜 F E 2 μ) (g : LpSection 𝕜 F' E' 2 μ) :
    ⟪bundleMapL 2 A hA hAC f, g⟫_𝕜 =
      ⟪f, bundleMapL 2 (fun x ↦ ContinuousLinearMap.adjoint (A x)) hA.adjoint
        (exists_ae_norm_adjoint_le hAC) g⟫_𝕜 := by
  rw [inner_def, inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bundleMapL hA hAC f,
    coeFn_bundleMapL hA.adjoint (exists_ae_norm_adjoint_le hAC) g] with x h₁ h₂
  rw [h₁, h₂, ContinuousLinearMap.adjoint_inner_right]

/-- **The adjoint of the operator of a bundle map** on `L²` sections is the operator of the
fibrewise adjoints. -/
theorem adjoint_bundleMapL [CompleteSpace (LpSection 𝕜 F' E' 2 μ)] :
    ContinuousLinearMap.adjoint (bundleMapL 2 A hA hAC) =
      bundleMapL 2 (fun x ↦ ContinuousLinearMap.adjoint (A x)) hA.adjoint
        (exists_ae_norm_adjoint_le hAC) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun g f ↦ ?_).symm
  have h := congrArg (starRingEnd 𝕜) (inner_bundleMapL_left hA hAC f g)
  rw [inner_conj_symm, inner_conj_symm] at h
  exact h.symm

end LpSection

end Inner

end TauCeti
