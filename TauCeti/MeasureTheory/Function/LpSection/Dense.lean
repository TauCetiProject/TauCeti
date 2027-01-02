/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.MeasureTheory.Function.LpSection.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Analysis.InnerProductSpace.Symmetric.Basic
import TauCeti.Geometry.Manifold.SmoothApprox.Lp
import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.MeasureTheory.Function.LpSection.Chart

/-!
# Density of compactly supported smooth sections in `Lᵖ` sections

Let `E → B` be a smooth vector bundle over `𝕜 = ℝ` or `ℂ` with finite-dimensional model fibre
`F` and continuous fibre norms, over a finite-dimensional, Hausdorff, second-countable real
manifold `B`, and let `μ` be a measure on the Borel sets of `B` that is finite on compact sets. A
compactly supported `C^n` section has continuous, compactly supported fibre norm, so it defines a
class in `Lᵖ(E, μ)` (`TauCeti.LpSection.ofCompactlySupported`) for every `p`. This file proves
that for `p < ∞` the classes of smooth ones are dense
(`TauCeti.LpSection.denseRange_ofCompactlySupported`), and that the map is injective as soon as `μ`
charges every nonempty open set (`TauCeti.LpSection.ofCompactlySupported_injective`): two
continuous sections that agree almost everywhere then agree everywhere. Without that hypothesis
the map has a kernel, the sections vanishing almost everywhere
(`TauCeti.LpSection.ofCompactlySupported_eq_zero_iff`); for the zero measure every section is in
it.

When the fibres carry inner products (fibre metrics), `Lᵖ(E, μ)` is complete in finite rank
(`TauCeti.LpSection.instCompleteSpace`), so it is then the completion of the compactly supported
smooth sections for the `Lᵖ` norm. The restriction `p < ∞` is needed: on `ℝ` with Lebesgue
measure, the indicator function of `[0, 1]` has `L^∞` distance at least `1 / 2` from every
continuous function.

## The approximation

A section `s` in `Lᵖ(E, μ)` is first cut down to a compact set `K`: approximating the scalar
function `x ↦ ‖s x‖` by a continuous compactly supported one (Mathlib's
`MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le`, for the regular measure `μ`) bounds
the `Lᵖ` norm of `s` off the support `K` of the approximation. Then `K` is covered by finitely
many compact sets, each inside the base set of an atlas chart `e`, and `s` on `K` is the sum of
its restrictions to measurable pieces of these sets. On a piece `A`, inside a compact `L` in the
base set of `e`, the coordinates `g = 1_A (e s)` of the piece lie in `Lᵖ(μ; F)`, as fibre norms
and the norm of `F` are uniformly comparable on compact subsets of the base set
(`Bundle.Trivialization.exists_norm_symm_le_and_norm_le_of_isCompact`,
`Bundle.Trivialization.memLp_coord_of_bound`). They are approximated in
`Lᵖ` by a smooth `g'` with topological support in an open `V ⊇ L` whose closure is compact and
contained in the base set (`MeasureTheory.MemLp.exists_contMDiff_tsupport_subset_eLpNorm_sub_le`).
The section `x ↦ e.symm x (g' x)`, extended by zero off the base set, is smooth
(`Bundle.Trivialization.contMDiff_section_symmL`) with compact support, and its distance to the
piece is at most a constant times the distance from `g` to `g'`.

## Main declarations

* `TauCeti.LpSection.ofCompactlySupported`: the classes of compactly supported `C^n` sections.
* `TauCeti.LpSection.denseRange_ofCompactlySupported`: those of smooth sections are dense in
  `Lᵖ(E, μ)` for `p < ∞`.
* `TauCeti.LpSection.ofCompactlySupported_injective`: the map is injective when `μ` is positive
  on nonempty open sets.
* `TauCeti.LpSection.inner_ofCompactlySupported`: for `p = 2`, the inner product of two such
  classes is the integral of the fibre inner product.
* `ContMDiffSection.toLp`: for a complex vector bundle over a compact manifold and a finite
  measure, the complex-linear map sending a smooth section to its class in `Lᵖ(E, μ)`, with dense
  range for `1 ≤ p < ∞` (`ContMDiffSection.denseRange_toLp`) and, for `p = 2`, the inner product
  `ContMDiffSection.inner_toLp`.
* `ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq`: if `Q` is a formal adjoint
  of an operator `P` on smooth sections of bundles with Hermitian fibres, then `P` is a formal
  adjoint of `Q`.
* `ContMDiffSection.integral_inner_eq_of_forall_im_integral_inner_eq_zero`: over a compact
  manifold with a finite measure, an operator on smooth sections with a real quadratic form, for
  instance a nonnegative one, is formally self-adjoint.
* `ContMDiffSection.exists_forall_integral_inner_eq_of_finite`: over a finite manifold whose points
  have positive measure, every operator on smooth sections of finite-rank bundles has a formal
  adjoint.
* `ContMDiffSection.integral_inner_sum_comp_comp`: an operator `∑ₖ Lₖ Tₖ Rₖ` assembled from
  blocks has the formal adjoint `∑ₖ R'ₖ T'ₖ L'ₖ` assembled from formal adjoints of the factors.
* `ContMDiffSection.ker_comp_add_comp_eq_inf_ker`: for formally adjoint pairs `P`, `P'` and `Q`,
  `Q'` over a compact base, the kernel of the Laplacian `P P' + Q' Q` is `ker P' ⊓ ker Q`.
* `ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq`: the range of `P` meets the
  kernel of its formal adjoint only in `0`.
* `ContMDiffSection.re_integral_inner_comp_nonneg_of_forall_integral_inner_eq`,
  `ContMDiffSection.integral_inner_comp_eq_norm_sq_of_forall_integral_inner_eq`: for a formal
  adjoint `P'` of `P`, `P' P` is nonnegative on smooth sections, and over a compact base
  `∫ ⟪P' (P u), u⟫ dμ = ‖P u‖²_{L²}`.
* `ContMDiffSection.forall_integral_inner_add_eq`,
  `ContMDiffSection.comp_eq_zero_of_forall_integral_inner_eq`,
  `ContMDiffSection.ker_add_eq_inf_ker`: for a two-periodic complex `P : Γ(E) → Γ(E')`,
  `Q : Γ(E') → Γ(E)` with formal adjoints `P'` and `Q'`, the folded operator `P + Q'` has formal
  adjoint `P' + Q`, the adjoints again form a complex, and the kernel of `P + Q'` is
  `ker P ⊓ ker Q'`.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., §10.2.3
  (Theorem 10.2.36).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter
open scoped Topology ENNReal NNReal Manifold ContDiff InnerProductSpace

namespace TauCeti

variable {𝕜 B F EB HB : Type*} [RCLike 𝕜] [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] [MeasurableSpace B] [SecondCountableTopology B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [∀ x, Module ℝ (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {p : ℝ≥0∞} {μ : Measure B} [IsFiniteMeasureOnCompacts μ]

section Opens

variable [OpensMeasurableSpace B]

omit [SecondCountableTopology B] in
/-- The fibre norm of a compactly supported `C^n` section is `p`-integrable for a measure that is
finite on compact sets. -/
theorem _root_.ContMDiffSection.memLp_norm_of_mem_compactlySupported {n : ℕ∞ω}
    {s : Cₛ^n⟮I; F, E⟯}
    (hs : s ∈ ContMDiffSection.compactlySupported I F n E) :
    MemLp (fun x ↦ ‖s x‖) p μ := by
  refine s.contMDiff.continuous.norm_bundle_of_continuousFiberNorm.memLp_of_hasCompactSupport ?_
  rw [HasCompactSupport, ← s.tsupport_eq_tsupport_norm]
  exact ContMDiffSection.mem_compactlySupported.1 hs

namespace LpSection

variable {n : ℕ∞ω}

variable (𝕜 I p μ) in
/-- The class in `Lᵖ(E, μ)` of a compactly supported `C^n` section. Its fibre norm is continuous
with compact support, hence `p`-integrable for a measure that is finite on compact sets. -/
def ofCompactlySupported :
    ContMDiffSection.compactlySupported I F n E →+ LpSection 𝕜 F E p μ where
  toFun s := mk (s : ∀ x, E x) (.of_continuous s.val.contMDiff.continuous)
    (ContMDiffSection.memLp_norm_of_mem_compactlySupported s.property)
  map_zero' := by
    rw [← mk_zero]
    exact (mk_eq_mk_iff (F := F)).2 (.of_forall fun x ↦ by
      rw [Submodule.coe_zero, ContMDiffSection.coe_zero])
  map_add' s t := by
    rw [mk_add]
    exact (mk_eq_mk_iff (F := F)).2 (.of_forall fun x ↦ by
      rw [Submodule.coe_add, ContMDiffSection.coe_add, Pi.add_apply])

/-- The class of a compactly supported `C^n` section is represented by the section. -/
theorem coeFn_ofCompactlySupported (s : ContMDiffSection.compactlySupported I F n E) :
    ∀ᵐ x ∂μ, ofCompactlySupported 𝕜 I p μ s x = s.val x :=
  coeFn_mk _ _

/-- The class of a compactly supported `C^n` section is the class `mk` of the section. -/
theorem ofCompactlySupported_apply (s : ContMDiffSection.compactlySupported I F n E) :
    ofCompactlySupported 𝕜 I p μ s = mk (s : ∀ x, E x)
      (.of_continuous s.val.contMDiff.continuous)
      (ContMDiffSection.memLp_norm_of_mem_compactlySupported s.property) :=
  (rfl)

/-- The `Lᵖ` norm of the class of a compactly supported `C^n` section is the `Lᵖ` norm of its
fibre norm. -/
@[simp]
theorem norm_ofCompactlySupported (s : ContMDiffSection.compactlySupported I F n E) :
    ‖ofCompactlySupported 𝕜 I p μ s‖ = (eLpNorm (fun x ↦ ‖s.val x‖) p μ).toReal := by
  rw [ofCompactlySupported_apply, norm_mk]

/-- The `L²` inner product of the classes of two compactly supported `C^n` sections is the
integral of their fibre inner product. -/
theorem inner_ofCompactlySupported {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)] [∀ x, Module ℝ (E x)]
    [FiberBundle F E] [VectorBundle 𝕜 F E] [VectorBundle ℝ F E] [ContinuousFiberNorm F E]
    (s t : ContMDiffSection.compactlySupported I F n E) :
    ⟪ofCompactlySupported 𝕜 I 2 μ s, ofCompactlySupported 𝕜 I 2 μ t⟫_𝕜 =
      ∫ x, ⟪s.val x, t.val x⟫_𝕜 ∂μ := by
  rw [ofCompactlySupported_apply, ofCompactlySupported_apply, inner_mk]

/-- `ofCompactlySupported` is compatible with multiplication by real scalars. -/
theorem ofCompactlySupported_smul [∀ x, IsScalarTower ℝ 𝕜 (E x)] (c : ℝ)
    (s : ContMDiffSection.compactlySupported I F n E) :
    ofCompactlySupported 𝕜 I p μ (c • s) = (c : 𝕜) • ofCompactlySupported 𝕜 I p μ s := by
  rw [ext_iff]
  filter_upwards [coeFn_ofCompactlySupported (𝕜 := 𝕜) (p := p) (μ := μ) (c • s),
    coeFn_smul (c := (c : 𝕜)) (f := ofCompactlySupported 𝕜 I p μ s),
    coeFn_ofCompactlySupported (𝕜 := 𝕜) (p := p) (μ := μ) s] with x h1 h2 h3
  simp [h1, h2, h3, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- The kernel of `ofCompactlySupported` consists of the sections vanishing almost everywhere. -/
theorem ofCompactlySupported_eq_zero_iff {s : ContMDiffSection.compactlySupported I F n E} :
    ofCompactlySupported 𝕜 I p μ s = 0 ↔ ∀ᵐ x ∂μ, s.val x = 0 := by
  rw [ext_iff]
  constructor <;> intro h <;>
    filter_upwards [h, coeFn_ofCompactlySupported (𝕜 := 𝕜) (p := p) (μ := μ) s,
      coeFn_zero (𝕜 := 𝕜) (F := F) (E := E) (p := p) (μ := μ)] with x hx h1 h0
  · rwa [← h1, ← h0]
  · rw [h1, h0, hx]

/-- **Injectivity.** For a measure positive on nonempty open sets, a compactly supported `C^n`
section is determined by its class in `Lᵖ(E, μ)`. -/
theorem ofCompactlySupported_injective [μ.IsOpenPosMeasure] :
    Function.Injective (ofCompactlySupported 𝕜 I p μ (n := n) (F := F) (E := E)) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs ↦ ?_
  rw [ofCompactlySupported_eq_zero_iff] at hs
  -- A continuous function vanishing almost everywhere vanishes everywhere.
  have h : (fun x ↦ ‖(s : Cₛ^n⟮I; F, E⟯) x‖) = fun _ ↦ 0 := (Continuous.ae_eq_iff_eq μ
    (s : Cₛ^n⟮I; F, E⟯).contMDiff.continuous.norm_bundle_of_continuousFiberNorm
    continuous_const).1 (hs.mono fun x hx ↦ by simp [hx])
  ext x
  simpa using congrFun h x

end LpSection

end Opens

/-! ### Approximation in a chart -/

section Approximation

variable [BorelSpace B] [FiniteDimensional ℝ EB] [IsManifold I ∞ B] [T2Space B]
  [ContMDiffVectorBundle ∞ F E I] [FiniteDimensional 𝕜 F] [Fact (1 ≤ p)]

omit [∀ x, Module ℝ (E x)] [VectorBundle ℝ F E] [IsFiniteMeasureOnCompacts μ]
  [FiniteDimensional ℝ EB] [IsManifold I ∞ B] [T2Space B] [ContMDiffVectorBundle ∞ F E I]
  [FiniteDimensional 𝕜 F] [Fact (1 ≤ p)] in
/-- The fibre norm of the difference between the restriction to a measurable set `A` of a
measurable section `s` and a smooth section `t` is a.e.-strongly measurable. -/
private theorem aestronglyMeasurable_norm_piecewise_sub {s : ∀ x, E x}
    (hs : AEStronglyMeasurableSection 𝕜 F μ s) {A : Set B} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) (t : Cₛ^∞⟮I; F, E⟯) :
    AEStronglyMeasurable (fun x ↦ ‖A.piecewise s 0 x - t x‖) μ :=
  ((hs.piecewise hA (.zero 𝕜 F E μ)).sub
    (.of_continuous t.contMDiff.continuous)).aestronglyMeasurable_norm

/-- **Approximation in a chart.** Let `A` be a measurable subset of a compact set `L` inside the
base set of an atlas chart `e`. The restriction to `A` of a measurable section `s` with
`p`-integrable fibre norm is approximated in `Lᵖ` by compactly supported smooth sections. -/
private theorem exists_eLpNorm_piecewise_sub_le (hp : p ≠ ⊤) (e : Trivialization F (π F E))
    [MemTrivializationAtlas e] {L A : Set B} (hL : IsCompact L) (hLe : L ⊆ e.baseSet)
    (hA : MeasurableSet A) [DecidablePred (· ∈ A)] (hAL : A ⊆ L) {s : ∀ x, E x}
    (hs : AEStronglyMeasurableSection 𝕜 F μ s) (hsp : MemLp (fun x ↦ ‖s x‖) p μ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ t ∈ ContMDiffSection.compactlySupported I F ∞ E,
      eLpNorm (fun x ↦ ‖A.piecewise s 0 x - t x‖) p μ ≤ ε := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := B) I
  -- An open `V ⊇ L` with compact closure in the base set, on which fibre norms compare to `‖·‖_F`.
  obtain ⟨V, hV, hLV, hVe, hVc⟩ := exists_open_between_and_isCompact_closure hL e.open_baseSet hLe
  obtain ⟨C, C', hC⟩ := e.exists_norm_symm_le_and_norm_le_of_isCompact 𝕜 hVc hVe
  -- The coordinates `g` of the piece of `s` over `A`, approximated by a smooth `g'` supported
  -- in `V`; then `x ↦ e.symm x (g' x)` approximates the piece.
  set g : B → F := A.indicator fun x ↦ (e ⟨x, s x⟩).2 with hgdef
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := C) ENNReal.coe_ne_top hε
  obtain ⟨g', -, hg'V, hg'⟩ := MemLp.exists_contMDiff_tsupport_subset_eLpNorm_sub_le I hp Fact.out
    ((memLp_indicator_iff_restrict hA.nullMeasurableSet).2 <| e.memLp_coord_of_bound hA
      (hAL.trans hLe) C' (fun x hx v ↦ (hC x (subset_closure (hLV (hAL hx))) v).2)
      (hs.restrict A) (hsp.restrict A)) hL.isClosed (hV.mem_nhdsSet.2 hLV)
    (.of_forall fun x hx ↦ indicator_of_notMem (fun h ↦ hx (hAL h)) _)
    (ENNReal.coe_ne_zero.2 hη.ne')
  have hg'K : tsupport g' ⊆ closure V := hg'V.trans subset_closure
  set t : Cₛ^∞⟮I; F, E⟯ := ⟨_, e.contMDiff_section_symmL g'.contMDiff (hg'K.trans hVe)⟩
  have ht_apply (x : B) : t x = e.symmL ℝ x (g' x) := by rw [ContMDiffSection.coeFn_mk]
  have htK : t.tsupport ⊆ closure V := by
    rw [ContMDiffSection.tsupport_def]
    have hsub : {x | t x ≠ 0} ⊆ Function.support g' := fun x hx ↦
      Function.mem_support.2 fun h0 ↦ hx (by rw [ht_apply, h0, map_zero])
    exact (closure_mono hsub).trans hg'K
  refine ⟨t, ContMDiffSection.mem_compactlySupported.2
    (hVc.of_isClosed_subset (ContMDiffSection.isClosed_tsupport t) htK), ?_⟩
  -- Pointwise, the piece minus `t` is `e.symm x (g x - g' x)`, of norm at most `C ‖g x - g' x‖`.
  have hbound (x : B) : ‖A.piecewise s 0 x - t x‖ ≤ C * ‖g x - g' x‖ := by
    have hpiece : A.piecewise s 0 x = e.symmL ℝ x (g x) := by
      by_cases hx : x ∈ A
      · rw [piecewise_eq_of_mem _ _ _ hx, hgdef, indicator_of_mem hx,
          e.symmL_apply (hLe (hAL hx)), e.symm_apply_apply_mk (hLe (hAL hx))]
      · rw [piecewise_eq_of_notMem _ _ _ hx, hgdef, indicator_of_notMem hx, map_zero,
          Pi.zero_apply]
    rw [hpiece, ht_apply, ← map_sub]
    by_cases hx : x ∈ closure V
    · rw [e.symmL_apply (hVe hx)]
      exact (hC x hx _).1
    · have hgx : g x = 0 :=
        indicator_of_notMem (fun h ↦ hx (subset_closure (hLV (hAL h)))) _
      have hg'x : g' x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hg'K h)
      simp [hgx, hg'x]
  calc eLpNorm (fun x ↦ ‖A.piecewise s 0 x - t x‖) p μ ≤ C • eLpNorm (g - ⇑g') p μ :=
        eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
          (aestronglyMeasurable_norm_piecewise_sub hs hA t) (.of_forall fun x ↦ by
            rw [← NNReal.coe_le_coe]
            simpa using hbound x) p
    _ ≤ C * η := by
        rw [ENNReal.smul_def, smul_eq_mul]
        gcongr
    _ ≤ ε := by rw [mul_comm]; exact hηε.le

/-- **Approximation over finitely many charts.** For compact sets `L x` inside the base sets of
the atlas charts at the points `x`, the restriction of `s` to a measurable set covered by finitely
many of the `L x` is approximated in `Lᵖ` by compactly supported smooth sections. -/
private theorem exists_eLpNorm_piecewise_sub_le_of_subset_biUnion (hp : p ≠ ⊤) {s : ∀ x, E x}
    (hs : AEStronglyMeasurableSection 𝕜 F μ s) (hsp : MemLp (fun x ↦ ‖s x‖) p μ)
    {L : B → Set B} (hL : ∀ x, IsCompact (L x))
    (hLe : ∀ x, L x ⊆ (trivializationAt F E x).baseSet) (T : Finset B) {A : Set B}
    (hA : MeasurableSet A) [DecidablePred (· ∈ A)] (hAT : A ⊆ ⋃ x ∈ T, L x) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ t ∈ ContMDiffSection.compactlySupported I F ∞ E,
      eLpNorm (fun x ↦ ‖A.piecewise s 0 x - t x‖) p μ ≤ ε := by
  classical
  induction T using Finset.induction_on generalizing A ε with
  | empty =>
    have hA0 : A = ∅ := by simpa using hAT
    refine ⟨0, zero_mem _, ?_⟩
    simp [hA0]
  | insert a T haT ih =>
    have hLa : MeasurableSet (L a) := (hL a).isClosed.measurableSet
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
    obtain ⟨t₁, ht₁, h₁⟩ := exists_eLpNorm_piecewise_sub_le (I := I) hp (trivializationAt F E a)
      (hL a) (hLe a) (hA.inter hLa) inter_subset_right hs hsp hε2
    obtain ⟨t₂, ht₂, h₂⟩ := ih (hA.diff hLa) (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hAT hx.1)
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact absurd hxy hx.2
      · exact mem_iUnion₂.2 ⟨y, hy, hxy⟩) hε2
    refine ⟨t₁ + t₂, add_mem ht₁ ht₂, ?_⟩
    calc eLpNorm (fun x ↦ ‖A.piecewise s 0 x - (t₁ + t₂) x‖) p μ
        ≤ eLpNorm ((fun x ↦ ‖(A ∩ L a).piecewise s 0 x - t₁ x‖) +
            fun x ↦ ‖(A \ L a).piecewise s 0 x - t₂ x‖) p μ := by
          refine eLpNorm_mono_real (aestronglyMeasurable_norm_piecewise_sub hs hA _) fun x ↦ ?_
          have hsplit : A.piecewise s 0 x - (t₁ + t₂) x =
              ((A ∩ L a).piecewise s 0 x - t₁ x) + ((A \ L a).piecewise s 0 x - t₂ x) := by
            rw [ContMDiffSection.coe_add, Pi.add_apply]
            by_cases hxA : x ∈ A <;> by_cases hxL : x ∈ L a <;> simp [hxA, hxL] <;> abel
          rw [norm_norm, hsplit]
          exact norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := (eLpNorm_add_le Fact.out).trans (add_le_add h₁ h₂)
      _ = ε := ENNReal.add_halves ε

namespace LpSection

/-- **Density of compactly supported smooth sections.** Over a finite-dimensional, Hausdorff,
second-countable manifold, with a measure on its Borel sets that is finite on compact sets, the
classes of compactly supported smooth sections are dense in `Lᵖ(E, μ)` for `p < ∞`, when the model
fibre is finite-dimensional and the fibre norms are continuous. -/
theorem denseRange_ofCompactlySupported (hp : p ≠ ⊤) :
    DenseRange (ofCompactlySupported 𝕜 I p μ (n := ∞) (F := F) (E := E)) := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional (M := B) I
  refine Metric.denseRange_iff.2 fun f r hr ↦ ?_
  have hε : ENNReal.ofReal (r / 2) ≠ 0 := by simpa using half_pos hr
  have hε2 := (ENNReal.half_pos hε).ne'
  -- Off the compact support `K` of a continuous `h` close to `x ↦ ‖f x‖`, `f` is small.
  obtain ⟨h, hhc, hh, hhcont, -⟩ := f.memLp_norm.exists_hasCompactSupport_eLpNorm_sub_le hp hε2
  -- `K` is covered by finitely many compact sets inside base sets of atlas charts.
  choose L hL hxL hLe using fun x : B ↦ exists_compact_subset
    (trivializationAt F E x).open_baseSet (FiberBundle.mem_baseSet_trivializationAt' x)
  obtain ⟨T, -, hKT⟩ := hhc.elim_nhds_subcover L fun x _ ↦ mem_interior_iff_mem_nhds.1 (hxL x)
  obtain ⟨t, ht, htK⟩ := exists_eLpNorm_piecewise_sub_le_of_subset_biUnion (I := I) hp
    f.aestronglyMeasurableSection f.memLp_norm hL hLe T hhc.isClosed.measurableSet hKT hε2
  refine ⟨⟨t, ht⟩, ?_⟩
  have hbound (x : B) :
      ‖f x - t x‖ ≤ ‖((fun y ↦ ‖f y‖) - h) x‖ + ‖(tsupport h).piecewise f 0 x - t x‖ := by
    by_cases hx : x ∈ tsupport h
    · rw [piecewise_eq_of_mem _ _ _ hx]
      exact le_add_of_nonneg_left (norm_nonneg _)
    · simpa [piecewise_eq_of_notMem _ _ _ hx, image_eq_zero_of_notMem_tsupport hx] using
        norm_sub_le (f x) (t x)
  have hle : eLpNorm (fun x ↦ ‖f x - t x‖) p μ ≤ ENNReal.ofReal (r / 2) :=
    calc _ ≤ eLpNorm ((fun x ↦ ‖((fun y ↦ ‖f y‖) - h) x‖) +
            fun x ↦ ‖(tsupport h).piecewise f 0 x - t x‖) p μ :=
          eLpNorm_mono_real ((f.aestronglyMeasurableSection.sub
            (.of_continuous t.contMDiff.continuous)).aestronglyMeasurable_norm)
            fun x ↦ (norm_norm _).trans_le (hbound x)
      _ ≤ eLpNorm ((fun y ↦ ‖f y‖) - h) p μ +
            eLpNorm (fun x ↦ ‖(tsupport h).piecewise f 0 x - t x‖) p μ := by
          rw [← eLpNorm_norm ((fun y ↦ ‖f y‖) - h)
            (f.aestronglyMeasurable_norm.sub hhcont.aestronglyMeasurable)]
          exact eLpNorm_add_le Fact.out
      _ ≤ ENNReal.ofReal (r / 2) / 2 + ENNReal.ofReal (r / 2) / 2 := add_le_add hh htK
      _ = ENNReal.ofReal (r / 2) := ENNReal.add_halves _
  have hrep : ‖f - ofCompactlySupported 𝕜 I p μ ⟨t, ht⟩‖ =
      (eLpNorm (fun x ↦ ‖f x - t x‖) p μ).toReal := by
    conv_lhs => rw [← mk_coeFn f, ofCompactlySupported_apply, mk_sub, norm_mk]
  rw [dist_eq_norm, hrep]
  calc _ ≤ (ENNReal.ofReal (r / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = r / 2 := ENNReal.toReal_ofReal (half_pos hr).le
    _ < r := half_lt_self hr

end LpSection

end Approximation

end TauCeti

/-! ### Smooth sections in `Lᵖ` -/

namespace ContMDiffSection

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B]
  [CompactSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  (p : ℝ≥0∞) (μ : Measure B) [IsFiniteMeasure μ] [NormedAddCommGroup F] [NormedSpace ℂ F]

section Normed

variable {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
  [TauCeti.ContinuousFiberNorm F E]

/-- The **class in `Lᵖ`** of a smooth section `u` of a complex vector bundle `E` with continuous
fibre norms over a compact manifold, for a finite measure `μ`: the class of `u` in `Lᵖ(E, μ)`
(`TauCeti.LpSection`). It is represented by `u` (`ContMDiffSection.coeFn_toLp`), its norm is the
`Lᵖ(μ)` norm of `x ↦ ‖u x‖` (`ContMDiffSection.norm_toLp`), and for `p = 2` and Hermitian fibres
the inner product of two classes is `∫ ⟪u x, v x⟫ dμ` (`ContMDiffSection.inner_toLp`). -/
def toLp : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] TauCeti.LpSection ℂ F E p μ where
  toFun u := TauCeti.LpSection.ofCompactlySupported ℂ I p μ ⟨u, by simp⟩
  map_add' u v := map_add (TauCeti.LpSection.ofCompactlySupported ℂ I p μ) ⟨u, by simp⟩
    ⟨v, by simp⟩
  map_smul' c u := by
    rw [TauCeti.LpSection.ext_iff]
    filter_upwards [TauCeti.LpSection.coeFn_ofCompactlySupported (𝕜 := ℂ) (p := p) (μ := μ)
        ⟨c • u, by simp⟩,
      TauCeti.LpSection.coeFn_smul (c := c)
        (f := TauCeti.LpSection.ofCompactlySupported ℂ I p μ ⟨u, by simp⟩),
      TauCeti.LpSection.coeFn_ofCompactlySupported (𝕜 := ℂ) (p := p) (μ := μ) ⟨u, by simp⟩]
      with x h1 h2 h3
    simp [h1, h2, h3]

/-- `ContMDiffSection.toLp` is the class `TauCeti.LpSection.ofCompactlySupported` of the section,
which is compactly supported since the base is compact. -/
theorem toLp_apply (u : Cₛ^∞⟮I; F, E⟯) :
    toLp p μ u = TauCeti.LpSection.ofCompactlySupported ℂ I p μ ⟨u, by simp⟩ :=
  (rfl)

/-- The class in `Lᵖ` of a smooth section is represented by the section. -/
theorem coeFn_toLp (u : Cₛ^∞⟮I; F, E⟯) : ∀ᵐ x ∂μ, toLp p μ u x = u x :=
  TauCeti.LpSection.coeFn_ofCompactlySupported _

/-- The `Lᵖ` norm of the class of a smooth section is the `Lᵖ` norm of its fibre norm. -/
@[simp]
theorem norm_toLp (u : Cₛ^∞⟮I; F, E⟯) : ‖toLp p μ u‖ = (eLpNorm (fun x ↦ ‖u x‖) p μ).toReal :=
  TauCeti.LpSection.norm_ofCompactlySupported _

/-- For a measure positive on nonempty open sets, a smooth section is determined by its class in
`Lᵖ`. -/
theorem toLp_injective [μ.IsOpenPosMeasure] :
    Function.Injective (toLp p μ : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] _) := fun _ _ h ↦
  congrArg Subtype.val (TauCeti.LpSection.ofCompactlySupported_injective h)

variable [FiniteDimensional ℝ EB] [IsManifold I ∞ B] [FiniteDimensional ℂ F]
  [ContMDiffVectorBundle ∞ F E I]

/-- The classes of smooth sections are dense in `Lᵖ(E, μ)` for `1 ≤ p < ∞`. -/
theorem denseRange_toLp [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (toLp p μ : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] _) :=
  (TauCeti.LpSection.denseRange_ofCompactlySupported (𝕜 := ℂ) (I := I) (p := p) (μ := μ)
    (F := F) (E := E) hp).mono (by rintro _ ⟨s, rfl⟩; exact ⟨s.val, rfl⟩)

end Normed

variable {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
  [TauCeti.ContinuousFiberNorm F E]

/-- The `L²` inner product of the classes of two smooth sections of a bundle with Hermitian fibres
is the integral of their fibre inner product. -/
theorem inner_toLp (u v : Cₛ^∞⟮I; F, E⟯) :
    ⟪toLp 2 μ u, toLp 2 μ v⟫_ℂ = ∫ x, ⟪u x, v x⟫_ℂ ∂μ :=
  TauCeti.LpSection.inner_ofCompactlySupported _ _

end ContMDiffSection

/-! ### Formal adjoints of operators on smooth sections -/

namespace ContMDiffSection

variable {EB HB B F F' : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [MeasurableSpace B]
  {μ : Measure B} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F']
  [NormedSpace ℂ F'] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [VectorBundle ℂ F E] {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)] [FiberBundle F' E']
  [VectorBundle ℝ F' E'] [VectorBundle ℂ F' E']

/-- **Symmetry of the formal adjoint of sections.** If `Q : Γ(E') → Γ(E)` is a formal adjoint of
`P : Γ(E) → Γ(E')` for `μ` and the Hermitian metrics, `∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ`, then `P` is
a formal adjoint of `Q`: conjugating the identity swaps the two factors of each inner product.
This is the bundle counterpart of `TauCeti.integral_inner_symm_of_forall_integral_inner_eq`. -/
theorem integral_inner_symm_of_forall_integral_inner_eq
    {P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯} {Q : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯}
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) (v u) :
    ∫ x, ⟪Q v x, u x⟫_ℂ ∂μ = ∫ x, ⟪v x, P u x⟫_ℂ ∂μ := by
  -- The fibres `E x` and `E' x` vary with `x`, so conjugate under the integral pointwise.
  simpa only [← integral_conj, inner_conj_symm] using congr_arg (starRingEnd ℂ) (hPQ u v).symm

/-- **Operators with a real quadratic form are formally self-adjoint.** Let `μ` be a finite
measure on a compact manifold and `P` an operator on the smooth sections of a bundle with Hermitian
fibres whose norms are continuous. If `∫ ⟪P u, u⟫ dμ` is real for every smooth section `u`, then
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, P v⟫ dμ` for all smooth sections `u` and `v`. In particular this holds if
`0 ≤ ∫ ⟪P u, u⟫ dμ` for every `u`. -/
theorem integral_inner_eq_of_forall_im_integral_inner_eq_zero [T2Space B] [CompactSpace B]
    [SecondCountableTopology B] [BorelSpace B] [IsFiniteMeasure μ]
    [TauCeti.ContinuousFiberNorm F E] {P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯}
    (hreal : ∀ u, (∫ x, ⟪P u x, u x⟫_ℂ ∂μ).im = 0) (u v : Cₛ^∞⟮I; F, E⟯) :
    ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ := by
  have h := LinearMap.forall_inner_eq_inner_iff_forall_im_inner_eq_zero
    (S := toLp 2 μ ∘ₗ P) (T := toLp 2 μ)
  simp only [LinearMap.comp_apply, inner_toLp] at h
  exact h.2 hreal u v

/-- **`P' P` is nonnegative.** If `P' : Γ(E') → Γ(E)` is a formal adjoint of `P : Γ(E) → Γ(E')`
for `μ` and the Hermitian metrics, then `0 ≤ re ∫ ⟪P' (P u), u⟫ dμ` for every smooth section `u`,
since `∫ ⟪P' (P u), u⟫ dμ = ∫ ⟪P u, P u⟫ dμ`. Over a compact base and for a finite measure, this
integral is `‖P u‖²` in `L²(E', μ)`
(`ContMDiffSection.integral_inner_comp_eq_norm_sq_of_forall_integral_inner_eq`). -/
theorem re_integral_inner_comp_nonneg_of_forall_integral_inner_eq
    {P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯} {P' : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯}
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (u : Cₛ^∞⟮I; F, E⟯) :
    0 ≤ RCLike.re (∫ x, ⟪(P' ∘ₗ P) u x, u x⟫_ℂ ∂μ) := by
  rw [LinearMap.comp_apply, integral_inner_symm_of_forall_integral_inner_eq hPP']
  by_cases h : Integrable (fun x ↦ ⟪P u x, P u x⟫_ℂ) μ
  · rw [← integral_re h]
    exact integral_nonneg fun x ↦ inner_self_nonneg
  · rw [integral_undef h, map_zero]

/-- **Formal adjoints over a finite manifold.** Over a finite manifold whose points have positive
measure, every complex-linear `P : Γ(E) → Γ(E')` between sections of finite-rank bundles has a
formal adjoint `Q` for `μ` and the Hermitian metrics: the smooth sections form finite-dimensional
subspaces of the spaces of `L²` sections, and `Q` is the adjoint of `P` between these. -/
theorem exists_forall_integral_inner_eq_of_finite [Finite B] [T2Space B] [BorelSpace B]
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [FiniteDimensional ℂ F] [FiniteDimensional ℂ F']
    [TauCeti.ContinuousFiberNorm F E] [TauCeti.ContinuousFiberNorm F' E']
    (P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯) :
    ∃ Q : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯,
      ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ := by
  have := finiteDimensional_of_finite ℂ I F ∞ E
  have := finiteDimensional_of_finite ℂ I F' ∞ E'
  -- Identify the smooth sections with subspaces of the `L²` sections.
  let A := LinearEquiv.ofInjective (toLp 2 μ : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] _) (toLp_injective 2 μ)
  let A' := LinearEquiv.ofInjective (toLp 2 μ : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] _) (toLp_injective 2 μ)
  have hA (u u') : ⟪A u, A u'⟫_ℂ = ∫ x, ⟪u x, u' x⟫_ℂ ∂μ := inner_toLp μ u u'
  have hA' (v v') : ⟪A' v, A' v'⟫_ℂ = ∫ x, ⟪v x, v' x⟫_ℂ ∂μ := inner_toLp μ v v'
  refine ⟨A.symm.toLinearMap ∘ₗ LinearMap.adjoint (A'.toLinearMap ∘ₗ P ∘ₗ A.symm.toLinearMap) ∘ₗ
    A'.toLinearMap, fun u v ↦ ?_⟩
  rw [← hA, ← hA']
  simp [LinearMap.adjoint_inner_right]

end ContMDiffSection

/-! ### Laplacians of formally adjoint pairs -/

namespace ContMDiffSection

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B]
  [CompactSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  {μ : Measure B} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] {E' : B → Type*}
  [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℂ (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [VectorBundle ℂ F' E'] [TauCeti.ContinuousFiberNorm F' E']
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℂ F''] {E'' : B → Type*}
  [TopologicalSpace (TotalSpace F'' E'')] [∀ x, NormedAddCommGroup (E'' x)]
  [∀ x, InnerProductSpace ℂ (E'' x)] [FiberBundle F'' E''] [VectorBundle ℝ F'' E'']
  [VectorBundle ℂ F'' E'']

/-- **The kernel of the Laplacian of formally adjoint pairs.** For a measure positive on nonempty
open sets, let `P : Γ(E) → Γ(E')` and `Q : Γ(E') → Γ(E'')` have formal adjoints `P'` and `Q'`
for `μ` and the Hermitian metrics. Then a smooth section `u` of `E'` satisfies
`(P P' + Q' Q) u = 0` exactly when `P' u = 0` and `Q u = 0`, since
`∫ ⟪(P P' + Q' Q) u, u⟫ dμ = ∫ ‖P' u‖² dμ + ∫ ‖Q u‖² dμ`. -/
theorem ker_comp_add_comp_eq_inf_ker [μ.IsOpenPosMeasure] [TauCeti.ContinuousFiberNorm F E]
    [TauCeti.ContinuousFiberNorm F'' E''] {P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯}
    {P' : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯} {Q : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F'', E''⟯}
    {Q' : Cₛ^∞⟮I; F'', E''⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯}
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) :
    LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q) = LinearMap.ker P' ⊓ LinearMap.ker Q := by
  ext u
  simp only [LinearMap.mem_ker, Submodule.mem_inf, LinearMap.add_apply, LinearMap.comp_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h.1, h.2]⟩
  -- The quadratic form `‖P' u‖² + ‖Q u‖²` of the Laplacian vanishes at `u`.
  have h0 : ‖toLp 2 μ (P' u)‖ ^ 2 + ‖toLp 2 μ (Q u)‖ ^ 2 = 0 := by
    have hq : ⟪toLp 2 μ (P' u), toLp 2 μ (P' u)⟫_ℂ + ⟪toLp 2 μ (Q u), toLp 2 μ (Q u)⟫_ℂ =
        ⟪toLp 2 μ u, toLp 2 μ (P (P' u) + Q' (Q u))⟫_ℂ := by
      simp only [map_add, inner_add_right, inner_toLp]
      rw [integral_inner_symm_of_forall_integral_inner_eq hPP' u (P' u), hQQ' u (Q u)]
    have : ⟪toLp 2 μ (P' u), toLp 2 μ (P' u)⟫_ℂ + ⟪toLp 2 μ (Q u), toLp 2 μ (Q u)⟫_ℂ = 0 := by
      rw [hq, h, map_zero, inner_zero_right]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    exact Complex.ofReal_eq_zero.1 (by push_cast; exact this)
  have h' := (add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (sq_nonneg _)).1 h0
  refine ⟨toLp_injective 2 μ ?_, toLp_injective 2 μ ?_⟩
  · rw [map_zero, ← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, h'.1]
  · rw [map_zero, ← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, h'.2]

/-- **The range of an operator meets the kernel of its formal adjoint trivially.** For a measure
positive on nonempty open sets, if `P' : Γ(E') → Γ(E)` is a formal adjoint of
`P : Γ(E) → Γ(E')`, then `P' (P u) = 0` forces `P u = 0`, since
`∫ ‖P u‖² dμ = ∫ ⟪u, P' (P u)⟫ dμ`. -/
theorem disjoint_range_ker_of_forall_integral_inner_eq [μ.IsOpenPosMeasure]
    {P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯} {P' : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯}
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) :
    Disjoint (LinearMap.range P) (LinearMap.ker P') := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨u, rfl⟩ hu
  refine toLp_injective 2 μ ?_
  rw [map_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_toLp, hPP', LinearMap.mem_ker.1 hu]
  simp

/-- **The quadratic form of `P' P`.** If `P' : Γ(E') → Γ(E)` is a formal adjoint of
`P : Γ(E) → Γ(E')` for `μ` and the Hermitian metrics, then `∫ ⟪P' (P u), u⟫ dμ = ‖P u‖²` in
`L²(E', μ)`. -/
theorem integral_inner_comp_eq_norm_sq_of_forall_integral_inner_eq
    {P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯} {P' : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯}
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (u : Cₛ^∞⟮I; F, E⟯) :
    ∫ x, ⟪P' (P u) x, u x⟫_ℂ ∂μ = (‖toLp 2 μ (P u)‖ : ℂ) ^ 2 := by
  rw [integral_inner_symm_of_forall_integral_inner_eq hPP', ← inner_toLp,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]

/-- **The formal adjoint of a folded operator.** If `P' : Γ(E') → Γ(E)` is a formal adjoint of
`P : Γ(E) → Γ(E')` and `Q' : Γ(E) → Γ(E')` one of `Q : Γ(E') → Γ(E)`, for `μ` and the Hermitian
metrics, then `P' + Q` is a formal adjoint of `P + Q'`. -/
theorem forall_integral_inner_add_eq [TauCeti.ContinuousFiberNorm F E]
    {P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯} {P' : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯}
    {Q : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯} {Q' : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯}
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (u v) :
    ∫ x, ⟪(P + Q') u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, (P' + Q) v x⟫_ℂ ∂μ := by
  -- Expand in `L²`, then move `P` and `Q'` across with `hPP'` and the symmetric form of `hQQ'`.
  simp only [LinearMap.add_apply, ← inner_toLp, map_add, inner_add_left, inner_add_right]
  simp only [inner_toLp]
  rw [hPP', integral_inner_symm_of_forall_integral_inner_eq hQQ']

/-- **The formal adjoint of an operator assembled from blocks.** If `L'ₖ`, `T'ₖ`, `R'ₖ` are
formal adjoints of `Lₖ : Γ(Yₖ) → Γ(E')`, `Tₖ : Γ(Xₖ) → Γ(Yₖ)` and `Rₖ : Γ(E) → Γ(Xₖ)` for `μ`
and the Hermitian metrics, then `∑ₖ R'ₖ T'ₖ L'ₖ` is a formal adjoint of `∑ₖ Lₖ Tₖ Rₖ`. -/
theorem integral_inner_sum_comp_comp [TauCeti.ContinuousFiberNorm F E] {ι : Type*} [Fintype ι]
    {FX : ι → Type*} [∀ k, NormedAddCommGroup (FX k)] [∀ k, NormedSpace ℂ (FX k)]
    {X : ι → B → Type*} [∀ k, TopologicalSpace (TotalSpace (FX k) (X k))]
    [∀ k x, NormedAddCommGroup (X k x)] [∀ k x, InnerProductSpace ℂ (X k x)]
    [∀ k, FiberBundle (FX k) (X k)] [∀ k, VectorBundle ℝ (FX k) (X k)]
    [∀ k, VectorBundle ℂ (FX k) (X k)] {FY : ι → Type*} [∀ k, NormedAddCommGroup (FY k)]
    [∀ k, NormedSpace ℂ (FY k)] {Y : ι → B → Type*}
    [∀ k, TopologicalSpace (TotalSpace (FY k) (Y k))] [∀ k x, NormedAddCommGroup (Y k x)]
    [∀ k x, InnerProductSpace ℂ (Y k x)] [∀ k, FiberBundle (FY k) (Y k)]
    [∀ k, VectorBundle ℝ (FY k) (Y k)] [∀ k, VectorBundle ℂ (FY k) (Y k)]
    {L : ∀ k, Cₛ^∞⟮I; FY k, Y k⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯}
    {L' : ∀ k, Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; FY k, Y k⟯}
    {T : ∀ k, Cₛ^∞⟮I; FX k, X k⟯ →ₗ[ℂ] Cₛ^∞⟮I; FY k, Y k⟯}
    {T' : ∀ k, Cₛ^∞⟮I; FY k, Y k⟯ →ₗ[ℂ] Cₛ^∞⟮I; FX k, X k⟯}
    {R : ∀ k, Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; FX k, X k⟯}
    {R' : ∀ k, Cₛ^∞⟮I; FX k, X k⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯}
    (hLL' : ∀ k u v, ∫ x, ⟪L k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, L' k v x⟫_ℂ ∂μ)
    (hTT' : ∀ k u v, ∫ x, ⟪T k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, T' k v x⟫_ℂ ∂μ)
    (hRR' : ∀ k u v, ∫ x, ⟪R k u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, R' k v x⟫_ℂ ∂μ) (u v) :
    ∫ x, ⟪(∑ k, L k ∘ₗ T k ∘ₗ R k) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, (∑ k, R' k ∘ₗ T' k ∘ₗ L' k) v x⟫_ℂ ∂μ := by
  -- Expand in `L²` and move the three factors of each block across, one at a time.
  rw [← inner_toLp, ← inner_toLp]
  simp only [LinearMap.sum_apply, map_sum, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_toLp, inner_toLp]
  simp only [LinearMap.comp_apply]
  rw [hLL', hTT', hRR']

omit [TauCeti.ContinuousFiberNorm F' E'] in
/-- **Formal adjoints of a complex form a complex.** For a measure positive on nonempty open sets,
let `P : Γ(E) → Γ(E')` and `Q : Γ(E') → Γ(E'')` have formal adjoints `P'` and `Q'` for `μ` and
the Hermitian metrics. If `Q ∘ P = 0`, then `P' ∘ Q' = 0`: for `w = P' (Q' u)`,
`∫ ‖w‖² dμ = ∫ ⟪u, Q (P w)⟫ dμ = 0`. -/
theorem comp_eq_zero_of_forall_integral_inner_eq [μ.IsOpenPosMeasure]
    [TauCeti.ContinuousFiberNorm F E] {P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯}
    {P' : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯} {Q : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F'', E''⟯}
    {Q' : Cₛ^∞⟮I; F'', E''⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯}
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0) :
    P' ∘ₗ Q' = 0 := by
  ext1 u
  have hw : Q (P (P' (Q' u))) = 0 := by simpa using LinearMap.congr_fun hQP (P' (Q' u))
  refine toLp_injective 2 μ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, ← inner_self_eq_zero (𝕜 := ℂ),
    inner_toLp, integral_inner_symm_of_forall_integral_inner_eq hPP',
    integral_inner_symm_of_forall_integral_inner_eq hQQ', hw]
  simp

/-- **The kernel of a folded operator.** For a measure positive on nonempty open sets, let
`P : Γ(E) → Γ(E')` and `Q : Γ(E') → Γ(E)` satisfy `Q ∘ P = 0`, and let `Q'` be a formal adjoint
of `Q` for `μ` and the Hermitian metrics. Then the smooth solutions of `(P + Q') u = 0` are the
sections with `P u = 0` and `Q' u = 0`: `P u = Q' (-u)` lies both in the range of `Q'` and in the
kernel of `Q`, which meet only in `0`. -/
theorem ker_add_eq_inf_ker [μ.IsOpenPosMeasure] {P : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯}
    {Q : Cₛ^∞⟮I; F', E'⟯ →ₗ[ℂ] Cₛ^∞⟮I; F, E⟯} {Q' : Cₛ^∞⟮I; F, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; F', E'⟯}
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0) :
    LinearMap.ker (P + Q') = LinearMap.ker P ⊓ LinearMap.ker Q' := by
  refine le_antisymm (fun u hu ↦ ?_) fun u hu ↦ by
    simp [LinearMap.mem_ker.1 hu.1, LinearMap.mem_ker.1 hu.2]
  have hu' : P u = Q' (-u) := by
    rw [map_neg, eq_neg_iff_add_eq_zero]
    exact LinearMap.mem_ker.1 hu
  have hPu : P u = 0 := Submodule.disjoint_def.1
    (disjoint_range_ker_of_forall_integral_inner_eq
      (integral_inner_symm_of_forall_integral_inner_eq hQQ')) _ ⟨-u, hu'.symm⟩
    (by simpa using LinearMap.congr_fun hQP u)
  refine ⟨hPu, LinearMap.mem_ker.2 ?_⟩
  rw [← neg_eq_zero, ← map_neg, ← hu', hPu]

end ContMDiffSection
