/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.MeasureTheory.Function.Lp.Product
public import TauCeti.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Fubini's theorem for Bochner spaces

For a finite exponent `1 ≤ p < ∞`, an arbitrary measure `μ` on `α` and a σ-finite measure `ν` on
`β`, a function of two variables in `Lᵖ(μ ⊗ ν; E)` is the same thing as a function of the first
variable with values in `Lᵖ(ν; E)`:

`Lᵖ(μ ⊗ ν; E) ≃ Lᵖ(μ; Lᵖ(ν; E))`, `F ↦ (s ↦ [F (s, ·)])`.

The map sends `F` to the class of its sections. It is a linear isometry, onto when `E` is
complete, and it sends the class of the indicator of a rectangle `A ×ˢ B` with value `x` to the
class of the indicator of `A` with value the class of the indicator of `B` with value `x`.

The section of a function `f : α × β → E` at `s` is recorded as an element of `Lᵖ(ν; E)` by
`MeasureTheory.curryLp p ν f s`, with the junk value `0` when the section is not in `Lᵖ(ν; E)`.
The essential point is that `s ↦ curryLp p ν f s` is almost everywhere strongly measurable as an
`Lᵖ(ν; E)`-valued function as soon as `f ∈ Lᵖ(μ ⊗ ν; E)`
(`MeasureTheory.MemLp.aestronglyMeasurable_curryLp`); its norm is then the iterated norm of `f`,
which is the norm of `f` by Tonelli's theorem (`TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm`).

The measurability is proved first for indicators of measurable sets. On a set `S` of finite
`ν`-measure, the sets `A ⊆ α × β` for which `s ↦ [𝟙_{A_s ∩ S} x]` is strongly measurable contain
the measurable rectangles and are closed under complements and countable disjoint unions, so they
are all measurable sets by the π-λ theorem. An exhaustion of `β` by such sets `S` removes the
truncation. The general case follows by approximation in `Lᵖ(μ ⊗ ν; E)`: convergence in
`Lᵖ(μ ⊗ ν; E)` is convergence of the section classes in `Lᵖ(μ; Lᵖ(ν; E))`, hence almost
everywhere along a subsequence.

Surjectivity follows from density of simple functions in `Lᵖ(μ; Lᵖ(ν; E))`: the image of the
isometry is closed when `E` is complete, and it contains the classes `𝟙_A c` with
`c ∈ Lᵖ(ν; E)`, namely the images of `(s, t) ↦ 𝟙_A(s) c(t)`.

The isometry and its inverse are determined by their rectangle formulas. The rectangle tensors
`𝟙_A (𝟙_B x)`, for measurable sets `A` and `B` of finite measure, span a dense subspace of
`Lᵖ(μ; Lᵖ(ν; E))` (`TauCeti.dense_span_indicatorConstLp_indicatorConstLp`). Pulling this back
along the isometry shows that the indicator classes of the rectangles `A ×ˢ B` span a dense
subspace of `Lᵖ(μ ⊗ ν; E)`, for arbitrary `μ` and any normed space `E`. So each map is the unique
continuous linear map with its rectangle formula.

## Main definitions and results

* `MeasureTheory.curryLp p ν f s`: the class in `Lᵖ(ν; E)` of the section `f (s, ·)`.
* `MeasureTheory.curryLp_indicator`, `MeasureTheory.curryLp_indicator_prod_univ`: the section
  classes of the indicator `𝟙_A c` of a set with finite sections, and of `(s, t) ↦ 𝟙_A(s) g(t)`.
* `MeasureTheory.MemLp.aestronglyMeasurable_curryLp`, `MeasureTheory.MemLp.memLp_curryLp`,
  `MeasureTheory.MemLp.eLpNorm_curryLp`: for `f ∈ Lᵖ(μ ⊗ ν; E)` the section classes form an
  element of `Lᵖ(μ; Lᵖ(ν; E))` with the same norm.
* `MeasureTheory.Lp.curryₗᵢ`: the linear isometry `Lᵖ(μ ⊗ ν; E) → Lᵖ(μ; Lᵖ(ν; E))`, with the
  section formula `MeasureTheory.Lp.ae_ae_curryₗᵢ_apply` and the rectangle formula
  `MeasureTheory.Lp.curryₗᵢ_indicatorConstLp_prod`.
* `MeasureTheory.Lp.curryₗᵢ_prodMul_ae_eq`: `Lp.curryₗᵢ` sends the pointwise product
  `(x, y) ↦ F x * G y` of `Lᵖ` functions with values in a normed ring to `x ↦ F x • G`.
* `MeasureTheory.Lp.curryEquiv`: for complete `E`, the linear isometric equivalence
  `Lᵖ(μ ⊗ ν; E) ≃ Lᵖ(μ; Lᵖ(ν; E))`, with the section formula for its inverse
  `MeasureTheory.Lp.ae_ae_curryEquiv_symm_apply` and the rectangle formula for its inverse
  `MeasureTheory.Lp.curryEquiv_symm_indicatorConstLp`.
* `HasSum.tendsto_eLpNorm_sum_smul_prod`: uncurrying a convergent series of elementary tensors
  gives convergence in the product norm.
* `MeasureTheory.Lp.dense_span_indicatorConstLp_prod`,
  `MeasureTheory.Lp.continuousLinearMap_ext_indicatorConstLp_prod`: the indicator classes of
  rectangles with measurable sides of finite measure span a dense subspace of `Lᵖ(μ ⊗ ν; E)`, so
  continuous linear maps agreeing on them are equal.
* `MeasureTheory.Lp.eq_curryₗᵢ_of_indicatorConstLp_prod`,
  `MeasureTheory.Lp.eq_curryEquiv_symm_of_indicatorConstLp_indicatorConstLp`: uniqueness of
  `Lp.curryₗᵢ` and of the inverse of `Lp.curryEquiv` as continuous linear maps with the
  rectangle formula.
* `MeasureTheory.MemLp.exists_memLp_prod_ae_ae_eq`: a function in `Lᵖ(μ; Lᵖ(ν; E))` with values
  represented by functions `g x` comes from a function in `Lᵖ(μ ⊗ ν; E)` with sections `g x`.
* `MeasureTheory.MemLp.memLp_prod_of_ae_ae_eq`: a jointly a.e. strongly measurable function whose
  sections represent an element of `Lᵖ(μ; Lᵖ(ν; E))` is in `Lᵖ(μ ⊗ ν; E)`, for `1 ≤ p ≤ ∞`.
* `MeasureTheory.AEStronglyMeasurable.exists_stronglyMeasurable_prod_ae_ae_eq`: an a.e. strongly
  measurable family of `Lᵖ` functions over an s-finite measure has a jointly strongly measurable
  representative, even without integrability in the parameter.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Proposition 1.2.24.
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

section CurryLp

variable {α β E : Type*} [MeasurableSpace β] {ν : Measure β} [NormedAddCommGroup E] {p : ℝ≥0∞}

section Basic

/-- The class in `Lᵖ(ν; E)` of the section `y ↦ f (x, y)` of a function `f : α × β → E`, or `0`
when this section is not in `Lᵖ(ν; E)`. -/
def curryLp (p : ℝ≥0∞) (ν : Measure β) (f : α × β → E) (x : α) : Lp E p ν :=
  open Classical in
  if h : MemLp (fun y ↦ f (x, y)) p ν then h.toLp _ else 0

/-- A section in `Lᵖ(ν; E)` is sent to its class. -/
theorem curryLp_of_memLp {f : α × β → E} {x : α} (h : MemLp (fun y ↦ f (x, y)) p ν) :
    curryLp p ν f x = h.toLp _ := by
  simp [curryLp, h]

/-- A section outside `Lᵖ(ν; E)` is sent to `0`. -/
theorem curryLp_of_not_memLp {f : α × β → E} {x : α} (h : ¬MemLp (fun y ↦ f (x, y)) p ν) :
    curryLp p ν f x = 0 := by
  simp [curryLp, h]

/-- A section in `Lᵖ(ν; E)` is represented by its class. -/
theorem coeFn_curryLp {f : α × β → E} {x : α} (h : MemLp (fun y ↦ f (x, y)) p ν) :
    curryLp p ν f x =ᵐ[ν] fun y ↦ f (x, y) := by
  rw [curryLp_of_memLp h]
  exact h.coeFn_toLp

/-- The class of a section only depends on the section up to `ν`-null sets. -/
theorem curryLp_congr {f g : α × β → E} {x : α}
    (h : (fun y ↦ f (x, y)) =ᵐ[ν] fun y ↦ g (x, y)) : curryLp p ν f x = curryLp p ν g x := by
  by_cases hf : MemLp (fun y ↦ f (x, y)) p ν
  · rw [curryLp_of_memLp hf, curryLp_of_memLp (hf.ae_eq h)]
    exact MemLp.toLp_congr _ _ h
  · rw [curryLp_of_not_memLp hf, curryLp_of_not_memLp fun hg ↦ hf (hg.ae_eq h.symm)]

/-- The sections of the zero function have class `0`. -/
@[simp]
theorem curryLp_zero : curryLp p ν (0 : α × β → E) = 0 := by
  ext1 x
  rw [curryLp_of_memLp (by exact MemLp.zero), Pi.zero_apply]
  exact MemLp.toLp_zero _

/-- The class of the section of a sum is the sum of the classes when both sections are in
`Lᵖ(ν; E)`. -/
theorem curryLp_add {f g : α × β → E} {x : α} (hf : MemLp (fun y ↦ f (x, y)) p ν)
    (hg : MemLp (fun y ↦ g (x, y)) p ν) :
    curryLp p ν (f + g) x = curryLp p ν f x + curryLp p ν g x := by
  rw [curryLp_of_memLp (hf.add hg), curryLp_of_memLp hf, curryLp_of_memLp hg, ← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (.of_forall fun _ ↦ Pi.add_apply _ _ _)

/-- The class of the section of a difference is the difference of the classes when both sections
are in `Lᵖ(ν; E)`. -/
theorem curryLp_sub {f g : α × β → E} {x : α} (hf : MemLp (fun y ↦ f (x, y)) p ν)
    (hg : MemLp (fun y ↦ g (x, y)) p ν) :
    curryLp p ν (f - g) x = curryLp p ν f x - curryLp p ν g x := by
  rw [curryLp_of_memLp (hf.sub hg), curryLp_of_memLp hf, curryLp_of_memLp hg, ← MemLp.toLp_sub]
  exact MemLp.toLp_congr _ _ (.of_forall fun _ ↦ Pi.sub_apply _ _ _)

/-- The class of the section of a negation is the negation of the class. -/
theorem curryLp_neg (f : α × β → E) (x : α) : curryLp p ν (-f) x = -curryLp p ν f x := by
  by_cases hf : MemLp (fun y ↦ f (x, y)) p ν
  · rw [curryLp_of_memLp hf.neg, curryLp_of_memLp hf, ← MemLp.toLp_neg]
    exact MemLp.toLp_congr _ _ (.of_forall fun _ ↦ Pi.neg_apply _ _)
  · rw [curryLp_of_not_memLp hf, neg_zero, curryLp_of_not_memLp]
    exact fun h ↦ hf (memLp_neg_iff.1 h)

/-- The class of the section of a scalar multiple is the scalar multiple of the class when the
section is in `Lᵖ(ν; E)`. -/
theorem curryLp_const_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (c : 𝕜)
    {f : α × β → E} {x : α} (hf : MemLp (fun y ↦ f (x, y)) p ν) :
    curryLp p ν (c • f) x = c • curryLp p ν f x := by
  rw [curryLp_of_memLp (hf.const_smul c), curryLp_of_memLp hf, ← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (.of_forall fun _ ↦ Pi.smul_apply _ _ _)

/-- The norm of the class of a section in `Lᵖ(ν; E)` is the `Lᵖ(ν)` seminorm of the section. -/
theorem eNorm_curryLp {f : α × β → E} {x : α} (h : MemLp (fun y ↦ f (x, y)) p ν) :
    ‖curryLp p ν f x‖ₑ = eLpNorm (fun y ↦ f (x, y)) p ν := by
  rw [curryLp_of_memLp h, Lp.eNorm_toLp]

omit [MeasurableSpace β] in
/-- The section at `x` of the indicator of `A ⊆ α × β` is the indicator of the section of `A`. -/
private theorem indicator_section (A : Set (α × β)) (c : E) (x : α) :
    (fun y ↦ A.indicator (fun _ ↦ c) (x, y)) = (Prod.mk x ⁻¹' A).indicator fun _ ↦ c :=
  funext fun _ ↦ (indicator_comp_right (Prod.mk x)).symm

/-- The section classes of `(x, y) ↦ 𝟙_s(x) g(y)` are `𝟙_s g`. -/
@[simp]
theorem curryLp_indicator_prod_univ {s : Set α} (g : Lp E p ν) :
    curryLp p ν ((s ×ˢ univ).indicator fun z ↦ g z.2) = s.indicator fun _ ↦ g := by
  ext1 x
  by_cases hx : x ∈ s
  · have hsec : (fun y ↦ (s ×ˢ univ).indicator (fun z : α × β ↦ g z.2) (x, y)) = g :=
      funext fun y ↦ by simp [hx]
    rw [indicator_of_mem hx, curryLp_of_memLp (hsec.symm ▸ Lp.memLp g)]
    simp only [hsec, Lp.toLp_coeFn]
  · rw [indicator_of_notMem hx, curryLp_congr (g := 0) (.of_forall fun y ↦ by simp [hx]),
      curryLp_zero, Pi.zero_apply]

variable [MeasurableSpace α] {μ : Measure α}

/-- Functions that agree almost everywhere for `μ ⊗ ν` have almost everywhere equal section
classes. -/
theorem curryLp_congr_ae [SFinite ν] {f g : α × β → E} (h : f =ᵐ[μ.prod ν] g) :
    curryLp p ν f =ᵐ[μ] curryLp p ν g := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx using curryLp_congr hx

end Basic

section Measurability

variable [MeasurableSpace α]

/-- For a measurable set `A ⊆ α × β` and a measurable set `S ⊆ β` of finite measure, the class in
`Lᵖ(ν; E)` of the indicator of the truncated section `A_x ∩ S` depends strongly measurably on `x`.
The sets `A` with this property contain the measurable rectangles and are closed under
complements and countable disjoint unions. -/
private theorem stronglyMeasurable_indicatorConstLp_inter [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {S : Set β} (hS : MeasurableSet S) (hνS : ν S ≠ ∞) (c : E) :
    ∀ (A : Set (α × β)) (hA : MeasurableSet A), StronglyMeasurable fun x : α ↦
      indicatorConstLp p ((measurable_prodMk_left (x := x) hA).inter hS)
        (ne_top_of_le_ne_top hνS (measure_mono inter_subset_right)) c := by
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
  · -- The empty set has empty sections.
    convert (stronglyMeasurable_const (b := (0 : Lp E p ν))) using 1
    ext1 x
    exact TauCeti.indicatorConstLp_eq_zero_iff.2 (.inl (by simp))
  · -- A rectangle `B ×ˢ C` has sections `C` over `B` and `∅` elsewhere.
    rintro _ ⟨B, hB, C, hC, rfl⟩
    have hνC : ν (C ∩ S) ≠ ∞ := ne_top_of_le_ne_top hνS (measure_mono inter_subset_right)
    convert (stronglyMeasurable_const (b := indicatorConstLp p (hC.inter hS) hνC c)).indicator
      (s := B) hB using 1
    ext1 x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      congr 1
      rw [mk_preimage_prod_right hx]
    · rw [indicator_of_notMem hx, TauCeti.indicatorConstLp_eq_zero_iff]
      exact .inl (by rw [mk_preimage_prod_right_eq_empty hx, empty_inter, measure_empty])
  · -- The section of a complement is the relative complement in `S` of the section.
    intro A hA hmeas
    convert (stronglyMeasurable_const (b := indicatorConstLp p hS hνS c)).sub hmeas using 1
    ext1 x
    rw [Pi.sub_apply, ← TauCeti.indicatorConstLp_sdiff hS
      ((measurable_prodMk_left (x := x) hA).inter hS) hνS inter_subset_right]
    congr 1
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Set.mem_sdiff]
    tauto
  · -- The section of a disjoint union is the disjoint union of the sections.
    intro A hd hA hmeas
    refine stronglyMeasurable_of_tendsto atTop
      (fun n ↦ Finset.stronglyMeasurable_sum (Finset.range n) fun i _ ↦ hmeas i)
      (tendsto_pi_nhds.2 fun x ↦ ?_)
    have hd' : Pairwise (Function.onFun Disjoint fun i ↦ Prod.mk x ⁻¹' A i ∩ S) :=
      fun i j hij ↦ ((hd hij).preimage _).mono inter_subset_left inter_subset_left
    have hU : (Prod.mk x ⁻¹' ⋃ i, A i) ∩ S = ⋃ i, (Prod.mk x ⁻¹' A i ∩ S) := by
      rw [preimage_iUnion, iUnion_inter]
    have hνU : ν (⋃ i, (Prod.mk x ⁻¹' A i ∩ S)) ≠ ∞ := by
      rw [← hU]
      exact ne_top_of_le_ne_top hνS (measure_mono inter_subset_right)
    have hsum := (TauCeti.hasSum_indicatorConstLp hp
      (fun i ↦ (measurable_prodMk_left (hA i)).inter hS) hd' hνU c).tendsto_sum_nat
    -- The limits differ only in how the union of the sections is written, which is `hU`.
    simp only [Finset.sum_apply, hU]
    exact hsum

/-- The section classes of the indicator of a measurable set with finite sections are the
indicator classes of the sections. -/
theorem curryLp_indicator {A : Set (α × β)} (hA : MeasurableSet A) (c : E) {x : α}
    (hx : ν (Prod.mk x ⁻¹' A) ≠ ∞) :
    curryLp p ν (A.indicator fun _ ↦ c) x =
      indicatorConstLp p (measurable_prodMk_left hA) hx c := by
  have hmem : MemLp (fun y ↦ A.indicator (fun _ ↦ c) (x, y)) p ν := by
    rw [indicator_section]
    exact memLp_indicator_const p (measurable_prodMk_left hA).nullMeasurableSet c (.inr hx)
  refine Lp.ext ((coeFn_curryLp hmem).trans ?_)
  rw [indicator_section]
  exact indicatorConstLp_coeFn.symm

/-- For a σ-finite `ν` and a measurable set `A ⊆ α × β`, the section classes of the indicator
`𝟙_A c` form a strongly measurable function. Truncating the sections to the sets of an exhaustion
of `β` by sets of finite measure reduces this to the finite case. -/
private theorem stronglyMeasurable_curryLp_indicator [Fact (1 ≤ p)] (hp : p ≠ ∞) [SigmaFinite ν]
    {A : Set (α × β)} (hA : MeasurableSet A) (c : E) :
    StronglyMeasurable (curryLp p ν (A.indicator fun _ ↦ c)) := by
  by_cases hc : c = 0
  · rw [hc, indicator_zero, ← Pi.zero_def, curryLp_zero]
    exact stronglyMeasurable_zero
  set G := {x : α | ν (Prod.mk x ⁻¹' A) < ∞}
  have hG : MeasurableSet G := measurableSet_lt (measurable_measure_prodMk_left hA) measurable_const
  have hS (k : ℕ) : ν (spanningSets ν k) ≠ ∞ := (measure_spanningSets_lt_top ν k).ne
  refine stronglyMeasurable_of_tendsto atTop (fun k ↦
    (stronglyMeasurable_indicatorConstLp_inter hp (measurableSet_spanningSets ν k) (hS k) c A
      hA).indicator hG) (tendsto_pi_nhds.2 fun x ↦ ?_)
  by_cases hx : x ∈ G
  · simp only [indicator_of_mem hx]
    rw [curryLp_indicator hA c hx.ne]
    -- The truncations `A_x ∩ S k` exhaust the finite-measure section `A_x`.
    exact TauCeti.tendsto_indicatorConstLp_of_monotone hp
      (fun k ↦ (measurable_prodMk_left hA).inter (measurableSet_spanningSets ν k))
      (fun i j hij ↦ inter_subset_inter_right _ (monotone_spanningSets ν hij))
      (by rw [← inter_iUnion, iUnion_spanningSets, inter_univ]) c
  · simp only [indicator_of_notMem hx]
    rw [curryLp_of_not_memLp]
    · exact tendsto_const_nhds
    rw [indicator_section,
      TauCeti.memLp_indicator_const_iff (measurable_prodMk_left hA).nullMeasurableSet hp]
    exact not_or.2 ⟨hc, not_not.2 (not_lt_top_iff.1 hx)⟩

variable {μ : Measure α}

/-- The `Lᵖ(ν)` distance of the section classes of two functions in `Lᵖ(μ ⊗ ν; E)` is, at almost
every point, the `Lᵖ(ν)` seminorm of the section of their difference. -/
private theorem ae_dist_curryLp [Fact (1 ≤ p)] [SFinite ν] {f g : α × β → E}
    (hf : MemLp f p (μ.prod ν)) (hg : MemLp g p (μ.prod ν)) :
    ∀ᵐ x ∂μ, dist (curryLp p ν f x) (curryLp p ν g x) =
      (eLpNorm (fun y ↦ (f - g) (x, y)) p ν).toReal := by
  filter_upwards [hf.ae_memLp_prod_right, hg.ae_memLp_prod_right] with x hfx hgx
  rw [dist_eq_norm, ← curryLp_sub hfx hgx, ← toReal_eNorm, eNorm_curryLp (hfx.sub hgx)]

/-- The functions in `Lᵖ(μ ⊗ ν; E)` whose section classes are almost everywhere strongly
measurable form a closed set: convergence in `Lᵖ(μ ⊗ ν; E)` is convergence in `μ`-measure of
the section classes, by Tonelli's theorem, hence almost everywhere along a subsequence. -/
private theorem isClosed_setOf_aestronglyMeasurable_curryLp [Fact (1 ≤ p)] [SFinite ν] :
    IsClosed {F : Lp E p (μ.prod ν) | AEStronglyMeasurable (curryLp p ν ⇑F) μ} := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine IsSeqClosed.isClosed fun F F₀ hF hlim ↦ ?_
  set g : ℕ → α → ℝ≥0∞ := fun n x ↦ eLpNorm (fun y ↦ (⇑(F n) - ⇑F₀) (x, y)) p ν
  have hsub (n : ℕ) : MemLp (⇑(F n) - ⇑F₀) p (μ.prod ν) := (Lp.memLp (F n)).sub (Lp.memLp F₀)
  have hg (n : ℕ) : AEStronglyMeasurable (g n) μ :=
    (hsub n).aestronglyMeasurable.eLpNorm_prod_right
  have hnorm (n : ℕ) :
      eLpNorm (fun x ↦ (g n x).toReal) p μ = eLpNorm (⇑(F n) - ⇑F₀) p (μ.prod ν) := by
    rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (hsub n).aestronglyMeasurable]
    refine eLpNorm_congr_eNorm_ae (hg n).aemeasurable.ennreal_toReal.aestronglyMeasurable (hg n) ?_
    filter_upwards [(hsub n).ae_memLp_prod_right] with x hx
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.eLpNorm_ne_top,
      eNorm_eq_self]
  have hr : TendstoInMeasure μ (fun n x ↦ (g n x).toReal) atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 (by
      simpa only [sub_zero, hnorm] using (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim)
  obtain ⟨ns, -, hns⟩ := hr.exists_seq_tendsto_ae
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ hF (ns k)) ?_
  filter_upwards [hns, ae_all_iff.2 fun n ↦ ae_dist_curryLp (Lp.memLp (F n)) (Lp.memLp F₀)]
    with x hx hdist
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [hdist]
  exact hx

/-- **Measurability of the section map.** For `f ∈ Lᵖ(μ ⊗ ν; E)` with `p` finite and `ν`
σ-finite, the section classes `x ↦ [f (x, ·)]` form an almost everywhere strongly measurable
`Lᵖ(ν; E)`-valued function. -/
theorem MemLp.aestronglyMeasurable_curryLp [Fact (1 ≤ p)] (hp : p ≠ ∞) [SigmaFinite ν]
    {f : α × β → E} (hf : MemLp f p (μ.prod ν)) :
    AEStronglyMeasurable (curryLp p ν f) μ := by
  refine MemLp.induction hp (fun f ↦ AEStronglyMeasurable (curryLp p ν f) μ)
    (fun c A hA _ ↦ (stronglyMeasurable_curryLp_indicator hp hA c).aestronglyMeasurable)
    (fun f g _ hf hg hf' hg' ↦ (hf'.add hg').congr ?_)
    isClosed_setOf_aestronglyMeasurable_curryLp
    (fun f g hfg _ hf ↦ hf.congr (curryLp_congr_ae hfg)) hf
  filter_upwards [hf.ae_memLp_prod_right, hg.ae_memLp_prod_right] with x hfx hgx
  exact (curryLp_add hfx hgx).symm

/-- **Iterated norm of the section map.** For `f ∈ Lᵖ(μ ⊗ ν; E)`, the `Lᵖ(μ)` seminorm of the
section classes `x ↦ [f (x, ·)]` is the `Lᵖ(μ ⊗ ν)` seminorm of `f`, provided the section
classes are almost everywhere strongly measurable. -/
theorem MemLp.eLpNorm_curryLp [Fact (1 ≤ p)] [SFinite ν] {f : α × β → E} (hf : MemLp f p (μ.prod ν))
    (hmeas : AEStronglyMeasurable (curryLp p ν f) μ) :
    eLpNorm (curryLp p ν f) p μ = eLpNorm f p (μ.prod ν) := by
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf.aestronglyMeasurable]
  refine eLpNorm_congr_eNorm_ae hmeas hf.aestronglyMeasurable.eLpNorm_prod_right ?_
  filter_upwards [hf.ae_memLp_prod_right] with x hx
  rw [eNorm_curryLp hx, eNorm_eq_self]

/-- For `f ∈ Lᵖ(μ ⊗ ν; E)` with `p` finite and `ν` σ-finite, the section classes form an element
of `Lᵖ(μ; Lᵖ(ν; E))`. -/
theorem MemLp.memLp_curryLp [Fact (1 ≤ p)] (hp : p ≠ ∞) [SigmaFinite ν] {f : α × β → E}
    (hf : MemLp f p (μ.prod ν)) : MemLp (curryLp p ν f) p μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne',
    hf.eLpNorm_curryLp (hf.aestronglyMeasurable_curryLp hp)]
  exact hf.eLpNorm_lt_top

end Measurability

end CurryLp

namespace Lp

variable (𝕜 : Type*) {α β : Type*} (E : Type*) [MeasurableSpace α] [MeasurableSpace β]
  [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (μ : Measure α)
  (ν : Measure β)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [SigmaFinite ν]

/-- **Fubini's theorem for Bochner spaces**, isometric part: for a finite exponent `p` and a
σ-finite `ν`, sending `F ∈ Lᵖ(μ ⊗ ν; E)` to the classes of its sections `x ↦ [F (x, ·)]` is a
linear isometry `Lᵖ(μ ⊗ ν; E) → Lᵖ(μ; Lᵖ(ν; E))`. -/
def curryₗᵢ (hp : p ≠ ∞) : Lp E p (μ.prod ν) →ₗᵢ[𝕜] Lp (Lp E p ν) p μ where
  toFun F := ((Lp.memLp F).memLp_curryLp hp).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [curryLp_congr_ae (Lp.coeFn_add F G), (Lp.memLp F).ae_memLp_prod_right,
      (Lp.memLp G).ae_memLp_prod_right] with x hx hF hG
    rw [hx, Pi.add_apply, ← curryLp_add hF hG]
  map_smul' c F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [curryLp_congr_ae (Lp.coeFn_smul c F), (Lp.memLp F).ae_memLp_prod_right]
      with x hx hF
    rw [hx, Pi.smul_apply, ← curryLp_const_smul c hF]
  norm_map' F := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
      (Lp.memLp F).eLpNorm_curryLp ((Lp.memLp F).aestronglyMeasurable_curryLp hp), Lp.norm_def]

variable {E μ ν}

/-- The image of `F` under `Lp.curryₗᵢ` is represented by the classes of the sections of `F`. -/
theorem coeFn_curryₗᵢ (hp : p ≠ ∞) (F : Lp E p (μ.prod ν)) :
    curryₗᵢ 𝕜 E μ ν hp F =ᵐ[μ] curryLp p ν F :=
  MemLp.coeFn_toLp ((Lp.memLp F).memLp_curryLp hp)

/-- **Section formula.** For almost every `x`, the value of `Lp.curryₗᵢ F` at `x` is represented
by the section `y ↦ F (x, y)`. -/
theorem ae_ae_curryₗᵢ_apply (hp : p ≠ ∞) (F : Lp E p (μ.prod ν)) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, curryₗᵢ 𝕜 E μ ν hp F x y = F (x, y) := by
  filter_upwards [coeFn_curryₗᵢ 𝕜 hp F, (Lp.memLp F).ae_memLp_prod_right] with x hx hFx
  rw [hx]
  exact coeFn_curryLp hFx

/-- **Rectangle formula.** `Lp.curryₗᵢ` sends the class of the indicator of a rectangle `s ×ˢ t`
with value `c` to the class of the indicator of `s` whose value is the class of the indicator of
`t` with value `c`. -/
@[simp]
theorem curryₗᵢ_indicatorConstLp_prod (hp : p ≠ ∞) {s : Set α} {t : Set β} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμs : μ s ≠ ∞) (hνt : ν t ≠ ∞) (c : E) :
    curryₗᵢ 𝕜 E μ ν hp (indicatorConstLp p (hs.prod ht)
        (Measure.prod_prod_ne_top hμs hνt) c) =
      indicatorConstLp p hs hμs (indicatorConstLp p ht hνt c) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_curryₗᵢ (E := E) (μ := μ) (ν := ν) 𝕜 hp _, curryLp_congr_ae
      (indicatorConstLp_coeFn (p := p) (μ := μ.prod ν) (hs := hs.prod ht) (c := c)),
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := indicatorConstLp p ht hνt c)]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  by_cases hx : x ∈ s
  · have hsec : Prod.mk x ⁻¹' s ×ˢ t = t := mk_preimage_prod_right hx
    rw [indicator_of_mem hx, curryLp_indicator (hs.prod ht) c (by rwa [hsec])]
    simp only [hsec]
  · have hsec : Prod.mk x ⁻¹' s ×ˢ t = ∅ := mk_preimage_prod_right_eq_empty hx
    rw [indicator_of_notMem hx, curryLp_indicator (hs.prod ht) c (by simp [hsec]),
      TauCeti.indicatorConstLp_eq_zero_iff]
    exact .inl (by rw [hsec, measure_empty])

/-- Every indicator class `𝟙_s g` with `g ∈ Lᵖ(ν; E)` is in the image of `Lp.curryₗᵢ`: it is the
image of the class of `(x, y) ↦ 𝟙_s(x) g(y)`. -/
private theorem indicatorConstLp_mem_range_curryₗᵢ (hp : p ≠ ∞) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (g : Lp E p ν) :
    indicatorConstLp p hs hμs g ∈ range (curryₗᵢ 𝕜 E μ ν hp) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  set f := (s ×ˢ univ).indicator fun z : α × β ↦ g z.2
  have hf : AEStronglyMeasurable f (μ.prod ν) :=
    ((Lp.stronglyMeasurable g).comp_measurable measurable_snd).indicator
      (hs.prod MeasurableSet.univ) |>.aestronglyMeasurable
  have hmem : MemLp f p (μ.prod ν) := by
    -- The section seminorms are `𝟙_s ‖g‖`, by Tonelli's theorem.
    have hsec : (fun x ↦ eLpNorm (fun y ↦ f (x, y)) p ν) =
        s.indicator fun _ ↦ eLpNorm g p ν := by
      ext1 x
      by_cases hx : x ∈ s <;> simp [f, hx]
    rw [memLp_iff_eLpNorm_of_ne_zero hp0, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf, hsec,
      eLpNorm_indicator_const hs.nullMeasurableSet hp0 hp, eNorm_eq_self]
    exact ENNReal.mul_lt_top (Lp.eLpNorm_lt_top g)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμs)
  refine ⟨hmem.toLp f, Lp.ext ?_⟩
  filter_upwards [coeFn_curryₗᵢ 𝕜 hp (hmem.toLp f), curryLp_congr_ae hmem.coeFn_toLp,
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := g)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, curryLp_indicator_prod_univ]

/-- `Lp.curryₗᵢ` is onto when `E` is complete. -/
theorem curryₗᵢ_surjective [CompleteSpace E] (hp : p ≠ ∞) :
    Function.Surjective (curryₗᵢ 𝕜 E μ ν hp) := by
  intro G
  refine Lp.induction hp (fun G ↦ G ∈ range (curryₗᵢ 𝕜 E μ ν hp))
    (fun c s hs hμs ↦ ?_) (fun f g hf hg _ hF hG ↦ ?_)
    (curryₗᵢ 𝕜 E μ ν hp).isometry.isClosedEmbedding.isClosed_range G
  · rw [Lp.simpleFunc.coe_indicatorConst]
    exact indicatorConstLp_mem_range_curryₗᵢ 𝕜 hp hs hμs.ne c
  · obtain ⟨F, hF⟩ := hF
    obtain ⟨G, hG⟩ := hG
    exact ⟨F + G, by rw [map_add, hF, hG]⟩

variable (E μ ν) in
/-- **Fubini's theorem for Bochner spaces.** For a finite exponent `1 ≤ p < ∞`, a σ-finite `ν`
and a complete `E`, sending `F ∈ Lᵖ(μ ⊗ ν; E)` to the classes of its sections
`x ↦ [F (x, ·)]` is a linear isometric equivalence `Lᵖ(μ ⊗ ν; E) ≃ Lᵖ(μ; Lᵖ(ν; E))`. -/
def curryEquiv [CompleteSpace E] (hp : p ≠ ∞) : Lp E p (μ.prod ν) ≃ₗᵢ[𝕜] Lp (Lp E p ν) p μ :=
  LinearIsometryEquiv.ofSurjective (curryₗᵢ 𝕜 E μ ν hp) (curryₗᵢ_surjective 𝕜 hp)

/-- `Lp.curryEquiv` acts as `Lp.curryₗᵢ`. -/
@[simp]
theorem curryEquiv_apply [CompleteSpace E] (hp : p ≠ ∞) (F : Lp E p (μ.prod ν)) :
    curryEquiv 𝕜 E μ ν hp F = curryₗᵢ 𝕜 E μ ν hp F :=
  congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) F

/-- The inverse of `Lp.curryEquiv` undoes `Lp.curryₗᵢ`. -/
@[simp]
theorem curryEquiv_symm_curryₗᵢ [CompleteSpace E] (hp : p ≠ ∞) (F : Lp E p (μ.prod ν)) :
    (curryEquiv 𝕜 E μ ν hp).symm (curryₗᵢ 𝕜 E μ ν hp F) = F := by
  rw [← curryEquiv_apply, LinearIsometryEquiv.symm_apply_apply]

/-- `Lp.curryₗᵢ` undoes the inverse of `Lp.curryEquiv`. -/
@[simp]
theorem curryₗᵢ_curryEquiv_symm [CompleteSpace E] (hp : p ≠ ∞) (G : Lp (Lp E p ν) p μ) :
    curryₗᵢ 𝕜 E μ ν hp ((curryEquiv 𝕜 E μ ν hp).symm G) = G := by
  rw [← curryEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

/-- **Rectangle formula for the inverse.** The inverse of `Lp.curryEquiv` sends the class of the
indicator of `s` whose value is the class of the indicator of `t` with value `c` to the class of
the indicator of the rectangle `s ×ˢ t` with value `c`. -/
@[simp]
theorem curryEquiv_symm_indicatorConstLp [CompleteSpace E] (hp : p ≠ ∞) {s : Set α} {t : Set β}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hμs : μ s ≠ ∞) (hνt : ν t ≠ ∞) (c : E) :
    (curryEquiv 𝕜 E μ ν hp).symm (indicatorConstLp p hs hμs (indicatorConstLp p ht hνt c)) =
      indicatorConstLp p (hs.prod ht)
        (Measure.prod_prod_ne_top hμs hνt) c := by
  rw [← curryₗᵢ_indicatorConstLp_prod 𝕜 hp hs ht hμs hνt, curryEquiv_symm_curryₗᵢ]

/-- **Section formula for the inverse.** For `G ∈ Lᵖ(μ; Lᵖ(ν; E))`, for almost every `x` the
value `G x` is represented by the section `y ↦ (Lp.curryEquiv).symm G (x, y)`. -/
theorem ae_ae_curryEquiv_symm_apply [CompleteSpace E] (hp : p ≠ ∞) (G : Lp (Lp E p ν) p μ) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, G x y = (curryEquiv 𝕜 E μ ν hp).symm G (x, y) := by
  have h := ae_ae_curryₗᵢ_apply 𝕜 hp ((curryEquiv 𝕜 E μ ν hp).symm G)
  rwa [curryₗᵢ_curryEquiv_symm] at h

section Uniqueness

variable {𝕜 α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] [SigmaFinite ν]

/-- For a finite exponent `p`, an arbitrary `μ` and a σ-finite `ν`, the indicator classes
`𝟙_{s ×ˢ t} c` of rectangles whose sides `s` and `t` are measurable sets of finite measure span a
dense subspace of `Lᵖ(μ ⊗ ν; E)`. Completeness of `E` is not needed. -/
theorem dense_span_indicatorConstLp_prod (hp : p ≠ ∞) :
    Dense (Submodule.span 𝕜 {F : Lp E p (μ.prod ν) | ∃ (s : Set α) (t : Set β)
      (hs : MeasurableSet s) (ht : MeasurableSet t) (hμs : μ s ≠ ∞) (hνt : ν t ≠ ∞) (c : E),
        indicatorConstLp p (hs.prod ht)
          (Measure.prod_prod_ne_top hμs hνt) c = F} :
      Set (Lp E p (μ.prod ν))) := by
  -- `Lp.curryₗᵢ` is an isometry sending this span onto the span of the rectangle tensors
  -- `𝟙_s (𝟙_t c)`, which is dense in `Lᵖ(μ; Lᵖ(ν; E))`.
  set L := curryₗᵢ 𝕜 E μ ν hp
  rw [L.isometry.isUniformInducing.isInducing.dense_iff]
  intro F
  refine closure_mono ?_ (TauCeti.dense_span_indicatorConstLp_indicatorConstLp
    (𝕜 := 𝕜) (X := E) (μ := μ) (ν := ν) hp hp (L F))
  refine (Submodule.span_le (p := (Submodule.span 𝕜 _).map L.toLinearMap)).2 ?_
  rintro _ ⟨s, t, hs, ht, hμs, hνt, c, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨s, t, hs, ht, hμs, hνt, c, rfl⟩,
    curryₗᵢ_indicatorConstLp_prod 𝕜 hp hs ht hμs hνt c⟩

/-- Two continuous linear maps out of `Lᵖ(μ ⊗ ν; E)`, with `p` finite and `ν` σ-finite, that agree
on the indicator classes `𝟙_{s ×ˢ t} c` of all rectangles whose sides are measurable sets of finite
measure are equal. -/
theorem continuousLinearMap_ext_indicatorConstLp_prod {F : Type*} [TopologicalSpace F]
    [AddCommMonoid F] [Module 𝕜 F] [T2Space F] (hp : p ≠ ∞)
    {f g : Lp E p (μ.prod ν) →L[𝕜] F}
    (h : ∀ (s : Set α) (t : Set β) (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hμs : μ s ≠ ∞) (hνt : ν t ≠ ∞) (c : E),
      f (indicatorConstLp p (hs.prod ht)
          (Measure.prod_prod_ne_top hμs hνt) c) =
        g (indicatorConstLp p (hs.prod ht)
          (Measure.prod_prod_ne_top hμs hνt) c)) :
    f = g :=
  ContinuousLinearMap.ext_on (dense_span_indicatorConstLp_prod hp) <| by
    rintro _ ⟨s, t, hs, ht, hμs, hνt, c, rfl⟩
    exact h s t hs ht hμs hνt c

/-- **Uniqueness in Fubini's theorem for Bochner spaces.** `Lp.curryₗᵢ` is the only continuous
linear map `Lᵖ(μ ⊗ ν; E) → Lᵖ(μ; Lᵖ(ν; E))` sending the indicator class `𝟙_{s ×ˢ t} c` of every
rectangle with measurable sides of finite measure to the class `𝟙_s (𝟙_t c)`. -/
theorem eq_curryₗᵢ_of_indicatorConstLp_prod (hp : p ≠ ∞)
    {L : Lp E p (μ.prod ν) →L[𝕜] Lp (Lp E p ν) p μ}
    (h : ∀ (s : Set α) (t : Set β) (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hμs : μ s ≠ ∞) (hνt : ν t ≠ ∞) (c : E),
      L (indicatorConstLp p (hs.prod ht)
          (Measure.prod_prod_ne_top hμs hνt) c) =
        indicatorConstLp p hs hμs (indicatorConstLp p ht hνt c)) :
    L = (curryₗᵢ 𝕜 E μ ν hp).toContinuousLinearMap :=
  continuousLinearMap_ext_indicatorConstLp_prod hp fun s t hs ht hμs hνt c ↦ by
    rw [h, LinearIsometry.coe_toContinuousLinearMap,
      curryₗᵢ_indicatorConstLp_prod 𝕜 hp hs ht hμs hνt c]

/-- **Uniqueness in Fubini's theorem for Bochner spaces**, inverse form. For complete `E`, the
inverse of `Lp.curryEquiv` is the only continuous linear map `Lᵖ(μ; Lᵖ(ν; E)) → Lᵖ(μ ⊗ ν; E)`
sending every rectangle tensor `𝟙_s (𝟙_t c)`, with `s` and `t` measurable sets of finite measure,
to the indicator class `𝟙_{s ×ˢ t} c`: it is the continuous linear extension of this rectangle
formula. -/
theorem eq_curryEquiv_symm_of_indicatorConstLp_indicatorConstLp [CompleteSpace E] (hp : p ≠ ∞)
    {L : Lp (Lp E p ν) p μ →L[𝕜] Lp E p (μ.prod ν)}
    (h : ∀ (s : Set α) (t : Set β) (hs : MeasurableSet s) (ht : MeasurableSet t)
      (hμs : μ s ≠ ∞) (hνt : ν t ≠ ∞) (c : E),
      L (indicatorConstLp p hs hμs (indicatorConstLp p ht hνt c)) =
        indicatorConstLp p (hs.prod ht)
          (Measure.prod_prod_ne_top hμs hνt) c) :
    L = ((curryEquiv 𝕜 E μ ν hp).symm.toContinuousLinearEquiv :
      Lp (Lp E p ν) p μ →L[𝕜] Lp E p (μ.prod ν)) :=
  TauCeti.continuousLinearMap_ext_indicatorConstLp_indicatorConstLp hp hp
    fun s t hs ht hμs hνt c ↦ by simp [h]

end Uniqueness

section ProdMul

variable {𝕜 α β : Type*} [NormedRing 𝕜] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞} [Fact (1 ≤ p)] [SigmaFinite ν]

/-- **Product formula.** `Lp.curryₗᵢ` sends the pointwise product `(x, y) ↦ F x * G y` of
`F ∈ Lᵖ(μ)` and `G ∈ Lᵖ(ν)` (`MeasureTheory.Lp.prodMul`) to the function `x ↦ F x • G`. -/
theorem curryₗᵢ_prodMul_ae_eq (hp : p ≠ ∞) (F : Lp 𝕜 p μ) (G : Lp 𝕜 p ν) :
    curryₗᵢ 𝕜 𝕜 μ ν hp (prodMul F G) =ᵐ[μ] fun x ↦ F x • G := by
  filter_upwards [ae_ae_curryₗᵢ_apply 𝕜 hp (prodMul F G),
    Measure.ae_ae_of_ae_prod (coeFn_prodMul F G)] with x h₁ h₂
  refine Lp.ext ?_
  filter_upwards [h₁, h₂, Lp.coeFn_smul (F x) G] with y hy₁ hy₂ hy₃
  rw [hy₁, hy₂, hy₃, Pi.smul_apply, smul_eq_mul]

end ProdMul

end Lp

/-- **A function of two variables from an `Lᵖ(ν; E)`-valued function.** Let `1 ≤ p < ∞`, let `ν` be
σ-finite and `E` complete, and let `G ∈ Lᵖ(μ; Lᵖ(ν; E))`. Suppose that `G x` is the class of `g x`
for almost every `x`. Then some `f ∈ Lᵖ(μ ⊗ ν; E)` has sections `f (x, ·) = g x` for almost every
`x`, and its norm is the iterated norm of `g`. Nothing is assumed about the measurability of `g` as
a function of two variables; for `g x = G x` this says that `G` is represented by `f`. -/
theorem MemLp.exists_memLp_prod_ae_ae_eq {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α} {ν : Measure β}
    [SigmaFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {G : α → Lp E p ν}
    (hG : MemLp G p μ) {g : α → β → E} (hg : ∀ᵐ x ∂μ, G x =ᵐ[ν] g x) :
    ∃ f : α × β → E, MemLp f p (μ.prod ν) ∧ (∀ᵐ x ∂μ, (fun y ↦ f (x, y)) =ᵐ[ν] g x) ∧
      eLpNorm f p (μ.prod ν) = eLpNorm (fun x ↦ eLpNorm (g x) p ν) p μ := by
  set F := (Lp.curryEquiv ℝ E μ ν hp).symm (hG.toLp G)
  have hF : ∀ᵐ x ∂μ, (fun y ↦ F (x, y)) =ᵐ[ν] g x := by
    filter_upwards [Lp.ae_ae_curryEquiv_symm_apply ℝ hp (hG.toLp G), hG.coeFn_toLp, hg]
      with x hx hGx hgx
    rw [hGx] at hx
    filter_upwards [hx, hgx] with y hy hgy
    rw [← hy, hgy]
  refine ⟨F, Lp.memLp F, hF, ?_⟩
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (Lp.aestronglyMeasurable F),
    eLpNorm_congr_ae (hF.mono fun x hx ↦ eLpNorm_congr_ae hx)]

/-- A jointly a.e. strongly measurable function whose sections represent an `Lᵖ` family of `Lᵖ`
functions, `1 ≤ p ≤ ∞`, is in `Lᵖ` of the product. -/
theorem MemLp.memLp_prod_of_ae_ae_eq {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite ν] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {G : α → Lp E p ν} (hG : MemLp G p μ) {f : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (h : ∀ᵐ x ∂μ, G x =ᵐ[ν] fun y ↦ f (x, y)) :
    MemLp f p (μ.prod ν) := by
  refine (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').2 ?_
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf]
  refine (eLpNorm_congr_eNorm_ae hf.eLpNorm_prod_right hG.aestronglyMeasurable ?_).trans_lt
    hG.eLpNorm_lt_top
  filter_upwards [h] with x hx
  rw [← eLpNorm_congr_ae hx, eNorm_eq_self, Lp.eNorm_def]

/-- A family of `Lᵖ` functions that is a.e. strongly measurable in the parameter has a
jointly strongly measurable representative for `1 ≤ p < ∞`. No bound on the norms of the
sections is required. -/
theorem AEStronglyMeasurable.exists_stronglyMeasurable_prod_ae_ae_eq
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α} {ν : Measure β} [SFinite μ]
    [SigmaFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {G : α → Lp E p ν}
    (hG : AEStronglyMeasurable G μ) :
    ∃ f : α × β → E, StronglyMeasurable f ∧ ∀ᵐ x ∂μ, (fun y ↦ f (x, y)) =ᵐ[ν] G x := by
  -- Normalize the sections and use a finite measure with the same null sets.
  have hu : MemLp (fun x ↦ NormedSpace.normalize (G x)) p μ.toFinite := by
    refine MemLp.of_bound ?_ 1 (.of_forall fun _ ↦ NormedSpace.norm_normalize_le_one _)
    exact (hG.norm.inv₀.smul hG).mono_ac (toFinite_absolutelyContinuous μ)
  obtain ⟨g, hg, hgu, -⟩ := hu.exists_memLp_prod_ae_ae_eq hp
    (g := fun x ↦ ⇑(NormedSpace.normalize (G x))) (.of_forall fun _ ↦ .rfl)
  have hf : AEStronglyMeasurable (fun z : α × β ↦ ‖G z.1‖ • g z) (μ.toFinite.prod ν) :=
    (hG.norm.mono_ac (toFinite_absolutelyContinuous μ)).comp_fst.smul hg.aestronglyMeasurable
  refine ⟨hf.mk _, hf.stronglyMeasurable_mk, ?_⟩
  rw [← ae_toFinite (μ := μ)]
  filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk.symm, hgu] with x hx hux
  have heq := Lp.coeFn_smul_ae_eq_of_ae_eq ‖G x‖ hux.symm
  rw [NormedSpace.norm_smul_normalize] at heq
  exact Filter.EventuallyEq.trans hx heq.symm

/-- **A family of functions with finite mixed norm is an element of a Bochner space.** Let
`1 ≤ p < ∞` and `1 ≤ r < ∞`, let `ν` be σ-finite, `E` complete and `q ≠ 0`. If
`G : α → Lᵖ(ν; E)` is a.e. strongly measurable and its mixed norm
`‖x ↦ ‖G x‖_{L^r(ν)}‖_{L^q(μ)}` is finite, then some `Φ ∈ L^q(μ; L^r(ν; E))` agrees with `G x` for
almost every `x`. Its norm is that mixed norm, by
`MeasureTheory.eLpNorm_eLpNorm_eq_eNorm_of_ae_eq`. -/
theorem AEStronglyMeasurable.exists_ae_ae_eq_of_eLpNorm_eLpNorm_lt_top
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α} {ν : Measure β} [SFinite μ]
    [SigmaFinite ν] {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp : p ≠ ∞) (hr : r ≠ ∞)
    (hq : q ≠ 0) {G : α → Lp E p ν} (hG : AEStronglyMeasurable G μ)
    (hGq : eLpNorm (fun x ↦ eLpNorm (G x) r ν) q μ < ∞) :
    ∃ Φ : Lp (Lp E r ν) q μ, ∀ᵐ x ∂μ, (Φ x : β → E) =ᵐ[ν] G x := by
  obtain ⟨f, hf, hfG⟩ := hG.exists_stronglyMeasurable_prod_ae_ae_eq hp
  -- Divide each section by `max 1 ‖f (x, ·)‖_r`, so that the sections lie in the unit ball of
  -- `L^r(ν)`, and pass to a finite measure with the same null sets.
  set n : α → ℝ := fun x ↦ max 1 (eLpNorm (fun y ↦ f (x, y)) r ν).toReal
  have hn : AEStronglyMeasurable n μ :=
    (aemeasurable_const.max (AEMeasurable.ennreal_toReal
      (hf.aestronglyMeasurable.eLpNorm_prod_right (p := r)).aemeasurable)).aestronglyMeasurable
  have hnpos (x : α) : 0 < n x := lt_max_of_lt_left one_pos
  have hfin : ∀ᵐ x ∂μ, eLpNorm (fun y ↦ f (x, y)) r ν < ∞ := by
    filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top hq hGq.ne, hfG] with x hx hxG
    rwa [eLpNorm_congr_ae hxG]
  set g : α × β → E := fun z ↦ (n z.1)⁻¹ • f z
  have hg : AEStronglyMeasurable g (μ.toFinite.prod ν) :=
    (hn.inv₀.mono_ac (toFinite_absolutelyContinuous μ)).comp_fst.smul hf.aestronglyMeasurable
  have hgsec : ∀ᵐ x ∂μ, eLpNorm (fun y ↦ g (x, y)) r ν ≤ 1 := by
    filter_upwards [hfin] with x hx
    have hgx : (fun y ↦ g (x, y)) = (n x)⁻¹ • fun y ↦ f (x, y) := rfl
    have hle : eLpNorm (fun y ↦ f (x, y)) r ν ≤ ‖n x‖ₑ :=
      ((ENNReal.le_ofReal_iff_toReal_le hx.ne (hnpos x).le).2 (le_max_right _ _)).trans
        (Real.ofReal_le_eNorm _)
    rw [hgx, eLpNorm_const_smul, eNorm_inv (hnpos x).ne']
    grw [hle]
    exact ENNReal.inv_mul_le_one _
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hgr : MemLp g r (μ.toFinite.prod ν) := by
    rw [memLp_iff_eLpNorm_of_ne_zero hr0, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hg]
    refine (eLpNorm_mono_eNorm_ae (g := fun _ ↦ (1 : ℝ)) hg.eLpNorm_prod_right ?_).trans_lt ?_
    · rw [ae_toFinite]
      filter_upwards [hgsec] with x hx
      simpa using hx
    · exact (memLp_const 1).eLpNorm_lt_top
  -- Multiply the section classes back by `max 1 ‖f (x, ·)‖_r`.
  set Ψ : α → Lp E r ν := fun x ↦ n x • curryLp r ν g x
  have hΨG : ∀ᵐ x ∂μ, (Ψ x : β → E) =ᵐ[ν] G x := by
    have hsec := hgr.ae_memLp_prod_right
    rw [ae_toFinite] at hsec
    filter_upwards [hsec, hfG] with x hx hxG
    filter_upwards [Lp.coeFn_smul (n x) (curryLp r ν g x), coeFn_curryLp hx, hxG] with y h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, ← h₃, smul_inv_smul₀ (hnpos x).ne']
  have hΨm : AEStronglyMeasurable Ψ μ :=
    hn.smul ((hgr.aestronglyMeasurable_curryLp hr).mono_ac (absolutelyContinuous_toFinite μ))
  have hΨ : MemLp Ψ q μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero hq]
    refine (eLpNorm_congr_eNorm_ae hΨm (aestronglyMeasurable_of_eLpNorm_ne_top hGq.ne) ?_).trans_lt
      hGq
    filter_upwards [hΨG] with x hx
    rw [Lp.eNorm_def, eLpNorm_congr_ae hx, eNorm_eq_self]
  refine ⟨hΨ.toLp Ψ, ?_⟩
  filter_upwards [hΨ.coeFn_toLp, hΨG] with x hx hxG
  rwa [hx]

end MeasureTheory

open MeasureTheory in
/-- An iterated Bochner sum of scalar-vector tensors converges in the product norm
to the uncurried sum. Each scalar coefficient may be given by any representative. -/
theorem HasSum.tendsto_eLpNorm_sum_smul_prod {ι Ω α 𝕜 E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {ν : Measure Ω} {μ : Measure α} [SigmaFinite μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : ι → Lp 𝕜 p ν} {f : ι → Lp E p μ} {F : Lp (Lp E p μ) p ν}
    (h : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (f i)).compLp (a i)) F)
    (hp : p ≠ ∞) {r : ι → Ω → 𝕜} (ha : ∀ i, ⇑(a i) =ᵐ[ν] r i) :
    Tendsto (fun s : Finset ι ↦ eLpNorm (fun z : Ω × α ↦
      (∑ i ∈ s, r i z.1 • f i z.2) - (Lp.curryEquiv 𝕜 E ν μ hp).symm F z)
        p (ν.prod μ)) atTop (𝓝 0) := by
  let G := (Lp.curryEquiv 𝕜 E ν μ hp).symm F
  refine (tendsto_iff_eNorm_sub_tendsto_zero.mp h).congr' (.of_forall fun s ↦ ?_)
  have hm : AEStronglyMeasurable (fun z : Ω × α ↦ ∑ i ∈ s, r i z.1 • f i z.2)
      (ν.prod μ) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((Lp.aestronglyMeasurable (a i)).congr (ha i)).comp_fst.smul
        (Lp.aestronglyMeasurable (f i)).comp_snd
  have hm' : AEStronglyMeasurable (fun z : Ω × α ↦
      (∑ i ∈ s, r i z.1 • f i z.2) - G z) (ν.prod μ) := hm.sub (Lp.aestronglyMeasurable G)
  dsimp only
  rw [Lp.eNorm_def, ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable _),
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hm']
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub
    (∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (f i)).compLp (a i)) F,
    Lp.coeFn_sum_toSpanSingleton_compLp s a f,
    (eventually_all_finset s).mpr (fun i _ ↦ ha i), Lp.ae_ae_curryEquiv_symm_apply 𝕜 hp F]
    with ω hsub hsum hω hF
  rw [hsub, Pi.sub_apply, hsum, Finset.sum_congr rfl
    (fun i hi ↦ congrArg (· • f i) (hω i hi)), Lp.eNorm_def]
  exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
    ((Lp.coeFn_finsetSum_smul s (fun i ↦ r i ω) f).sub hF))
