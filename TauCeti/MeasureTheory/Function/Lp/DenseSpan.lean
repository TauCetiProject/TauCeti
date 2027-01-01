/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Topology.Algebra.Module.Span

/-!
# Dense spans of indicator classes in Bochner `Lᵖ` spaces

Let `1 ≤ p < ∞` and let `E` be a normed space. Simple functions are dense in the Bochner space
`Lᵖ(μ; E)`, so the indicator classes `𝟙_s c`, for measurable sets `s` of finite measure and
constants `c ∈ E`, span a dense subspace. This file shows that much smaller families of indicator
classes already have dense span, in the form needed to identify continuous linear maps out of
`Lᵖ(μ; E)` by their values on such classes and to approximate Bochner functions by finite sums.

* The constants may be restricted to any set `D ⊆ E` whose span is dense in `E`
  (`MeasureTheory.Lp.eq_top_of_forall_indicatorConstLp_mem`): a closed subspace of `Lᵖ(μ; E)`
  containing `𝟙_s c` for all such `s` and all `c ∈ D` is the whole space.
* The sets may be restricted to a measure-dense family `𝒜`, one whose members approximate every
  measurable set of finite measure in measure of the symmetric difference
  (`MeasureTheory.Measure.MeasureDense.topologicalClosure_span_indicatorConstLp_eq_top`). By
  Mathlib's `MeasureTheory.Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite` and
  `MeasureTheory.Measure.MeasureDense.of_generateFrom_isSetAlgebra_sigmaFinite`, every algebra of
  sets generating the σ-algebra is measure-dense when the measure is finite, or when the algebra
  contains a countable cover of the space by sets of finite measure.
* The sets may be restricted to a π-system `𝒞` generating the σ-algebra and containing a
  countable cover of the space by sets of finite measure
  (`IsPiSystem.topologicalClosure_span_indicatorConstLp_eq_top`); only the members of `𝒞` of
  finite measure are used. Consequently every vector space of functions that contains these
  indicator functions up to null sets approximates each `Lᵖ` function
  (`MeasureTheory.MemLp.exists_mem_eLpNorm_sub_lt_of_isPiSystem`).
* On the real line, for a locally finite measure, the indicator classes of the bounded intervals
  `(a, b]` span a dense subspace, since they form a π-system generating the Borel sets
  (`MeasureTheory.Lp.topologicalClosure_span_indicatorConstLp_Ioc_eq_top`).
* The elementary tensors `s ↦ φ(s) x`, for scalar `φ ∈ Lᵖ(μ)` and `x ∈ E`, span a dense subspace
  (`MeasureTheory.Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top`). It is enough to let
  `φ` run through a set with dense span in `Lᵖ(μ)`
  (`MeasureTheory.Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top_of_span_closure_eq_top`).
* For `1 ≤ p < ∞`, postcomposition by a continuous semilinear map with dense range preserves
  dense range on `Lᵖ` (`ContinuousLinearMap.denseRange_compLpL`); the images of simple functions
  with support of finite measure are then already dense
  (`ContinuousLinearMap.dense_compLp_simpleFunc`).
* For `1 ≤ p < ∞`, if the finite sums of the images of a family of semilinear maps are dense in the
  target, the same holds for the postcompositions by these maps on `Lᵖ`
  (`ContinuousLinearMap.denseRange_lsum_compLpL`). This allows one to extend maps on finite sums
  to all functions with values in a closed span, even when the family is linearly dependent.

Restricting the constants to a set of dense span lets the results be iterated: for instance, when
also `1 ≤ q < ∞`, the classes `𝟙_A (𝟙_B x)` of rectangle tensors, with `A` and `B` measurable sets
of finite measure and `x ∈ E`, span a dense subspace of `Lᵖ(μ; L^q(ν; E))`, taking for `D` the
indicator classes `𝟙_B x` in `L^q(ν; E)`. The restriction `q < ∞` is needed: for `q = ∞` these
indicator classes need not have dense span in `L^∞(ν; E)`.

## Implementation notes

The π-system statement is proved by a Dynkin system argument: inside a fixed member `B` of the
cover, the measurable sets `t` for which `𝟙_{t ∩ B} c` lies in the closed span are closed under
relative complements and countable disjoint unions, the latter because `Lᵖ` norms of indicators of
the tails of a disjoint union of finite measure tend to zero for `p < ∞`
(`TauCeti.indicatorConstLp_iUnion_mem`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Lemma 1.2.19.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α 𝕜 E : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NormedAddCommGroup E]

section IndicatorMem

variable {V : Set (Lp E p μ)} {c : E}

omit [Fact (1 ≤ p)] in
/-- Membership of an indicator class in a set of `Lᵖ` classes depends only on the underlying set,
not on the proofs of its measurability and finiteness of measure. -/
private theorem indicatorConstLp_mem_of_eq {s t : Set α} (hst : s = t) {hs : MeasurableSet s}
    {ht : MeasurableSet t} {hμs : μ s ≠ ∞} {hμt : μ t ≠ ∞}
    (h : indicatorConstLp p hs hμs c ∈ V) : indicatorConstLp p ht hμt c ∈ V := by
  subst hst
  exact h

/-- **Dynkin step.** Let `𝒞` be a π-system generating the σ-algebra and let `B ∈ 𝒞` have finite
measure. If a closed additive subgroup of `Lᵖ`, `p < ∞`, contains the indicator classes of the
members of `𝒞` of finite measure, it contains the indicator class of `t ∩ B` for every measurable
set `t`. -/
private theorem indicatorConstLp_inter_mem {V : AddSubgroup (Lp E p μ)}
    (hV : IsClosed (V : Set (Lp E p μ))) (hp : p ≠ ∞) {𝒞 : Set (Set α)} (h𝒞 : IsPiSystem 𝒞)
    (hgen : m = MeasurableSpace.generateFrom 𝒞) {c : E}
    (hgenP : ∀ s ∈ 𝒞, ∀ (hs : MeasurableSet s) (hμs : μ s ≠ ∞), indicatorConstLp p hs hμs c ∈ V)
    {B : Set α} (hB : B ∈ 𝒞) (hBμ : μ B ≠ ∞) {t : Set α} (ht : MeasurableSet t)
    (htB : MeasurableSet (t ∩ B)) (hμ : μ (t ∩ B) ≠ ∞) : indicatorConstLp p htB hμ c ∈ V := by
  -- `P u` says that the indicator class of `u` lies in `V`
  let P : Set α → Prop := fun u ↦
    ∀ (hu : MeasurableSet u) (hμu : μ u ≠ ∞), indicatorConstLp p hu hμu c ∈ V
  have hemptyP : P ∅ := fun _ _ ↦ by simp
  have hBm : MeasurableSet B := hgen ▸ MeasurableSpace.measurableSet_generateFrom hB
  have hsub : ∀ u ⊆ B, μ u ≠ ∞ := fun u hu ↦ measure_ne_top_of_subset hu hBμ
  refine MeasurableSpace.induction_on_inter (C := fun u _ ↦ P (u ∩ B)) hgen h𝒞
    (by simpa using hemptyP) ?_ ?_ ?_ t ht htB hμ
  · intro u hu
    rcases (u ∩ B).eq_empty_or_nonempty with he | hne
    · exact he ▸ hemptyP
    · exact hgenP _ (h𝒞 _ hu _ hB hne)
  · -- `𝟙_{uᶜ ∩ B} = 𝟙_B - 𝟙_{u ∩ B}`
    intro u hum hu huc hμu
    have hunion : (uᶜ ∩ B) ∪ (u ∩ B) = B := by
      rw [← union_inter_distrib_right, compl_union_self, univ_inter]
    have hsum := indicatorConstLp_disjoint_union (p := p) huc (hum.inter hBm) hμu
      (hsub _ inter_subset_right) (disjoint_compl_left.mono inter_subset_left inter_subset_left) c
    have hB' : indicatorConstLp p (huc.union (hum.inter hBm))
        (hsub _ (union_subset inter_subset_right inter_subset_right)) c ∈ V :=
      indicatorConstLp_mem_of_eq hunion.symm (hgenP _ hB hBm hBμ)
    rw [hsum] at hB'
    simpa using V.sub_mem hB' (hu (hum.inter hBm) (hsub _ inter_subset_right))
  · intro f hfd hfm hf _ hμf
    simp_rw [iUnion_inter] at hμf ⊢
    exact TauCeti.indicatorConstLp_iUnion_mem hV hp (fun i ↦ (hfm i).inter hBm)
      (hfd.mono fun i j h ↦ h.mono inter_subset_left inter_subset_left) hμf
      fun i ↦ hf i ((hfm i).inter hBm)

end IndicatorMem

section Module

variable [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- Let `1 ≤ p < ∞` and let `D ⊆ E` have dense span. A closed submodule of `Lᵖ(μ; E)` containing
the indicator classes `𝟙_s c` of all measurable sets `s` of finite measure and all `c ∈ D` is the
whole space. -/
theorem Lp.eq_top_of_forall_indicatorConstLp_mem (hp : p ≠ ∞) {D : Set E}
    (hD : (Submodule.span 𝕜 D).topologicalClosure = ⊤) {V : Submodule 𝕜 (Lp E p μ)}
    (hV : IsClosed (V : Set (Lp E p μ)))
    (h : ∀ s (hs : MeasurableSet s) (hμs : μ s ≠ ∞), ∀ c ∈ D, indicatorConstLp p hs hμs c ∈ V) :
    V = ⊤ := by
  -- for a fixed set, the constants whose indicator classes lie in `V` form a closed submodule
  have hall : ∀ s (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E),
      indicatorConstLp p hs hμs c ∈ V := by
    intro s hs hμs c
    let L := TauCeti.indicatorConstLpL 𝕜 p hs hμs (E := E)
    have hle : (Submodule.span 𝕜 D).topologicalClosure ≤ V.comap (L : E →ₗ[𝕜] Lp E p μ) :=
      Submodule.topologicalClosure_minimal _
        (Submodule.span_le.2 fun c hc ↦ by simpa [L] using h s hs hμs c hc)
        (by simpa only [Submodule.comap_coe, ContinuousLinearMap.coe_coe] using
          hV.preimage L.continuous)
    rw [hD] at hle
    simpa [L] using hle (Submodule.mem_top (x := c))
  refine Submodule.eq_top_iff'.2 fun f ↦ ?_
  induction f using Lp.induction hp with
  | indicatorConst c hs hμs =>
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact hall _ hs hμs.ne c
  | add _ _ _ hf hg => exact V.add_mem hf hg
  | isClosed => exact hV

/-- Let `1 ≤ p < ∞`, let `𝒜` be a measure-dense family of sets and let `D ⊆ E` have dense span.
The indicator classes `𝟙_s c`, for `s ∈ 𝒜` of finite measure and `c ∈ D`, span a dense subspace
of `Lᵖ(μ; E)`. -/
theorem Measure.MeasureDense.topologicalClosure_span_indicatorConstLp_eq_top
    {𝒜 : Set (Set α)} (h𝒜 : μ.MeasureDense 𝒜) (hp : p ≠ ∞) {D : Set E}
    (hD : (Submodule.span 𝕜 D).topologicalClosure = ⊤) :
    (Submodule.span 𝕜 {f : Lp E p μ | ∃ s ∈ 𝒜, ∃ (hs : MeasurableSet s) (hμs : μ s ≠ ∞),
      ∃ c ∈ D, indicatorConstLp p hs hμs c = f}).topologicalClosure = ⊤ := by
  have : Fact (p ≠ ∞) := ⟨hp⟩
  refine Lp.eq_top_of_forall_indicatorConstLp_mem hp hD
    (Submodule.isClosed_topologicalClosure _) fun s hs hμs c hc ↦ ?_
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  refine closure_mono ?_ (h𝒜.indicatorConstLp_subset_closure p c ⟨s, hs, hμs, rfl⟩)
  rintro _ ⟨t, ht, hμt, rfl⟩
  exact Submodule.subset_span ⟨t, ht, h𝒜.measurable t ht, hμt, c, hc, rfl⟩

/-- Let `1 ≤ p < ∞`, let `𝒞` be a π-system generating the σ-algebra and containing a countable
cover of the space by sets of finite measure, and let `D ⊆ E` have dense span. The indicator
classes `𝟙_s c`, for `s ∈ 𝒞` of finite measure and `c ∈ D`, span a dense subspace of
`Lᵖ(μ; E)`. -/
theorem _root_.IsPiSystem.topologicalClosure_span_indicatorConstLp_eq_top {𝒞 : Set (Set α)}
    (h𝒞 : IsPiSystem 𝒞) (hgen : m = MeasurableSpace.generateFrom 𝒞)
    (S : μ.FiniteSpanningSetsIn 𝒞) (hp : p ≠ ∞) {D : Set E}
    (hD : (Submodule.span 𝕜 D).topologicalClosure = ⊤) :
    (Submodule.span 𝕜 {f : Lp E p μ | ∃ s ∈ 𝒞, ∃ (hs : MeasurableSet s) (hμs : μ s ≠ ∞),
      ∃ c ∈ D, indicatorConstLp p hs hμs c = f}).topologicalClosure = ⊤ := by
  set V := (Submodule.span 𝕜 {f : Lp E p μ | ∃ s ∈ 𝒞, ∃ (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞), ∃ c ∈ D, indicatorConstLp p hs hμs c = f}).topologicalClosure
  have hV : IsClosed (V : Set (Lp E p μ)) := Submodule.isClosed_topologicalClosure _
  have h𝒞m : ∀ s ∈ 𝒞, MeasurableSet s := fun s hs ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hs
  have hSm : ∀ n, MeasurableSet (S.set n) := fun n ↦ h𝒞m _ (S.set_mem n)
  refine Lp.eq_top_of_forall_indicatorConstLp_mem hp hD hV fun t ht hμt c hc ↦ ?_
  have hgenP : ∀ s ∈ 𝒞, ∀ (hs : MeasurableSet s) (hμs : μ s ≠ ∞),
      indicatorConstLp p hs hμs c ∈ V.toAddSubgroup := fun s hs hsm hμs ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨s, hs, hsm, hμs, c, hc, rfl⟩)
  -- `t` is the disjoint union of its traces on the members of the cover with the earlier members
  -- removed, and each trace is handled by the Dynkin step
  have ht' : t = ⋃ n, (t ∩ disjointed S.set n) ∩ S.set n := by
    simp_rw [inter_assoc, inter_eq_left.2 (disjointed_subset S.set _), ← inter_iUnion,
      iUnion_disjointed, S.spanning, inter_univ]
  have hm : ∀ n, MeasurableSet (t ∩ disjointed S.set n) := fun n ↦
    ht.inter (MeasurableSet.disjointed hSm n)
  have key := TauCeti.indicatorConstLp_iUnion_mem hV hp (fun n ↦ (hm n).inter (hSm n))
    ((disjoint_disjointed S.set).mono fun i j h ↦ h.mono
      (inter_subset_left.trans inter_subset_right) (inter_subset_left.trans inter_subset_right))
    (ht' ▸ hμt) fun n ↦ indicatorConstLp_inter_mem hV hp h𝒞 hgen hgenP (S.set_mem n)
      (S.finite n).ne (hm n) _
  exact indicatorConstLp_mem_of_eq ht'.symm key

/-- Let `1 ≤ p < ∞`, let `𝒞` be a generating π-system with countably many sets of finite measure
that cover the space, and let `D` have dense span. A vector space `V` of functions that contains
each `𝟙_s c`, for `s ∈ 𝒞` of finite measure and `c ∈ D`, up to a null set, approximates every `Lᵖ`
function. The elements of `V` are functions, not classes modulo null sets, so this serves spaces
whose elements carry more structure than their class. -/
theorem MemLp.exists_mem_eLpNorm_sub_lt_of_isPiSystem {𝒞 : Set (Set α)} (h𝒞 : IsPiSystem 𝒞)
    (hgen : m = MeasurableSpace.generateFrom 𝒞) (S : μ.FiniteSpanningSetsIn 𝒞) (hp : p ≠ ∞)
    {D : Set E} (hD : (Submodule.span 𝕜 D).topologicalClosure = ⊤) {V : Submodule 𝕜 (α → E)}
    (hV : ∀ s ∈ 𝒞, μ s ≠ ∞ → ∀ c ∈ D, ∃ f ∈ V, f =ᵐ[μ] s.indicator fun _ ↦ c) {g : α → E}
    (hg : MemLp g p μ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ f ∈ V, eLpNorm (f - g) p μ < ε := by
  have hmem : hg.toLp g ∈ (Submodule.span 𝕜 {f : Lp E p μ | ∃ s ∈ 𝒞, ∃ (hs : MeasurableSet s)
      (hμs : μ s ≠ ∞), ∃ c ∈ D, indicatorConstLp p hs hμs c = f}).topologicalClosure := by
    rw [h𝒞.topologicalClosure_span_indicatorConstLp_eq_top hgen S hp hD]
    exact Submodule.mem_top
  obtain ⟨y, hy, hgy⟩ := EMetric.mem_closure_iff.1 hmem ε hε
  -- every element of the span has a representative in `V`
  suffices h : ∃ f ∈ V, f =ᵐ[μ] y by
    obtain ⟨f, hf, hfy⟩ := h
    refine ⟨f, hf, ?_⟩
    rw [edist_comm, Lp.edist_def] at hgy
    exact (eLpNorm_congr_ae (hfy.sub hg.coeFn_toLp.symm)).trans_lt hgy
  clear hgy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, hsm, hμs, c, hc, rfl⟩ := hy
    obtain ⟨f, hf, hfs⟩ := hV s hs hμs c hc
    exact ⟨f, hf, hfs.trans indicatorConstLp_coeFn.symm⟩
  | zero => exact ⟨0, zero_mem V, (Lp.coeFn_zero E p μ).symm⟩
  | add y y' _ _ h h' =>
    obtain ⟨f, hf, hfy⟩ := h
    obtain ⟨f', hf', hfy'⟩ := h'
    exact ⟨f + f', add_mem hf hf', (hfy.add hfy').trans (Lp.coeFn_add y y').symm⟩
  | smul c y _ h =>
    obtain ⟨f, hf, hfy⟩ := h
    exact ⟨c • f, V.smul_mem c hf, (hfy.const_smul c).trans (Lp.coeFn_smul c y).symm⟩

/-- Let `1 ≤ p < ∞` and let `ν` be a locally finite measure on `ℝ`. The indicator classes
`𝟙_(a, b] c` of bounded intervals, with `c ∈ E`, span a dense subspace of `Lᵖ(ν; E)`. -/
theorem Lp.topologicalClosure_span_indicatorConstLp_Ioc_eq_top {ν : Measure ℝ}
    [IsLocallyFiniteMeasure ν] (hp : p ≠ ∞) :
    (Submodule.span 𝕜 {f : Lp E p ν | ∃ (a b : ℝ) (c : E),
      indicatorConstLp p measurableSet_Ioc (measure_Ioc_lt_top (a := a) (b := b)).ne c = f}
      ).topologicalClosure = ⊤ := by
  have hcover : ν.FiniteSpanningSetsIn {A : Set ℝ | ∃ a b, a < b ∧ Ioc a b = A} :=
    { set := fun n ↦ Ioc (-(n + 1 : ℝ)) (n + 1)
      set_mem := fun n ↦ ⟨_, _, by linarith, rfl⟩
      finite := fun _ ↦ measure_Ioc_lt_top
      spanning := eq_univ_of_forall fun x ↦ by
        obtain ⟨n, hn⟩ := exists_nat_gt |x|
        exact mem_iUnion.2 ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩ }
  have hD : (Submodule.span 𝕜 (univ : Set E)).topologicalClosure = ⊤ := by
    rw [Submodule.span_univ]
    exact eq_top_iff.2 (Submodule.le_topologicalClosure _)
  refine top_unique ?_
  rw [← (isPiSystem_Ioc (id : ℝ → ℝ) id).topologicalClosure_span_indicatorConstLp_eq_top
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ℝ)) hcover hp hD]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨_, ⟨a, b, -, rfl⟩, -, -, c, -, rfl⟩
  exact ⟨a, b, c, rfl⟩

end Module

/-- Let `1 ≤ p < ∞`. The elementary tensors `s ↦ φ(s) x`, for scalar `φ ∈ Lᵖ(μ)` and `x ∈ E`,
span a dense subspace of the Bochner space `Lᵖ(μ; E)`. Here `s ↦ φ(s) x` is the composition of
`φ` with `c ↦ c • x`. -/
theorem Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] (hp : p ≠ ∞) :
    (Submodule.span 𝕜 {f : Lp E p μ | ∃ (φ : Lp 𝕜 p μ) (x : E),
      (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp φ = f}).topologicalClosure = ⊤ := by
  refine Lp.eq_top_of_forall_indicatorConstLp_mem hp (D := univ)
    (by rw [Submodule.span_univ]; exact eq_top_iff.2 (Submodule.le_topologicalClosure _))
    (Submodule.isClosed_topologicalClosure _) fun s hs hμs c _ ↦ ?_
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨indicatorConstLp p hs hμs 1, c,
    ?_⟩)
  rw [ContinuousLinearMap.compLp_indicatorConstLp, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul]

/-- Let `1 ≤ p < ∞`. If a set `D` of scalar functions has dense span in `Lᵖ(μ)`, then the
elementary tensors `s ↦ φ(s) x` with `φ ∈ D` and `x ∈ E` have dense span in `Lᵖ(μ; E)`. -/
theorem Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top_of_span_closure_eq_top
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] (hp : p ≠ ∞) {D : Set (Lp 𝕜 p μ)}
    (hD : (Submodule.span 𝕜 D).topologicalClosure = ⊤) :
    (Submodule.span 𝕜 {f : Lp E p μ | ∃ φ ∈ D, ∃ x : E,
      (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp φ = f}).topologicalClosure = ⊤ := by
  set W := Submodule.span 𝕜 {f : Lp E p μ | ∃ φ ∈ D, ∃ x : E,
    (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp φ = f}
  rw [eq_top_iff, ← Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top (𝕜 := 𝕜) hp]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    W.isClosed_topologicalClosure
  rintro _ ⟨φ, x, rfl⟩
  -- For fixed `x` the map `φ ↦ (s ↦ φ(s) x)` is continuous, and it sends `D` into `W`.
  simpa only [SetLike.mem_coe, ContinuousLinearMap.compLpL_apply] using
    ((ContinuousLinearMap.toSpanSingleton 𝕜 x).compLpL p μ).continuous.apply_mem_of_dense_span
      (Submodule.dense_iff_topologicalClosure_eq_top.2 hD) W.isClosed_topologicalClosure
      (fun ψ hψ ↦ W.le_topologicalClosure (Submodule.subset_span
        ⟨ψ, hψ, x, (ContinuousLinearMap.compLpL_apply _ ψ).symm⟩)) φ

end MeasureTheory

namespace ContinuousLinearMap

open Function MeasureTheory Set

variable {α 𝕜 𝕜' E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜' F] {σ : 𝕜 →+* 𝕜'}
  [RingHomIsometric σ] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If finite sums of vectors of the form `L i x`, for a family of continuous semilinear maps
`L i`, are dense in `F`, then finite sums of postcompositions by the `L i` are dense in
`Lᵖ(μ; F)` for `1 ≤ p < ∞`, over an arbitrary measure. -/
theorem denseRange_lsum_compLpL {ι : Type*} (L : ι → E →SL[σ] F)
    (hL : DenseRange (Finsupp.lsum 𝕜' fun i ↦ (L i).toLinearMap)) (hp : p ≠ ∞) :
    DenseRange (Finsupp.lsum 𝕜' fun i ↦ ((L i).compLpL p μ).toLinearMap) := by
  intro f
  refine Lp.induction hp
    (· ∈ closure (range (Finsupp.lsum 𝕜' fun i ↦ ((L i).compLpL p μ).toLinearMap)))
    (fun c s hs hμs ↦ ?_) (fun _ _ _ _ _ hf hg ↦ ?_) isClosed_closure f
  · rw [Lp.simpleFunc.coe_indicatorConst, ← TauCeti.indicatorConstLpL_apply (𝕜 := 𝕜')]
    refine map_mem_closure (TauCeti.indicatorConstLpL 𝕜' p hs hμs.ne).continuous (hL c) ?_
    rintro _ ⟨b, rfl⟩
    refine ⟨∑ i ∈ b.support, Finsupp.single i (indicatorConstLp p hs hμs.ne (b i)), ?_⟩
    rw [map_sum, Finsupp.lsum_apply, Finsupp.sum, map_sum]
    simp [compLp_indicatorConstLp]
  · refine map_mem_closure₂ continuous_add hf hg ?_
    rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
    exact ⟨g₁ + g₂, map_add _ _ _⟩

/-- Postcomposition by a continuous semilinear map with dense range has dense range on Bochner
`Lᵖ` spaces at every finite exponent `1 ≤ p < ∞`, over an arbitrary measure. -/
theorem denseRange_compLpL (L : E →SL[σ] F) (hL : DenseRange L) (hp : p ≠ ∞) :
    DenseRange (L.compLpL p μ) := by
  refine (denseRange_lsum_compLpL (μ := μ) (fun _ : Unit ↦ L) (hL.mono ?_) hp).mono ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨Finsupp.single () x, by simp⟩
  · rintro _ ⟨b, rfl⟩
    exact ⟨b (), by simp [Finsupp.sum_fintype]⟩

/-- For a continuous semilinear map `L : E → F` with dense range and `1 ≤ p < ∞`, the images
under postcomposition by `L` of the `E`-valued simple functions with support of finite measure
are dense in the Bochner space `Lᵖ(μ; F)`, over an arbitrary measure. -/
theorem dense_compLp_simpleFunc (L : E →SL[σ] F) (hL : DenseRange L) (hp : p ≠ ∞) :
    Dense {f : Lp F p μ | ∃ (u : SimpleFunc α E) (hu : MemLp u p μ),
      μ (support u) < ∞ ∧ L.compLp (hu.toLp u) = f} := by
  refine ((L.denseRange_compLpL hL hp).comp (Lp.simpleFunc.denseRange hp)
    (L.compLpL p μ).continuous).mono ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨Lp.simpleFunc.toSimpleFunc g, Lp.simpleFunc.memLp g,
    (Lp.simpleFunc.toSimpleFunc g).measure_support_lt_top_of_memLp (Lp.simpleFunc.memLp g) hp,
    ?_⟩
  rw [Function.comp_apply, compLpL_apply, ← Lp.simpleFunc.toLp_eq_toLp,
    Lp.simpleFunc.toLp_toSimpleFunc]

end ContinuousLinearMap
