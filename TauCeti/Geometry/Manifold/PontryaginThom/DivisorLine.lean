/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.Core.ContinuousLocalEquations
public import TauCeti.Topology.VectorBundle.RestrictScalars

import TauCeti.Analysis.SpecialFunctions.Ramp
import TauCeti.Topology.Algebra.GroupWithZero
import TauCeti.Topology.ContinuousOn.Extension
import TauCeti.Topology.MetricSpace.Pseudo.Prod
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.LineEquiv
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The line bundle `𝒪(Σ mᵢ Cᵢ)` of the cores of framed tubes

Let `τ i : S i × ℂ → B` be finitely many framed tubes around maps `f i : S i → B`
(`TauCeti.IsFramedTube`), with pairwise disjoint images, and let `m i` be natural numbers. The
cores `Cᵢ = f i (S i)` carry the weighted cycle `D = Σ mᵢ Cᵢ`. This file constructs its complex
line bundle `𝒪(D)` by clutching (`TauCeti.tubeDivisorCore`): the trivial line over the complement
of the cores is glued to the trivial lines over the tubes, the transition from the chart of the
complement to the chart of the tube `τ i` at `τ i (x, v)`, `v ≠ 0`, being multiplication by
`v ^ mᵢ`. Here `τ i (x, v) ↦ v` is the normal coordinate of the tube, read on `B` by
`TauCeti.tubeCoord`; the coordinate of the canonical section below in each chart is
`TauCeti.tubeDivisorSectionCoord`. These coordinates are local equations of `D`
(`TauCeti.tubeDivisorLocalEquations`), and `𝒪(D)` is their line bundle
`TauCeti.ContinuousLocalEquations.core`.

The line `𝒪(D)` has a **canonical section** `1_D` (`TauCeti.tubeDivisorSection`), which is `1` in
the chart of the complement and `v ^ mᵢ` in the chart of the tube `τ i`
(`TauCeti.localTriv_tubeDivisorSection`). It is continuous
(`TauCeti.continuous_tubeDivisorSection`) and vanishes exactly on the cores of positive
multiplicity (`TauCeti.tubeDivisorSection_eq_zero_iff`), to order `mᵢ` along `Cᵢ`: on the tube
`τ i` it is `v ^ mᵢ` times a local frame (`TauCeti.exists_frame_tubeDivisorSection_eq_smul`). Its
zeros have empty interior (`TauCeti.dense_setOf_tubeDivisorSection_ne_zero`).

**The first Chern class.** When the `S i` are compact and `B` is Hausdorff, the first Chern class of
`𝒪(D)` is the weighted sum of the Thom classes of the tubes, the classes `cᵢ^* θ` pulled back by
their Pontryagin–Thom collapses `cᵢ : B → ℂ⁺`:

`c₁(𝒪(D)) = Σ mᵢ • cᵢ^* θ`

(`TauCeti.lineFirstChernClass_tubeDivisorCore`), natural under maps `g : B' → B` pulling the tubes
back to tubes: `g^* c₁(𝒪(D)) = c₁(𝒪(D'))` for the cycle `D'` of the pulled-back cores
(`TauCeti.singularCohomologyMap_lineFirstChernClass_tubeDivisorCore`), and, capped with a
fundamental class `[B]`, it is the cycle `D` itself: `[B] ⌢ c₁(𝒪(D)) = Σ mᵢ • (f i)_*[S i]` for
fundamental classes `[S i]` of the cores, oriented by the convention "core followed by the complex
fibre of the tube"
(`TauCeti.exists_isFundamentalClass_singularCap_lineFirstChernClass_tubeDivisorCore_eq_sum_nsmul`).
The formula and its cap form follow from the corresponding formulas for the Euler class of a plane
bundle with a section
(`TauCeti.VectorBundleOrientation.eulerClass_eq_sum_nsmul_pontryaginThomCollapse`), applied to the
canonical section, whose fibre coordinate in the chart of a tube is exactly `v ^ mᵢ`.

For an arbitrary complex line bundle `E` the same formula holds as soon as `E` has a section that
vanishes, near each core, like `u (g ^ mᵢ)` in a complex-linear trivialization, with `u` vanishing
nowhere and `g` vanishing exactly on the core and close to the normal coordinate of the tube
(`TauCeti.lineFirstChernClass_eq_sum_nsmul_pontryaginThomCollapse`), and so does its cap form
`[B] ⌢ c₁(E) = Σ mᵢ • (f i)_*[S i]`
(`TauCeti.exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_nsmul`). Hence such an
`E` has the
first Chern class of `𝒪(D)`, torsion included
(`TauCeti.lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore`): the line bundle of a
section is determined in integral cohomology by the zero cycle of the section. This is the form in
which the line of a limit of sections, such as the framing sections of large-parameter
Seiberg–Witten solutions, is compared with the line of its limiting cycle.

**The line bundle itself.** When there are finitely many cores, the same hypotheses identify `E`
with `𝒪(D)` as a topological line bundle, not only in cohomology
(`TauCeti.exists_continuousLinearEquiv_tubeDivisorCore`): for every neighbourhood `N` of the cores
there is a family of continuous complex-linear isomorphisms `𝒪(D)_b ≃ E_b`, continuous on total
spaces in both directions, carrying `1_D` to `s` off `N`. Near the core of `τ i`, in the chart of
the tube, `s / 1_D` reads `u (g / v) ^ mᵢ` at `τ i (x, v)`, and `g / v` need not extend continuously
to the core; but it lies in the disc `‖z - 1‖ < 1`, and so does its interpolation
`r (g / v) + (1 - r)` with a ramp `r` of `‖v‖` (`TauCeti.ramp`) equal to `0` near the core and to
`1` off `N`. The isomorphism is glued from the frames of `E` with these coordinates
(`TauCeti.VectorBundle.continuous_totalSpaceMk_of_eventually_apply_eq`). No classification of line
bundles by their first Chern class is used.

## Main definitions

* `TauCeti.tubeDivisorSectionCoord`: the coordinate of the canonical section in each chart.
* `TauCeti.tubeDivisorLocalEquations`: these coordinates, as local equations of `Σ mᵢ Cᵢ`.
* `TauCeti.tubeDivisorCore`: the coordinate core of the line bundle `𝒪(Σ mᵢ Cᵢ)`.
* `TauCeti.tubeDivisorSection`: its canonical section `1_D`.

## Main results

* `TauCeti.localTriv_tubeDivisorSection`: the canonical section reads `1` in the chart of the
  complement of the cores and `v ^ mᵢ` in the chart of the tube `τ i`.
* `TauCeti.continuous_tubeDivisorSection`, `TauCeti.tubeDivisorSection_eq_zero_iff`: the canonical
  section is continuous and vanishes exactly on the cores of positive multiplicity.
* `TauCeti.lineFirstChernClass_tubeDivisorCore`: `c₁(𝒪(D)) = Σ mᵢ • cᵢ^* θ`.
* `TauCeti.singularCohomologyMap_lineFirstChernClass_tubeDivisorCore`: `g^* c₁(𝒪(D)) = c₁(𝒪(D'))`
  for a map `g` pulling the tubes back to tubes.
* `TauCeti.exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_nsmul`: for a complex
  line `E` with a section vanishing to order `mᵢ` along the cores,
  `[B] ⌢ c₁(E) = Σ mᵢ • (f i)_*[S i]`.
* `TauCeti.exists_isFundamentalClass_singularCap_lineFirstChernClass_tubeDivisorCore_eq_sum_nsmul`:
  `[B] ⌢ c₁(𝒪(D)) = Σ mᵢ • (f i)_*[S i]`.
* `TauCeti.lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore`: a complex line with a
  section vanishing to order `mᵢ` along the cores has the first Chern class of `𝒪(D)`.
* `TauCeti.exists_continuousLinearEquiv_tubeDivisorCore`: a complex line with a section vanishing
  to order `mᵢ` along finitely many cores is isomorphic to `𝒪(D)`, by an isomorphism carrying
  `1_D` to the section off any given neighbourhood of the cores.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1,
  Section 1 (the line bundle of a divisor and its canonical section).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §6 and §12 (the Thom class of a tube and the Poincaré dual of a zero set).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5 (the line bundle `E ≃ 𝒪(Σ mᵢ Cᵢ)` of the
  limiting cycle).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory AlgebraicTopology Function Module Set Topology
open scoped TensorProduct

namespace TauCeti

/-! ### The coordinate core of `𝒪(Σ mᵢ Cᵢ)` -/

section Core

variable {B : Type*} {ι : Type*} {S : ι → Type*} {f : ∀ i, S i → B} {τ : ∀ i, S i × ℂ → B}

variable (f τ) in
/-- The base sets of the charts of `𝒪(Σ mᵢ Cᵢ)`: the complement of the cores for `none`, the tube
`τ i` for `some i`. -/
private def tubeDivisorBaseSet : Option ι → Set B
  | none => (⋃ i, range (f i))ᶜ
  | some i => range (τ i)

variable (τ) in
/-- The coordinate of the canonical section of `𝒪(Σ mᵢ Cᵢ)` in each chart: `1` in the chart of the
complement of the cores, `v ^ mᵢ` at `τ i (x, v)` in the chart of the tube `τ i`. -/
def tubeDivisorSectionCoord (m : ι → ℕ) : Option ι → B → ℂ
  | none, _ => 1
  | some i, b => tubeCoord (τ i) b ^ m i

@[simp]
theorem tubeDivisorSectionCoord_none (m : ι → ℕ) (b : B) : tubeDivisorSectionCoord τ m none b = 1 :=
  (rfl)

@[simp]
theorem tubeDivisorSectionCoord_some (m : ι → ℕ) (i : ι) (b : B) :
    tubeDivisorSectionCoord τ m (some i) b = tubeCoord (τ i) b ^ m i :=
  (rfl)

/-- The index of the chart of `𝒪(Σ mᵢ Cᵢ)` at a point: the tube containing it, or the complement of
the cores off the tubes. -/
private def tubeDivisorIndexAt (τ : ∀ i, S i × ℂ → B) (b : B) : Option ι := by
  classical exact if hb : ∃ i, b ∈ range (τ i) then some hb.choose else none

/-- Two distinct charts meet only off the cores. -/
private theorem notMem_iUnion_of_ne
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) {j k : Option ι} (hjk : j ≠ k) {b : B}
    (hj : b ∈ tubeDivisorBaseSet f τ j) (hk : b ∈ tubeDivisorBaseSet f τ k) :
    b ∉ ⋃ i, range (f i) := by
  match j, k with
  | none, _ => exact hj
  | _, none => exact hk
  | some i, some l =>
    exact ((hd fun hil ↦ hjk (congrArg some hil)).ne_of_mem hj hk rfl).elim

variable [TopologicalSpace B] [∀ i, TopologicalSpace (S i)]

/-- Off the cores, the canonical section has nonzero coordinate in every chart. -/
private theorem tubeDivisorSectionCoord_ne_zero (h : ∀ i, IsFramedTube (f i) (τ i)) (m : ι → ℕ)
    {j : Option ι} {b : B} (hj : b ∈ tubeDivisorBaseSet f τ j) (hb : b ∉ ⋃ i, range (f i)) :
    tubeDivisorSectionCoord τ m j b ≠ 0 := by
  match j with
  | none => exact one_ne_zero
  | some i =>
    exact pow_ne_zero _ fun h0 ↦ hb (mem_iUnion.2 ⟨i, ((h i).tubeCoord_eq_zero_iff hj).1 h0⟩)

private theorem continuousOn_tubeDivisorSectionCoord (h : ∀ i, IsFramedTube (f i) (τ i)) (m : ι → ℕ)
    (j : Option ι) : ContinuousOn (tubeDivisorSectionCoord τ m j) (tubeDivisorBaseSet f τ j) := by
  match j with
  | none => exact continuousOn_const
  | some i => exact (continuousOn_tubeCoord (h i).isOpenEmbedding.isEmbedding).pow _

private theorem mem_tubeDivisorBaseSet_indexAt (h : ∀ i, IsFramedTube (f i) (τ i)) (b : B) :
    b ∈ tubeDivisorBaseSet f τ (tubeDivisorIndexAt τ b) := by
  by_cases hb : ∃ i, b ∈ range (τ i)
  · simp only [tubeDivisorIndexAt, dite_eq_left hb]
    exact hb.choose_spec
  · simp only [tubeDivisorIndexAt, dite_eq_right hb]
    simp only [tubeDivisorBaseSet, mem_compl_iff, mem_iUnion, not_exists]
    rintro i ⟨x, rfl⟩
    exact hb ⟨i, (h i).apply_zero x ▸ mem_range_self _⟩

/-- Each chart lies in the closure of the points where the coordinate of the canonical section in
it does not vanish: in the chart of the tube `τ i`, every point of the core is a limit of points of
the tube off the core. -/
private theorem tubeDivisorBaseSet_subset_closure (h : ∀ i, IsFramedTube (f i) (τ i)) (m : ι → ℕ)
    (j : Option ι) :
    tubeDivisorBaseSet f τ j ⊆ closure {b | tubeDivisorSectionCoord τ m j b ≠ 0} := by
  match j with
  | none => exact fun _ _ ↦ subset_closure one_ne_zero
  | some i =>
    rintro _ ⟨⟨x, v⟩, rfl⟩
    have hv (w : ℂ) (hw : w ≠ 0) :
        τ i (x, w) ∈ {b | tubeDivisorSectionCoord τ m (some i) b ≠ 0} := by
      rw [mem_ofPred_eq, tubeDivisorSectionCoord_some,
        tubeCoord_apply (h i).isOpenEmbedding.injective]
      exact pow_ne_zero _ hw
    by_cases hv0 : v = 0
    swap
    · exact subset_closure (hv v hv0)
    subst hv0
    have hlim : Filter.Tendsto (fun w : ℂ ↦ τ i (x, w)) (𝓝[≠] 0) (𝓝 (τ i (x, 0))) :=
      ((h i).isOpenEmbedding.continuous.comp (.prodMk_right x)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    exact mem_closure_of_tendsto hlim (eventually_mem_nhdsWithin.mono hv)

/-- Any two coordinates of the canonical section differ on the overlap of their charts by a
continuous factor vanishing nowhere: their quotient, since distinct charts meet only off the
cores. -/
private theorem exists_tubeDivisorSectionCoord_eq_mul (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) (m : ι → ℕ) (j k : Option ι) :
    ∃ u : B → ℂ, ContinuousOn u (tubeDivisorBaseSet f τ j ∩ tubeDivisorBaseSet f τ k) ∧
      ∀ b ∈ tubeDivisorBaseSet f τ j ∩ tubeDivisorBaseSet f τ k,
        u b ≠ 0 ∧ tubeDivisorSectionCoord τ m k b = u b * tubeDivisorSectionCoord τ m j b := by
  by_cases hjk : j = k
  · subst hjk
    exact ⟨fun _ ↦ 1, continuousOn_const, fun b _ ↦ ⟨one_ne_zero, (one_mul _).symm⟩⟩
  have hne {l : Option ι} (hl : l = j ∨ l = k) {b : B}
      (hb : b ∈ tubeDivisorBaseSet f τ j ∩ tubeDivisorBaseSet f τ k) :
      tubeDivisorSectionCoord τ m l b ≠ 0 := by
    refine tubeDivisorSectionCoord_ne_zero h m ?_ (notMem_iUnion_of_ne hd hjk hb.1 hb.2)
    rcases hl with rfl | rfl
    exacts [hb.1, hb.2]
  exact ((continuousOn_tubeDivisorSectionCoord h m j).mono
    inter_subset_left).exists_continuousOn_eq_mul_of_ne_zero
    ((continuousOn_tubeDivisorSectionCoord h m k).mono inter_subset_right)
    (fun b hb ↦ hne (.inl rfl) hb) (fun b hb ↦ hne (.inr rfl) hb)

/-- **The local equations of `Σ mᵢ Cᵢ`** for the cores `Cᵢ = f i (S i)` of framed tubes
`τ i : S i × ℂ → B` with pairwise disjoint images, weighted by `m i`: the equation is `1` on the
complement of the cores (index `none`) and `v ^ mᵢ` at `τ i (x, v)` on the tube `τ i`
(index `some i`), that is `TauCeti.tubeDivisorSectionCoord τ m` on these sets and `0` elsewhere.
Their line bundle is `TauCeti.tubeDivisorCore`. The union of the cores is assumed closed. -/
def tubeDivisorLocalEquations (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) (hZ : IsClosed (⋃ i, range (f i)))
    (m : ι → ℕ) : ContinuousLocalEquations ℂ B (Option ι) :=
  .ofIndicator (tubeDivisorBaseSet f τ)
    (fun
      | none => hZ.isOpen_compl
      | some i => (h i).isOpenEmbedding.isOpen_range)
    (tubeDivisorIndexAt τ) (mem_tubeDivisorBaseSet_indexAt h) (tubeDivisorSectionCoord τ m)
    (continuousOn_tubeDivisorSectionCoord h m) (tubeDivisorBaseSet_subset_closure h m)
    (exists_tubeDivisorSectionCoord_eq_mul h hd m)

/-- **The coordinate core of the line bundle `𝒪(Σ mᵢ Cᵢ)`** of the cores `Cᵢ = f i (S i)` of
framed tubes `τ i : S i × ℂ → B` with pairwise disjoint images, weighted by `m i`: the line bundle
`TauCeti.ContinuousLocalEquations.core` of the local equations `TauCeti.tubeDivisorLocalEquations`.
It has one chart over the complement of the cores (index `none`) and one over each tube
(index `some i`), and the transition from the chart of the complement to the chart of the tube
`τ i` at `τ i (x, v)`, `v ≠ 0`, is multiplication by `v ^ mᵢ`
(`TauCeti.tubeDivisorCore_coordChange_none_some`). The union of the cores is assumed closed, which
holds when there are finitely many compact cores in a Hausdorff space, by
`isClosed_iUnion_of_finite` and `TauCeti.IsFramedTube.isClosed_range`. -/
def tubeDivisorCore (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) (hZ : IsClosed (⋃ i, range (f i)))
    (m : ι → ℕ) : VectorBundleCore ℂ B ℂ (Option ι) :=
  (tubeDivisorLocalEquations h hd hZ m).core

variable (h : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
  (hZ : IsClosed (⋃ i, range (f i))) (m : ι → ℕ)

private theorem tubeDivisorLocalEquations_baseSet :
    (tubeDivisorLocalEquations h hd hZ m).baseSet = tubeDivisorBaseSet f τ :=
  ContinuousLocalEquations.ofIndicator_baseSet ..

/-- The local equation of `Σ mᵢ Cᵢ` indexed by `none` lives on the complement of the cores. -/
@[simp]
theorem tubeDivisorLocalEquations_baseSet_none :
    (tubeDivisorLocalEquations h hd hZ m).baseSet none = (⋃ i, range (f i))ᶜ :=
  congrFun (tubeDivisorLocalEquations_baseSet h hd hZ m) none

/-- The local equation of `Σ mᵢ Cᵢ` indexed by `some i` lives on the tube `τ i`. -/
@[simp]
theorem tubeDivisorLocalEquations_baseSet_some (i : ι) :
    (tubeDivisorLocalEquations h hd hZ m).baseSet (some i) = range (τ i) :=
  congrFun (tubeDivisorLocalEquations_baseSet h hd hZ m) (some i)

/-- On their base sets, the local equations of `Σ mᵢ Cᵢ` are the coordinates
`TauCeti.tubeDivisorSectionCoord τ m`. -/
@[simp]
theorem tubeDivisorLocalEquations_eqn {j : Option ι} {b : B}
    (hb : b ∈ (tubeDivisorLocalEquations h hd hZ m).baseSet j) :
    (tubeDivisorLocalEquations h hd hZ m).eqn j b = tubeDivisorSectionCoord τ m j b := by
  rw [tubeDivisorLocalEquations_baseSet] at hb
  exact (congrFun (ContinuousLocalEquations.ofIndicator_eqn ..) b).trans (indicator_of_mem hb _)

private theorem tubeDivisorLocalEquations_indexAt :
    (tubeDivisorLocalEquations h hd hZ m).indexAt = tubeDivisorIndexAt τ :=
  ContinuousLocalEquations.ofIndicator_indexAt ..

/-- The index of the local equations of `Σ mᵢ Cᵢ` chosen at a point of the tube `τ i` is that of the
tube. -/
theorem tubeDivisorLocalEquations_indexAt_of_mem {i : ι} {b : B} (hb : b ∈ range (τ i)) :
    (tubeDivisorLocalEquations h hd hZ m).indexAt b = some i := by
  have hex : ∃ i, b ∈ range (τ i) := ⟨i, hb⟩
  simp only [tubeDivisorLocalEquations_indexAt, tubeDivisorIndexAt, dite_eq_left hex,
    Option.some.injEq]
  by_contra hne
  exact (hd hne).ne_of_mem hex.choose_spec hb rfl

/-- The index of the local equations of `Σ mᵢ Cᵢ` chosen at a point off the tubes is that of the
complement of the cores. -/
theorem tubeDivisorLocalEquations_indexAt_of_notMem {b : B} (hb : ∀ i, b ∉ range (τ i)) :
    (tubeDivisorLocalEquations h hd hZ m).indexAt b = none := by
  simp only [tubeDivisorLocalEquations_indexAt, tubeDivisorIndexAt, dite_eq_right (not_exists.2 hb)]

/-- **Unfolding lemma** for `TauCeti.tubeDivisorCore`: it is the line bundle of the local equations
`TauCeti.tubeDivisorLocalEquations`. -/
theorem tubeDivisorCore_def :
    tubeDivisorCore h hd hZ m = (tubeDivisorLocalEquations h hd hZ m).core :=
  (rfl)

/-- The charts of `𝒪(Σ mᵢ Cᵢ)` live over the base sets of its local equations. -/
private theorem mem_tubeDivisorCore_baseSet {j : Option ι} {b : B} :
    b ∈ (tubeDivisorCore h hd hZ m).baseSet j ↔ b ∈ tubeDivisorBaseSet f τ j := by
  rw [tubeDivisorCore_def, ContinuousLocalEquations.core_baseSet, tubeDivisorLocalEquations_baseSet]

/-- The chart of `𝒪(Σ mᵢ Cᵢ)` indexed by `none` lives over the complement of the cores. -/
@[simp]
theorem tubeDivisorCore_localTriv_baseSet_none :
    ((tubeDivisorCore h hd hZ m).localTriv none).baseSet = (⋃ i, range (f i))ᶜ :=
  ((tubeDivisorLocalEquations h hd hZ m).core_localTriv_baseSet none).trans
    (tubeDivisorLocalEquations_baseSet_none h hd hZ m)

/-- The chart of `𝒪(Σ mᵢ Cᵢ)` indexed by `some i` lives over the tube `τ i`. -/
@[simp]
theorem tubeDivisorCore_localTriv_baseSet_some (i : ι) :
    ((tubeDivisorCore h hd hZ m).localTriv (some i)).baseSet = range (τ i) :=
  ((tubeDivisorLocalEquations h hd hZ m).core_localTriv_baseSet (some i)).trans
    (tubeDivisorLocalEquations_baseSet_some h hd hZ m i)

/-- The transition from the chart `j` to the chart `k` of `𝒪(Σ mᵢ Cᵢ)` is multiplication by the
ratio of the local equations. -/
@[simp]
private theorem tubeDivisorCore_coordChange (j k : Option ι) (b : B) (v : ℂ) :
    (tubeDivisorCore h hd hZ m).coordChange j k b v =
      (tubeDivisorLocalEquations h hd hZ m).ratio j k b * v :=
  (tubeDivisorLocalEquations h hd hZ m).core_coordChange_apply j k b v

/-- The chart of `𝒪(Σ mᵢ Cᵢ)` at a point of the tube `τ i` is the chart of that tube. -/
theorem tubeDivisorCore_indexAt_of_mem {i : ι} {b : B} (hb : b ∈ range (τ i)) :
    (tubeDivisorCore h hd hZ m).indexAt b = some i :=
  ((tubeDivisorLocalEquations h hd hZ m).core_indexAt b).trans
    (tubeDivisorLocalEquations_indexAt_of_mem h hd hZ m hb)

/-- The chart of `𝒪(Σ mᵢ Cᵢ)` at a point off the tubes is the chart of the complement of the
cores. -/
theorem tubeDivisorCore_indexAt_of_notMem {b : B} (hb : ∀ i, b ∉ range (τ i)) :
    (tubeDivisorCore h hd hZ m).indexAt b = none :=
  ((tubeDivisorLocalEquations h hd hZ m).core_indexAt b).trans
    (tubeDivisorLocalEquations_indexAt_of_notMem h hd hZ m hb)

/-- **The transition functions of `𝒪(Σ mᵢ Cᵢ)` carry the coordinates of the canonical section to
each other**: on the overlap of the charts `j` and `k`, the transition from `j` to `k` sends the
coordinate of the canonical section in the chart `j` to its coordinate in the chart `k`. -/
theorem tubeDivisorCore_coordChange_sectionCoord {j k : Option ι} {b : B}
    (hj : b ∈ (tubeDivisorCore h hd hZ m).baseSet j)
    (hk : b ∈ (tubeDivisorCore h hd hZ m).baseSet k) :
    (tubeDivisorCore h hd hZ m).coordChange j k b (tubeDivisorSectionCoord τ m j b) =
      tubeDivisorSectionCoord τ m k b := by
  rw [tubeDivisorCore_def, ContinuousLocalEquations.core_baseSet] at hj hk
  rw [tubeDivisorCore_coordChange, ← tubeDivisorLocalEquations_eqn h hd hZ m hj,
    ← tubeDivisorLocalEquations_eqn h hd hZ m hk]
  exact (tubeDivisorLocalEquations h hd hZ m).ratio_mul_eqn hj hk

/-- The transition functions of `𝒪(Σ mᵢ Cᵢ)` are complex multiplications. -/
theorem tubeDivisorCore_coordChange_apply (j k : Option ι) (b : B) (v : ℂ) :
    (tubeDivisorCore h hd hZ m).coordChange j k b v =
      (tubeDivisorCore h hd hZ m).coordChange j k b 1 * v := by
  simp only [tubeDivisorCore_coordChange, mul_one]

/-- **The clutching function of `𝒪(Σ mᵢ Cᵢ)`.** At a point `τ i (x, v)` of the tube `τ i` off its
core, `v ≠ 0`, the transition from the chart of the complement of the cores to the chart of the tube
is multiplication by `v ^ mᵢ`. -/
theorem tubeDivisorCore_coordChange_none_some (i : ι) (x : S i) {v : ℂ} (hv : v ≠ 0) (w : ℂ) :
    (tubeDivisorCore h hd hZ m).coordChange none (some i) (τ i (x, v)) w = v ^ m i * w := by
  have hb : τ i (x, v) ∈ (⋃ j, range (f j))ᶜ :=
    range_inter_compl_subset_compl_iUnion_of_isFramedTube h hd i
      ⟨mem_range_self _, fun hf ↦ hv ((h i).apply_mem_range_iff.1 hf)⟩
  have hw := tubeDivisorCore_coordChange_sectionCoord h hd hZ m (j := none) (k := some i)
    ((mem_tubeDivisorCore_baseSet h hd hZ m).2 hb)
    ((mem_tubeDivisorCore_baseSet h hd hZ m).2 (mem_range_self _))
  rw [tubeDivisorSectionCoord_none, tubeDivisorSectionCoord_some,
    tubeCoord_apply (h i).isOpenEmbedding.injective] at hw
  rw [tubeDivisorCore_coordChange_apply, hw]

/-! ### The canonical section -/

/-- **The canonical section `1_D` of `𝒪(Σ mᵢ Cᵢ)`**: `1` in the chart of the complement of the
cores and `v ^ mᵢ` at `τ i (x, v)` in the chart of the tube `τ i`
(`TauCeti.localTriv_tubeDivisorSection`). -/
def tubeDivisorSection (b : B) : (tubeDivisorCore h hd hZ m).Fiber b :=
  (tubeDivisorLocalEquations h hd hZ m).canonicalSection b

/-- **Unfolding lemma** for `TauCeti.tubeDivisorSection`: it is the canonical section of the local
equations `TauCeti.tubeDivisorLocalEquations`. Both sides lie in the model fibre `ℂ`; the bundles
are identified by `TauCeti.tubeDivisorCore_def`. -/
theorem tubeDivisorSection_def (b : B) :
    tubeDivisorSection h hd hZ m b = (tubeDivisorLocalEquations h hd hZ m).canonicalSection b :=
  (rfl)

/-- The canonical section at a point is its coordinate in the chart at that point. -/
theorem tubeDivisorSection_eq_tubeDivisorSectionCoord (b : B) :
    tubeDivisorSection h hd hZ m b =
      tubeDivisorSectionCoord τ m ((tubeDivisorCore h hd hZ m).indexAt b) b := by
  rw [tubeDivisorCore_def, ContinuousLocalEquations.core_indexAt,
    ← tubeDivisorLocalEquations_eqn h hd hZ m (ContinuousLocalEquations.mem_baseSet_at _ b)]
  exact (tubeDivisorLocalEquations h hd hZ m).canonicalSection_apply b

/-- **The canonical section in a chart.** In every chart `j` of `𝒪(Σ mᵢ Cᵢ)` the fibre coordinate of
the canonical section is `tubeDivisorSectionCoord τ m j`: `1` in the chart of the complement of the
cores, `v ^ mᵢ` at `τ i (x, v)` in the chart of the tube `τ i`. -/
theorem localTriv_tubeDivisorSection {j : Option ι} {b : B}
    (hb : b ∈ (tubeDivisorCore h hd hZ m).baseSet j) :
    ((tubeDivisorCore h hd hZ m).localTriv j
      (TotalSpace.mk' ℂ b (tubeDivisorSection h hd hZ m b))).2 =
        tubeDivisorSectionCoord τ m j b := by
  rw [tubeDivisorCore_def, ContinuousLocalEquations.core_baseSet] at hb
  exact ((tubeDivisorLocalEquations h hd hZ m).localTriv_canonicalSection hb).trans
    (tubeDivisorLocalEquations_eqn h hd hZ m hb)

/-- In the chart of the tube `τ i`, the canonical section reads `v ^ mᵢ` at `τ i (x, v)`. -/
theorem localTriv_some_tubeDivisorSection (i : ι) (x : S i) (v : ℂ) :
    ((tubeDivisorCore h hd hZ m).localTriv (some i)
      (TotalSpace.mk' ℂ (τ i (x, v)) (tubeDivisorSection h hd hZ m (τ i (x, v))))).2 = v ^ m i := by
  rw [localTriv_tubeDivisorSection h hd hZ m
    ((mem_tubeDivisorCore_baseSet h hd hZ m).2 (mem_range_self _)), tubeDivisorSectionCoord_some,
    tubeCoord_apply (h i).isOpenEmbedding.injective]

/-- The canonical section of `𝒪(Σ mᵢ Cᵢ)` is continuous. -/
theorem continuous_tubeDivisorSection :
    Continuous fun b ↦ TotalSpace.mk' ℂ b (tubeDivisorSection h hd hZ m b) :=
  (tubeDivisorLocalEquations h hd hZ m).continuous_canonicalSection

/-- The canonical section of `𝒪(Σ mᵢ Cᵢ)` vanishes nowhere off the cores. -/
theorem tubeDivisorSection_ne_zero {b : B} (hb : b ∉ ⋃ i, range (f i)) :
    tubeDivisorSection h hd hZ m b ≠ 0 := by
  rw [tubeDivisorSection_eq_tubeDivisorSectionCoord]
  exact tubeDivisorSectionCoord_ne_zero h m
    ((mem_tubeDivisorCore_baseSet h hd hZ m).1 ((tubeDivisorCore h hd hZ m).mem_baseSet_at b)) hb

/-- **The zeros of the canonical section.** The canonical section of `𝒪(Σ mᵢ Cᵢ)` vanishes exactly
on the cores `Cᵢ` with `mᵢ ≠ 0`. -/
theorem tubeDivisorSection_eq_zero_iff {b : B} :
    tubeDivisorSection h hd hZ m b = 0 ↔ ∃ i, m i ≠ 0 ∧ b ∈ range (f i) := by
  -- The fibre of the core is the model fibre `ℂ` by definition, and the canonical section is its
  -- coordinate in the chart at `b`.
  rw [tubeDivisorSection_eq_tubeDivisorSectionCoord]
  change tubeDivisorSectionCoord τ m ((tubeDivisorCore h hd hZ m).indexAt b) b = (0 : ℂ) ↔ _
  by_cases hb : ∃ i, b ∈ range (τ i)
  · obtain ⟨i, hi⟩ := hb
    rw [tubeDivisorCore_indexAt_of_mem h hd hZ m hi, tubeDivisorSectionCoord_some, pow_eq_zero_iff',
      (h i).tubeCoord_eq_zero_iff hi]
    refine ⟨fun hb ↦ ⟨i, hb.2, hb.1⟩, fun ⟨j, hj, hbj⟩ ↦ ?_⟩
    obtain rfl : j = i := by
      by_contra hji
      exact (hd hji).ne_of_mem ((h j).range_subset_range hbj) hi rfl
    exact ⟨hbj, hj⟩
  · rw [tubeDivisorCore_indexAt_of_notMem h hd hZ m (not_exists.1 hb), tubeDivisorSectionCoord_none]
    exact iff_of_false one_ne_zero fun ⟨j, _, hbj⟩ ↦ hb ⟨j, (h j).range_subset_range hbj⟩

/-- The canonical section of `𝒪(Σ mᵢ Cᵢ)` is nonzero on a dense set: every point of a core is a
limit of points of its tube off the core. -/
theorem dense_setOf_tubeDivisorSection_ne_zero :
    Dense {b | tubeDivisorSection h hd hZ m b ≠ 0} :=
  (tubeDivisorLocalEquations h hd hZ m).dense_setOf_canonicalSection_ne_zero

/-- Over the tube `τ i`, the line `𝒪(Σ mᵢ Cᵢ)` has a continuous frame `σ` with coordinate `1` in the
chart of the tube, in which the canonical section is `v ^ mᵢ • σ`, for the normal coordinate `v` of
the tube. -/
theorem exists_frame_tubeDivisorSection_eq_smul (i : ι) :
    ∃ σ : ∀ b, (tubeDivisorCore h hd hZ m).Fiber b, ∀ b ∈ range (τ i),
      ((tubeDivisorCore h hd hZ m).localTriv (some i) (TotalSpace.mk' ℂ b (σ b))).2 = 1 ∧
        ContinuousAt (fun b ↦ TotalSpace.mk' ℂ b (σ b)) b ∧ σ b ≠ 0 ∧
          tubeDivisorSection h hd hZ m b = tubeCoord (τ i) b ^ m i • σ b := by
  obtain ⟨σ, hσ⟩ := (tubeDivisorLocalEquations h hd hZ m).exists_canonicalSection_eq_smul (some i)
  refine ⟨σ, fun b hb ↦ ?_⟩
  have hb' : b ∈ (tubeDivisorLocalEquations h hd hZ m).baseSet (some i) := by
    rwa [tubeDivisorLocalEquations_baseSet_some]
  have hσb := hσ b hb'
  rw [tubeDivisorLocalEquations_eqn h hd hZ m hb', tubeDivisorSectionCoord_some] at hσb
  exact hσb

/-- The canonical section reads `1 * qᵐⁱ` in the chart of the tube `τ i`, `q` its normal
coordinate `TauCeti.tubeCoordOn`. -/
private theorem localTriv_tubeDivisorSection_eq_one_mul (i : ι) (b : range (τ i)) :
    ((tubeDivisorCore h hd hZ m).localTriv (some i)
      (TotalSpace.mk' ℂ b.val (tubeDivisorSection h hd hZ m b.val))).2 =
        (1 : C(range (τ i), ℂ)) b * tubeCoordOn (h i).isOpenEmbedding.isEmbedding b ^ m i := by
  rw [localTriv_tubeDivisorSection h hd hZ m ((mem_tubeDivisorCore_baseSet h hd hZ m).2 b.property),
    tubeDivisorSectionCoord_some, one_apply, one_mul, tubeCoordOn_apply]

/-- The normal coordinate of a tube is, trivially, close to itself. -/
private theorem eventually_norm_tubeCoordOn_sub_lt (i : ι) :
    ∀ᶠ q in 𝓝ˢ {q : S i × ℂ | q.2 = 0}, ∀ hq : τ i q ∈ range (τ i), q.2 ≠ 0 →
      ‖tubeCoordOn (h i).isOpenEmbedding.isEmbedding ⟨τ i q, hq⟩ - q.2‖ < ‖q.2‖ :=
  Filter.Eventually.of_forall fun q _ hq ↦ by
    simpa [tubeCoord_apply (h i).isOpenEmbedding.injective] using hq

end Core

/-! ### The first Chern class -/

section ChernClass

variable {B : Type} [TopologicalSpace B] [T2Space B] {ι : Type*} [Fintype ι] {S : ι → Type}
  [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)] {f : ∀ i, S i → B}
  {τ : ∀ i, S i × ℂ → B}

/-- The fibres of `𝒪(Σ mᵢ Cᵢ)` are real vector spaces, through the model fibre `ℂ`. -/
instance (priority := 50) tubeDivisorCore.moduleRealFiber {B : Type*} [TopologicalSpace B]
    {ι : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)] {f : ∀ i, S i → B}
    {τ : ∀ i, S i × ℂ → B} (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) (hZ : IsClosed (⋃ i, range (f i)))
    (m : ι → ℕ) (b : B) : Module ℝ ((tubeDivisorCore h hd hZ m).Fiber b) :=
  (tubeDivisorCore h hd hZ m).moduleFiberRestrictScalars ℝ b

instance (priority := 50) tubeDivisorCore.isScalarTowerRealFiber {B : Type*}
    [TopologicalSpace B] {ι : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)]
    {f : ∀ i, S i → B} {τ : ∀ i, S i × ℂ → B} (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) (hZ : IsClosed (⋃ i, range (f i)))
    (m : ι → ℕ) (b : B) : IsScalarTower ℝ ℂ ((tubeDivisorCore h hd hZ m).Fiber b) :=
  (tubeDivisorCore h hd hZ m).scalarTowerFiberRestrictScalars ℝ b

/-- **The first Chern class of a complex line with a section vanishing along cores of tubes.** Let
`E` be a complex line bundle with model fibre `ℂ` and `s` a continuous section of `E`, nonzero off
the pairwise disjoint compact cores of framed tubes `τ i`. Suppose that each core has an open
neighbourhood `W i` meeting the union of the cores only in it, with a complex-linear
trivialization `e i` over `W i` in which the fibre coordinate of `s` is `u i * g i ^ m i`, for
`u i` vanishing nowhere and `g i` vanishing only on the core and close to the normal coordinate of
`τ i`. Then `c₁(E) = ∑ i, m i • cᵢ^* θ`, where `cᵢ` is the Pontryagin–Thom collapse of `τ i` and
`θ` a class of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the
complex orientation. -/
theorem lineFirstChernClass_eq_sum_nsmul_pontryaginThomCollapse {E : B → Type}
    [TopologicalSpace (TotalSpace ℂ E)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b))
    (h : ∀ i, IsFramedTube (f i) (τ i)) (hZd : Pairwise (Disjoint on fun i ↦ range (f i)))
    (hZ : ∀ b ∉ ⋃ i, range (f i), s b ≠ 0) {W : ι → Set B} (hW : ∀ i, IsOpen (W i))
    (hZW : ∀ i, range (f i) ⊆ W i) (hWZ : ∀ i, W i ∩ (range (f i))ᶜ ⊆ (⋃ j, range (f j))ᶜ)
    (e : ι → Trivialization ℂ (π ℂ E)) [∀ i, (e i).IsLinear ℂ] (hWe : ∀ i, W i ⊆ (e i).baseSet)
    (u g : ∀ i, C(W i, ℂ)) (hu : ∀ i x, u i x ≠ 0)
    (hg : ∀ i, ∀ x ∉ (Subtype.val ⁻¹' range (f i) : Set (W i)), g i x ≠ 0) (m : ι → ℕ)
    (hsug : ∀ i (x : W i), (e i (TotalSpace.mk' ℂ x.val (s x.val))).2 = u i x * g i x ^ m i)
    (hgτ : ∀ i, ∀ᶠ q in 𝓝ˢ {q : S i × ℂ | q.2 = 0},
      ∀ hq : τ i q ∈ W i, q.2 ≠ 0 → ‖g i ⟨τ i q, hq⟩ - q.2‖ < ‖q.2‖)
    (θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :
    lineFirstChernClass ℂ E (finrank_self ℂ) =
      ∑ i, m i • TopCat.singularCohomologyMap
        (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
        ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ) := by
  let : VectorBundle ℝ ℂ E := VectorBundle.restrictScalars ℝ ℂ ℂ E
  have := fun i ↦ Trivialization.isLinear_restrictScalars ℝ ℂ (e i)
  rw [lineFirstChernClass_def, complexEulerClass_def]
  exact VectorBundleOrientation.eulerClass_eq_sum_nsmul_pontryaginThomCollapse _ hs h hZd hZ hW
    hZW hWZ e hWe
    (fun i _ hb ↦ VectorBundleOrientation.mapOrientation_reindex_complex_eq_orientation _ (e i)
      (hWe i hb)) u g hu hg m hsug hgτ θ hθ

attribute [local instance] MonoidalPreadditive.monoidalLinearInt in
/-- **The first Chern class of a complex line is Poincaré dual to the zero cycle of a section.**
Under the hypotheses of `TauCeti.lineFirstChernClass_eq_sum_nsmul_pontryaginThomCollapse`, capping
a fundamental class `[B] ∈ H_n(B; ℤ)` with `c₁(E)` gives the image of the zero cycle of the
section, each core weighted by its order of vanishing: there are fundamental classes
`[S i] ∈ H_d(S i; ℤ)`, `2 + d = n`, with

`[B] ⌢ c₁(E) = ∑ i, m i • (f i)_*[S i]`.

The fundamental classes of the cores are those that `[B]` induces by the convention "core followed
by fibre", the fibre `ℂ` of each tube carrying its complex orientation: at every point `x` of
`S i`, the local class of `[B]` at `f i x` is the image under the tube of the local class of
`[S i]` at `x` times the complex local orientation `TauCeti.complexUnitLocalOrientation`. -/
theorem exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_nsmul {E : B → Type}
    [TopologicalSpace (TotalSpace ℂ E)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b))
    (h : ∀ i, IsFramedTube (f i) (τ i)) (hZd : Pairwise (Disjoint on fun i ↦ range (f i)))
    (hZ : ∀ b ∉ ⋃ i, range (f i), s b ≠ 0) {W : ι → Set B} (hW : ∀ i, IsOpen (W i))
    (hZW : ∀ i, range (f i) ⊆ W i) (hWZ : ∀ i, W i ∩ (range (f i))ᶜ ⊆ (⋃ j, range (f j))ᶜ)
    (e : ι → Trivialization ℂ (π ℂ E)) [∀ i, (e i).IsLinear ℂ] (hWe : ∀ i, W i ⊆ (e i).baseSet)
    (u g : ∀ i, C(W i, ℂ)) (hu : ∀ i x, u i x ≠ 0)
    (hg : ∀ i, ∀ x ∉ (Subtype.val ⁻¹' range (f i) : Set (W i)), g i x ≠ 0) (m : ι → ℕ)
    (hsug : ∀ i (x : W i), (e i (TotalSpace.mk' ℂ x.val (s x.val))).2 = u i x * g i x ^ m i)
    (hgτ : ∀ i, ∀ᶠ q in 𝓝ˢ {q : S i × ℂ | q.2 = 0},
      ∀ hq : τ i q ∈ W i, q.2 ≠ 0 → ‖g i ⟨τ i q, hq⟩ - q.2‖ < ‖q.2‖)
    {d n : ℕ} (hn : 2 + d = n) {z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B)} (hz : IsFundamentalClass z) :
    ∃ x : ∀ i, ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (S i)),
      (∀ i, IsFundamentalClass (x i)) ∧
      (∀ i (s : S i), singularHomologyToLocalHomology
          (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) (f i s) n
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
            (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of B) z) =
        ((h i).localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) s d 2 n (by omega)).hom
          (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) s d (x i) ⊗ₜ
            complexUnitLocalOrientation)) ∧
        ((TopCat.of B).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 d n hn
            (lineFirstChernClass ℂ E (finrank_self ℂ))) z =
          ∑ i, m i • (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (h i).continuous⟩))
              (x i) := by
  let : VectorBundle ℝ ℂ E := VectorBundle.restrictScalars ℝ ℂ ℂ E
  have := fun i ↦ Trivialization.isLinear_restrictScalars ℝ ℂ (e i)
  rw [lineFirstChernClass_def, complexEulerClass_def]
  exact VectorBundleOrientation.exists_isFundamentalClass_singularCap_eulerClass_eq_sum_nsmul _ hs
    h hZd hZ hW hZW hWZ e hWe
    (fun i _ hb ↦ VectorBundleOrientation.mapOrientation_reindex_complex_eq_orientation _ (e i)
      (hWe i hb)) u g hu hg m hsug hgτ hn hz

variable (h : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
  (hZ : IsClosed (⋃ i, range (f i))) (m : ι → ℕ)

/-- **The first Chern class of `𝒪(Σ mᵢ Cᵢ)`** is the weighted sum of the Thom classes of the
tubes: `c₁(𝒪(D)) = ∑ i, m i • cᵢ^* θ`, where `cᵢ : B → ℂ⁺` is the Pontryagin–Thom collapse of the
tube `τ i` and `θ` a class of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)`
selected by the complex orientation. -/
theorem lineFirstChernClass_tubeDivisorCore
    (θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :
    lineFirstChernClass ℂ (tubeDivisorCore h hd hZ m).Fiber (finrank_self ℂ) =
      ∑ i, m i • TopCat.singularCohomologyMap
        (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
        ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ) :=
  lineFirstChernClass_eq_sum_nsmul_pontryaginThomCollapse
    (continuous_tubeDivisorSection h hd hZ m) h (pairwise_disjoint_range_of_isFramedTube h hd)
    (fun _ hb ↦ tubeDivisorSection_ne_zero h hd hZ m hb) (W := fun i ↦ range (τ i))
    (fun i ↦ (h i).isOpenEmbedding.isOpen_range) (fun i ↦ (h i).range_subset_range)
    (range_inter_compl_subset_compl_iUnion_of_isFramedTube h hd)
    (fun i ↦ (tubeDivisorCore h hd hZ m).localTriv (some i))
    (fun i ↦ (tubeDivisorCore_localTriv_baseSet_some h hd hZ m i).ge) (fun _ ↦ 1)
    (fun i ↦ tubeCoordOn (h i).isOpenEmbedding.isEmbedding) (fun _ _ ↦ one_ne_zero)
    (fun i b hb ↦ mt ((h i).tubeCoordOn_eq_zero_iff b).1 hb) m
    (localTriv_tubeDivisorSection_eq_one_mul h hd hZ m) (eventually_norm_tubeCoordOn_sub_lt h)
    θ hθ

omit [Fintype ι] in
/-- **Naturality of the divisor line.** Let `g : B' → B` carry the framed tubes `τ' i` of `B'` to
the framed tubes `τ i` of `B` fibre by fibre, `g (τ' i (x, v)) = τ i (φ i x, v)`, and pull the
image of each `τ i` back into that of `τ' i`. Then `g` pulls the class of the line `𝒪(Σ mᵢ Cᵢ)` of
the cores of the `τ i` back to the class of the line `𝒪(Σ mᵢ C'ᵢ)` of the cores of the `τ' i`. -/
theorem singularCohomologyMap_lineFirstChernClass_tubeDivisorCore [Finite ι] {B' : Type}
    [TopologicalSpace B'] [T2Space B'] {S' : ι → Type} [∀ i, TopologicalSpace (S' i)]
    [∀ i, CompactSpace (S' i)] {f' : ∀ i, S' i → B'} {τ' : ∀ i, S' i × ℂ → B'}
    (h' : ∀ i, IsFramedTube (f' i) (τ' i)) (hd' : Pairwise (Disjoint on fun i ↦ range (τ' i)))
    (g : C(B', B)) {φ : ∀ i, S' i → S i} (hg : ∀ i x v, g (τ' i (x, v)) = τ i (φ i x, v))
    (hpre : ∀ i, g ⁻¹' range (τ i) ⊆ range (τ' i)) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) 2
        (lineFirstChernClass ℂ (tubeDivisorCore h hd hZ m).Fiber (finrank_self ℂ)) =
      lineFirstChernClass ℂ
        (tubeDivisorCore h' hd' (isClosed_iUnion_range_of_isFramedTube h') m).Fiber
        (finrank_self ℂ) := by
  have := Fintype.ofFinite ι
  obtain ⟨θ, hθ⟩ := exists_singularCohomologyMap_onePointThomPairIncl_eq_localCohomologyClass
  rw [lineFirstChernClass_tubeDivisorCore h hd hZ m θ hθ,
    lineFirstChernClass_tubeDivisorCore h' hd' _ m θ hθ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- The collapse of `τ i` after `g` is the collapse of `τ' i`.
  have hc : (pontryaginThomCollapseMap (h i).isOpenEmbedding).comp g =
      pontryaginThomCollapseMap (h' i).isOpenEmbedding :=
    ContinuousMap.coe_injective <| by
      rw [ContinuousMap.coe_comp, coe_pontryaginThomCollapseMap, coe_pontryaginThomCollapseMap]
      exact pontryaginThomCollapse_comp_of_apply_eq (h i).isOpenEmbedding.injective
        (h' i).isOpenEmbedding.injective (hg i) (hpre i)
  rw [map_nsmul, ← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp,
    hc]

attribute [local instance] MonoidalPreadditive.monoidalLinearInt in
/-- **`𝒪(Σ mᵢ Cᵢ)` is Poincaré dual to the cycle `Σ mᵢ Cᵢ`.** Capping a fundamental class
`[B] ∈ H_n(B; ℤ)` with `c₁(𝒪(D))` gives the image of the weighted cycle of the cores: there are
fundamental classes `[S i] ∈ H_d(S i; ℤ)`, `2 + d = n`, with

`[B] ⌢ c₁(𝒪(D)) = ∑ i, m i • (f i)_*[S i]`.

The fundamental classes of the cores are those that `[B]` induces by the convention "core followed
by fibre", the fibre `ℂ` of each tube carrying its complex orientation: at every point `x` of
`S i`, the local class of `[B]` at `f i x` is the image under the tube of the local class of
`[S i]` at `x` times the complex local orientation `TauCeti.complexUnitLocalOrientation`. -/
theorem exists_isFundamentalClass_singularCap_lineFirstChernClass_tubeDivisorCore_eq_sum_nsmul
    {d n : ℕ} (hn : 2 + d = n) {z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of B)} (hz : IsFundamentalClass z) :
    ∃ x : ∀ i, ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (S i)),
      (∀ i, IsFundamentalClass (x i)) ∧
      (∀ i (s : S i), singularHomologyToLocalHomology
          (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) (f i s) n
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
            (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of B) z) =
        ((h i).localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) s d 2 n (by omega)).hom
          (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) s d (x i) ⊗ₜ
            complexUnitLocalOrientation)) ∧
        ((TopCat.of B).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 d n hn
            (lineFirstChernClass ℂ (tubeDivisorCore h hd hZ m).Fiber (finrank_self ℂ))) z =
          ∑ i, m i • (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (h i).continuous⟩))
              (x i) :=
  exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_nsmul
    (continuous_tubeDivisorSection h hd hZ m) h (pairwise_disjoint_range_of_isFramedTube h hd)
    (fun _ hb ↦ tubeDivisorSection_ne_zero h hd hZ m hb) (W := fun i ↦ range (τ i))
    (fun i ↦ (h i).isOpenEmbedding.isOpen_range) (fun i ↦ (h i).range_subset_range)
    (range_inter_compl_subset_compl_iUnion_of_isFramedTube h hd)
    (fun i ↦ (tubeDivisorCore h hd hZ m).localTriv (some i))
    (fun i ↦ (tubeDivisorCore_localTriv_baseSet_some h hd hZ m i).ge) (fun _ ↦ 1)
    (fun i ↦ tubeCoordOn (h i).isOpenEmbedding.isEmbedding) (fun _ _ ↦ one_ne_zero)
    (fun i b hb ↦ mt ((h i).tubeCoordOn_eq_zero_iff b).1 hb) m
    (localTriv_tubeDivisorSection_eq_one_mul h hd hZ m) (eventually_norm_tubeCoordOn_sub_lt h)
    hn hz

omit [Fintype ι] in
/-- **A complex line with a section vanishing to order `mᵢ` along the cores has the first Chern
class of `𝒪(Σ mᵢ Cᵢ)`.** Let `E` be a complex line bundle with model fibre `ℂ` and `s` a continuous
section of `E`, nonzero off the cores of the framed tubes `τ i`, which have pairwise disjoint
images.
Suppose that each core has an open neighbourhood `W i` meeting the union of the cores only in it,
with a complex-linear trivialization `e i` over `W i` in which the fibre coordinate of `s` is
`u i * g i ^ m i`, for `u i` vanishing nowhere and `g i` vanishing only on the core and close to
the normal coordinate of `τ i`. Then `c₁(E) = c₁(𝒪(Σ mᵢ Cᵢ))` in `H²(B; ℤ)`, torsion included. -/
theorem lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore [Finite ι] {E : B → Type}
    [TopologicalSpace (TotalSpace ℂ E)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b))
    (hs₀ : ∀ b ∉ ⋃ i, range (f i), s b ≠ 0) {W : ι → Set B} (hW : ∀ i, IsOpen (W i))
    (hZW : ∀ i, range (f i) ⊆ W i) (hWZ : ∀ i, W i ∩ (range (f i))ᶜ ⊆ (⋃ j, range (f j))ᶜ)
    (e : ι → Trivialization ℂ (π ℂ E)) [∀ i, (e i).IsLinear ℂ] (hWe : ∀ i, W i ⊆ (e i).baseSet)
    (u g : ∀ i, C(W i, ℂ)) (hu : ∀ i x, u i x ≠ 0)
    (hg : ∀ i, ∀ x ∉ (Subtype.val ⁻¹' range (f i) : Set (W i)), g i x ≠ 0)
    (hsug : ∀ i (x : W i), (e i (TotalSpace.mk' ℂ x.val (s x.val))).2 = u i x * g i x ^ m i)
    (hgτ : ∀ i, ∀ᶠ q in 𝓝ˢ {q : S i × ℂ | q.2 = 0},
      ∀ hq : τ i q ∈ W i, q.2 ≠ 0 → ‖g i ⟨τ i q, hq⟩ - q.2‖ < ‖q.2‖) :
    lineFirstChernClass ℂ E (finrank_self ℂ) =
      lineFirstChernClass ℂ (tubeDivisorCore h hd hZ m).Fiber (finrank_self ℂ) := by
  have := Fintype.ofFinite ι
  obtain ⟨θ, hθ⟩ := exists_singularCohomologyMap_onePointThomPairIncl_eq_localCohomologyClass
  rw [lineFirstChernClass_eq_sum_nsmul_pontryaginThomCollapse hs h
    (pairwise_disjoint_range_of_isFramedTube h hd) hs₀ hW hZW hWZ e hWe u g hu hg m hsug hgτ θ hθ,
    lineFirstChernClass_tubeDivisorCore h hd hZ m θ hθ]

end ChernClass

/-! ### Cutoff interpolation near the core of a tube -/

section Interp

/-- The interpolation `r (a / v) + (1 - r)`, with `r = ramp (δ / 4) (δ / 4) ‖v‖`, from `1` for
`‖v‖ ≤ δ / 4` to the ratio `a / v` for `‖v‖ ≥ δ / 2`. -/
private def tubeInterp (δ : ℝ) (a v : ℂ) : ℂ :=
  ramp (δ / 4) (δ / 4) ‖v‖ * (a / v) + (1 - ramp (δ / 4) (δ / 4) ‖v‖)

private theorem tubeInterp_of_le {δ : ℝ} (hδ : 0 < δ) (a : ℂ) {v : ℂ} (hv : ‖v‖ ≤ δ / 4) :
    tubeInterp δ a v = 1 := by
  rw [tubeInterp, ramp_eq_zero (by positivity : (0 : ℝ) ≤ δ / 4) hv]
  simp

private theorem tubeInterp_of_ge {δ : ℝ} (hδ : 0 < δ) (a : ℂ) {v : ℂ} (hv : δ / 2 ≤ ‖v‖) :
    tubeInterp δ a v = a / v := by
  rw [tubeInterp, ramp_eq_one (by positivity : 0 < δ / 4) (by linarith : δ / 4 + δ / 4 ≤ ‖v‖)]
  simp

/-- The interpolation vanishes nowhere where `a` is closer to `v` than `v` is to `0`. -/
private theorem tubeInterp_ne_zero {δ : ℝ} (hδ : 0 < δ) {a v : ℂ}
    (hav : v ≠ 0 → ‖a - v‖ < ‖v‖) : tubeInterp δ a v ≠ 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [tubeInterp_of_le hδ a (by rw [norm_zero]; positivity)]
    exact one_ne_zero
  -- `tubeInterp δ a v - 1 = r (a / v - 1)` with `0 ≤ r ≤ 1` has norm less than one.
  have h1 : ‖a / v - 1‖ < 1 := by
    rw [div_sub_one hv, norm_div, div_lt_one (norm_pos_iff.2 hv)]; exact hav hv
  have hr₀ := ramp_nonneg (δ / 4) (δ / 4) ‖v‖
  have hr₁ := ramp_le_one (δ / 4) (δ / 4) ‖v‖
  have hlt : ‖tubeInterp δ a v - 1‖ < 1 := by
    have : tubeInterp δ a v - 1 = (ramp (δ / 4) (δ / 4) ‖v‖ : ℂ) * (a / v - 1) := by
      simp only [tubeInterp]; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀]
    nlinarith [norm_nonneg (a / v - 1)]
  intro h0
  simp [h0] at hlt

/-- The interpolation is continuous: near `‖v‖ ≤ δ / 4` it is constant, elsewhere `v ≠ 0`. -/
private theorem continuousAt_tubeInterp {X : Type*} [TopologicalSpace X] {δ : ℝ} (hδ : 0 < δ)
    {a w : X → ℂ} {x₀ : X} (ha : ContinuousAt a x₀) (hw : ContinuousAt w x₀) :
    ContinuousAt (fun x ↦ tubeInterp δ (a x) (w x)) x₀ := by
  by_cases hsmall : ‖w x₀‖ < δ / 4
  · refine (continuousAt_const (y := (1 : ℂ))).congr (Filter.EventuallyEq.symm ?_)
    filter_upwards [hw.norm.eventually (gt_mem_nhds hsmall)] with x hx
    exact tubeInterp_of_le hδ _ hx.le
  · have hw₀ : w x₀ ≠ 0 := fun h0 ↦ hsmall (by simpa [h0] using by positivity)
    have hr := Complex.continuous_ofReal.continuousAt.comp
      ((continuous_ramp (δ / 4) (δ / 4)).continuousAt.comp hw.norm)
    unfold tubeInterp
    exact (hr.mul (ha.div hw hw₀)).add (continuousAt_const.sub hr)

end Interp

/-! ### Local frames along a tube -/

section Frame

variable {B : Type*} [TopologicalSpace B] {S : Type*} [TopologicalSpace S] {f : S → B}
  {τ : S × ℂ → B} {E : B → Type*} [TopologicalSpace (TotalSpace ℂ E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℂ (E b)] {W : Set B} {e : Trivialization ℂ (π ℂ E)} {u g : C(W, ℂ)} {m : ℕ}
  {δ : ℝ}

variable (τ e u g m δ) in
/-- The local frame of `E` along the tube `τ` with coordinate `u (r (g / v) + (1 - r)) ^ m` in the
trivialization `e` at `τ (x, v)`, where `r = ramp (δ / 4) (δ / 4) ‖v‖`: off `‖v‖ < δ / 2` it is
`s / vᵐ` for the section `s = u gᵐ`, and near the core it reads `u`. -/
private def tubeFrame (b : B) : E b :=
  e.symm b (extend Subtype.val u 0 b * tubeInterp δ (extend Subtype.val g 0 b) (tubeCoord τ b) ^ m)

omit [∀ b, Module ℂ (E b)] in
private theorem continuousAt_tubeFrame (hτ : IsFramedTube f τ) (hWe : W ⊆ e.baseSet)
    (hδ : 0 < δ) (hδW : ∀ x v, ‖v‖ < δ → τ (x, v) ∈ W) {x : S} {v : ℂ} (hv : ‖v‖ < δ) :
    ContinuousAt (fun b ↦ TotalSpace.mk' ℂ b (tubeFrame τ e u g m δ b)) (τ (x, v)) := by
  have hU : τ '' {q | ‖q.2‖ < δ} ∈ 𝓝 (τ (x, v)) :=
    (hτ.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds
      ⟨(x, v), hv, rfl⟩
  have hWn : W ∈ 𝓝 (τ (x, v)) :=
    Filter.mem_of_superset hU (by rintro _ ⟨⟨y, w⟩, hw, rfl⟩; exact hδW y w hw)
  have htc : ContinuousAt (tubeCoord τ) (τ (x, v)) :=
    (continuousOn_tubeCoord hτ.isOpenEmbedding.isEmbedding).continuousAt
      (hτ.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self _))
  -- A continuous function on `W`, extended by `0`, is continuous at the interior point.
  have hext (k : C(W, ℂ)) : ContinuousAt (extend Subtype.val k 0) (τ (x, v)) :=
    (k.continuous.continuousOn_extend_subtypeVal 0).continuousAt hWn
  have hc := (hext u).mul ((continuousAt_tubeInterp hδ (hext g) htc).pow m)
  exact ContinuousAt.comp (f := fun b ↦ (b, _)) (x := τ (x, v))
    (e.continuousAt_mk_symm (hWe (mem_of_mem_nhds hWn)) _) (continuousAt_id.prodMk hc)

omit [∀ b, Module ℂ (E b)] in
/-- The frame at `τ (x, v) ∈ W`, read in the chart of the tube. -/
private theorem tubeFrame_apply (hτ : IsFramedTube f τ) {x : S} {v : ℂ} (hq : τ (x, v) ∈ W) :
    tubeFrame τ e u g m δ (τ (x, v)) =
      e.symm _ (u ⟨_, hq⟩ * tubeInterp δ (g ⟨_, hq⟩) v ^ m) := by
  have hext (k : C(W, ℂ)) : extend Subtype.val k 0 (τ (x, v)) = k ⟨_, hq⟩ :=
    Subtype.val_injective.extend_apply k 0 ⟨_, hq⟩
  rw [tubeFrame, tubeCoord_apply hτ.isOpenEmbedding.injective, hext, hext]

private theorem tubeFrame_ne_zero [e.IsLinear ℂ]
    (hτ : IsFramedTube f τ) (hWe : W ⊆ e.baseSet)
    (hu : ∀ x, u x ≠ 0) (hδ : 0 < δ) {x : S} {v : ℂ} (hq : τ (x, v) ∈ W)
    (hgv : v ≠ 0 → ‖g ⟨τ (x, v), hq⟩ - v‖ < ‖v‖) :
    tubeFrame τ e u g m δ (τ (x, v)) ≠ 0 := by
  rw [tubeFrame_apply hτ hq, e.symm_apply_ne_zero_iff ℂ (hWe hq)]
  exact mul_ne_zero (hu _) (pow_ne_zero _ (tubeInterp_ne_zero hδ hgv))

/-- Off `‖v‖ < δ / 2`, `vᵐ` times the frame is the section `s = u gᵐ`. -/
private theorem pow_smul_tubeFrame [e.IsLinear ℂ] (hτ : IsFramedTube f τ)
    (hWe : W ⊆ e.baseSet) {s : ∀ b, E b}
    (hsug : ∀ x : W, (e (TotalSpace.mk' ℂ x.val (s x.val))).2 = u x * g x ^ m) (hδ : 0 < δ)
    {x : S} {v : ℂ} (hq : τ (x, v) ∈ W) (hv : δ / 2 ≤ ‖v‖) :
    v ^ m • tubeFrame τ e u g m δ (τ (x, v)) = s (τ (x, v)) := by
  have hv₀ : v ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hv)
  have hcoord :
      v ^ m * (u ⟨_, hq⟩ * tubeInterp δ (g ⟨_, hq⟩) v ^ m) = u ⟨_, hq⟩ * g ⟨_, hq⟩ ^ m := by
    rw [tubeInterp_of_ge hδ _ hv, div_pow]
    field_simp
  rw [tubeFrame_apply hτ hq, ← e.symm_apply_smul (hWe hq), smul_eq_mul, hcoord, ← hsug]
  exact e.symm_apply_apply_mk (hWe hq) _

end Frame

/-! ### The isomorphism `E ≃ 𝒪(Σ mᵢ Cᵢ)` -/

section Equiv

variable {B : Type*} [TopologicalSpace B] {S : Type*} [TopologicalSpace S] [CompactSpace S]
  {f : S → B} {τ : S × ℂ → B} {W N : Set B} {g : C(W, ℂ)}

/-- **A uniform radius of the tube.** Within a uniform normal radius `δ` the tube `τ` lies in the
neighbourhoods `W` and `N` of its core, and there `g` is closer to the normal coordinate `v` than
`v` is to `0`. -/
private theorem exists_tubeRadius (hτ : IsFramedTube f τ) (hW : IsOpen W) (hZW : range f ⊆ W)
    (hN : N ∈ 𝓝ˢ (range f))
    (hgτ : ∀ᶠ q in 𝓝ˢ {q : S × ℂ | q.2 = 0},
      ∀ hq : τ q ∈ W, q.2 ≠ 0 → ‖g ⟨τ q, hq⟩ - q.2‖ < ‖q.2‖) :
    ∃ δ > 0, ∀ x v, ‖v‖ < δ → τ (x, v) ∈ N ∧
      ∃ hq : τ (x, v) ∈ W, v ≠ 0 → ‖g ⟨τ (x, v), hq⟩ - v‖ < ‖v‖ := by
  have hNτ : ∀ᶠ q in 𝓝ˢ {q : S × ℂ | q.2 = 0}, τ q ∈ N :=
    (hτ.eventually_mem isOpen_interior (subset_interior_iff_mem_nhdsSet.2 hN)).mono
      fun _ h ↦ interior_subset h
  -- By compactness of `S` the three properties hold on `S × {‖v‖ < δ}` for some `δ > 0`.
  obtain ⟨δ, hδ, hP⟩ :=
    eventually_nhdsSet_snd_eq_zero_iff.1 (hNτ.and ((hτ.eventually_mem hW hZW).and hgτ))
  exact ⟨δ, hδ, fun x v hv ↦ ⟨(hP x v hv).1, (hP x v hv).2.1, (hP x v hv).2.2 _⟩⟩

variable {B : Type*} [TopologicalSpace B] {ι : Type*} {S : ι → Type*}
  [∀ i, TopologicalSpace (S i)] {f : ∀ i, S i → B} {τ : ∀ i, S i × ℂ → B}
  (h : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
  (hZ : IsClosed (⋃ i, range (f i))) (m : ι → ℕ)
  {E : B → Type*} [TopologicalSpace (TotalSpace ℂ E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℂ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  {s : ∀ b, E b}

omit [TopologicalSpace (TotalSpace ℂ E)] [∀ b, TopologicalSpace (E b)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] in
include h hd in
/-- **The image of the unit of the charts of `𝒪(Σ mᵢ Cᵢ)`.** Under the hypotheses of
`exists_continuousLinearEquiv_tubeDivisorCore_of_frame`, there is a nowhere-vanishing family
`ψ b ∈ E b` equal to the frame `σ i` on `U i`, such that off `K` the coordinate of `1_D` in the
chart at `b` times `ψ b` is `s b`. -/
private theorem exists_tubeDivisorCore_unit_image {K : Set B} (hs₀ : ∀ b ∉ K, s b ≠ 0)
    (hfK : ⋃ i, range (f i) ⊆ K) {U : ι → Set B} (hUτ : ∀ i, U i ⊆ range (τ i))
    (hKU : K ⊆ ⋃ i, U i) (σ : ι → ∀ b, E b) (hσ₀ : ∀ i, ∀ b ∈ U i, σ i b ≠ 0)
    (hσs : ∀ i, ∀ b ∈ U i, b ∉ K → tubeCoord (τ i) b ^ m i • σ i b = s b) :
    ∃ ψ : ∀ b, E b, (∀ b, ψ b ≠ 0) ∧ (∀ i, ∀ b ∈ U i, ψ b = σ i b) ∧
      ∀ b ∉ K, tubeDivisorSectionCoord τ m ((tubeDivisorCore h hd hZ m).indexAt b) b • ψ b =
        s b := by
  classical
  set Z := tubeDivisorCore h hd hZ m
  have hUi {i j : ι} {b : B} (hi : b ∈ U i) (hj : b ∈ U j) : i = j :=
    by_contra fun hij ↦ (hd hij).ne_of_mem (hUτ i hi) (hUτ j hj) rfl
  -- `c b` is the coordinate of `1_D` in the chart at `b`.
  set c : B → ℂ := fun b ↦ tubeDivisorSectionCoord τ m (Z.indexAt b) b
  set ψ : ∀ b, E b := fun b ↦ if hb : ∃ i, b ∈ U i then σ hb.choose b else (c b)⁻¹ • s b
  have hψU {i : ι} {b : B} (hb : b ∈ U i) : ψ b = σ i b := by
    have hex : ∃ i, b ∈ U i := ⟨i, hb⟩
    simp only [ψ, hex, ↓reduceDIte, hUi hex.choose_spec hb]
  have hc₀ {b : B} (hb : b ∉ K) : c b ≠ 0 := by
    have := tubeDivisorSection_ne_zero h hd hZ m fun hb' ↦ hb (hfK hb')
    rwa [tubeDivisorSection_eq_tubeDivisorSectionCoord] at this
  refine ⟨ψ, fun b ↦ ?_, fun i b hb ↦ hψU hb, fun b hb ↦ ?_⟩
  · by_cases hb : ∃ i, b ∈ U i
    · obtain ⟨i, hi⟩ := hb
      rw [hψU hi]; exact hσ₀ i b hi
    · have hbK : b ∉ K := fun hbK ↦ hb (mem_iUnion.1 (hKU hbK))
      simp only [ψ, hb, ↓reduceDIte]
      exact smul_ne_zero (inv_ne_zero (hc₀ hbK)) (hs₀ b hbK)
  · suffices c b • ψ b = s b from this
    by_cases hbU : ∃ i, b ∈ U i
    · obtain ⟨i, hi⟩ := hbU
      have hbi : Z.indexAt b = some i := tubeDivisorCore_indexAt_of_mem h hd hZ m (hUτ i hi)
      simp only [c, hψU hi, hbi, tubeDivisorSectionCoord_some]
      exact hσs i b hi hb
    · simp only [ψ, hbU, ↓reduceDIte, smul_smul, mul_inv_cancel₀ (hc₀ hb), one_smul]

include h hd in
/-- **Clutching `E` to `𝒪(Σ mᵢ Cᵢ)` by local frames.** Let `s` be a continuous section of `E`, `K` a
closed set containing the cores off which `s` vanishes nowhere, covered by open sets `U i` inside
the tubes, and `σ i` frames of `E` over `U i` with `s = vᵐⁱ σ i` at `τ i (x, v) ∈ U i ∖ K`. Then
`E ≃ 𝒪(Σ mᵢ Cᵢ)` by an isomorphism carrying `1_D` to `s` off `K`. -/
private theorem exists_continuousLinearEquiv_tubeDivisorCore_of_frame
    (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b)) {K : Set B} (hK : IsClosed K)
    (hs₀ : ∀ b ∉ K, s b ≠ 0) (hfK : ⋃ i, range (f i) ⊆ K) {U : ι → Set B}
    (hU : ∀ i, IsOpen (U i)) (hUτ : ∀ i, U i ⊆ range (τ i)) (hKU : K ⊆ ⋃ i, U i)
    (σ : ι → ∀ b, E b) (hσ : ∀ i, ∀ b ∈ U i, ContinuousAt (fun b ↦ TotalSpace.mk' ℂ b (σ i b)) b)
    (hσ₀ : ∀ i, ∀ b ∈ U i, σ i b ≠ 0)
    (hσs : ∀ i, ∀ b ∈ U i, b ∉ K → tubeCoord (τ i) b ^ m i • σ i b = s b) :
    ∃ Φ : ∀ b, (tubeDivisorCore h hd hZ m).Fiber b ≃L[ℂ] E b,
      (Continuous fun v : TotalSpace ℂ (tubeDivisorCore h hd hZ m).Fiber ↦
        TotalSpace.mk' ℂ v.proj (Φ v.proj v.snd)) ∧
      (Continuous fun v : TotalSpace ℂ E ↦ TotalSpace.mk' ℂ v.proj ((Φ v.proj).symm v.snd)) ∧
      ∀ b ∉ K, Φ b (tubeDivisorSection h hd hZ m b) = s b := by
  set Z := tubeDivisorCore h hd hZ m
  obtain ⟨ψ, hψ₀, hψU, hψs⟩ :=
    exists_tubeDivisorCore_unit_image h hd hZ m hs₀ hfK hUτ hKU σ hσ₀ hσs
  set Φ : ∀ b, Z.Fiber b ≃L[ℂ] E b := fun b ↦
    ((Z.localTriv (Z.indexAt b)).continuousLinearEquivAt ℂ b (Z.mem_baseSet_at b)).trans
      (VectorBundle.lineCoord (Module.finrank_self ℂ) (hψ₀ b)).symm
  have hΦ (b : B) (w : Z.Fiber b) : Φ b w = (Z.localTriv (Z.indexAt b) ⟨b, w⟩).2 • ψ b := by
    simp [Φ]
  -- Near every point, `Φ` carries a frame of `Z` continuous there to a frame of `E` continuous
  -- there: the frame of the chart of a tube near `K`, and `1_D` off `K`.
  have hframe (b₀ : B) : ∃ σ₁ : ∀ b, Z.Fiber b, ∃ σ₂ : ∀ b, E b,
      ContinuousAt (fun b ↦ TotalSpace.mk' ℂ b (σ₁ b)) b₀ ∧
      ContinuousAt (fun b ↦ TotalSpace.mk' ℂ b (σ₂ b)) b₀ ∧ σ₁ b₀ ≠ 0 ∧
      ∀ᶠ b in 𝓝 b₀, Φ b (σ₁ b) = σ₂ b := by
    by_cases hb₀ : b₀ ∈ K
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hKU hb₀)
      obtain ⟨σ₁, hσ₁⟩ := exists_frame_tubeDivisorSection_eq_smul h hd hZ m i
      obtain ⟨-, hσ₁c, hσ₁₀, -⟩ := hσ₁ b₀ (hUτ i hi)
      refine ⟨σ₁, σ i, hσ₁c, hσ i b₀ hi, hσ₁₀, ?_⟩
      filter_upwards [(hU i).mem_nhds hi] with b hb
      have hbi : Z.indexAt b = some i := tubeDivisorCore_indexAt_of_mem h hd hZ m (hUτ i hb)
      rw [hΦ, hbi, (hσ₁ b (hUτ i hb)).1, one_smul, hψU i b hb]
    · refine ⟨tubeDivisorSection h hd hZ m, s,
        (continuous_tubeDivisorSection h hd hZ m).continuousAt, hs.continuousAt,
        tubeDivisorSection_ne_zero h hd hZ m fun hb ↦ hb₀ (hfK hb), ?_⟩
      filter_upwards [hK.isOpen_compl.mem_nhds hb₀] with b hb
      rw [hΦ, localTriv_tubeDivisorSection h hd hZ m (Z.mem_baseSet_at b)]
      exact hψs b hb
  have hΦc := VectorBundle.continuous_totalSpaceMk_of_eventually_apply_eq
    (Module.finrank_self ℂ) (fun b ↦ ((Φ b : Z.Fiber b ≃ₗ[ℂ] E b) : Z.Fiber b →ₗ[ℂ] E b)) hframe
  refine ⟨Φ, hΦc, continuous_bundle_symm Φ hΦc, fun b hb ↦ ?_⟩
  rw [hΦ, localTriv_tubeDivisorSection h hd hZ m (Z.mem_baseSet_at b)]
  exact hψs b hb

variable [T2Space B] [Finite ι] [∀ i, CompactSpace (S i)] in
include h hd in
/-- **A complex line with a section vanishing to order `mᵢ` along the cores is `𝒪(Σ mᵢ Cᵢ)`.**
Let `E` be a complex line bundle with model fibre `ℂ` and `s` a continuous section of `E`, nonzero
off the cores of finitely many framed tubes `τ i` with compact sources and pairwise disjoint images.
Suppose that each core has an open neighbourhood `W i` with a complex-linear trivialization `e i`
over it in which the fibre coordinate of `s` is `u i * g i ^ m i`, for `u i` vanishing nowhere and
`g i` close to the normal coordinate of `τ i` near the core. Then for every neighbourhood `N` of
the cores there are continuous complex-linear isomorphisms `Φ b : 𝒪(Σ mᵢ Cᵢ)_b ≃ E_b`,
continuous on total spaces in both directions, carrying the canonical section `1_D` to `s` off
`N`. -/
theorem exists_continuousLinearEquiv_tubeDivisorCore
    (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b))
    (hs₀ : ∀ b ∉ ⋃ i, range (f i), s b ≠ 0) {W : ι → Set B} (hW : ∀ i, IsOpen (W i))
    (hZW : ∀ i, range (f i) ⊆ W i)
    (e : ι → Trivialization ℂ (π ℂ E)) [∀ i, (e i).IsLinear ℂ] (hWe : ∀ i, W i ⊆ (e i).baseSet)
    (u g : ∀ i, C(W i, ℂ)) (hu : ∀ i x, u i x ≠ 0)
    (hsug : ∀ i (x : W i), (e i (TotalSpace.mk' ℂ x.val (s x.val))).2 = u i x * g i x ^ m i)
    (hgτ : ∀ i, ∀ᶠ q in 𝓝ˢ {q : S i × ℂ | q.2 = 0},
      ∀ hq : τ i q ∈ W i, q.2 ≠ 0 → ‖g i ⟨τ i q, hq⟩ - q.2‖ < ‖q.2‖)
    {N : Set B} (hN : N ∈ 𝓝ˢ (⋃ i, range (f i))) :
    ∃ Φ : ∀ b, (tubeDivisorCore h hd hZ m).Fiber b ≃L[ℂ] E b,
      (Continuous fun v : TotalSpace ℂ (tubeDivisorCore h hd hZ m).Fiber ↦
        TotalSpace.mk' ℂ v.proj (Φ v.proj v.snd)) ∧
      (Continuous fun v : TotalSpace ℂ E ↦ TotalSpace.mk' ℂ v.proj ((Φ v.proj).symm v.snd)) ∧
      ∀ b ∉ N, Φ b (tubeDivisorSection h hd hZ m b) = s b := by
  -- Within the normal radius `δ i` of the tube `τ i`, the frame `tubeFrame` of `E` is defined; it
  -- is `s / vᵐⁱ` outside the radius `δ i / 2`, whose union of images is the closed set `K ⊆ N`.
  choose δ hδ hδP using fun i ↦ exists_tubeRadius (h i) (hW i) (hZW i)
    (nhdsSet_mono (subset_iUnion (fun i ↦ range (f i)) i) hN) (hgτ i)
  set K : Set B := ⋃ i, τ i '' {q | ‖q.2‖ ≤ δ i / 2}
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i ↦ by
    have hc : {q : S i × ℂ | ‖q.2‖ ≤ δ i / 2} = univ ×ˢ Metric.closedBall 0 (δ i / 2) := by
      ext; simp
    exact ((hc ▸ isCompact_univ.prod (isCompact_closedBall 0 _)).image
      (h i).isOpenEmbedding.continuous).isClosed
  have hfK : ⋃ i, range (f i) ⊆ K := by
    rintro _ ⟨_, ⟨i, rfl⟩, x, rfl⟩
    exact mem_iUnion.2 ⟨i, (x, 0), by simpa using (half_pos (hδ i)).le, (h i).apply_zero x⟩
  have hKN : K ⊆ N := by
    rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, v⟩, hv, rfl⟩
    exact (hδP i x v (lt_of_le_of_lt hv (half_lt_self (hδ i)))).1
  obtain ⟨Φ, hΦ, hΦ', hΦs⟩ :=
    exists_continuousLinearEquiv_tubeDivisorCore_of_frame h hd hZ m hs hK
      (fun b hb ↦ hs₀ b fun hb' ↦ hb (hfK hb')) hfK (U := fun i ↦ τ i '' {q | ‖q.2‖ < δ i})
      (fun i ↦ (h i).isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const))
      (fun i ↦ image_subset_range _ _)
      (iUnion_mono fun i ↦ image_mono fun q hq ↦ lt_of_le_of_lt hq (half_lt_self (hδ i)))
      (fun i ↦ tubeFrame (τ i) (e i) (u i) (g i) (m i) (δ i))
      (by
        rintro i _ ⟨⟨x, v⟩, hv, rfl⟩
        exact continuousAt_tubeFrame (h i) (hWe i) (hδ i) (fun x v hv ↦ (hδP i x v hv).2.1) hv)
      (by
        rintro i _ ⟨⟨x, v⟩, hv, rfl⟩
        obtain ⟨hq, hgv⟩ := (hδP i x v hv).2
        exact tubeFrame_ne_zero (h i) (hWe i) (hu i) (hδ i) hq hgv)
      (by
        rintro i _ ⟨⟨x, v⟩, hv, rfl⟩ hbK
        rw [tubeCoord_apply (h i).isOpenEmbedding.injective]
        exact pow_smul_tubeFrame (h i) (hWe i) (hsug i) (hδ i) (hδP i x v hv).2.1
          (not_le.1 fun hle ↦ hbK (mem_iUnion.2 ⟨i, (x, v), hle, rfl⟩)).le)
  exact ⟨Φ, hΦ, hΦ', fun b hb ↦ hΦs b fun hbK ↦ hb (hKN hbK)⟩

end Equiv

end TauCeti
