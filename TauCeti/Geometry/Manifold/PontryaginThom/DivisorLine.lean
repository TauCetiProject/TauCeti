/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.RestrictScalars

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
`TauCeti.tubeDivisorSectionCoord`.

The line `𝒪(D)` has a **canonical section** `1_D` (`TauCeti.tubeDivisorSection`), which is `1` in
the chart of the complement and `v ^ mᵢ` in the chart of the tube `τ i`
(`TauCeti.localTriv_tubeDivisorSection`). It is continuous
(`TauCeti.continuous_tubeDivisorSection`) and vanishes exactly on the cores of positive
multiplicity (`TauCeti.tubeDivisorSection_eq_zero_iff`), to order `mᵢ` along `Cᵢ`.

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

## Main definitions

* `TauCeti.tubeDivisorSectionCoord`: the coordinate of the canonical section in each chart.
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
  | some i => exact (continuousOn_tubeCoord (h i).isOpenEmbedding).pow _

open Classical in
variable (τ) in
/-- The transition factor of `𝒪(Σ mᵢ Cᵢ)` from the chart `j` to the chart `k`: the ratio of the
coordinates of the canonical section, and `1` from a chart to itself. -/
private def tubeDivisorRatio (m : ι → ℕ) (j k : Option ι) (b : B) : ℂ :=
  if j = k then 1 else tubeDivisorSectionCoord τ m k b / tubeDivisorSectionCoord τ m j b

private theorem tubeDivisorRatio_mul_sectionCoord (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) (m : ι → ℕ) {j k : Option ι} {b : B}
    (hj : b ∈ tubeDivisorBaseSet f τ j) (hk : b ∈ tubeDivisorBaseSet f τ k) :
    tubeDivisorRatio τ m j k b * tubeDivisorSectionCoord τ m j b =
      tubeDivisorSectionCoord τ m k b := by
  by_cases hjk : j = k
  · subst hjk; simp [tubeDivisorRatio]
  · rw [tubeDivisorRatio, ite_eq_right hjk, div_mul_cancel₀ _
      (tubeDivisorSectionCoord_ne_zero h m hj (notMem_iUnion_of_ne hd hjk hj hk))]

private theorem mem_tubeDivisorBaseSet_indexAt (h : ∀ i, IsFramedTube (f i) (τ i)) (b : B) :
    b ∈ tubeDivisorBaseSet f τ (tubeDivisorIndexAt τ b) := by
  by_cases hb : ∃ i, b ∈ range (τ i)
  · simp only [tubeDivisorIndexAt, dite_eq_left hb]
    exact hb.choose_spec
  · simp only [tubeDivisorIndexAt, dite_eq_right hb]
    simp only [tubeDivisorBaseSet, mem_compl_iff, mem_iUnion, not_exists]
    rintro i ⟨x, rfl⟩
    exact hb ⟨i, (h i).apply_zero x ▸ mem_range_self _⟩

open Classical in
/-- **The coordinate core of the line bundle `𝒪(Σ mᵢ Cᵢ)`** of the cores `Cᵢ = f i (S i)` of
framed tubes `τ i : S i × ℂ → B` with pairwise disjoint images, weighted by `m i`. It has one chart
over the complement of the cores (index `none`) and one over each tube (index `some i`), and the
transition from the chart of the complement to the chart of the tube `τ i` at `τ i (x, v)`, `v ≠ 0`,
is multiplication by `v ^ mᵢ`. The union of the cores is assumed closed, which holds when there
are finitely many compact cores in a Hausdorff space, by `isClosed_iUnion_of_finite` and
`TauCeti.IsFramedTube.isClosed_range`. -/
def tubeDivisorCore (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) (hZ : IsClosed (⋃ i, range (f i)))
    (m : ι → ℕ) : VectorBundleCore ℂ B ℂ (Option ι) where
  baseSet := tubeDivisorBaseSet f τ
  isOpen_baseSet
    | none => hZ.isOpen_compl
    | some i => (h i).isOpenEmbedding.isOpen_range
  indexAt := tubeDivisorIndexAt τ
  mem_baseSet_at := mem_tubeDivisorBaseSet_indexAt h
  coordChange j k b := tubeDivisorRatio τ m j k b • ContinuousLinearMap.id ℂ ℂ
  coordChange_self j b _ v := by simp [tubeDivisorRatio]
  continuousOn_coordChange j k := by
    have hr : ContinuousOn (tubeDivisorRatio τ m j k)
        (tubeDivisorBaseSet f τ j ∩ tubeDivisorBaseSet f τ k) := by
      by_cases hjk : j = k
      · exact (continuousOn_const (c := (1 : ℂ))).congr fun b _ ↦ by simp [tubeDivisorRatio, hjk]
      · refine (((continuousOn_tubeDivisorSectionCoord h m k).mono inter_subset_right).div
          ((continuousOn_tubeDivisorSectionCoord h m j).mono inter_subset_left) fun b hb ↦
            tubeDivisorSectionCoord_ne_zero h m hb.1 (notMem_iUnion_of_ne hd hjk hb.1 hb.2)).congr
          fun b _ ↦ ?_
        simp [tubeDivisorRatio, hjk]
    exact hr.smul continuousOn_const
  coordChange_comp j k l b hb v := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc]
    congr 1
    obtain ⟨⟨hj, hk⟩, hl⟩ := hb
    by_cases hjk : j = k
    · subst hjk; simp [tubeDivisorRatio]
    by_cases hkl : k = l
    · subst hkl; simp [tubeDivisorRatio]
    -- Off the cores every coordinate of the canonical section is nonzero.
    have hbZ := notMem_iUnion_of_ne hd hjk hj hk
    have hwj := tubeDivisorSectionCoord_ne_zero h m hj hbZ
    have hwk := tubeDivisorSectionCoord_ne_zero h m hk hbZ
    by_cases hjl : j = l
    · subst hjl
      simp only [tubeDivisorRatio, ite_eq_right hjk, ite_eq_right hkl, ite_true]
      field_simp
    · simp only [tubeDivisorRatio, ite_eq_right hjk, ite_eq_right hkl, ite_eq_right hjl]
      field_simp

variable (h : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
  (hZ : IsClosed (⋃ i, range (f i))) (m : ι → ℕ)

/-- The chart of `𝒪(Σ mᵢ Cᵢ)` indexed by `none` lives over the complement of the cores. -/
@[simp]
theorem tubeDivisorCore_localTriv_baseSet_none :
    ((tubeDivisorCore h hd hZ m).localTriv none).baseSet = (⋃ i, range (f i))ᶜ :=
  (rfl)

/-- The chart of `𝒪(Σ mᵢ Cᵢ)` indexed by `some i` lives over the tube `τ i`. -/
@[simp]
theorem tubeDivisorCore_localTriv_baseSet_some (i : ι) :
    ((tubeDivisorCore h hd hZ m).localTriv (some i)).baseSet = range (τ i) :=
  (rfl)

/-- The transition from the chart `j` to the chart `k` of `𝒪(Σ mᵢ Cᵢ)` is multiplication by
`tubeDivisorRatio τ m j k`. -/
@[simp]
private theorem tubeDivisorCore_coordChange (j k : Option ι) (b : B) (v : ℂ) :
    (tubeDivisorCore h hd hZ m).coordChange j k b v = tubeDivisorRatio τ m j k b * v := by
  simp [tubeDivisorCore]

/-- The chart of `𝒪(Σ mᵢ Cᵢ)` at a point of the tube `τ i` is the chart of that tube. -/
theorem tubeDivisorCore_indexAt_of_mem {i : ι} {b : B} (hb : b ∈ range (τ i)) :
    (tubeDivisorCore h hd hZ m).indexAt b = some i := by
  have hex : ∃ i, b ∈ range (τ i) := ⟨i, hb⟩
  simp only [tubeDivisorCore, tubeDivisorIndexAt, dite_eq_left hex, Option.some.injEq]
  by_contra hne
  exact (hd hne).ne_of_mem hex.choose_spec hb rfl

/-- The chart of `𝒪(Σ mᵢ Cᵢ)` at a point off the tubes is the chart of the complement of the
cores. -/
theorem tubeDivisorCore_indexAt_of_notMem {b : B} (hb : ∀ i, b ∉ range (τ i)) :
    (tubeDivisorCore h hd hZ m).indexAt b = none := by
  simp only [tubeDivisorCore, tubeDivisorIndexAt, dite_eq_right (not_exists.2 hb)]

/-- **The transition functions of `𝒪(Σ mᵢ Cᵢ)` carry the coordinates of the canonical section to
each other**: on the overlap of the charts `j` and `k`, the transition from `j` to `k` sends the
coordinate of the canonical section in the chart `j` to its coordinate in the chart `k`. -/
theorem tubeDivisorCore_coordChange_sectionCoord {j k : Option ι} {b : B}
    (hj : b ∈ (tubeDivisorCore h hd hZ m).baseSet j)
    (hk : b ∈ (tubeDivisorCore h hd hZ m).baseSet k) :
    (tubeDivisorCore h hd hZ m).coordChange j k b (tubeDivisorSectionCoord τ m j b) =
      tubeDivisorSectionCoord τ m k b := by
  rw [tubeDivisorCore_coordChange]
  exact tubeDivisorRatio_mul_sectionCoord h hd m hj hk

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
    range_inter_compl_subset_compl_iUnion_of_isFramedTube h hd i ⟨mem_range_self _, fun hf ↦ hv (by
      rwa [← (h i).tubeCoord_eq_zero_iff (mem_range_self _),
        tubeCoord_apply (h i).isOpenEmbedding.injective] at hf)⟩
  have hw := tubeDivisorCore_coordChange_sectionCoord h hd hZ m (j := none) (k := some i) hb
    (mem_range_self _)
  rw [tubeDivisorSectionCoord_none, tubeDivisorSectionCoord_some,
    tubeCoord_apply (h i).isOpenEmbedding.injective] at hw
  rw [tubeDivisorCore_coordChange_apply, hw]

/-! ### The canonical section -/

/-- **The canonical section `1_D` of `𝒪(Σ mᵢ Cᵢ)`**: `1` in the chart of the complement of the
cores and `v ^ mᵢ` at `τ i (x, v)` in the chart of the tube `τ i`
(`TauCeti.localTriv_tubeDivisorSection`). -/
def tubeDivisorSection (b : B) : (tubeDivisorCore h hd hZ m).Fiber b :=
  tubeDivisorSectionCoord τ m ((tubeDivisorCore h hd hZ m).indexAt b) b

/-- The canonical section is, by definition, its coordinate in the chart at the point. -/
theorem tubeDivisorSection_def (b : B) :
    tubeDivisorSection h hd hZ m b =
      tubeDivisorSectionCoord τ m ((tubeDivisorCore h hd hZ m).indexAt b) b :=
  (rfl)

/-- **The canonical section in a chart.** In every chart `j` of `𝒪(Σ mᵢ Cᵢ)` the fibre coordinate of
the canonical section is `tubeDivisorSectionCoord τ m j`: `1` in the chart of the complement of the
cores, `v ^ mᵢ` at `τ i (x, v)` in the chart of the tube `τ i`. -/
theorem localTriv_tubeDivisorSection {j : Option ι} {b : B}
    (hb : b ∈ (tubeDivisorCore h hd hZ m).baseSet j) :
    ((tubeDivisorCore h hd hZ m).localTriv j
      (TotalSpace.mk' ℂ b (tubeDivisorSection h hd hZ m b))).2 =
        tubeDivisorSectionCoord τ m j b := by
  rw [VectorBundleCore.localTriv_apply, tubeDivisorSection_def]
  exact tubeDivisorCore_coordChange_sectionCoord h hd hZ m
    ((tubeDivisorCore h hd hZ m).mem_baseSet_at b) hb

/-- In the chart of the tube `τ i`, the canonical section reads `v ^ mᵢ` at `τ i (x, v)`. -/
theorem localTriv_some_tubeDivisorSection (i : ι) (x : S i) (v : ℂ) :
    ((tubeDivisorCore h hd hZ m).localTriv (some i)
      (TotalSpace.mk' ℂ (τ i (x, v)) (tubeDivisorSection h hd hZ m (τ i (x, v))))).2 = v ^ m i := by
  rw [localTriv_tubeDivisorSection h hd hZ m (mem_range_self _), tubeDivisorSectionCoord_some,
    tubeCoord_apply (h i).isOpenEmbedding.injective]

/-- The canonical section of `𝒪(Σ mᵢ Cᵢ)` is continuous. -/
theorem continuous_tubeDivisorSection :
    Continuous fun b ↦ TotalSpace.mk' ℂ b (tubeDivisorSection h hd hZ m b) := by
  refine continuous_iff_continuousAt.2 fun b ↦
    (FiberBundle.continuousAt_totalSpace ℂ _).2 ⟨continuousAt_id, ?_⟩
  set Z := tubeDivisorCore h hd hZ m
  set j := Z.indexAt b
  have hU : Z.baseSet j ∈ 𝓝 b := (Z.isOpen_baseSet j).mem_nhds (Z.mem_baseSet_at b)
  refine (((continuousOn_tubeDivisorSectionCoord h m j).continuousAt hU)).congr ?_
  filter_upwards [hU] with y hy
  exact (localTriv_tubeDivisorSection h hd hZ m hy).symm

/-- The canonical section of `𝒪(Σ mᵢ Cᵢ)` vanishes nowhere off the cores. -/
theorem tubeDivisorSection_ne_zero {b : B} (hb : b ∉ ⋃ i, range (f i)) :
    tubeDivisorSection h hd hZ m b ≠ 0 := by
  rw [tubeDivisorSection_def]
  exact tubeDivisorSectionCoord_ne_zero h m ((tubeDivisorCore h hd hZ m).mem_baseSet_at b) hb

/-- **The zeros of the canonical section.** The canonical section of `𝒪(Σ mᵢ Cᵢ)` vanishes exactly
on the cores `Cᵢ` with `mᵢ ≠ 0`. -/
theorem tubeDivisorSection_eq_zero_iff {b : B} :
    tubeDivisorSection h hd hZ m b = 0 ↔ ∃ i, m i ≠ 0 ∧ b ∈ range (f i) := by
  -- The fibre of the core is the model fibre `ℂ` by definition, and the canonical section is its
  -- coordinate in the chart at `b`.
  change tubeDivisorSectionCoord τ m ((tubeDivisorCore h hd hZ m).indexAt b) b = 0 ↔ _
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

/-- The normal coordinate of the tube `τ i`, as a continuous function on the tube. -/
private def tubeCoordOnRange (i : ι) : C(range (τ i), ℂ) :=
  ⟨fun b ↦ tubeCoord (τ i) b, (continuousOn_tubeCoord (h i).isOpenEmbedding).domRestrict⟩

private theorem tubeCoordOnRange_apply (i : ι) (b : range (τ i)) :
    tubeCoordOnRange h i b = tubeCoord (τ i) b :=
  (rfl)

/-- Off the core, the normal coordinate of the tube `τ i` does not vanish. -/
private theorem tubeCoordOnRange_ne_zero (i : ι)
    (b : range (τ i)) (hb : b ∉ (Subtype.val ⁻¹' range (f i) : Set (range (τ i)))) :
    tubeCoordOnRange h i b ≠ 0 :=
  fun h0 ↦ hb (((h i).tubeCoord_eq_zero_iff b.property).1 h0)

/-- The canonical section reads `1 * qᵐ` in the chart of the tube, `q` its normal coordinate. -/
private theorem localTriv_tubeDivisorSection_eq_one_mul (i : ι) (b : range (τ i)) :
    ((tubeDivisorCore h hd hZ m).localTriv (some i)
      (TotalSpace.mk' ℂ b.val (tubeDivisorSection h hd hZ m b.val))).2 =
        (1 : C(range (τ i), ℂ)) b * tubeCoordOnRange h i b ^ m i := by
  rw [localTriv_tubeDivisorSection h hd hZ m b.property, tubeDivisorSectionCoord_some, one_apply,
    one_mul, tubeCoordOnRange_apply]

/-- The normal coordinate of a tube is, trivially, close to itself. -/
private theorem eventually_norm_tubeCoordOnRange_sub_lt (i : ι) :
    ∀ᶠ q in 𝓝ˢ {q : S i × ℂ | q.2 = 0}, ∀ hq : τ i q ∈ range (τ i), q.2 ≠ 0 →
      ‖tubeCoordOnRange h i ⟨τ i q, hq⟩ - q.2‖ < ‖q.2‖ :=
  Filter.Eventually.of_forall fun q _ hq ↦ by
    simpa [tubeCoordOnRange_apply, tubeCoord_apply (h i).isOpenEmbedding.injective] using hq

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

/-- **A Thom class of `ℂ⁺`.** There is a class `θ` of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator
of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation, by excision onto the finite part of
`ℂ⁺` (`TauCeti.isIso_singularCohomologyMap_onePointThomPairIncl`). -/
theorem exists_singularCohomologyMap_onePointThomPairIncl_eq_localCohomologyClass :
    ∃ θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2,
      TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
        Complex.orientation.localCohomologyClass Complex.finrank_real_complex := by
  have := isIso_singularCohomologyMap_onePointThomPairIncl
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (N := ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ 2
  exact (ConcreteCategory.bijective_of_isIso _).2 _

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
    (fun i ↦ (tubeDivisorCore h hd hZ m).localTriv (some i)) (fun _ ↦ subset_rfl) (fun _ ↦ 1)
    (tubeCoordOnRange h) (fun _ _ ↦ one_ne_zero) (tubeCoordOnRange_ne_zero h) m
    (localTriv_tubeDivisorSection_eq_one_mul h hd hZ m) (eventually_norm_tubeCoordOnRange_sub_lt h)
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
    (hZ' : IsClosed (⋃ i, range (f' i))) (g : C(B', B)) {φ : ∀ i, S' i → S i}
    (hg : ∀ i x v, g (τ' i (x, v)) = τ i (φ i x, v))
    (hpre : ∀ i, g ⁻¹' range (τ i) ⊆ range (τ' i)) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) 2
        (lineFirstChernClass ℂ (tubeDivisorCore h hd hZ m).Fiber (finrank_self ℂ)) =
      lineFirstChernClass ℂ (tubeDivisorCore h' hd' hZ' m).Fiber (finrank_self ℂ) := by
  have := Fintype.ofFinite ι
  obtain ⟨θ, hθ⟩ := exists_singularCohomologyMap_onePointThomPairIncl_eq_localCohomologyClass
  rw [lineFirstChernClass_tubeDivisorCore h hd hZ m θ hθ,
    lineFirstChernClass_tubeDivisorCore h' hd' hZ' m θ hθ, map_sum]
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
    (fun i ↦ (tubeDivisorCore h hd hZ m).localTriv (some i)) (fun _ ↦ subset_rfl) (fun _ ↦ 1)
    (tubeCoordOnRange h) (fun _ _ ↦ one_ne_zero) (tubeCoordOnRange_ne_zero h) m
    (localTriv_tubeDivisorSection_eq_one_mul h hd hZ m) (eventually_norm_tubeCoordOnRange_sub_lt h)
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

end TauCeti
