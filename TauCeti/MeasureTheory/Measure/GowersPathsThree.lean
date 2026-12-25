/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Count

/-!
# Gowers' paths-of-length-three lemma in product probability spaces

Let `(X, μX)` and `(Y, μY)` be probability spaces and let `E ⊆ X × Y` be a measurable relation
with `(μX.prod μY).real E ≥ δ`. Gowers' paths-of-length-three lemma extracts measurable
subsets `X' ⊆ X` and `Y' ⊆ Y` with `μX.real X' ≥ δ / 8` and `μY.real Y' ≥ δ / 4` such that
every `(x, y) ∈ X' × Y'` is joined by at least `δ ^ 5 / 4096` `(μY.prod μX)`-mass of
length-three paths `x - y₁ - x₁ - y` in `E`, meaning `(x, y₁) ∈ E`, `(x₁, y₁) ∈ E`, and
`(x₁, y) ∈ E`.

The proof is a measure-theoretic dependent-random-choice argument:
1. Prune `X` to `X₀ = {x | leftDeg μY E x ≥ δ / 2}`, retaining mass at least `δ / 2` in
   `E₀ = E ∩ (X₀ ×ˢ univ)`.
2. Call `(x, x') ∈ X × X` bad if `codegree μY E₀ x x' < δ ^ 3 / 128`. Averaging
   `rightDeg μX E₀ y ^ 2 - (16 / δ) * (bad pairs in xSection E₀ y ×ˢ xSection E₀ y)` over `μY`
   and applying Cauchy–Schwarz yields a fiber `S = xSection E₀ y₀` with `μX.real S ≥ δ / 4` and
   at most `(δ / 16) * (μX.real S) ^ 2` mass of bad pairs in `S ×ˢ S`.
3. Markov's inequality removes vertices of `S` with more than `(δ / 8) * μX.real S` bad neighbors
   in `S`, leaving `X' ⊆ S` with `μX.real X' ≥ δ / 8`.
4. Since `S ⊆ X₀`, averaging over `μY` gives `Y' = {y | μX.real (S ∩ xSection E₀ y) ≥
   (δ / 4) * μX.real S}` with `μY.real Y' ≥ δ / 4`.
5. For `x ∈ X'` and `y ∈ Y'`, at least `(δ / 8) * μX.real S ≥ δ ^ 2 / 32` mass of vertices
   `x₁ ∈ S ∩ xSection E₀ y` are good neighbors of `x`, each contributing at least `δ ^ 3 / 128`
   codegree; Fubini's theorem yields `pathThreeMass μX μY E x y ≥ δ ^ 5 / 4096`.

## Main definitions

* `TauCeti.MeasureTheory.ySection`, `TauCeti.MeasureTheory.xSection`: vertical and horizontal
  sections of `E : Set (X × Y)`.
* `TauCeti.MeasureTheory.leftDeg`, `TauCeti.MeasureTheory.rightDeg`: real-valued section measures.
* `TauCeti.MeasureTheory.codegree`: common-neighbor measure of two points in `X`.
* `TauCeti.MeasureTheory.pathThreeSet`, `TauCeti.MeasureTheory.pathThreeMass`: the set and
  `(μY.prod μX).real`-mass of length-three paths `x - y₁ - x₁ - y` in `E`.

## Main results

* `TauCeti.MeasureTheory.pathThreeMass_eq_setIntegral_codegree`: Fubini formula expressing
  `pathThreeMass` as the set integral of `codegree` over `xSection E y`.
* `TauCeti.MeasureTheory.exists_subset_pathThreeMass_ge`: Gowers' paths-of-length-three lemma
  with explicit constants `δ / 8`, `δ / 4`, and `δ ^ 5 / 4096`.
* `TauCeti.MeasureTheory.exists_paths_length_three_measure` and
  `TauCeti.MeasureTheory.exists_paths_length_three_measure_rpow`: uniform absolute-constant
  statements (`c * δ ^ C`).
* `TauCeti.MeasureTheory.exists_finset_paths_length_three`: specialization to finite bipartite
  graphs (`Finset (X × Y)`).

## References

* W. T. Gowers, *A new proof of Szemerédi's theorem for arithmetic progressions of length four*,
  Geom. Funct. Anal. 8 (1998), 529–551.
* T. Tao, *Product set estimates for non-commutative groups*, Combinatorica 28 (2008), 547–594.
* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press (2006), Section 6.4.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.MeasureTheory

section Basic

variable {X Y : Type*}

/-- The vertical section `{y | (x, y) ∈ E}` of a relation `E ⊆ X × Y` at `x : X`. -/
def ySection (E : Set (X × Y)) (x : X) : Set Y := Prod.mk x ⁻¹' E

/-- The horizontal section `{x | (x, y) ∈ E}` of a relation `E ⊆ X × Y` at `y : Y`. -/
def xSection (E : Set (X × Y)) (y : Y) : Set X := (fun x ↦ (x, y)) ⁻¹' E

@[simp]
theorem mem_ySection {E : Set (X × Y)} {x : X} {y : Y} :
    y ∈ ySection E x ↔ (x, y) ∈ E := Iff.rfl

@[simp]
theorem mem_xSection {E : Set (X × Y)} {x : X} {y : Y} :
    x ∈ xSection E y ↔ (x, y) ∈ E := Iff.rfl

/-- The set of intermediate pairs `(y₁, x₁) ∈ Y × X` forming a path `x - y₁ - x₁ - y` in `E`. -/
def pathThreeSet (E : Set (X × Y)) (x : X) (y : Y) : Set (Y × X) :=
  {p : Y × X | (x, p.fst) ∈ E ∧ (p.snd, p.fst) ∈ E ∧ (p.snd, y) ∈ E}

@[simp]
theorem mem_pathThreeSet {E : Set (X × Y)} {x : X} {y : Y} {p : Y × X} :
    p ∈ pathThreeSet E x y ↔ (x, p.fst) ∈ E ∧ (p.snd, p.fst) ∈ E ∧ (p.snd, y) ∈ E := Iff.rfl

theorem pathThreeSet_mono {E₁ E₂ : Set (X × Y)} (h : E₁ ⊆ E₂) (x : X) (y : Y) :
    pathThreeSet E₁ x y ⊆ pathThreeSet E₂ x y :=
  fun _ ⟨h₁, h₂, h₃⟩ ↦ ⟨h h₁, h h₂, h h₃⟩

@[simp]
theorem pathThreeSet_univ (x : X) (y : Y) :
    pathThreeSet (Set.univ : Set (X × Y)) x y = Set.univ := by ext p; simp [pathThreeSet]

@[simp]
theorem pathThreeSet_empty (x : X) (y : Y) :
    pathThreeSet (∅ : Set (X × Y)) x y = ∅ := by ext p; simp [pathThreeSet]

end Basic

section LeftDegAndCodegree

variable {X Y : Type*} [MeasurableSpace Y] {μY : Measure Y}

/-- Real-valued left degree `μY.real {y | (x, y) ∈ E}` of a vertex `x : X`. -/
def leftDeg (μY : Measure Y) (E : Set (X × Y)) (x : X) : ℝ := μY.real (ySection E x)

/-- Real-valued codegree `μY.real {y | (x, y) ∈ E ∧ (x', y) ∈ E}` of two vertices `x, x' : X`. -/
def codegree (μY : Measure Y) (E : Set (X × Y)) (x x' : X) : ℝ :=
  μY.real (ySection E x ∩ ySection E x')

theorem leftDeg_nonneg (μY : Measure Y) (E : Set (X × Y)) (x : X) :
    0 ≤ leftDeg μY E x := measureReal_nonneg

theorem codegree_nonneg (μY : Measure Y) (E : Set (X × Y)) (x x' : X) :
    0 ≤ codegree μY E x x' := measureReal_nonneg

theorem codegree_comm (μY : Measure Y) (E : Set (X × Y)) (x x' : X) :
    codegree μY E x x' = codegree μY E x' x := by simp only [codegree, Set.inter_comm]

theorem leftDeg_le_univ [IsFiniteMeasure μY] (E : Set (X × Y)) (x : X) :
    leftDeg μY E x ≤ μY.real Set.univ := measureReal_mono (subset_univ _)

theorem codegree_le_univ [IsFiniteMeasure μY] (E : Set (X × Y)) (x x' : X) :
    codegree μY E x x' ≤ μY.real Set.univ := measureReal_mono (subset_univ _)

end LeftDegAndCodegree

section RightDeg

variable {X Y : Type*} [MeasurableSpace X] {μX : Measure X}

/-- Real-valued right degree `μX.real {x | (x, y) ∈ E}` of a vertex `y : Y`. -/
def rightDeg (μX : Measure X) (E : Set (X × Y)) (y : Y) : ℝ := μX.real (xSection E y)

theorem rightDeg_nonneg (μX : Measure X) (E : Set (X × Y)) (y : Y) :
    0 ≤ rightDeg μX E y := measureReal_nonneg

theorem rightDeg_le_univ [IsFiniteMeasure μX] (E : Set (X × Y)) (y : Y) :
    rightDeg μX E y ≤ μX.real Set.univ := measureReal_mono (subset_univ _)

end RightDeg

section MeasurableAndReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μX : Measure X} {μY : Measure Y}

theorem measurableSet_ySection {E : Set (X × Y)} (hE : MeasurableSet E) (x : X) :
    MeasurableSet (ySection E x) := hE.preimage (measurable_const.prodMk measurable_id)

theorem measurableSet_xSection {E : Set (X × Y)} (hE : MeasurableSet E) (y : Y) :
    MeasurableSet (xSection E y) := hE.preimage (measurable_id.prodMk measurable_const)

theorem measurableSet_pathThreeSet {E : Set (X × Y)} (hE : MeasurableSet E) (x : X) (y : Y) :
    MeasurableSet (pathThreeSet E x y) :=
  (hE.preimage (measurable_const.prodMk measurable_fst)).inter
    ((hE.preimage (measurable_snd.prodMk measurable_fst)).inter
      (hE.preimage (measurable_snd.prodMk measurable_const)))

/-- The `(μY.prod μX).real`-mass of length-three paths `x - y₁ - x₁ - y` in `E`. -/
def pathThreeMass (μX : Measure X) (μY : Measure Y) (E : Set (X × Y)) (x : X) (y : Y) : ℝ :=
  (μY.prod μX).real (pathThreeSet E x y)

theorem pathThreeMass_nonneg (μX : Measure X) (μY : Measure Y) (E : Set (X × Y)) (x : X) (y : Y) :
    0 ≤ pathThreeMass μX μY E x y := measureReal_nonneg

theorem pathThreeMass_mono [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {E₁ E₂ : Set (X × Y)} (h : E₁ ⊆ E₂) (x : X) (y : Y) :
    pathThreeMass μX μY E₁ x y ≤ pathThreeMass μX μY E₂ x y :=
  measureReal_mono (pathThreeSet_mono h x y)

@[simp]
theorem pathThreeMass_empty (μX : Measure X) (μY : Measure Y) (x : X) (y : Y) :
    pathThreeMass μX μY ∅ x y = 0 := by simp [pathThreeMass]

theorem pathThreeMass_univ [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] (x : X) (y : Y) :
    pathThreeMass μX μY Set.univ x y = 1 := by simp [pathThreeMass, measureReal_def]

theorem measurable_leftDeg [SFinite μY] {E : Set (X × Y)} (hE : MeasurableSet E) :
    Measurable (leftDeg μY E) :=
  ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hE)

theorem measurable_rightDeg [SFinite μX] {E : Set (X × Y)} (hE : MeasurableSet E) :
    Measurable (rightDeg μX E) :=
  ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hE)

theorem measurable_codegree [SFinite μY] {E : Set (X × Y)} (hE : MeasurableSet E) :
    Measurable (fun p : X × X ↦ codegree μY E p.fst p.snd) := by
  let S : Set ((X × X) × Y) :=
    ((fun q : (X × X) × Y ↦ (q.fst.fst, q.snd)) ⁻¹' E) ∩
      ((fun q : (X × X) × Y ↦ (q.fst.snd, q.snd)) ⁻¹' E)
  have hS : MeasurableSet S :=
    (hE.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
      (hE.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hS)

theorem measurable_codegree_right [SFinite μY] {E : Set (X × Y)} (hE : MeasurableSet E) (x : X) :
    Measurable (codegree μY E x) :=
  (measurable_codegree hE).comp (measurable_const.prodMk measurable_id)

private lemma integrable_of_nonneg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {C : ℝ} (hm : Measurable f)
    (h0 : ∀ a, 0 ≤ f a) (hC : ∀ a, f a ≤ C) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun a ↦ by rw [Real.norm_of_nonneg (h0 a)]; exact hC a)

theorem integrable_leftDeg [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) : Integrable (leftDeg μY E) μX :=
  integrable_of_nonneg_le (measurable_leftDeg hE) (leftDeg_nonneg μY E) (leftDeg_le_univ E)

theorem integrable_rightDeg [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) : Integrable (rightDeg μX E) μY :=
  integrable_of_nonneg_le (measurable_rightDeg hE) (rightDeg_nonneg μX E) (rightDeg_le_univ E)

theorem integrable_codegree [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    Integrable (fun p : X × X ↦ codegree μY E p.fst p.snd) (μX.prod μX) :=
  integrable_of_nonneg_le (measurable_codegree hE) (fun p ↦ codegree_nonneg μY E p.fst p.snd)
    (fun p ↦ codegree_le_univ E p.fst p.snd)

theorem integrable_codegree_right [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) (x : X) : Integrable (codegree μY E x) μX :=
  integrable_of_nonneg_le (measurable_codegree_right hE x) (codegree_nonneg μY E x)
    (codegree_le_univ E x)

end MeasurableAndReal

section Fubini

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μX : Measure X} {μY : Measure Y}

/-- The integral of `leftDeg` over `μX` equals the product measure `(μX.prod μY).real E`. -/
theorem integral_leftDeg_eq_measureReal_prod [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    ∫ x, leftDeg μY E x ∂μX = (μX.prod μY).real E := by
  unfold leftDeg ySection
  simp only [measureReal_def]
  rw [integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _), Measure.prod_apply hE]

/-- The integral of `rightDeg` over `μY` equals the product measure `(μX.prod μY).real E`. -/
theorem integral_rightDeg_eq_measureReal_prod [IsFiniteMeasure μX] [SFinite μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    ∫ y, rightDeg μX E y ∂μY = (μX.prod μY).real E := by
  unfold rightDeg xSection
  simp only [measureReal_def]
  rw [integral_toReal (measurable_measure_prodMk_right hE).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _), Measure.prod_apply_symm hE]

open scoped Classical in
/-- Fubini identity for `pathThreeMass` in indicator (`if ... then ... else 0`) form. -/
theorem pathThreeMass_eq_integral_ite_codegree [SFinite μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) (x : X) (y : Y) :
    pathThreeMass μX μY E x y =
      ∫ x₁, (if (x₁, y) ∈ E then codegree μY E x x₁ else 0) ∂μX := by
  rw [pathThreeMass, ← integral_rightDeg_eq_measureReal_prod (measurableSet_pathThreeSet hE x y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦ ?_)
  by_cases hxy : (x₁, y) ∈ E
  · simp only [hxy, ↓reduceIte, rightDeg, codegree]
    congr 1; ext y₁; simp [xSection, ySection, pathThreeSet, hxy]
  · simp only [hxy, ↓reduceIte, rightDeg]
    have hempty : xSection (pathThreeSet E x y) x₁ = ∅ := by
      ext y₁; simp [xSection, pathThreeSet, hxy]
    rw [hempty, measureReal_empty]

/-- Fubini identity expressing `pathThreeMass` as a set integral of `codegree` over
`xSection E y`. -/
theorem pathThreeMass_eq_setIntegral_codegree [SFinite μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) (x : X) (y : Y) :
    pathThreeMass μX μY E x y = ∫ x₁ in xSection E y, codegree μY E x x₁ ∂μX := by
  classical
  rw [pathThreeMass_eq_integral_ite_codegree hE x y,
    ← integral_indicator (measurableSet_xSection hE y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦ ?_)
  by_cases hxy : (x₁, y) ∈ E <;> simp [Set.indicator, xSection, hxy]

/-- Auxiliary triple relation `{((x, x'), y) | (x, x') ∈ B ∧ (x, y) ∈ E ∧ (x', y) ∈ E}`. -/
private def badPairTriple (E : Set (X × Y)) (B : Set (X × X)) : Set ((X × X) × Y) :=
  (Prod.fst ⁻¹' B) ∩
    (((fun q : (X × X) × Y ↦ (q.fst.fst, q.snd)) ⁻¹' E) ∩
      ((fun q : (X × X) × Y ↦ (q.fst.snd, q.snd)) ⁻¹' E))

private lemma measurableSet_badPairTriple {E : Set (X × Y)} (hE : MeasurableSet E)
    {B : Set (X × X)} (hB : MeasurableSet B) : MeasurableSet (badPairTriple E B) :=
  (hB.preimage measurable_fst).inter
    ((hE.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
      (hE.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

omit [MeasurableSpace Y] in
private lemma rightDeg_badPairTriple (E : Set (X × Y)) (B : Set (X × X)) (y : Y) :
    rightDeg (μX.prod μX) (badPairTriple E B) y =
      (μX.prod μX).real (B ∩ (xSection E y ×ˢ xSection E y)) := by
  dsimp only [rightDeg]; congr 1

/-- Integrating the `μX.prod μX`-mass of pairs in `B ∩ (xSection E y ×ˢ xSection E y)` over
`y ~ μY` equals the set integral of `codegree` over `B`. -/
theorem integral_measureReal_inter_xSection_prod_eq_setIntegral_codegree
    [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) {B : Set (X × X)} (hB : MeasurableSet B) :
    ∫ y, (μX.prod μX).real (B ∩ (xSection E y ×ˢ xSection E y)) ∂μY =
      ∫ p in B, codegree μY E p.fst p.snd ∂(μX.prod μX) := by
  have hT : MeasurableSet (badPairTriple E B) := measurableSet_badPairTriple hE hB
  have hL : ∀ p : X × X,
      leftDeg μY (badPairTriple E B) p = B.indicator (fun p ↦ codegree μY E p.fst p.snd) p :=
    fun ⟨x, x'⟩ ↦ by
      by_cases hp : (x, x') ∈ B
      · simp only [leftDeg, codegree, Set.indicator, hp, ↓reduceIte]
        congr 1; ext y; simp [badPairTriple, ySection, hp]
      · simp only [leftDeg, Set.indicator, hp, ↓reduceIte]
        have hempty : ySection (badPairTriple E B) (x, x') = ∅ := by
          ext y; simp [badPairTriple, ySection, hp]
        rw [hempty, measureReal_empty]
  simp_rw [← rightDeg_badPairTriple (μX := μX) E B]
  rw [integral_rightDeg_eq_measureReal_prod hT, ← integral_leftDeg_eq_measureReal_prod hT,
    ← integral_indicator hB]
  exact integral_congr_ae (Filter.Eventually.of_forall hL)

/-- Integrating `μX.real (S ∩ xSection E y)` over `y ~ μY` equals the set integral of `leftDeg`
over `S`. -/
theorem integral_measureReal_inter_xSection_eq_setIntegral_leftDeg
    [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) {S : Set X} (hS : MeasurableSet S) :
    ∫ y, μX.real (S ∩ xSection E y) ∂μY = ∫ x in S, leftDeg μY E x ∂μX := by
  let E' : Set (X × Y) := E ∩ (S ×ˢ Set.univ)
  have hE' : MeasurableSet E' := hE.inter (hS.prod MeasurableSet.univ)
  have hR : ∀ y, μX.real (S ∩ xSection E y) = rightDeg μX E' y := fun y ↦ by
    dsimp only [rightDeg]; congr 1; ext x; simp [E', xSection, and_comm]
  have hL : ∀ x, leftDeg μY E' x = S.indicator (leftDeg μY E) x := fun x ↦ by
    by_cases hx : x ∈ S
    · simp only [leftDeg, Set.indicator, hx, ↓reduceIte]
      congr 1; ext y; simp [E', ySection, hx]
    · simp only [leftDeg, Set.indicator, hx, ↓reduceIte]
      have hempty : ySection E' x = ∅ := by ext y; simp [E', ySection, hx]
      rw [hempty, measureReal_empty]
  simp_rw [hR]
  rw [integral_rightDeg_eq_measureReal_prod hE', ← integral_leftDeg_eq_measureReal_prod hE',
    ← integral_indicator hS]
  exact integral_congr_ae (Filter.Eventually.of_forall hL)

end Fubini

section GowersProof

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μX : Measure X} {μY : Measure Y}

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans (by simp [measureReal_def])

/-- Elementary Cauchy–Schwarz inequality `(∫ f) ^ 2 ≤ ∫ f ^ 2` on a probability space. -/
private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun a ↦ f a ^ 2) μ) :
    (∫ a, f a ∂μ) ^ 2 ≤ ∫ a, f a ^ 2 ∂μ := by
  set m : ℝ := ∫ a, f a ∂μ
  have hnonneg : 0 ≤ ∫ a, (f a ^ 2 - 2 * m * f a + m ^ 2) ∂μ :=
    integral_nonneg fun a ↦ by
      have : f a ^ 2 - 2 * m * f a + m ^ 2 = (f a - m) ^ 2 := by ring
      rw [this]; positivity
  have hsub : Integrable (fun a ↦ f a ^ 2 - 2 * m * f a) μ := hf2.sub (hf.const_mul (2 * m))
  rw [integral_add hsub (integrable_const (m ^ 2)), integral_sub hf2 (hf.const_mul (2 * m)),
    integral_const_mul, integral_const, smul_eq_mul, show μ.real Set.univ = 1 by
      simp [measureReal_def], one_mul] at hnonneg
  linarith

private lemma integrable_sq_rightDeg [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    Integrable (fun y ↦ rightDeg μX E y ^ 2) μY :=
  integrable_of_nonneg_le ((measurable_rightDeg hE).pow_const 2) (fun _ ↦ sq_nonneg _)
    (fun y ↦ pow_le_pow_left₀ (rightDeg_nonneg μX E y) (rightDeg_le_univ E y) 2)

/-- Step 1 (high-degree pruning): restrict `E` to vertices in `X` of degree at least `δ / 2`. -/
private lemma highDeg_pruning [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hEδ : δ ≤ (μX.prod μY).real E) :
    let X₀ : Set X := {x | δ / 2 ≤ leftDeg μY E x}
    let E₀ : Set (X × Y) := E ∩ (X₀ ×ˢ Set.univ)
    MeasurableSet X₀ ∧ MeasurableSet E₀ ∧ δ / 2 ≤ (μX.prod μY).real E₀ ∧
      (∀ x ∈ X₀, δ / 2 ≤ leftDeg μY E₀ x) ∧ ∀ y, xSection E₀ y ⊆ X₀ := by
  intro X₀ E₀
  have hX₀ : MeasurableSet X₀ := measurableSet_Ici.preimage (measurable_leftDeg hE)
  have hE₀ : MeasurableSet E₀ := hE.inter (hX₀.prod MeasurableSet.univ)
  have hsplit : ∫ x, leftDeg μY E x ∂μX =
      (∫ x in X₀, leftDeg μY E x ∂μX) + ∫ x in X₀ᶜ, leftDeg μY E x ∂μX :=
    (integral_add_compl hX₀ (integrable_leftDeg hE)).symm
  have hlow : ∫ x in X₀ᶜ, leftDeg μY E x ∂μX ≤ δ / 2 := by
    calc ∫ x in X₀ᶜ, leftDeg μY E x ∂μX
        ≤ ∫ _ in X₀ᶜ, (δ / 2) ∂μX :=
          setIntegral_mono_on (integrable_leftDeg hE).integrableOn
            (integrable_const (δ / 2)).integrableOn hX₀.compl fun _ hx ↦ le_of_not_ge hx
      _ = μX.real X₀ᶜ * (δ / 2) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (δ / 2) := mul_le_mul_of_nonneg_right (measureReal_le_one_of_prob _) (by positivity)
      _ = δ / 2 := one_mul _
  have hhigh : ∫ x in X₀, leftDeg μY E x ∂μX = (μX.prod μY).real E₀ := by
    rw [← integral_measureReal_inter_xSection_eq_setIntegral_leftDeg hE hX₀,
      ← integral_rightDeg_eq_measureReal_prod hE₀]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [rightDeg]; congr 1; ext x; simp [E₀, xSection, and_comm]
  have hmass : δ / 2 ≤ (μX.prod μY).real E₀ := by
    rw [← integral_leftDeg_eq_measureReal_prod hE, hsplit, hhigh] at hEδ
    linarith
  refine ⟨hX₀, hE₀, hmass, fun x hx ↦ ?_, fun y x hx ↦ hx.right.left⟩
  have hsec : ySection E₀ x = ySection E x := by ext y; simp [E₀, ySection, hx]
  simpa [leftDeg, hsec, X₀] using hx

/-- Expected bad-pair mass inside `xSection E₀ y ×ˢ xSection E₀ y` over `y ~ μY`. -/
private lemma integral_badPair_fiber_le [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {E₀ : Set (X × Y)} (hE₀ : MeasurableSet E₀) {ε : ℝ} (hε : 0 ≤ ε) :
    let B : Set (X × X) := {p : X × X | codegree μY E₀ p.fst p.snd < ε}
    ∫ y, (μX.prod μX).real (B ∩ (xSection E₀ y ×ˢ xSection E₀ y)) ∂μY ≤ ε := by
  intro B
  have hB : MeasurableSet B := measurableSet_Iio.preimage (measurable_codegree hE₀)
  rw [integral_measureReal_inter_xSection_prod_eq_setIntegral_codegree hE₀ hB]
  calc ∫ p in B, codegree μY E₀ p.fst p.snd ∂(μX.prod μX)
      ≤ ∫ _ in B, ε ∂(μX.prod μX) :=
        setIntegral_mono_on (integrable_codegree hE₀).integrableOn
          (integrable_const ε).integrableOn hB fun _ hp ↦ le_of_lt hp
    _ = (μX.prod μX).real B * ε := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (measureReal_le_one_of_prob _) hε
    _ = ε := one_mul _

/-- Step 2 (dependent random choice): find `y₀ : Y` whose fiber `xSection E₀ y₀` has measure at
least `δ / 4` and at most `(δ / 16) * (μX.real (xSection E₀ y₀)) ^ 2` mass of bad pairs. -/
private lemma exists_dense_fiber_few_bad_pairs
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {E₀ : Set (X × Y)} (hE₀ : MeasurableSet E₀) {δ : ℝ} (hδ : 0 < δ)
    (hE₀δ : δ / 2 ≤ (μX.prod μY).real E₀) :
    let B : Set (X × X) := {p : X × X | codegree μY E₀ p.fst p.snd < δ ^ 3 / 128}
    ∃ y₀ : Y, δ / 4 ≤ μX.real (xSection E₀ y₀) ∧
      (μX.prod μX).real (B ∩ (xSection E₀ y₀ ×ˢ xSection E₀ y₀)) ≤
        (δ / 16) * (μX.real (xSection E₀ y₀)) ^ 2 := by
  intro B
  have hB : MeasurableSet B := measurableSet_Iio.preimage (measurable_codegree hE₀)
  set d : Y → ℝ := rightDeg μX E₀
  set b : Y → ℝ := fun y ↦ (μX.prod μX).real (B ∩ (xSection E₀ y ×ˢ xSection E₀ y))
  have hd2_int : Integrable (fun y ↦ d y ^ 2) μY := integrable_sq_rightDeg hE₀
  have hb_int : Integrable b μY := by
    have hEq : b = rightDeg (μX.prod μX) (badPairTriple E₀ B) :=
      funext fun y ↦ (rightDeg_badPairTriple E₀ B y).symm
    rw [hEq]; exact integrable_rightDeg (measurableSet_badPairTriple hE₀ hB)
  have havg_d2 : (δ / 2) ^ 2 ≤ ∫ y, d y ^ 2 ∂μY := by
    have hmean : δ / 2 ≤ ∫ y, d y ∂μY := by rwa [integral_rightDeg_eq_measureReal_prod hE₀]
    exact (pow_le_pow_left₀ (by positivity) hmean 2).trans
      (sq_integral_le_integral_sq (integrable_rightDeg hE₀) hd2_int)
  have havg_b : ∫ y, b y ∂μY ≤ δ ^ 3 / 128 := integral_badPair_fiber_le hE₀ (by positivity)
  have hcomb : δ ^ 2 / 8 ≤ ∫ y, (d y ^ 2 - (16 / δ) * b y) ∂μY := by
    rw [integral_sub hd2_int (hb_int.const_mul (16 / δ)), integral_const_mul]
    have hmul : (16 / δ) * ∫ y, b y ∂μY ≤ δ ^ 2 / 8 :=
      (mul_le_mul_of_nonneg_left havg_b (by positivity)).trans (by field_simp; ring_nf; rfl)
    linarith
  have hex : ∃ y₀ : Y, δ ^ 2 / 16 ≤ d y₀ ^ 2 - (16 / δ) * b y₀ := by
    by_contra h
    push Not at h
    have hle : ∫ y, (d y ^ 2 - (16 / δ) * b y) ∂μY ≤ δ ^ 2 / 16 :=
      (integral_mono (hd2_int.sub (hb_int.const_mul (16 / δ))) (integrable_const _)
        fun y ↦ le_of_lt (h y)).trans (by simp [measureReal_def])
    linarith [sq_pos_of_pos hδ]
  obtain ⟨y₀, hy₀⟩ := hex
  refine ⟨y₀, ?_, ?_⟩
  · change δ / 4 ≤ d y₀
    have hbn : 0 ≤ (16 / δ) * b y₀ := mul_nonneg (by positivity) measureReal_nonneg
    have hd_nn : 0 ≤ d y₀ := rightDeg_nonneg μX E₀ y₀
    nlinarith
  · have hpos : (16 / δ) * b y₀ ≤ d y₀ ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hpos (show 0 ≤ δ / 16 by positivity)
    have hsimp : (δ / 16) * ((16 / δ) * b y₀) = b y₀ := by field_simp
    rwa [hsimp] at hmul

/-- Step 3 (Markov pruning on `S`): discard vertices in `S` with more than `(δ / 8) * μX.real S`
bad neighbors in `S`, preserving at least half the mass of `S`. -/
private lemma exists_good_left_subset [IsProbabilityMeasure μX]
    {S : Set X} (hS : MeasurableSet S) {B : Set (X × X)} (hB : MeasurableSet B)
    {δ : ℝ} (hδ : 0 < δ) (hs : δ / 4 ≤ μX.real S)
    (hbad : (μX.prod μX).real (B ∩ (S ×ˢ S)) ≤ (δ / 16) * (μX.real S) ^ 2) :
    ∃ X' ⊆ S, MeasurableSet X' ∧ δ / 8 ≤ μX.real X' ∧
      ∀ x ∈ X', μX.real {x₁ ∈ S | (x, x₁) ∈ B} ≤ (δ / 8) * μX.real S := by
  set E_bad : Set (X × X) := B ∩ (S ×ˢ S)
  have hE_bad : MeasurableSet E_bad := hB.inter (hS.prod hS)
  set f : X → ℝ := leftDeg μX E_bad
  set X' : Set X := S ∩ {x | f x ≤ (δ / 8) * μX.real S}
  have hX' : MeasurableSet X' := hS.inter (measurableSet_Iic.preimage (measurable_leftDeg hE_bad))
  have hX'S : X' ⊆ S := inter_subset_left
  have hs_pos : 0 < μX.real S := by linarith
  have hmarkov : ((δ / 8) * μX.real S) * μX.real (S \ X') ≤ (δ / 16) * (μX.real S) ^ 2 := by
    calc ((δ / 8) * μX.real S) * μX.real (S \ X')
        = ∫ _ in S \ X', ((δ / 8) * μX.real S) ∂μX := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in S \ X', f x ∂μX :=
          setIntegral_mono_on (integrable_const _).integrableOn
            (integrable_leftDeg hE_bad).integrableOn (hS.diff hX')
            fun _ hx ↦ le_of_not_ge fun hle ↦ hx.right ⟨hx.left, hle⟩
      _ ≤ ∫ x, f x ∂μX :=
          setIntegral_le_integral (integrable_leftDeg hE_bad)
            (Filter.Eventually.of_forall fun x ↦ leftDeg_nonneg μX E_bad x)
      _ = (μX.prod μX).real E_bad := integral_leftDeg_eq_measureReal_prod hE_bad
      _ ≤ (δ / 16) * (μX.real S) ^ 2 := hbad
  have hdiff : μX.real (S \ X') ≤ μX.real S / 2 := by
    have hfac : 0 < (δ / 8) * μX.real S := by positivity
    nlinarith
  have hsdiff : μX.real (S \ X') = μX.real S - μX.real X' := measureReal_sdiff hX'S hX'
  refine ⟨X', hX'S, hX', by linarith, fun x hx ↦ ?_⟩
  have hsec : ySection E_bad x = {x₁ ∈ S | (x, x₁) ∈ B} := by
    ext x₁; simp [E_bad, ySection, hx.left, and_comm]
  simpa [f, leftDeg, hsec] using hx.right

/-- Step 4 (choosing `Y'`): since every `x ∈ S` has degree at least `δ / 2`, the set of vertices
`y : Y` with at least `(δ / 4) * μX.real S` neighbors in `S` has `μY`-measure at least `δ / 4`. -/
private lemma exists_good_right_subset [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {E₀ : Set (X × Y)} (hE₀ : MeasurableSet E₀) {S : Set X} (hS : MeasurableSet S)
    {δ : ℝ} (hδ : 0 < δ) (hs : 0 < μX.real S) (hdeg : ∀ x ∈ S, δ / 2 ≤ leftDeg μY E₀ x) :
    ∃ Y' : Set Y, MeasurableSet Y' ∧ δ / 4 ≤ μY.real Y' ∧
      ∀ y ∈ Y', (δ / 4) * μX.real S ≤ μX.real (S ∩ xSection E₀ y) := by
  let E' : Set (X × Y) := E₀ ∩ (S ×ˢ Set.univ)
  have hE' : MeasurableSet E' := hE₀.inter (hS.prod MeasurableSet.univ)
  set g : Y → ℝ := fun y ↦ μX.real (S ∩ xSection E₀ y)
  have hg_eq : g = rightDeg μX E' := funext fun y ↦ by
    dsimp only [g, rightDeg]; congr 1; ext x; simp [E', xSection, and_comm]
  have hg_int : Integrable g μY := by rw [hg_eq]; exact integrable_rightDeg hE'
  have hg_meas : Measurable g := by rw [hg_eq]; exact measurable_rightDeg hE'
  set Y' : Set Y := {y | (δ / 4) * μX.real S ≤ g y}
  have hY' : MeasurableSet Y' := measurableSet_Ici.preimage hg_meas
  have havg : (δ / 2) * μX.real S ≤ ∫ y, g y ∂μY := by
    rw [integral_measureReal_inter_xSection_eq_setIntegral_leftDeg hE₀ hS]
    calc (δ / 2) * μX.real S = ∫ _ in S, (δ / 2) ∂μX := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in S, leftDeg μY E₀ x ∂μX :=
          setIntegral_mono_on (integrable_const _).integrableOn
            (integrable_leftDeg hE₀).integrableOn hS hdeg
  have hhi : ∫ y in Y', g y ∂μY ≤ μY.real Y' * μX.real S := by
    calc ∫ y in Y', g y ∂μY ≤ ∫ _ in Y', μX.real S ∂μY :=
          setIntegral_mono_on hg_int.integrableOn (integrable_const _).integrableOn hY'
            fun _ _ ↦ measureReal_mono inter_subset_left
      _ = μY.real Y' * μX.real S := by rw [setIntegral_const, smul_eq_mul]
  have hlo : ∫ y in Y'ᶜ, g y ∂μY ≤ (δ / 4) * μX.real S := by
    calc ∫ y in Y'ᶜ, g y ∂μY ≤ ∫ _ in Y'ᶜ, ((δ / 4) * μX.real S) ∂μY :=
          setIntegral_mono_on hg_int.integrableOn (integrable_const _).integrableOn hY'.compl
            fun _ hy ↦ le_of_not_ge hy
      _ = μY.real Y'ᶜ * ((δ / 4) * μX.real S) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * ((δ / 4) * μX.real S) :=
          mul_le_mul_of_nonneg_right (measureReal_le_one_of_prob _) (by positivity)
      _ = (δ / 4) * μX.real S := one_mul _
  have hsplit := integral_add_compl hY' hg_int
  refine ⟨Y', hY', ?_, fun _ hy ↦ hy⟩
  nlinarith

/-- Step 5 (combining `x ∈ X'` and `y ∈ Y'`): bound `pathThreeMass μX μY E₀ x y` from below
using the Fubini identity and the measure of good intermediate vertices `x₁`. -/
private lemma pathThreeMass_lower_bound [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {E₀ : Set (X × Y)} (hE₀ : MeasurableSet E₀) {S : Set X} (hS : MeasurableSet S)
    {δ : ℝ} (hδ : 0 < δ) (hs : δ / 4 ≤ μX.real S) {x : X} {y : Y}
    (hx : μX.real {x₁ ∈ S | codegree μY E₀ x x₁ < δ ^ 3 / 128} ≤ (δ / 8) * μX.real S)
    (hy : (δ / 4) * μX.real S ≤ μX.real (S ∩ xSection E₀ y)) :
    δ ^ 5 / 4096 ≤ pathThreeMass μX μY E₀ x y := by
  set Badx : Set X := {x₁ ∈ S | codegree μY E₀ x x₁ < δ ^ 3 / 128}
  set G : Set X := (S ∩ xSection E₀ y) \ Badx
  have hBadx : MeasurableSet Badx :=
    hS.inter (measurableSet_Iio.preimage (measurable_codegree_right hE₀ x))
  have hG : MeasurableSet G := (hS.inter (measurableSet_xSection hE₀ y)).diff hBadx
  have hG_sub : G ⊆ xSection E₀ y := sdiff_subset.trans inter_subset_right
  have hG_meas : δ ^ 2 / 32 ≤ μX.real G := by
    have hle : μX.real (S ∩ xSection E₀ y) ≤ μX.real G + μX.real Badx :=
      (measureReal_mono (subset_sdiff_union _ _)).trans (measureReal_union_le G Badx)
    nlinarith
  rw [pathThreeMass_eq_setIntegral_codegree hE₀ x y]
  calc δ ^ 5 / 4096
      = (δ ^ 3 / 128) * (δ ^ 2 / 32) := by ring
    _ ≤ (δ ^ 3 / 128) * μX.real G := by gcongr
    _ = ∫ _ in G, (δ ^ 3 / 128) ∂μX := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x₁ in G, codegree μY E₀ x x₁ ∂μX :=
        setIntegral_mono_on (integrable_const _).integrableOn
          (integrable_codegree_right hE₀ x).integrableOn hG
          fun _ hx₁ ↦ le_of_not_gt fun hlt ↦ hx₁.right ⟨hx₁.left.left, hlt⟩
    _ ≤ ∫ x₁ in xSection E₀ y, codegree μY E₀ x x₁ ∂μX :=
        setIntegral_mono_set (integrable_codegree_right hE₀ x).integrableOn
          (Filter.Eventually.of_forall fun x₁ ↦ codegree_nonneg μY E₀ x x₁)
          (Filter.Eventually.of_forall hG_sub)

end GowersProof

section MainTheorems

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μX : Measure X} {μY : Measure Y}

/-- **Gowers' paths-of-length-three lemma (explicit constants).** Let `(X, μX)` and `(Y, μY)` be
probability spaces and `E ⊆ X × Y` a measurable set with `δ ≤ (μX.prod μY).real E`. Then
there exist measurable subsets `X' ⊆ X` and `Y' ⊆ Y` with `μX.real X' ≥ δ / 8` and
`μY.real Y' ≥ δ / 4` such that every `x ∈ X'` and `y ∈ Y'` are joined by at least `δ ^ 5 / 4096`
`(μY.prod μX).real`-mass of length-three paths `x - y₁ - x₁ - y` in `E`. -/
theorem exists_subset_pathThreeMass_ge
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) {δ : ℝ} (hEδ : δ ≤ (μX.prod μY).real E) :
    ∃ X' : Set X, ∃ Y' : Set Y,
      MeasurableSet X' ∧ MeasurableSet Y' ∧
      δ / 8 ≤ μX.real X' ∧ δ / 4 ≤ μY.real Y' ∧
      ∀ x ∈ X', ∀ y ∈ Y', δ ^ 5 / 4096 ≤ pathThreeMass μX μY E x y := by
  rcases le_or_gt δ 0 with hδ0 | hδ_pos
  · exact ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty,
      by simp; linarith, by simp; linarith, fun _ hx ↦ hx.elim⟩
  obtain ⟨_, hE₀, hE₀δ, hdegX₀, hsec_sub⟩ := highDeg_pruning hE hδ_pos.le hEδ
  set X₀ : Set X := {x | δ / 2 ≤ leftDeg μY E x}
  set E₀ : Set (X × Y) := E ∩ (X₀ ×ˢ Set.univ)
  set B : Set (X × X) := {p : X × X | codegree μY E₀ p.fst p.snd < δ ^ 3 / 128}
  have hB : MeasurableSet B := measurableSet_Iio.preimage (measurable_codegree hE₀)
  obtain ⟨y₀, hs, hbad⟩ := exists_dense_fiber_few_bad_pairs hE₀ hδ_pos hE₀δ
  set S : Set X := xSection E₀ y₀
  have hS : MeasurableSet S := measurableSet_xSection hE₀ y₀
  obtain ⟨X', _, hX', hX'm, hx_good⟩ := exists_good_left_subset hS hB hδ_pos hs hbad
  have hs_pos : 0 < μX.real S := by linarith
  have hdegS : ∀ x ∈ S, δ / 2 ≤ leftDeg μY E₀ x := fun x hx ↦ hdegX₀ x (hsec_sub y₀ hx)
  obtain ⟨Y', hY', hY'm, hy_good⟩ := exists_good_right_subset hE₀ hS hδ_pos hs_pos hdegS
  refine ⟨X', Y', hX', hY', hX'm, hY'm, fun x hx y hy ↦ ?_⟩
  exact (pathThreeMass_lower_bound hE₀ hS hδ_pos hs (hx_good x hx) (hy_good y hy)).trans
    (pathThreeMass_mono inter_subset_left x y)

/-- **Gowers' paths-of-length-three lemma (uniform polynomial constants).** There exist absolute
constants `c > 0` and `C : ℕ` (`C > 0`) such that for any probability spaces `(X, μX)`, `(Y, μY)`
and measurable `E ⊆ X × Y` with `δ ≤ (μX.prod μY).real E`, there exist measurable `X' ⊆ X`
and `Y' ⊆ Y` with `μX.real X' ≥ c * δ ^ C`, `μY.real Y' ≥ c * δ ^ C`, and
`pathThreeMass μX μY E x y ≥ c * δ ^ C` for all `x ∈ X'`, `y ∈ Y'`. -/
theorem exists_paths_length_three_measure :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℕ, 0 < C ∧
      ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
        (μX : Measure X) (μY : Measure Y)
        [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
        {E : Set (X × Y)} (_ : MeasurableSet E) {δ : ℝ},
        δ ≤ (μX.prod μY).real E →
        ∃ X' : Set X, ∃ Y' : Set Y,
          MeasurableSet X' ∧ MeasurableSet Y' ∧
          c * δ ^ C ≤ μX.real X' ∧ c * δ ^ C ≤ μY.real Y' ∧
          ∀ x ∈ X', ∀ y ∈ Y', c * δ ^ C ≤ pathThreeMass μX μY E x y := by
  refine ⟨1 / 4096, by positivity, 5, by decide, ?_⟩
  intro X Y _ _ μX μY _ _ E hE δ hEδ
  rcases le_or_gt δ 0 with hδ0 | hδ_pos
  · have h5 : δ ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hδ0
    exact ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty,
      by simp; linarith, by simp; linarith, fun _ hx ↦ hx.elim⟩
  obtain ⟨X', Y', hX', hY', hX'm, hY'm, hpath⟩ := exists_subset_pathThreeMass_ge hE hEδ
  have hδ1 : δ ≤ 1 := hEδ.trans (measureReal_le_one_of_prob E)
  have hpow : δ ^ 5 ≤ δ := by
    have h4 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ_pos.le hδ1
    nlinarith [pow_succ δ 4]
  refine ⟨X', Y', hX', hY', by linarith, by linarith, fun x hx y hy ↦ ?_⟩
  have := hpath x hx y hy
  linarith

/-- Real-exponent (`Real.rpow`) form of `exists_paths_length_three_measure`. -/
theorem exists_paths_length_three_measure_rpow :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
        (μX : Measure X) (μY : Measure Y)
        [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
        {E : Set (X × Y)} (_ : MeasurableSet E) {δ : ℝ},
        δ ≤ (μX.prod μY).real E →
        ∃ X' : Set X, ∃ Y' : Set Y,
          MeasurableSet X' ∧ MeasurableSet Y' ∧
          c * δ ^ C ≤ μX.real X' ∧ c * δ ^ C ≤ μY.real Y' ∧
          ∀ x ∈ X', ∀ y ∈ Y', c * δ ^ C ≤ pathThreeMass μX μY E x y := by
  obtain ⟨c, hc, C, hC, h⟩ := exists_paths_length_three_measure
  refine ⟨c, hc, (C : ℝ), Nat.cast_pos.mpr hC, ?_⟩
  intro X Y _ _ μX μY _ _ E hE δ hEδ
  simpa only [Real.rpow_natCast] using h μX μY hE hEδ

end MainTheorems

section FiniteSpecialization

/-- Product of normalized counting probability measures on finite types computes normalized
cardinality. -/
private lemma smul_count_prod_real {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] (F : Finset (α × β)) :
    let μα : Measure α := (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count
    let μβ : Measure β := (Fintype.card β : ℝ≥0∞)⁻¹ • Measure.count
    (μα.prod μβ).real (F : Set (α × β)) =
      (F.card : ℝ) / ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by
  classical
  intro μα μβ
  have hF : MeasurableSet (F : Set (α × β)) := MeasurableSet.of_discrete
  have hprod : (μα.prod μβ) (F : Set (α × β)) =
      ((Fintype.card α : ℝ≥0∞)⁻¹ * (Fintype.card β : ℝ≥0∞)⁻¹) * (F.card : ℝ≥0∞) := by
    rw [Measure.prod_apply hF, lintegral_smul_measure, lintegral_count, tsum_fintype]
    have hsec : ∀ a : α, μβ (Prod.mk a ⁻¹' (F : Set (α × β))) =
        (Fintype.card β : ℝ≥0∞)⁻¹ * ((F.filter (fun p ↦ p.fst = a)).card : ℝ≥0∞) := fun a ↦ by
      have hset : Prod.mk a ⁻¹' (F : Set (α × β)) =
          ((F.filter (fun p ↦ p.fst = a)).image Prod.snd : Finset β) := by ext b; simp
      rw [smul_apply, smul_eq_mul, hset, Measure.count_apply_finset]
      congr 1
      have hinj : Set.InjOn Prod.snd (F.filter (fun p ↦ p.fst = a) : Set (α × β)) := by
        intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.right.trans hp₂.right.symm) h
      rw [Finset.card_image_of_injOn hinj]
    have hcard : ∑ a : α, (F.filter (fun p ↦ p.fst = a)).card = F.card := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter F (Finset.univ : Finset α) Prod.fst
    simp_rw [hsec, ← Finset.mul_sum, ← Nat.cast_sum, hcard]
    rw [smul_eq_mul, ← mul_assoc]
  rw [measureReal_def, hprod, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  ring

private lemma isProbabilityMeasure_smul_count {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (((Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count) : Measure α) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

private lemma smul_count_real_finset {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (A : Finset α) :
    (((Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count) : Measure α).real (A : Set α) =
      (A.card : ℝ) / (Fintype.card α : ℝ) := by
  rw [measureReal_def, smul_apply, smul_eq_mul, Measure.count_apply_finset,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  ring

/-- **Gowers' paths-of-length-three lemma for finite bipartite graphs.** Let `E : Finset (X × Y)`
be a bipartite graph on nonempty finite vertex sets `X` and `Y` with at least `δ * |X| * |Y|`
edges. Then there exist `X' : Finset X` and `Y' : Finset Y` with `|X'| ≥ (δ / 8) * |X|` and
`|Y'| ≥ (δ / 4) * |Y|` such that every `x ∈ X'` and `y ∈ Y'` are joined by at least
`(δ ^ 5 / 4096) * |Y| * |X|` length-three paths `(y₁, x₁)` in `E`. -/
theorem exists_finset_paths_length_three {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (E : Finset (X × Y)) {δ : ℝ}
    (hE : δ * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ E.card) :
    ∃ X' : Finset X, ∃ Y' : Finset Y,
      (δ / 8) * (Fintype.card X : ℝ) ≤ X'.card ∧
      (δ / 4) * (Fintype.card Y : ℝ) ≤ Y'.card ∧
      ∀ x ∈ X', ∀ y ∈ Y',
        (δ ^ 5 / 4096) * (Fintype.card Y : ℝ) * (Fintype.card X : ℝ) ≤
          ((Finset.univ : Finset (Y × X)).filter
            (fun p ↦ (x, p.fst) ∈ E ∧ (p.snd, p.fst) ∈ E ∧ (p.snd, y) ∈ E)).card := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace Y := ⊤
  let μX : Measure X := (Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count
  let μY : Measure Y := (Fintype.card Y : ℝ≥0∞)⁻¹ • Measure.count
  have : IsProbabilityMeasure μX := isProbabilityMeasure_smul_count
  have : IsProbabilityMeasure μY := isProbabilityMeasure_smul_count
  have hcardX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hcardY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hEδ : δ ≤ (μX.prod μY).real (E : Set (X × Y)) := by
    rw [smul_count_prod_real E, le_div_iff₀ (mul_pos hcardX hcardY)]; linarith
  obtain ⟨X's, Y's, _, _, hX'm, hY'm, hpath⟩ :=
    exists_subset_pathThreeMass_ge (μX := μX) (μY := μY) MeasurableSet.of_discrete hEδ
  classical
  let X' : Finset X := X's.toFinite.toFinset
  let Y' : Finset Y := Y's.toFinite.toFinset
  have hX'coe : (X' : Set X) = X's := Set.Finite.coe_toFinset _
  have hY'coe : (Y' : Set Y) = Y's := Set.Finite.coe_toFinset _
  refine ⟨X', Y', ?_, ?_, fun x hx y hy ↦ ?_⟩
  · rw [← hX'coe, smul_count_real_finset X', le_div_iff₀ hcardX] at hX'm; exact hX'm
  · rw [← hY'coe, smul_count_real_finset Y', le_div_iff₀ hcardY] at hY'm; exact hY'm
  · set P : Finset (Y × X) := (Finset.univ : Finset (Y × X)).filter
      (fun p ↦ (x, p.fst) ∈ E ∧ (p.snd, p.fst) ∈ E ∧ (p.snd, y) ∈ E)
    have hPcoe : (P : Set (Y × X)) = pathThreeSet (E : Set (X × Y)) x y := by
      ext p; simp [P, pathThreeSet]
    have hp := hpath x (by rwa [← hX'coe]) y (by rwa [← hY'coe])
    rw [pathThreeMass, ← hPcoe, smul_count_prod_real P, le_div_iff₀ (mul_pos hcardY hcardX)] at hp
    linarith

end FiniteSpecialization

section Examples

/-- Full bipartite graph (`E = Set.univ`, `δ = 1`): every pair `(x, y)` has path mass `1`. -/
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (x : X) (y : Y) :
    pathThreeMass μX μY Set.univ x y = 1 := pathThreeMass_univ x y

/-- **Necessity of passing to proper subsets `X' ⊆ X`, `Y' ⊆ Y`.** On `Bool × Bool` with uniform
product probability measure, the diagonal `E = {(false, false), (true, true)}` has density `1 / 2`,
yet `(true, false)` has zero length-three path mass, so `X' = univ, Y' = univ` fails for every
`c > 0`. -/
example :
    letI : MeasurableSpace Bool := ⊤
    let μB : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let E : Set (Bool × Bool) := {(false, false), (true, true)}
    (μB.prod μB).real E = 1 / 2 ∧
      ∀ c : ℝ, 0 < c → ¬ ∀ x ∈ (Set.univ : Set Bool), ∀ y ∈ (Set.univ : Set Bool),
        c ≤ pathThreeMass μB μB E x y := by
  let : MeasurableSpace Bool := ⊤
  let F : Finset (Bool × Bool) := {(false, false), (true, true)}
  have hFcoe : (F : Set (Bool × Bool)) = {(false, false), (true, true)} := by ext p; simp [F]
  refine ⟨?_, fun c hc hall ↦ ?_⟩
  · have h := smul_count_prod_real F
    simp only [Fintype.card_bool, Nat.cast_ofNat, hFcoe] at h
    rw [h]; norm_num [F]
  · have hzero :
        pathThreeSet ({(false, false), (true, true)} : Set (Bool × Bool)) true false = ∅ := by
      ext ⟨y₁, x₁⟩; cases y₁ <;> cases x₁ <;> simp [pathThreeSet]
    have := hall true (mem_univ _) false (mem_univ _)
    rw [pathThreeMass, hzero, measureReal_empty] at this
    linarith

/-- **Necessity of the density lower bound `δ ≤ (μX.prod μY).real E`.** For `E = ∅` and any
`δ > 0`, no subsets `X', Y'` satisfy the conclusion of `exists_subset_pathThreeMass_ge`. -/
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ X' : Set X, ∃ Y' : Set Y,
        δ / 8 ≤ μX.real X' ∧ δ / 4 ≤ μY.real Y' ∧
        ∀ x ∈ X', ∀ y ∈ Y', δ ^ 5 / 4096 ≤ pathThreeMass μX μY ∅ x y := by
  rintro ⟨X', Y', hX', hY', hpath⟩
  obtain ⟨x, hx⟩ : X'.Nonempty := nonempty_of_measureReal_ne_zero (by linarith)
  obtain ⟨y, hy⟩ : Y'.Nonempty := nonempty_of_measureReal_ne_zero (by linarith)
  have := hpath x hx y hy
  rw [pathThreeMass_empty] at this
  linarith [show (0 : ℝ) < δ ^ 5 / 4096 by positivity]

/-- **Necessity of `IsProbabilityMeasure`.** Scaling Dirac measures on `Unit` by `16` violates
`δ / 8 ≤ μX.real X'` at `δ = 256` and `E = Set.univ`. -/
example :
    let μ : Measure Unit := (16 : ℝ≥0∞) • Measure.dirac ()
    (256 : ℝ) ≤ (μ.prod μ).real Set.univ ∧ ¬ ∃ X' : Set Unit, (256 : ℝ) / 8 ≤ μ.real X' := by
  let μ : Measure Unit := (16 : ℝ≥0∞) • Measure.dirac ()
  refine ⟨?_, ?_⟩
  · have hprod : (μ.prod μ) Set.univ = 256 := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]; simp [μ]; norm_num
    rw [measureReal_def, hprod]; norm_num
  · rintro ⟨X', hX'⟩
    have hle : μ.real X' ≤ 16 :=
      (measureReal_mono (subset_univ _) (by simp [μ])).trans (by simp [μ, measureReal_def])
    linarith

/-- **Necessity of `MeasurableSet E`.** On `(Bool, ⊥)` with `μ = Measure.dirac false`, the
non-measurable singleton `E = {(false, true)}` has outer product measure `1`, yet the only
measurable subsets of positive measure are `Set.univ`, where `pathThreeMass` vanishes at
`(true, false)`. -/
example :
    letI : MeasurableSpace Bool := ⊥
    let μ : Measure Bool := Measure.dirac false
    let E : Set (Bool × Bool) := {(false, true)}
    IsProbabilityMeasure μ ∧ (1 : ℝ) ≤ (μ.prod μ).real E ∧
      ¬ ∃ X' : Set Bool, ∃ Y' : Set Bool,
          MeasurableSet X' ∧ MeasurableSet Y' ∧
          (1 : ℝ) / 8 ≤ μ.real X' ∧ (1 : ℝ) / 4 ≤ μ.real Y' ∧
          ∀ x ∈ X', ∀ y ∈ Y', (1 : ℝ) ^ 5 / 4096 ≤ pathThreeMass μ μ E x y := by
  let : MeasurableSpace Bool := ⊥
  let μ : Measure Bool := Measure.dirac false
  let E : Set (Bool × Bool) := {(false, true)}
  have hprod_bot : (inferInstance : MeasurableSpace (Bool × Bool)) = ⊥ := by
    change MeasurableSpace.prod ⊥ ⊥ = ⊥; simp [MeasurableSpace.prod]
  have hE1 : (μ.prod μ) E = 1 := by
    have hm : MeasurableSet[⊥] (toMeasurable (μ.prod μ) E) := by
      rw [← hprod_bot]; exact measurableSet_toMeasurable (μ.prod μ) E
    rcases MeasurableSpace.measurableSet_bot_iff.mp hm with hbot | huniv
    · exfalso; exact Set.notMem_empty (false, true) (hbot ▸ subset_toMeasurable (μ.prod μ) E rfl)
    · rw [← measure_toMeasurable E, huniv, measure_univ]
  refine ⟨Measure.dirac.isProbabilityMeasure, by rw [measureReal_def, hE1]; simp, ?_⟩
  rintro ⟨X', Y', hX', hY', hX'm, hY'm, hpath⟩
  have hX_univ : X' = Set.univ :=
    (MeasurableSpace.measurableSet_bot_iff.mp hX').resolve_left fun h ↦ by
      subst h; simp at hX'm; linarith
  have hY_univ : Y' = Set.univ :=
    (MeasurableSpace.measurableSet_bot_iff.mp hY').resolve_left fun h ↦ by
      subst h; simp at hY'm; linarith
  have hzero : pathThreeSet E true false = ∅ := by ext ⟨y₁, x₁⟩; simp [E, pathThreeSet]
  have hp := hpath true (by simp [hX_univ]) false (by simp [hY_univ])
  rw [pathThreeMass, hzero, measureReal_empty] at hp; norm_num at hp

/-- **Necessity of `[Nonempty X]` in `exists_finset_paths_length_three`.** For `X = Empty`,
`Y = Unit`, `E = ∅`, and `δ = 10`, the edge bound holds vacuously (`10 * 0 * 1 ≤ 0`), yet no
`Y' : Finset Unit` has cardinality at least `(10 / 4) * 1`. -/
example :
    (10 : ℝ) * (Fintype.card Empty : ℝ) * (Fintype.card Unit : ℝ) ≤
        ((∅ : Finset (Empty × Unit)).card : ℝ) ∧
      ¬ ∃ Y' : Finset Unit, (10 / 4 : ℝ) * (Fintype.card Unit : ℝ) ≤ Y'.card := by
  refine ⟨by simp, fun ⟨Y', hY'⟩ ↦ ?_⟩
  have hle : (Y'.card : ℝ) ≤ 1 := by exact_mod_cast Y'.card_le_univ
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hY'
  linarith

end Examples

end TauCeti.MeasureTheory
