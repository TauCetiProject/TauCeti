/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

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
   and applying Cauchy–Schwarz and the first-moment method yields a fiber `S = xSection E₀ y₀`
   with `μX.real S ≥ δ / 4` and at most `(δ / 16) * (μX.real S) ^ 2` mass of bad pairs in `S ×ˢ S`.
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
* `TauCeti.MeasureTheory.exists_paths_length_three_measure`: uniform absolute-constant
  statement (`c * δ ^ C`).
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

/-- Membership characterization for `ySection`. -/
@[simp]
theorem mem_ySection {E : Set (X × Y)} {x : X} {y : Y} :
    y ∈ ySection E x ↔ (x, y) ∈ E := Iff.rfl

/-- Membership characterization for `xSection`. -/
@[simp]
theorem mem_xSection {E : Set (X × Y)} {x : X} {y : Y} :
    x ∈ xSection E y ↔ (x, y) ∈ E := Iff.rfl

/-- The set of intermediate pairs `(y₁, x₁) ∈ Y × X` forming a path `x - y₁ - x₁ - y` in `E`. -/
def pathThreeSet (E : Set (X × Y)) (x : X) (y : Y) : Set (Y × X) :=
  {p : Y × X | (x, p.fst) ∈ E ∧ (p.snd, p.fst) ∈ E ∧ (p.snd, y) ∈ E}

/-- Membership characterization for `pathThreeSet`. -/
@[simp]
theorem mem_pathThreeSet {E : Set (X × Y)} {x : X} {y : Y} {p : Y × X} :
    p ∈ pathThreeSet E x y ↔ (x, p.fst) ∈ E ∧ (p.snd, p.fst) ∈ E ∧ (p.snd, y) ∈ E := Iff.rfl

/-- `pathThreeSet` is monotone in the relation `E`. -/
theorem pathThreeSet_mono {E₁ E₂ : Set (X × Y)} (h : E₁ ⊆ E₂) (x : X) (y : Y) :
    pathThreeSet E₁ x y ⊆ pathThreeSet E₂ x y :=
  fun _ ⟨h₁, h₂, h₃⟩ ↦ ⟨h h₁, h h₂, h h₃⟩

/-- In the complete relation `Set.univ`, every intermediate pair forms a path of length three. -/
@[simp]
theorem pathThreeSet_univ (x : X) (y : Y) :
    pathThreeSet (Set.univ : Set (X × Y)) x y = Set.univ := by ext p; simp [pathThreeSet]

/-- In the empty relation, there are no paths of length three. -/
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

/-- Left degrees are nonnegative. -/
theorem leftDeg_nonneg (μY : Measure Y) (E : Set (X × Y)) (x : X) :
    0 ≤ leftDeg μY E x := measureReal_nonneg

/-- Codegrees are nonnegative. -/
theorem codegree_nonneg (μY : Measure Y) (E : Set (X × Y)) (x x' : X) :
    0 ≤ codegree μY E x x' := measureReal_nonneg

/-- Codegree is symmetric in its two vertices. -/
theorem codegree_comm (μY : Measure Y) (E : Set (X × Y)) (x x' : X) :
    codegree μY E x x' = codegree μY E x' x := by simp only [codegree, Set.inter_comm]

/-- On a finite measure space, left degrees are bounded by the total measure. -/
theorem leftDeg_le_univ [IsFiniteMeasure μY] (E : Set (X × Y)) (x : X) :
    leftDeg μY E x ≤ μY.real Set.univ := measureReal_mono (subset_univ _)

/-- On a finite measure space, codegrees are bounded by the total measure. -/
theorem codegree_le_univ [IsFiniteMeasure μY] (E : Set (X × Y)) (x x' : X) :
    codegree μY E x x' ≤ μY.real Set.univ := measureReal_mono (subset_univ _)

/-- Restricting the first coordinate of `E` to `S` multiplies `leftDeg` by `S.indicator`. -/
theorem leftDeg_inter_prod_univ (μY : Measure Y) (E : Set (X × Y)) (S : Set X) (x : X) :
    leftDeg μY (E ∩ S ×ˢ Set.univ) x = S.indicator (leftDeg μY E) x := by
  by_cases hx : x ∈ S
  · simp only [leftDeg, indicator_of_mem hx]
    congr 1; ext y; simp [ySection, hx]
  · simp only [leftDeg, indicator_of_notMem hx]
    have hempty : ySection (E ∩ S ×ˢ Set.univ) x = ∅ := by ext y; simp [ySection, hx]
    rw [hempty, measureReal_empty]

end LeftDegAndCodegree

section RightDeg

variable {X Y : Type*} [MeasurableSpace X] {μX : Measure X}

/-- Real-valued right degree `μX.real {x | (x, y) ∈ E}` of a vertex `y : Y`. -/
def rightDeg (μX : Measure X) (E : Set (X × Y)) (y : Y) : ℝ := μX.real (xSection E y)

/-- Right degrees are nonnegative. -/
theorem rightDeg_nonneg (μX : Measure X) (E : Set (X × Y)) (y : Y) :
    0 ≤ rightDeg μX E y := measureReal_nonneg

/-- On a finite measure space, right degrees are bounded by the total measure. -/
theorem rightDeg_le_univ [IsFiniteMeasure μX] (E : Set (X × Y)) (y : Y) :
    rightDeg μX E y ≤ μX.real Set.univ := measureReal_mono (subset_univ _)

/-- Restricting the first coordinate of `E` to `S` intersects `xSection E y` with `S`. -/
theorem rightDeg_inter_prod_univ (μX : Measure X) (E : Set (X × Y)) (S : Set X) (y : Y) :
    rightDeg μX (E ∩ S ×ˢ Set.univ) y = μX.real (S ∩ xSection E y) := by
  dsimp only [rightDeg]; congr 1; ext x; simp [xSection, and_comm]

/-- Right degree with respect to `μX.restrict S` equals `μX.real (S ∩ xSection E y)` whenever
the section `xSection E y` is measurable, for arbitrary `S : Set X`. -/
theorem rightDeg_restrict (μX : Measure X) {E : Set (X × Y)} {y : Y}
    (hy : MeasurableSet (xSection E y)) (S : Set X) :
    rightDeg (μX.restrict S) E y = μX.real (S ∩ xSection E y) := by
  rw [rightDeg, measureReal_restrict_apply hy, inter_comm]

end RightDeg

section MeasurableAndReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μX : Measure X} {μY : Measure Y}

/-- Vertical sections of a measurable relation are measurable. -/
theorem measurableSet_ySection {E : Set (X × Y)} (hE : MeasurableSet E) (x : X) :
    MeasurableSet (ySection E x) := hE.preimage (measurable_const.prodMk measurable_id)

/-- Horizontal sections of a measurable relation are measurable. -/
theorem measurableSet_xSection {E : Set (X × Y)} (hE : MeasurableSet E) (y : Y) :
    MeasurableSet (xSection E y) := hE.preimage (measurable_id.prodMk measurable_const)

/-- For a measurable relation, the set of length-three paths between `x` and `y` is measurable. -/
theorem measurableSet_pathThreeSet {E : Set (X × Y)} (hE : MeasurableSet E) (x : X) (y : Y) :
    MeasurableSet (pathThreeSet E x y) :=
  (hE.preimage (measurable_const.prodMk measurable_fst)).inter
    ((hE.preimage (measurable_snd.prodMk measurable_fst)).inter
      (hE.preimage (measurable_snd.prodMk measurable_const)))

/-- The `(μY.prod μX).real`-mass of length-three paths `x - y₁ - x₁ - y` in `E`. -/
def pathThreeMass (μX : Measure X) (μY : Measure Y) (E : Set (X × Y)) (x : X) (y : Y) : ℝ :=
  (μY.prod μX).real (pathThreeSet E x y)

/-- Path masses are nonnegative. -/
theorem pathThreeMass_nonneg (μX : Measure X) (μY : Measure Y) (E : Set (X × Y)) (x : X) (y : Y) :
    0 ≤ pathThreeMass μX μY E x y := measureReal_nonneg

/-- `pathThreeMass` is monotone in the relation `E` when the larger path set has finite mass. -/
theorem pathThreeMass_mono {E₁ E₂ : Set (X × Y)} (h : E₁ ⊆ E₂) (x : X) (y : Y)
    (h₂ : (μY.prod μX) (pathThreeSet E₂ x y) ≠ ⊤ := by finiteness) :
    pathThreeMass μX μY E₁ x y ≤ pathThreeMass μX μY E₂ x y :=
  measureReal_mono (pathThreeSet_mono h x y) h₂

/-- The empty relation has zero path mass between every pair of vertices. -/
@[simp]
theorem pathThreeMass_empty (μX : Measure X) (μY : Measure Y) (x : X) (y : Y) :
    pathThreeMass μX μY ∅ x y = 0 := by simp [pathThreeMass]

/-- The complete relation `Set.univ` has path mass `μY.real Set.univ * μX.real Set.univ`. -/
@[simp]
theorem pathThreeMass_univ (μX : Measure X) (μY : Measure Y) (x : X) (y : Y) :
    pathThreeMass μX μY Set.univ x y = μY.real Set.univ * μX.real Set.univ := by
  by_cases hX : SFinite μX
  · simp only [pathThreeMass, pathThreeSet_univ, measureReal_def]
    rw [← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
  · have htop : μX Set.univ = ⊤ := by
      by_contra hne
      have : IsFiniteMeasure μX := ⟨lt_top_iff_ne_top.mpr hne⟩
      exact hX inferInstance
    simp [pathThreeMass, Measure.prod_eq_zero_of_not_sfinite hX, measureReal_def, htop]

/-- Auxiliary triple relation `{((x, x'), y) | (x, y) ∈ E ∧ (x', y) ∈ E}`. -/
private def codegreeTriple (E : Set (X × Y)) : Set ((X × X) × Y) :=
  ((fun q : (X × X) × Y ↦ (q.fst.fst, q.snd)) ⁻¹' E) ∩
    ((fun q : (X × X) × Y ↦ (q.fst.snd, q.snd)) ⁻¹' E)

private lemma measurableSet_codegreeTriple {E : Set (X × Y)} (hE : MeasurableSet E) :
    MeasurableSet (codegreeTriple E) :=
  (hE.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
    (hE.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

/-- The left degree of a measurable relation is measurable. -/
theorem measurable_leftDeg [SFinite μY] {E : Set (X × Y)} (hE : MeasurableSet E) :
    Measurable (leftDeg μY E) :=
  ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hE)

/-- The right degree of a measurable relation is measurable. -/
theorem measurable_rightDeg [SFinite μX] {E : Set (X × Y)} (hE : MeasurableSet E) :
    Measurable (rightDeg μX E) :=
  ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hE)

/-- The codegree of a measurable relation is jointly measurable on `X × X`. -/
theorem measurable_codegree [SFinite μY] {E : Set (X × Y)} (hE : MeasurableSet E) :
    Measurable (fun p : X × X ↦ codegree μY E p.fst p.snd) :=
  measurable_leftDeg (measurableSet_codegreeTriple hE)

/-- For a fixed `x : X`, `x' ↦ codegree μY E x x'` is measurable. -/
theorem measurable_codegree_right [SFinite μY] {E : Set (X × Y)} (hE : MeasurableSet E) (x : X) :
    Measurable (codegree μY E x) :=
  (measurable_codegree hE).comp (measurable_const.prodMk measurable_id)

/-- The left degree of a measurable relation of finite product mass is integrable. -/
theorem integrable_leftDeg [SFinite μY] {E : Set (X × Y)} (hE : MeasurableSet E)
    (hE_fin : (μX.prod μY) E ≠ ⊤ := by finiteness) : Integrable (leftDeg μY E) μX :=
  Measure.integrable_measure_prodMk_left hE hE_fin

/-- The right degree of a measurable relation of finite product mass is integrable. -/
theorem integrable_rightDeg [SFinite μX] [SFinite μY] {E : Set (X × Y)} (hE : MeasurableSet E)
    (hE_fin : (μX.prod μY) E ≠ ⊤ := by finiteness) : Integrable (rightDeg μX E) μY := by
  have hswap : (μY.prod μX) (Prod.swap ⁻¹' E) ≠ ⊤ := by
    rwa [← Measure.map_apply measurable_swap hE, Measure.prod_swap]
  exact Measure.integrable_measure_prodMk_left (hE.preimage measurable_swap) hswap

/-- The codegree of a measurable relation is integrable on `X × X` for finite measures. -/
theorem integrable_codegree [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    Integrable (fun p : X × X ↦ codegree μY E p.fst p.snd) (μX.prod μX) :=
  Integrable.of_mem_Icc 0 (μY.real Set.univ) (measurable_codegree hE).aemeasurable
    (.of_forall fun p ↦ ⟨codegree_nonneg μY E p.fst p.snd, codegree_le_univ E p.fst p.snd⟩)

/-- For a fixed `x : X`, `x' ↦ codegree μY E x x'` is integrable for finite measures. -/
theorem integrable_codegree_right [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) (x : X) : Integrable (codegree μY E x) μX :=
  Integrable.of_mem_Icc 0 (μY.real Set.univ) (measurable_codegree_right hE x).aemeasurable
    (.of_forall fun x' ↦ ⟨codegree_nonneg μY E x x', codegree_le_univ E x x'⟩)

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
    (.of_forall fun _ ↦ measure_lt_top _ _), Measure.prod_apply hE]

/-- The integral of `rightDeg` over `μY` equals the product measure `(μX.prod μY).real E`. -/
theorem integral_rightDeg_eq_measureReal_prod [IsFiniteMeasure μX] [SFinite μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    ∫ y, rightDeg μX E y ∂μY = (μX.prod μY).real E := by
  unfold rightDeg xSection
  simp only [measureReal_def]
  rw [integral_toReal (measurable_measure_prodMk_right hE).aemeasurable
    (.of_forall fun _ ↦ measure_lt_top _ _), Measure.prod_apply_symm hE]

/-- Fubini identity expressing `pathThreeMass` as a set integral of `codegree` over
`xSection E y`. -/
theorem pathThreeMass_eq_setIntegral_codegree [SFinite μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) (x : X) (y : Y) :
    pathThreeMass μX μY E x y = ∫ x₁ in xSection E y, codegree μY E x x₁ ∂μX := by
  rw [pathThreeMass, ← integral_rightDeg_eq_measureReal_prod (measurableSet_pathThreeSet hE x y),
    ← integral_indicator (measurableSet_xSection hE y)]
  refine integral_congr_ae (.of_forall fun x₁ ↦ ?_)
  by_cases hxy : (x₁, y) ∈ E
  · simp only [rightDeg, Set.indicator_of_mem (mem_xSection.mpr hxy), codegree]
    congr 1; ext y₁; simp [xSection, ySection, pathThreeSet, hxy]
  · simp only [rightDeg, Set.indicator_of_notMem (mt mem_xSection.mp hxy)]
    have hempty : xSection (pathThreeSet E x y) x₁ = ∅ := by
      ext y₁; simp [xSection, pathThreeSet, hxy]
    rw [hempty, measureReal_empty]

/-- Integrating the `μX.prod μX`-mass of pairs in `B ∩ (xSection E y ×ˢ xSection E y)` over
`y ~ μY` equals the set integral of `codegree` over `B`. -/
theorem integral_measureReal_inter_xSection_prod_eq_setIntegral_codegree
    [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) (B : Set (X × X)) :
    ∫ y, (μX.prod μX).real (B ∩ (xSection E y ×ˢ xSection E y)) ∂μY =
      ∫ p in B, codegree μY E p.fst p.snd ∂(μX.prod μX) := by
  have hT : MeasurableSet (codegreeTriple E) := measurableSet_codegreeTriple hE
  have hR : ∀ y, (μX.prod μX).real (B ∩ (xSection E y ×ˢ xSection E y)) =
      rightDeg ((μX.prod μX).restrict B) (codegreeTriple E) y := fun y ↦
    (rightDeg_restrict (μX.prod μX) (measurableSet_xSection hT y) B).symm
  simp_rw [hR]
  rw [integral_rightDeg_eq_measureReal_prod hT, ← integral_leftDeg_eq_measureReal_prod hT]
  rfl

/-- Integrating `μX.real (S ∩ xSection E y)` over `y ~ μY` equals the set integral of `leftDeg`
over `S`. -/
theorem integral_measureReal_inter_xSection_eq_setIntegral_leftDeg
    [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) (S : Set X) :
    ∫ y, μX.real (S ∩ xSection E y) ∂μY = ∫ x in S, leftDeg μY E x ∂μX := by
  have hR : ∀ y, μX.real (S ∩ xSection E y) = rightDeg (μX.restrict S) E y := fun y ↦
    (rightDeg_restrict μX (measurableSet_xSection hE y) S).symm
  simp_rw [hR]
  rw [integral_rightDeg_eq_measureReal_prod hE, ← integral_leftDeg_eq_measureReal_prod hE]

end Fubini

section GowersProof

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μX : Measure X} {μY : Measure Y}

private lemma integrable_sq_rightDeg [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    Integrable (fun y ↦ rightDeg μX E y ^ 2) μY :=
  Integrable.of_mem_Icc 0 (μX.real Set.univ ^ 2)
    ((measurable_rightDeg hE).pow_const 2).aemeasurable
    (.of_forall fun y ↦
      ⟨sq_nonneg _, pow_le_pow_left₀ (rightDeg_nonneg μX E y) (rightDeg_le_univ E y) 2⟩)

private lemma integral_leftDeg_eq_of_ne_top [SFinite μY] {E : Set (X × Y)}
    (hE : MeasurableSet E) (hfin : (μX.prod μY) E ≠ ⊤) :
    ∫ x, leftDeg μY E x ∂μX = (μX.prod μY).real E := by
  simp only [leftDeg, ySection, measureReal_def]
  rw [integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
    (Measure.ae_measure_lt_top hE hfin), Measure.prod_apply hE]

/-- Step 1 (high-degree pruning): restrict `E` to vertices in `X` of degree at least `δ / 2`. -/
private lemma highDeg_pruning [IsZeroOrProbabilityMeasure μX]
    {E : Set (X × Y)} (hE : MeasurableSet E) {δ : ℝ} (hEδ : δ ≤ (μX.prod μY).real E) :
    let X₀ : Set X := {x | δ / 2 ≤ leftDeg μY E x}
    let E₀ : Set (X × Y) := E ∩ (X₀ ×ˢ Set.univ)
    MeasurableSet X₀ ∧ MeasurableSet E₀ ∧ δ / 2 ≤ (μX.prod μY).real E₀ ∧
      (∀ x ∈ X₀, δ / 2 ≤ leftDeg μY E₀ x) ∧ ∀ y, xSection E₀ y ⊆ X₀ := by
  intro X₀ E₀
  rcases le_or_gt δ 0 with hδ | hδ
  · have hX₀ : X₀ = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
      change δ / 2 ≤ leftDeg μY E x; linarith [leftDeg_nonneg μY E x]
    have hE₀ : E₀ = E := by simp [E₀, hX₀]
    refine ⟨hX₀ ▸ MeasurableSet.univ, hE₀ ▸ hE,
      by linarith [measureReal_nonneg (μ := μX.prod μY) (s := E₀)],
      fun x _ ↦ by linarith [leftDeg_nonneg μY E₀ x], fun _ _ _ ↦ hX₀ ▸ mem_univ _⟩
  have hpos : 0 < (μX.prod μY).real E := hδ.trans_le hEδ
  have hne0 : (μX.prod μY) E ≠ 0 := fun h ↦ by simp [measureReal_def, h] at hpos
  have hfin : (μX.prod μY) E ≠ ⊤ := fun h ↦ by simp [measureReal_def, h] at hpos
  have : SFinite μY := by_contra fun h ↦ hne0 (by simp [Measure.prod_eq_zero_of_not_sfinite h])
  have hX₀ : MeasurableSet X₀ := measurableSet_Ici.preimage (measurable_leftDeg hE)
  have hE₀ : MeasurableSet E₀ := hE.inter (hX₀.prod MeasurableSet.univ)
  have hleft_int : Integrable (leftDeg μY E) μX := integrable_leftDeg hE hfin
  have hintE : ∫ x, leftDeg μY E x ∂μX = (μX.prod μY).real E :=
    integral_leftDeg_eq_of_ne_top hE hfin
  have hintE₀ : ∫ x, leftDeg μY E₀ x ∂μX = (μX.prod μY).real E₀ :=
    integral_leftDeg_eq_of_ne_top hE₀ (measure_ne_top_of_subset inter_subset_left hfin)
  have hhigh : ∫ x in X₀, leftDeg μY E x ∂μX = (μX.prod μY).real E₀ := by
    rw [← integral_indicator hX₀, ← hintE₀]
    exact integral_congr_ae (.of_forall fun x ↦ (leftDeg_inter_prod_univ μY E X₀ x).symm)
  have hlow : ∫ x in X₀ᶜ, leftDeg μY E x ∂μX ≤ δ / 2 := by
    calc ∫ x in X₀ᶜ, leftDeg μY E x ∂μX
        ≤ ∫ _ in X₀ᶜ, (δ / 2) ∂μX :=
          setIntegral_mono_on hleft_int.integrableOn (integrable_const _).integrableOn hX₀.compl
            fun _ hx ↦ le_of_not_ge hx
      _ = μX.real X₀ᶜ * (δ / 2) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (δ / 2) := mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
      _ = δ / 2 := one_mul _
  have hsplit := (integral_add_compl hX₀ hleft_int).symm
  refine ⟨hX₀, hE₀, by linarith, fun x hx ↦ ?_, fun _ _ hx ↦ hx.right.left⟩
  rw [leftDeg_inter_prod_univ, indicator_of_mem hx]
  exact hx

/-- Step 2 (dependent random choice): find `y₀ : Y` whose fiber `xSection E₀ y₀` has measure at
least `δ / 4` and at most `(δ / 16) * (μX.real (xSection E₀ y₀)) ^ 2` mass of bad pairs. -/
private lemma exists_dense_fiber_few_bad_pairs
    [IsZeroOrProbabilityMeasure μX] [IsZeroOrProbabilityMeasure μY]
    {E₀ : Set (X × Y)} (hE₀ : MeasurableSet E₀) {δ : ℝ} (hδ : 0 < δ)
    (hE₀δ : δ / 2 ≤ (μX.prod μY).real E₀) :
    let B : Set (X × X) := {p : X × X | codegree μY E₀ p.fst p.snd < δ ^ 3 / 128}
    ∃ y₀ : Y, δ / 4 ≤ μX.real (xSection E₀ y₀) ∧
      (μX.prod μX).real (B ∩ (xSection E₀ y₀ ×ˢ xSection E₀ y₀)) ≤
        (δ / 16) * (μX.real (xSection E₀ y₀)) ^ 2 := by
  intro B
  rcases eq_zero_or_isProbabilityMeasure μX with rfl | _; · simp at hE₀δ; linarith
  rcases eq_zero_or_isProbabilityMeasure μY with rfl | _; · simp at hE₀δ; linarith
  have hB : MeasurableSet B := measurableSet_Iio.preimage (measurable_codegree hE₀)
  set d : Y → ℝ := rightDeg μX E₀
  set b : Y → ℝ := fun y ↦ (μX.prod μX).real (B ∩ (xSection E₀ y ×ˢ xSection E₀ y))
  have hd2_int : Integrable (fun y ↦ d y ^ 2) μY := integrable_sq_rightDeg hE₀
  have hb_int : Integrable b μY := by
    have hT := measurableSet_codegreeTriple hE₀
    exact (integrable_rightDeg (μX := (μX.prod μX).restrict B) hT).congr
      (.of_forall fun y ↦ rightDeg_restrict (μX.prod μX) (measurableSet_xSection hT y) B)
  have havg_d2 : (δ / 2) ^ 2 ≤ ∫ y, d y ^ 2 ∂μY := by
    have hmean : δ / 2 ≤ ∫ y, d y ∂μY := by rwa [integral_rightDeg_eq_measureReal_prod hE₀]
    have hcs := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq d Set.univ
      (measure_ne_top _ _) hd2_int.integrableOn
    simp only [Measure.restrict_univ, probReal_univ, one_mul] at hcs
    exact (pow_le_pow_left₀ (by positivity) hmean 2).trans hcs
  have havg_b : ∫ y, b y ∂μY ≤ δ ^ 3 / 128 := by
    rw [integral_measureReal_inter_xSection_prod_eq_setIntegral_codegree hE₀]
    refine (setIntegral_mono_on (integrable_codegree hE₀).integrableOn
      (integrable_const _).integrableOn hB fun _ hp ↦ le_of_lt hp).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)).trans_eq (one_mul _)
  have hcomb : δ ^ 2 / 8 ≤ ∫ y, (d y ^ 2 - (16 / δ) * b y) ∂μY := by
    rw [integral_sub hd2_int (hb_int.const_mul (16 / δ)), integral_const_mul]
    have hmul : (16 / δ) * ∫ y, b y ∂μY ≤ δ ^ 2 / 8 :=
      (mul_le_mul_of_nonneg_left havg_b (by positivity)).trans (by field_simp; ring_nf; rfl)
    linarith
  obtain ⟨y₀, hy₀⟩ := exists_integral_le (hd2_int.sub (hb_int.const_mul (16 / δ)))
  simp only [Pi.sub_apply] at hy₀
  refine ⟨y₀, ?_, ?_⟩
  · have : 0 ≤ (16 / δ) * b y₀ := mul_nonneg (by positivity) measureReal_nonneg
    change δ / 4 ≤ d y₀; nlinarith [rightDeg_nonneg μX E₀ y₀]
  · have hmul := mul_le_mul_of_nonneg_left (show (16 / δ) * b y₀ ≤ d y₀ ^ 2 by nlinarith)
      (show 0 ≤ δ / 16 by positivity)
    rwa [show (δ / 16) * ((16 / δ) * b y₀) = b y₀ by field_simp] at hmul

/-- Step 3 (Markov pruning on `S`): discard vertices in `S` with more than `(δ / 8) * μX.real S`
bad neighbors in `S`, preserving at least half the mass of `S`. -/
private lemma exists_good_left_subset [SFinite μX]
    {S : Set X} (hS : MeasurableSet S) (B : Set (X × X))
    {δ : ℝ} (hs : δ / 4 ≤ μX.real S)
    (hbad : (μX.prod μX).real (B ∩ (S ×ˢ S)) ≤ (δ / 16) * (μX.real S) ^ 2) :
    ∃ X' ⊆ S, MeasurableSet X' ∧ δ / 8 ≤ μX.real X' ∧
      ∀ x ∈ X', μX.real {x₁ ∈ S | (x, x₁) ∈ B} ≤ (δ / 8) * μX.real S := by
  rcases le_or_gt δ 0 with hδ | hδ
  · exact ⟨∅, empty_subset _, MeasurableSet.empty, by simp; linarith, fun _ hx ↦ hx.elim⟩
  have hs_pos : 0 < μX.real S := by linarith
  have hS_fin : μX S ≠ ⊤ := fun h ↦ by simp [measureReal_def, h] at hs_pos
  have hSS_fin : (μX.prod μX) (S ×ˢ S) ≠ ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hS_fin hS_fin
  set E_bad : Set (X × X) := toMeasurable (μX.prod μX) (B ∩ (S ×ˢ S)) ∩ (S ×ˢ S)
  have hE_bad : MeasurableSet E_bad := (measurableSet_toMeasurable _ _).inter (hS.prod hS)
  have hE_fin : (μX.prod μX) E_bad ≠ ⊤ := measure_ne_top_of_subset inter_subset_right hSS_fin
  have hE_mass : (μX.prod μX).real E_bad ≤ (δ / 16) * (μX.real S) ^ 2 := by
    have htm : (μX.prod μX) (toMeasurable (μX.prod μX) (B ∩ (S ×ˢ S))) ≠ ⊤ := by
      rw [measure_toMeasurable]; exact measure_ne_top_of_subset inter_subset_right hSS_fin
    exact (show (μX.prod μX).real E_bad ≤ (μX.prod μX).real (B ∩ (S ×ˢ S)) by
      simpa [measureReal_def] using measureReal_mono inter_subset_left htm).trans hbad
  set f : X → ℝ := leftDeg μX E_bad
  set X' : Set X := S ∩ {x | f x ≤ (δ / 8) * μX.real S}
  have hX' : MeasurableSet X' := hS.inter (measurableSet_Iic.preimage (measurable_leftDeg hE_bad))
  have hmarkov : ((δ / 8) * μX.real S) * μX.real (S \ X') ≤ (δ / 16) * (μX.real S) ^ 2 := by
    have hsub : S \ X' ⊆ {x | (δ / 8) * μX.real S ≤ f x} :=
      fun _ hx ↦ show (δ / 8) * μX.real S ≤ _ from le_of_not_ge fun hle ↦ hx.right ⟨hx.left, hle⟩
    have hge_fin : μX {x | (δ / 8) * μX.real S ≤ f x} ≠ ⊤ :=
      ((integrable_leftDeg hE_bad hE_fin).measure_ge_lt_top (by positivity)).ne
    calc ((δ / 8) * μX.real S) * μX.real (S \ X')
        ≤ ((δ / 8) * μX.real S) * μX.real {x | (δ / 8) * μX.real S ≤ f x} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub hge_fin) (by positivity)
      _ ≤ ∫ x, f x ∂μX :=
          mul_meas_ge_le_integral_of_nonneg (.of_forall (leftDeg_nonneg μX E_bad))
            (integrable_leftDeg hE_bad hE_fin) ((δ / 8) * μX.real S)
      _ = (μX.prod μX).real E_bad := integral_leftDeg_eq_of_ne_top hE_bad hE_fin
      _ ≤ (δ / 16) * (μX.real S) ^ 2 := hE_mass
  have hsdiff : μX.real (S \ X') = μX.real S - μX.real X' :=
    measureReal_sdiff inter_subset_left hX' hS_fin
  have hfac : 0 < (δ / 8) * μX.real S := by positivity
  refine ⟨X', inter_subset_left, hX', by nlinarith, fun x hx ↦ ?_⟩
  refine (measureReal_mono (s₂ := ySection E_bad x) ?_
    (measure_ne_top_of_subset (fun _ hy ↦ hy.right.right) hS_fin)).trans hx.right
  exact fun x₁ hx₁ ↦ ⟨subset_toMeasurable _ _ ⟨hx₁.right, hx.left, hx₁.left⟩, hx.left, hx₁.left⟩

/-- Step 4 (choosing `Y'`): since every `x ∈ S` has degree at least `δ / 2`, the set of vertices
`y : Y` with at least `(δ / 4) * μX.real S` neighbors in `S` has `μY`-measure at least `δ / 4`. -/
private lemma exists_good_right_subset [IsZeroOrProbabilityMeasure μY]
    {E₀ : Set (X × Y)} (hE₀ : MeasurableSet E₀) (S : Set X)
    {δ : ℝ} (hs : 0 < μX.real S) (hdeg : ∀ x ∈ S, δ / 2 ≤ leftDeg μY E₀ x) :
    ∃ Y' : Set Y, MeasurableSet Y' ∧ δ / 4 ≤ μY.real Y' ∧
      ∀ y ∈ Y', (δ / 4) * μX.real S ≤ μX.real (S ∩ xSection E₀ y) := by
  rcases le_or_gt δ 0 with hδ | hδ
  · exact ⟨Set.univ, MeasurableSet.univ,
      by linarith [measureReal_nonneg (μ := μY) (s := Set.univ)],
      fun _ _ ↦ (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le).trans measureReal_nonneg⟩
  have hS_fin : μX S ≠ ⊤ := fun h ↦ by simp [measureReal_def, h] at hs
  have : IsFiniteMeasure (μX.restrict S) := isFiniteMeasure_restrict.2 hS_fin
  set g : Y → ℝ := rightDeg (μX.restrict S) E₀
  have hg_eq : ∀ y, g y = μX.real (S ∩ xSection E₀ y) := fun y ↦
    rightDeg_restrict μX (measurableSet_xSection hE₀ y) S
  have hg_int : Integrable g μY := integrable_rightDeg hE₀
  set Y' : Set Y := {y | (δ / 4) * μX.real S ≤ g y}
  have hY' : MeasurableSet Y' := measurableSet_Ici.preimage (measurable_rightDeg hE₀)
  have hA : MeasurableSet {x | δ / 2 ≤ leftDeg μY E₀ x} :=
    measurableSet_Ici.preimage (measurable_leftDeg hE₀)
  have hae : ∀ᵐ x ∂μX.restrict S, δ / 2 ≤ leftDeg μY E₀ x := by
    rw [ae_iff]
    change (μX.restrict S) {x | δ / 2 ≤ leftDeg μY E₀ x}ᶜ = 0
    rw [Measure.restrict_apply hA.compl]
    have hempty : {x | δ / 2 ≤ leftDeg μY E₀ x}ᶜ ∩ S = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x ⟨h1, h2⟩ ↦ h1 (hdeg x h2)
    rw [hempty, measure_empty]
  have havg : (δ / 2) * μX.real S ≤ ∫ y, g y ∂μY := by
    rw [integral_rightDeg_eq_measureReal_prod hE₀, ← integral_leftDeg_eq_measureReal_prod hE₀]
    calc (δ / 2) * μX.real S = ∫ _ in S, (δ / 2) ∂μX := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in S, leftDeg μY E₀ x ∂μX :=
          integral_mono_ae (integrable_const _) (integrable_leftDeg hE₀) hae
  have hhi : ∫ y in Y', g y ∂μY ≤ μY.real Y' * μX.real S := by
    calc ∫ y in Y', g y ∂μY ≤ ∫ _ in Y', μX.real S ∂μY :=
          setIntegral_mono_on hg_int.integrableOn (integrable_const _).integrableOn hY'
            fun y _ ↦ by rw [hg_eq y]; exact measureReal_mono inter_subset_left hS_fin
      _ = μY.real Y' * μX.real S := by rw [setIntegral_const, smul_eq_mul]
  have hlo : ∫ y in Y'ᶜ, g y ∂μY ≤ (δ / 4) * μX.real S := by
    calc ∫ y in Y'ᶜ, g y ∂μY ≤ ∫ _ in Y'ᶜ, ((δ / 4) * μX.real S) ∂μY :=
          setIntegral_mono_on hg_int.integrableOn (integrable_const _).integrableOn hY'.compl
            fun _ hy ↦ le_of_not_ge hy
      _ = μY.real Y'ᶜ * ((δ / 4) * μX.real S) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * ((δ / 4) * μX.real S) :=
          mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
      _ = (δ / 4) * μX.real S := one_mul _
  have hsplit := integral_add_compl hY' hg_int
  refine ⟨Y', hY', by nlinarith, fun y hy ↦ by rwa [← hg_eq y]⟩

/-- Step 5 (combining `x ∈ X'` and `y ∈ Y'`): bound `pathThreeMass μX μY E₀ x y` from below
using the measure of good intermediate vertices `x₁`. -/
private lemma pathThreeMass_lower_bound [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    (E₀ : Set (X × Y)) (S : Set X) {δ : ℝ} (hs : δ / 4 ≤ μX.real S) {x : X} {y : Y}
    (hx : μX.real {x₁ ∈ S | codegree μY E₀ x x₁ < δ ^ 3 / 128} ≤ (δ / 8) * μX.real S)
    (hy : (δ / 4) * μX.real S ≤ μX.real (S ∩ xSection E₀ y)) :
    δ ^ 5 / 4096 ≤ pathThreeMass μX μY E₀ x y := by
  rcases le_or_gt δ 0 with hδ | hδ
  · have h5 : δ ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hδ
    linarith [pathThreeMass_nonneg μX μY E₀ x y]
  set Badx : Set X := {x₁ ∈ S | codegree μY E₀ x x₁ < δ ^ 3 / 128}
  set G : Set X := (S ∩ xSection E₀ y) \ Badx
  have hG_meas : δ ^ 2 / 32 ≤ μX.real G := by
    have hle : μX.real (S ∩ xSection E₀ y) ≤ μX.real G + μX.real Badx :=
      (measureReal_mono (subset_sdiff_union _ _)).trans (measureReal_union_le G Badx)
    nlinarith
  set W : Set (Y × X) := toMeasurable (μY.prod μX) (pathThreeSet E₀ x y)
  have hW : MeasurableSet W := measurableSet_toMeasurable _ _
  set M : Set X := {x₁ | δ ^ 3 / 128 ≤ rightDeg μY W x₁}
  have hM : MeasurableSet M := measurableSet_Ici.preimage (measurable_rightDeg hW)
  have hGM : G ⊆ M := fun x₁ hx₁ ↦ by
    have hgood : δ ^ 3 / 128 ≤ codegree μY E₀ x x₁ :=
      le_of_not_gt fun hlt ↦ hx₁.right ⟨hx₁.left.left, hlt⟩
    have hsec : ySection E₀ x ∩ ySection E₀ x₁ ⊆ xSection W x₁ := fun y₁ hy₁ ↦
      subset_toMeasurable _ _ ⟨hy₁.left, hy₁.right, hx₁.left.right⟩
    exact hgood.trans (measureReal_mono hsec)
  have hM_meas : δ ^ 2 / 32 ≤ μX.real M := hG_meas.trans (measureReal_mono hGM)
  have hW_eq : (μY.prod μX).real W = pathThreeMass μX μY E₀ x y := by
    simp [W, pathThreeMass, measureReal_def]
  rw [← hW_eq, ← integral_rightDeg_eq_measureReal_prod hW]
  calc δ ^ 5 / 4096
      = (δ ^ 3 / 128) * (δ ^ 2 / 32) := by ring
    _ ≤ (δ ^ 3 / 128) * μX.real M := by gcongr
    _ = ∫ _ in M, (δ ^ 3 / 128) ∂μX := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x₁ in M, rightDeg μY W x₁ ∂μX :=
        setIntegral_mono_on (integrable_const _).integrableOn
          (integrable_rightDeg hW).integrableOn hM fun _ hx₁ ↦ hx₁
    _ ≤ ∫ x₁, rightDeg μY W x₁ ∂μX :=
        setIntegral_le_integral (integrable_rightDeg hW) (.of_forall (rightDeg_nonneg μY W))

end GowersProof

section MainTheorems

/-- **Gowers' paths-of-length-three lemma (explicit constants).** Let `(X, μX)` and `(Y, μY)` be
zero or probability measure spaces and `E ⊆ X × Y` a measurable set with
`δ ≤ (μX.prod μY).real E`. Then there exist measurable subsets `X' ⊆ X` and `Y' ⊆ Y` with
`μX.real X' ≥ δ / 8` and `μY.real Y' ≥ δ / 4` such that every `x ∈ X'` and `y ∈ Y'` are joined
by at least `δ ^ 5 / 4096` `(μY.prod μX).real`-mass of length-three paths `x - y₁ - x₁ - y`
in `E`. -/
theorem exists_subset_pathThreeMass_ge {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y}
    [IsZeroOrProbabilityMeasure μX] [IsZeroOrProbabilityMeasure μY]
    {E : Set (X × Y)} (hE : MeasurableSet E) {δ : ℝ} (hEδ : δ ≤ (μX.prod μY).real E) :
    ∃ X' : Set X, ∃ Y' : Set Y,
      MeasurableSet X' ∧ MeasurableSet Y' ∧
      δ / 8 ≤ μX.real X' ∧ δ / 4 ≤ μY.real Y' ∧
      ∀ x ∈ X', ∀ y ∈ Y', δ ^ 5 / 4096 ≤ pathThreeMass μX μY E x y := by
  rcases le_or_gt δ 0 with hδ0 | hδ_pos
  · exact ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty,
      by simp; linarith, by simp; linarith, fun _ hx ↦ hx.elim⟩
  obtain ⟨_, hE₀, hE₀δ, hdegX₀, hsec_sub⟩ := highDeg_pruning hE hEδ
  set X₀ : Set X := {x | δ / 2 ≤ leftDeg μY E x}
  set E₀ : Set (X × Y) := E ∩ (X₀ ×ˢ Set.univ)
  set B : Set (X × X) := {p : X × X | codegree μY E₀ p.fst p.snd < δ ^ 3 / 128}
  obtain ⟨y₀, hs, hbad⟩ := exists_dense_fiber_few_bad_pairs hE₀ hδ_pos hE₀δ
  set S : Set X := xSection E₀ y₀
  have hS : MeasurableSet S := measurableSet_xSection hE₀ y₀
  obtain ⟨X', _, hX', hX'm, hx_good⟩ := exists_good_left_subset hS B hs hbad
  have hs_pos : 0 < μX.real S := by linarith
  have hdegS : ∀ x ∈ S, δ / 2 ≤ leftDeg μY E₀ x := fun x hx ↦ hdegX₀ x (hsec_sub y₀ hx)
  obtain ⟨Y', hY', hY'm, hy_good⟩ := exists_good_right_subset hE₀ S hs_pos hdegS
  refine ⟨X', Y', hX', hY', hX'm, hY'm, fun x hx y hy ↦ ?_⟩
  exact (pathThreeMass_lower_bound E₀ S hs (hx_good x hx) (hy_good y hy)).trans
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
  have hδ1 : δ ≤ 1 := hEδ.trans measureReal_le_one
  have hpow : δ ^ 5 ≤ δ := by
    have h4 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ_pos.le hδ1
    nlinarith [pow_succ δ 4]
  refine ⟨X', Y', hX', hY', by linarith, by linarith, fun x hx y hy ↦ ?_⟩
  have := hpath x hx y hy
  linarith

end MainTheorems

section FiniteSpecialization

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
  let μX : Measure X := ProbabilityTheory.uniformOn Set.univ
  let μY : Measure Y := ProbabilityTheory.uniformOn Set.univ
  have hcardX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hcardY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hEδ : δ ≤ (μX.prod μY).real (E : Set (X × Y)) := by
    rw [← TauCeti.Probability.uniformOn_univ_prod, Finset.uniformOn_univ_real_finset,
      Fintype.card_prod, Nat.cast_mul, le_div_iff₀ (mul_pos hcardX hcardY)]
    linarith
  obtain ⟨X's, Y's, _, _, hX'm, hY'm, hpath⟩ :=
    exists_subset_pathThreeMass_ge (μX := μX) (μY := μY) MeasurableSet.of_discrete hEδ
  classical
  let X' : Finset X := X's.toFinite.toFinset
  let Y' : Finset Y := Y's.toFinite.toFinset
  have hX'coe : (X' : Set X) = X's := Set.Finite.coe_toFinset _
  have hY'coe : (Y' : Set Y) = Y's := Set.Finite.coe_toFinset _
  refine ⟨X', Y', ?_, ?_, fun x hx y hy ↦ ?_⟩
  · rw [← hX'coe, Finset.uniformOn_univ_real_finset, le_div_iff₀ hcardX] at hX'm; exact hX'm
  · rw [← hY'coe, Finset.uniformOn_univ_real_finset, le_div_iff₀ hcardY] at hY'm; exact hY'm
  · set P : Finset (Y × X) := (Finset.univ : Finset (Y × X)).filter
      (fun p ↦ (x, p.fst) ∈ E ∧ (p.snd, p.fst) ∈ E ∧ (p.snd, y) ∈ E)
    have hPcoe : (P : Set (Y × X)) = pathThreeSet (E : Set (X × Y)) x y := by
      ext p; simp [P, pathThreeSet]
    have hp := hpath x (by rwa [← hX'coe]) y (by rwa [← hY'coe])
    rw [pathThreeMass, ← hPcoe, ← TauCeti.Probability.uniformOn_univ_prod,
      Finset.uniformOn_univ_real_finset, Fintype.card_prod, Nat.cast_mul,
      le_div_iff₀ (mul_pos hcardY hcardX)] at hp
    linarith

end FiniteSpecialization

section Examples

/-- **Necessity of passing to proper subsets `X' ⊆ X`, `Y' ⊆ Y`.** On `Bool × Bool` with uniform
product probability measure, the diagonal `E = {(false, false), (true, true)}` has density `1 / 2`,
yet `(true, false)` has zero length-three path mass, so `X' = univ, Y' = univ` fails for every
`c > 0`. -/
example :
    letI : MeasurableSpace Bool := ⊤
    let μB : Measure Bool := ProbabilityTheory.uniformOn Set.univ
    let E : Set (Bool × Bool) := {(false, false), (true, true)}
    (μB.prod μB).real E = 1 / 2 ∧
      ∀ c : ℝ, 0 < c → ¬ ∀ x ∈ (Set.univ : Set Bool), ∀ y ∈ (Set.univ : Set Bool),
        c ≤ pathThreeMass μB μB E x y := by
  let : MeasurableSpace Bool := ⊤
  let F : Finset (Bool × Bool) := {(false, false), (true, true)}
  have hFcoe : (F : Set (Bool × Bool)) = {(false, false), (true, true)} := by ext p; simp [F]
  refine ⟨?_, fun c hc hall ↦ ?_⟩
  · rw [← hFcoe, ← TauCeti.Probability.uniformOn_univ_prod, Finset.uniformOn_univ_real_finset,
      Fintype.card_prod]
    norm_num [F]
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

/-- **Necessity of `IsZeroOrProbabilityMeasure`.** Scaling Dirac measures on `Unit` by `16`
violates `δ / 8 ≤ μX.real X'` at `δ = 256` and `E = Set.univ`. -/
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
