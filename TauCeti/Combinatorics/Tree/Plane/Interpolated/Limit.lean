/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Height
public import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Basic
public import TauCeti.MeasureTheory.Measure.Tight.ContinuousMap
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.StoppedPath
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Height functions and contour functions of large random plane trees

Let `T i` be random plane trees with at least `n i` vertices, and `c i` scaling factors with
`n i * c i → ∞`, for instance `c i = 1 / √(n i)` with `n i → ∞`. If the laws of the rescaled contour
functions `c i • C` form a tight set of measures on `C([0, 1])`, the rescaled height functions
`c i • H` are uniformly close to them in probability. So when the contour functions converge in
distribution, the height functions converge jointly with them, to the same limit.

Tightness of the contour functions need only be known before a time `a ≥ 1/2` when the law of the
tree is invariant under mirror images, as is the case for simply generated trees and for
Bienaymé–Galton–Watson trees conditioned on their size: the mirror image reverses the contour
function. It does not reverse the height function, which is why the latter is compared with the
contour function rather than studied in the same way.

In the other direction, tightness of the height functions before a time `a'` gives the comparison
before every time `a < a'`. So for laws invariant under mirror images, it is enough to know the
height functions before every time `a < 1`: if they are close there to random paths `κ • X i`, and
`X i` converges in distribution on `[0, 1]`, then `X i`, the height functions and the contour
functions converge jointly. In the main application `X i` is the rescaled Łukasiewicz path. The
invariance cannot be dropped, since heights before every `a < 1` do not control a long branch
visited at the end.

## Main results

* `TauCeti.PlaneTree.tendstoInProbability_dist_smul_heightFunction_smul_contourFunction`: the
  uniform distance between the rescaled functions tends to `0` in probability.
* `TauCeti.PlaneTree.tendstoInProbability_dist_smul_interpolate_contour_smul_contourFunction`: for
  `c i → 0`, the same for the contour functions and the contours run at speed twice the number of
  vertices, after a fixed delay.
* `TauCeti.PlaneTree.tendstoInDistribution_smul_heightFunction_prodMk_smul_contourFunction`: joint
  convergence in distribution.
* `TauCeti.PlaneTree.isTightMeasureSet_range_map_smul_contourFunction_of_stopAt`: tightness of the
  contour functions from tightness before a time `a ≥ 1/2`.
* `TauCeti.PlaneTree.tendstoInProbability_dist_stopAt_smul_heightFunction_smul_contourFunction`:
  the comparison before a time `a`, from tightness of the height functions before a time `a' > a`.
* `TauCeti.PlaneTree.tendstoInProbability_dist_stopAt_smul_heightFunction_smul_interpolate`: the
  height functions are close to a random sequence before a time `a` if the heights of the vertices,
  extended by `0` after the last vertex, are close to it up to a time `a' > a`.
* `TauCeti.PlaneTree.tendstoInProbability_dist_smul_contourFunction_of_forall_stopAt`: the
  contour functions are close on `[0, 1]` to paths that converge in distribution and are close to
  the height functions before every time `a < 1`.
* `tendstoInDistribution_prodMk_prodMk_smul_heightFunction_smul_contourFunction_of_forall_stopAt`:
  the joint convergence deduced from this.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV, Lecture Notes in Math. 2078 (2013),
  arXiv:1109.4138v3, proof of Theorem 3, pp. 12–14.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.StableTrees.ExactContourGlobal` (`tendsto_contourHeightError`): an earlier
  formalization of the comparison in probability, for Bienaymé–Galton–Watson trees conditioned on
  their size and offspring laws in a stable domain of attraction, along a sequence of sizes. Here
  the trees, the scaling factors and the filter are arbitrary, and tightness is an assumption. For
  the same trees, the modules `ExactContourPrefixError` (`tendsto_contourHeightError_prefix`),
  `ExactContourTerminal` (`exactContour_terminal_small`, by mirror invariance),
  `ExactContourConvergence` (`tendsto_exactContourLaw`) and `ExactContourJoint`
  (`tendsto_exactHeightContourLaw`) of `BGW.StableTrees` go from height functions before every time
  `a < 1` to the joint limit of height and contour functions. Here the laws are only assumed to be
  invariant under mirror images, and the limit is joint with that of the paths `X i`.
-/

public section

open Filter MeasureTheory Set Topology unitInterval

namespace TauCeti

namespace PlaneTree

section Comparison

variable {α : Type*}

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {T : ∀ i, Ω i → PlaneTree α} {n : ι → ℕ} {c : ι → ℝ}

/-- **Height functions follow contour functions.** Let `T i` be random plane trees with at least
`n i` vertices, almost surely, and let `n i * c i → ∞`. If the laws of the contour functions
multiplied by `c i` are tight, the uniform distance between the height function and the contour
function, both multiplied by `c i`, tends to `0` in probability. -/
theorem tendstoInProbability_dist_smul_heightFunction_smul_contourFunction {l : Filter ι}
    (hC : ∀ᶠ i in l, AEMeasurable (fun ω ↦ c i • (T i ω).contourFunction) (μ i))
    (htight : IsTightMeasureSet
      (range fun i ↦ (μ i).map fun ω ↦ c i • (T i ω).contourFunction))
    (hsize : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, n i ≤ (T i ω).size)
    (hc : Tendsto (fun i ↦ n i * c i) l atTop) :
    TendstoInProbability μ
      (fun i ω ↦ dist (c i • (T i ω).heightFunction) (c i • (T i ω).contourFunction)) l 0 := by
  refine htight.tendstoInProbability_of_norm_le_of_dist_lt hC fun ε hε ↦
    ⟨ε / 2, half_pos hε, fun R δ hδ ↦ ?_⟩
  filter_upwards [hsize, hc.eventually_gt_atTop (2 * R / δ)] with i hsi hci
  filter_upwards [hsi] with ω hω hR hmod
  rw [Real.dist_eq, sub_zero, abs_dist]
  exact ((T i ω).dist_smul_heightFunction_smul_contourFunction_le hδ hω hci hR hmod).trans_lt
    (half_lt_self hε)

/-- **The contour at speed `2 n` follows the contour function.** Let `T i` be random plane trees,
of any sizes and under any measures, and let `c i → 0`. Run the contour of `T i` at speed twice the
number of its vertices, after waiting `d` steps at the root. The uniform distance between this path
and the contour function, both multiplied by `c i`, tends to `0` in probability. -/
theorem tendstoInProbability_dist_smul_interpolate_contour_smul_contourFunction {l : Filter ι}
    (hc : Tendsto c l (𝓝 0)) (d : ℕ) :
    TendstoInProbability μ (fun i ω ↦
      dist (c i • interpolate (2 * (T i ω).size) fun k ↦ ((T i ω).contour.getD (k - d) 0 : ℝ))
        (c i • (T i ω).contourFunction)) l 0 := by
  refine tendstoInProbability_of_ae_dist_le (r := fun i ↦ ‖c i‖ * max (d : ℝ) (2 - d))
    (by simpa using hc.norm.mul_const _) (.of_forall fun i ↦ .of_forall fun ω ↦ ?_)
  rw [Real.dist_0_eq_abs, abs_dist]
  exact (dist_smul_le _ _ _).trans (mul_le_mul_of_nonneg_left
    ((T i ω).dist_interpolate_contour_contourFunction_le d) (norm_nonneg _))

/-- **Contour functions follow height functions before a fixed time.** Let `T i` be random plane
trees with at least `n i` vertices, almost surely, and let `n i * c i → ∞`. If the laws of the
height functions multiplied by `c i` and stopped at the time `a'` are tight, then for every
`a < a'` the uniform distance on `[0, a]` between the height function and the contour function, both
multiplied by `c i`, tends to `0` in probability. -/
theorem tendstoInProbability_dist_stopAt_smul_heightFunction_smul_contourFunction
    {l : Filter ι} {a a' : I} (ha : a < a')
    (hH : ∀ᶠ i in l, AEMeasurable (fun ω ↦ stopAt a' (c i • (T i ω).heightFunction)) (μ i))
    (htight : IsTightMeasureSet
      (range fun i ↦ (μ i).map fun ω ↦ stopAt a' (c i • (T i ω).heightFunction)))
    (hsize : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, n i ≤ (T i ω).size)
    (hc : Tendsto (fun i ↦ n i * c i) l atTop) :
    TendstoInProbability μ (fun i ω ↦ dist (stopAt a (c i • (T i ω).heightFunction))
      (stopAt a (c i • (T i ω).contourFunction))) l 0 := by
  refine htight.tendstoInProbability_of_norm_le_of_dist_lt hH fun ε hε ↦
    ⟨ε / 4, by positivity, fun R δ hδ ↦ ?_⟩
  have hδ' : 0 < min δ (a' - a) := lt_min hδ (sub_pos.2 (Subtype.coe_lt_coe.2 ha))
  filter_upwards [hsize, hc.eventually_gt_atTop (3 * R / min δ (a' - a))] with i hsi hci
  filter_upwards [hsi] with ω hω hR hmod
  rw [Real.dist_eq, sub_zero, abs_dist]
  refine ((T i ω).dist_stopAt_smul_heightFunction_smul_contourFunction_le hδ'
    (le_sub_iff_add_le'.1 (min_le_right _ _)) hω hci hR
    fun u v huv ↦ hmod u v (huv.trans_le (min_le_left _ _))).trans_lt (by linarith)

/-- **Height functions before a fixed time from the heights of the vertices.** Let `T i` be random
plane trees with `n i` vertices, almost surely, with `n i → ∞`, let `W i` be random sequences, for
instance their Łukasiewicz paths, and let `a < a'`, where `a'` may exceed `1`. Let `H i k` be the
height of the vertex `k` of `T i` for `k < n i`, and `H i k = 0` for `k ≥ n i`. If for every `ε > 0`
the probability that `H i k` differs from `(2 / s ^ 2) W i k` by more than `ε √(n i)`, for some
integer `k ≤ a' n i`, tends to `0`, then the uniform distance on `[0, a]` between the height
function divided by `√(n i)` and `2 / s` times the interpolation of `W i / (s √(n i))` tends to `0`
in probability. The hypothesis includes the indices `k ≥ n i` with `k ≤ a' n i`: when `a = 1`, the
value of the interpolation at the time `1` is given by the index `n i`, which is not a vertex. -/
theorem tendstoInProbability_dist_stopAt_smul_heightFunction_smul_interpolate {l : Filter ι}
    (hn : Tendsto n l atTop) (hsize : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, (T i ω).size = n i)
    {W : ∀ i, Ω i → ℕ → ℝ} {s : ℝ} {a : I} {a' : ℝ} (ha : a < a')
    (h : ∀ ε > 0, Tendsto (fun i ↦ μ i {ω | ∃ k : ℕ, k ≤ a' * n i ∧
      ε * √(n i) < |(T i ω).heights.getD k 0 - 2 / s ^ 2 * W i ω k|}) l (𝓝 0)) :
    TendstoInProbability μ (fun i ω ↦ dist (stopAt a ((√(n i))⁻¹ • (T i ω).heightFunction))
      (stopAt a ((2 / s) • interpolate (n i) fun k ↦ W i ω k / (s * √(n i))))) l 0 := by
  have h := tendstoInProbability_dist_stopAt_interpolate (μ := μ) hn
    (f := fun i ω k ↦ (√(n i))⁻¹ * (T i ω).heights.getD k 0)
    (g := fun i ω k ↦ 2 / s * (W i ω k / (s * √(n i)))) ha fun ε hε ↦ (h ε hε).congr' ?_
  · refine h.of_dist_le (hsize.mono fun i hi ↦ hi.mono fun ω hω ↦ ?_)
    simp only [interpolate_const_mul, heightFunction_eq_interpolate, hω, le_refl]
  · filter_upwards [hn.eventually_gt_atTop 0] with i hi
    have hs : 0 < √(n i : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hi)
    refine congrArg _ (Set.ext fun ω ↦ exists_congr fun k ↦ and_congr_right fun _ ↦ ?_)
    have h (H w : ℝ) : (√(n i))⁻¹ * H - 2 / s * (w / (s * √(n i))) =
        (√(n i))⁻¹ * (H - 2 / s ^ 2 * w) := by ring
    rw [h, abs_mul, abs_of_pos (inv_pos.2 hs), lt_inv_mul_iff₀ hs, mul_comm (√_)]

end Comparison

section Distribution

variable {α : Type*} {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
  [IsProbabilityMeasure μ'] {T : ∀ i, Ω i → PlaneTree α} {n : ℕ → ℕ} {c : ℕ → ℝ}
  {Z : Ω' → C(I, ℝ)}

/-- **Joint convergence of height and contour functions.** Let `T i` be a sequence of random plane
trees with at least `n i` vertices, almost surely, and let `n i * c i → ∞`. If the contour functions
multiplied by `c i` converge in distribution to `Z`, the pairs of the height function and the
contour function, both multiplied by `c i`, converge in distribution to `(Z, Z)`. -/
theorem tendstoInDistribution_smul_heightFunction_prodMk_smul_contourFunction
    (hC : TendstoInDistribution (fun i ω ↦ c i • (T i ω).contourFunction) atTop Z μ μ')
    (hH : ∀ i, AEMeasurable (fun ω ↦ c i • (T i ω).heightFunction) (μ i))
    (hsize : ∀ᶠ i in atTop, ∀ᵐ ω ∂μ i, n i ≤ (T i ω).size)
    (hc : Tendsto (fun i ↦ n i * c i) atTop atTop) :
    TendstoInDistribution
      (fun i ω ↦ (c i • (T i ω).heightFunction, c i • (T i ω).contourFunction)) atTop
      (fun ω ↦ (Z ω, Z ω)) μ μ' :=
  hC.prodMk_of_tendstoInProbability_dist hH <|
    tendstoInProbability_dist_smul_heightFunction_smul_contourFunction
      (.of_forall hC.forall_aemeasurable) hC.isTightMeasureSet_range_map hsize hc

end Distribution

section Mirror

variable {ι : Type*} {P : ι → Measure (PlaneTree Unit)} {c : ι → ℝ}

/-- **Tightness of contour functions from their beginning.** If laws of plane trees are invariant
under mirror images and `a ≥ 1/2`, the laws of the rescaled contour functions are tight as soon as
the laws of the rescaled contour functions stopped at the time `a` are. -/
theorem isTightMeasureSet_range_map_smul_contourFunction_of_stopAt
    (hP : ∀ i, (P i).map mirror = P i) {a : I} (ha : (1 / 2 : ℝ) ≤ a)
    (h : IsTightMeasureSet
      (range fun i ↦ (P i).map fun t ↦ stopAt a (c i • t.contourFunction))) :
    IsTightMeasureSet (range fun i ↦ (P i).map fun t ↦ c i • t.contourFunction) := by
  have hC (i : ι) : Measurable fun t : PlaneTree Unit ↦ c i • t.contourFunction :=
    measurable_from_top
  have hS : Measurable fun f : C(I, ℝ) ↦ stopAt a (f.comp ⟨σ, continuous_symm⟩) :=
    ((continuous_stopAt a).comp (ContinuousMap.continuous_precomp _)).measurable
  -- The reversed contour function is the contour function of the mirror image.
  have hrev (i : ι) :
      (P i).map (fun t ↦ stopAt a ((c i • t.contourFunction).comp ⟨σ, continuous_symm⟩)) =
        (P i).map fun t ↦ stopAt a (c i • t.contourFunction) := by
    conv_rhs => rw [← hP i, Measure.map_map measurable_from_top measurable_from_top]
    simp only [Function.comp_def, contourFunction_mirror, ContinuousMap.smul_comp]
  refine (isTightMeasureSet_iff_map_stopAt_and_map_stopAt_comp_symm ha).2 ⟨?_, ?_⟩
  · rw [← range_comp]
    simpa only [Function.comp_def, Measure.map_map (continuous_stopAt a).measurable (hC _)] using h
  · rw [← range_comp]
    simpa only [Function.comp_def, Measure.map_map hS (hC _), hrev] using h

/-- **From height functions before every time `a < 1` to contour functions.** Let `P i` be laws of
plane trees invariant under mirror images, of trees with at least `n i` vertices, almost surely, and
let `n i * c i → ∞`. Let `X i` be random paths which converge in distribution. If for every `a < 1`
the uniform distance on `[0, a]` between `X i` and the height function multiplied by `c i` tends to
`0` in probability, the uniform distance on `[0, 1]` between `X i` and the contour function
multiplied by `c i` tends to `0` in probability. -/
theorem tendstoInProbability_dist_smul_contourFunction_of_forall_stopAt
    {P : ℕ → Measure (PlaneTree Unit)} [∀ i, IsProbabilityMeasure (P i)] {n : ℕ → ℕ} {c : ℕ → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ℕ → PlaneTree Unit → C(I, ℝ)} {Z : Ω' → C(I, ℝ)} (hP : ∀ i, (P i).map mirror = P i)
    (hsize : ∀ᶠ i in atTop, ∀ᵐ t ∂P i, n i ≤ t.size) (hc : Tendsto (fun i ↦ n i * c i) atTop atTop)
    (hX : TendstoInDistribution X atTop Z P μ')
    (hH : ∀ a < 1, TendstoInProbability P
      (fun i t ↦ dist (stopAt a (c i • t.heightFunction)) (stopAt a (X i t))) atTop 0) :
    TendstoInProbability P (fun i t ↦ dist (c i • t.contourFunction) (X i t)) atTop 0 := by
  have hmeas (Y : ℕ → PlaneTree Unit → C(I, ℝ)) (i : ℕ) : AEMeasurable (Y i) (P i) :=
    measurable_from_top.aemeasurable
  have hXa (a : I) := hX.continuous_comp (continuous_stopAt a)
  -- Before every time `a < 1`, the contour functions follow the height functions, hence `X`.
  have hC (a : I) (ha : a < 1) : TendstoInProbability P
      (fun i t ↦ dist (stopAt a (c i • t.contourFunction)) (stopAt a (X i t))) atTop 0 := by
    obtain ⟨a', haa', ha'⟩ := exists_between ha
    have h := (tendstoInProbability_dist_stopAt_smul_heightFunction_smul_contourFunction
      haa' (.of_forall (hmeas _)) ((hXa a').of_tendstoInProbability_dist (hmeas _)
        (hH a' ha')).isTightMeasureSet_range_map hsize hc).add (hH a ha)
    rw [add_zero] at h
    refine h.of_dist_le (.of_forall fun i ↦ .of_forall fun t ↦ ?_)
    simp only [Real.dist_eq, sub_zero]
    exact abs_le_abs_of_nonneg dist_nonneg (dist_triangle_left _ _ _)
  -- So they are tight before the time `1 / 2`, and on `[0, 1]` by the invariance under mirroring.
  have h2 : half < 1 := Subtype.coe_lt_coe.1 (by norm_num [coe_half])
  have h := ((hXa _).of_tendstoInProbability_dist (hmeas _) (hC _ h2)).isTightMeasureSet_range_map
  exact (isTightMeasureSet_range_map_smul_contourFunction_of_stopAt hP coe_half.ge
    h).tendstoInProbability_dist_of_forall_stopAt hX.isTightMeasureSet_range_map
      (.of_forall (hmeas _)) (.of_forall (hmeas _)) hC

/-- **Joint convergence from height functions before every time `a < 1`.** Let `P i` be laws of
plane trees invariant under mirror images, of trees with at least `n i` vertices, almost surely, and
let `n i * c i → ∞`. Let `X i` be random paths, for instance the rescaled Łukasiewicz paths, which
converge in distribution to `Z`. If for every `a < 1` the uniform distance on `[0, a]` between
`κ • X i` and the height function multiplied by `c i` tends to `0` in probability, then `X i`, the
height function and the contour function, the last two multiplied by `c i`, converge jointly in
distribution to `(Z, κ • Z, κ • Z)`. -/
theorem
    tendstoInDistribution_prodMk_prodMk_smul_heightFunction_smul_contourFunction_of_forall_stopAt
    {P : ℕ → Measure (PlaneTree Unit)} [∀ i, IsProbabilityMeasure (P i)] {n : ℕ → ℕ} {c : ℕ → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ℕ → PlaneTree Unit → C(I, ℝ)} {Z : Ω' → C(I, ℝ)} {κ : ℝ}
    (hP : ∀ i, (P i).map mirror = P i) (hsize : ∀ᶠ i in atTop, ∀ᵐ t ∂P i, n i ≤ t.size)
    (hc : Tendsto (fun i ↦ n i * c i) atTop atTop) (hX : TendstoInDistribution X atTop Z P μ')
    (hH : ∀ a < 1, TendstoInProbability P
      (fun i t ↦ dist (stopAt a (c i • t.heightFunction)) (stopAt a (κ • X i t))) atTop 0) :
    TendstoInDistribution
      (fun i t ↦ (X i t, c i • t.heightFunction, c i • t.contourFunction)) atTop
      (fun ω ↦ (Z ω, κ • Z ω, κ • Z ω)) P μ' := by
  have hκX := hX.continuous_comp (continuous_const_smul κ)
  have hC := tendstoInProbability_dist_smul_contourFunction_of_forall_stopAt hP hsize
    hc hκX hH
  have hmeas (Y : ℕ → PlaneTree Unit → C(I, ℝ)) (i : ℕ) : AEMeasurable (Y i) (P i) :=
    measurable_from_top.aemeasurable
  -- The contour functions converge, so the height functions follow them on the whole of `[0, 1]`.
  have hCZ := hκX.of_tendstoInProbability_dist (hmeas fun i t ↦ c i • t.contourFunction) hC
  have hHC := tendstoInProbability_dist_smul_heightFunction_smul_contourFunction
    (.of_forall (hmeas _)) hCZ.isTightMeasureSet_range_map hsize hc
  have h := hHC.add hC
  rw [add_zero] at h
  refine (hX.continuous_comp (g := fun x ↦ (x, κ • x, κ • x)) (by fun_prop)
    ).of_tendstoInProbability_dist (fun i ↦ measurable_from_top.aemeasurable) <|
      h.of_dist_le (.of_forall fun i ↦ .of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, Real.dist_eq, sub_zero, Prod.dist_eq, dist_self]
  refine abs_le_abs_of_nonneg (le_max_left _ _) (max_le (by positivity) (max_le ?_ ?_))
  · exact dist_triangle _ _ _
  · exact le_add_of_nonneg_left dist_nonneg

end Mirror

end PlaneTree

end TauCeti
