/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Limit
public import TauCeti.Probability.GaltonWatson.ConditionedTree

/-!
# Height and contour functions of conditioned Bienaymé–Galton–Watson trees

For Bienaymé–Galton–Watson trees conditioned to have `n` vertices, tightness of the contour
functions divided by `√n` on `[0, a]`, for one `a ≥ 1/2`, gives the uniform comparison with the
height functions on the whole of `[0, 1]`. The condition that the number of vertices times the
scaling factor tends to infinity is needed: a tree that does not grow keeps the same distance
between its two functions.

For the same trees, the joint limit of the Łukasiewicz paths, the height functions and the contour
functions follows from the limit of the Łukasiewicz paths and from the comparison of the heights
with these paths before every time `a < 1`. For general random trees, whose laws need not be
invariant under mirror images, the heights before every time `a < 1` do not determine the limit of
the contour functions: a long line visited at the end is a counterexample.
-/

public section

open Filter MeasureTheory Set TauCeti.PlaneTree Topology unitInterval

namespace TauCeti.Examples.InterpolatedLimit

/-- The comparison for conditioned Bienaymé–Galton–Watson trees, for every offspring law. -/
example (ν : Measure ℕ) {a : I} (ha : (1 / 2 : ℝ) ≤ a)
    (h : IsTightMeasureSet (range fun n : ℕ ↦
      (ν.sizeConditionedLaw n).map fun t ↦ stopAt a ((√n)⁻¹ • t.contourFunction))) :
    TendstoInProbability (fun n : ℕ ↦ ν.sizeConditionedLaw n)
      (fun n t ↦ dist ((√n)⁻¹ • t.heightFunction) ((√n)⁻¹ • t.contourFunction)) atTop 0 := by
  refine tendstoInProbability_dist_smul_heightFunction_smul_contourFunction (n := id)
    (.of_forall fun n ↦ measurable_from_top.aemeasurable)
    (isTightMeasureSet_range_map_smul_contourFunction_of_stopAt (by simp) ha h)
    (.of_forall fun n ↦ (ν.ae_size_eq_sizeConditionedLaw n).mono fun t ht ↦ ht.ge) ?_
  simpa [← div_eq_mul_inv, Real.div_sqrt, Function.comp_def] using
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- For the constant sequence of the line with three vertices and scaling factors `1`, the distance
between the height function and the contour function does not tend to `0`: at the time `2 / 3`, the
height function is at the last vertex, at height `2`, and the contour function is already below. -/
example : ¬ TendstoInProbability (fun _ : ℕ ↦ Measure.dirac ())
    (fun _ _ ↦ dist ((1 : ℝ) • (node () [node () [leaf ()]]).heightFunction)
      ((1 : ℝ) • (node () [node () [leaf ()]]).contourFunction)) atTop 0 := by
  have hne : (node () [node () [leaf ()]]).heightFunction ≠
      (node () [node () [leaf ()]]).contourFunction := by
    intro h
    have h := DFunLike.congr_fun h ⟨2 / 3, by norm_num, by norm_num⟩
    rw [heightFunction_apply_of_mul_eq (k := 2) _ (by norm_num), contourFunction_eq_interpolate,
      interpolate_apply_of_mem_Icc (k := 2) _ (by constructor <;> norm_num)] at h
    norm_num at h
  intro h
  have hd := dist_pos.2 hne
  have := tendstoInProbability_iff_dist.1 h _ hd
  simp [abs_of_pos hd] at this

/-- The laws of the contour functions of this constant sequence are tight, so only the condition on
the scaling factors fails. -/
example : IsTightMeasureSet (range fun _ : ℕ ↦ (Measure.dirac ()).map fun _ ↦
    (1 : ℝ) • (node () [node () [leaf ()]]).contourFunction) := by
  rw [range_const]
  exact isTightMeasureSet_singleton

/-- **Łukasiewicz paths, height functions and contour functions of conditioned
Bienaymé–Galton–Watson trees.** Along sizes `n i → ∞` for which the conditioned law is a probability
measure, suppose that the Łukasiewicz path `W` divided by `sd √n` converges in distribution to `Z`,
and that before every time `a < 1` the heights are close to `(2 / sd²) W` in probability, at the
scale `√n`. Then `W / (sd √n)`, `H / √n` and `C / √n` converge jointly to
`(Z, (2 / sd) Z, (2 / sd) Z)`. -/
example (ν : Measure ℕ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    [∀ i, IsProbabilityMeasure (ν.sizeConditionedLaw (n i))] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → C(I, ℝ)} {sd : ℝ}
    (hW : TendstoInDistribution (fun i (t : PlaneTree Unit) ↦
      interpolate (n i) fun k ↦ (sd * √(n i))⁻¹ * t.degrees.lukasiewiczPath k) atTop Z
      (fun i ↦ ν.sizeConditionedLaw (n i)) μ)
    (hH : ∀ a < (1 : ℝ), ∀ ε > 0, Tendsto (fun i ↦ ν.sizeConditionedLaw (n i) {t | ∃ k : ℕ,
      (k : ℝ) ≤ a * n i ∧ ε * √(n i) < |t.heights.getD k 0 - 2 / sd ^ 2 *
        t.degrees.lukasiewiczPath k|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun i (t : PlaneTree Unit) ↦
      (interpolate (n i) fun k ↦ (sd * √(n i))⁻¹ * t.degrees.lukasiewiczPath k,
        (√(n i))⁻¹ • t.heightFunction, (√(n i))⁻¹ • t.contourFunction)) atTop
      (fun ω ↦ (Z ω, (2 / sd) • Z ω, (2 / sd) • Z ω)) (fun i ↦ ν.sizeConditionedLaw (n i)) μ := by
  have hsize (i : ℕ) := ν.ae_size_eq_sizeConditionedLaw (n i)
  refine
    tendstoInDistribution_prodMk_prodMk_smul_heightFunction_smul_contourFunction_of_forall_stopAt
    (by simp) (.of_forall fun i ↦ (hsize i).mono fun t ht ↦ ht.ge) ?_ hW fun a ha ↦ ?_
  · simpa [← div_eq_mul_inv, Real.div_sqrt, Function.comp_def] using
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  obtain ⟨a', haa', ha'⟩ := exists_between (Subtype.coe_lt_coe.2 ha)
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hH a' ha' (ε / 2) (half_pos hε)) (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hn).eventually_ge_atTop (1 / (a' - a)),
    hn.eventually_gt_atTop 0] with i hi hi0
  have hs : 0 < √(n i : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hi0)
  rw [Function.comp_apply, div_le_iff₀ (sub_pos.2 haa')] at hi
  refine measure_mono_ae ((hsize i).mono fun t ht hdist ↦ ?_)
  -- If all heights up to `a' n` are close to the path, so are the interpolations before `a`.
  contrapose hdist with hk
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hk
  rw [mem_ofPred_eq, not_le, Real.dist_eq, sub_zero, abs_dist]
  refine ((ContinuousMap.dist_le (half_pos hε).le).2 fun s ↦ ?_).trans_lt (half_lt_self hε)
  rw [stopAt_apply, stopAt_apply, heightFunction_eq_interpolate, ht, ← interpolate_const_mul,
    ← interpolate_const_mul, Real.dist_eq]
  refine abs_interpolate_apply_sub_interpolate_apply_le fun k _ hks ↦ ?_
  have hsa : (n i : ℝ) * (min s a : I) ≤ n i * a :=
    mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 (min_le_right s a)) (n i).cast_nonneg
  have hkn := hk k (by linarith [(abs_lt.1 hks).1])
  calc _ = |(√(n i))⁻¹ * (t.heights.getD k 0 - 2 / sd ^ 2 * t.degrees.lukasiewiczPath k)| := by
        congr 1; rw [mul_inv]; ring
    _ ≤ ε / 2 := by
        rwa [abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs, mul_comm (√_)]

/-- The root has `m ^ 2` childless children, followed by a child from which a line of `m` further
vertices starts. -/
def lateLine (m : ℕ) : PlaneTree Unit :=
  node () (List.replicate (m ^ 2) (leaf ()) ++ [(fun t ↦ node () [t])^[m] (leaf ())])

theorem lateLine_def (m : ℕ) : lateLine m =
    node () (List.replicate (m ^ 2) (leaf ()) ++ [(fun t ↦ node () [t])^[m] (leaf ())]) := (rfl)

theorem size_lateLine (m : ℕ) : (lateLine m).size = m ^ 2 + m + 2 := by
  have h : ((fun t ↦ node () [t])^[m] (leaf ())).size = m + 1 := by
    induction m <;> simp_all [Function.iterate_succ_apply', add_comm]
  simp [lateLine_def, h]
  ring

theorem le_height_lateLine (m : ℕ) : m ≤ (lateLine m).height := by
  have h : ((fun t ↦ node () [t])^[m] (leaf ())).height = m := by
    induction m <;> simp_all [Function.iterate_succ_apply']
  have hf (n : ℕ) : m ≤ (List.replicate n 1).foldr max (m + 1) := by
    induction n <;> simp_all [List.replicate_succ]
  simpa [lateLine_def, h] using hf _

theorem heights_getD_lateLine_le_one {m k : ℕ} (hk : k ≤ m ^ 2) :
    (lateLine m).heights.getD k 0 ≤ 1 := by
  have h (n : ℕ) : PlaneForest.heights (List.replicate n (leaf ())) = List.replicate n 0 := by
    induction n <;> simp_all [List.replicate_succ]
  obtain _ | k := k
  · exact ((lateLine m).heights_getD_le 0).trans zero_le_one
  · simp [lateLine_def, h, List.getElem?_append_left, Nat.lt_of_succ_le hk]

/-- The invariance under mirror images is needed. For the trees `lateLine m`, with the scaling
factors `1 / m`, the height functions tend to `0` uniformly before every time `a < 1`. -/
example {a : I} (ha : a < 1) : Tendsto
    (fun m : ℕ ↦ stopAt a ((m : ℝ)⁻¹ • (lateLine m).heightFunction)) atTop (𝓝 0) := by
  have ha' : (0 : ℝ) < 1 - a := sub_pos.2 (Subtype.coe_lt_coe.2 ha)
  refine squeeze_zero_norm' ?_ tendsto_inv_atTop_nhds_zero_nat
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / (1 - a : ℝ)),
    eventually_ge_atTop 1] with m hm hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  rw [div_le_iff₀ ha'] at hm
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ ?_
  rw [stopAt_apply, heightFunction_eq_interpolate, ← interpolate_const_mul,
    ← mem_closedBall_zero_iff]
  refine (convex_closedBall _ _).interpolate_apply_mem fun k _ hk ↦ ?_
  have hsa : ((min s a : I) : ℝ) ≤ a := Subtype.coe_le_coe.2 (min_le_right s a)
  have hkm : k ≤ m ^ 2 := by
    rw [size_lateLine] at hk
    have h1 := mul_le_mul_of_nonneg_left hsa (m ^ 2 + m + 2 : ℕ).cast_nonneg
    have h2 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) m)
    have h4 : (k : ℝ) < ((m ^ 2 + m + 2 : ℕ) : ℝ) * a + 1 := by linarith [(abs_lt.1 hk).1]
    push_cast at h4
    have h5 : (k : ℝ) < m ^ 2 + 1 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h5)
  rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Real.norm_natCast, Real.norm_natCast]
  exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast heights_getD_lateLine_le_one hkm)

/-- The contour functions of these trees, with the same scaling factors, do not tend to `0`: the
line at the end is visited at times close to `1`. -/
example : ¬ Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ • (lateLine m).contourFunction) atTop (𝓝 0) := by
  intro h
  obtain ⟨m, hm, hm0⟩ := (((tendsto_zero_iff_norm_tendsto_zero.1 h).eventually_lt_const
    one_pos).and (eventually_gt_atTop 0)).exists
  rw [norm_smul, norm_inv, Real.norm_natCast, norm_contourFunction,
    inv_mul_lt_iff₀ (by exact_mod_cast hm0), mul_one] at hm
  exact (le_height_lateLine m).not_gt (by exact_mod_cast hm)

end TauCeti.Examples.InterpolatedLimit
