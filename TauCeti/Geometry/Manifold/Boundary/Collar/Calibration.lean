/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.ContMDiffMap.Radius
import TauCeti.Geometry.Manifold.Diffeomorph.Family
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Solving for the depth of a collar

To compare two collars of a noncompact boundary `B`, one measures the depth of a point `c (x, t)` of
the first collar by its depth in the second one, divided by a positive function `θ` of the base
point `y (x, t)` of `c (x, t)` in the second collar. This file contains the analysis on `B × ℝ` that
makes the measured depth a new parameter of the segments of `c`, on an interval which does not
depend on `x`.

Let `r (x, t)` be the unscaled depth and let `θ = h ∘ w` for a function `h` on the line and a proper
function `w` on `B`; write `q (x, t) = w (y (x, t))`. The equation to solve for `t` is
`r (x, t) = g h (q (x, t))`. If `r` increases in `t` at a rate of at least `m x`, and `h` and its
derivative are small compared to `m x` at the values of `q (x, ·)`, the difference of the two sides
increases in `t`, so the solution `t = T (x, g)` is unique, and it is smooth by the inverse function
theorem. The function `h` can be found because `w` is proper: only the points of a compact set
restrict the value of `h` at a given point of the line.

## Main results

* `TauCeti.exists_contDiff_clamp`: a smooth function on the line which is the identity on `[-a, a]`,
  bounded by `2 a` and has derivative in `[0, 1]`.
* `TauCeti.exists_contDiff_forall_le_of_isCompact`: a positive smooth function on the line which is
  small, together with its derivative, compared to a positive function on `B`, along a function on
  `B` with compact sublevel sets.
* `TauCeti.exists_contMDiff_depth_solution`: the smooth solution `T` of `r (x, t) = g h (q (x, t))`.
* `TauCeti.exists_contMDiff_depth_normalization`: after rescaling the depth by a positive smooth
  function of `x`, a function with positive derivative in the depth at `0` has derivative bounded
  below on the whole line, up to changing it away from `[-1 / 4, 1 / 4]`.
-/

public section

noncomputable section

open Function Set Topology Filter

open scoped Manifold ContDiff

namespace TauCeti

/-! ### Two smooth functions on the line -/

private theorem contDiff_intervalIntegral {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun t ↦ ∫ s in (0 : ℝ)..t, f s :=
  (intervalIntegral.contDiff_parametric_primitive_of_contDiff (H := ℝ) (n := ⊤)
    (f := fun _ s ↦ f s) (hf.comp contDiff_snd) 0).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

/-- For `0 < a` there is a smooth function on the line which is the identity on `[-a, a]`, is
bounded by `2 a`, and has derivative between `0` and `1`. -/
theorem exists_contDiff_clamp {a : ℝ} (ha : 0 < a) :
    ∃ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ ∧ (∀ t, |t| ≤ a → ξ t = t) ∧ (∀ t, |ξ t| ≤ 2 * a) ∧
      ∀ t, deriv ξ t ∈ Icc (0 : ℝ) 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨a, 2 * a, ha, by linarith⟩
  have hint (s t : ℝ) : IntervalIntegrable f MeasureTheory.volume s t :=
    f.continuous.intervalIntegrable s t
  have hzero {s t : ℝ} (h : ∀ x ∈ uIcc s t, 2 * a ≤ |x|) : ∫ x in s..t, f x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦
      f.zero_of_le_dist (by simpa [Real.dist_eq] using h x hx), intervalIntegral.integral_zero]
  have hle (t : ℝ) : |∫ s in (0 : ℝ)..t, f s| ≤ |t| := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := 0) (b := t)
      fun s _ ↦ (Real.norm_of_nonneg (f.nonneg (x := s))).trans_le f.le_one
  refine ⟨fun t ↦ ∫ s in (0 : ℝ)..t, f s, contDiff_intervalIntegral f.contDiff, fun t ht ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · have h : ∫ s in (0 : ℝ)..t, f s = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ f.one_of_mem_closedBall <| by
        have := abs_sub_left_of_mem_uIcc hs
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
        simpa using this.trans (by simpa using ht)
    simpa using h
  · rcases le_or_gt |t| (2 * a) with ht | ht
    · exact (hle t).trans ht
    -- Beyond `± 2 a` the function is constant.
    obtain ⟨b, hb, hbt⟩ : ∃ b, |b| = 2 * a ∧ ∀ x ∈ uIcc b t, 2 * a ≤ |x| := by
      rcases lt_abs.1 ht with h | h
      · refine ⟨2 * a, abs_of_pos (by linarith), fun x hx ↦ ?_⟩
        rw [uIcc_of_le h.le] at hx
        exact hx.1.trans (le_abs_self x)
      · refine ⟨-(2 * a), by rw [abs_neg, abs_of_pos (by linarith)], fun x hx ↦ ?_⟩
        rw [uIcc_of_ge (by linarith)] at hx
        exact (le_neg_of_le_neg hx.2).trans (neg_le_abs x)
    dsimp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 b) (hint b t), hzero hbt,
      add_zero, ← hb]
    exact hle b
  · rw [f.continuous.deriv_integral]
    exact ⟨f.nonneg, f.le_one⟩

/-- Let `w` be a function with compact sublevel sets and `m` a positive continuous function on a
space `B`. There is a positive smooth function `h` on the line with `h u ≤ m x` and
`|h' u| ≤ m x` whenever `w x ≤ u + 1`. -/
theorem exists_contDiff_forall_le_of_isCompact {B : Type*} [TopologicalSpace B] {w m : B → ℝ}
    (hw : ∀ c, IsCompact {x | w x ≤ c}) (hm : Continuous m) (hm0 : ∀ x, 0 < m x) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ u, 0 < h u) ∧
      ∀ x u, w x ≤ u + 1 → h u ≤ m x ∧ |deriv h u| ≤ m x := by
  have hbound (c : ℝ) : ∃ δ, 0 < δ ∧ ∀ x, w x ≤ c → δ ≤ m x := by
    rcases {x | w x ≤ c}.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx ↦ (eq_empty_iff_forall_notMem.1 he x hx).elim⟩
    · obtain ⟨x₀, -, hx₀⟩ := (hw c).exists_isMinOn hne hm.continuousOn
      exact ⟨m x₀, hm0 x₀, fun x hx ↦ hx₀ hx⟩
  -- A smooth function below `m` on the sublevel sets, and its averages over unit intervals.
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ) (M := ℝ)
    (n := (⊤ : ℕ∞)) (t := fun u ↦ {c : ℝ | 0 < c ∧ ∀ x, w x ≤ u + 2 → c ≤ m x})
    (fun u ↦ OrdConnected.convex ⟨fun a ha b hb c hc ↦
      ⟨ha.1.trans_le hc.1, fun x hx ↦ hc.2.trans (hb.2 x hx)⟩⟩)
    (fun u ↦ by
      obtain ⟨δ, hδ, h⟩ := hbound (u + 3)
      refine ⟨δ, ?_⟩
      filter_upwards [eventually_lt_nhds (lt_add_one u)] with v hv
      exact ⟨hδ, fun x hx ↦ h x (by linarith)⟩)
  have hgs : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1 g.contMDiff
  have hint (s t : ℝ) : IntervalIntegrable g MeasureTheory.volume s t :=
    hgs.continuous.intervalIntegrable s t
  let G (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, g s
  have hG : ContDiff ℝ ∞ G := contDiff_intervalIntegral hgs
  have hGd (t : ℝ) : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hint 0 t)
      hgs.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hgs.continuous.continuousAt
  have hGsub (u : ℝ) : G (u + 1) - G u = ∫ s in u..u + 1, g s :=
    intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)
  refine ⟨fun u ↦ G (u + 1) - G u, (hG.comp (contDiff_id.add contDiff_const)).sub hG,
    fun u ↦ ?_, fun x u hxu ↦ ⟨?_, ?_⟩⟩
  · dsimp only
    rw [hGsub]
    exact intervalIntegral.intervalIntegral_pos_of_pos (hint _ _) (fun s ↦ (hg s).1) (lt_add_one u)
  · dsimp only
    rw [hGsub]
    calc ∫ s in u..u + 1, g s ≤ ∫ _ in u..u + 1, m x :=
          intervalIntegral.integral_mono_on (lt_add_one u).le (hint _ _)
            intervalIntegrable_const fun s hs ↦ (hg s).2 x (by linarith [hs.1])
      _ = m x := by simp
  · have hd : HasDerivAt (fun u ↦ G (u + 1) - G u) (g (u + 1) - g u) u :=
      ((hGd (u + 1)).comp_add_const u 1).sub (hGd u)
    have h₀ := hg u
    have h₁ := hg (u + 1)
    have h₀' := h₀.2 x (by linarith)
    have h₁' := h₁.2 x (by linarith)
    rw [hd.deriv, abs_le]
    exact ⟨by linarith [h₁.1], by linarith [h₀.1]⟩

/-! ### Solving for the depth -/

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B] {k : ℕ∞}

/-- **Solving for the depth.** Let `r` and `q` be `C^k` functions on `B × ℝ`, `1 ≤ k ≤ ∞`, and `h` a
positive smooth function on the line. Suppose that `r` vanishes on the zero slice and increases in
`t` at a rate of at least `m x > 0`, that `q` changes in `t` at a rate of at most `1`, and that `h`
and its derivative are at most `m x / 4` at the values of `q (x, ·)`. Then the equation
`r (x, t) = g h (q (x, t))` has for `|g| ≤ 1` a unique solution `t = T (x, g)`. The function `T` is
`C^k`, and for `|g| < 1` it increases in `g`, is nonnegative if `g` is, and satisfies
`|T (x, g)| ≤ |g| / 4`. -/
theorem exists_contMDiff_depth_solution [CompleteSpace E] [IsManifold I ∞ B]
    [BoundarylessManifold I B] {r q : B × ℝ → ℝ} {h : ℝ → ℝ} {m : B → ℝ} (hk : 1 ≤ k)
    (hr : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k r) (hq : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k q)
    (hh : ContDiff ℝ ∞ h) (hh0 : ∀ u, 0 < h u) (hm : ∀ x, 0 < m x) (hr0 : ∀ x, r (x, 0) = 0)
    (hrd : ∀ x t, m x ≤ deriv (fun t ↦ r (x, t)) t)
    (hqd : ∀ x t, |deriv (fun t ↦ q (x, t)) t| ≤ 1)
    (hhm : ∀ x t, h (q (x, t)) ≤ m x / 4 ∧ |deriv h (q (x, t))| ≤ m x / 4) :
    ∃ T : B × ℝ → ℝ, ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k T ∧
      (∀ x g, |g| ≤ 1 → ∀ t, r (x, t) = g * h (q (x, t)) ↔ T (x, g) = t) ∧
      ∀ x g, |g| < 1 → |T (x, g)| ≤ |g| / 4 ∧ (0 ≤ g → 0 ≤ T (x, g)) ∧
        0 < deriv (fun g ↦ T (x, g)) g := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (one_pos.trans_le hk).ne'
  have hk1 : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  have hkt : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have : IsManifold I k B := .of_le hkt
  obtain ⟨ζ, hζ, hζ1, hζ2, -⟩ := exists_contDiff_clamp one_pos
  have hrd' (x t) : HasDerivAt (fun t ↦ r (x, t)) (deriv (fun t ↦ r (x, t)) t) t :=
    (hr (x, t)).hasDerivAt_deriv_slice_snd hk0
  have hqd' (x t) : HasDerivAt (fun t ↦ h (q (x, t)))
      (deriv h (q (x, t)) * deriv (fun t ↦ q (x, t)) t) t :=
    ((hh.differentiable (by simp) _).hasDerivAt).comp t
      ((hq (x, t)).hasDerivAt_deriv_slice_snd hk0)
  have hhq (x t) : |deriv h (q (x, t)) * deriv (fun t ↦ q (x, t)) t| ≤ m x / 4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hqd x t)).trans (hhm x t).2
  -- The difference of the two sides, for the parameter `g` replaced by a bounded function of `g`.
  let f (z : (B × ℝ) × ℝ) : ℝ := r (z.1.1, z.2) - ζ z.1.2 * h (q (z.1.1, z.2))
  have hf : ContMDiff ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ) k f := by
    have hp : ContMDiff ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) k
        fun z : (B × ℝ) × ℝ ↦ (z.1.1, z.2) := contMDiff_fst.fst.prodMk contMDiff_snd
    exact (hr.comp hp).sub (((hζ.of_le hkt).contMDiff.comp contMDiff_fst.snd).mul
      ((hh.of_le hkt).contMDiff.comp (hq.comp hp)))
  have hfd (z : B × ℝ) (t : ℝ) : HasDerivAt (fun t ↦ f (z, t))
      (deriv (fun t ↦ r (z.1, t)) t -
        ζ z.2 * (deriv h (q (z.1, t)) * deriv (fun t ↦ q (z.1, t)) t)) t :=
    (hrd' z.1 t).sub ((hqd' z.1 t).const_mul (ζ z.2))
  have hfm (z : B × ℝ) (t : ℝ) : m z.1 / 2 ≤ deriv (fun t ↦ f (z, t)) t := by
    rw [(hfd z t).deriv]
    have h₁ : |ζ z.2 * (deriv h (q (z.1, t)) * deriv (fun t ↦ q (z.1, t)) t)| ≤
        2 * (m z.1 / 4) := by
      rw [abs_mul]
      exact mul_le_mul (by simpa using hζ2 z.2) (hhq z.1 t) (abs_nonneg _) (by norm_num)
    linarith [hrd z.1 t, (abs_le.1 h₁).2]
  have hfpos (z : B × ℝ) (t : ℝ) : 0 < deriv (fun t ↦ f (z, t)) t :=
    (half_pos (hm z.1)).trans_le (hfm z t)
  have hfsurj (z : B × ℝ) : Surjective fun t ↦ f (z, t) := by
    have hdiff : Differentiable ℝ fun t ↦ f (z, t) := fun t ↦ (hfd z t).differentiableAt
    have hmz : 0 < m z.1 / 2 := half_pos (hm z.1)
    refine hdiff.continuous.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (f (z, 0))
        (tendsto_id.const_mul_atTop hmz))
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := mul_sub_le_image_sub_of_le_deriv hdiff (hfm z) ht
      simp only [id_eq, sub_zero] at this ⊢
      linarith
    · refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_right atBot (f (z, 0))
        (tendsto_id.const_mul_atBot hmz))
      filter_upwards [eventually_le_atBot 0] with t ht
      have := mul_sub_le_image_sub_of_le_deriv hdiff (hfm z) ht
      simp only [id_eq, zero_sub] at this ⊢
      linarith
  obtain ⟨S, hS, hfS, hSf⟩ := exists_contMDiff_inverse_slices_of_deriv_pos hf hk1 hfpos hfsurj
  let T (z : B × ℝ) : ℝ := S (z, 0)
  have hT : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k T := hS.comp (contMDiff_id.prodMk contMDiff_const)
  have hTiff (x : B) (g : ℝ) (hg : |g| ≤ 1) (t : ℝ) :
      r (x, t) = g * h (q (x, t)) ↔ T (x, g) = t := by
    have hft : f ((x, g), t) = r (x, t) - g * h (q (x, t)) := by simp only [f, hζ1 g hg]
    rw [← sub_eq_zero, ← hft]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [← hSf (x, g) t, h0]
    · rw [← h0]
      exact hfS (x, g) 0
  refine ⟨T, hT, hTiff, fun x g hg ↦ ⟨?_, fun hg0 ↦ ?_, ?_⟩⟩
  · -- Compare `m |T|` with `|r|`.
    have heq := (hTiff x g hg.le _).2 rfl
    have hdiff : Differentiable ℝ fun t ↦ r (x, t) := fun t ↦ (hrd' x t).differentiableAt
    have hmT : m x * |T (x, g)| ≤ |r (x, T (x, g))| := by
      rcases le_total 0 (T (x, g)) with h0 | h0
      · have := mul_sub_le_image_sub_of_le_deriv hdiff (hrd x) h0
        rw [hr0, sub_zero, sub_zero] at this
        rw [abs_of_nonneg h0]
        exact this.trans (le_abs_self _)
      · have := mul_sub_le_image_sub_of_le_deriv hdiff (hrd x) h0
        rw [hr0, zero_sub, zero_sub] at this
        rw [abs_of_nonpos h0]
        exact this.trans (neg_le_abs _)
    rw [heq, abs_mul, abs_of_pos (hh0 _)] at hmT
    have hle := hmT.trans (mul_le_mul_of_nonneg_left (hhm x _).1 (abs_nonneg g))
    refine le_of_mul_le_mul_left (hle.trans_eq ?_) (hm x)
    ring
  · -- At negative depths `r` is negative.
    by_contra! h0
    have h₁ := mul_sub_le_image_sub_of_le_deriv (fun t ↦ (hrd' x t).differentiableAt) (hrd x) h0.le
    rw [hr0, (hTiff x g hg.le _).2 rfl] at h₁
    have h₂ := mul_pos (hm x) (sub_pos.2 h0)
    have h₃ := mul_nonneg hg0 (hh0 (q (x, T (x, g)))).le
    linarith
  · -- Differentiate `r (x, T (x, g)) = g h (q (x, T (x, g)))`.
    have hTd : HasDerivAt (fun g ↦ T (x, g)) (deriv (fun g ↦ T (x, g)) g) g :=
      (hT (x, g)).hasDerivAt_deriv_slice_snd hk0
    have h₁ := (hrd' x (T (x, g))).comp g hTd
    have h₂ := (hasDerivAt_id' g).mul ((hqd' x (T (x, g))).comp g hTd)
    have hev : (fun t ↦ r (x, t)) ∘ (fun g ↦ T (x, g)) =ᶠ[𝓝 g]
        fun g ↦ g * ((fun t ↦ h (q (x, t))) ∘ fun g ↦ T (x, g)) g := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt_const hg] with g' hg'
      exact (hTiff x g' hg'.le _).2 rfl
    have heq := (h₁.congr_of_eventuallyEq hev.symm).unique h₂
    simp only [comp_apply, one_mul] at heq
    have hq4 := hhq x (T (x, g))
    have hgq : |g * (deriv h (q (x, T (x, g))) * deriv (fun t ↦ q (x, t)) (T (x, g)))| ≤
        m x / 4 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hg.le).trans hq4
    have hcoef : 0 < deriv (fun t ↦ r (x, t)) (T (x, g)) -
        g * (deriv h (q (x, T (x, g))) * deriv (fun t ↦ q (x, t)) (T (x, g))) := by
      linarith [hrd x (T (x, g)), (abs_le.1 hgq).2, hm x]
    refine pos_of_mul_pos_right (a := deriv (fun t ↦ r (x, t)) (T (x, g)) -
      g * (deriv h (q (x, T (x, g))) * deriv (fun t ↦ q (x, t)) (T (x, g)))) ?_ hcoef.le
    refine (hh0 (q (x, T (x, g)))).trans_eq ?_
    linarith

/-! ### Rescaling the depth -/

/-- **Normalizing the depth.** Let `F` and `Q` be `C^k` functions on `B × ℝ`, `1 ≤ k ≤ ∞`, for a
boundaryless Hausdorff σ-compact manifold `B`. Suppose that `F` has positive derivative in `t` on
the zero slice. Then for a positive smooth function `δ` on `B`, which can be
chosen below a given positive continuous function `η`, the functions `F (x, δ x t)` and
`Q (x, δ x t)` agree for `|t| ≤ 1 / 4` with `C^k` functions `r` and `q` on `B × ℝ` such that `r`
increases in `t` at a rate of at least `(δ x)²`, while `q` changes in `t` at a rate of at most `1`
and stays within distance `1` of `Q (x, 0)`. -/
theorem exists_contMDiff_depth_normalization [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ B] [T2Space B] [SigmaCompactSpace B] {F Q : B × ℝ → ℝ} {η : B → ℝ}
    (hk : 1 ≤ k) (hF : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k F)
    (hQ : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k Q)
    (hFd : ∀ x, 0 < deriv (fun t ↦ F (x, t)) 0) (hη : Continuous η) (hη0 : ∀ x, 0 < η x) :
    ∃ (δ : C^∞⟮I, B; 𝓘(ℝ), ℝ⟯) (r q : B × ℝ → ℝ), (∀ x, 0 < δ x) ∧ (∀ x, δ x < η x) ∧
      ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k r ∧ ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k q ∧
      (∀ x t, |t| ≤ 1 / 4 → r (x, t) = F (x, δ x * t) ∧ q (x, t) = Q (x, δ x * t)) ∧
      (∀ x t, δ x ^ 2 ≤ deriv (fun t ↦ r (x, t)) t) ∧
      (∀ x t, |deriv (fun t ↦ q (x, t)) t| ≤ 1) ∧ ∀ x t, |q (x, t) - Q (x, 0)| < 1 := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (one_pos.trans_le hk).ne'
  have hk1 : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  have hkt : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  let F' (z : B × ℝ) : ℝ := deriv (fun t ↦ F (z.1, t)) z.2
  let Q' (z : B × ℝ) : ℝ := deriv (fun t ↦ Q (z.1, t)) z.2
  have hF' : Continuous F' := (hF.of_le hk1).continuous_deriv_prodMk
  have hQ' : Continuous Q' := (hQ.of_le hk1).continuous_deriv_prodMk
  have hz : Continuous fun x : B ↦ (x, (0 : ℝ)) := .prodMk_left 0
  have hz' : Continuous fun z : B × ℝ ↦ (z.1, (0 : ℝ)) := hz.comp continuous_fst
  have hQ1 (x : B) : 0 < |Q' (x, 0)| + 1 := by positivity
  let U : Set (B × ℝ) := {z | F' (z.1, 0) / 2 < F' z ∧ |Q' z| < |Q' (z.1, 0)| + 1 ∧
    |Q z - Q (z.1, 0)| < 1}
  have hU : IsOpen U :=
    (isOpen_lt ((hF'.comp hz').div_const 2) hF').inter
      ((isOpen_lt hQ'.abs ((hQ'.comp hz').abs.add_const 1)).inter
        (isOpen_lt (hQ.continuous.sub (hQ.continuous.comp hz')).abs continuous_const))
  let ε (x : B) : ℝ := min (η x) (min (F' (x, 0) / 2) (|Q' (x, 0)| + 1)⁻¹)
  have hε : Continuous ε := hη.min (((hF'.comp hz).div_const 2).min
    (((hQ'.comp hz).abs.add_const 1).inv₀ fun x ↦ (hQ1 x).ne'))
  obtain ⟨δ, hδ, hδε, hδU⟩ := exists_contMDiffMap_closedBall_subset (I := I) (U := U) (v₀ := 0)
    (fun x ↦ hU.mem_nhds ⟨half_lt_self (hFd x), lt_add_one _, by simp⟩) hε.lowerSemicontinuous
    fun x ↦ lt_min (hη0 x) (lt_min (half_pos (hFd x)) (inv_pos.2 (hQ1 x)))
  obtain ⟨ξ, hξ, hξ1, hξ2, hξd⟩ := exists_contDiff_clamp (a := 1 / 4) (by norm_num)
  have hmem (x t) : (x, δ x * ξ t) ∈ U := hδU x _ <| by
    rw [mem_closedBall_zero_iff, norm_mul, Real.norm_of_nonneg (hδ x).le, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (hδ x).le ((hξ2 t).trans (by norm_num))
  have hδs : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k fun z : B × ℝ ↦ δ z.1 :=
    (δ.contMDiff.of_le hkt).comp contMDiff_fst
  have hξs : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k fun z : B × ℝ ↦ ξ z.2 :=
    (hξ.of_le hkt).contMDiff.comp contMDiff_snd
  have hp : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) k fun z : B × ℝ ↦ (z.1, δ z.1 * ξ z.2) :=
    contMDiff_fst.prodMk (hδs.mul hξs)
  have hξd' (t : ℝ) : HasDerivAt ξ (deriv ξ t) t := (hξ.differentiable (by simp) t).hasDerivAt
  have hcomp {G : B × ℝ → ℝ} (hG : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) k G) (x : B) (t : ℝ) :
      HasDerivAt (fun t ↦ G (x, δ x * ξ t))
        (deriv (fun t ↦ G (x, t)) (δ x * ξ t) * (δ x * deriv ξ t)) t :=
    HasDerivAt.comp (h₂ := fun t ↦ G (x, t)) t
      ((hG (x, δ x * ξ t)).hasDerivAt_deriv_slice_snd hk0) ((hξd' t).const_mul (δ x))
  refine ⟨δ, fun z ↦ F (z.1, δ z.1 * ξ z.2) + δ z.1 ^ 2 * (z.2 - ξ z.2),
    fun z ↦ Q (z.1, δ z.1 * ξ z.2), hδ, fun x ↦ (hδε x).trans_le (min_le_left _ _),
    (hF.comp hp).add ((hδs.pow 2).mul (contMDiff_snd.sub hξs)), hQ.comp hp,
    fun x t ht ↦ ?_, fun x t ↦ ?_, fun x t ↦ ?_, fun x t ↦ (hmem x t).2.2⟩
  · simp only [hξ1 t ht, sub_self, mul_zero, add_zero, and_self]
  · have hd := (hcomp hF x t).add (((hasDerivAt_id' t).sub (hξd' t)).const_mul (δ x ^ 2))
    have hd' := hd.deriv
    have h₁ : δ x < deriv (fun t ↦ F (x, t)) (δ x * ξ t) :=
      ((hδε x).trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans (hmem x t).1
    refine le_of_le_of_eq ?_ hd'.symm
    have h₂ : δ x * (δ x * deriv ξ t) ≤
        deriv (fun t ↦ F (x, t)) (δ x * ξ t) * (δ x * deriv ξ t) :=
      mul_le_mul_of_nonneg_right h₁.le (mul_nonneg (hδ x).le (hξd t).1)
    linarith
  · have h₁ : |deriv (fun t ↦ Q (x, t)) (δ x * ξ t)| ≤ |Q' (x, 0)| + 1 := (hmem x t).2.1.le
    have h₂ : δ x ≤ (|Q' (x, 0)| + 1)⁻¹ :=
      ((hδε x).trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    have h₃ : |δ x * deriv ξ t| ≤ (|Q' (x, 0)| + 1)⁻¹ := by
      rw [abs_of_nonneg (mul_nonneg (hδ x).le (hξd t).1)]
      exact (mul_le_of_le_one_right (hδ x).le (hξd t).2).trans h₂
    rw [(hcomp hQ x t).deriv, abs_mul]
    exact (mul_le_mul h₁ h₃ (abs_nonneg _) (hQ1 x).le).trans_eq (mul_inv_cancel₀ (hQ1 x).ne')

end TauCeti
