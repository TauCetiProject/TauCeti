/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Normed
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Geometry.Manifold.SmoothApprox
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Analysis.RCLike.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Topology.Algebra.Indicator
import TauCeti.Topology.ContinuousMap.Bounded.Lipschitz.Approx
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.MetricSpace.Lipschitz.Envelope

/-!
# Approximation of bounded functions by Lipschitz and Hölder functions

For `θ ≤ 1`, a real- or complex-valued bounded `θ`-Hölder function `f` is approximated at every
scale `ε > 0` by a bounded Lipschitz function at uniform distance at most `2 ‖f‖ ε^θ`, whose
Lipschitz norm is at most `2 ‖f‖ ε^(θ - 1)`, the norms being supremum-plus-Hölder norms
(`TauCeti.HolderSpace.exists_norm_sub_le_and_norm_le`). Balancing the two bounds turns an estimate
for Lipschitz functions into one for Hölder functions.

On a metric space with a finite Borel measure, the bounded `θ`-Hölder functions are dense in `Lᵖ`
for `θ ≤ 1` and `1 ≤ p < ∞` (`TauCeti.HolderSpace.denseRange_toLp`): a bounded continuous function
is the pointwise limit of a bounded sequence of Lipschitz functions.

On a bounded subset of a finite-dimensional real normed space `E`, a continuous function on `E` is a
uniform limit of bounded `θ`-Hölder functions for `0 < θ ≤ 1`
(`TauCeti.HolderSpace.exists_forall_norm_sub_le_of_continuous`). On a bounded open set, so is a
continuous function tending to `0` at the frontier, because its extension by zero is continuous
(`TauCeti.HolderSpace.exists_forall_norm_sub_le_of_tendsto_frontier`).

## Main results

* `TauCeti.HolderSpace.exists_norm_sub_le_and_norm_le`: Lipschitz approximation of Hölder
  functions.
* `TauCeti.HolderSpace.denseRange_toLp`: density of Hölder functions in `Lᵖ`.
* `TauCeti.HolderSpace.exists_forall_norm_sub_le_of_continuous`: uniform approximation by Hölder
  functions of a continuous function, on a bounded set.
* `TauCeti.HolderSpace.exists_forall_norm_sub_le_of_tendsto_frontier`: uniform approximation by
  Hölder functions of a continuous function tending to `0` at the frontier of a bounded open set.
-/

public section

open Filter MeasureTheory Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace TauCeti.HolderSpace

variable {𝕜 X : Type*} [RCLike 𝕜] [MetricSpace X] {θ : ℝ≥0}

/-- Two real `L`-Lipschitz functions with values in `[-M, M]` are the real and imaginary parts of a
bounded Lipschitz function, whose distance to a scalar is bounded by the distances of the real and
imaginary parts. -/
private theorem exists_lipschitz_re_im {g₁ g₂ : X → ℝ} {L : ℝ≥0} {M : ℝ}
    (h₁ : LipschitzWith L g₁) (h₂ : LipschitzWith L g₂) (hM₁ : ∀ x, |g₁ x| ≤ M)
    (hM₂ : ∀ x, |g₂ x| ≤ M) (hM : 0 ≤ M) :
    ∃ g : HolderSpace 1 X 𝕜, (∀ x, g x = g₁ x + g₂ x * RCLike.I) ∧ (∀ x, ‖g x‖ ≤ 2 * M) ∧
      (∀ x z, ‖z - g x‖ ≤ |RCLike.re z - g₁ x| + |RCLike.im z - g₂ x|) ∧
      ‖g‖ ≤ 2 * M + 2 * L := by
  have hI (a b : ℝ) : ‖(a + b * RCLike.I : 𝕜)‖ ≤ |a| + |b| := by
    refine (RCLike.norm_le_abs_re_add_abs_im _).trans ?_
    simpa [abs_mul] using mul_le_of_le_one_right (abs_nonneg b)
      ((RCLike.abs_im_le_norm (RCLike.I : 𝕜)).trans RCLike.norm_I_le_one)
  have hlip : LipschitzWith (2 * L) fun x ↦ (g₁ x + g₂ x * RCLike.I : 𝕜) := by
    refine .of_dist_le_mul fun x y ↦ ?_
    have h₁' := h₁.dist_le_mul x y
    have h₂' := h₂.dist_le_mul x y
    rw [Real.dist_eq] at h₁' h₂'
    calc dist (g₁ x + g₂ x * RCLike.I : 𝕜) (g₁ y + g₂ y * RCLike.I)
        = ‖((g₁ x - g₁ y : ℝ) + (g₂ x - g₂ y : ℝ) * RCLike.I : 𝕜)‖ := by
          rw [dist_eq_norm]
          congr 1
          push_cast
          ring
      _ ≤ |g₁ x - g₁ y| + |g₂ x - g₂ y| := hI _ _
      _ ≤ ((2 * L : ℝ≥0) : ℝ) * dist x y := by push_cast; linarith
  have hnorm (x : X) : ‖(g₁ x + g₂ x * RCLike.I : 𝕜)‖ ≤ 2 * M :=
    (hI _ _).trans (by linarith [hM₁ x, hM₂ x])
  let φ : X →ᵇ 𝕜 := .ofNormedAddCommGroup _ hlip.continuous _ hnorm
  have hφ : (φ : X → 𝕜) = fun x ↦ (g₁ x + g₂ x * RCLike.I : 𝕜) :=
    BoundedContinuousFunction.coe_ofNormedAddCommGroup _ _ _ _
  have hφ' : HolderWith (2 * L) 1 φ := holderWith_one.2 (hφ ▸ hlip)
  have happly (x : X) : ofBoundedContinuousFunction φ hφ'.memHolder x =
      g₁ x + g₂ x * RCLike.I := by rw [ofBoundedContinuousFunction_apply, hφ]
  have hbound (x : X) : ‖ofBoundedContinuousFunction φ hφ'.memHolder x‖ ≤ 2 * M := by
    rw [happly]
    exact hnorm x
  refine ⟨ofBoundedContinuousFunction φ hφ'.memHolder, happly, hbound, fun x z ↦ ?_, ?_⟩
  · calc ‖z - ofBoundedContinuousFunction φ hφ'.memHolder x‖
        = ‖((RCLike.re z - g₁ x : ℝ) + (RCLike.im z - g₂ x : ℝ) * RCLike.I : 𝕜)‖ := by
          congr 1
          rw [happly]
          push_cast
          linear_combination -RCLike.re_add_im z
      _ ≤ _ := hI _ _
  refine (norm_le_of_norm_le_of_holderWith (K := 2 * L) (by positivity) hbound ?_).trans_eq ?_
  · rwa [funext (ofBoundedContinuousFunction_apply φ hφ'.memHolder)]
  · push_cast
    ring

/-- **Lipschitz approximation of Hölder functions.** For `θ ≤ 1` and `ε > 0`, a bounded
`θ`-Hölder function `f` is within `2 ‖f‖ ε^θ` of a bounded Lipschitz function of norm at most
`2 ‖f‖ ε^(θ - 1)`. -/
theorem exists_norm_sub_le_and_norm_le (f : HolderSpace θ X 𝕜) (hθ : θ ≤ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : HolderSpace 1 X 𝕜, (∀ x, ‖f x - g x‖ ≤ 2 * ‖f‖ * ε ^ (θ : ℝ)) ∧
      ‖g‖ ≤ 2 * ‖f‖ * ε ^ ((θ : ℝ) - 1) := by
  rcases le_total 1 ε with hε₁ | hε₁
  · -- At scales above `1` the zero function is close enough.
    refine ⟨0, fun x ↦ ?_, by rw [norm_zero]; positivity⟩
    rw [zero_apply, sub_zero]
    have h1 := mul_le_mul_of_nonneg_left (Real.one_le_rpow hε₁ θ.coe_nonneg) (norm_nonneg f)
    linarith [f.norm_apply_le x, norm_nonneg f]
  lift ε to ℝ≥0 using hε.le
  set M : ℝ := ‖f.toBoundedContinuousFunction‖
  set H : ℝ≥0 := nnHolderNorm θ (f : X → 𝕜)
  have hM (x : X) : ‖f x‖ ≤ M := by
    simpa using f.toBoundedContinuousFunction.norm_coe_le_norm x
  have hfM : ‖f‖ = M + H := by rw [norm_def, coe_toBoundedContinuousFunction]
  have hre : HolderWith H θ fun x ↦ RCLike.re (f x) := by
    simpa [Function.comp_def] using RCLike.lipschitzWith_one_re.comp_holderWith f.holderWith
  have him : HolderWith H θ fun x ↦ RCLike.im (f x) := by
    simpa [Function.comp_def] using RCLike.lipschitzWith_one_im.comp_holderWith f.holderWith
  have hreM (x : X) := abs_le.1 ((RCLike.abs_re_le_norm (f x)).trans (hM x))
  have himM (x : X) := abs_le.1 ((RCLike.abs_im_le_norm (f x)).trans (hM x))
  obtain ⟨g₁, hg₁, hle₁, hge₁, hm₁⟩ := hre.exists_lipschitzWith_le hθ (by exact_mod_cast hε)
  obtain ⟨g₂, hg₂, hle₂, hge₂, hm₂⟩ := him.exists_lipschitzWith_le hθ (by exact_mod_cast hε)
  obtain ⟨g, -, -, hgd, hgn⟩ := exists_lipschitz_re_im (𝕜 := 𝕜) hg₁ hg₂
    (fun x ↦ abs_le.2 ⟨hm₁ _ (fun y ↦ (hreM y).1) x, (hle₁ x).trans (hreM x).2⟩)
    (fun x ↦ abs_le.2 ⟨hm₂ _ (fun y ↦ (himM y).1) x, (hle₂ x).trans (himM x).2⟩) (norm_nonneg _)
  refine ⟨g, fun x ↦ ?_, hgn.trans ?_⟩
  · have hpos : (0 : ℝ) ≤ M * (ε : ℝ) ^ (θ : ℝ) := by positivity
    have key := hgd x (f x)
    rw [abs_of_nonneg (sub_nonneg.2 (hle₁ x)),
      abs_of_nonneg (sub_nonneg.2 (hle₂ x))] at key
    rw [hfM]
    linarith [hge₁ x, hge₂ x]
  · have h1 : (1 : ℝ) ≤ (ε : ℝ) ^ ((θ : ℝ) - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (sub_nonpos.2 (by exact_mod_cast hθ))
    have := mul_le_mul_of_nonneg_left h1 (norm_nonneg f.toBoundedContinuousFunction)
    rw [hfM]
    push_cast
    linarith

/-- The real part, or the imaginary part, of a bounded continuous function `f` is the pointwise
limit of `n`-Lipschitz functions with values in `[-‖f‖, ‖f‖]`. -/
private theorem exists_lipschitzWith_tendsto_comp (f : X →ᵇ 𝕜) {π : 𝕜 → ℝ}
    (hπ : LipschitzWith 1 π) (hπf : ∀ z, |π z| ≤ ‖z‖) :
    ∃ g : ℕ → X → ℝ, (∀ n : ℕ, LipschitzWith n (g n)) ∧ (∀ n x, |g n x| ≤ ‖f‖) ∧
      ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (π (f x))) := by
  obtain ⟨g, hg, hle, hge, hlim⟩ := (f.comp π hπ).exists_seq_lipschitzWith_le_tendsto
  have hF (x : X) : |π (f x)| ≤ ‖f‖ := (hπf _).trans (f.norm_coe_le_norm x)
  have hn : ‖f.comp π hπ‖ ≤ ‖f‖ := (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 hF
  exact ⟨fun n ↦ g n, hg, fun n x ↦ abs_le.2 ⟨(neg_le_neg hn).trans (hge n x),
    (hle n x).trans (abs_le.1 (hF x)).2⟩, hlim⟩

/-- **Density of Hölder functions.** On a metric space with a finite Borel measure, the classes of
bounded `θ`-Hölder functions are dense in `Lᵖ` for `θ ≤ 1` and `p < ∞`. -/
theorem denseRange_toLp [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hθ : θ ≤ 1) :
    DenseRange fun f : HolderSpace θ X 𝕜 ↦
      BoundedContinuousFunction.toLp p μ 𝕜 f.toBoundedContinuousFunction := by
  intro F
  refine (BoundedContinuousFunction.toLp_denseRange 𝕜 μ 𝕜 hp).induction_on
    (p := fun F ↦ F ∈ closure (Set.range fun f : HolderSpace θ X 𝕜 ↦
      BoundedContinuousFunction.toLp p μ 𝕜 f.toBoundedContinuousFunction)) F
    isClosed_closure fun f ↦ ?_
  obtain ⟨g₁, hg₁, hb₁, ht₁⟩ :=
    exists_lipschitzWith_tendsto_comp f RCLike.lipschitzWith_one_re RCLike.abs_re_le_norm
  obtain ⟨g₂, hg₂, hb₂, ht₂⟩ :=
    exists_lipschitzWith_tendsto_comp f RCLike.lipschitzWith_one_im RCLike.abs_im_le_norm
  choose g hg hbound _ _ using fun n ↦
    exists_lipschitz_re_im (𝕜 := 𝕜) (hg₁ n) (hg₂ n) (hb₁ n) (hb₂ n) (norm_nonneg f)
  have hlim (x : X) : Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
    simp only [hg]
    have h₁ := (RCLike.continuous_ofReal (K := 𝕜)).tendsto _ |>.comp (ht₁ x)
    have h₂ := (RCLike.continuous_ofReal (K := 𝕜)).tendsto _ |>.comp (ht₂ x)
    simpa only [Function.comp_apply, RCLike.re_add_im] using h₁.add (h₂.mul_const RCLike.I)
  refine mem_closure_of_tendsto (f := fun n ↦ BoundedContinuousFunction.toLp p μ 𝕜
    (inclusionL hθ (g n)).toBoundedContinuousFunction) (b := atTop) ?_
    (.of_forall fun n ↦ ⟨inclusionL hθ (g n), rfl⟩)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_sub_of_ae_norm_le hp (fun n ↦ (g n).continuous.aestronglyMeasurable)
    (fun n ↦ .of_forall (hbound n)) (.of_forall hlim)).congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [BoundedContinuousFunction.coeFn_toLp p μ 𝕜 f, BoundedContinuousFunction.coeFn_toLp
    p μ 𝕜 (inclusionL hθ (g n)).toBoundedContinuousFunction] with x hx hx'
  rw [Pi.sub_apply, Pi.sub_apply, hx, hx']
  simp

/-- **Uniform approximation by Hölder functions.** On a bounded subset `s` of a finite-dimensional
real normed space `E`, a continuous function on `E` is a uniform limit of bounded `θ`-Hölder
functions, for `0 < θ ≤ 1`: it is a uniform limit of `C¹` functions on `E`, which are Lipschitz on
the compact set `closure s`. -/
theorem exists_forall_norm_sub_le_of_continuous {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hsb : Bornology.IsBounded s) (hθ₀ : 0 < θ) (hθ : θ ≤ 1) {f : E → F}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : HolderSpace θ s F, ∀ x : s, ‖g x - f x‖ ≤ ε := by
  have := FiniteDimensional.proper_real E
  obtain ⟨g, hg, hgd, -⟩ := hf.exists_contDiff_approx 1 continuous_const fun _ ↦ hε
  obtain ⟨K, hK⟩ := hg.locallyLipschitz.locallyLipschitzOn (s := Set.univ)
    |>.exists_holderOnWith_of_isCompact hθ hsb.isCompact_closure (Set.subset_univ _)
  refine ⟨ofHolderOnWith hθ₀ hsb (hK.mono subset_closure), fun x ↦ ?_⟩
  rw [ofHolderOnWith_apply, ← dist_eq_norm]
  exact (hgd x).le

/-- On a bounded open subset `s` of a finite-dimensional real normed space, a function continuous on
`s` that tends to `0` at the frontier of `s` is a uniform limit of bounded `θ`-Hölder functions, for
`0 < θ ≤ 1`: its extension by zero is continuous, so
`TauCeti.HolderSpace.exists_forall_norm_sub_le_of_continuous` applies. -/
theorem exists_forall_norm_sub_le_of_tendsto_frontier {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hso : IsOpen s) (hsb : Bornology.IsBounded s) (hθ₀ : 0 < θ) (hθ : θ ≤ 1)
    {f : E → F} (hf : ContinuousOn f s) (hf0 : ∀ x ∈ frontier s, Tendsto f (𝓝[s] x) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ g : HolderSpace θ s F, ∀ x : s, ‖g x - f x‖ ≤ ε := by
  simpa using exists_forall_norm_sub_le_of_continuous hsb hθ₀ hθ
    (hf.continuous_indicator_of_tendsto_frontier hso hf0) hε

end TauCeti.HolderSpace
