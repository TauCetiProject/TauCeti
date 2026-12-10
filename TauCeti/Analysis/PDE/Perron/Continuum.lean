/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Perron.WeakBarrier
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.ContinuousLog.Complement
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.ApplyEq
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Regularity at the points of a continuum in the plane

In the plane a single boundary point is too small to be seen by harmonic functions: an isolated
boundary point is irregular (`TauCeti.not_isBarrier_of_mem_nhdsNE`). This file proves that any
nondegenerate connected set is large enough. In a two-dimensional real inner product space `E`,
let `K` be a bounded preconnected set missing the open set `Ω`, and let `ξ ∈ K` with some other
point `η ∈ K`. Then `ξ` admits a barrier relative to `Ω`
(`TauCeti.exists_isBarrier_of_isPreconnected`): every boundary point that is the end of a
nondegenerate continuum outside `Ω` is regular. For a segment there is also an explicit barrier
(`TauCeti.isBarrier_neg_inv_log_re`); a general continuum need contain no arc at all.

Consequently the Dirichlet problem for harmonic functions is solvable for continuous data on
every bounded open subset of the plane each of whose boundary points lies on a nondegenerate
connected set outside it
(`TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_isPreconnected`), for
instance on a disc with a nondegenerate segment removed, such as a slit disc
(`TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_ball_sdiff_segment`).

## The argument

Identify `E` with `ℂ`. Let `p ∈ closure K` and let `k ∈ K` be another point. Continue `K` by the
half-open segment from `k` to a point `q` beyond `K`, far from `p`, so that `C = K ∪ [k, q)` is a
bounded preconnected set with `q ∈ closure C \ C`. The Borsuk map `f z = (z - p) / (z - q)` then
has a continuous logarithm `L` on the complement of `closure C`
(`TauCeti.hasContinuousLogOn_sub_div_sub_compl_closure`), which is holomorphic there
(`TauCeti.differentiableAt_of_continuousOn_exp_comp`). On the disc `ball p ρ`, `ρ = ‖k - p‖ / 2`,
the segment is absent and `‖f‖ < 1`, so `Re L = log ‖f‖ < 0`, and

`s = -Re (1 / L) = -Re L / ‖L‖²`

is harmonic and positive on `ball p ρ \ closure K`, with `0 < s ≤ 1 / |log ‖f‖|`, which tends to
`0` at `p`. It is a weak barrier at `p` (`TauCeti.IsWeakBarrier`). Unlike the barrier on a slit,
it need not extend continuously to `K`: across `K` the imaginary part of `L` may jump by any
multiple of `2π`.

Bouligand's lemma turns weak barriers into barriers
(`TauCeti.exists_isBarrier_of_forall_isWeakBarrier`). It is applied on the auxiliary domain
`D = ball ξ 1 \ closure K`, each of whose boundary points has a weak barrier: the points of
`closure K` by the construction above, and the points of the unit sphere since the ball is
regular. The barrier at `ξ` relative to `D` restricts to `Ω ∩ ball ξ 1 ⊆ D`, and regularity is
local (`TauCeti.IsBarrier.exists_isBarrier_of_inter`).

## References

* T. Ransford, *Potential Theory in the Complex Plane*, London Mathematical Society Student
  Texts 28, Cambridge University Press, 1995, Theorem 4.2.2 (a point of a nondegenerate component
  of the complement is regular, by the barrier `Re (1 / log ((z - ξ) / (z - q)))`).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.8 (barriers and regular boundary points).
-/

public section

namespace TauCeti

open InnerProductSpace Metric Set Filter Topology

/-- **A logarithm off a continuum continued by a segment.** Let `K ⊆ ℂ` be bounded and
preconnected, `p ∈ closure K`, `k ∈ K`, and `q ∉ closure K`. Then `z ↦ (z - p) / (z - q)` has a
continuous logarithm off `closure K ∪ [k, q]`: the set `K ∪ [k, q)` is preconnected and
accumulates at `q` without containing it. -/
private lemma hasContinuousLogOn_compl_union_segment {K : Set ℂ} (hK : IsPreconnected K)
    (hKb : Bornology.IsBounded K) {p k q : ℂ} (hp : p ∈ closure K) (hk : k ∈ K)
    (hqK : q ∉ closure K) :
    HasContinuousLogOn (fun z ↦ (z - p) / (z - q)) (closure K ∪ segment ℝ k q)ᶜ := by
  set S := (fun θ : ℝ ↦ k + θ • (q - k)) '' Ico 0 1
  have hSc : Continuous fun θ : ℝ ↦ k + θ • (q - k) := by fun_prop
  have hC : IsPreconnected (K ∪ S) := hK.union k hk ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp⟩
    (isPreconnected_Ico.image _ hSc.continuousOn)
  have hCb : Bornology.IsBounded (K ∪ S) := hKb.union <|
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hSc).isBounded.subset
      (image_mono Ico_subset_Icc_self)
  have hqC : q ∈ closure (K ∪ S) := by
    refine closure_mono subset_union_right ?_
    have := hSc.continuousWithinAt.mem_closure_image (s := Ico 0 1) (x := 1)
      (by rw [closure_Ico zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
    simpa only [one_smul, add_sub_cancel] using this
  have hqC' : q ∉ K ∪ S := by
    rintro (h | ⟨θ, hθ, hθq⟩)
    · exact hqK (subset_closure h)
    · -- `k + θ (q - k) = q` with `θ < 1` forces `q = k ∈ K`.
      have : (1 - θ) • (q - k) = 0 := by
        have h0 : (1 - θ) • (q - k) = q - (k + θ • (q - k)) := by module
        rw [h0, show k + θ • (q - k) = q from hθq, sub_self]
      rw [smul_eq_zero, sub_eq_zero, sub_eq_zero] at this
      rcases this with h | h
      · exact absurd h.symm hθ.2.ne
      · exact hqK (h ▸ subset_closure hk)
  have hpq : p ≠ q := fun h ↦ hqK (h ▸ hp)
  refine (hasContinuousLogOn_sub_div_sub_compl_closure hC hCb hqC hqC'
    (closure_mono subset_union_left hp) hpq).mono (compl_subset_compl.2 ?_)
  rw [closure_union]
  refine union_subset_union_right _ ((isCompact_segment ℝ k q).isClosed.closure_subset_iff.2 ?_)
  rw [segment_eq_image']
  exact image_mono Ico_subset_Icc_self

/-- **The far point.** Let `K ⊆ ℂ` be bounded and preconnected, `p ∈ closure K`, and `k ∈ K`
another point; put `ρ = ‖k - p‖ / 2`. There is a point `q` with `3 ρ ≤ ‖q - p‖` and an open set
containing `(closure K)ᶜ ∩ ball p ρ` but not `q`, on which `z ↦ (z - p) / (z - q)` has a continuous
logarithm. -/
private lemma exists_hasContinuousLogOn_sub_div_sub {K : Set ℂ} (hK : IsPreconnected K)
    (hKb : Bornology.IsBounded K) {p k : ℂ} (hp : p ∈ closure K) (hk : k ∈ K) (hkp : k ≠ p) :
    ∃ q : ℂ, 3 * (‖k - p‖ / 2) ≤ ‖q - p‖ ∧ ∃ V : Set ℂ, IsOpen V ∧ q ∉ V ∧
      (closure K)ᶜ ∩ ball p (‖k - p‖ / 2) ⊆ V ∧
        HasContinuousLogOn (fun z ↦ (z - p) / (z - q)) V := by
  set d := ‖k - p‖
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hkp)
  obtain ⟨B, hB⟩ := hKb.subset_closedBall p
  have hdB : d ≤ B := by simpa [dist_eq_norm] using hB hk
  -- The point `q` on the ray from `p` through `k`, beyond `closedBall p B ⊇ closure K`.
  set a := (B + 1) / d
  have ha : 0 < a := div_pos (by linarith) hd
  set q := k + a • (k - p)
  have hseg (θ : ℝ) (hθ : 0 ≤ θ) : ‖k + θ • (q - k) - p‖ = (1 + θ * a) * d := by
    have : k + θ • (q - k) - p = (1 + θ * a) • (k - p) := by
      simp only [q, add_sub_cancel_left, smul_smul]
      module
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hqp : ‖q - p‖ = d + B + 1 := by
    have := hseg 1 zero_le_one
    simp only [one_smul, add_sub_cancel, one_mul] at this
    rw [this, add_mul, one_mul, div_mul_cancel₀ _ hd.ne']
    ring
  have hqK : q ∉ closure K := fun h ↦ by
    have := mem_closedBall.1 (isClosed_closedBall.closure_subset_iff.2 hB h)
    rw [dist_eq_norm, hqp] at this
    linarith
  refine ⟨q, by rw [hqp]; linarith, _,
    (isClosed_closure.union (isCompact_segment ℝ k q).isClosed).isOpen_compl,
    fun h ↦ h (Or.inr (right_mem_segment ℝ k q)), ?_,
    hasContinuousLogOn_compl_union_segment hK hKb hp hk hqK⟩
  -- The segment `[k, q]` stays at distance at least `d` from `p`.
  rintro z ⟨hzK, hzρ⟩ (h | h)
  · exact hzK h
  · rw [segment_eq_image'] at h
    obtain ⟨θ, hθ, rfl⟩ := h
    rw [mem_ball, dist_eq_norm, hseg θ hθ.1] at hzρ
    nlinarith [mul_nonneg (mul_nonneg hθ.1 ha.le) hd.le]

/-- On `ball p ρ`, with `3 ρ ≤ ‖q - p‖`, the Borsuk map `z ↦ (z - p) / (z - q)` has norm less
than `1`. -/
private lemma norm_sub_div_sub_lt_one {p q z : ℂ} {ρ : ℝ} (hqp : 3 * ρ ≤ ‖q - p‖)
    (hz : z ∈ ball p ρ) : ‖(z - p) / (z - q)‖ < 1 := by
  rw [mem_ball, dist_eq_norm] at hz
  have hzq : ‖q - p‖ ≤ ‖z - q‖ + ‖z - p‖ := by
    calc ‖q - p‖ = ‖(z - p) - (z - q)‖ := by congr 1; ring
      _ ≤ ‖z - p‖ + ‖z - q‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have hzq' : 0 < ‖z - q‖ := by linarith [norm_nonneg (z - p)]
  rw [norm_div, div_lt_one hzq']
  linarith [norm_nonneg (z - p)]

/-- **The logarithmic weak barrier.** For `K ⊆ ℂ`, let `L` be a continuous logarithm of
`f z = (z - p) / (z - q)` on an open set `V ∌ q` containing `(closure K)ᶜ ∩ ball p ρ`, where
`3 ρ ≤ ‖q - p‖`. There `‖f‖ < 1`, and `-Re (1 / L)` is harmonic and positive, tending to `0` at
`p`. -/
private lemma exists_harmonicOnNhd_pos_tendsto_of_hasContinuousLogOn {K : Set ℂ} {p q : ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hqp : 3 * ρ ≤ ‖q - p‖) {V : Set ℂ}
    (hV : IsOpen V) (hqV : q ∉ V) (hUV : (closure K)ᶜ ∩ ball p ρ ⊆ V)
    (hlog : HasContinuousLogOn (fun z ↦ (z - p) / (z - q)) V) :
    ∃ s : ℂ → ℝ, HarmonicOnNhd s ((closure K)ᶜ ∩ ball p ρ) ∧
      (∀ z ∈ (closure K)ᶜ ∩ ball p ρ, 0 < s z) ∧ Tendsto s (𝓝[(closure K)ᶜ] p) (𝓝 0) := by
  obtain ⟨L, hLc, hLexp⟩ := hasContinuousLogOn_iff.1 hlog
  set f : ℂ → ℂ := fun z ↦ (z - p) / (z - q)
  replace hLexp : ∀ z ∈ V, Complex.exp (L z) = f z := hLexp
  have hfd : DifferentiableOn ℂ f V := fun z hz ↦
    ((differentiableAt_id.sub_const p).div (differentiableAt_id.sub_const q)
      (sub_ne_zero.2 fun h ↦ hqV (by rw [← show z = q from h]; exact hz))).differentiableWithinAt
  have hLd : DifferentiableOn ℂ L V := fun z hz ↦
    (differentiableAt_of_continuousOn_exp_comp hV hLc (fun z hz ↦ hLexp z hz) hfd
      hz).differentiableWithinAt
  have hf0 : ∀ z ∈ V, f z ≠ 0 := fun z hz ↦ by
    rw [← hLexp z hz]
    exact Complex.exp_ne_zero _
  -- On the disc, `‖f‖ < 1`, so `Re L = log ‖f‖ < 0`.
  have hre : ∀ z ∈ V, (L z).re = Real.log ‖f z‖ := fun z hz ↦ by
    rw [← hLexp z hz, Complex.norm_exp, Real.log_exp]
  have hf1 : ∀ z ∈ ball p ρ, ‖f z‖ < 1 := fun z hz ↦ norm_sub_div_sub_lt_one hqp hz
  have hreneg : ∀ z ∈ (closure K)ᶜ ∩ ball p ρ, (L z).re < 0 := fun z hz ↦ by
    rw [hre z (hUV hz)]
    exact Real.log_neg (norm_pos_iff.2 (hf0 z (hUV hz))) (hf1 z hz.2)
  refine ⟨fun z ↦ -(L z)⁻¹.re, fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · have hL0 : L z ≠ 0 := fun h ↦ by simpa [h] using hreneg z hz
    exact ((hLd.analyticAt (hV.mem_nhds (hUV hz))).inv hL0).harmonicAt_re.neg
  · have hL0 : L z ≠ 0 := fun h ↦ by simpa [h] using hreneg z hz
    dsimp only
    rw [Complex.inv_re, neg_pos]
    exact div_neg_of_neg_of_pos (hreneg z hz) (Complex.normSq_pos.2 hL0)
  · -- `|s| ≤ 1 / |log ‖f‖|`, and `‖f z‖ → 0⁺` as `z → p` off `closure K`.
    have hU : ∀ᶠ z in 𝓝[(closure K)ᶜ] p, z ∈ (closure K)ᶜ ∩ ball p ρ :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hρ))
    have hf : Tendsto (fun z ↦ ‖f z‖) (𝓝[(closure K)ᶜ] p) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hU.mono fun z hz ↦ norm_pos_iff.2 (hf0 z (hUV hz))⟩
      have hpq : p ≠ q := fun h ↦ by
        rw [h, sub_self, norm_zero] at hqp
        linarith
      have : ContinuousAt (fun z ↦ ‖f z‖) p :=
        ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
          (sub_ne_zero.2 hpq)).norm
      simpa [f] using this.tendsto.mono_left nhdsWithin_le_nhds
    have hlog : Tendsto (fun z ↦ |Real.log ‖f z‖|⁻¹) (𝓝[(closure K)ᶜ] p) (𝓝 0) :=
      (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hf)).inv_tendsto_atTop
    refine squeeze_zero_norm' ?_ hlog
    filter_upwards [hU] with z hz
    rw [Real.norm_eq_abs, abs_neg, ← hre z (hUV hz)]
    exact Complex.abs_inv_re_le _

/-- **The logarithmic weak barrier at a point of a continuum.** Let `K ⊆ ℂ` be bounded and
preconnected, `p ∈ closure K`, and `k ∈ K` another point. Then for some `ρ > 0` there is a
function harmonic and positive on `(closure K)ᶜ ∩ ball p ρ` tending to `0` at `p`. -/
private lemma exists_harmonicOnNhd_pos_tendsto {K : Set ℂ} (hK : IsPreconnected K)
    (hKb : Bornology.IsBounded K) {p k : ℂ} (hp : p ∈ closure K) (hk : k ∈ K) (hkp : k ≠ p) :
    ∃ ρ > 0, ∃ s : ℂ → ℝ, HarmonicOnNhd s ((closure K)ᶜ ∩ ball p ρ) ∧
      (∀ z ∈ (closure K)ᶜ ∩ ball p ρ, 0 < s z) ∧ Tendsto s (𝓝[(closure K)ᶜ] p) (𝓝 0) := by
  obtain ⟨q, hqp, V, hV, hqV, hUV, hlog⟩ := exists_hasContinuousLogOn_sub_div_sub hK hKb hp hk hkp
  exact ⟨_, half_pos (norm_pos_iff.2 (sub_ne_zero.2 hkp)),
    exists_harmonicOnNhd_pos_tendsto_of_hasContinuousLogOn
      (half_pos (norm_pos_iff.2 (sub_ne_zero.2 hkp))) hqp hV hqV hUV hlog⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} {ξ : E}

/-- **A weak barrier at every point of the closure of a continuum.** In a two-dimensional real
inner product space, let `K` be bounded and preconnected, `y ∈ closure K`, and `k ∈ K` another
point. Then `y` admits a weak barrier relative to the complement of `closure K`. -/
theorem exists_isWeakBarrier_compl_closure (hE : Module.finrank ℝ E = 2) {K : Set E}
    (hK : IsPreconnected K) (hKb : Bornology.IsBounded K) {y k : E} (hy : y ∈ closure K)
    (hk : k ∈ K) (hky : k ≠ y) : ∃ s, IsWeakBarrier (closure K)ᶜ y s := by
  obtain ⟨L, -⟩ := exists_linearIsometryEquiv_apply_eq (v := (0 : E)) (w := (0 : ℂ))
    (hE.trans Complex.finrank_real_complex.symm) (by simp)
  have hcl : closure (L '' K) = L '' closure K := (L.toHomeomorph.image_closure K).symm
  obtain ⟨ρ, hρ, s, hs, hpos, hlim⟩ := exists_harmonicOnNhd_pos_tendsto
    (hK.image _ L.continuous.continuousOn) (L.lipschitzWith.isBounded_image hKb)
    (p := L y) (hcl ▸ mem_image_of_mem L hy) (mem_image_of_mem L hk) (L.injective.ne hky)
  -- The barrier transported back along `L`.
  have hmaps : ∀ x ∈ (closure K)ᶜ ∩ ball y ρ, L x ∈ (closure (L '' K))ᶜ ∩ ball (L y) ρ :=
    fun x hx ↦ ⟨by rw [hcl]; exact fun h ↦ hx.1 (L.injective.mem_set_image.1 h),
      by rw [mem_ball, L.dist_map]; exact hx.2⟩
  refine ⟨s ∘ L, ⟨ρ, hρ, ?_, fun x hx ↦ hpos _ (hmaps x hx)⟩, ?_⟩
  · refine HarmonicOnNhd.subharmonicOn fun x hx ↦ ?_
    exact ((harmonicAt_comp_linearIsometryEquiv_right_iff L).2 (hs _ (hmaps x hx))).neg
  · refine hlim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (L.continuous.tendsto y).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hcl]
      exact fun h ↦ hx (L.injective.mem_set_image.1 h)

/-- **A point of a nondegenerate continuum outside `Ω` admits a barrier.** In a
two-dimensional real inner product space, let `Ω` be open, and let `K` be a bounded preconnected
set missing `Ω` that contains `ξ` and another point `η`. Then `ξ` admits a barrier relative to
`Ω`. -/
theorem exists_isBarrier_of_isPreconnected (hE : Module.finrank ℝ E = 2) (hΩ : IsOpen Ω)
    {K : Set E} (hK : IsPreconnected K) (hKb : Bornology.IsBounded K) (hξK : ξ ∈ K) {η : E}
    (hηK : η ∈ K) (hηξ : η ≠ ξ) (hKΩ : Disjoint K Ω) : ∃ w, IsBarrier Ω ξ w := by
  have : Nontrivial E := ⟨⟨η, ξ, hηξ⟩⟩
  -- The auxiliary domain `D = ball ξ 1 \ closure K`, which contains `Ω ∩ ball ξ 1`.
  set D := ball ξ 1 ∩ (closure K)ᶜ
  have hD : IsOpen D := isOpen_ball.inter isClosed_closure.isOpen_compl
  have hΩD : Ω ∩ ball ξ 1 ⊆ D := fun x hx ↦
    ⟨hx.2, fun h ↦ disjoint_left.1 (hKΩ.closure_left hΩ) h hx.1⟩
  -- Every boundary point of `D` admits a weak barrier.
  have hball : ∀ y ∈ frontier (ball ξ 1), ∃ w, IsBarrier (ball ξ 1) y w :=
    (forall_mem_frontier_exists_isBarrier_iff isOpen_ball isBounded_ball).2 fun g hg ↦ by
      rw [frontier_ball ξ one_ne_zero] at hg
      rw [closure_ball ξ one_ne_zero, frontier_ball ξ one_ne_zero]
      exact exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere hg
  have hweak : ∀ y ∈ frontier D, ∃ s, IsWeakBarrier D y s := fun y hy ↦ by
    have hyD : y ∉ D := (hD.frontier_eq ▸ hy).2
    rcases frontier_inter_subset _ _ hy with ⟨hy₁, -⟩ | ⟨-, hy₂⟩
    · obtain ⟨w, hw⟩ := hball y hy₁
      exact ⟨w, (hw.mono inter_subset_left).isWeakBarrier hyD⟩
    · rw [frontier_compl] at hy₂
      have hyK : y ∈ closure K := isClosed_closure.frontier_subset hy₂
      obtain ⟨k, hk, hky⟩ : ∃ k ∈ K, k ≠ y := by
        by_cases h : ξ = y
        · exact ⟨η, hηK, h ▸ hηξ⟩
        · exact ⟨ξ, hξK, h⟩
      obtain ⟨s, hs⟩ := exists_isWeakBarrier_compl_closure hE hK hKb hyK hk hky
      exact ⟨s, hs.mono inter_subset_right⟩
  -- Bouligand's lemma gives a barrier at `ξ` relative to `D`, hence relative to `Ω ∩ ball ξ 1`.
  obtain ⟨w, hw⟩ : ∃ w, IsBarrier (Ω ∩ ball ξ 1) ξ w := by
    by_cases hξD : ξ ∈ frontier D
    · obtain ⟨w, hw⟩ := exists_isBarrier_of_forall_isWeakBarrier hD (isBounded_ball.subset
        inter_subset_left) hweak hξD
      exact ⟨w, hw.mono hΩD⟩
    · have hξcl : ξ ∉ closure (Ω ∩ ball ξ 1) := fun h ↦ hξD <|
        hD.frontier_eq ▸ ⟨closure_mono hΩD h, fun h' ↦ h'.2 (subset_closure hξK)⟩
      exact ⟨_, isBarrier_ite_of_notMem_closure (hΩ.inter isOpen_ball) hξcl⟩
  exact hw.exists_isBarrier_of_inter hΩ (ball_mem_nhds ξ one_pos)

/-- **The Dirichlet problem when every boundary point lies on a continuum outside the domain.** In
a two-dimensional real inner product space, let `Ω` be a bounded open set such that every
`ξ ∈ frontier Ω` lies in a bounded preconnected set missing `Ω` with at least one other point.
For boundary data `g` continuous on `frontier Ω`, there is a function harmonic in `Ω`, continuous
on `closure Ω` and equal to `g` on `frontier Ω`. -/
theorem exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_isPreconnected
    (hE : Module.finrank ℝ E = 2) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hK : ∀ ξ ∈ frontier Ω, ∃ K : Set E, IsPreconnected K ∧ Bornology.IsBounded K ∧ ξ ∈ K ∧
      (∃ η ∈ K, η ≠ ξ) ∧ Disjoint K Ω)
    {g : E → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    ∃ u, HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧ EqOn u g (frontier Ω) := by
  refine exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hΩ hb (fun ξ hξ ↦ ?_) hg
  obtain ⟨K, hKc, hKb, hξK, ⟨η, hηK, hηξ⟩, hKΩ⟩ := hK ξ hξ
  exact exists_isBarrier_of_isPreconnected hE hΩ hKc hKb hξK hηK hηξ hKΩ

/-- **The Dirichlet problem on a disc with a segment removed.** In a two-dimensional real inner
product space, let `[a, b]`, `a ≠ b`, be a nondegenerate segment, for instance a radius of the
disc, which gives the slit disc. For boundary data `g` continuous on the frontier of
`ball c R \ [a, b]`, there is a function harmonic there, continuous on the closure and equal to
`g` on the frontier. -/
theorem exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_ball_sdiff_segment
    (hE : Module.finrank ℝ E = 2) {c a b : E} {R : ℝ} (hab : a ≠ b) {g : E → ℝ}
    (hg : ContinuousOn g (frontier (ball c R \ segment ℝ a b))) :
    ∃ u, HarmonicOnNhd u (ball c R \ segment ℝ a b) ∧
      ContinuousOn u (closure (ball c R \ segment ℝ a b)) ∧
      EqOn u g (frontier (ball c R \ segment ℝ a b)) := by
  have hΩ : IsOpen (ball c R \ segment ℝ a b) :=
    isOpen_ball.sdiff (isCompact_segment ℝ a b).isClosed
  refine exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_isPreconnected hE hΩ
    (isBounded_ball.subset sdiff_subset) (fun ξ hξ ↦ ?_) hg
  rw [hΩ.frontier_eq] at hξ
  obtain ⟨hξcl, hξΩ⟩ := hξ
  by_cases hξR : ξ ∈ ball c R
  · -- On the segment: `[a, b]` itself is the continuum, with an endpoint other than `ξ`.
    have hξab : ξ ∈ segment ℝ a b := by_contra fun h ↦ hξΩ ⟨hξR, h⟩
    refine ⟨segment ℝ a b, (convex_segment a b).isPreconnected,
      (isCompact_segment ℝ a b).isBounded, hξab, ?_, disjoint_sdiff_self_right⟩
    by_cases hξa : ξ = a
    · exact ⟨b, right_mem_segment ℝ a b, hξa ▸ hab.symm⟩
    · exact ⟨a, left_mem_segment ℝ a b, Ne.symm hξa⟩
  -- On the circle: continue radially outwards, away from the disc.
  have hR : dist ξ c = R := le_antisymm
    (mem_closedBall.1 (closure_mono sdiff_subset |>.trans closure_ball_subset_closedBall <| hξcl))
    (not_lt.1 hξR)
  have hξc : ξ ≠ c := by
    rintro rfl
    obtain ⟨x, hx⟩ := (closure_nonempty_iff.1 ⟨ξ, hξcl⟩)
    exact (dist_nonneg.trans_lt (mem_ball.1 hx.1)).ne' (by simpa using hR.symm)
  refine ⟨segment ℝ ξ (ξ + (ξ - c)), (convex_segment _ _).isPreconnected,
    (isCompact_segment ℝ _ _).isBounded, left_mem_segment ℝ _ _,
    ⟨_, right_mem_segment ℝ _ _, by simpa [sub_eq_zero] using hξc⟩,
    disjoint_left.2 fun y hy hyΩ ↦ ?_⟩
  rw [segment_eq_image'] at hy
  obtain ⟨θ, ⟨hθ0, -⟩, rfl⟩ := hy
  refine (not_lt.2 ?_) (mem_ball.1 hyΩ.1)
  have : ξ + θ • (ξ + (ξ - c) - ξ) - c = (1 + θ) • (ξ - c) := by module
  rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, hR]
  nlinarith [dist_nonneg.trans_eq hR]

end TauCeti
