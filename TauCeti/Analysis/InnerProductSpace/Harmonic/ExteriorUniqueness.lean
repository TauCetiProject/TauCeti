/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Uniqueness for the exterior Dirichlet problem

On an unbounded closed set the weak maximum principle for the Laplacian fails without a condition
at infinity: `log ‖x‖` is harmonic outside the unit disc of the plane and vanishes on the unit
circle. This file proves it for an arbitrary closed set `K`, compact or not, when the function grows
more slowly at infinity than a superharmonic barrier `h`, and deduces uniqueness for the Dirichlet
problem:

* with `h = 1`, two functions harmonic on `interior K`, continuous on `K` and equal on `frontier K`
  are equal on `K` if their difference tends to `0` at infinity;
* with `h = log ‖x - a‖`, in the plane and for a point `a` outside `K`, it is enough that the
  difference is `o(log ‖x - a‖)` at infinity, for example that it is bounded.

For the complement of an open set `Ω` these are the uniqueness theorems for the exterior Dirichlet
problem. No regularity of `frontier Ω` is needed. Neither is boundedness of `Ω`: the conditions at
infinity concern only the points of `Ωᶜ`, and are void if `Ωᶜ` is bounded.

## Main results

* `TauCeti.le_of_laplacian_nonneg_of_eventually_le_add_mul`: the weak maximum principle on a closed
  set, for functions dominated at infinity by every positive multiple of a superharmonic barrier.
* `TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO`: uniqueness for the Dirichlet
  problem on a closed set when the difference is negligible against a superharmonic barrier.
* `TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_tendsto`: uniqueness when the difference tends
  to `0` at infinity.
* `TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO_log`: uniqueness in the plane when
  the difference is `o(log ‖x - a‖)`, where `a` is outside the set.
* `TauCeti.eqOn_compl_of_harmonicOnNhd_of_eqOn_frontier_of_tendsto`,
  `TauCeti.eqOn_compl_of_harmonicOnNhd_of_eqOn_frontier_of_isBounded`: **uniqueness for the exterior
  Dirichlet problem**, for functions with a common limit at infinity in every positive dimension,
  and for bounded functions in the plane.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Applied Mathematical Sciences **82**, Springer,
  2014, Theorem 6.12, pp. 85-86. Kress argues in the plane with the mean value property; here both
  cases follow from the maximum principle with a barrier.
-/

public section

namespace TauCeti

open Asymptotics Filter InnerProductSpace Laplacian Metric Module Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K Ω : Set E}

/-- The case of a fixed multiple `ε h` of the barrier in
`TauCeti.le_of_laplacian_nonneg_of_eventually_le_add_mul`, by the weak maximum principle on
`K ∩ closedBall 0 R` for a large radius `R`. -/
private theorem le_add_mul_of_laplacian_nonneg_of_eventually [Nontrivial E] {u h : E → ℝ}
    {m ε : ℝ} (hK : IsClosed K) (hu : ContinuousOn u K) (hh : ContinuousOn h K) (hε : 0 ≤ ε)
    (hud : ∀ x ∈ interior K, m < u x → ContDiffAt ℝ 2 u x)
    (huΔ : ∀ x ∈ interior K, m < u x → 0 ≤ Δ u x)
    (hhd : ∀ x ∈ interior K, ContDiffAt ℝ 2 h x) (hhΔ : ∀ x ∈ interior K, Δ h x ≤ 0)
    (hbdry : ∀ x ∈ frontier K, u x ≤ m) (hlt : ∀ x ∈ K, m < u x - ε * h x → m < u x)
    (hinf : ∀ᶠ x in cocompact E, x ∈ K → u x ≤ m + ε * h x) {x : E} (hx : x ∈ K) :
    u x ≤ m + ε * h x := by
  rw [← cobounded_eq_cocompact, hasBasis_cobounded_norm.eventually_iff] at hinf
  obtain ⟨R, -, hR⟩ := hinf
  have hsub : K ∩ closedBall 0 (max R ‖x‖) ⊆ K := inter_subset_left
  have := le_of_laplacian_nonneg_of_lt_le_frontier (f := u - ε • h) (m := m)
    ((isCompact_closedBall 0 (max R ‖x‖)).inter_left hK)
    ((hu.mono hsub).sub ((hh.mono hsub).const_smul ε))
    (fun y hy hv ↦ ?_) (fun y hy hv ↦ ?_) (fun y hy ↦ ?_)
    ⟨hx, mem_closedBall_zero_iff.2 (le_max_right _ _)⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  · have hyK := interior_mono hsub hy
    exact (hud y hyK (hlt y (interior_subset hyK) hv)).sub ((hhd y hyK).const_smul ε)
  · have hyK := interior_mono hsub hy
    have hm := hlt y (interior_subset hyK) hv
    have hεh : ContDiffAt ℝ 2 (ε • h) y := (hhd y hyK).const_smul ε
    rw [(hud y hyK hm).laplacian_sub hεh, laplacian_smul ε (hhd y hyK)]
    exact sub_nonneg.2 ((mul_nonpos_of_nonneg_of_nonpos hε (hhΔ y hyK)).trans (huΔ y hyK hm))
  · by_contra! hv
    have hyK : y ∈ K := (hK.inter isClosed_closedBall).frontier_subset hy |>.1
    rcases frontier_inter_subset _ _ hy with hy | hy
    · exact (hbdry y hy.1).not_gt (hlt y hyK hv)
    · have hy₂ := mem_sphere_zero_iff_norm.1 (frontier_closedBall_subset_sphere hy.2)
      have := hR (show R ≤ ‖y‖ from hy₂ ▸ le_max_left _ _) hyK
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv
      linarith

/-- **The weak maximum principle on a closed set, with a barrier at infinity.** Let `K` be closed
and let `u` be continuous on `K` and, at the points of `interior K` where `u > m`, `C²` and
subharmonic. Let `h` be continuous on `K`, and `C²` and superharmonic on `interior K`. If `u ≤ m` on
`frontier K` and, for every `ε > 0`, `u ≤ m + ε h` at the points of `K` near infinity, then `u ≤ m`
on `K`. No sign condition on `h` is needed. -/
theorem le_of_laplacian_nonneg_of_eventually_le_add_mul [Nontrivial E] {u h : E → ℝ} {m : ℝ}
    (hK : IsClosed K) (hu : ContinuousOn u K) (hh : ContinuousOn h K)
    (hud : ∀ x ∈ interior K, m < u x → ContDiffAt ℝ 2 u x)
    (huΔ : ∀ x ∈ interior K, m < u x → 0 ≤ Δ u x)
    (hhd : ∀ x ∈ interior K, ContDiffAt ℝ 2 h x) (hhΔ : ∀ x ∈ interior K, Δ h x ≤ 0)
    (hbdry : ∀ x ∈ frontier K, u x ≤ m)
    (hinf : ∀ ε > 0, ∀ᶠ x in cocompact E ⊓ 𝓟 K, u x ≤ m + ε * h x) {x : E} (hx : x ∈ K) :
    u x ≤ m := by
  -- Near infinity `u ≤ m + h`; elsewhere `h` is bounded below by a constant `-C`.
  have h₁ := eventually_inf_principal.1 (hinf 1 one_pos)
  rw [← cobounded_eq_cocompact, hasBasis_cobounded_norm.eventually_iff] at h₁
  obtain ⟨R, -, hR⟩ := h₁
  obtain ⟨C₀, hC₀⟩ := ((isCompact_closedBall (0 : E) R).inter_left hK).exists_bound_of_continuousOn
    (hh.mono inter_subset_left)
  obtain ⟨C, hC, hC₀C⟩ : ∃ C, 0 ≤ C ∧ C₀ ≤ C := ⟨max 0 C₀, le_max_left _ _, le_max_right _ _⟩
  have hhC (y : E) (hy : y ∈ K) : 0 ≤ h y + C ∨ u y ≤ m + h y := by
    rcases le_or_gt R ‖y‖ with hRy | hRy
    · exact .inr (by simpa using hR hRy hy)
    · have := (hC₀ y ⟨hy, mem_closedBall_zero_iff.2 hRy.le⟩).trans hC₀C
      exact .inl (by linarith [neg_le_of_abs_le this])
  -- The bound for a fixed `ε`, with the barrier `h + C`.
  have key {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) : u x ≤ m + ε * (h x + C) := by
    refine le_add_mul_of_laplacian_nonneg_of_eventually (h := h + fun _ ↦ C) hK hu
      (hh.add continuousOn_const) hε.le hud huΔ (fun y hy ↦ (hhd y hy).add contDiffAt_const)
      (fun y hy ↦ ?_) hbdry (fun y hy hv ↦ ?_) ?_ hx
    · rw [(hhd y hy).laplacian_add contDiffAt_const, laplacian_const]
      simpa using hhΔ y hy
    · simp only [Pi.add_apply] at hv
      rcases hhC y hy with h₀ | h₀
      · nlinarith [mul_nonneg hε.le h₀]
      · by_contra! hm
        nlinarith [mul_nonneg hε.le hC, mul_nonneg (sub_nonneg.2 hε₁) hC]
    · filter_upwards [eventually_inf_principal.1 (hinf ε hε)] with y hy hyK
      simp only [Pi.add_apply]
      nlinarith [hy hyK, mul_nonneg hε.le hC]
  have hlim : Tendsto (fun ε : ℝ ↦ m + ε * (h x + C)) (𝓝[>] 0) (𝓝 m) := by
    have : Tendsto (fun ε : ℝ ↦ m + ε * (h x + C)) (𝓝 0) (𝓝 (m + 0 * (h x + C))) :=
      (Continuous.tendsto (by fun_prop) 0)
    rw [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using key hε.1 hε.2

/-- **Uniqueness for the Dirichlet problem on a closed set, with a barrier at infinity.** Let `f`
and `g` be harmonic on the interior of a closed set `K`, continuous on `K` and equal on
`frontier K`. If `f - g = o(h)` at infinity in `K` for a function `h`, continuous on `K`, `C²` and
superharmonic on `interior K`, and nonnegative at the points of `K` near infinity, then `f = g` on
`K`. -/
theorem eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO [Nontrivial E] {f g : E → F}
    {h : E → ℝ} (hK : IsClosed K) (hfc : ContinuousOn f K) (hgc : ContinuousOn g K)
    (hf : HarmonicOnNhd f (interior K)) (hg : HarmonicOnNhd g (interior K))
    (hbdry : EqOn f g (frontier K)) (hh : ContinuousOn h K)
    (hhd : ∀ x ∈ interior K, ContDiffAt ℝ 2 h x) (hhΔ : ∀ x ∈ interior K, Δ h x ≤ 0)
    (hh₀ : ∀ᶠ x in cocompact E ⊓ 𝓟 K, 0 ≤ h x)
    (hfg : (f - g) =o[cocompact E ⊓ 𝓟 K] h) : EqOn f g K := by
  intro x hx
  -- Every continuous linear functional is nonpositive at `f x - g x`, hence also zero.
  have key (φ : StrongDual ℝ F) : φ ((f - g) x) ≤ 0 := by
    have hφ : HarmonicOnNhd (φ ∘ (f - g)) (interior K) := (hf.sub hg).comp_CLM φ
    refine le_of_laplacian_nonneg_of_eventually_le_add_mul (u := φ ∘ (f - g)) (h := h) hK
      (φ.continuous.comp_continuousOn (hfc.sub hgc)) hh (fun y hy _ ↦ (hφ y hy).1)
      (fun y hy _ ↦ (hφ y hy).2.self_of_nhds.ge) hhd hhΔ
      (fun y hy ↦ by simp [hbdry hy]) (fun ε hε ↦ ?_) hx
    filter_upwards [((φ.isBigO_comp _ _).trans_isLittleO hfg).bound hε, hh₀] with y hy hy₀
    rw [Real.norm_of_nonneg hy₀] at hy
    simpa using (le_abs_self _).trans hy
  rw [← sub_eq_zero]
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
  exact (key φ).antisymm (by simpa using key (-φ))

/-- **Uniqueness for the Dirichlet problem on a closed set, with decay at infinity.** Two functions
harmonic on the interior of a closed set `K`, continuous on `K` and equal on `frontier K`, whose
difference tends to `0` at infinity in `K`, are equal on `K`. -/
theorem eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_tendsto [Nontrivial E] {f g : E → F}
    (hK : IsClosed K) (hfc : ContinuousOn f K) (hgc : ContinuousOn g K)
    (hf : HarmonicOnNhd f (interior K)) (hg : HarmonicOnNhd g (interior K))
    (hbdry : EqOn f g (frontier K)) (hfg : Tendsto (f - g) (cocompact E ⊓ 𝓟 K) (𝓝 0)) :
    EqOn f g K :=
  eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO (h := fun _ ↦ 1) hK hfc hgc hf hg hbdry
    continuousOn_const (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ by simp)
    (.of_forall fun _ ↦ zero_le_one) ((isLittleO_one_iff ℝ).2 hfg)

/-- **Uniqueness for the Dirichlet problem on a closed set of the plane, with sublogarithmic growth
at infinity.** Let `E` have dimension two. Two functions harmonic on the interior of a closed set
`K`, continuous on `K` and equal on `frontier K`, whose difference is `o(log ‖x - a‖)` at infinity
in `K` for some point `a` outside `K`, are equal on `K`. The function `log ‖x - a‖` itself, on the
complement of the open unit disc about `a`, shows that the rate cannot be improved. -/
theorem eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO_log (hE : finrank ℝ E = 2)
    {f g : E → F} {a : E} (ha : a ∉ K) (hK : IsClosed K) (hfc : ContinuousOn f K)
    (hgc : ContinuousOn g K) (hf : HarmonicOnNhd f (interior K))
    (hg : HarmonicOnNhd g (interior K)) (hbdry : EqOn f g (frontier K))
    (hfg : (f - g) =o[cocompact E ⊓ 𝓟 K] fun x ↦ Real.log ‖x - a‖) : EqOn f g K := by
  have : Nontrivial E := nontrivial_of_finrank_eq_succ hE
  have hlog : HarmonicOnNhd (fun x ↦ Real.log ‖x - a‖) (interior K) :=
    (harmonicOnNhd_log_norm_sub_of_finrank_eq_two hE a).mono
      (subset_compl_singleton_iff.2 fun h ↦ ha (interior_subset h))
  refine eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO hK hfc hgc hf hg hbdry ?_
    (fun x hx ↦ (hlog x hx).1) (fun x hx ↦ (hlog x hx).2.self_of_nhds.le) ?_ hfg
  · exact fun x hx ↦ (harmonicAt_log_norm_sub_of_finrank_eq_two hE
      (ne_of_mem_of_not_mem hx ha)).1.continuousAt.continuousWithinAt
  · filter_upwards [((tendsto_dist_right_cocompact_atTop a).eventually_ge_atTop 1).filter_mono
      inf_le_left] with x hx
    exact Real.log_nonneg (by rwa [← dist_eq_norm])

/-- **Uniqueness for the exterior Dirichlet problem.** Let `Ω` be an open set in a Euclidean space
of positive dimension. Two functions harmonic outside `closure Ω`, continuous on `Ωᶜ`, equal on
`frontier Ω` and with the same limit at infinity in `Ωᶜ` are equal on `Ωᶜ`. In particular, such a
function which vanishes on `frontier Ω` and at infinity is zero. -/
theorem eqOn_compl_of_harmonicOnNhd_of_eqOn_frontier_of_tendsto [Nontrivial E] {f g : E → F}
    {c : F} (hΩ : IsOpen Ω) (hfc : ContinuousOn f Ωᶜ) (hgc : ContinuousOn g Ωᶜ)
    (hf : HarmonicOnNhd f (closure Ω)ᶜ) (hg : HarmonicOnNhd g (closure Ω)ᶜ)
    (hbdry : EqOn f g (frontier Ω)) (hfl : Tendsto f (cocompact E ⊓ 𝓟 Ωᶜ) (𝓝 c))
    (hgl : Tendsto g (cocompact E ⊓ 𝓟 Ωᶜ) (𝓝 c)) : EqOn f g Ωᶜ := by
  rw [← interior_compl] at hf hg
  rw [← frontier_compl] at hbdry
  exact eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_tendsto hΩ.isClosed_compl hfc hgc hf hg hbdry
    (by simpa [Pi.sub_def] using hfl.sub hgl)

/-- **Uniqueness for the exterior Dirichlet problem in the plane.** Let `Ω` be a nonempty open set
in a Euclidean plane. Two bounded functions on `Ωᶜ` which are harmonic outside `closure Ω`,
continuous on `Ωᶜ` and equal on `frontier Ω` are equal on `Ωᶜ`. In particular, such a function
which vanishes on `frontier Ω` is zero. -/
theorem eqOn_compl_of_harmonicOnNhd_of_eqOn_frontier_of_isBounded (hE : finrank ℝ E = 2)
    {f g : E → F} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hfc : ContinuousOn f Ωᶜ)
    (hgc : ContinuousOn g Ωᶜ) (hf : HarmonicOnNhd f (closure Ω)ᶜ)
    (hg : HarmonicOnNhd g (closure Ω)ᶜ) (hbdry : EqOn f g (frontier Ω))
    (hfb : Bornology.IsBounded (f '' Ωᶜ)) (hgb : Bornology.IsBounded (g '' Ωᶜ)) :
    EqOn f g Ωᶜ := by
  obtain ⟨a, ha⟩ := hne
  rw [← interior_compl] at hf hg
  rw [← frontier_compl] at hbdry
  refine eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO_log hE (notMem_compl_iff.2 ha)
    hΩ.isClosed_compl hfc hgc hf hg hbdry ?_
  have hO {u : E → F} (hu : Bornology.IsBounded (u '' Ωᶜ)) :
      u =O[cocompact E ⊓ 𝓟 Ωᶜ] fun _ ↦ (1 : ℝ) := by
    obtain ⟨C, hC⟩ := hu.exists_norm_le
    refine .of_bound C ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with x hx
    simpa using hC _ (mem_image_of_mem u hx)
  refine ((hO hfb).sub (hO hgb)).trans_isLittleO ((isLittleO_const_left.2 (.inr ?_)).mono
    inf_le_left)
  simpa only [dist_eq_norm, Function.comp_def] using tendsto_norm_atTop_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_dist_right_cocompact_atTop a))

end TauCeti
