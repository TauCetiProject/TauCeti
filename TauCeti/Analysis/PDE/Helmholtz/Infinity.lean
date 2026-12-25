/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Helmholtz.Kernel
public import TauCeti.Analysis.PDE.Helmholtz.Radiation
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.Hankel

/-!
# The Helmholtz kernel at infinity

Let `V` have dimension `d`, let `k > 0`, and let `Φ_k` be the outgoing fundamental solution
`TauCeti.helmholtzKernel`. This file describes the translates `x ↦ Φ_k(x − y)` as `|x| → ∞`,
uniformly for the source point `y` in a bounded set `K`. Uniformity is expressed by asymptotics
along the filter `cocompact V ×ˢ 𝓟 K` on pairs `(x, y)`. With `x̂ = x/|x|`:

* `Φ_k(x − y) = O(|x|^{−(d−1)/2})` (`TauCeti.isBigO_helmholtzKernel_sub`);
* the Sommerfeld residual satisfies `∂_r Φ_k(x − y) − ik Φ_k(x − y) = O(|x|^{−(d+1)/2})`, where
  `∂_r` is the derivative in `x` along `x̂` (`TauCeti.isBigO_fderiv_helmholtzKernel_sub_sub`). In
  particular every translate is radiating (`TauCeti.isRadiating_helmholtzKernel_sub`);
* `Φ_k(x − y) = γ_d e^{ik|x|} |x|^{−(d−1)/2} (e^{−ik x̂·y} + O(|x|⁻¹))`, where `γ_d` is the
  far-field constant `TauCeti.farFieldConst`
  (`TauCeti.isBigO_helmholtzKernel_sub_sub_farFieldConst_mul`).

These are the kernel estimates behind the exterior Green representation of a radiating solution
and the far-field pattern it determines: the decay and radiation bounds discard the outer sphere
in Green's formula, and the far-field asymptotics turn the representation into an integral
formula for the far-field pattern.

Write `Φ_k(x) = c w(|x|)` with `w(r) = r^{−ν} H⁽¹⁾_ν(kr)` and `ν = (d − 2)/2`. Hankel's expansion
`H⁽¹⁾_ν(z) = (2/(πz))^{1/2} e^{i(z − νπ/2 − π/4)} (1 + O(z⁻¹))` gives
`w(r) = O(r^{−(d−1)/2})`, and with `w′(r) = −k r^{−ν} H⁽¹⁾_{ν+1}(kr)` also
`w′(r) − ik w(r) = O(r^{−(d+1)/2})`. The passage from `r = |x − y|` to `|x|` rests on
`|x − y| = |x| − x̂·y + O(|x|⁻¹)` and on `(x − y)·x̂ / |x − y| = 1 + O(|x|⁻¹)`.

## References

* D. Colton, R. Kress, *Inverse Acoustic and Electromagnetic Scattering Theory*, 4th ed.,
  Springer, 2019, Chapter 2.
* *NIST Digital Library of Mathematical Functions*, 10.17.5, <https://dlmf.nist.gov/10.17>.
-/

public section

open Asymptotics Filter Topology Module Complex Set
open scoped Real RealInnerProductSpace

namespace TauCeti

/-! ### The radial profile -/

section Profile

variable {k : ℝ}

/-- The radial profile `w(r) = r^{−ν} H⁽¹⁾_ν(kr)` on the real line. -/
private noncomputable def profile (ν k r : ℝ) : ℂ :=
  (r : ℂ) ^ (-(ν : ℂ)) * hankelH1 ν (k * r)

private theorem hasDerivAt_profile (ν : ℝ) (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (profile ν k) (-(k * ((r : ℂ) ^ (-(ν : ℂ)) * hankelH1 (ν + 1) (k * r)))) r :=
  (hasDerivAt_cpow_neg_mul_hankelH1_const_mul (ν : ℂ) (ofReal_mem_slitPlane.2 hr)
    (ofReal_mul_mem_slitPlane hk (ofReal_mem_slitPlane.2 hr))).comp_ofReal

/-- If `g(x) = O(x^e)` as `x → ∞`, then `r^{−ν} g(kr) = O(r^{e−ν})`. -/
private theorem isBigO_cpow_mul_comp (ν : ℝ) (hk : 0 < k) {g : ℝ → ℂ} {e : ℝ}
    (hg : g =O[atTop] fun x ↦ x ^ e) :
    (fun r : ℝ ↦ (r : ℂ) ^ (-(ν : ℂ)) * g (k * r)) =O[atTop] fun r ↦ r ^ (-ν + e) := by
  have hc : (fun r : ℝ ↦ (r : ℂ) ^ (-(ν : ℂ))) =O[atTop] fun r ↦ r ^ (-ν) :=
    IsBigO.of_bound 1 ((eventually_gt_atTop 0).mono fun r hr ↦ by
      rw [norm_cpow_eq_rpow_re_of_pos hr, one_mul, Real.norm_of_nonneg (by positivity)]
      simp)
  have hke : (fun r : ℝ ↦ (k * r) ^ e) =O[atTop] fun r ↦ r ^ e :=
    (isBigO_const_mul_self (k ^ e) _ _).congr'
      ((eventually_ge_atTop 0).mono fun _ hr ↦ (Real.mul_rpow hk.le hr).symm) .rfl
  have hg' := (hg.comp_tendsto (tendsto_id.const_mul_atTop hk)).trans hke
  refine (hc.mul hg').congr' .rfl ((eventually_gt_atTop 0).mono fun r hr ↦ ?_)
  simp [Real.rpow_add hr]

/-- `r^{−ν} H⁽¹⁾_μ(kr) = O(r^{−ν−1/2})` as `r → ∞`. -/
private theorem isBigO_cpow_mul_hankelH1 (ν : ℝ) (μ : ℂ) (hk : 0 < k) :
    (fun r : ℝ ↦ (r : ℂ) ^ (-(ν : ℂ)) * hankelH1 μ (k * r)) =O[atTop] fun r ↦ r ^ (-ν - 1 / 2) :=
  (isBigO_cpow_mul_comp ν hk (isBigO_hankelH1_ofReal μ)).congr (fun r ↦ by simp only [ofReal_mul])
    fun r ↦ by ring_nf

/-- The outgoing combination: `r^{−ν} (H⁽¹⁾_{ν+1}(kr) + i H⁽¹⁾_ν(kr)) = O(r^{−ν−3/2})`. -/
private theorem isBigO_cpow_mul_hankelH1_add_one_add (ν : ℝ) (hk : 0 < k) :
    (fun r : ℝ ↦ (r : ℂ) ^ (-(ν : ℂ)) * (hankelH1 (ν + 1) (k * r) + I * hankelH1 ν (k * r)))
      =O[atTop] fun r ↦ r ^ (-ν - 3 / 2) :=
  (isBigO_cpow_mul_comp ν hk (isBigO_hankelH1_add_one_ofReal_add ν)).congr
    (fun r ↦ by simp only [ofReal_mul]) fun r ↦ by ring_nf

/-- The profile minus its leading term is `O(r^{−ν−3/2})`. -/
private theorem isBigO_profile_sub (ν : ℝ) (hk : 0 < k) :
    (fun r : ℝ ↦ profile ν k r - (r : ℂ) ^ (-(ν : ℂ)) *
        ((2 / (π * (k * r))) ^ (1 / 2 : ℂ) * cexp (I * (k * r - ν * π / 2 - π / 4))))
      =O[atTop] fun r ↦ r ^ (-ν - 3 / 2) := by
  -- the leading term of Hankel's expansion, `N = 1`
  have h := isBigO_hankelH1_ofReal_sub_sum ν 1
  norm_num [hankelCoeff_zero] at h
  exact (isBigO_cpow_mul_comp ν hk h).congr (fun r ↦ by simp only [profile]; push_cast; ring)
    fun r ↦ by ring_nf

end Profile

/-! ### Translates at infinity -/

section Translate

variable {V : Type*} [NormedAddCommGroup V] {K : Set V}

private theorem eventually_norm_snd_le {M : ℝ} (hM : ∀ y ∈ K, ‖y‖ ≤ M) :
    ∀ᶠ p : V × V in cocompact V ×ˢ 𝓟 K, ‖p.2‖ ≤ M :=
  tendsto_snd.eventually (eventually_principal.2 hM)

/-- `|x − y| − |x|` stays bounded for `y` in a bounded set. -/
private theorem isBigO_norm_sub_sub_norm (hK : Bornology.IsBounded K) :
    (fun p : V × V ↦ ‖p.1 - p.2‖ - ‖p.1‖) =O[cocompact V ×ˢ 𝓟 K] fun _ ↦ (1 : ℝ) := by
  obtain ⟨M, hM⟩ := hK.exists_norm_le
  refine IsBigO.of_bound M ((eventually_norm_snd_le hM).mono fun p hp ↦ ?_)
  rw [norm_one, mul_one, Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le _ _).trans (by simpa using hp)

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem tendsto_norm_fst (K : Set V) :
    Tendsto (fun p : V × V ↦ ‖p.1‖) (cocompact V ×ˢ 𝓟 K) atTop :=
  tendsto_norm_cocompact_atTop.comp tendsto_fst

private theorem tendsto_norm_sub (hK : Bornology.IsBounded K) :
    Tendsto (fun p : V × V ↦ ‖p.1 - p.2‖) (cocompact V ×ˢ 𝓟 K) atTop := by
  obtain ⟨M, hM⟩ := hK.exists_norm_le
  refine tendsto_atTop_mono' _ ((eventually_norm_snd_le hM).mono fun p hp ↦ ?_)
    (tendsto_atTop_add_const_right _ (-M) (tendsto_norm_fst K))
  have := norm_sub_norm_le p.1 p.2
  linarith

/-- `|x − y|/|x| → 1` uniformly for `y` in a bounded set; more precisely the difference is
`O(|x|⁻¹)`. -/
private theorem isBigO_norm_sub_div_norm_sub_one (hK : Bornology.IsBounded K) :
    (fun p : V × V ↦ ‖p.1 - p.2‖ / ‖p.1‖ - 1) =O[cocompact V ×ˢ 𝓟 K] fun p ↦ ‖p.1‖⁻¹ := by
  refine ((isBigO_norm_sub_sub_norm hK).mul (isBigO_refl (fun p : V × V ↦ ‖p.1‖⁻¹) _)).congr'
    ?_ (by simp)
  filter_upwards [(tendsto_norm_fst K).eventually_gt_atTop 0] with p hp
  field_simp

private theorem tendsto_norm_sub_div_norm (hK : Bornology.IsBounded K) :
    Tendsto (fun p : V × V ↦ ‖p.1 - p.2‖ / ‖p.1‖) (cocompact V ×ˢ 𝓟 K) (𝓝 1) := by
  have h := (isBigO_norm_sub_div_norm_sub_one hK).trans_tendsto
    (tendsto_inv_atTop_zero.comp (tendsto_norm_fst K))
  simpa using h.add_const 1

/-- `|x − y|^e = O(|x|^e)` for every real `e`, uniformly for `y` in a bounded set. -/
private theorem isBigO_norm_sub_rpow (hK : Bornology.IsBounded K) (e : ℝ) :
    (fun p : V × V ↦ ‖p.1 - p.2‖ ^ e) =O[cocompact V ×ˢ 𝓟 K] fun p ↦ ‖p.1‖ ^ e := by
  have h := ((tendsto_norm_sub_div_norm hK).rpow_const (p := e) (.inl one_ne_zero)).isBigO_one ℝ
  refine (h.mul (isBigO_refl (fun p : V × V ↦ ‖p.1‖ ^ e) _)).congr' ?_ (by simp)
  filter_upwards [(tendsto_norm_fst K).eventually_gt_atTop 0] with p hp
  rw [← Real.mul_rpow (by positivity) hp.le, div_mul_cancel₀ _ hp.ne']

/-- `|x − y|^e − |x|^e = O(|x|^{e−1})` for every real `e`, uniformly for `y` in a bounded set. -/
private theorem isBigO_norm_sub_rpow_sub (hK : Bornology.IsBounded K) (e : ℝ) :
    (fun p : V × V ↦ ‖p.1 - p.2‖ ^ e - ‖p.1‖ ^ e) =O[cocompact V ×ˢ 𝓟 K]
      fun p ↦ ‖p.1‖ ^ (e - 1) := by
  have hd := (Real.hasDerivAt_rpow_const (x := 1) (p := e) (.inl one_ne_zero)).isBigO_sub
  rw [Real.one_rpow] at hd
  have h := (hd.comp_tendsto (tendsto_norm_sub_div_norm hK)).trans
    (isBigO_norm_sub_div_norm_sub_one hK)
  refine ((isBigO_refl (fun p : V × V ↦ ‖p.1‖ ^ e) _).mul h).congr' ?_ ?_
  · filter_upwards [(tendsto_norm_fst K).eventually_gt_atTop 0] with p hp
    simp only [Function.comp_apply]
    rw [Real.div_rpow (norm_nonneg _) hp.le]
    field_simp
  · filter_upwards [(tendsto_norm_fst K).eventually_gt_atTop 0] with p hp
    rw [Real.rpow_sub_one hp.ne', div_eq_mul_inv]

omit [FiniteDimensional ℝ V] in
private theorem inner_sub_unit {x : V} (hx : x ≠ 0) (y : V) :
    ⟪x - y, ‖x‖⁻¹ • x⟫ = ‖x‖ - ⟪‖x‖⁻¹ • x, y⟫ := by
  rw [inner_sub_left, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm y,
    pow_two, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_mul]

omit [FiniteDimensional ℝ V] in
private theorem abs_inner_unit_le (x y : V) : |⟪‖x‖⁻¹ • x, y⟫| ≤ ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_mul]

/-- The far-field approximation of the distance: `|x − y| = |x| − x̂·y + O(|x|⁻¹)`, uniformly for
`y` in a bounded set. -/
private theorem isBigO_norm_sub_sub_sub_inner (hK : Bornology.IsBounded K) :
    (fun p : V × V ↦ ‖p.1 - p.2‖ - (‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫))
      =O[cocompact V ×ˢ 𝓟 K] fun p ↦ ‖p.1‖⁻¹ := by
  obtain ⟨M, hM⟩ := hK.exists_norm_le
  refine IsBigO.of_bound (M ^ 2) ?_
  filter_upwards [eventually_norm_snd_le hM, (tendsto_norm_fst K).eventually_gt_atTop 0,
    (tendsto_norm_fst K).eventually_ge_atTop (2 * M)] with ⟨x, y⟩ hy hx hxM
  dsimp only at hy hx hxM ⊢
  set t := ⟪‖x‖⁻¹ • x, y⟫
  set r := ‖x - y‖
  have ht : ‖x‖ * t = ⟪x, y⟫ := by
    simp only [t, real_inner_smul_left]
    field_simp
  have htl := abs_le.1 (abs_inner_unit_le x y)
  have hr : ‖x‖ - ‖y‖ ≤ r := norm_sub_norm_le x y
  have key : (r - (‖x‖ - t)) * (r + (‖x‖ - t)) = ‖y‖ ^ 2 - t ^ 2 := by
    have := norm_sub_sq_real x y
    linear_combination this + 2 * ht
  have hsum : ‖x‖ ≤ r + (‖x‖ - t) := by linarith
  rw [norm_inv, norm_norm, Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ hx]
  calc |r - (‖x‖ - t)| * ‖x‖ ≤ |r - (‖x‖ - t)| * (r + (‖x‖ - t)) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |‖y‖ ^ 2 - t ^ 2| := by rw [← key, abs_mul, abs_of_pos (hx.trans_le hsum)]
    _ ≤ M ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [norm_nonneg y]

/-- The cosine of the angle between `x − y` and `x` tends to one at the rate `O(|x|⁻¹)`,
uniformly for `y` in a bounded set. -/
private theorem isBigO_inv_norm_sub_mul_inner_sub_one (hK : Bornology.IsBounded K) :
    (fun p : V × V ↦ ‖p.1 - p.2‖⁻¹ * ⟪p.1 - p.2, ‖p.1‖⁻¹ • p.1⟫ - 1)
      =O[cocompact V ×ˢ 𝓟 K] fun p ↦ ‖p.1‖⁻¹ := by
  obtain ⟨M, hM⟩ := hK.exists_norm_le
  have hb : (fun p : V × V ↦ ⟪p.1 - p.2, ‖p.1‖⁻¹ • p.1⟫ - ‖p.1 - p.2‖)
      =O[cocompact V ×ˢ 𝓟 K] fun _ ↦ (1 : ℝ) := by
    refine IsBigO.of_bound (2 * M) ?_
    filter_upwards [eventually_norm_snd_le hM, (tendsto_norm_fst K).eventually_gt_atTop 0]
      with ⟨x, y⟩ hy hx
    dsimp only at hy hx ⊢
    rw [inner_sub_unit (norm_pos_iff.1 hx), norm_one, mul_one, Real.norm_eq_abs]
    have h₁ := abs_le.1 (abs_inner_unit_le x y)
    have h₂ := norm_sub_norm_le x y
    have h₃ := norm_sub_le x y
    rw [abs_le]
    constructor <;> linarith
  have hr := (isBigO_norm_sub_rpow hK (-1)).congr (fun p ↦ Real.rpow_neg_one _)
    (fun p ↦ Real.rpow_neg_one _)
  refine (hr.mul hb).congr' ?_ (by simp)
  filter_upwards [(tendsto_norm_sub hK).eventually_gt_atTop 0] with p hp
  field_simp

/-- Replacing the phase `k|x − y|` by `k(|x| − x̂·y)` in `e^{ik|x−y|} |x − y|^a` costs
`O(|x|^{a−1})`, uniformly for `y` in a bounded set. -/
private theorem isBigO_cexp_sub_cexp_mul_rpow (hK : Bornology.IsBounded K) (k a : ℝ) :
    (fun p : V × V ↦ (cexp (I * k * ‖p.1 - p.2‖) -
        cexp (I * k * ((‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫ : ℝ) : ℂ))) *
          ((‖p.1 - p.2‖ ^ a : ℝ) : ℂ)) =O[cocompact V ×ˢ 𝓟 K] fun p ↦ ‖p.1‖ ^ (a - 1) := by
  have hphase : (fun p : V × V ↦ cexp (I * k * ‖p.1 - p.2‖) -
      cexp (I * k * ((‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫ : ℝ) : ℂ))) =O[cocompact V ×ˢ 𝓟 K]
        fun p ↦ ‖p.1 - p.2‖ - (‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫) := by
    refine IsBigO.of_bound |k| (.of_forall fun p ↦ ?_)
    -- `θ ↦ e^{iθ}` is `1`-Lipschitz
    have h := (lipschitzWith_circleMap 0 1).dist_le_mul (k * ‖p.1 - p.2‖)
      (k * (‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫))
    rw [map_one, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul,
      circleMap_zero, circleMap_zero, ofReal_one, one_mul, one_mul] at h
    convert h using 4 <;> push_cast <;> ring
  have hpow : (fun p : V × V ↦ ((‖p.1 - p.2‖ ^ a : ℝ) : ℂ)) =O[cocompact V ×ˢ 𝓟 K]
      fun p ↦ ‖p.1‖ ^ a :=
    IsBigO.of_norm_left ((isBigO_norm_sub_rpow hK a).norm_left.congr_left fun p ↦
      (norm_real _).symm)
  refine ((hphase.trans (isBigO_norm_sub_sub_sub_inner hK)).mul hpow).trans_eventuallyEq ?_
  filter_upwards [(tendsto_norm_fst K).eventually_gt_atTop 0] with p hp
  rw [Real.rpow_sub_one hp.ne', div_eq_inv_mul]

/-- Replacing the amplitude `|x − y|^a` by `|x|^a` in front of a unimodular phase costs
`O(|x|^{a−1})`, uniformly for `y` in a bounded set. -/
private theorem isBigO_cexp_mul_rpow_sub_rpow (hK : Bornology.IsBounded K) (k a : ℝ) :
    (fun p : V × V ↦ cexp (I * k * ((‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫ : ℝ) : ℂ)) *
      ((‖p.1 - p.2‖ ^ a - ‖p.1‖ ^ a : ℝ) : ℂ)) =O[cocompact V ×ˢ 𝓟 K]
        fun p ↦ ‖p.1‖ ^ (a - 1) := by
  have hamp : (fun p : V × V ↦ ((‖p.1 - p.2‖ ^ a - ‖p.1‖ ^ a : ℝ) : ℂ))
      =O[cocompact V ×ˢ 𝓟 K] fun p ↦ ‖p.1‖ ^ (a - 1) :=
    IsBigO.of_norm_left ((isBigO_norm_sub_rpow_sub hK a).norm_left.congr_left fun p ↦
      (norm_real _).symm)
  have hunit : (fun p : V × V ↦ cexp (I * k * ((‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫ : ℝ) : ℂ)))
      =O[cocompact V ×ˢ 𝓟 K] fun _ ↦ (1 : ℝ) :=
    IsBigO.of_bound 1 (.of_forall fun p ↦ by
      rw [mul_assoc, ← ofReal_mul, norm_exp_I_mul_ofReal, norm_one, one_mul])
  simpa using hunit.mul hamp

end Translate

/-! ### The kernel at infinity -/

section Kernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℝ} {K : Set V}

variable (V) in
/-- **The far-field constant** `γ_d = e^{iπ(3−d)/4} k^{(d−3)/2} / (2 (2π)^{(d−1)/2})` in dimension
`d = finrank ℝ V`. The outgoing kernel behaves at infinity like
`Φ_k(x − y) ≈ γ_d e^{ik|x|} |x|^{−(d−1)/2} e^{−ik x̂·y}`
(`TauCeti.isBigO_helmholtzKernel_sub_sub_farFieldConst_mul`). In dimension three it is `1/(4π)`
(`TauCeti.farFieldConst_of_finrank_eq_three`), and in the plane `e^{iπ/4}/√(8πk)`
(`TauCeti.farFieldConst_of_finrank_eq_two`). -/
noncomputable def farFieldConst (k : ℝ) : ℂ :=
  cexp (I * π * (3 - finrank ℝ V) / 4) *
    ((k ^ (((finrank ℝ V : ℝ) - 3) / 2) / (2 * (2 * π) ^ (((finrank ℝ V : ℝ) - 1) / 2)) : ℝ) : ℂ)

/-- The defining formula of `γ_d`. -/
theorem farFieldConst_def (k : ℝ) : farFieldConst V k = cexp (I * π * (3 - finrank ℝ V) / 4) *
    ((k ^ (((finrank ℝ V : ℝ) - 3) / 2) / (2 * (2 * π) ^ (((finrank ℝ V : ℝ) - 1) / 2)) : ℝ) : ℂ) :=
  (rfl)

/-- In dimension three the far-field constant is `γ_3 = 1/(4π)`, for every wave number. -/
theorem farFieldConst_of_finrank_eq_three (hV : finrank ℝ V = 3) (k : ℝ) :
    farFieldConst V k = 1 / (4 * π) := by
  rw [farFieldConst_def, hV]
  norm_num
  ring

/-- In dimension two the far-field constant is `γ_2 = e^{iπ/4}/√(8πk)`. For `k ≤ 0` both sides
are `0`. -/
theorem farFieldConst_of_finrank_eq_two (hV : finrank ℝ V = 2) (k : ℝ) :
    farFieldConst V k = cexp (I * π / 4) / (Real.sqrt (8 * π * k) : ℂ) := by
  rw [farFieldConst_def, hV]
  rcases le_or_gt k 0 with hk | hk
  · have hk0 : k ^ ((((2 : ℕ) : ℝ) - 3) / 2) = 0 := by
      rcases hk.lt_or_eq with hk | rfl
      · rw [Real.rpow_def_of_neg hk]
        norm_num [div_mul_eq_mul_div, Real.cos_pi_div_two]
      · norm_num
    rw [hk0, Real.sqrt_eq_zero'.2 (by nlinarith [Real.pi_pos])]
    simp
  have hs : Real.sqrt (8 * π * k) = 2 * ((2 * π) ^ (1 / 2 : ℝ) * k ^ (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, show 8 * π * k = 2 ^ (2 : ℝ) * (2 * π * k) by norm_num; ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      Real.mul_rpow (by positivity) hk.le]
    norm_num
  rw [hs]
  norm_num [Real.rpow_neg hk.le]
  field_simp

/-- The constants in Hankel's leading term combine to `γ_d`: for `r > 0`,
`(i/4) (k/(2π))^ν r^{−ν} (2/(πkr))^{1/2} e^{i(kr − νπ/2 − π/4)} = γ_d e^{ikr} r^{−(d−1)/2}`. -/
private theorem leadingTerm_eq (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ) * ((r : ℂ) ^ (-(besselIndex V : ℂ)) *
      ((2 / (π * (k * r))) ^ (1 / 2 : ℂ) *
        cexp (I * (k * r - besselIndex V * π / 2 - π / 4)))) =
      farFieldConst V k * cexp (I * k * r) * ((r ^ (-(((finrank ℝ V : ℝ) - 1) / 2)) : ℝ) : ℂ) := by
  have hν := besselIndex_def V
  have hexp : I * cexp (I * (k * r - besselIndex V * π / 2 - π / 4)) =
      cexp (I * π * (3 - finrank ℝ V) / 4) * cexp (I * k * r) := by
    have h : cexp (π / 2 * I) * cexp (I * (k * r - besselIndex V * π / 2 - π / 4)) =
        cexp (I * π * (3 - finrank ℝ V) / 4) * cexp (I * k * r) := by
      rw [← exp_add, ← exp_add, hν]
      push_cast
      ring_nf
    rwa [exp_pi_div_two_mul_I] at h
  have hreal : (k / (2 * π)) ^ besselIndex V * r ^ (-besselIndex V) *
      (2 / (π * (k * r))) ^ (1 / 2 : ℝ) / 4 =
      k ^ (((finrank ℝ V : ℝ) - 3) / 2) / (2 * (2 * π) ^ (((finrank ℝ V : ℝ) - 1) / 2)) *
        r ^ (-(((finrank ℝ V : ℝ) - 1) / 2)) := by
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, hν]
    push_cast
    ring
  have hcast : (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ) * ((r ^ (-besselIndex V) : ℝ) : ℂ) *
      (((2 / (π * (k * r))) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / 4 =
      ((k ^ (((finrank ℝ V : ℝ) - 3) / 2) / (2 * (2 * π) ^ (((finrank ℝ V : ℝ) - 1) / 2)) : ℝ) :
        ℂ) * ((r ^ (-(((finrank ℝ V : ℝ) - 1) / 2)) : ℝ) : ℂ) := by
    exact_mod_cast hreal
  have hr' : (r : ℂ) ^ (-(besselIndex V : ℂ)) = ((r ^ (-besselIndex V) : ℝ) : ℂ) := by
    rw [ofReal_cpow hr.le, ofReal_neg]
  have h2' : (2 / (π * (k * r)) : ℂ) ^ (1 / 2 : ℂ) =
      (((2 / (π * (k * r))) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  rw [hr', h2', farFieldConst_def]
  linear_combination (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ) * ((r ^ (-besselIndex V) : ℝ) : ℂ) *
      (((2 / (π * (k * r))) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / 4 * hexp +
    cexp (I * π * (3 - finrank ℝ V) / 4) * cexp (I * k * r) * hcast

private theorem helmholtzKernel_eq_profile (hk : 0 ≤ k) {x : V} (hx : x ≠ 0) :
    helmholtzKernel V k x =
      I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ) * profile (besselIndex V) k ‖x‖ :=
  helmholtzKernel_eq_mul_cpow hk hx

private theorem hasFDerivAt_helmholtzKernel_sub (hk : 0 < k) {x y : V} (hxy : x - y ≠ 0) :
    HasFDerivAt (fun z ↦ helmholtzKernel V k (z - y))
      ((‖x - y‖⁻¹ • innerSL ℝ (x - y)).smulRight
        (I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ) *
          -(k * ((‖x - y‖ : ℂ) ^ (-(besselIndex V : ℂ)) *
            hankelH1 (besselIndex V + 1) (k * ‖x - y‖))))) x := by
  have hn : HasFDerivAt (fun z ↦ ‖z - y‖) (‖x - y‖⁻¹ • innerSL ℝ (x - y)) x :=
    ((hasFDerivAt_norm_of_ne hxy).comp x ((hasFDerivAt_id x).sub_const y)).congr_fderiv
      (by simp)
  have hp := (((hasDerivAt_profile (besselIndex V) hk (norm_pos_iff.2 hxy)).const_mul
    (I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ))).hasFDerivAt.comp x hn)
  refine (hp.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · ext v
    simp
    ring
  · have hc : Continuous fun z : V ↦ z - y := continuous_id.sub continuous_const
    filter_upwards [(isOpen_ne.preimage hc).mem_nhds hxy] with z hz
    exact helmholtzKernel_eq_profile hk.le hz

private theorem fderiv_helmholtzKernel_sub_apply (hk : 0 < k) {x y : V} (hxy : x - y ≠ 0)
    (v : V) :
    fderiv ℝ (fun z ↦ helmholtzKernel V k (z - y)) x v =
      ((‖x - y‖⁻¹ * ⟪x - y, v⟫ : ℝ) : ℂ) * (I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ) *
        -(k * ((‖x - y‖ : ℂ) ^ (-(besselIndex V : ℂ)) *
          hankelH1 (besselIndex V + 1) (k * ‖x - y‖)))) := by
  rw [(hasFDerivAt_helmholtzKernel_sub hk hxy).fderiv, ContinuousLinearMap.smulRight_apply,
    smul_apply, coe_innerSL_apply, smul_eq_mul, real_smul]

variable [FiniteDimensional ℝ V]

/-- **Decay of the translated kernel**: `Φ_k(x − y) = O(|x|^{−(d−1)/2})` as `|x| → ∞`, uniformly
for `y` in a bounded set. -/
theorem isBigO_helmholtzKernel_sub (hk : 0 < k) (hK : Bornology.IsBounded K) :
    (fun p : V × V ↦ helmholtzKernel V k (p.1 - p.2)) =O[cocompact V ×ˢ 𝓟 K]
      fun p ↦ ‖p.1‖ ^ (-(((finrank ℝ V : ℝ) - 1) / 2)) := by
  have h := (((isBigO_cpow_mul_hankelH1 (besselIndex V) (besselIndex V) hk).comp_tendsto
    (tendsto_norm_sub hK)).trans (isBigO_norm_sub_rpow hK _)).const_mul_left
      (I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ))
  refine h.congr' ?_ (.of_forall fun p ↦ ?_)
  · filter_upwards [(tendsto_norm_sub hK).eventually_gt_atTop 0] with p hp
    exact (helmholtzKernel_eq_profile hk.le (norm_pos_iff.1 hp)).symm
  · rw [besselIndex_def]
    ring_nf

/-- **The translated kernel radiates, uniformly**: the Sommerfeld residual
`∂_r Φ_k(x − y) − ik Φ_k(x − y)`, with `∂_r` the derivative in `x` along `x̂ = x/|x|`, is
`O(|x|^{−(d+1)/2})` as `|x| → ∞`, uniformly for `y` in a bounded set. This is one order better
than the decay `O(|x|^{−(d−1)/2})` of the kernel itself (`TauCeti.isBigO_helmholtzKernel_sub`). -/
theorem isBigO_fderiv_helmholtzKernel_sub_sub (hk : 0 < k) (hK : Bornology.IsBounded K) :
    (fun p : V × V ↦ fderiv ℝ (fun z ↦ helmholtzKernel V k (z - p.2)) p.1 (‖p.1‖⁻¹ • p.1) -
        I * k * helmholtzKernel V k (p.1 - p.2)) =O[cocompact V ×ˢ 𝓟 K]
      fun p ↦ ‖p.1‖ ^ (-(((finrank ℝ V : ℝ) + 1) / 2)) := by
  have hu := tendsto_norm_sub hK
  have hB := ((isBigO_cpow_mul_hankelH1_add_one_add (besselIndex V) hk).comp_tendsto hu).trans
    (isBigO_norm_sub_rpow hK _)
  have hA := ((isBigO_cpow_mul_hankelH1 (besselIndex V) (besselIndex V + 1) hk).comp_tendsto
    hu).trans (isBigO_norm_sub_rpow hK _)
  have hcos : (fun p : V × V ↦ ((‖p.1 - p.2‖⁻¹ * ⟪p.1 - p.2, ‖p.1‖⁻¹ • p.1⟫ : ℝ) : ℂ) - 1)
      =O[cocompact V ×ˢ 𝓟 K] fun p ↦ ‖p.1‖⁻¹ :=
    IsBigO.of_norm_left ((isBigO_inv_norm_sub_mul_inner_sub_one hK).norm_left.congr_left
      fun p ↦ by rw [← ofReal_one, ← ofReal_sub, norm_real])
  have hAc := (hA.mul hcos).trans_eventuallyEq
    (g₂ := fun p ↦ ‖p.1‖ ^ (-besselIndex V - 3 / 2))
    (((tendsto_norm_fst K).eventually_gt_atTop 0).mono fun p hp ↦ by
      dsimp only
      rw [← div_eq_mul_inv, ← Real.rpow_sub_one hp.ne']
      ring_nf)
  refine (((hB.const_mul_left (-k : ℂ)).add (hAc.const_mul_left (-k : ℂ))).const_mul_left
    (I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ))).congr' ?_ (.of_forall fun p ↦ ?_)
  · filter_upwards [hu.eventually_gt_atTop 0] with p hp
    have hxy := norm_pos_iff.1 hp
    rw [fderiv_helmholtzKernel_sub_apply hk hxy, helmholtzKernel_eq_profile hk.le hxy]
    simp only [Function.comp_apply, profile]
    ring
  · rw [besselIndex_def]
    ring_nf

/-- **The translated kernel is radiating**: for every source point `y`, `x ↦ Φ_k(x − y)` satisfies
the Sommerfeld radiation condition. -/
theorem isRadiating_helmholtzKernel_sub (hk : 0 < k) (y : V) :
    IsRadiating k fun x ↦ helmholtzKernel V k (x - y) := by
  rcases (finrank ℝ V).eq_zero_or_pos with hd | hd
  · have : Subsingleton V := finrank_zero_iff.1 hd
    rw [isRadiating_iff, cocompact_eq_bot]
    exact tendsto_bot
  have h := (isBigO_fderiv_helmholtzKernel_sub_sub hk
    (Bornology.isBounded_singleton (x := y))).comp_tendsto
      (tendsto_id.prodMk (tendsto_principal.2 (.of_forall fun _ ↦ mem_singleton y)))
  refine isRadiating_iff.2 (((isBigO_refl (fun x : V ↦ ‖x‖ ^ (((finrank ℝ V - 1 : ℕ) : ℝ) / 2))
    _).smul h).trans_tendsto (((tendsto_rpow_neg_atTop one_pos).comp
      tendsto_norm_cocompact_atTop).congr' ?_))
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, id, smul_eq_mul]
  rw [← Real.rpow_add hx, Nat.cast_sub hd]
  congr 1
  push_cast
  ring

/-- **The fundamental solution is radiating**: `Φ_k` satisfies the Sommerfeld radiation
condition. -/
theorem isRadiating_helmholtzKernel (hk : 0 < k) : IsRadiating k (helmholtzKernel V k) := by
  simpa using isRadiating_helmholtzKernel_sub hk (0 : V)

/-- **Far-field asymptotics of the translated kernel**: as `|x| → ∞`, uniformly for `y` in a
bounded set,
`Φ_k(x − y) = γ_d e^{ik|x|} |x|^{−(d−1)/2} (e^{−ik x̂·y} + O(|x|⁻¹))`, with `x̂ = x/|x|` and
`γ_d = farFieldConst V k`. -/
theorem isBigO_helmholtzKernel_sub_sub_farFieldConst_mul (hk : 0 < k)
    (hK : Bornology.IsBounded K) :
    (fun p : V × V ↦ helmholtzKernel V k (p.1 - p.2) - farFieldConst V k * cexp (I * k * ‖p.1‖) *
        ((‖p.1‖ ^ (-(((finrank ℝ V : ℝ) - 1) / 2)) : ℝ) : ℂ) *
          cexp (-(I * k * ⟪‖p.1‖⁻¹ • p.1, p.2⟫))) =O[cocompact V ×ˢ 𝓟 K]
      fun p ↦ ‖p.1‖ ^ (-(((finrank ℝ V : ℝ) + 1) / 2)) := by
  have hu := tendsto_norm_sub hK
  -- the error of Hankel's leading term
  have h₁ := (((isBigO_profile_sub (besselIndex V) hk).comp_tendsto hu).trans
    (isBigO_norm_sub_rpow hK _)).const_mul_left (I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ))
  -- replacing the phase `k|x − y|` by `k(|x| − x̂·y)`, then the amplitude by `|x|^{−(d−1)/2}`
  have h₂ := (isBigO_cexp_sub_cexp_mul_rpow hK k (-(((finrank ℝ V : ℝ) - 1) / 2))).const_mul_left
    (farFieldConst V k)
  have h₃ := (isBigO_cexp_mul_rpow_sub_rpow hK k (-(((finrank ℝ V : ℝ) - 1) / 2))).const_mul_left
    (farFieldConst V k)
  have hd : ∀ p : V × V, ‖p.1‖ ^ (-(((finrank ℝ V : ℝ) - 1) / 2) - 1) =
      ‖p.1‖ ^ (-(((finrank ℝ V : ℝ) + 1) / 2)) := fun p ↦ by ring_nf
  refine (((h₁.trans_eventuallyEq (.of_forall fun p ↦ ?_)).add
    (h₂.trans_eventuallyEq (.of_forall fun p ↦ hd p))).add
      (h₃.trans_eventuallyEq (.of_forall fun p ↦ hd p))).congr' ?_ .rfl
  · dsimp only
    rw [← hd, besselIndex_def]
    ring_nf
  · filter_upwards [hu.eventually_gt_atTop 0] with p hp
    have hl := leadingTerm_eq (V := V) hk hp
    have hs : cexp (I * k * ‖p.1‖) * cexp (-(I * k * ⟪‖p.1‖⁻¹ • p.1, p.2⟫)) =
        cexp (I * k * ((‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫ : ℝ) : ℂ)) := by
      rw [← exp_add]
      push_cast
      ring_nf
    simp only [Function.comp_apply, ofReal_sub] at hs ⊢
    rw [helmholtzKernel_eq_profile hk.le (norm_pos_iff.1 hp)]
    linear_combination (-1 : ℂ) * hl + farFieldConst V k *
      ((‖p.1‖ ^ (-(((finrank ℝ V : ℝ) - 1) / 2)) : ℝ) : ℂ) * hs

end Kernel

end TauCeti
