/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Helmholtz.Kernel
public import TauCeti.Analysis.PDE.Helmholtz.Radiation
import Mathlib.Analysis.Complex.Asymptotics
import TauCeti.Analysis.InnerProductSpace.FarFieldDistance
import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.Hankel
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.Rescaling

/-!
# The Helmholtz kernel at infinity

Let `V` have dimension `d`, let `k > 0`, and let `Φ_k` be the outgoing fundamental solution
`TauCeti.helmholtzKernel`. This file describes the translates `x ↦ Φ_k(x − y)` as `|x| → ∞`,
uniformly for the source point `y` in a bounded set `K`. Uniformity is expressed by asymptotics
along the filter `cocompact V ×ˢ 𝓟 K` on pairs `(x, y)`. With `x̂ = x/|x|`:

* `Φ_k(x − y) = O(|x|^{−(d−1)/2})` (`TauCeti.isBigO_helmholtzKernel_sub`);
* the Sommerfeld residual satisfies `∂_r Φ_k(x − y) − ik Φ_k(x − y) = O(|x|^{−(d+1)/2})`, where
  `∂_r` is the derivative in `x` along `x̂`
  (`TauCeti.isBigO_radialDeriv_helmholtzKernel_sub_sub`). In particular every translate is
  radiating (`TauCeti.isRadiating_helmholtzKernel_sub`);
* `Φ_k(x − y) = γ_d e^{ik|x|} |x|^{−(d−1)/2} (e^{−ik x̂·y} + O(|x|⁻¹))`, where `γ_d` is the
  far-field constant `TauCeti.farFieldConst`, nonzero by `TauCeti.farFieldConst_ne_zero`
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

open Asymptotics Bornology Filter Topology Module Complex Set
open scoped Real RealInnerProductSpace

namespace TauCeti

/-! ### The radial profile -/

section Profile

variable {k : ℝ}

/-- `r^{−ν} H⁽¹⁾_μ(kr) = O(r^{−ν−1/2})` as `r → ∞`. -/
private theorem isBigO_cpow_mul_hankelH1 (ν : ℝ) (μ : ℂ) (hk : 0 < k) :
    (fun r : ℝ ↦ (r : ℂ) ^ (-(ν : ℂ)) * hankelH1 μ (k * r)) =O[atTop] fun r ↦ r ^ (-ν - 1 / 2) :=
  ((isBigO_hankelH1_ofReal μ).cpow_smul_comp_mul_left_rpow hk (-(ν : ℂ))).congr
    (fun r ↦ by simp only [smul_eq_mul, ofReal_mul])
    fun r ↦ by rw [neg_re, ofReal_re, ← sub_eq_add_neg]

/-- The outgoing combination: `r^{−ν} (H⁽¹⁾_{ν+1}(kr) + i H⁽¹⁾_ν(kr)) = O(r^{−ν−3/2})`. -/
private theorem isBigO_cpow_mul_hankelH1_add_one_add (ν : ℝ) (hk : 0 < k) :
    (fun r : ℝ ↦ (r : ℂ) ^ (-(ν : ℂ)) * (hankelH1 (ν + 1) (k * r) + I * hankelH1 ν (k * r)))
      =O[atTop] fun r ↦ r ^ (-ν - 3 / 2) :=
  ((isBigO_hankelH1_add_one_ofReal_add ν).cpow_smul_comp_mul_left_rpow hk (-(ν : ℂ))).congr
    (fun r ↦ by simp only [smul_eq_mul, ofReal_mul])
    fun r ↦ by rw [neg_re, ofReal_re, ← sub_eq_add_neg]

/-- The radial profile `r^{−ν} H⁽¹⁾_ν(kr)` minus its leading term is `O(r^{−ν−3/2})`. -/
private theorem isBigO_cpow_mul_hankelH1_sub (ν : ℝ) (hk : 0 < k) :
    (fun r : ℝ ↦ (r : ℂ) ^ (-(ν : ℂ)) * (hankelH1 ν (k * r) -
        (2 / (π * (k * r))) ^ (1 / 2 : ℂ) * cexp (I * (k * r - ν * π / 2 - π / 4))))
      =O[atTop] fun r ↦ r ^ (-ν - 3 / 2) := by
  -- the leading term of Hankel's expansion, `N = 1`
  have h : (fun x : ℝ ↦ hankelH1 ν x -
      (2 / (π * x)) ^ (1 / 2 : ℂ) * cexp (I * (x - ν * π / 2 - π / 4)))
        =O[atTop] fun x ↦ x ^ (-(3 / 2) : ℝ) :=
    (isBigO_hankelH1_ofReal_sub_sum ν 1).congr (fun x ↦ by simp [hankelCoeff_zero])
      fun x ↦ by congr 1; norm_num
  exact (h.cpow_smul_comp_mul_left_rpow hk (-(ν : ℂ))).congr
    (fun r ↦ by simp only [smul_eq_mul, ofReal_mul])
    fun r ↦ by rw [neg_re, ofReal_re, ← sub_eq_add_neg]

end Profile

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
  have hphase : I * π * (3 - (3 : ℕ)) / 4 = 0 := by simp
  rw [farFieldConst_def, hV, hphase, exp_zero, one_mul,
    show (((3 : ℕ) : ℝ) - 3) / 2 = 0 by norm_num, show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num,
    Real.rpow_zero, Real.rpow_one]
  push_cast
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
    rw [Real.sqrt_eq_rpow, show 8 * π * k = 2 ^ (2 : ℝ) * (2 * π * k) by rw [Real.rpow_two]; ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      Real.mul_rpow (by positivity) hk.le]
    norm_num
  have hphase : I * π * (3 - (2 : ℕ)) / 4 = I * π / 4 := by
    push_cast
    ring
  rw [hs, hphase, show (((2 : ℕ) : ℝ) - 3) / 2 = -(1 / 2) by norm_num,
    show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num, Real.rpow_neg hk.le]
  push_cast
  ring

/-- For `k > 0` the far-field constant is nonzero, so that a far-field pattern can be divided by
it. In dimension two it vanishes for `k ≤ 0`. -/
theorem farFieldConst_ne_zero (hk : 0 < k) : farFieldConst V k ≠ 0 := by
  rw [farFieldConst_def]
  exact mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.2 (by positivity))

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
      congr 1
      push_cast
      ring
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
    simp only [ofReal_div, ofReal_mul, ofReal_one, ofReal_ofNat]
  rw [hr', h2', farFieldConst_def]
  linear_combination (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ) * ((r ^ (-besselIndex V) : ℝ) : ℂ) *
      (((2 / (π * (k * r))) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / 4 * hexp +
    cexp (I * π * (3 - finrank ℝ V) / 4) * cexp (I * k * r) * hcast

variable [FiniteDimensional ℝ V]

/-- **Decay of the translated kernel**: `Φ_k(x − y) = O(|x|^{−(d−1)/2})` as `|x| → ∞`, uniformly
for `y` in a bounded set. -/
theorem isBigO_helmholtzKernel_sub (hk : 0 < k) (hK : IsBounded K) :
    (fun p : V × V ↦ helmholtzKernel V k (p.1 - p.2)) =O[cocompact V ×ˢ 𝓟 K]
      fun p ↦ ‖p.1‖ ^ (-(((finrank ℝ V : ℝ) - 1) / 2)) := by
  rw [← Metric.cobounded_eq_cocompact]
  have h := (((isBigO_cpow_mul_hankelH1 (besselIndex V) (besselIndex V) hk).comp_tendsto
    (tendsto_norm_sub_cobounded_prod hK)).trans (isBigO_norm_sub_rpow hK _)).const_mul_left
      (I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ))
  refine h.congr' ?_ (.of_forall fun p ↦ ?_)
  · filter_upwards [(tendsto_norm_sub_cobounded_prod hK).eventually_gt_atTop 0] with p hp
    exact (helmholtzKernel_eq_mul_cpow hk.le (norm_pos_iff.1 hp)).symm
  · rw [besselIndex_def]
    dsimp only
    congr 1
    ring

/-- **The translated kernel radiates, uniformly**: the Sommerfeld residual
`∂_r Φ_k(x − y) − ik Φ_k(x − y)`, with `∂_r` the derivative in `x` along `x̂ = x/|x|`, is
`O(|x|^{−(d+1)/2})` as `|x| → ∞`, uniformly for `y` in a bounded set. This is one order better
than the decay `O(|x|^{−(d−1)/2})` of the kernel itself (`TauCeti.isBigO_helmholtzKernel_sub`). -/
theorem isBigO_radialDeriv_helmholtzKernel_sub_sub (hk : 0 < k) (hK : IsBounded K) :
    (fun p : V × V ↦ fderiv ℝ (fun z ↦ helmholtzKernel V k (z - p.2)) p.1 (‖p.1‖⁻¹ • p.1) -
        I * k * helmholtzKernel V k (p.1 - p.2)) =O[cocompact V ×ˢ 𝓟 K]
      fun p ↦ ‖p.1‖ ^ (-(((finrank ℝ V : ℝ) + 1) / 2)) := by
  rw [← Metric.cobounded_eq_cocompact]
  have hu := tendsto_norm_sub_cobounded_prod hK
  have hB := ((isBigO_cpow_mul_hankelH1_add_one_add (besselIndex V) hk).comp_tendsto hu).trans
    (isBigO_norm_sub_rpow hK _)
  have hA := ((isBigO_cpow_mul_hankelH1 (besselIndex V) (besselIndex V + 1) hk).comp_tendsto
    hu).trans (isBigO_norm_sub_rpow hK _)
  have hcos : (fun p : V × V ↦ ((‖p.1 - p.2‖⁻¹ * ⟪p.1 - p.2, ‖p.1‖⁻¹ • p.1⟫ : ℝ) : ℂ) - 1)
      =O[cobounded V ×ˢ 𝓟 K] fun p ↦ ‖p.1‖⁻¹ :=
    (isBigO_ofReal_left.2 (isBigO_inv_norm_sub_mul_inner_sub_one hK)).congr_left
      fun p ↦ by rw [ofReal_sub, ofReal_one]
  have hAc := (hA.mul hcos).trans_eventuallyEq
    (g₂ := fun p ↦ ‖p.1‖ ^ (-besselIndex V - 3 / 2))
    (((tendsto_norm_fst_cobounded_prod K).eventually_gt_atTop 0).mono fun p hp ↦ by
      dsimp only
      rw [← div_eq_mul_inv, ← Real.rpow_sub_one hp.ne']
      congr 1
      ring)
  refine (((hB.const_mul_left (-k : ℂ)).add (hAc.const_mul_left (-k : ℂ))).const_mul_left
    (I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ))).congr' ?_ (.of_forall fun p ↦ ?_)
  · filter_upwards [hu.eventually_gt_atTop 0] with p hp
    have hxy := norm_pos_iff.1 hp
    rw [fderiv_comp_sub, fderiv_helmholtzKernel_apply hk hxy, helmholtzKernel_eq_mul_cpow hk.le hxy]
    simp only [Function.comp_apply]
    ring
  · rw [besselIndex_def]
    dsimp only
    congr 1
    ring

/-- **The translated kernel is radiating**: for every source point `y`, `x ↦ Φ_k(x − y)` satisfies
the Sommerfeld radiation condition. -/
theorem isRadiating_helmholtzKernel_sub (hk : 0 < k) (y : V) :
    IsRadiating k fun x ↦ helmholtzKernel V k (x - y) := by
  rcases (finrank ℝ V).eq_zero_or_pos with hd | hd
  · have : Subsingleton V := finrank_zero_iff.1 hd
    rw [isRadiating_iff, cocompact_eq_bot]
    exact tendsto_bot
  have h := (isBigO_radialDeriv_helmholtzKernel_sub_sub hk
    (isBounded_singleton (x := y))).comp_tendsto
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
    (hK : IsBounded K) :
    (fun p : V × V ↦ helmholtzKernel V k (p.1 - p.2) - farFieldConst V k * cexp (I * k * ‖p.1‖) *
        ((‖p.1‖ ^ (-(((finrank ℝ V : ℝ) - 1) / 2)) : ℝ) : ℂ) *
          cexp (-(I * k * ⟪‖p.1‖⁻¹ • p.1, p.2⟫))) =O[cocompact V ×ˢ 𝓟 K]
      fun p ↦ ‖p.1‖ ^ (-(((finrank ℝ V : ℝ) + 1) / 2)) := by
  rw [← Metric.cobounded_eq_cocompact]
  have hu := tendsto_norm_sub_cobounded_prod hK
  -- the error of Hankel's leading term
  have h₁ := (((isBigO_cpow_mul_hankelH1_sub (besselIndex V) hk).comp_tendsto hu).trans
    (isBigO_norm_sub_rpow hK _)).const_mul_left (I / 4 * (((k / (2 * π)) ^ besselIndex V : ℝ) : ℂ))
  -- replacing the phase `k|x − y|` by `k(|x| − x̂·y)`, then the amplitude by `|x|^{−(d−1)/2}`
  have h₂ := (isBigO_cexp_norm_sub_sub_cexp_mul_rpow hK k
    (-(((finrank ℝ V : ℝ) - 1) / 2))).const_mul_left (farFieldConst V k)
  have h₃ := (isBigO_cexp_mul_norm_sub_rpow_sub hK k
    (-(((finrank ℝ V : ℝ) - 1) / 2))).const_mul_left (farFieldConst V k)
  have hd : ∀ p : V × V, ‖p.1‖ ^ (-(((finrank ℝ V : ℝ) - 1) / 2) - 1) =
      ‖p.1‖ ^ (-(((finrank ℝ V : ℝ) + 1) / 2)) := fun p ↦ by
    congr 1
    ring
  refine (((h₁.trans_eventuallyEq (.of_forall fun p ↦ ?_)).add
    (h₂.trans_eventuallyEq (.of_forall fun p ↦ hd p))).add
      (h₃.trans_eventuallyEq (.of_forall fun p ↦ hd p))).congr' ?_ .rfl
  · dsimp only
    rw [← hd, besselIndex_def]
    congr 1
    ring
  · filter_upwards [hu.eventually_gt_atTop 0] with p hp
    have hl := leadingTerm_eq (V := V) hk hp
    have hs : cexp (I * k * ‖p.1‖) * cexp (-(I * k * ⟪‖p.1‖⁻¹ • p.1, p.2⟫)) =
        cexp (I * k * ((‖p.1‖ - ⟪‖p.1‖⁻¹ • p.1, p.2⟫ : ℝ) : ℂ)) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    simp only [Function.comp_apply, ofReal_sub] at hs ⊢
    rw [helmholtzKernel_eq_mul_cpow hk.le (norm_pos_iff.1 hp)]
    linear_combination (-1 : ℂ) * hl + farFieldConst V k *
      ((‖p.1‖ ^ (-(((finrank ℝ V : ℝ) - 1) / 2)) : ℝ) : ℂ) * hs

end Kernel

end TauCeti
